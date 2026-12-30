#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Run the tests of idris-signer that need a Secret Service, each with a KWallet of its own.

The key store of the user is not touched: every such test gets a new session bus and a new
ksecretd with an empty open wallet, in a temporary home folder. There is no screen, so the
window with the password can be closed, but the password cannot be typed. That is a test for
a person, on the screen of a Wayland desktop; the wallet is still not the one of the user.

Usage (from anywhere):
  python3 -I tools/kwallet_runner.py            all the tests but the one for a person
  python3 -I tools/kwallet_runner.py --by-hand  only that one
Under cargo-mutants, or anything else that calls cargo, it is the runner of the tests:
  CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER="python3 -I $PWD/tools/kwallet_runner.py" ...
It then runs the test binary as cargo would, and after it the tests `kwallet::`.
Needs dbus-daemon, busctl and ksecretd (KWallet 6). The exit code is 0 only if all pass, and
at least one test `kwallet::` was run.
"""
import hashlib
import os
import re
import signal
import socket
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TRIPLE = "x86_64-unknown-linux-gnu"
# The variable by which cargo takes this file for the runner of the tests.
RUNNER = {f"CARGO_TARGET_{TRIPLE.upper().replace('-', '_')}_RUNNER": f"python3 -I {Path(__file__).resolve()}"}
# Set for the runner of the tests by --by-hand.
BY_HAND = "IDRIS_TEST_BY_HAND"
# The window names the wallet, and so a person does not take it for a wallet of their own.
WALLET = "idris-test"
PASSWORD = "idris"
STEPS = f"""\
Two windows with a password open one after the other, for the wallet {WALLET}.
  1. Type the password: {PASSWORD}
  2. Close the second window without a password.
Each is waited for two minutes."""
# To start a process of the session.
SECONDS = 10
WORKERS = 4
BUS = """\
<!DOCTYPE busconfig PUBLIC "-//freedesktop//DTD D-Bus Bus Configuration 1.0//EN"
 "http://www.freedesktop.org/standards/dbus/1.0/busconfig.dtd">
<busconfig>
  <type>session</type>
  <listen>unix:path={home}/bus</listen>
  <policy context="default">
    <allow send_destination="*" eavesdrop="true"/><allow eavesdrop="true"/><allow own="*"/>
  </policy>
</busconfig>
"""


def wait_for(what: str, ready, log: str) -> None:
    end = time.monotonic() + SECONDS
    while not ready():
        if time.monotonic() > end:
            raise RuntimeError(f"no {what} in {SECONDS} s: {Path(log).read_text(errors='replace')[-1000:]}")
        time.sleep(0.01)


def run_with_kwallet(command: list[str], screen: dict[str, str]) -> tuple[int, str]:
    """The exit code and the output of `command`, run beside a new bus and a new open wallet.
    By the variables `screen` Qt finds where to show a window."""
    with tempfile.TemporaryDirectory(prefix="idris-kwallet.") as home:
        address = f"unix:path={home}/bus"
        own = {"HOME": home, "XDG_CONFIG_HOME": f"{home}/config", "XDG_DATA_HOME": f"{home}/data",
               "XDG_CACHE_HOME": f"{home}/cache", "XDG_RUNTIME_DIR": f"{home}/run",
               "DBUS_SESSION_BUS_ADDRESS": address, "LANG": "C.UTF-8", **screen}
        env = {"PATH": os.environ["PATH"], **own}
        Path(home, "run").mkdir(mode=0o700)
        Path(home, "bus.conf").write_text(BUS.format(home=home), encoding="utf-8")
        Path(home, "config").mkdir()
        Path(home, "config", "kwalletrc").write_text(f"[Wallet]\nDefault Wallet={WALLET}\n", encoding="utf-8")
        # ksecretd takes the salt from here when the password is typed.
        salt = os.urandom(56)
        Path(home, "data", "kwalletd").mkdir(parents=True)
        Path(home, "data", "kwalletd", f"{WALLET}.salt").write_bytes(salt)
        started = []
        try:
            with open(f"{home}/log", "wb") as log:
                bus = subprocess.Popen(["dbus-daemon", "--nofork", f"--config-file={home}/bus.conf"],
                                       env=env, stdout=log, stderr=log)
                started.append(bus)
                wait_for("bus", Path(home, "bus").exists, log.name)
                # As pam_kwallet opens the wallet at login: the key through a pipe, then the
                # environment through a socket. So no window asks for a password.
                key, give = os.pipe()
                with socket.socket(socket.AF_UNIX) as door, socket.socket(socket.AF_UNIX) as login:
                    door.bind(f"{home}/login")
                    door.listen(1)
                    ksecretd = subprocess.Popen(
                        ["ksecretd", "--pam-login", str(key), str(door.fileno())], pass_fds=(key, door.fileno()),
                        env=env | {"PAM_KWALLET5_LOGIN": f"{home}/login"}, stdout=log, stderr=log)
                    started.append(ksecretd)
                    os.close(key)
                    os.write(give, hashlib.pbkdf2_hmac("sha512", PASSWORD.encode(), salt, 50_000, 56))
                    os.close(give)
                    login.connect(f"{home}/login")
                    login.sendall("".join(f"{k}={v}\n" for k, v in env.items()).encode())
            wait_for("ksecretd", lambda: subprocess.run(
                ["busctl", f"--address={address}", "--timeout=1", "status", "org.freedesktop.secrets"],
                env=env, capture_output=True).returncode == 0, f"{home}/log")
            # By these the tests know that the key store is not the one of the user.
            pids = {"IDRIS_TEST_BUS_PID": str(bus.pid), "IDRIS_TEST_KSECRETD_PID": str(ksecretd.pid)}
            run = subprocess.run(command, env=os.environ | own | pids, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True, errors="replace")
            return run.returncode, run.stdout
        finally:
            for process in reversed(started):
                # A test may have stopped it.
                process.send_signal(signal.SIGKILL)
                process.wait()


def main() -> int:
    if sys.argv[1:] in ([], ["--by-hand"]):
        mode = {BY_HAND: "1"} if sys.argv[1:] else {}
        return subprocess.run(["cargo", "test", "-q", "-p", "idris-signer", "--lib"],
                              cwd=ROOT, env=os.environ | RUNNER | mode).returncode
    command = sys.argv[1:]
    code = subprocess.run(command).returncode
    if code != 0:
        return code
    listed = subprocess.run([command[0], "--list", "--ignored"], check=True, capture_output=True, text=True).stdout
    tests = re.findall(r"^(\S*\bkwallet::\S+): test$", listed, re.M)
    screen = {"QT_QPA_PLATFORM": "offscreen"}
    if by_hand := BY_HAND in os.environ:
        display = Path(os.environ["XDG_RUNTIME_DIR"], os.environ["WAYLAND_DISPLAY"])
        screen = {"QT_QPA_PLATFORM": "wayland", "WAYLAND_DISPLAY": str(display), "LANG": os.environ["LANG"]}
        print(STEPS, flush=True)
    tests = [t for t in tests if ("::by_hand" in t) == by_hand]
    # They share nothing.
    with ThreadPoolExecutor(WORKERS) as pool:
        runs = pool.map(lambda t: run_with_kwallet([command[0], "--exact", t, "--ignored", "-q"], screen), tests)
        failed = [output for code, output in runs if code != 0]
    print(*failed, f"kwallet: {len(tests)} tests, {len(failed)} failed", sep="\n")
    return 1 if failed or not tests else 0


if __name__ == "__main__":
    sys.exit(main())
