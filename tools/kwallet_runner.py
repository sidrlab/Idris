#!/usr/bin/env python3
# SPDX-License-Identifier: MPL-2.0
"""Run the tests of idris-signer that need a Secret Service, each with a KWallet of its own.

The key store of the user is not touched: every such test gets a new session bus and a new
ksecretd with an empty open wallet, in a temporary home folder. There is no screen, so the
window with the password can be closed, but the password cannot be typed.

Usage (from anywhere):
  python3 -I tools/kwallet_runner.py
Under cargo-mutants, or anything else that calls cargo, it is the runner of the tests:
  CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER="python3 -I $PWD/tools/kwallet_runner.py" ...
It then runs the test binary as cargo would, and after it the tests `kwallet::`.
Needs dbus-daemon, busctl and ksecretd (KWallet 6). The exit code is 0 only if all pass, and
at least one test `kwallet::` was run.
"""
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


def run_with_kwallet(command: list[str]) -> tuple[int, str]:
    """The exit code and the output of `command`, run beside a new bus and a new open wallet."""
    with tempfile.TemporaryDirectory(prefix="idris-kwallet.") as home:
        address = f"unix:path={home}/bus"
        own = {"HOME": home, "XDG_CONFIG_HOME": f"{home}/config", "XDG_DATA_HOME": f"{home}/data",
               "XDG_CACHE_HOME": f"{home}/cache", "XDG_RUNTIME_DIR": f"{home}/run",
               "DBUS_SESSION_BUS_ADDRESS": address, "QT_QPA_PLATFORM": "offscreen", "LANG": "C.UTF-8"}
        env = {"PATH": os.environ["PATH"], **own}
        Path(home, "run").mkdir(mode=0o700)
        Path(home, "bus.conf").write_text(BUS.format(home=home), encoding="utf-8")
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
                    os.write(give, bytes(56))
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
    if len(sys.argv) == 1:
        return subprocess.run(["cargo", "test", "-q", "-p", "idris-signer", "--lib"],
                              cwd=ROOT, env=os.environ | RUNNER).returncode
    command = sys.argv[1:]
    code = subprocess.run(command).returncode
    if code != 0:
        return code
    listed = subprocess.run([command[0], "--list", "--ignored"], check=True, capture_output=True, text=True).stdout
    tests = re.findall(r"^(\S*\bkwallet::\S+): test$", listed, re.M)
    # They share nothing.
    with ThreadPoolExecutor(WORKERS) as pool:
        runs = pool.map(lambda t: run_with_kwallet([command[0], "--exact", t, "--ignored", "-q"]), tests)
        failed = [output for code, output in runs if code != 0]
    print(*failed, f"kwallet: {len(tests)} tests, {len(failed)} failed", sep="\n")
    return 1 if failed or not tests else 0


if __name__ == "__main__":
    sys.exit(main())
