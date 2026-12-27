"""F-010. Один синтетический QB, два процесса, часы в тиках. Запуск в отдельном Xvfb."""
from multiprocessing import Pipe, Process
from pathlib import Path
from time import monotonic, sleep

import gi

gi.require_version("Gdk", "3.0")
from gi.repository import Gdk

WAIT, QB, XB = "Pending", "Found fragment F010-Q", "Expired"
WIDTH, HEIGHT = 400, 120


def renderer(channel):
    gi.require_version("Gtk", "3.0")
    gi.require_version("WebKit2", "4.1")
    from gi.repository import GLib, Gtk, WebKit2

    window = Gtk.Window(title="F010")
    window.move(0, 0)
    window.set_default_size(WIDTH, HEIGHT)
    web = WebKit2.WebView()
    window.add(web)
    window.show_all()
    web.load_html(f'<p style="font:24px sans-serif">{WAIT}</p>', None)

    def dispatch():
        if not channel.poll():
            return True
        event = channel.recv()
        if event is None:
            Gtk.main_quit()
            return False
        if isinstance(event, tuple):
            text, vu, lease, guard = event
            channel.send("paused")
            now = channel.recv()  # Барьер между получением и первой записью в DOM.
            event = XB if guard and now >= min(vu, lease) else text
        script = f"document.querySelector('p').textContent = '{event}'"
        web.evaluate_javascript(script, -1, None, None, None, None, None)
        return True

    GLib.timeout_add(10, dispatch)
    Gtk.main()


def check(channel):
    gi.require_version("Atspi", "2.0")
    from gi.repository import Atspi

    def tree(node):
        yield node.get_name()
        if "Text" in node.get_interfaces():
            yield Atspi.Text.get_text(node, 0, -1)
        for i in range(node.get_child_count()):
            yield from tree(node.get_child_at_index(i))

    Gdk.init([])
    root = Gdk.get_default_root_window()
    samples = {}

    def observe(label):
        # Между показом и следующим событием нет других изменений DOM.
        end = monotonic() + 5
        while monotonic() < end:
            sleep(0.1)
            ax = " ".join(tree(Atspi.get_desktop(0)))
            if label not in ax or (label != QB and "F010-Q" in ax):
                continue
            image = Gdk.pixbuf_get_from_window(root, 0, 0, WIDTH, HEIGHT)
            pixels = image.get_pixels()
            if label not in samples:
                sleep(0.1)
                image = Gdk.pixbuf_get_from_window(root, 0, 0, WIDTH, HEIGHT)
                samples[label] = image.get_pixels()
                image.savev(str(Path(label + ".png")), "png", [], [])
            if pixels == samples[label]:
                return
        raise RuntimeError(f"screen or AT-SPI mismatch for {label!r}, tree={ax!r}")

    observe(WAIT)
    for label in (QB, XB):
        channel.send(label)
        observe(label)
    assert len(set(samples.values())) == 3
    for vu, lease in ((20, 30), (30, 20)):
        for now in (19, 20, 21):
            for guard in (False, True):
                channel.send(WAIT)
                observe(WAIT)
                assert 19 < min(vu, lease)
                channel.send((QB, vu, lease, guard))  # send в 19
                assert channel.poll(5) and channel.recv() == "paused"
                channel.send(now)
                expected = XB if guard and now >= 20 else QB
                observe(expected)
                channel.send(XB)  # Обработчик истечения в max(20, now).
                observe(XB)
                print(vu, lease, now, "guard" if guard else "fifo",
                      "screen+AT-SPI", expected, "->", XB)


if __name__ == "__main__":
    parent, child = Pipe()
    ui = Process(target=renderer, args=(child,), daemon=True)
    ui.start()
    try:
        check(parent)
    finally:
        parent.send(None)
        ui.join(3)
    assert ui.exitcode == 0
