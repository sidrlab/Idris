"""F-012. One revision, matching Allow rules only, no revocations."""
until = dict(storage=30, index=15, cache=30, acquisition=30, offline=30)
fresh_end = 40


def allow(op, t):
    return 0 <= t < until[op]


def lease(op, t):
    return min([fresh_end] + [b for b in (0, until[op]) if b > t])


def trace(timers, restart):
    # Import at 10. A startup invokes cleanup even with unchanged Cur.
    assert allow("storage", 10) and allow("index", 10)
    text = rows = True
    wake = {lease(op, 10) for op in timers}
    if restart:
        wake.add(15)
    for t in (15, 30):
        if t in wake:
            text = text and allow("storage", t)
            rows = rows and text and allow("index", t)
        # Eligibility only. No search request is sent.
        assert not all(allow(op, t) for op in ("offline", "storage", "index"))
        print("+".join(timers), restart, t, t in wake, text, rows)
        if t == 15:
            assert text and rows == (not restart and "index" not in timers)
        else:
            assert not text and not rows


print("timers restart t cleanup text rows")
for timers in (("storage",), ("storage", "index")):
    for restart in (False, True):
        trace(timers, restart)
