"""Один QB уже получен по Π₁. Ядро приняло запрещающую Π₂ до всех событий."""
from itertools import permutations


def frames(order, mode, current=2):
    job = 1
    known = 1
    visible = notified = False
    block = None
    observations = set()
    for event in order:
        if event == "N":  # UI обработал уведомление и очистил блок
            notified = True
            known = current
            block = None
        elif event == "D":  # завершилась отложенная работа с уже полученным QB
            if mode == "clear" or job == known:
                block = job
        elif event == "R":  # открываем экран, до этого кадры не наблюдаемы
            if mode == "sync":
                known = current  # успешная сверка с ядром до открытия
                if block != known:
                    block = None
            visible = True

        if visible and block == job:
            observations.add("after" if notified else "before")
    return observations


if __name__ == "__main__":
    orders = ["".join(p) for p in permutations("NDR")]
    for mode in ("clear", "guard", "sync"):
        before, after = [
            sorted(o for o in orders if phase in frames(o, mode))
            for phase in ("before", "after")
        ]
        print(mode, "before", before, "after", after)
        assert before == ([] if mode == "sync" else ["DRN", "RDN"])
        assert after == (["NDR", "NRD", "RND"] if mode == "clear" else [])
    # Без смены политики контрольные варианты всё ещё показывают разрешённый QB.
    for mode in ("guard", "sync"):
        for order in ("RD", "DR"):
            assert frames(order, mode, current=1) == {"before"}
