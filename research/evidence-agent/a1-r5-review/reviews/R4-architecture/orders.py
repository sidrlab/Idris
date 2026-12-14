"""R4. Порядки событий для одного QB и одного показа при смене права.

check — успешная проверка в транзакции показа после выпуска.
send — постановка в IPC под мьютексом. publish — новая Cur с Deny.
expire — граница vu по старой Cur. Время монотонно.
draw — первая попытка отрисовки сообщения. Предполагаем раздельную
доставку текста и уведомления, затем отдельно ограничиваем её FIFO.
"""

from itertools import permutations


def schedules():
    events = "check commit send publish notify expire draw".split()
    for order in permutations(events):
        at = order.index
        if (at("check") < at("commit") < at("send") < at("draw")
                and at("check") < at("expire")
                and at("send") < at("publish") < at("notify")):
            yield order


def main():
    orders = list(schedules())
    print("orders", len(orders))
    cases = {
        "publication_inside_lock": "commit publish send",
        "expired_before_send": "commit expire send",
        "expired_in_queue": "send expire draw publish",
        "notice_before_old_draw": "notify draw expire",
        "fifo_late_notice": "publish draw notify expire",
    }
    for name, sequence in cases.items():
        matches = []
        for order in orders:
            positions = [order.index(event) for event in sequence.split()]
            if positions == sorted(positions):
                matches.append(order)
        print(name, len(matches), *matches[:1])


if __name__ == "__main__":
    main()
