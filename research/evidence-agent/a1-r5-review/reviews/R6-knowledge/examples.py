"""Синтетические расчёты R6. Здесь нет реализации gate, V4, Unicode или PDF."""


def shared_quote():
    text = 'Гость сказал «Вход открыт». Автор возразил. Позже автор написал «Вход открыт» при условии записи.'
    words = 'Вход открыт'
    positions = text.index(words), text.rindex(words)
    assert positions[0] != positions[1]
    # На одной странице все поля библиографической ссылки ADR-0013 одинаковы.
    reference = ('А', 'Книга', 'Издатель', 2030, 1, 2, 'Библиотека', 'https://example.invalid/2')
    shares = [(text[i:i + len(words)], reference) for i in positions]
    assert shares[0] == shares[1]
    print('R6-01', positions, len(words), 'same share')


def page_number():
    pages = ('A', 'B', 'C')

    def pdf(number):
        return pages[number - 1] if 1 <= number <= len(pages) else None

    assert [pdf(i + 1) for i in range(len(pages))] == list(pages)
    direct = [pdf(i) for i in range(len(pages))]
    assert direct == [None, 'A', 'B']
    print('R6-02', direct, 'instead of', list(pages))


def target_text():
    # TS7 для фиксированного разбиения. Границы исходника заданы как посылка.
    source = 'لا تفتح'
    spans = [(0, 3), (3, 4)]
    assert [source[i:i+n] for i, n in spans] == ['لا ', 'تفتح']
    assert [p for i, n in spans for p in range(i, i+n)] == list(range(len(source)))

    def admissible_target(s):
        return bool(s) and all(
            not (0xD800 <= ord(c) <= 0xDFFF or 0x202A <= ord(c) <= 0x202E
                 or 0x2066 <= ord(c) <= 0x2069) for c in s)

    first = ['Не', ' ', '\u200e', '', '\u202e']
    assert admissible_target('открывай')
    passed = list(map(admissible_target, first))
    assert passed == [True, True, True, False, False]
    print('R6-03', passed)


def historical_reason():
    # Два объекта, только citation. Нет отзывов, Deny и иных совпадающих правил.
    windows = {'A': (0, 30), 'B': (10, 30)}

    def decision(obj, time):
        start, end = windows[obj]
        return ('DQ', end) if start <= time < end else ('DW', 'permission_unknown')

    saved, fresh = [[decision(obj, t) for obj in windows] for t in (9, 10)]
    assert saved[1] == ('DW', 'permission_unknown')
    assert fresh[0] == saved[0] == fresh[1] == ('DQ', 30)
    # Только проверка сроков V1. Остальные проверки предполагаются успешными.
    assert all(10 < vu for kind, vu in saved if kind == 'DQ')
    print('R6-04', saved, 'vs', fresh)


if __name__ == '__main__':
    shared_quote()
    page_number()
    target_text()
    historical_reason()
