// SPDX-License-Identifier: MPL-2.0
// Everything the interface says. The table of docs/specs/quote-path-examples.md, «Надписи», has
// the words for the answers.

export const words = {
  // What a block is; it stands before the block (docs/specs/quote-path.md, «Интерфейс», 5).
  results: "Результаты поиска, ещё не цитаты",
  found: "Найденный фрагмент",
  picture: "Страница источника",
  withheld: "Отказ",
  unavailable: "Недоступно",

  // Actions.
  quote: "Открыть цитату",
  more: "Показать ещё",
  back: "Назад",
  openPage: "Открыть страницу",
  copy: "Копировать с источником",
  withoutPage: "Показать без страницы",
  previous: "Предыдущая",
  next: "Следующая",
  again: "Повторить",
  newKey: "Создать новый ключ",

  // What is going on.
  searching: "Поиск идёт…",
  quoting: "Цитата проверяется…",
  drawing: "Страница рисуется…",
  copying: "Цитата копируется…",
  copied: "Цитата с источником скопирована.",
  notCopied: "Скопировать не удалось. Попробуйте ещё раз.",
  replacing: "Создаётся новый ключ…",
  expired: "Срок показа вышел, проверяется заново.",
  nothing: "Ничего не найдено.",
  noTexts: "На устройстве нет ни одного текста.",
};

const revoked = "Права на этот текст отозваны.";
const denied = "Права на этот текст не разрешают его показать.";
const unknown = "Нет сведений, что этот текст разрешено показать.";
const stale = "Срок сведений о правах истёк. Обновите Idris.";

const reasons: Record<string, string> = {
  permission_revoked: revoked,
  revoked,
  permission_denied: denied,
  denied,
  permission_unknown: unknown,
  unknown,
  stale_policy: stale,
  stale,
  unverified_page: "Страница этой цитаты не подтверждена.",
  starting: "Idris запускается: проверяются права на тексты.",
  closed: "Показ закрыт, пока не проверены права. Обновите или перезапустите Idris.",
  busy: "Idris уже открыт. Закройте это окно.",
  database:
    "Не удалось открыть данные Idris. Проверьте, что установлена последняя версия Idris и на диске есть место.",
  clock: "Часы устройства отстают. Проверьте дату и время.",
  missing: "Этого текста на устройстве больше нет.",
  query: "Запрос пуст или слишком длинен.",
  place: "Это место нельзя процитировать.",
  no_page: "Для этой страницы нет подтверждённой связи с текстом.",
  pdf: "Страницу не удалось нарисовать.",
  // On Android there is nothing for the user to open or to make.
  key_unavailable: navigator.userAgent.includes("Android")
    ? "Нет доступа к хранилищу ключей системы. Попробуйте ещё раз, затем перезапустите Idris."
    : "Нет доступа к хранилищу ключей системы. Откройте его, а если его нет — создайте (GNOME Keyring, KWallet). Если оно открыто, перезапустите Idris.",
  key_lost:
    "Ключ, которым Idris подписывает цитаты, утрачен. Можно создать новый: сохранённые цитаты будут проверены и подписаны заново.",
  failed: "Внутренняя ошибка. Содержимое не показано.",
};

/** The words for the name of a reason. Those without words of their own are the gate's. */
export function reason(name: string): string {
  return reasons[name] ?? `Цитату проверить не удалось. Код: ${name}`;
}

export function count(fragments: number): string {
  return `Фрагментов: ${fragments}`;
}

/** The page of the file from 1, and the printed numbers, each isolated: they may be letters. */
export function page(at: { page: number; labels: string[] }): string {
  const printed = at.labels.map((label) => `\u2068${label}\u2069`).join(", ");
  return `Страница файла ${at.page + 1}${printed && `, печатный номер ${printed}`}`;
}
