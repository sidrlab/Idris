# ADR-0001: модульный монорепозиторий
Статус: proposed. Дата: 2026-11-29.
Решение: Rust core/server + Flutter client, модульный монолит, локальный SQLite, PostgreSQL. Интерфейсы для reader, search, AI, library gateway; платформенные зависимости за адаптерами.
Альтернативы: web/PWA (проще поставка, ограничения offline/reader), native per platform (дороже), microservices (неоправданная операционная сложность на старте), TypeScript server (проще набор команды, другой компромисс).
Причины: единый домен, тестируемость, производительность, переносимость. Риски: Flutter PDF/RTL, Rust FFI, доступ к внешним корпусам и AI стоимость. Утверждение после P0 spike с законным fixture; не фиксировать конкретные версии до проверки.
Последствия: contracts first, no speculative service sprawl, UI не зависит от внешних API напрямую.