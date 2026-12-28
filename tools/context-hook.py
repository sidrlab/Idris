#!/usr/bin/env -S python3 -I
# SPDX-License-Identifier: MPL-2.0
"""Claude Code hook: tell the agent that the context has reached a threshold, and what to do.

Runs on UserPromptSubmit and PostToolBatch (.claude/settings.json). PostToolBatch,
not PostToolUse: that one runs once per call, so parallel calls would repeat the message.
Started directly, not as `python3 FILE`: on a branch without this file python3 exits with 2,
which blocks the prompt, while a failed start does not.
Speaks once per threshold of AGENTS, «Граница сессии»; silent below the first one and in
subagents. A bare number, or one every few turns, would push the agent to hurry or to stop
in the middle of a proof, so each message says what to do and that there is no hurry. The size
is that of the request behind the latest answer, the same number as in the status line.
"""
import json
import mmap
import os
import pathlib
import sys
import tempfile

THRESHOLDS = [
    (200_000, 'Это справка, а не сигнал спешить: начатую часть шага доведи до конца в обычном порядке, '
              'проверки не сокращай, новую часть не начинай.'),
    (250_000, 'Остановись в ближайшей удобной точке: лемма закрыта, причина ошибки найдена, замечание '
              'рецензии разобрано или тупик чётко описан. Доказательство, отладку и разбор рецензии '
              'посередине не прерывай. Не спеши и проверки не сокращай.'),
    (300_000, 'Запиши состояние сейчас, даже посреди доказательства: текущая цель, что пробовали, '
              'что не вышло. Затем спроси владельца, продолжать ли в этой сессии.'),
]
KEYS = ('input_tokens', 'cache_creation_input_tokens', 'cache_read_input_tokens')


def lines_from_end(path):
    """Lines of a file, the last one first, without reading the whole file."""
    with open(path, 'rb') as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        end = len(data)
        while end > 0:
            start = data.rfind(b'\n', 0, end - 1) + 1
            yield data[start:end]
            end = start


def context_size(transcript):
    """Tokens in the context at the latest answer; 0 before the first one and after a compaction."""
    if not os.path.exists(transcript) or not os.path.getsize(transcript):
        return 0
    for line in lines_from_end(transcript):
        if b'"usage"' not in line and b'"compact_boundary"' not in line:
            continue
        try:
            entry = json.loads(line)
        except ValueError:  # a line still being written
            continue
        if entry.get('subtype') == 'compact_boundary':
            return 0
        if entry.get('type') == 'assistant' and not entry.get('isSidechain'):
            usage = entry['message'].get('usage') or {}
            size = sum(usage.get(k) or 0 for k in KEYS)
            if size:  # an API error is an answer of size 0
                return size
    return 0


def main():
    event = json.load(sys.stdin)
    if event.get('agent_id'):
        return
    size = context_size(event['transcript_path'])
    reached = [(limit, text) for limit, text in THRESHOLDS if size >= limit]
    # The threshold already told. A lost file only repeats the message once.
    told_file = pathlib.Path(os.environ.get('XDG_RUNTIME_DIR') or tempfile.gettempdir(),
                             f'idris-context-{event["session_id"]}')
    if not reached:
        told_file.unlink(missing_ok=True)
        return
    limit, text = reached[-1]
    if told_file.exists() and told_file.read_text() == str(limit):
        return
    told_file.write_text(str(limit))
    print(json.dumps({'hookSpecificOutput': {
        'hookEventName': event['hook_event_name'],
        'additionalContext': f'Контекст {size // 1000} тыс. токенов. {text} '
                             '(AGENTS, «Граница сессии»)'}}, ensure_ascii=False))


if __name__ == '__main__':
    main()
