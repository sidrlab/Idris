#!/usr/bin/env -S python3 -I
# SPDX-License-Identifier: MPL-2.0
"""Claude Code hook: refuse `sed -i` and `perl -pi` on the files of this folder.

Runs on PreToolUse of Bash (.claude/settings.json). When their pattern does not match, both
change nothing and exit with 0, so the agent goes on with a file it believes edited. The
instructions of Claude Code allow them, which is why a rule in AGENTS alone was not kept.
Refuses only what it is sure of: a file named in the command, inside this folder. A command it
cannot parse, a name in a variable, `find -exec` and `xargs` pass, and so do copies elsewhere.
A failure of the hook itself does not block the command.
"""
import json
import os
import pathlib
import re
import shlex
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
HEREDOC = re.compile(r'(?<!<)<<(?!<)(-?)\s*(["\']?)(\w+)\2')
SEPARATORS = set(';&|()\n')
# Words that may stand before the name of the command.
PREFIX = re.compile(r'\w+=|(?:sudo|env|command|time|nice|if|then|else|do|while|until|!|\{)$')
# Short options that take an argument: the rest of the word or the next word.
ARGUMENT = {'sed': 'efl', 'perl': 'eEIMmxFCD'}
REASON = ('{tool} -i по файлу проекта ({file}) отклонён: если образец не совпал, он молча ничего не '
          'меняет. Правь через Edit (файл сначала открыть через Read) или скриптом, который сначала '
          'проверяет все замены и только потом пишет файлы (AGENTS, «Чтение и вывод»).')


def without_heredocs(command):
    """The command without the bodies of its here-documents: they are data."""
    kept, ends = [], []
    for line in command.split('\n'):
        if ends:
            tabs, word = ends[0]
            if (line.lstrip('\t') if tabs else line) == word:
                ends.pop(0)
            continue
        kept.append(line)
        ends = [(m[1], m[3]) for m in HEREDOC.finditer(line)]
    return '\n'.join(kept)


def simple_commands(command):
    """The words of each simple command, in order."""
    text = re.sub(r'(?m)^\s*#.*$', '', without_heredocs(command)).replace('\\\n', ' ')
    lexer = shlex.shlex(text, posix=True, punctuation_chars=''.join(SEPARATORS))
    lexer.whitespace, lexer.whitespace_split, lexer.commenters = ' \t\r', True, ''
    words = []
    for token in lexer:
        if token and set(token) <= SEPARATORS:
            yield words
            words = []
        else:
            words.append(token)
    yield words


def edited_in_place(words):
    """The tool and the files that `words` edit in place; no files if they do not."""
    while words and PREFIX.match(words[0]):
        words = words[1:]
    tool = os.path.basename(words[0]) if words else ''
    if tool not in ARGUMENT:
        return tool, []
    in_place = script = False
    operands, rest = [], iter(words[1:])
    for word in rest:
        if word == '--':
            operands += rest
        elif word.startswith('--'):
            in_place |= word.startswith('--in-place')
            script |= word.startswith(('--expression', '--file'))
        elif word.startswith('-') and len(word) > 1:
            for at, letter in enumerate(word[1:], 2):
                if letter == 'i':  # what follows is the suffix of the backup
                    in_place = True
                    break
                if letter in ARGUMENT[tool]:
                    script |= letter in 'efE'
                    if at == len(word) and letter in 'efEl':
                        next(rest, None)
                    break
        else:
            operands.append(word)
    return tool, (operands if script else operands[1:]) if in_place else []


def refused(command, folder):
    """The reason to refuse `command` started in `folder`, or None."""
    for words in simple_commands(command):
        if words[:1] == ['cd'] and len(words) > 1:
            to = os.path.expanduser(words[1])
            # Unknown for a variable, for `cd -` and for a relative name after an unknown folder:
            # then the relative names of files say nothing.
            known = not set('$`') & set(to) and to != '-' and (folder or os.path.isabs(to))
            folder = os.path.join(folder or '/', to) if known else None
            continue
        tool, files = edited_in_place(words)
        for file in files:
            if '$' in file or '`' in file or (folder is None and not os.path.isabs(file)):
                continue
            path = pathlib.Path(folder or '/', os.path.expanduser(file)).resolve()
            if path.is_relative_to(ROOT):
                return REASON.format(tool=tool, file=path.relative_to(ROOT))
    return None


def main():
    event = json.load(sys.stdin)
    try:
        reason = refused(event['tool_input']['command'], event['cwd'])
    except ValueError:  # quotes that shlex cannot pair
        return
    if reason:
        print(json.dumps({'hookSpecificOutput': {
            'hookEventName': 'PreToolUse',
            'permissionDecision': 'deny',
            'permissionDecisionReason': reason}}, ensure_ascii=False))


if __name__ == '__main__':
    main()
