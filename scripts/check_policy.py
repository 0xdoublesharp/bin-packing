#!/usr/bin/env python3
"""Check versioned paths and reachability without scanning build directories."""
from pathlib import Path, PurePosixPath
import os
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit


def archive_path(name):
    path = PurePosixPath(name.casefold())
    for folder in path.parts[:-1]:
        if set(re.split(r'[^a-z0-9]+', folder)) & {'plan', 'plans', 'archive', 'archives', 'archived'}:
            return True
    return (path.suffix in {'.md', '.mdx', '.mdc', '.markdown'} and
            bool(re.search(r'(^|[._-])(plan|plans|archive|archives|archived)$', path.stem)))


def guidance(name):
    path = PurePosixPath(name.casefold())
    return (path.suffix in {'.md', '.mdx', '.mdc', '.markdown', '.rules'} or
            path.name in {'.cursorrules', '.windsurfrules', '.editorconfig'} or
            any(d in path.parts for d in ('.agents', '.claude', '.cursor', '.codex', 'skills')))


def errors(files):
    """Accept repository-relative names mapped to text, with None for non-documents."""
    failures = [f'{p}: keep plans and archives out of Git' for p in files if archive_path(p)]
    pages = {p: text for p, text in files.items() if text is not None}
    seen = set()
    pending = ['README.md', 'AGENTS.md']
    while pending:
        page = pending.pop()
        if page in seen:
            continue
        if page not in pages:
            failures.append(f'missing {page}')
            continue
        seen.add(page)
        prose = re.sub(r'^```.*?^```[^\n]*', '', pages[page], flags=re.M | re.S)
        for link in re.findall(r'\]\(([^\s)]+)', prose):
            url = urlsplit(link.strip('<>'))
            if url.scheme or url.netloc or not url.path:
                continue
            dest = os.path.normpath(os.path.join(os.path.dirname(page), unquote(url.path)))
            if dest not in files:
                failures.append(f'{page}: missing tracked target {dest}')
            elif dest in pages:
                pending.append(dest)
    for page in sorted(pages.keys() - seen):
        if not page.startswith(('.github/ISSUE_TEMPLATE/', '.github/pull_request_template.')):
            failures.append(f'{page}: unreachable from README.md or AGENTS.md')
    return failures


def main():
    root = Path(os.environ.get('BIN_PACKING_SOURCE') or Path(__file__).resolve().parents[1])
    names = subprocess.check_output(['git', 'ls-files', '-z'], cwd=root).decode().split('\0')
    files = {p: (root / p).read_text() if guidance(p) else None for p in names if p}
    failures = errors(files)
    for error in failures:
        print(error, file=sys.stderr)
    return int(bool(failures))


if __name__ == '__main__':
    sys.exit(main())
