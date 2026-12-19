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
    return (path.suffix in {'.md', '.mdx', '.mdc', '.markdown', '.rules', '.instructions',
                            '.rst', '.adoc'} or
            path.name in {'.cursorrules', '.windsurfrules', '.editorconfig'} or
            any(d in path.parts for d in ('.agents', '.claude', '.cursor', '.codex',
                                          '.windsurf', '.vscode', 'skills')))


def errors(files):
    """Accept repository-relative names mapped to text, with None for non-documents."""
    failures = [f'{p}: keep plans and archives out of Git' for p in files if archive_path(p)]
    pages = {p: text for p, text in files.items() if text is not None}
    if len(pages.get('AGENTS.md', '').encode()) > 1024:
        failures.append('AGENTS.md exceeds the 1 KiB router budget')
    # Registry pages must each stand alone, including examples and absolute image URLs.
    registry = {'crates/bin-packing/README.md', 'bindings/node/README.md', 'bindings/wasm/README.md'}
    if sum(len(pages.get(name, '').encode()) for name in registry) > 8 * 1024:
        failures.append('registry READMEs exceed 8 KiB')
    if sum(len(text.encode()) for name, text in pages.items() if name not in registry) > 16 * 1024:
        failures.append('tracked guidance exceeds 16 KiB')
    folders = {str(d) for p in files for d in PurePosixPath(p).parents}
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
        links = re.findall(r'\]\(([^\s)]+)', prose)
        links += re.findall(r'^\[[^]]+\]:\s*(\S+)', prose, re.M)
        for link in links:
            url = urlsplit(link.strip('<>'))
            if url.scheme or url.netloc or not url.path:
                continue
            dest = os.path.normpath(os.path.join(os.path.dirname(page), unquote(url.path)))
            if dest in folders:
                dest = dest + '/README.md' if dest + '/README.md' in pages else dest
            if dest not in files and dest not in folders:
                failures.append(f'{page}: missing tracked target {dest}')
            elif dest in pages:
                pending.append(dest)
    for page in sorted(pages.keys() - seen):
        if not page.startswith(('.github/ISSUE_TEMPLATE/', '.github/pull_request_template.')):
            failures.append(f'{page}: unreachable from README.md or AGENTS.md')
    return failures


def load_tracked_files(root, names):
    """Read tracked guidance files, skipping missing working-tree and binary files."""
    files = {}
    for name in filter(None, names):
        path = root / name
        if guidance(name) and path.is_symlink():
            raise ValueError(f'{name}: guidance must be a regular file')
        if not path.is_file():
            continue
        if guidance(name):
            try:
                files[name] = path.read_text(encoding='utf-8')
            except UnicodeDecodeError:
                continue
        else:
            files[name] = None
    return files


def main():
    root = Path(os.environ.get('BIN_PACKING_SOURCE') or Path(__file__).resolve().parents[1])
    names = subprocess.check_output(['git', 'ls-files', '-z'], cwd=root).decode().split('\0')
    try:
        files = load_tracked_files(root, names)
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    failures = errors(files)
    for error in failures:
        print(error, file=sys.stderr)
    return int(bool(failures))


if __name__ == '__main__':
    sys.exit(main())
