#!/usr/bin/env python3
"""Validate local links or render an on-demand API reference from the workspace."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


def markdown_files(root):
    """Visit package and repository documentation."""
    return sorted(set(root.glob('*.md')) | set(root.glob('bindings/*/README.md'))
                  | set(root.glob('crates/*/README.md'))
                  | set(root.glob('docs/**/*.md')) | set(root.glob('.github/**/*.md')))


def headings(text):
    """GitHub-style heading anchors, including suffixes for duplicate headings."""
    text = re.sub(r'^```[^\n]*\n.*?^```\s*$', '', text, flags=re.M | re.S)
    anchors, counts = set(), {}
    for title in re.findall(r'^#{1,6}\s+(.+?)\s*#*$', text, re.M):
        title = re.sub(r'\[([^]]+)\]\([^)]*\)', r'\1', title)
        slug = re.sub(r'[^\w\- ]', '', title.lower()).replace(' ', '-')
        count = counts.get(slug, 0)
        anchors.add(f'{slug}-{count}' if count else slug)
        counts[slug] = count + 1
    return anchors


def own_blob_path(repository):
    """Match this repository's GitHub blob paths; the owner follows Cargo's `repository`."""
    location = urlsplit(repository or '')
    if location.netloc != 'github.com':
        return None
    return re.compile(re.escape(location.path.rstrip('/')) + r'/blob/(main|v\d+\.\d+\.\d+)/(.*)')


def local_link_errors(root):
    """Check inline/reference links and Markdown anchors without fetching the web."""
    errors = []
    resolved_root = root.resolve()
    cargo = root / 'Cargo.toml'
    package = tomllib.loads(cargo.read_text())['workspace']['package'] if cargo.exists() else {}
    version = package.get('version')
    own_blob = own_blob_path(package.get('repository'))
    for page in markdown_files(root):
        text = page.read_text()
        # Fenced source examples can contain Markdown-like text that is not a link.
        prose = re.sub(r'^```[^\n]*\n.*?^```\s*$', '', text, flags=re.M | re.S)
        links = re.findall(r'!?\[[^]\n]*\]\(([^\s)]+)(?:\s+"[^"]*")?\)', prose)
        links += re.findall(r'^\[[^]]+\]:\s*(\S+)', prose, re.M)
        for raw in links:
            target = urlsplit(raw.strip('<>'))
            own = own_blob.fullmatch(target.path) if own_blob else None
            if target.netloc == 'github.com' and own:
                if own[1] not in {'main', f'v{version}'}:
                    errors.append(
                        f'{page.relative_to(root)}: stale repository version link {raw} '
                        f'(expected main or v{version})'
                    )
                    continue
                target = target._replace(scheme='', netloc='', path=own[2])
                destination = root / unquote(target.path)
            else:
                destination = page.parent / unquote(target.path) if target.path else page
            if target.scheme or target.netloc:
                continue
            if target.path.startswith('/'):
                errors.append(f'{page.relative_to(root)}: nonportable absolute local link {raw}; use a code path for external evidence')
                continue
            if not destination.resolve().is_relative_to(resolved_root):
                errors.append(f'{page.relative_to(root)}: local link escapes repository {raw}')
                continue
            if not destination.exists():
                errors.append(f'{page.relative_to(root)}: missing {raw}')
            elif target.fragment and destination.suffix == '.md':
                anchor = unquote(target.fragment)
                if anchor not in headings(destination.read_text()):
                    errors.append(f'{page.relative_to(root)}: missing anchor {raw}')
    return errors


def pinned_version_errors(root):
    """Keep release facts in the notes and manifests, where each release updates them."""
    pinned = re.compile(r'\d+\.\d+\.\d+|(?<=\w)@[\^~]?\d|\b(?:Rust|Node(?:\.js)?) v?\d+')
    # Subfolders of docs can hold drafts that name a release.
    drafts = set(root.glob('docs/*/**/*.md'))
    return [f'{page.relative_to(root)}:{number}: move version {match[0]!r} to the release notes'
            for page in markdown_files(root) if page not in drafts
            for number, line in enumerate(page.read_text().splitlines(), 1)
            for match in [pinned.search(line)] if match]


def functions(path):
    return set(re.findall(r'^export (?:declare )?function (\w+)\(', path.read_text(), re.M))


def rust_defaults(root):
    command = ['cargo', 'run', '--quiet', '-p', 'bin-packing', '--example',
               'doc_reference', '--all-features', '--locked']
    if (root / '.scratch.json').exists() and os.environ.get('BIN_PACKING_SCRATCH_ACTIVE') != '1':
        command = [sys.executable, '-B', 'scripts/scratch.py', 'run', *command]
    output = subprocess.check_output(command, cwd=root, text=True)
    # The Scratch wrapper writes its build location before the JSON line.
    return json.loads(output.splitlines()[-1])


def wasm_import_table(wasm):
    lines = ['| Import | Target / initialization |', '| --- | --- |']
    for key, value in wasm['exports'].items():
        if not isinstance(value, dict) or 'types' not in value:
            continue
        path = wasm['name'] + ('' if key == '.' else key[1:])
        flavor = 'web: await init()' if key.endswith('/web') else (
            'nodejs: synchronous' if key.endswith('/nodejs') else 'bundler: WASM ESM support')
        lines.append(f'| `{path}` | {flavor} |')
    return '\n'.join(lines)


def render_reference(root, defaults):
    workspace = tomllib.loads((root / 'Cargo.toml').read_text())['workspace']['package']
    core = tomllib.loads((root / 'crates/bin-packing/Cargo.toml').read_text())
    toolchain = tomllib.loads((root / 'rust-toolchain.toml').read_text())['toolchain']
    node = json.loads((root / 'bindings/node/package.json').read_text())
    wasm = json.loads((root / 'bindings/wasm/package.json').read_text())
    workflow = (root / '.github/workflows/checks.yml').read_text()
    ci_tools = {}
    for name in ['DOCS_TYPESCRIPT_VERSION', 'DOCS_PLAYWRIGHT_VERSION', 'NODE_VERSION']:
        value = re.search(r'^  ' + name + r': "([^"]+)"$', workflow, re.M)
        if value is None:
            raise ValueError(f'Missing explicit CI tool version: {name}')
        ci_tools[name] = value[1]
    runner = re.search(r'^  wasm:\n.*?^    runs-on: ([^\n]+)$', workflow, re.M | re.S)
    if runner is None:
        raise ValueError('Missing explicit WASM/browser CI runner')
    lines = ['# Generated package reference', '',
             '## Release and tools', '',
             '| Fact | Source value |', '| --- | --- |',
             f'| Workspace / npm version | `{workspace["version"]}` |',
             f'| Minimum Rust version | `{workspace["rust-version"]}` |',
             f'| Pinned Rust toolchain | `{toolchain["channel"]}` |',
             f'| Native Node engine | `{node["engines"]["node"]}` |',
             f'| WASM Node engine | `{wasm["engines"]["node"]}` |',
             f'| CI Node version | `{ci_tools["NODE_VERSION"]}` |',
             f'| CI TypeScript | `{ci_tools["DOCS_TYPESCRIPT_VERSION"]}` |',
             f'| CI Playwright | `{ci_tools["DOCS_PLAYWRIGHT_VERSION"]}` |',
             f'| CI browser runner | `{runner[1]}` |', '',
             '## Cargo features', '', '| Feature | Enables |', '| --- | --- |']
    for name, values in core['features'].items():
        lines.append(f'| `{name}` | ' + (', '.join(f'`{value}`' for value in values) or 'No additional features') + ' |')
    lines += ['', '## Native package targets', '']
    lines += [f'- `{target}`' for target in node['napi']['targets']]
    lines += ['', '## WASM imports', '', wasm_import_table(wasm)]
    sources = [('Native', 'bindings/node/wrapper.d.ts'),
               ('Combined WASM', 'bindings/wasm/types/bin_packing_wasm.d.ts'),
               ('1D WASM', 'bindings/wasm/types/one_d.d.ts'),
               ('2D WASM', 'bindings/wasm/types/two_d.d.ts'),
               ('3D WASM', 'bindings/wasm/types/three_d.d.ts'),
               ('Irregular WASM', 'bindings/wasm/types/irregular.d.ts')]
    exports = [(name, functions(root / path)) for name, path in sources]
    lines += ['', '## Declared object and JSON APIs', '',
              'Web initialization helpers are additional to the functions below.', '',
              '| Function | ' + ' | '.join(name for name, _ in exports) + ' |',
              '| --- | ' + ' | '.join('---' for _ in exports) + ' |']
    for name in sorted(set().union(*(names for _, names in exports))):
        lines.append(f'| `{name}` | ' + ' | '.join('Yes' if name in names else '—' for _, names in exports) + ' |')
    lines += ['', '## Serialized Rust defaults', '',
              'Run the `doc_reference` example for machine-readable JSON.', '']
    for name, value in sorted(defaults.items()):
        lines += [f'### {name}', '', '```json', json.dumps(value, indent=2, sort_keys=True), '```', '']
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reference', action='store_true', help='Print the current API and defaults')
    args = parser.parse_args()
    if args.reference:
        print(render_reference(ROOT, rust_defaults(ROOT)))
        return 0
    failures = local_link_errors(ROOT) + pinned_version_errors(ROOT)
    for error in failures:
        print(error, file=sys.stderr)
    return int(bool(failures))


if __name__ == '__main__':
    sys.exit(main())
