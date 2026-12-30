#!/usr/bin/env python3
"""Independent preprocessor oracle for zero-child blocks (spec 011 Plan B, task T063).

Joern exports some C blocks with real source text but no AST children. Two different
things look like that: a block whose content the preprocessor removes under this
configuration (`{ #ifdef USE_LINENOISE ... #endif }`, `{ VdbeComment((...)); }` with an
empty macro), which correctly translates as nothing, and a block whose statements the
parser dropped, which must stay a hole. This oracle tells them apart with the C
preprocessor (`cc -E`), never with the exporter's own output.

A block counts as DARK only if, under BOTH configurations below, the text between two
markers inserted around it preprocesses to nothing but whitespace, braces and `;`:
  joern-like  -undef -nostdinc, the analysis defines, the frontend's own predefined
              macros (--frontend-predefs), every project header directory, and empty
              stubs for headers the project does not contain (the frontend cannot see
              system headers either);
  host        the host compiler's defaults and real system headers, the same defines,
              empty stubs only for headers the host does not have (tcl.h, jni.h, ...).
Any failure (a marker lost or duplicated, cc error, text not found at the recorded line)
answers NOT dark. The answer is per block and keyed by its code digest, so a changed
block is never matched by a stale entry.

Usage:
  preprocess_oracle.py check <tree> <file> <startLine> <defines-file>...   one block
  preprocess_oracle.py batch <tree> <blocks.tsv> <out.json> <defines-file>... [--frontend-predefs NAME=V,...]
`blocks.tsv` comes from specs/011-.../tools/empty_blocks.sc (method, file, line, col,
base64 code). Defines files hold one NAME or NAME=VALUE per line ('#' comments).
"""
from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

ONLY_EMPTY = re.compile(r'[\s{};]*')


def read_defines(paths):
    out = []
    for p in paths:
        for line in Path(p).read_text().splitlines():
            line = line.strip()
            if line and not line.startswith('#'):
                out.append(line)
    return out


SOURCE_EXTS = (".c", ".h", ".in")


def tree_digest(tree: Path) -> str:
    """Digest of every C source/header (`*.c`, `*.h`, `*.in`) under `tree`: sha256 over the
    sorted lines `relpath<TAB>sha256(content)`. Fact tables carry it, and the compiler loads
    a table only when the tree it compiles has the same digest, so facts can never be
    applied to a different revision (or a differently prepared copy) of the sources."""
    files = sorted((p.relative_to(tree).as_posix(), p) for p in tree.rglob("*")
                   if p.is_file() and p.suffix in SOURCE_EXTS
                   and not any(part.startswith(".") for part in p.relative_to(tree).parts))
    lines = [f"{rel}\t{hashlib.sha256(p.read_bytes()).hexdigest()}\n" for rel, p in files]
    return hashlib.sha256("".join(lines).encode()).hexdigest()


def project_include_dirs(tree: Path):
    dirs = sorted({str(p.parent) for p in tree.rglob('*.h')})
    return dirs


def system_header_names(tree: Path):
    names = set()
    pat = re.compile(r'^\s*#\s*include\s*<([^>]+)>', re.M)
    for p in list(tree.rglob('*.c')) + list(tree.rglob('*.h')):
        try:
            names.update(pat.findall(p.read_text(errors='replace')))
        except OSError:
            pass
    return names


def make_stubs(names, stubdir: Path):
    for n in names:
        f = stubdir / n
        f.parent.mkdir(parents=True, exist_ok=True)
        f.touch()


def host_missing(names, stubdir: Path):
    """Stubs only for headers the host compiler cannot find."""
    missing = []
    for n in sorted(names):
        probe = subprocess.run(['cc', '-E', '-x', 'c', '-'], input=f'#include <{n}>\n',
                               capture_output=True, text=True)
        if probe.returncode != 0:
            missing.append(n)
    make_stubs(missing, stubdir)
    return missing


def locate(text: str, line: int, code: str):
    """Offset of `code` starting on 1-based `line`, or None."""
    starts = [0] + [m.end() for m in re.finditer('\n', text)]
    if line < 1 or line > len(starts):
        return None
    lo = starts[line - 1]
    hi = starts[line] if line < len(starts) else len(text)
    i = text.find(code, lo)
    return i if 0 <= i < hi else None


def preprocess(src_text, file_dir, args, tmp: Path, tag):
    copy = tmp / f'probe_{tag}.c'
    copy.write_text(src_text)
    cmd = ['cc', '-E', '-P', '-w', *args[0], '-I', file_dir, *[x for d in args[1] for x in ('-I', d)],
           *args[2], str(copy)]
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.stdout if p.returncode == 0 else None


def judge(out, bid):
    if out is None:
        return None, 'preprocessor failed'
    b, e = f'__AFB_{bid}__', f'__AFE_{bid}__'
    if out.count(b) != 1 or out.count(e) != 1:
        return None, 'marker lost or duplicated (inactive region or macro argument)'
    inner = out[out.index(b) + len(b):out.index(e)]
    if ONLY_EMPTY.fullmatch(inner):
        return True, 'preprocesses to nothing'
    return False, 'non-empty after preprocessing: ' + ' '.join(inner.split())[:80]


def run_file(tree: Path, rel: str, blocks, defines, predefs, incdirs, stub_all: Path, stub_host: Path, tmp: Path):
    path = tree / rel
    text = path.read_text(errors='replace')
    inserts = []
    results = {}
    for bid, (line, code) in blocks.items():
        at = locate(text, line, code)
        if at is None:
            results[bid] = (False, 'block text not found at recorded line')
            continue
        inserts.append((at, f'\n__AFB_{bid}__\n'))
        inserts.append((at + len(code), f'\n__AFE_{bid}__\n'))
    marked = text
    for at, s in sorted(inserts, reverse=True):
        marked = marked[:at] + s + marked[at:]
    dflags = ['-D' + d for d in defines]
    joern = preprocess(marked, str(path.parent),
                       (['-undef', '-nostdinc', *dflags, *['-D' + p for p in predefs]], incdirs, ['-I', str(stub_all)]),
                       tmp, 'j')
    host = preprocess(marked, str(path.parent), (dflags, incdirs, ['-idirafter', str(stub_host)]), tmp, 'h')
    for bid in blocks:
        if bid in results:
            continue
        j, jw = judge(joern, bid)
        h, hw = judge(host, bid)
        dark = bool(j and h)
        why = jw if dark else (f'joern-like: {jw}' if not j else f'host: {hw}')
        results[bid] = (dark, why)
    return results


def batch(tree: Path, tsv: Path, out: Path, defines, predefs):
    tree = tree.resolve()
    by_file = defaultdict(dict)
    meta = {}
    for n, row in enumerate(tsv.read_text().splitlines()):
        method, fname, line, _col, b64 = row.split('\t')
        code = base64.b64decode(b64).decode('utf-8', errors='replace')
        f = Path(fname)
        if f.is_absolute():
            try:
                rel = str(f.resolve().relative_to(tree))
            except ValueError:
                # The CPG was built from another copy of the same tree: keep the path from
                # the first directory that exists under this tree.
                parts = f.parts
                rel = next((str(Path(*parts[i:])) for i in range(1, len(parts))
                            if (tree / Path(*parts[i:])).is_file()), None)
        else:
            rel = fname
        if rel is None or not (tree / rel).is_file():
            continue
        dup = next((k for k, v in by_file[rel].items() if v == (int(line), code)), None)
        if dup is not None:
            # The same block reached from two methods (the file's `<global>` and its own).
            if meta[dup][2] == '<global>':
                meta[dup] = meta[dup][:2] + (method,) + meta[dup][3:]
            continue
        by_file[rel][n] = (int(line), code)
        meta[n] = (rel, int(line), method, hashlib.sha256(code.encode()).hexdigest())
    incdirs = project_include_dirs(tree)
    names = system_header_names(tree)
    table = {}
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        stub_all, stub_host = tmp / 'stub_all', tmp / 'stub_host'
        stub_all.mkdir(); stub_host.mkdir()
        make_stubs(names, stub_all)
        missing = host_missing(names, stub_host)
        for rel, blocks in sorted(by_file.items()):
            for bid, (dark, why) in run_file(tree, rel, blocks, defines, predefs, incdirs,
                                             stub_all, stub_host, tmp).items():
                rel_, line, method, digest = meta[bid]
                table[f'{rel_}:{line}'] = {'dark': dark, 'codeSha256': digest, 'method': method, 'why': why}
    doc = {
        '_provenance': {
            'producer': 'scripts/preprocess_oracle.py batch',
            'oracle': 'cc -E (two configurations: joern-like -undef -nostdinc, and host); dark only if both agree',
            'cc': subprocess.run(['cc', '--version'], capture_output=True, text=True).stdout.splitlines()[0],
            'defines': defines, 'frontendPredefs': predefs,
            'hostMissingHeaders': missing,
            'blocks': len(table), 'dark': sum(1 for v in table.values() if v['dark']),
            'treeDigest': tree_digest(tree),
        },
        'blocks': dict(sorted(table.items())),
    }
    out.write_text(json.dumps(doc, indent=1) + '\n')
    print(f"{len(table)} blocks, {doc['_provenance']['dark']} dark -> {out}")


def main(argv):
    if len(argv) < 2:
        print(__doc__); return 2
    predefs = []
    if '--frontend-predefs' in argv:
        i = argv.index('--frontend-predefs')
        predefs = [x for x in argv[i + 1].split(',') if x]
        del argv[i:i + 2]
    if argv[1] == 'batch' and len(argv) >= 5:
        batch(Path(argv[2]), Path(argv[3]), Path(argv[4]), read_defines(argv[5:]), predefs)
        return 0
    if argv[1] == 'check' and len(argv) >= 5:
        tree, rel, line = Path(argv[2]).resolve(), argv[3], int(argv[4])
        text = (tree / rel).read_text(errors='replace')
        start = sum(len(l) + 1 for l in text.split('\n')[:line - 1])
        brace = text.find('{', start)
        depth, i = 0, brace
        while i < len(text):
            depth += {'{': 1, '}': -1}.get(text[i], 0)
            if depth == 0:
                break
            i += 1
        code = text[brace:i + 1]
        tsv = Path(tempfile.mkstemp(suffix='.tsv')[1])
        tsv.write_text('\t'.join(['?', rel, str(text[:brace].count('\n') + 1), '0',
                                  base64.b64encode(code.encode()).decode()]) + '\n')
        out = Path(tempfile.mkstemp(suffix='.json')[1])
        batch(tree, tsv, out, read_defines(argv[5:]), predefs)
        print(json.dumps(json.loads(out.read_text())['blocks'], indent=1))
        return 0
    print(__doc__); return 2


if __name__ == '__main__':
    sys.exit(main(list(sys.argv)))
