#!/usr/bin/env python3
"""The C compiler's value of names the exporter found no definition for.

Usage: scripts/const_probe.py <tree> <requests.json> <out/layout/constants.json> <defines-file>...

<requests.json> is the `factRequests` list of an export's `.meta.json`; only `constant`
requests (file, code = the name) are read. Each file is compiled for this machine with its
real system headers, plus any directory in `AUTOFORM_CONST_INCLUDE` (colon separated, for
headers such as tcl.h). A header found nowhere is replaced by an empty one. `sqlite3.h`
is taken from `sqlite.h.in` when the tree has only the template.

A name gets an answer only if it is an integer constant expression of an integer type where
the file ends. Spelling correction is off, so an unknown name is never answered with a
similar one. The values are those of the platform this runs on, which is recorded.
"""
from __future__ import annotations

import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from layout_probe import CLANG, read_defines, rel_in_tree
from preprocess_oracle import project_include_dirs, tree_digest

TAGS = {"int": ("i32", True, 32), "unsigned int": ("u32", False, 32),
        "long": ("i64", True, 64), "unsigned long": ("u64", False, 64),
        "long long": ("i64", True, 64), "unsigned long long": ("u64", False, 64)}
QUOTED = re.compile(r'^\s*#\s*include\s*"([^"]+)"', re.M)
ANGLED = re.compile(r'^\s*#\s*include\s*<([^>]+)>', re.M)


def missing_header_stubs(tree: Path, stubs: Path):
    """An empty file for every included header, so a missing one does not end the compile.
    The directory is searched last, so any real header wins."""
    for p in list(tree.rglob("*.c")) + list(tree.rglob("*.h")):
        text = p.read_text(errors="replace")
        for name in QUOTED.findall(text) + ANGLED.findall(text):
            f = stubs / name
            if ".." not in Path(name).parts and not Path(name).is_absolute():
                f.parent.mkdir(parents=True, exist_ok=True)
                f.touch()


def compile_flags(tree: Path, work: Path, defines, extra):
    """Flags that parse the tree's files with this machine's headers; see the module doc."""
    stubs, generated = work / "stubs", work / "generated"
    stubs.mkdir()
    generated.mkdir()
    missing_header_stubs(tree, stubs)
    template = sorted(tree.rglob("sqlite.h.in"))
    if template and not list(tree.rglob("sqlite3.h")):
        shutil.copyfile(template[0], generated / "sqlite3.h")
    incdirs = [str(generated), *project_include_dirs(tree), *extra]
    return ["-fsyntax-only", "-w", "-ferror-limit=0", "-fno-spell-checking",
            *["-D" + d for d in defines], *[x for d in incdirs for x in ("-I", d)],
            "-idirafter", str(stubs)]


def decls(text: str):
    """The JSON objects in clang's filtered AST dump."""
    decoder, i = json.JSONDecoder(), text.find("{")
    while i >= 0:
        try:
            obj, end = decoder.raw_decode(text, i)
        except ValueError:
            end = i + 1
        else:
            yield obj
        i = text.find("{", end)


def walk(node):
    stack = [node]
    while stack:
        n = stack.pop()
        yield n
        stack.extend(c for c in n.get("inner", []) if c)


def answers(dumped: str, names):
    values, types = {}, {}
    for top in decls(dumped):
        for n in walk(top):
            name = n.get("name", "")
            if not name.startswith("__af_") or n.get("isInvalid"):
                continue
            if name.startswith("__af_t") and n.get("kind") == "VarDecl":
                ty = n.get("type", {})
                types[int(name[6:])] = ty.get("desugaredQualType") or ty.get("qualType")
            elif name.startswith("__af_v") and n.get("kind") == "EnumConstantDecl":
                init = [c for c in n.get("inner", []) if c.get("kind") == "ConstantExpr"]
                if init and "value" in init[0] and not any(
                        x.get("containsErrors") or x.get("kind") == "RecoveryExpr" for x in walk(init[0])):
                    values[int(name[6:])] = int(init[0]["value"])
    out = {}
    for i, name in enumerate(names):
        if i in values and types.get(i) in TAGS:
            tag, signed, bits = TAGS[types[i]]
            low, high = (-(1 << bits - 1), 1 << bits - 1) if signed else (0, 1 << bits)
            if low <= values[i] < high:
                out[name] = [tag, str(values[i])]
    return out


def main(argv):
    if len(argv) < 5:
        print(__doc__)
        return 2
    tree, out = Path(argv[1]).resolve(), Path(argv[3])
    requests = json.loads(Path(argv[2]).read_text())
    defines = read_defines(argv[4:])
    by_file = defaultdict(set)
    for r in requests:
        rel = rel_in_tree(tree, r.get("file", ""))
        if rel and r.get("kind") == "constant" and re.fullmatch(r"[A-Za-z_]\w*", r.get("code", "")):
            by_file[rel].add(r["code"])
    extra = [d for d in os.environ.get("AUTOFORM_CONST_INCLUDE", "").split(":") if d]
    values, asked, got = {}, 0, 0
    with tempfile.TemporaryDirectory() as td:
        flags = compile_flags(tree, Path(td), defines, extra)
        probe = Path(td) / "probe.c"
        for index, rel in enumerate(sorted(by_file), 1):
            names = sorted(by_file[rel])
            asked += len(names)
            path = tree / rel
            lines = [f'#include "{path}"']
            for i, name in enumerate(names):
                lines.append(f"enum {{ __af_v{i} = ({name}) }};")
                lines.append(f"__typeof__(({name}) + 0) __af_t{i};")
            probe.write_text("\n".join(lines) + "\n")
            run = subprocess.run(
                [CLANG, "-I", str(path.parent), *flags,
                 "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=__af_", str(probe)],
                capture_output=True, text=True, errors="replace")
            found = answers(run.stdout, names)
            if found:
                values[rel] = found
                got += len(found)
            print(f"[{index}/{len(by_file)}] {rel}: {len(found)}/{len(names)}", file=sys.stderr, flush=True)
    version = subprocess.run([CLANG, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    doc = {"_provenance": {"producer": "scripts/const_probe.py",
                           "oracle": "clang constant evaluation on " + platform.machine() + "-" + platform.system(),
                           "cc": version, "defines": defines, "extraIncludes": extra,
                           "stats": {"requested": asked, "answered": got},
                           "treeDigest": tree_digest(tree)},
           "values": values}
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(doc, indent=1) + "\n")
    print(f"{got} of {asked} names given values -> {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
