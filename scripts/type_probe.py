#!/usr/bin/env python3
"""The C compiler's type of expressions the exporter could not type.

Usage: scripts/type_probe.py <tree> <requests.json> <out/layout/types.json> <defines-file>...

<requests.json> is the `factRequests` list of an export's `.meta.json`; only `exprType`
requests (file, line, code) are read. For each file clang dumps the AST for two LP64
targets, with system headers stubbed (the same discipline as scripts/layout_probe.py).
An expression gets an answer only if
  * every expression on that line with that source text has one and the same type,
  * both targets give that type,
  * nothing under it came from clang's error recovery: no `RecoveryExpr`, no reference to
    a declaration clang marks invalid or declared implicitly,
  * the type is one `exporter_type` can spell.
Both the file as written and its preprocessed form are asked.
Anything else is left unanswered and the exporter keeps its hole.
"""
from __future__ import annotations

import bisect
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from layout_probe import CLANG, TARGETS, read_defines, rel_in_tree
from preprocess_oracle import project_include_dirs, system_header_names, make_stubs, tree_digest

# What the C standard itself says a hosted header declares. `int`/`size_t` results only.
STUB_DECLS = {
    "string.h": "size_t strlen(const char *); int strcmp(const char *, const char *);\n"
                "int strncmp(const char *, const char *, size_t);\n"
                "int memcmp(const void *, const void *, size_t);\n",
    "stdlib.h": "int atoi(const char *); int abs(int);\n",
    "ctype.h": "".join(f"int {f}(int);\n" for f in
                       "isalnum isalpha isdigit isspace isupper islower isxdigit toupper tolower".split()),
    "errno.h": "extern int errno;\n",
}
BUILTIN = {"stddef.h", "stdint.h", "stdarg.h", "limits.h", "stdbool.h", "float.h",
           "stdalign.h", "stdnoreturn.h", "iso646.h"}
INTEGER = re.compile(r"((un)?signed )?(short|int|long|long long|__int128)( int)?|(un)?signed( char)?|_Bool")
NAME = r"[A-Za-z_]\w*"
DIMS = r"(\[\d*\])"


def exporter_type(ty: str):
    """The exporter's spelling of a clang type, or None for one it is not told about:
    integers and plain `char`, pointers to and arrays of named types, and struct or union
    values. Functions and pointers to them are spelled `fn*`, enums `enum`; floating values and unnamed
    records are left out."""
    if INTEGER.fullmatch(ty) or ty == "char":
        return ty
    # A function, or a pointer to one, is only ever told apart as such.
    if not re.match(r"(const |volatile )*(enum|struct|union) [^()]*(\(unnamed|$)", ty) and (
            re.search(r"\(\*(const|volatile| )*\)\(", ty) or re.fullmatch(r"[\w\s*]+ \([^()]*\)", ty)):
        return "fn*"
    if re.match(r"(const |volatile )*enum [^*\[]+$", ty):
        return "enum"
    ty = re.sub(r"\b(const|volatile|restrict)\b", "", ty)
    ty = re.sub(r"\s+", " ", ty).strip()
    record = re.match(r"(struct|union) ", ty)
    shape = re.fullmatch(r"(?:(?:struct|union|enum) )?(.+?) ?((?:\* ?)*)(" + DIMS + r"*)", ty)
    if not shape:
        return None
    base, stars, dims = shape[1].strip(), shape[2].replace(" ", ""), shape[3]
    if not (INTEGER.fullmatch(base) or re.fullmatch(NAME, base)):
        return None
    if stars or dims:
        return base + stars + dims
    return base if record else None


def norm(code: str) -> str:
    return re.sub(r"\s+", "", code.replace("<unknown> ", ""))


def expression_types(ast, path: str, data: bytes):
    """{(line, normalised text): set of types; None marks an untrustworthy occurrence}."""
    newlines = [i for i, b in enumerate(data) if b == 10]
    current = [None]
    invalid = set()

    def loc(o):
        """(file, offset, token length); clang omits `file` when unchanged, in print order."""
        if "spellingLoc" in o:
            spelled = loc(o["spellingLoc"])
            expanded = loc(o["expansionLoc"])
            # A macro argument is spelled at the call site; a macro body is not.
            return spelled if o["expansionLoc"].get("isMacroArgExpansion") else expanded
        if "file" in o:
            current[0] = o["file"]
        return current[0], o.get("offset"), o.get("tokLen")

    found = {}        # (begin, end) -> (type, node index); first (outermost) node wins
    nodes = []        # (parent index, clean)
    stack = [(ast, -1)]
    while stack:
        n, parent = stack.pop()
        if "loc" in n:
            loc(n["loc"])
        begin = end = None
        if "range" in n:
            begin = loc(n["range"].get("begin", {}))
            end = loc(n["range"].get("end", {}))
        kind = n.get("kind", "")
        if n.get("id") and (n.get("isInvalid") or (kind == "FunctionDecl" and n.get("isImplicit"))):
            invalid.add(n["id"])
        ref = (n.get("referencedDecl") or {}).get("id") or n.get("referencedMemberDecl")
        me = len(nodes)
        nodes.append([parent, kind != "RecoveryExpr" and ref not in invalid and not n.get("containsErrors")])
        ty = n.get("type")
        if (ty and "valueCategory" in n and kind != "ImplicitCastExpr" and begin and end
                and begin[0] == path == end[0] and begin[1] is not None and end[1] is not None):
            span = (begin[1], end[1] + (end[2] or 0))
            found.setdefault(span, (ty.get("desugaredQualType") or ty.get("qualType"), me))
        stack.extend((c, me) for c in reversed(n.get("inner", [])) if c)
    # An error anywhere below taints every enclosing expression.
    for i in range(len(nodes) - 1, 0, -1):
        parent, clean = nodes[i]
        if not clean and parent >= 0:
            nodes[parent][1] = False
    out = defaultdict(set)
    for (b, e), (ty, i) in found.items():
        key = (bisect.bisect_left(newlines, b) + 1, norm(data[b:e].decode("utf-8", "replace")))
        out[key].add(re.sub(r"\b(const|volatile) ", "", ty).strip() if nodes[i][1] else None)
    return out


def clang_ast(base, source, dump: Path):
    with open(dump, "wb") as fh:
        subprocess.run([*base, "-fsyntax-only", "-Xclang", "-ast-dump=json", "-ferror-limit=0",
                        *source], stdout=fh, stderr=subprocess.DEVNULL)
    with open(dump, encoding="utf-8", errors="replace") as fh:
        return json.load(fh)


LINE_MARKER = re.compile(rb'^# (\d+) "((?:[^"\\]|\\.)*)"')


def expanded_types(base, path: str, dump: Path, body: Path):
    """`expression_types` of the preprocessed file, keyed by the original file's lines."""
    text = subprocess.run([*base, "-E", path], capture_output=True).stdout
    lines = text.split(b"\n")
    origin, file, number = [None] * len(lines), None, 0
    for i, line in enumerate(lines):
        marker = LINE_MARKER.match(line)
        if marker:
            number, file = int(marker.group(1)), marker.group(2).decode("utf-8", "replace")
            lines[i] = b""
        else:
            origin[i] = (file, number)
            number += 1
    data = b"\n".join(lines)
    body.write_bytes(data)
    out = defaultdict(set)
    ast = clang_ast(base, ["-x", "cpp-output", str(body)], dump)
    for (line, code), types in expression_types(ast, str(body), data).items():
        where = origin[line - 1] if line <= len(origin) else None
        if where and where[0] == path:
            out[(where[1], code)] |= types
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
        if rel and r.get("kind") == "exprType" and rel.endswith(".c"):
            by_file[rel].add((int(r["line"]), norm(r["code"])))
    incdirs = project_include_dirs(tree)
    exprs, stats = {}, defaultdict(int)
    with tempfile.TemporaryDirectory() as td:
        stubdir = Path(td) / "stubs"
        stubdir.mkdir()
        stubbed = [n for n in system_header_names(tree) if n not in BUILTIN]
        make_stubs(stubbed, stubdir)
        for n in stubbed:
            body = "#include <stddef.h>\n" + STUB_DECLS.get(n, "")
            if n == "inttypes.h":
                body += "#include <stdint.h>\n"
            if n == "stdio.h":
                body += "typedef struct __autoform_FILE FILE;\n"
            (stubdir / n).write_text(body)
        dump = Path(td) / "ast.json"
        for index, rel in enumerate(sorted(by_file), 1):
            wanted = by_file[rel]
            stats["requested"] += len(wanted)
            path = str(tree / rel)
            data = Path(path).read_bytes()
            per_target = []
            for target in TARGETS:
                base = [CLANG, "-target", target, "-ffreestanding", "-nostdlibinc", "-w",
                        *["-D" + d for d in defines], "-I", str((tree / rel).parent),
                        *[x for d in incdirs for x in ("-I", d)], "-idirafter", str(stubdir)]
                try:
                    found = expression_types(clang_ast(base, [path], dump), path, data)
                    # Joern records text from inside a macro as expanded, so ask there too;
                    # both views must agree wherever both have the text.
                    for key, types in expanded_types(base, path, dump, Path(td) / "body.i").items():
                        found[key] |= types
                    per_target.append(found)
                except (ValueError, RecursionError, MemoryError):
                    stats["files-unreadable"] += 1
                    per_target.append({})
            for line, code in sorted(wanted):
                seen = [t.get((line, code), set()) for t in per_target]
                if not all(seen):
                    stats["not-found"] += 1
                elif not all(len(s) == 1 and None not in s for s in seen) or len(set().union(*seen)) != 1:
                    stats["ambiguous-or-error"] += 1
                else:
                    ty = next(iter(seen[0]))
                    spelled = exporter_type(ty)
                    if spelled:
                        exprs.setdefault(f"{rel}:{line}", {})[code] = spelled
                        stats["answered"] += 1
                    else:
                        stats["unsupported-type"] += 1
            print(f"[{index}/{len(by_file)}] {rel}", file=sys.stderr, flush=True)
    version = subprocess.run([CLANG, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    doc = {"_provenance": {"producer": "scripts/type_probe.py",
                           "oracle": "clang AST types; agreed on by " + ", ".join(TARGETS),
                           "cc": version, "defines": defines, "stats": dict(stats),
                           "treeDigest": tree_digest(tree)},
           "exprs": exprs}
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(doc, indent=1) + "\n")
    print(f"{stats['answered']} of {stats['requested']} expression types answered -> {out}  {dict(stats)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
