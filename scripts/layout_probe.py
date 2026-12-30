#!/usr/bin/env python3
"""Site-level `sizeof` oracle from the C compiler (spec 011 Plan B, tasks T067-T069).

The exporter cannot always size an aggregate (`sizeof(*p)`, `sizeof(struct Cmd)`, a
file-local typedef, `sizeof(azRowid)` for `char *azRowid[] = {...}`). Instead of a second
homegrown layout engine, this asks the C compiler to evaluate the very expression, in its
own scope, in a copy of the source file:

    sizeof(X)   ->   __extension__({ _Static_assert((sizeof(X)) == 0x7fffffff, "afsz:ID"); (sizeof(X)); })

clang reports the failed assertion with "expression evaluates to 'N == 2147483647'", which
is the value. A site in a constant-expression context (file-scope initializer, array
bound) cannot hold a statement expression; it is retried as a file-scope `_Static_assert`
appended to the file (valid when the expression names only file-scope entities).

Soundness rules: the value is accepted only if it is identical on TWO targets
(x86_64-unknown-linux-gnu and aarch64-unknown-linux-gnu, LP64, freestanding with the
compiler's own headers; OS headers are empty stubs, so any type that depends on an OS
structure has no value and stays a hole), for EVERY occurrence of the code text on that
line. Defines are the analysis configuration's. A site whose text is not literally on the
recorded line (macro expansion) is not answered. A variable-length array is not a
constant, so it is not answered either.

Two type-keyed request kinds cover sites that come from macro expansions (`offsetof`,
`SZ_*`), whose text is not on the source line: `{"kind": "sizeofType", "file", "type"}`
evaluates `sizeof(T)` and `{"kind": "offsetof", "file", "type", "path"}` evaluates
`__builtin_offsetof(T, path)`, both at the end of the file, for each spelling
T / struct T / union T that compiles (all must agree). Refused when the name is declared
inside any function body of that file (it could denote a different type at the site), and
for type strings that are not a plain identifier with optional fixed array bounds.

Usage:
  layout_probe.py <tree> <requests.json> <out.json> <defines-file>...
`requests.json`: a list of {"kind": "sizeof", "file", "line", "code"} -- the export
metadata's `factRequests`, or every site from specs/011-.../tools/sizeof_sites.sc.
Occurrences inside comments, strings or directives, or nested in another requested
occurrence, are not probed.
`out.json` (`layout/sizeof.json`): {"_provenance": {...}, "sites": {"relpath:line": {code: size}}}.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

# The probe needs clang (`-target`, `-Xclang -ast-dump`). On macOS `cc` is clang; on Linux
# it is usually gcc, so clang is named. $CLANG overrides.
CLANG = os.environ.get("CLANG") or shutil.which("clang") or "cc"

TARGETS = ("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu")
SENTINEL = 0x7fffffff
FAIL = re.compile(r':(\d+):(\d+): error: static assertion failed due to requirement .*?: afsz:(\d+)\s*$')
NOTE = re.compile(r"note: expression evaluates to '(\d+) == 2147483647'")


def read_defines(paths):
    out = []
    for p in paths:
        for line in Path(p).read_text().splitlines():
            line = line.strip()
            if line and not line.startswith('#'):
                out.append(line)
    return out


def rel_in_tree(tree: Path, fname: str):
    f = Path(fname)
    if not f.is_absolute():
        return fname if (tree / fname).is_file() else None
    try:
        return str(f.resolve().relative_to(tree))
    except ValueError:
        parts = f.parts
        return next((str(Path(*parts[i:])) for i in range(1, len(parts))
                     if (tree / Path(*parts[i:])).is_file()), None)


def code_mask(text):
    """True for each character that is C code: not in a comment, a string or character
    literal, or a preprocessor directive line. A probe is only ever inserted over code."""
    mask = bytearray(b"\x01") * len(text)
    i, n, line_start = 0, len(text), True
    while i < n:
        ch = text[i]
        if line_start and ch in " \t":
            i += 1; continue
        if line_start and ch == "#":
            j = i
            while j < n and text[j] != "\n":
                j += 2 if text[j] == "\\" else 1
            mask[i:j] = b"\x00" * (min(j, n) - i); i = j; continue
        line_start = ch == "\n"
        if text.startswith("/*", i):
            j = text.find("*/", i + 2); j = n if j < 0 else j + 2
            mask[i:j] = b"\x00" * (j - i); i = j; continue
        if text.startswith("//", i):
            j = text.find("\n", i); j = n if j < 0 else j
            mask[i:j] = b"\x00" * (j - i); i = j; continue
        if ch in "\"'":
            j = i + 1
            while j < n and text[j] != ch and text[j] != "\n":
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            mask[i:j] = b"\x00" * (j - i); i = j; continue
        i += 1
    return mask


def brace_depths(text, mask):
    """Brace depth at each offset, counting only code characters."""
    depth, out = 0, [0] * (len(text) + 1)
    for i, ch in enumerate(text):
        out[i] = depth
        if mask[i]:
            depth += 1 if ch == "{" else -1 if ch == "}" else 0
    out[len(text)] = depth
    return out


TAINTED = []  # (target, assertion id) pairs rejected as error-recovery values, for the statistics
TYPE_OK = re.compile(r'^[A-Za-z_]\w*(\[\d+\])*$')
PATH_OK = re.compile(r'^[A-Za-z_]\w*(\s*(\.\s*[A-Za-z_]\w*|\[\s*\d+\s*\]))*$')
KEYWORDS = {"struct", "union", "enum", "const", "volatile", "static", "void", "ANY", "signed", "unsigned"}


def locally_declared(text, mask, depth, name):
    """Is `name` declared as a type (tag or typedef) inside some function body?"""
    # A definition or a block-scope forward declaration (`struct T {`, `struct T;`) or a
    # typedef introduces a new T for that scope; a mere use (`sizeof(struct T)`) does not.
    tag = re.compile(r'\b(struct|union|enum)\s+' + re.escape(name) + r'\s*[{;]')
    for m in tag.finditer(text):
        if all(mask[m.start():m.end()]) and depth[m.start()] > 0:
            return True
    # `... name ;` at block scope whose statement begins with `typedef` (the statement may
    # contain a braced body with its own `;`, so scan back over balanced braces).
    for m in re.finditer(r'\b' + re.escape(name) + r'\s*;', text):
        if not all(mask[m.start():m.end()]) or depth[m.start()] == 0:
            continue
        i, nest = m.start() - 1, 0
        while i >= 0:
            ch = text[i] if mask[i] else " "
            if ch == "}":
                nest += 1
            elif ch == "{":
                if nest == 0:
                    break
                nest -= 1
            elif ch == ";" and nest == 0:
                break
            i -= 1
        if re.match(r'\s*typedef\b', text[i + 1:m.start()]):
            return True
    return False


def type_probe_exprs(kind, ty, path):
    base = ty.split("[")[0]
    dims = ty[len(base):]
    out = []
    for spell in (base, "struct " + base, "union " + base):
        t = spell + dims
        out.append(f"sizeof({t})" if kind == "sizeofType" else f"__builtin_offsetof({t}, {path})")
    return out


_LOC = re.compile(r'<(?:([^<>:]+\.(?:c|h|in)):(\d+):(\d+)|line:(\d+):(\d+)|col:(\d+))')
_INVALID_REC = re.compile(r'RecordDecl 0x[0-9a-f]+ .*? invalid (struct|union) (?:(\w+) )?definition')
_NODE = re.compile(r'^([ |`-]*)([A-Za-z]+) ')
_QUOTED = re.compile(r"'([^']*)'")
_UNNAMED = re.compile(r'\(unnamed (?:(?:struct|union) )?at [^)]*:(\d+):(\d+)\)')


def tainted_assertions(dump: str):
    """Ids of probe assertions whose value may come from clang's ERROR RECOVERY.

    clang still folds `sizeof` of an invalid struct or union (one with a field of unknown
    or incomplete type, which an OS header stubbed out produces) and gives it size 1;
    invalidity propagates to every struct containing one, and an array of N of them is N.
    So a value is trusted only if no type in the probe's expression tree, other than a
    pointer type (whose size does not depend on its pointee), names an invalid record.
    Read from `-Xclang -ast-dump`, where clang prints `invalid` on such declarations.
    Returns (tainted ids, ids seen in the dump): an assertion clang evaluated but did not
    dump (it can skip a function body it rejected) cannot be checked and is not trusted."""
    lines = dump.splitlines()
    named, unnamed = set(), set()
    cur_line = 0
    for l in lines:
        m = _LOC.search(l)
        if m:
            if m.group(2):
                cur_line = int(m.group(2)); col = int(m.group(3))
            elif m.group(4):
                cur_line = int(m.group(4)); col = int(m.group(5))
            else:
                col = int(m.group(6))
        if "invalid" in l:
            r = _INVALID_REC.search(l)
            if r:
                if r.group(2):
                    named.add(r.group(1) + " " + r.group(2))
                elif m:
                    unnamed.add((cur_line, col))

    def bad_type(t):
        if "*" in t or "(" in t and "unnamed" not in t:
            return False
        t = re.sub(r'\s*\[[^\]]*\]', '', t).strip()
        for kw in ("const ", "volatile "):
            t = t.replace(kw, "")
        if t in named:
            return True
        u = _UNNAMED.search(t)
        return bool(u and (int(u.group(1)), int(u.group(2))) in unnamed)

    tainted, seen = set(), set()
    i = 0
    while i < len(lines):
        m = _NODE.match(lines[i])
        if m and m.group(2) == "StaticAssertDecl":
            depth = len(m.group(1))
            j = i + 1
            sub = []
            while j < len(lines):
                mm = _NODE.match(lines[j])
                if mm and len(mm.group(1)) <= depth:
                    break
                sub.append(lines[j]); j += 1
            body = "\n".join(sub)
            ids = re.findall(r'"afsz:(\d+)"', body)
            seen.update(int(x) for x in ids)
            if ids and any(bad_type(t) for l in sub for t in _QUOTED.findall(l)):
                tainted.update(int(x) for x in ids)
            i = j
        else:
            i += 1
    return tainted, seen


def probe(text, sites, file_dir, incdirs, stubdir, defines, tmp: Path, target, file_scope=frozenset(), extra_tail=""):
    """sites: {id: (offset, code)}; returns {id: values} for this target. Only sites in
    `file_scope` (brace depth 0) are also retried at the end of the file: inside a function
    a local may shadow the name, and the end of the file would size a different entity."""
    out = text
    for sid, (at, code) in sorted(sites.items(), key=lambda kv: -kv[1][0]):
        repl = (f'__extension__({{ _Static_assert(({code}) == {SENTINEL}, "afsz:{sid}"); ({code}); }})')
        out = out[:at] + repl + out[at + len(code):]
    tail = "\n".join(f'_Static_assert(({code}) == {SENTINEL}, "afsz:{sid + 1000000}");'
                     for sid, (_, code) in sites.items() if sid in file_scope)
    copy = tmp / f"probe_{target.split('-')[0]}.c"
    copy.write_text(out + "\n" + tail + "\n" + extra_tail + "\n")
    cmd = [CLANG, "-target", target, "-ffreestanding", "-nostdlibinc", "-fsyntax-only",
           "-Xclang", "-ast-dump",
           "-ferror-limit=0", "-w", "-fno-color-diagnostics", "-fno-caret-diagnostics",
           *["-D" + d for d in defines], "-I", file_dir,
           *[x for d in incdirs for x in ("-I", d)], "-idirafter", str(stubdir), str(copy)]
    p = subprocess.run(cmd, capture_output=True, text=True, errors="replace")
    tainted, seen = tainted_assertions(p.stdout)
    TAINTED.extend((target, t) for t in tainted)
    vals = defaultdict(set)
    lines = p.stderr.splitlines()
    for i, l in enumerate(lines):
        m = FAIL.search(l)
        if not m:
            continue
        sid = int(m.group(3))
        if sid in tainted or sid not in seen:
            TAINTED.append((target, sid))
            continue
        for nl in lines[i + 1:i + 3]:
            n = NOTE.search(nl)
            if n:
                # 1,000,000+id: a site retried at file end; 2,000,000+: type-keyed requests.
                vals[sid if sid >= 2000000 else sid % 1000000].add(int(n.group(1)))
                break
    return vals


def main(argv):
    if len(argv) < 5:
        print(__doc__); return 2
    tree, reqs, out = Path(argv[1]).resolve(), json.loads(Path(argv[2]).read_text()), Path(argv[3])
    defines = read_defines(argv[4:])
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from preprocess_oracle import project_include_dirs, system_header_names, make_stubs, tree_digest
    incdirs = project_include_dirs(tree)
    by_file = defaultdict(set)
    type_reqs = defaultdict(set)
    for r in reqs:
        rel = rel_in_tree(tree, r.get("file", ""))
        if not rel:
            continue
        if r.get("kind") == "sizeof":
            by_file[rel].add((int(r["line"]), r["code"]))
        elif r.get("kind") in ("sizeofType", "offsetof"):
            type_reqs[rel].add((r["kind"], r["type"], r.get("path", "")))
    sites_out = defaultdict(dict)
    types_out = defaultdict(dict)
    offsets_out = defaultdict(dict)
    stats = defaultdict(int)
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        stubdir = tmp / "stubs"; stubdir.mkdir()
        builtin = {"stddef.h", "stdint.h", "stdarg.h", "limits.h", "stdbool.h", "float.h",
                   "stdalign.h", "stdnoreturn.h", "iso646.h"}
        stubbed = [n for n in system_header_names(tree) if n not in builtin]
        make_stubs(stubbed, stubdir)
        # A stubbed header still provides what the C standard says every hosted header of
        # its kind declares with an ABI-fixed meaning: `size_t`/`NULL` (C11 7.21.1, 7.22,
        # 7.24.1 ...; <stddef.h> is the compiler's own), and `FILE` as an object type user
        # code only points to (left INCOMPLETE, so `sizeof(FILE)` or a struct holding a
        # FILE by value still has no answer). OS structures stay undeclared, so any layout
        # that depends on one is invalid and refused.
        for n in stubbed:
            body = "#include <stddef.h>\n"
            if n == "inttypes.h":
                body += "#include <stdint.h>\n"
            if n == "stdio.h":
                body += "typedef struct __autoform_FILE FILE;\n"
            (stubdir / n).write_text(body)
        for rel in sorted(set(by_file) | set(type_reqs)):
            reqset = by_file.get(rel, set())
            text = (tree / rel).read_text(errors="replace")
            starts = [0] + [m.end() for m in re.finditer("\n", text)]
            mask = code_mask(text)
            sites, owner = {}, {}
            taken = []
            for line, code in sorted(reqset):
                stats["requested"] += 1
                if line < 1 or line > len(starts):
                    stats["bad-line"] += 1; continue
                lo = starts[line - 1]; hi = starts[line] if line < len(starts) else len(text)
                hits = [m.start() + lo for m in re.finditer(re.escape(code), text[lo:hi])]
                hits = [h for h in hits if all(mask[h:h + len(code)])]
                if not hits:
                    stats["text-not-on-line"] += 1; continue
                if any(h < e and s0 < h + len(code) for h in hits for s0, e in taken):
                    stats["overlaps-another-site"] += 1; continue
                for h in hits:
                    sid = len(sites) + 1
                    sites[sid] = (h, code); owner[sid] = (line, code)
                    taken.append((h, h + len(code)))
            depth = brace_depths(text, mask)
            # Type-keyed requests: ids from 2,000,000 up, one per spelling.
            tsites, towner = {}, {}
            for kind, ty, path in sorted(type_reqs.get(rel, ())):
                stats["requested-" + kind] += 1
                base = ty.split("[")[0]
                if (not TYPE_OK.match(ty) or base in KEYWORDS or
                        (kind == "offsetof" and not PATH_OK.match(path))):
                    stats["type-string-refused"] += 1; continue
                if locally_declared(text, mask, depth, base):
                    stats["type-declared-in-function"] += 1; continue
                for e in type_probe_exprs(kind, ty, path):
                    tid = 2000000 + len(tsites)
                    tsites[tid] = e; towner[tid] = (kind, ty, path)
            extra = "\n".join(f'_Static_assert(((unsigned long)({e})) == {SENTINEL}, "afsz:{tid}");'
                               for tid, e in tsites.items())
            if not sites and not tsites:
                continue
            file_scope = frozenset(sid for sid, (at, _) in sites.items() if depth[at] == 0)
            per_target = [probe(text, sites, str((tree / rel).parent), incdirs, stubdir, defines, tmp, t,
                                file_scope, extra) for t in TARGETS]
            for key in sorted(set(towner.values())):
                tids = [t for t, k in towner.items() if k == key]
                vals_t = []
                for pt in per_target:
                    v = set()
                    for t in tids:
                        v |= pt.get(t, set())
                    vals_t.append(v)
                if all(len(v) == 1 for v in vals_t) and len(vals_t[0] | vals_t[1]) == 1:
                    n = next(iter(vals_t[0]))
                    if key[0] == "sizeofType":
                        types_out[rel][key[1]] = n
                    else:
                        offsets_out[rel][key[1] + "|" + key[2]] = n
                    stats["answered-" + key[0]] += 1
                else:
                    stats["unanswered-" + key[0]] += 1
            for key in sorted(set(owner.values())):
                ids = [s for s, k in owner.items() if k == key]
                vals = set()
                complete = True
                for pt in per_target:
                    for s in ids:
                        if len(pt.get(s, ())) != 1:
                            complete = False
                        vals |= pt.get(s, set())
                if complete and len(vals) == 1:
                    sites_out[f"{rel}:{key[0]}"][key[1]] = next(iter(vals))
                    stats["answered"] += 1
                else:
                    stats["no-agreed-value" if complete else "not-constant-or-incomplete"] += 1
    stats["assertions-rejected-as-error-recovery-or-unverifiable"] = len(TAINTED)
    cc = subprocess.run([CLANG, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    doc = {"_provenance": {"producer": "scripts/layout_probe.py",
                           "oracle": "clang _Static_assert evaluation in place; value must agree on " + ", ".join(TARGETS)
                                     + "; rejected when the expression involves a declaration clang marks invalid (error recovery)",
                           "cc": cc, "defines": defines, "stats": dict(stats),
                           "treeDigest": tree_digest(tree)},
           "sites": dict(sorted(sites_out.items())),
           "types": dict(sorted(types_out.items())),
           "offsets": dict(sorted(offsets_out.items()))}
    out.write_text(json.dumps(doc, indent=1) + "\n")
    print(f"{stats['answered']} of {stats['requested']} sizeof sites answered -> {out}  {dict(stats)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
