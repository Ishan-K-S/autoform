#!/usr/bin/env python3
"""The C compiler's starting value of every file-scope variable.

Usage: scripts/global_probe.py <tree> <out/layout/globals.json> <defines-file>...

Each `.c` file is parsed with the headers `scripts/const_probe.py` uses. A variable's value is
read from clang's semantic initializer, so macros are expanded, designators resolved and
omitted elements filled; with no initializer it is the zero C guarantees. A value is one of

    ["int", tag, "n"]   ["null"]   ["str", text]   ["fn", name]
    ["array", [value...]]           ["struct", [[field, value]...]]

or null when it cannot be established: an error on any of its lines, a union, a floating
value, an address, `sizeof`, or a table longer than MAX_ELEMENTS.
"""
from __future__ import annotations

import json
import os
import platform
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from const_probe import missing_header_stubs, compile_flags
from layout_probe import CLANG, read_defines
from preprocess_oracle import tree_digest

MAX_ELEMENTS = 256
INTS = {"_Bool": (False, 8), "char": (None, 8), "signed char": (True, 8), "unsigned char": (False, 8),
        "short": (True, 16), "unsigned short": (False, 16), "int": (True, 32), "unsigned int": (False, 32),
        "long": (True, 64), "unsigned long": (False, 64), "long long": (True, 64),
        "unsigned long long": (False, 64)}


class Unknown(Exception):
    pass


def bare(ty: str) -> str:
    return re.sub(r"\s+", " ", re.sub(r"\b(const|volatile|restrict)\b", "", ty)).strip()


def type_of(node) -> str:
    t = node.get("type", {})
    return bare(t.get("desugaredQualType") or t.get("qualType") or "")


def fit(value: int, ty: str) -> int:
    """`value` converted to the integer type `ty`."""
    if ty.startswith("enum "):
        ty = "int"
    if ty not in INTS:
        raise Unknown
    signed, bits = INTS[ty]
    if ty == "_Bool":
        return int(value != 0)
    value %= 1 << bits
    if signed is None:            # plain char: only where both signednesses agree
        if value > 127:
            raise Unknown
    elif signed and value >= 1 << bits - 1:
        value -= 1 << bits
    return value


def int_value(value: int, ty: str):
    signed, bits = INTS["int" if ty.startswith("enum ") else ty] if ty.startswith("enum ") or ty in INTS else (None, 0)
    if not bits:
        raise Unknown
    return ["int", ("u" if signed is False else "i") + str(bits), str(fit(value, ty))]


class Unit:
    """The declarations of one translation unit."""

    def __init__(self, ast, path: str):
        self.records, self.enums, self.variables, self.statics = {}, {}, [], []
        file = [None, None]       # clang omits `file` and `line` when unchanged, in print order

        def see(loc):
            if not loc:
                return
            for key in ("spellingLoc", "expansionLoc"):
                if key in loc:
                    see(loc[key])
            if "file" in loc:
                file[0] = loc["file"]
            if "line" in loc:
                file[1] = loc["line"]

        records_by_id = {}
        for decl in ast.get("inner", []):
            stack = [(decl, True)]
            start = end = None
            while stack:
                n, top = stack.pop()
                see(n.get("loc"))
                own_file, own_line = file
                see(n.get("range", {}).get("begin"))
                begin = file[1]
                see(n.get("range", {}).get("end"))
                last = file[1]
                if top:
                    start, end, decl_file = begin, last, own_file
                kind = n.get("kind")
                if (kind == "VarDecl" and not top and n.get("storageClass") == "static"
                        and decl.get("kind") == "FunctionDecl"):
                    self.statics.append((decl.get("name"), n, own_file, begin, last))
                if kind == "RecordDecl" and n.get("completeDefinition"):
                    fields = [(f.get("name"), type_of(f)) for f in n.get("inner", []) if f.get("kind") == "FieldDecl"]
                    record = (n.get("tagUsed"), fields)
                    records_by_id[n.get("id")] = record
                    if n.get("name"):
                        self.records[f"{n['tagUsed']} {n['name']}"] = record
                    col = n.get("loc", {}).get("col") or n.get("loc", {}).get("expansionLoc", {}).get("col")
                    self.records[f"@{own_line}:{col}"] = record
                if kind == "TypedefDecl":
                    inner = list(n.get("inner", []))
                    while inner:
                        t = inner.pop()
                        ref = (t.get("ownedTagDecl") or t.get("decl") or {}).get("id")
                        if ref in records_by_id:
                            self.records[n.get("name")] = records_by_id[ref]
                            break
                        inner.extend(t.get("inner", []))
                if kind == "EnumDecl":
                    value = -1
                    for c in n.get("inner", []):
                        if c.get("kind") != "EnumConstantDecl":
                            continue
                        init = [x for x in c.get("inner", []) if x.get("kind") == "ConstantExpr"]
                        if init:
                            value = int(init[0]["value"]) if "value" in init[0] else None
                        elif value is not None:
                            value += 1
                        self.enums[c.get("id")] = value
                stack.extend((c, False) for c in reversed(n.get("inner", [])) if c)
            if decl.get("kind") == "VarDecl":
                self.variables.append((decl, decl_file, start, end))

    def record(self, ty: str):
        unnamed = re.search(r"\((?:unnamed|anonymous)[^()]* at [^()]*:(\d+):(\d+)\)", ty)
        found = self.records.get(f"@{unnamed[1]}:{unnamed[2]}" if unnamed else ty)
        if not found or found[0] != "struct" or any(not name for name, _ in found[1]):
            raise Unknown
        return found[1]

    def evaluate(self, n) -> int:
        """The value of an integer constant expression."""
        kind, ty = n.get("kind"), type_of(n)
        inner = n.get("inner", [])
        if n.get("containsErrors"):
            raise Unknown
        if kind == "ConstantExpr" and "value" in n:
            return int(n["value"])
        if kind == "IntegerLiteral":
            return int(n["value"])
        if kind == "CharacterLiteral":
            return fit(int(n["value"]), ty)
        if kind == "ParenExpr":
            return self.evaluate(inner[0])
        if kind in ("ImplicitCastExpr", "CStyleCastExpr"):
            if n.get("castKind") not in ("IntegralCast", "NoOp", "IntegralToBoolean"):
                raise Unknown
            return fit(self.evaluate(inner[0]), ty)
        if kind == "DeclRefExpr":
            ref = n.get("referencedDecl", {})
            if ref.get("kind") == "EnumConstantDecl" and self.enums.get(ref.get("id")) is not None:
                return self.enums[ref["id"]]
            raise Unknown
        if kind == "UnaryOperator":
            a = self.evaluate(inner[0])
            op = {"-": lambda: -a, "+": lambda: a, "~": lambda: ~a, "!": lambda: int(not a)}.get(n.get("opcode"))
            if not op:
                raise Unknown
            return fit(op(), ty)
        if kind == "ConditionalOperator":
            return self.evaluate(inner[1] if self.evaluate(inner[0]) else inner[2])
        if kind == "BinaryOperator":
            a, b, op = self.evaluate(inner[0]), self.evaluate(inner[1]), n.get("opcode")
            if op in ("/", "%"):
                if b == 0:
                    raise Unknown
                quotient = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
                return fit(quotient if op == "/" else a - b * quotient, ty)
            if op in ("<<", ">>") and not 0 <= b < 64:
                raise Unknown
            table = {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "<<": lambda: a << b,
                     ">>": lambda: a >> b, "&": lambda: a & b, "|": lambda: a | b, "^": lambda: a ^ b,
                     "==": lambda: int(a == b), "!=": lambda: int(a != b), "<": lambda: int(a < b),
                     ">": lambda: int(a > b), "<=": lambda: int(a <= b), ">=": lambda: int(a >= b),
                     "&&": lambda: int(bool(a and b)), "||": lambda: int(bool(a or b))}
            if op not in table:
                raise Unknown
            return fit(table[op](), ty)
        raise Unknown

    def zero(self, ty: str, budget: list):
        budget[0] -= 1
        if budget[0] < 0:
            raise Unknown
        array = re.fullmatch(r"(.*?)\s*\[(\d+)\]((?:\[\d+\])*)", ty)
        if array:
            element = array[1] + array[3]
            return ["array", [self.zero(element, budget) for _ in range(min(int(array[2]), MAX_ELEMENTS + 1))]]
        if "(*" in ty or ty.endswith("*"):
            return ["null"]
        if ty in INTS or ty.startswith("enum "):
            return int_value(0, ty)
        return ["struct", [[name, self.zero(t, budget)] for name, t in self.record(ty)]]

    def value(self, n, ty: str, budget: list):
        budget[0] -= 1
        if budget[0] < 0 or n.get("containsErrors"):
            raise Unknown
        kind = n.get("kind")
        if kind == "ImplicitValueInitExpr":
            return self.zero(type_of(n), budget)
        array = re.fullmatch(r"(.*?)\s*\[(\d+)\]((?:\[\d+\])*)", ty)
        if array:
            element, size = array[1] + array[3], int(array[2])
            if kind != "InitListExpr" or size > MAX_ELEMENTS:
                raise Unknown
            filled = n.get("array_filler")
            items = filled[1:] if filled else n.get("inner", [])
            out = [self.value(c, element, budget) for c in items]
            out += [self.zero(element, budget) for _ in range(size - len(out))]
            return ["array", out]
        if "(*" in ty or ty.endswith("*"):
            if n.get("castKind") == "NullToPointer":
                return ["null"]
            inner = n.get("inner", [])
            if n.get("castKind") in ("BitCast", "NoOp") and inner:
                return self.value(inner[0], ty, budget)
            if kind == "ParenExpr":
                return self.value(inner[0], ty, budget)
            if n.get("castKind") == "FunctionToPointerDecay" and inner and inner[0].get("kind") == "DeclRefExpr":
                return ["fn", inner[0]["referencedDecl"]["name"]]
            if n.get("castKind") == "ArrayToPointerDecay" and inner and inner[0].get("kind") == "StringLiteral":
                text = inner[0].get("value", "")[1:-1]
                if re.fullmatch(r"[ !#-\[\]-~]*", text):
                    return ["str", text]
            raise Unknown
        if ty in INTS or ty.startswith("enum "):
            return int_value(self.evaluate(n), ty)
        fields = self.record(ty)
        items = n.get("inner", [])
        if kind != "InitListExpr" or len(items) != len(fields):
            raise Unknown
        return ["struct", [[name, self.value(c, t, budget)] for (name, t), c in zip(fields, items)]]


def main(argv):
    if len(argv) < 4:
        print(__doc__)
        return 2
    tree, out = Path(argv[1]).resolve(), Path(argv[2])
    defines = read_defines(argv[3:])
    extra = [d for d in os.environ.get("AUTOFORM_CONST_INCLUDE", "").split(":") if d]
    result, statics, total, known = {}, {}, 0, 0
    sources = sorted(p for p in tree.rglob("*.c"))
    with tempfile.TemporaryDirectory() as td:
        flags = compile_flags(tree, Path(td), defines, extra)
        dump = Path(td) / "ast.json"
        for index, path in enumerate(sources, 1):
            rel = str(path.relative_to(tree))
            with open(dump, "wb") as fh:
                run = subprocess.run([CLANG, *flags, "-I", str(path.parent), "-Xclang", "-ast-dump=json", str(path)],
                                     stdout=fh, stderr=subprocess.PIPE, text=True, errors="replace")
            errors = {int(m[1]) for m in re.finditer(re.escape(str(path)) + r":(\d+):\d+: (?:fatal )?error", run.stderr)}
            broken = "fatal error" in run.stderr
            try:
                with open(dump, encoding="utf-8", errors="replace") as fh:
                    unit = Unit(json.load(fh), str(path))
            except (ValueError, RecursionError, MemoryError):
                print(f"[{index}/{len(sources)}] {rel}: unreadable", file=sys.stderr, flush=True)
                continue
            raw = path.read_bytes()
            text = raw.decode("utf-8", "replace").split("\n")
            def initial(decl, start, end):
                """The starting value, or None."""
                inits = [c for c in decl.get("inner", []) if not c.get("kind", "").endswith(("Attr", "Comment"))]
                try:
                    span = [decl.get("range", {}).get(k, {}) for k in ("begin", "end")]
                    first, last = (p.get("expansionLoc", p) for p in span)
                    # Only the declaration's own text: its line may hold other statements.
                    if "offset" in first and "offset" in last:
                        source = raw[first["offset"]:last["offset"] + last.get("tokLen", 1)].decode("utf-8", "replace")
                    else:
                        source = "\n".join(text[start - 1:end])
                    if (broken or decl.get("isInvalid") or decl.get("tls")
                            or any(start <= line <= end for line in errors)
                            or ("init" not in decl and "=" in source)):
                        raise Unknown
                    ty = type_of(decl)
                    budget = [4 * MAX_ELEMENTS]
                    value = unit.value(inits[-1], ty, budget) if "init" in decl else unit.zero(ty, budget)
                    return None if value[0] == "array" and len(value[1]) > MAX_ELEMENTS else value
                except (Unknown, IndexError, KeyError, TypeError, RecursionError):
                    return None

            found = {}
            for decl, where, start, end in unit.variables:
                name = decl.get("name")
                if where != str(path) or not name or (decl.get("storageClass") == "extern" and "init" not in decl):
                    continue
                if name in found and "init" not in decl:
                    continue
                found[name] = initial(decl, start, end)
            local = {}
            for function, decl, where, start, end in unit.statics:
                name = decl.get("name")
                if where != str(path) or not name:
                    continue
                qualified = decl.get("type", {}).get("desugaredQualType") or decl.get("type", {}).get("qualType", "")
                constant = "const" in qualified.split("*")[-1]
                names = local.setdefault(function, {})
                # Two declarations of one name in a function cannot be told apart by name.
                names[name] = ({"const": False, "value": None} if name in names
                               else {"const": constant, "value": initial(decl, start, end)})
            if local:
                statics[rel] = local
            if found:
                result[rel] = found
                total += len(found)
                known += sum(v is not None for v in found.values())
            print(f"[{index}/{len(sources)}] {rel}: {sum(v is not None for v in found.values())}/{len(found)}",
                  file=sys.stderr, flush=True)
    version = subprocess.run([CLANG, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    doc = {"_provenance": {"producer": "scripts/global_probe.py",
                           "oracle": "clang semantic initializers on " + platform.machine() + "-" + platform.system(),
                           "cc": version, "defines": defines, "extraIncludes": extra,
                           "stats": {"variables": total, "valued": known},
                           "treeDigest": tree_digest(tree)},
           "globals": result, "statics": statics}
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(doc) + "\n")
    print(f"{known} of {total} file-scope variables given values -> {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
