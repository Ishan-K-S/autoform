#!/usr/bin/env python3
"""C-compiler layout oracle (spec 011, FR-005 / SC-005).

Compiles a probe with the host `cc` and emits size/align/field offsets for the
requested types, independent of the exporter (constitution principle III).

Usage:
    python3 scripts/layout_oracle.py spec.json out.json
spec.json: {"includes": ["<stddef.h>", "\\"sqlite3.h\\""], "cflags": ["-I..."],
            "types": [{"type": "struct Foo", "fields": ["a", "b"]}, {"type": "int"}]}
out.json:  [{"type": ..., "size": n, "align": n, "offsets": {"a": n, ...}}]
"""
import json
import os
import subprocess
import sys
import tempfile


def probe_source(spec):
    lines = [f"#include {i}" for i in spec.get("includes", [])]
    lines += ["#include <stdio.h>", "#include <stddef.h>", "#include <stdalign.h>", "int main(void){"]
    for t in spec["types"]:
        ty = t["type"]
        lines.append(f'printf("T\\t{ty}\\t%zu\\t%zu", sizeof({ty}), alignof({ty}));')
        for f in t.get("fields", []):
            lines.append(f'printf("\\t{f}=%zu", offsetof({ty}, {f}));')
        lines.append('printf("\\n");')
    lines += ["return 0;}"]
    return "\n".join(lines)


def run(spec):
    with tempfile.TemporaryDirectory() as d:
        src, exe = os.path.join(d, "p.c"), os.path.join(d, "p")
        open(src, "w").write(probe_source(spec))
        subprocess.run(["cc", *spec.get("cflags", []), src, "-o", exe], check=True)
        out = subprocess.run([exe], check=True, capture_output=True, text=True).stdout
    rows = []
    for line in out.splitlines():
        parts = line.split("\t")
        offs = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in parts[4:]}
        rows.append({"type": parts[1], "size": int(parts[2]), "align": int(parts[3]), "offsets": offs})
    return rows


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print(__doc__)
        sys.exit(2)
    json.dump(run(json.load(open(sys.argv[1]))), open(sys.argv[2], "w"), indent=2)
