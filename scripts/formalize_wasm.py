#!/usr/bin/env python3
"""C -> clang (wasm64, -O0) -> relocatable Wasm object -> Lean `Autoform.Wasm.Module`.

The second intermediate representation (`Autoform/Lang/Wasm/`). It shares nothing with
the CPG route except the C source, so a function on which the two routes return
different values has a silent wrong answer in at least one of them.

Usage:
  scripts/formalize_wasm.py SRC.c... --out Model.lean --name Model [--json IR.json]
                                     [--cflags "..."] [--clang PATH]

What this does NOT trust or claim:
* clang's lowering is not verified, and it resolves C undefined behaviour silently.
* No linker is needed or used: the object's relocations are applied here, with a
  fixed layout (data from 0x400, a 1 MiB shadow stack above it, nothing below 0x400 so
  that C's null page is a hole; see `Module.nullGuard`).
* A relocation this script cannot resolve (an undefined data symbol, i.e. an `extern`
  object defined elsewhere) turns the instruction that uses it into `Instr.hole`; it
  never becomes a guessed address. An unresolved relocation inside initialised data
  taints the whole module, which the report says.
* Float arithmetic, SIMD, bulk table ops and reference types are holes.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CLANG_HINTS = ["/opt/homebrew/opt/llvm/bin/clang", "/opt/homebrew/opt/llvm@19/bin/clang",
               "/opt/homebrew/opt/llvm@18/bin/clang", "/usr/local/opt/llvm/bin/clang",
               "/usr/bin/clang-19", "/usr/bin/clang-18", "/usr/bin/clang"]
DATA_BASE = 0x400
STACK_SIZE = 1 << 20
PAGE = 65536

VALTYPE = {0x7F: "i32", 0x7E: "i64", 0x7D: "f32", 0x7C: "f64"}


class DecodeError(Exception):
    pass


# --------------------------------------------------------------------------- toolchain

def find_clang(explicit=None):
    cands = [explicit] if explicit else []
    cands += [os.environ.get("AUTOFORM_WASM_CLANG")] + CLANG_HINTS + [shutil.which("clang")]
    for c in cands:
        if not c or not os.path.isfile(c):
            continue
        try:
            r = subprocess.run([c, "-print-targets"], capture_output=True, text=True, timeout=30)
        except Exception:                                              # noqa: BLE001
            continue
        if "wasm64" in r.stdout:
            return c
    return None


def compile_object(src: Path, out: Path, clang: str, cflags=()):
    cmd = [clang, "--target=wasm64-unknown-unknown", "-O0", "-c", "-ffreestanding",
           "-fno-exceptions", "-w", "-include", "stddef.h", "-include", "stdint.h", *cflags, str(src), "-o", str(out)]
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"clang failed on {src}:\n{p.stderr[-3000:]}")
    return cmd


# --------------------------------------------------------------------------- reader

class Reader:
    def __init__(self, data: bytes, pos=0, end=None):
        self.d, self.p, self.end = data, pos, len(data) if end is None else end

    def byte(self):
        if self.p >= self.end:
            raise DecodeError("unexpected end")
        b = self.d[self.p]; self.p += 1
        return b

    def u(self):
        r = s = 0
        while True:
            b = self.byte(); r |= (b & 0x7F) << s; s += 7
            if not b & 0x80:
                return r

    def s(self, bits):
        r = s = 0
        while True:
            b = self.byte(); r |= (b & 0x7F) << s; s += 7
            if not b & 0x80:
                if s < bits + 7 and b & 0x40:
                    r -= 1 << s
                return r

    def bytes(self, n):
        if self.p + n > self.end:
            raise DecodeError("unexpected end")
        b = self.d[self.p:self.p + n]; self.p += n
        return b

    def name(self):
        return self.bytes(self.u()).decode("utf-8")

    def done(self):
        return self.p >= self.end


def write_padded_uleb(buf: bytearray, off: int, value: int, width: int):
    if value < 0 or value >= 1 << (7 * width):
        raise DecodeError(f"relocated value {value} does not fit {width}-byte LEB")
    for i in range(width):
        b = value & 0x7F; value >>= 7
        buf[off + i] = b | (0x80 if i < width - 1 else 0)


def write_padded_sleb(buf: bytearray, off: int, value: int, width: int):
    for i in range(width):
        b = value & 0x7F; value >>= 7
        buf[off + i] = b | (0x80 if i < width - 1 else 0)


# --------------------------------------------------------------------------- object

R_FUNCTION_INDEX_LEB, R_TABLE_INDEX_SLEB, R_TABLE_INDEX_I32 = 0, 1, 2
R_MEMORY_ADDR_LEB, R_MEMORY_ADDR_SLEB, R_MEMORY_ADDR_I32 = 3, 4, 5
R_TYPE_INDEX_LEB, R_GLOBAL_INDEX_LEB = 6, 7
R_MEMORY_ADDR_LEB64, R_MEMORY_ADDR_SLEB64, R_MEMORY_ADDR_I64 = 14, 15, 16
R_TABLE_INDEX_SLEB64, R_TABLE_INDEX_I64, R_TABLE_NUMBER_LEB = 18, 19, 20
R_FUNCTION_INDEX_I32 = 26
HAS_ADDEND = {3, 4, 5, 8, 9, 11, 14, 15, 16, 17, 21, 22, 23, 25}
# (encoding, width) of the patched field
FIELD = {0: ("uleb", 5), 1: ("sleb", 5), 2: ("u32", 4), 3: ("uleb", 5), 4: ("sleb", 5),
         5: ("u32", 4), 6: ("uleb", 5), 7: ("uleb", 5), 14: ("uleb", 10), 15: ("sleb", 10),
         16: ("u64", 8), 18: ("sleb", 10), 19: ("u64", 8), 20: ("uleb", 5), 26: ("u32", 4)}
SYM_FUNCTION, SYM_DATA, SYM_GLOBAL, SYM_SECTION, SYM_TAG, SYM_TABLE = range(6)
UNDEFINED, EXPLICIT_NAME = 0x10, 0x40


def read_sections(data: bytes):
    if data[:4] != b"\0asm" or data[4:8] != b"\1\0\0\0":
        raise DecodeError("not a Wasm binary (version 1)")
    r, secs = Reader(data, 8), []
    while not r.done():
        sid = r.byte(); size = r.u(); start = r.p
        name = None
        if sid == 0:
            name = Reader(data, start, start + size).name()
        secs.append({"id": sid, "start": start, "end": start + size, "name": name})
        r.p = start + size
    return secs


def parse_limits(r):
    flags = r.u(); mn = r.u(); mx = r.u() if flags & 1 else None
    return {"min": mn, "max": mx, "memory64": bool(flags & 4)}


def parse_valtype(r):
    b = r.byte()
    if b not in VALTYPE:
        raise DecodeError(f"unsupported value type 0x{b:02x}")
    return VALTYPE[b]


def parse_object(data: bytes):
    """Structure of a relocatable object, without decoding function bodies yet."""
    secs = read_sections(data)
    obj = {"types": [], "imports": [], "funcs": [], "globals": [], "segments": [],
           "symbols": [], "relocs": {}, "segment_info": [], "secs": secs, "memory64": True}
    for sec in secs:
        r = Reader(data, sec["start"], sec["end"])
        sid = sec["id"]
        if sid == 1:
            for _ in range(r.u()):
                if r.byte() != 0x60:
                    raise DecodeError("bad function type")
                ps = [parse_valtype(r) for _ in range(r.u())]
                rs = [parse_valtype(r) for _ in range(r.u())]
                obj["types"].append((ps, rs))
        elif sid == 2:
            for _ in range(r.u()):
                mod, fld, kind = r.name(), r.name(), r.byte()
                if kind == 0:
                    obj["imports"].append({"kind": "func", "name": f"{mod}.{fld}", "field": fld,
                                           "type": r.u()})
                elif kind == 1:
                    r.byte(); parse_limits(r)
                    obj["imports"].append({"kind": "table", "name": f"{mod}.{fld}"})
                elif kind == 2:
                    lim = parse_limits(r); obj["memory64"] = lim["memory64"]
                    obj["imports"].append({"kind": "memory", "name": f"{mod}.{fld}", "limits": lim})
                elif kind == 3:
                    t = parse_valtype(r); mut = r.byte()
                    obj["imports"].append({"kind": "global", "name": f"{mod}.{fld}", "type": t,
                                           "mut": mut})
                else:
                    raise DecodeError(f"import kind {kind}")
        elif sid == 3:
            obj["funcs"] = [{"type": r.u()} for _ in range(r.u())]
        elif sid == 5:
            for _ in range(r.u()):
                obj["memory64"] = parse_limits(r)["memory64"]
        elif sid == 6:
            for _ in range(r.u()):
                t = parse_valtype(r); r.byte()
                op = r.byte()
                if op == 0x41: v = r.s(32)
                elif op == 0x42: v = r.s(64)
                else: raise DecodeError(f"global initializer opcode 0x{op:02x}")
                if r.byte() != 0x0B: raise DecodeError("global initializer end")
                obj["globals"].append({"type": t, "init": v})
        elif sid == 10:
            n = r.u()
            if n != len(obj["funcs"]):
                raise DecodeError("function/code count mismatch")
            for i in range(n):
                size = r.u(); start = r.p
                obj["funcs"][i]["body_start"], obj["funcs"][i]["body_end"] = start, start + size
                r.p = start + size
        elif sid == 11:
            for _ in range(r.u()):
                flag = r.u()
                if flag == 1:
                    raise DecodeError("passive data segment")
                if flag == 2: r.u()
                op = r.byte()
                off = r.s(32) if op == 0x41 else r.s(64) if op == 0x42 else None
                if off is None or r.byte() != 0x0B:
                    raise DecodeError("data offset expression")
                n = r.u(); start = r.p; r.p += n
                obj["segments"].append({"offset": off, "start": start, "size": n})
        elif sid == 0 and sec["name"] == "linking":
            r.name(); version = r.u()
            if version != 2:
                raise DecodeError(f"linking section version {version}")
            while not r.done():
                kind = r.byte(); size = r.u(); end = r.p + size
                if kind == 5:                                    # WASM_SEGMENT_INFO
                    for _ in range(r.u()):
                        obj["segment_info"].append({"name": r.name(), "align": r.u(),
                                                    "flags": r.u()})
                elif kind == 8:                                  # WASM_SYMBOL_TABLE
                    for _ in range(r.u()):
                        k = r.byte(); flags = r.u(); sym = {"kind": k, "flags": flags}
                        if k in (SYM_FUNCTION, SYM_GLOBAL, SYM_TAG, SYM_TABLE):
                            sym["index"] = r.u()
                            if not flags & UNDEFINED or flags & EXPLICIT_NAME:
                                sym["name"] = r.name()
                        elif k == SYM_DATA:
                            sym["name"] = r.name()
                            if not flags & UNDEFINED:
                                sym["segment"], sym["offset"], sym["size"] = r.u(), r.u(), r.u()
                        elif k == SYM_SECTION:
                            sym["index"] = r.u()
                        obj["symbols"].append(sym)
                r.p = end
        elif sid == 0 and sec["name"] and sec["name"].startswith("reloc."):
            r.name(); target = r.u(); entries = []
            for _ in range(r.u()):
                t = r.byte(); off = r.u(); idx = r.u()
                add = r.s(64) if t in HAS_ADDEND else 0
                entries.append((t, off, idx, add))
            obj["relocs"][target] = entries
    return obj


def layout(obj):
    """Place data segments from DATA_BASE upward, aligned as the object asks."""
    bases, cur = [], DATA_BASE
    for i, seg in enumerate(obj["segments"]):
        align = 1 << obj["segment_info"][i]["align"] if i < len(obj["segment_info"]) else 16
        cur = (cur + align - 1) // align * align
        bases.append(cur); cur += seg["size"]
    stack_top = (cur + 15) // 16 * 16 + STACK_SIZE
    return bases, stack_top


def apply_relocations(data: bytes, obj, bases):
    """Patch every relocated field in place. Returns (bytes, table, unresolved) where
    `unresolved` maps an absolute byte offset to the reason it could not be resolved."""
    buf = bytearray(data)
    table, slot_of, unresolved = [None], {}, {}
    syms = obj["symbols"]
    for sec_index, entries in obj["relocs"].items():
        sec = obj["secs"][sec_index]
        for t, off, idx, add in entries:
            at = sec["start"] + off
            if t not in FIELD:
                unresolved[at] = f"relocation-type-{t}"; continue
            enc, width = FIELD[t]
            if t == R_TYPE_INDEX_LEB:
                value = idx
            else:
                sym = syms[idx]
                if t in (R_FUNCTION_INDEX_LEB, R_FUNCTION_INDEX_I32, R_GLOBAL_INDEX_LEB,
                         R_TABLE_NUMBER_LEB):
                    value = sym["index"] if t != R_TABLE_NUMBER_LEB else 0
                elif t in (R_TABLE_INDEX_SLEB, R_TABLE_INDEX_I32, R_TABLE_INDEX_SLEB64,
                           R_TABLE_INDEX_I64):
                    fi = sym["index"]
                    if fi not in slot_of:
                        slot_of[fi] = len(table); table.append(fi)
                    value = slot_of[fi]
                elif sym["kind"] == SYM_DATA:
                    if sym["flags"] & UNDEFINED:
                        unresolved[at] = f"extern-data:{sym['name']}"; continue
                    value = bases[sym["segment"]] + sym["offset"] + add
                else:
                    unresolved[at] = f"relocation-type-{t}"; continue
            if enc == "uleb":
                write_padded_uleb(buf, at, value, width)
            elif enc == "sleb":
                write_padded_sleb(buf, at, value, width)
            elif enc == "u32":
                struct.pack_into("<I", buf, at, value & 0xFFFFFFFF)
            else:
                struct.pack_into("<Q", buf, at, value & 0xFFFFFFFFFFFFFFFF)
    return bytes(buf), table, unresolved


# --------------------------------------------------------------------------- code

INT_OPS = {}
for base, ty in ((0x45, "i32"), (0x50, "i64")):
    for k, n in enumerate(["eqz", "eq", "ne", "lt_s", "lt_u", "gt_s", "gt_u", "le_s", "le_u",
                           "ge_s", "ge_u"]):
        INT_OPS[base + k] = f"{ty}.{n}"
for base, ty in ((0x67, "i32"), (0x79, "i64")):
    for k, n in enumerate(["clz", "ctz", "popcnt", "add", "sub", "mul", "div_s", "div_u",
                           "rem_s", "rem_u", "and", "or", "xor", "shl", "shr_s", "shr_u",
                           "rotl", "rotr"]):
        INT_OPS[base + k] = f"{ty}.{n}"
INT_OPS.update({0xA7: "i32.wrap_i64", 0xAC: "i64.extend_i32_s", 0xAD: "i64.extend_i32_u",
                0xBC: "i32.reinterpret_f32", 0xBD: "i64.reinterpret_f64",
                0xBE: "f32.reinterpret_i32", 0xBF: "f64.reinterpret_i64",
                0xC0: "i32.extend8_s", 0xC1: "i32.extend16_s", 0xC2: "i64.extend8_s",
                0xC3: "i64.extend16_s", 0xC4: "i64.extend32_s"})
FLOAT_NAMES = {}
for base, ty in ((0x5B, "f32"), (0x61, "f64")):
    for k, n in enumerate(["eq", "ne", "lt", "gt", "le", "ge"]):
        FLOAT_NAMES[base + k] = f"{ty}.{n}"
for base, ty in ((0x8B, "f32"), (0x99, "f64")):
    for k, n in enumerate(["abs", "neg", "ceil", "floor", "trunc", "nearest", "sqrt", "add",
                           "sub", "mul", "div", "min", "max", "copysign"]):
        FLOAT_NAMES[base + k] = f"{ty}.{n}"
for op, n in zip(range(0xA8, 0xBC), ["i32.trunc_f32_s", "i32.trunc_f32_u", "i32.trunc_f64_s",
                 "i32.trunc_f64_u", None, None, "i64.trunc_f32_s", "i64.trunc_f32_u",
                 "i64.trunc_f64_s", "i64.trunc_f64_u", "f32.convert_i32_s", "f32.convert_i32_u",
                 "f32.convert_i64_s", "f32.convert_i64_u", "f32.demote_f64", "f64.convert_i32_s",
                 "f64.convert_i32_u", "f64.convert_i64_s", "f64.convert_i64_u", "f64.promote_f32"]):
    if n:
        FLOAT_NAMES[op] = n
LOADS = {0x28: ("i32", 4, False), 0x29: ("i64", 8, False), 0x2A: ("f32", 4, False),
         0x2B: ("f64", 8, False), 0x2C: ("i32", 1, True), 0x2D: ("i32", 1, False),
         0x2E: ("i32", 2, True), 0x2F: ("i32", 2, False), 0x30: ("i64", 1, True),
         0x31: ("i64", 1, False), 0x32: ("i64", 2, True), 0x33: ("i64", 2, False),
         0x34: ("i64", 4, True), 0x35: ("i64", 4, False)}
STORES = {0x36: ("i32", 4), 0x37: ("i64", 8), 0x38: ("f32", 4), 0x39: ("f64", 8),
          0x3A: ("i32", 1), 0x3B: ("i32", 2), 0x3C: ("i64", 1), 0x3D: ("i64", 2),
          0x3E: ("i64", 4)}


class Body:
    """Structured decode of one function body into nested JSON instructions."""

    def __init__(self, data, start, end, types, unresolved, hole_globals, n_func):
        self.r = Reader(data, start, end)
        self.types, self.unresolved = types, unresolved
        self.hole_globals, self.n_func = hole_globals, n_func

    def blocktype(self):
        b = self.r.d[self.r.p]
        if b == 0x40:
            self.r.p += 1; return {"params": 0, "results": 0}
        if b in VALTYPE:
            self.r.p += 1; return {"params": 0, "results": 1}
        ti = self.r.s(33)
        ps, rs = self.types[ti]
        return {"params": len(ps), "results": len(rs)}

    def memarg(self):
        align = self.r.u()
        if align & 0x40:
            if self.r.u() != 0:
                raise DecodeError("multi-memory")
        return self.r.u()

    def seq(self):
        """Instructions up to `end` or `else`; returns (list, terminator)."""
        out = []
        while True:
            start = self.r.p
            op = self.r.byte()
            if op in (0x0B, 0x05):
                return out, op
            ins = self.instr(op)
            hit = [why for at, why in self.unresolved.items() if start <= at < self.r.p]
            out.append({"k": "hole", "reason": hit[0]} if hit else ins)

    def instr(self, op):
        r = self.r
        if op == 0x00: return {"k": "unreachable"}
        if op == 0x01: return {"k": "nop"}
        if op in (0x02, 0x03):
            bt = self.blocktype(); body, term = self.seq()
            if term != 0x0B: raise DecodeError("else outside if")
            return {"k": "block" if op == 0x02 else "loop", "bt": bt, "body": body}
        if op == 0x04:
            bt = self.blocktype(); thn, term = self.seq(); els = []
            if term == 0x05:
                els, term = self.seq()
            return {"k": "if", "bt": bt, "then": thn, "else": els}
        if op == 0x0C: return {"k": "br", "d": r.u()}
        if op == 0x0D: return {"k": "br_if", "d": r.u()}
        if op == 0x0E:
            ts = [r.u() for _ in range(r.u())]
            return {"k": "br_table", "targets": ts, "default": r.u()}
        if op == 0x0F: return {"k": "return"}
        if op == 0x10:
            f = r.u()
            if f >= self.n_func: raise DecodeError("call index")
            return {"k": "call", "f": f}
        if op == 0x11:
            ti = r.u(); tab = r.u()
            if tab != 0: return {"k": "hole", "reason": "call_indirect:table"}
            return {"k": "call_indirect", "type": ti}
        if op == 0x1A: return {"k": "drop"}
        if op == 0x1B: return {"k": "select"}
        if op == 0x1C:
            for _ in range(r.u()): r.byte()
            return {"k": "select"}
        if op in (0x20, 0x21, 0x22):
            return {"k": ["local.get", "local.set", "local.tee"][op - 0x20], "i": r.u()}
        if op in (0x23, 0x24):
            g = r.u()
            if g in self.hole_globals:
                return {"k": "hole", "reason": f"import-global:{self.hole_globals[g]}"}
            return {"k": "global.get" if op == 0x23 else "global.set", "i": g}
        if op in (0x25, 0x26):
            r.u(); return {"k": "hole", "reason": "table.get/set"}
        if op in LOADS:
            off = self.memarg(); ty, n, sg = LOADS[op]
            return {"k": "load", "ty": ty, "bytes": n, "signed": sg, "offset": off}
        if op in STORES:
            off = self.memarg(); ty, n = STORES[op]
            return {"k": "store", "ty": ty, "bytes": n, "offset": off}
        if op in (0x3F, 0x40):
            r.byte(); return {"k": "memory.size" if op == 0x3F else "memory.grow"}
        if op == 0x41: return {"k": "const", "ty": "i32", "bits": r.s(32) & 0xFFFFFFFF}
        if op == 0x42: return {"k": "const", "ty": "i64", "bits": r.s(64) & 0xFFFFFFFFFFFFFFFF}
        if op == 0x43: return {"k": "const", "ty": "f32", "bits": struct.unpack("<I", r.bytes(4))[0]}
        if op == 0x44: return {"k": "const", "ty": "f64", "bits": struct.unpack("<Q", r.bytes(8))[0]}
        if op in INT_OPS: return {"k": "num", "op": INT_OPS[op]}
        if op in FLOAT_NAMES: return {"k": "hole", "reason": f"float:{FLOAT_NAMES[op]}"}
        if op == 0xD0: r.byte(); return {"k": "hole", "reason": "ref.null"}
        if op == 0xD1: return {"k": "hole", "reason": "ref.is_null"}
        if op == 0xD2: r.u(); return {"k": "hole", "reason": "ref.func"}
        if op == 0xFC:
            sub = r.u()
            if sub <= 7: return {"k": "hole", "reason": f"float:trunc_sat.{sub}"}
            if sub == 8: r.u(); r.byte(); return {"k": "hole", "reason": "memory.init"}
            if sub == 9: r.u(); return {"k": "hole", "reason": "data.drop"}
            if sub == 10: r.byte(); r.byte(); return {"k": "memory.copy"}
            if sub == 11: r.byte(); return {"k": "memory.fill"}
            raise DecodeError(f"0xFC {sub}")
        raise DecodeError(f"opcode 0x{op:02x}")

    def decode(self):
        locals_ = []
        for _ in range(self.r.u()):
            n = self.r.u(); t = parse_valtype(self.r)
            if n > 100000: raise DecodeError("local count")
            locals_ += [t] * n
        body, term = self.seq()
        if term != 0x0B or not self.r.done():
            raise DecodeError("trailing bytes after function body")
        return locals_, body


def static_holes(ins):
    out = []
    for i in ins:
        if i["k"] == "hole": out.append(i["reason"])
        for key in ("body", "then", "else"):
            if key in i: out += static_holes(i[key])
    return out


def to_ir(data: bytes, origin: str):
    obj = parse_object(data)
    bases, stack_top = layout(obj)
    data2, table, unresolved = apply_relocations(data, obj, bases)
    fimports = [i for i in obj["imports"] if i["kind"] == "func"]
    gimports = [i for i in obj["imports"] if i["kind"] == "global"]
    n_func = len(fimports) + len(obj["funcs"])
    names = {}
    for s in obj["symbols"]:
        if s["kind"] == SYM_FUNCTION and "name" in s and not s["flags"] & UNDEFINED:
            names[s["index"]] = s["name"]
    funcs = []
    for imp in fimports:
        ps, rs = obj["types"][imp["type"]]
        funcs.append({"name": imp["field"], "params": ps, "results": rs, "import": imp["name"]})
    globals_, hole_globals = [], {}
    for gi, g in enumerate(gimports):
        if g["name"] == "env.__stack_pointer":
            globals_.append({"ty": g["type"], "bits": stack_top})
        else:
            hole_globals[gi] = g["name"]; globals_.append({"ty": g["type"], "bits": 0})
    for g in obj["globals"]:
        globals_.append({"ty": g["type"], "bits": g["init"] & ((1 << 64) - 1)})
    report = {}
    for k, fn in enumerate(obj["funcs"]):
        idx = len(fimports) + k
        ps, rs = obj["types"][fn["type"]]
        name = names.get(idx, f"func{idx}")
        try:
            locals_, body = Body(data2, fn["body_start"], fn["body_end"], obj["types"],
                                 unresolved, hole_globals, n_func).decode()
        except DecodeError as e:
            locals_, body = [], [{"k": "hole", "reason": f"decode:{e}"}]
        if any(t in ("f32", "f64") for t in ps + rs):
            body = [{"k": "hole", "reason": "float-signature"}]
        funcs.append({"name": name, "params": ps, "results": rs, "locals": locals_, "body": body})
        report[name] = sorted(set(static_holes(body)))
    data_unresolved = sorted({why for at, why in unresolved.items()
                              if any(s["start"] <= at < s["start"] + s["size"] for s in obj["segments"])})
    segs = [{"offset": b, "bytes": list(data2[s["start"]:s["start"] + s["size"]])}
            for b, s in zip(bases, obj["segments"])]
    pages = (stack_top + PAGE - 1) // PAGE
    return {"origin": origin, "memory64": obj["memory64"], "types": obj["types"],
            "funcs": funcs, "globals": globals_, "table": table, "data": segs,
            "pages": pages, "nullGuard": DATA_BASE,
            "taint": data_unresolved, "holes": report}


# --------------------------------------------------------------------------- Lean

def lean_str(s):
    return json.dumps(s, ensure_ascii=False)


def lty(t):
    return "." + t


def lval(ty, bits):
    return f"(.{ty} {bits})"


def lbt(bt):
    return f"⟨{bt['params']}, {bt['results']}⟩"


def lins(i):
    k = i["k"]
    simple = {"unreachable": ".unreachable", "nop": ".nop", "return": ".return_",
              "drop": ".drop", "select": ".select", "memory.size": ".memorySize",
              "memory.grow": ".memoryGrow", "memory.copy": ".memoryCopy",
              "memory.fill": ".memoryFill"}
    if k in simple: return simple[k]
    if k == "block": return f"(.block {lbt(i['bt'])} {lseq(i['body'])})"
    if k == "loop": return f"(.loop {lbt(i['bt'])} {lseq(i['body'])})"
    if k == "if": return f"(.if_ {lbt(i['bt'])} {lseq(i['then'])} {lseq(i['else'])})"
    if k == "br": return f"(.br {i['d']})"
    if k == "br_if": return f"(.brIf {i['d']})"
    if k == "br_table": return f"(.brTable {i['targets']} {i['default']})"
    if k == "call": return f"(.call {i['f']})"
    if k == "call_indirect": return f"(.callIndirect {i['type']})"
    if k == "local.get": return f"(.localGet {i['i']})"
    if k == "local.set": return f"(.localSet {i['i']})"
    if k == "local.tee": return f"(.localTee {i['i']})"
    if k == "global.get": return f"(.globalGet {i['i']})"
    if k == "global.set": return f"(.globalSet {i['i']})"
    if k == "load":
        return (f"(.load ⟨{lty(i['ty'])}, {i['bytes']}, {'true' if i['signed'] else 'false'}, "
                f"{i['offset']}⟩)")
    if k == "store": return f"(.store ⟨{lty(i['ty'])}, {i['bytes']}, false, {i['offset']}⟩)"
    if k == "const": return f"(.const {lval(i['ty'], i['bits'])})"
    if k == "num": return f"(.num {lean_str(i['op'])})"
    if k == "hole": return f"(.hole {lean_str(i['reason'])})"
    raise ValueError(k)


CHUNK = 48


def lseq(ins):
    """A list literal, split into appended chunks so long bodies elaborate."""
    if not ins: return "[]"
    parts = ["[" + ", ".join(lins(i) for i in ins[j:j + CHUNK]) + "]"
             for j in range(0, len(ins), CHUNK)]
    return parts[0] if len(parts) == 1 else "(" + " ++ ".join(parts) + ")"


def lean_ident(name):
    return "f_" + "".join(c if c.isalnum() else "_" for c in name)


def render_lean(ir, module_name):
    ns = f"Autoform.Generated.Wasm.{module_name}"
    out = ["import Autoform.Lang.Wasm.Semantics", "",
           f"/-! Generated by scripts/formalize_wasm.py from {ir['origin']}. Do not edit. -/", "",
           "set_option maxRecDepth 20000", "", f"namespace {ns}", "open Autoform.Wasm", ""]
    fnames = []
    for i, f in enumerate(ir["funcs"]):
        ident = f"{lean_ident(f['name'])}_{i}"
        fnames.append(ident)
        ty = f"⟨[{', '.join(map(lty, f['params']))}], [{', '.join(map(lty, f['results']))}]⟩"
        if "import" in f:
            out.append(f"def {ident} : Func := {{ name := {lean_str(f['name'])}, type := {ty}, "
                       f"importName := some {lean_str(f['import'])} }}")
        else:
            out.append(f"def {ident} : Func :=\n  {{ name := {lean_str(f['name'])}, type := {ty},\n"
                       f"    locals := [{', '.join(map(lty, f['locals']))}],\n"
                       f"    body := {lseq(f['body'])} }}")
        out.append("")
    types = ", ".join(f"⟨[{', '.join(map(lty, p))}], [{', '.join(map(lty, r))}]⟩"
                      for p, r in ir["types"])
    table = ", ".join("none" if t is None else f"some {t}" for t in ir["table"])
    data = ", ".join(f"⟨{s['offset']}, {s['bytes']}⟩" for s in ir["data"])
    globals_ = ", ".join(lval(g["ty"], g["bits"]) for g in ir["globals"])
    out += ["def module : Module :=",
            f"  {{ origin := {lean_str(ir['origin'])}, memory64 := {'true' if ir['memory64'] else 'false'},",
            f"    types := [{types}],",
            f"    funcs := [{', '.join(fnames)}],",
            f"    globals := [{globals_}],",
            f"    table := [{table}],",
            f"    data := [{data}],",
            f"    pages := {ir['pages']}, nullGuard := {ir['nullGuard']} }}", "",
            f"end {ns}", ""]
    return "\n".join(out)


def formalize(srcs, out_lean: Path, module_name: str, cflags=(), clang=None, json_out=None):
    clang = find_clang(clang)
    if not clang:
        raise RuntimeError("no clang with a wasm64 target (Apple clang has none; "
                           "`brew install llvm` or set AUTOFORM_WASM_CLANG)")
    work = Path(tempfile.mkdtemp(prefix="wasmir-"))
    try:
        if len(srcs) != 1:
            # one translation unit, so cross-file calls resolve without a linker
            unit = work / "unit.c"
            unit.write_text("".join(f'#include "{Path(s).resolve()}"\n' for s in srcs))
            src = unit
        else:
            src = Path(srcs[0]).resolve()
        obj_path = work / "unit.o"
        cmd = compile_object(src, obj_path, clang, cflags)
        data = obj_path.read_bytes()
        ver = subprocess.run([clang, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
        origin = (f"{', '.join(Path(s).name for s in srcs)}; {ver}; "
                  f"{' '.join(cmd[1:-3])}; object sha256 {hashlib.sha256(data).hexdigest()[:16]}")
        ir = to_ir(data, origin)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    out_lean.write_text(render_lean(ir, module_name))
    if json_out:
        Path(json_out).write_text(json.dumps(ir, indent=1))
    return ir


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("srcs", nargs="+")
    ap.add_argument("--out", required=True)
    ap.add_argument("--name", default="Model")
    ap.add_argument("--json")
    ap.add_argument("--cflags", default="")
    ap.add_argument("--clang")
    a = ap.parse_args(argv)
    ir = formalize(a.srcs, Path(a.out), a.name, a.cflags.split(), a.clang, a.json)
    defined = {n: h for n, h in ir["holes"].items()}
    free = sum(1 for h in defined.values() if not h)
    print(f"wasm IR: {len(defined)} functions, {free} statically hole-free"
          + (f"; TAINTED by unresolved data relocations: {ir['taint']}" if ir["taint"] else ""))
    for n, h in sorted(defined.items()):
        if h: print(f"  {n}: {', '.join(h)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
