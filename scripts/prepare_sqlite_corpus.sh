#!/usr/bin/env bash
# Prepare a SQLite source tree for Joern: copy <checkout>/src to <out> and generate the
# headers a plain checkout lacks (sqlite3.h, parse.h, opcodes.h, keywordhash.h).
#
# Why (spec 011, US2/US3): without sqlite3.h, Joern has no declaration for sqlite3_file,
# sqlite3_vtab, sqlite3_int64, sqlite3_vfs, ... so every use is an unresolved/opaque type
# (op:cast:opaque-type, op:sizeOf:opaque-type, struct layouts that embed them).
#
# Also (spec 011 Plan B, research.md §23): in the PREPARED copy of sqlite3ext.h only, the
# block that rewrites every sqlite3_xxx into sqlite3_api->xxx (a function table the host
# fills at load time) is disabled with `#if 0`. Analysis assumption, recorded in the
# ledger: sqlite3_api->f is sqlite3_f, i.e. extensions are analysed as statically linked.
# SQLITE_CORE is NOT defined (that would compile 679 functions out). Set
# PREPARE_KEEP_EXT_REWRITE=1 to keep the rewrite (reproduces the pre-Plan-B baseline).
# Every applied patch is listed in <out-dir>/prepared.json.
#
# Usage: scripts/prepare_sqlite_corpus.sh <sqlite-checkout> <out-dir>
# Needs: cc, tclsh, sed, python3. Nothing is written under <checkout>.
set -euo pipefail
CK="${1:?usage: prepare_sqlite_corpus.sh <sqlite-checkout> <out-dir>}"
OUT="${2:?usage: prepare_sqlite_corpus.sh <sqlite-checkout> <out-dir>}"
mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"; CK="$(cd "$CK" && pwd)"
rm -rf "$OUT"; mkdir -p "$OUT"; cp -R "$CK/src/." "$OUT/"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT

# The real generator: substitutes version/source-id, adds the SQLITE_CDECL/SQLITE_CALLBACK
# calling-convention macros and the closing #endif. (A plain sed of sqlite.h.in leaves the
# header unterminated.) It warns about the missing SCM manifest and uses a placeholder id.
# It needs ./mksourceid built in the CURRENT directory and reads $CK/manifest.
cc -O0 -o "$T/mksourceid" "$CK/tool/mksourceid.c"
( cd "$T" && tclsh "$CK/tool/mksqlite3h.tcl" "$CK" -o "$OUT/sqlite3.h" 2>/dev/null )

cc -O0 -o "$T/lemon" "$CK/tool/lemon.c"
cp "$CK/src/parse.y" "$T/parse.y"; cp "$CK/tool/lempar.c" "$T/lempar.c"
( cd "$T" && ./lemon -S parse.y >/dev/null 2>&1 )
cp "$T/parse.h" "$OUT/parse.h"
cat "$OUT/parse.h" "$CK/src/vdbe.c" | tclsh "$CK/tool/mkopcodeh.tcl" > "$OUT/opcodes.h"
cc -O0 -o "$T/mkkw" "$CK/tool/mkkeywordhash.c"; "$T/mkkw" > "$OUT/keywordhash.h"
python3 - "$OUT" "$CK" "${PREPARE_KEEP_EXT_REWRITE:-0}" <<'PY'
import hashlib, json, subprocess, sys
out, ck, keep = sys.argv[1], sys.argv[2], sys.argv[3] == "1"
patches = []
if not keep:
    p = out + "/sqlite3ext.h"
    s = open(p).read()
    guard = "#if !defined(SQLITE_CORE) && !defined(SQLITE_OMIT_LOAD_EXTENSION)\n"
    first = "#define sqlite3_aggregate_context"
    at = s.find(first)
    start = s.rfind(guard, 0, at) if at >= 0 else -1
    # Exactly one rewrite block, and the guard patched is the one that directly opens it
    # (the header has a second, unrelated block with the same guard further down).
    if at < 0 or start < 0 or s.count(first) != 1 or s[start + len(guard):at].strip():
        sys.exit("prepare_sqlite_corpus: sqlite3ext.h rewrite block not found exactly once; "
                 "refusing to guess (upstream layout changed?)")
    repl = "#if 0 /* spec 011: analyse extensions as statically linked -- sqlite3_xxx() stays a direct call */\n"
    before = hashlib.sha256(s.encode()).hexdigest()
    s = s[:start] + repl + s[start + len(guard):]
    open(p, "w").write(s)
    patches.append({"file": "sqlite3ext.h", "line": s[:start].count("\n") + 1,
                    "from": guard.strip(), "to": repl.strip(),
                    "sha256_before": before, "sha256_after": hashlib.sha256(s.encode()).hexdigest(),
                    "assumption": "sqlite3_api->f is sqlite3_f (extensions analysed as statically linked)",
                    "evidence": "specs/011-reach-80pct-structural-rework/research.md section 23"})
try:
    rev = subprocess.run(["git", "-C", ck, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
except OSError:
    rev = ""
json.dump({"checkout": ck, "checkoutRevision": rev or None,
           "generated": ["sqlite3.h", "parse.h", "opcodes.h", "keywordhash.h"],
           "patches": patches}, open(out + "/prepared.json", "w"), indent=2)
PY
echo "prepared $OUT: $(ls "$OUT"/sqlite3.h "$OUT"/parse.h "$OUT"/opcodes.h "$OUT"/keywordhash.h | wc -l)/4 generated headers" \
  "$( [ "${PREPARE_KEEP_EXT_REWRITE:-0}" = 1 ] && echo '(sqlite3ext.h rewrite kept)' || echo '+ sqlite3ext.h rewrite disabled')"
