#!/usr/bin/env bash
# Derive the C-compiler fact tables for one source tree, so the exporter can tell
# compiled-out blocks from dropped ones and use real `sizeof` values.
#
#   scripts/derive_facts.sh <source-tree> <facts-dir> <defines-file>...
#   AUTOFORM_FACTS_DIR=<facts-dir> PARSE_STUBS=<facts-dir>/defines.txt ./autoform.sh <source-tree> Name
#
# Defines files hold one NAME or NAME=VALUE per line ('#' comments). The same list is used
# to parse and to ask the compiler, which the tables require. Each table records a digest
# of the source tree, and the exporter ignores a table made for a different tree.
set -euo pipefail
[ $# -ge 2 ] || { sed -n 2,11p "$0" >&2; exit 2; }
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SRC="$(cd "$1" && pwd)"; mkdir -p "$2"; FACTS="$(cd "$2" && pwd)"; shift 2
J="${JOERN_HOME:-$HOME/joern}"; [ -d "$J/joern-cli" ] && J="$J/joern-cli"
WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT

mkdir -p "$FACTS/layout"; cp -R "$ROOT/stubs" "$FACTS/"; rm -f "$FACTS"/layout/*.json
cat /dev/null "$@" | grep -v '^[[:space:]]*#' | grep -v '^[[:space:]]*$' > "$FACTS/defines.txt" || true
DEFS=()
while IFS= read -r line; do DEFS+=(--define "$line"); done < "$FACTS/defines.txt"

cd "$WORK"
"$J/joern-parse" "$SRC" --output "$WORK/cpg.bin" ${DEFS[@]+--frontend-args "${DEFS[@]}"} > parse.log 2>&1 \
  || { tail -20 parse.log >&2; exit 1; }
"$J/joern" --script "$ROOT/scripts/empty_blocks.sc" --param cpgPath="$WORK/cpg.bin" --param out="$WORK/blocks.tsv" \
  > blocks.log 2>&1 || { tail -20 blocks.log >&2; exit 1; }
python3 "$ROOT/scripts/preprocess_oracle.py" batch "$SRC" "$WORK/blocks.tsv" "$FACTS/layout/darkif.json" "$FACTS/defines.txt"

# First export: only to learn which `sizeof` sites the compiler needs answered.
"$J/joern" --script "$ROOT/cartographer/export_ast.sc" --param cpgPath="$WORK/cpg.bin" \
  --param out="$WORK/ast.json" --param factsDir="$FACTS" > export.log 2>&1 || true
[ -f ast.json.meta.json ] || { tail -20 export.log >&2; exit 1; }
python3 -c 'import json,sys; json.dump(json.load(open(sys.argv[1])).get("factRequests", []), open(sys.argv[2], "w"))' \
  ast.json.meta.json requests.json
python3 "$ROOT/scripts/layout_probe.py" "$SRC" requests.json "$FACTS/layout/sizeof.json" "$FACTS/defines.txt"
echo "derive_facts: tables in $FACTS/layout"
