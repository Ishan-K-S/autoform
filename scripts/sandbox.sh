#!/usr/bin/env bash
# Run a command in the capped test sandbox (docker/sandbox.Dockerfile).
#
#   scripts/sandbox.sh lake build
#   scripts/sandbox.sh python3 -m pytest tests/test_wasm_ir.py -q
#   scripts/sandbox.sh python3 scripts/c_fixture_check.py --wasm tests/fixtures/bytes/walk.c
#
# Caps are HARD: memory with swap disabled, CPU quota, CPU set and a process limit.
# Hitting the memory cap kills a process inside the container, never anything on the
# host. Lake still runs several Lean jobs at once, and they all share the memory cap.
# Override with AUTOFORM_SANDBOX_MEM (default 6g), AUTOFORM_SANDBOX_CPUS (default 6) and
# AUTOFORM_SANDBOX_VOLUME (the .lake volume; default autoform-sandbox-lake).
# AUTOFORM_SANDBOX_TMP mounts something at the container's /tmp, so that files one run
# leaves there are still there for the next: a Docker volume name (scripts/ci_local.py
# uses one), or a host directory if it contains a `/`. A volume lives in Docker's Linux
# VM, so file locks, symlinks and permissions behave as on Linux; a macOS directory
# mounted over /tmp does not do all three (tests that lock or unpack files fail on it).
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MEM="${AUTOFORM_SANDBOX_MEM:-6g}"
CPUS="${AUTOFORM_SANDBOX_CPUS:-6}"
# The tag names the toolchain and hashes everything the image is built from, so a changed
# Dockerfile or requirements.txt builds a new image instead of reusing a stale one.
INPUTS_HASH="$(cat "$ROOT/docker/sandbox.Dockerfile" "$ROOT/lean-toolchain" "$ROOT/requirements.txt" "$ROOT/requirements-machine.txt" | { sha256sum 2>/dev/null || shasum -a 256; } | cut -c1-12)"
IMAGE="autoform-sandbox:$(cat "$ROOT/lean-toolchain" | tr -c 'A-Za-z0-9.\n' '-' | tr -d '\n')-$INPUTS_HASH"

docker info >/dev/null 2>&1 || { echo "sandbox: Docker is not running (start Docker Desktop)" >&2; exit 2; }
if ! docker image inspect "$IMAGE" >/dev/null 2>&1; then
  echo "sandbox: building $IMAGE (first run only)" >&2
  docker build -f "$ROOT/docker/sandbox.Dockerfile" -t "$IMAGE" \
    --build-arg LEAN_TOOLCHAIN="$(cat "$ROOT/lean-toolchain")" \
    --build-arg PY_REQS="$(cat "$ROOT/requirements.txt" "$ROOT/requirements-machine.txt" | grep -v '^ *#' | xargs)" "$ROOT/docker" >&2
fi

# A separate checkout (e.g. a baseline commit) should pass its own volume name so the
# two Linux builds do not overwrite each other.
mounts=(-v "$ROOT":/work -v "${AUTOFORM_SANDBOX_VOLUME:-autoform-sandbox-lake}":/work/.lake)
if [ -d "${JOERN_HOME:-$HOME/joern}" ]; then
  mounts+=(-v "${JOERN_HOME:-$HOME/joern}":/opt/joern:ro -e JOERN_HOME=/opt/joern)
fi
if [ -n "${AUTOFORM_SANDBOX_TMP:-}" ]; then
  case "$AUTOFORM_SANDBOX_TMP" in
    */*) mkdir -p "$AUTOFORM_SANDBOX_TMP"
         mounts+=(-v "$(cd "$AUTOFORM_SANDBOX_TMP" && pwd)":/tmp) ;;
    *)   mounts+=(-v "$AUTOFORM_SANDBOX_TMP":/tmp) ;;
  esac
fi
tty=(); [ -t 0 ] && [ -t 1 ] && tty=(-t)

# A name lets a watchdog (scripts/guarded_run.py) slow, pause or kill this container.
# AUTOFORM_SANDBOX_EXTRA adds docker arguments (words split on spaces).
extra=()
[ -n "${AUTOFORM_SANDBOX_NAME:-}" ] && extra+=(--name "$AUTOFORM_SANDBOX_NAME")
[ -n "${AUTOFORM_SANDBOX_EXTRA:-}" ] && read -r -a more <<<"$AUTOFORM_SANDBOX_EXTRA" && extra+=("${more[@]}")

exec docker run --rm -i ${tty[@]+"${tty[@]}"} --init \
  ${extra[@]+"${extra[@]}"} \
  --memory "$MEM" --memory-swap "$MEM" --oom-score-adj 500 \
  --cpus "$CPUS" --cpuset-cpus "0-$((CPUS - 1))" \
  --pids-limit 4096 --ulimit nofile=65536:65536 \
  -e JAVA_OPTS="-Xmx3g" \
  "${mounts[@]}" -w /work "$IMAGE" "$@"
