"""Detect analysis-only exports (spec 011 Plan B, task T059).

`export_ast.sc --param whatIfNumeric=true` disables the `numeric:unknown-type` refusal so
the holes it masks can be measured. Such an export is not a translation anyone may rely
on: unresolved integer types fall back to 32-bit signed arithmetic. The compiler marks it
twice -- `"analysisOnly"` in the `<ast>.meta.json` sidecar and on every operation the
refusal would have rejected -- and every publishing step (Lean rendering, provenance
records, the provenance gate) calls `analysis_only_reason` and refuses a marked artifact.
"""
from __future__ import annotations

import json
from pathlib import Path

MARKER_KEY = "analysisOnly"
_NEEDLE = b'"' + MARKER_KEY.encode() + b'"'


def analysis_only_reason(artifact) -> str | None:
    """Why `artifact` is analysis-only, or None if it carries no marker."""
    path = Path(artifact)
    meta = Path(str(path) + ".meta.json")
    if meta.is_file():
        try:
            tag = json.loads(meta.read_text()).get(MARKER_KEY)
        except (OSError, ValueError, AttributeError):
            tag = None
        if tag:
            return f"{meta.name} declares {MARKER_KEY}={tag}"
    try:
        with open(path, "rb") as fh:
            tail = b""
            while True:
                chunk = fh.read(1 << 22)
                if not chunk:
                    break
                if _NEEDLE in tail + chunk:
                    return f"{path.name} contains {MARKER_KEY} nodes"
                tail = chunk[-len(_NEEDLE):]
    except OSError:
        return None
    return None


def refuse_message(artifact, reason: str) -> str:
    return (f"{artifact}: ANALYSIS-ONLY export ({reason}). It was produced with "
            f"whatIfNumeric=true and must not be rendered, recorded or published.")
