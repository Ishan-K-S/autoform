#!/usr/bin/env python3
"""Local neural whole-proof proposer for the Autoform portfolio (STRATEGY.md §5, tier 3).

Reads a pretty-printed Lean 4 goal on stdin, asks a *locally running* model for
candidate tactic scripts, and prints one candidate per line (tactics separated by
`;`). Nothing here is trusted: every candidate is re-elaborated by Lean, must close
the goal, and the resulting term is screened for `sorryAx`, metavariables and
non-standard axioms before it counts. A hallucinated proof simply fails to
elaborate; the worst case is wasted time.

Backends, selected by AUTOFORM_NEURAL_BACKEND:
  "ollama" (default) — a locally running model. No API key, no egress beyond localhost.
  "openai"           — the OpenAI API.    Requires OPENAI_API_KEY    *in the environment*.
  "anthropic"        — the Anthropic API. Requires ANTHROPIC_API_KEY *in the environment*
                       and the `anthropic` SDK importable by the interpreter that runs
                       this script (on macOS, mixed arm64/x86_64 Pythons will each need
                       their own install — the failure is a dlopen arch mismatch, not a
                       missing package).

Model selection: the three backends take mutually incompatible model ids (an ollama tag,
an Anthropic id, an OpenAI id), so one shared name cannot be right for more than one of
them. The model is read from AUTOFORM_NEURAL_MODEL_<BACKEND> (the backend name
uppercased: AUTOFORM_NEURAL_MODEL_OLLAMA, AUTOFORM_NEURAL_MODEL_ANTHROPIC,
AUTOFORM_NEURAL_MODEL_OPENAI), then from AUTOFORM_NEURAL_MODEL, then the backend's
default (qwen2.5:7b, claude-opus-5-5, gpt-4o-mini).

The key is never read from a file and never written to one. Do not add it to the repo:
this project is public, and a committed key is a credential leak, not a configuration
detail.

Disabled unless AUTOFORM_NEURAL=1, because a build should not silently depend on a model
being reachable — and with the openai backend, should not silently spend money or send
source-derived goals to a third party. That second point is the important one: goals
contain fragments of the user's code. Enabling this backend exports them.
"""

import json
import os
import sys
import urllib.error
import urllib.request

if os.environ.get("AUTOFORM_NEURAL") != "1":
    print("# disabled: set AUTOFORM_NEURAL=1 to enable the local proposer")
    sys.exit(0)

goal = (open(sys.argv[1]).read() if len(sys.argv) > 1 else sys.stdin.read()).strip()
backend = os.environ.get("AUTOFORM_NEURAL_BACKEND", "ollama").lower()

# The egress allow-list of autoform.nl.llm covers this proposer too: the Messages API backend
# is the `api` backend; the other remote one is not an autoform backend, so any policy refuses
# it. Local ollama sends nothing off the machine (unless OLLAMA_HOST points elsewhere).
_allowed = os.environ.get("AUTOFORM_LLM_ALLOWED_BACKENDS")
if (
    _allowed is not None
    and backend != "ollama"
    and (backend != "anthropic" or "api" not in [n.strip().lower() for n in _allowed.split(",")])
):
    print(
        "# refused (%s): AUTOFORM_LLM_ALLOWED_BACKENDS=%s does not allow it; nothing was sent"
        % (backend, _allowed)
    )
    sys.exit(0)

PROMPT = """You are proving a theorem in Lean 4 (core + Batteries only; Mathlib and aesop are NOT available).
Goal:
{goal}

Reply with up to 6 candidate tactic scripts, one per line, no commentary, no backticks.
Separate tactics within a line by ';'. Use only core tactics such as: intro, intros, rfl,
simp, simp_all, decide, omega, constructor, exact, apply, cases, rcases-free `cases`,
induction, split, unfold, funext, bv_decide.
"""

DEFAULT_MODEL = {"ollama": "qwen2.5:7b", "anthropic": "claude-opus-5-5", "openai": "gpt-4o-mini"}


def neural_model(backend_name: str) -> str:
    """AUTOFORM_NEURAL_MODEL_<BACKEND>, else AUTOFORM_NEURAL_MODEL, else the backend default."""
    return (
        os.environ.get("AUTOFORM_NEURAL_MODEL_" + backend_name.upper())
        or os.environ.get("AUTOFORM_NEURAL_MODEL")
        or DEFAULT_MODEL[backend_name]
    )


def ask_ollama(prompt: str) -> str:
    model = neural_model("ollama")
    host = os.environ.get("OLLAMA_HOST", "http://127.0.0.1:11434")
    if not host.startswith("http"):
        host = "http://" + host
    req = urllib.request.Request(
        host.rstrip("/") + "/api/generate",
        data=json.dumps(
            {
                "model": model,
                "prompt": prompt,
                "stream": False,
                "options": {"temperature": 0.6, "num_predict": 400},
            }
        ).encode(),
        headers={"Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=120) as r:
        return json.loads(r.read().decode()).get("response", "")


def ask_anthropic(prompt: str) -> str:
    # Official SDK rather than raw HTTP: it owns retries, timeouts and the
    # thinking-block shape, none of which are worth reimplementing here.
    # Imported lazily so the ollama backend keeps working without it installed.
    try:
        import anthropic
    except ImportError as e:
        raise RuntimeError("anthropic SDK not importable: %s (pip install anthropic)" % e) from None
    if not os.environ.get("ANTHROPIC_API_KEY"):
        raise RuntimeError("ANTHROPIC_API_KEY is not set in the environment")

    client = anthropic.Anthropic()
    # Thinking is always on for Claude Opus 5.5 (it cannot be disabled; depth is
    # `output_config.effort`, whose default is `medium`), and max_tokens caps thinking
    # *plus* response text — a tight budget truncates mid-proof. Hence 16000
    # rather than the few hundred tokens the tactic scripts themselves need.
    #
    # No `temperature`: sampling parameters are rejected (400) on this model.
    # Variety across candidates comes from adaptive thinking, not sampling.
    msg = client.messages.create(
        model=neural_model("anthropic"),
        max_tokens=16000,
        output_config={"effort": os.environ.get("AUTOFORM_NEURAL_EFFORT", "high")},
        messages=[{"role": "user", "content": prompt}],
    )
    # A safety decline arrives as a normal 200 with stop_reason "refusal" and
    # possibly empty content — check before indexing, or this raises IndexError.
    if msg.stop_reason == "refusal":
        cat = getattr(msg.stop_details, "category", None)
        raise RuntimeError("declined by safety classifier (category=%s)" % cat)
    return "".join(b.text for b in msg.content if b.type == "text")


def ask_openai(prompt: str) -> str:
    key = os.environ.get("OPENAI_API_KEY")
    if not key:
        raise RuntimeError("OPENAI_API_KEY is not set in the environment")
    model = neural_model("openai")
    req = urllib.request.Request(
        os.environ.get("OPENAI_BASE", "https://api.openai.com/v1") + "/chat/completions",
        data=json.dumps(
            {"model": model, "messages": [{"role": "user", "content": prompt}], "temperature": 0.6}
        ).encode(),
        headers={"Content-Type": "application/json", "Authorization": "Bearer " + key},
    )
    try:
        with urllib.request.urlopen(req, timeout=120) as r:
            body = json.loads(r.read().decode())
    except urllib.error.HTTPError as e:
        # A bare "HTTP Error 429" is ambiguous: OpenAI returns it both for rate
        # limiting (retry later) and for an exhausted balance (retrying never helps).
        # Surfacing which one it is saves the next person the diagnosis.
        try:
            err = json.loads(e.read().decode()).get("error", {})
            code, msg = err.get("code") or err.get("type"), err.get("message", "")
        except Exception:
            code, msg = None, ""
        if code in ("credit_balance_exhausted", "insufficient_quota"):
            raise RuntimeError("account has no API credits — %s" % msg) from None
        if e.code == 429:
            raise RuntimeError("rate limited (retry later): %s" % msg) from None
        if e.code == 401:
            raise RuntimeError("OPENAI_API_KEY rejected: %s" % msg) from None
        raise RuntimeError("HTTP %s: %s" % (e.code, msg or e.reason)) from None
    return body["choices"][0]["message"]["content"]


try:
    prompt = PROMPT.format(goal=goal)
    if backend == "anthropic":
        text = ask_anthropic(prompt)
    elif backend == "openai":
        text = ask_openai(prompt)
    else:
        text = ask_ollama(prompt)
except Exception as e:
    # Never fail the build on a proposer outage; the portfolio treats an empty
    # candidate list as "tier 3 produced nothing", which is the honest report.
    print("# unavailable (%s): %s" % (backend, e))
    sys.exit(0)

seen = []
for line in text.splitlines():
    line = line.strip().strip("`").strip()
    if not line or line.startswith("#") or line.startswith("--"):
        continue
    if line.startswith("by "):
        line = line[3:]
    if any(c in line for c in "{}\n") or len(line) > 200:
        continue
    if line not in seen:
        seen.append(line)
print("\n".join(seen[:6]))
