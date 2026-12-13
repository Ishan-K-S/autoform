"""One language-model backend for every stage, behind `ask` / `ask_json`.

`ask(prompt, cwd)` returns the model's final text. `ask_json(prompt, keys)` asks for a
JSON object between <json></json> tags and validates the listed top-level keys, retrying
once with the parse error. Results are cached on disk by prompt hash so reruns are free,
whichever backend produced them.

Backends (`AUTOFORM_CLAUDE_AUTH`):

  login    (default) headless Claude Code on the logged-in plan; `ANTHROPIC_API_KEY` is
           removed from the child environment (a set key would take precedence over it).
  api-key  headless Claude Code billing `ANTHROPIC_API_KEY` (e.g. in CI).
  api      the Anthropic Messages API through the `anthropic` Python SDK with
           `ANTHROPIC_API_KEY`; model `AUTOFORM_LLM_MODEL` or `DEFAULT_API_MODEL`. The
           spend is computed from the response usage and `PRICES` (one table, dated). This
           backend runs no tools: a tool-using call (`tools != ''`) is refused, and the
           proving agents (`autoform.harness.prover.ClaudeCodeAgent`) still need the CLI.
  bedrock  Claude on Amazon Bedrock through the same SDK's `AnthropicBedrock` client. AWS
           credentials come from the standard chain (environment, shared profile, role);
           the region from `AWS_REGION` or `AWS_DEFAULT_REGION`; the named profile from
           `AUTOFORM_AWS_PROFILE`, else the standard `AWS_PROFILE`, else the default chain
           (it is checked against the AWS config files before any call, and passed to the
           proving agents' `claude` child too); the model is a Bedrock
           model id or inference profile in `AUTOFORM_LLM_MODEL` (there is no default,
           because Bedrock ids differ by region and account). Spend is estimated from the
           response usage and Anthropic's list prices (`PRICES`), matched by the Claude
           model name inside the Bedrock id; it is an estimate, not an AWS bill. No tools,
           as for `api`. The proving agents run the `claude` CLI with
           `CLAUDE_CODE_USE_BEDROCK=1`, so they bill Bedrock too.

Egress policy (`AUTOFORM_LLM_ALLOWED_BACKENDS`): a comma list of the backend names above.
When it is set, a backend not on it is refused before anything is sent, with an error that
names the policy; set but empty refuses every backend. It covers the `claude` CLI children
too (the per-call CLI and the proving agents): their backend is `login` or `api-key` (the
`api` mode hands its key to the CLI), or `bedrock` when `CLAUDE_CODE_USE_BEDROCK=1` routes
them there, and it must be on the list as well. Unset means no policy. `autoform doctor`
reports it (`policy_report`). Cache entries are written owner-only (`private_write`).

Concurrency and failure handling live here, in one place, for every stage:

  * Backpressure. At most `AUTOFORM_LLM_CONCURRENCY` (default 8) backend calls are in
    flight process-wide, whatever each stage's own `--parallel` is; a caller over the limit
    blocks. The limit is adaptive (AIMD): a rate-limit or overload response halves it, at most
    once every two seconds, and every `limit` successes win one slot back.
  * Retries. A rate limit, an overloaded or 5xx response, or a dropped connection is retried
    up to `AUTOFORM_LLM_RETRIES` (default 3) times, with full-jitter exponential backoff capped
    at `AUTOFORM_LLM_BACKOFF_MAX` seconds (default 60) and the server's `retry-after` honoured.
    The backoff sleeps outside the gate, so a waiting call holds no slot. A refusal, a bad
    key, an exhausted plan, a timeout (30 minutes already spent) and an unparseable answer are
    not retried.
  * Single flight. Concurrent identical cacheable calls share one backend call.
  * The cache is written atomically, and an unreadable entry is a miss, not a crash.

Spend is reported per call as `(text, cost_usd)`; the CLI reports its own cost, the api
backend prices its usage. The per-run budget (`--budget-usd`) is enforced by the stages
with `over_budget` / `record_skips` here: a stage starts no new function once the spend
plus the estimate for the next call would cross the limit, and names what it skipped in
`budget.json` with the amount spent at that point.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import re
import shutil
import signal
import random
import subprocess
import tempfile
import threading
import time
from pathlib import Path

CACHE = Path(os.environ.get("AUTOFORM_LLM_CACHE", Path.home() / ".cache/autoform/llm"))
TOOLS_NONE = ""  # pure text answer
TOOLS_LEAN = "Bash(./check.sh:*),Read,Edit,Write,Grep,Glob"
AUTH_MODES = ("login", "api-key", "api", "bedrock")
SDK_MODES = ("api", "bedrock")  # modes that call the Messages API through the SDK, with no tools

DEFAULT_API_MODEL = "claude-opus-5-5"
API_MAX_TOKENS = 16000  # non-streaming ceiling that stays under the SDK's HTTP timeout
# Anthropic first-party API list prices, USD per million tokens, as published on PRICES_DATE:
# (input, output, cache write, cache read). Cache write is 1.25x input (5-minute cache);
# cache read is the published figure where one exists, else 0.1x input. Add a row before
# using a model: `ask` refuses a model it cannot price.
PRICES_DATE = "2026-10-06"
PRICES = {
    "claude-opus-5-5": (4.00, 20.00, 5.00, 0.20),
    "claude-opus-5": (5.00, 25.00, 6.25, 0.50),
    "claude-sonnet-5-5": (2.00, 10.00, 2.50, 0.20),
    "claude-sonnet-5": (2.00, 10.00, 2.50, 0.20),
    "claude-haiku-5-5": (0.10, 0.50, 0.125, 0.01),
    "claude-fable-5-1": (10.00, 50.00, 12.50, 0.25),
}


class LLMError(RuntimeError):
    pass


class TransientLLMError(LLMError):
    """A failure worth retrying. `throttle` says the server pushed back (rate limit or
    overload), so the concurrency gate shrinks; `retry_after` is the server's hint in seconds."""

    def __init__(self, message: str, *, throttle: bool = False, retry_after: float | None = None):
        super().__init__(message)
        self.throttle = throttle
        self.retry_after = retry_after


# Text of a failure that more waiting cannot fix is checked first, so "usage limit reached" is
# never mistaken for a rate limit.
_PERMANENT_RE = re.compile(
    r"usage limit|limit reached|credit balance|billing|quota|invalid api key|authentication"
    r"|not logged in|/login|permission",
    re.I,
)
_THROTTLE_RE = re.compile(r"rate.?limit|overloaded|too many requests|\b(429|529)\b", re.I)
_TRANSIENT_RE = re.compile(
    r"\b(500|502|503|504)\b|internal server error|bad gateway|service unavailable"
    r"|gateway time-?out|econnreset|econnrefused|etimedout|enotfound|socket hang up"
    r"|fetch failed|connection (reset|error|refused|closed)|network error|temporar(y|ily)"
    r"|try again",
    re.I,
)


def classify_failure(text: str) -> str | None:
    """'throttle', 'transient' or None for the text of a failed call."""
    if _PERMANENT_RE.search(text or ""):
        return None
    if _THROTTLE_RE.search(text or ""):
        return "throttle"
    if _TRANSIENT_RE.search(text or ""):
        return "transient"
    return None


def _failure(message: str, kind: str | None, retry_after: float | None = None) -> LLMError:
    if kind in ("throttle", "transient"):
        return TransientLLMError(message, throttle=kind == "throttle", retry_after=retry_after)
    return LLMError(message)


def _env_number(name: str, default: float, minimum: float, cast=int):
    raw = os.environ.get(name, "").strip()
    if not raw:
        return default
    try:
        value = cast(raw)
    except ValueError:
        raise LLMError(f"{name}={raw!r} is not a number") from None
    if value < minimum:
        raise LLMError(f"{name}={raw!r} must be at least {minimum}")
    return value


class _Gate:
    """A process-wide concurrency limit that backs off under pushback (AIMD)."""

    COOLDOWN = 2.0  # seconds between halvings: one burst of 429s is one signal, not N

    def __init__(self, limit: int):
        self.max = self.limit = limit
        self.inflight = self.successes = 0
        self._last_cut = float("-inf")
        self._cond = threading.Condition()

    def acquire(self) -> None:
        with self._cond:
            while self.inflight >= self.limit:
                self._cond.wait()
            self.inflight += 1

    def release(self, outcome: str) -> None:
        with self._cond:
            self.inflight -= 1
            if outcome == "throttle":
                now = _now()
                if now - self._last_cut >= self.COOLDOWN:
                    self.limit = max(1, self.limit // 2)
                    self._last_cut = now
                self.successes = 0
            elif outcome == "ok":
                self.successes += 1
                if self.successes >= self.limit and self.limit < self.max:
                    self.limit += 1
                    self.successes = 0
            self._cond.notify_all()


_now = time.monotonic
_sleep = time.sleep
_GATE: _Gate | None = None
_GATE_LOCK = threading.Lock()
_FLIGHTS: dict[str, threading.Event] = {}
_FLIGHT_LOCK = threading.Lock()


def gate() -> _Gate:
    global _GATE
    with _GATE_LOCK:
        if _GATE is None:
            _GATE = _Gate(_env_number("AUTOFORM_LLM_CONCURRENCY", 8, 1))
        return _GATE


def reset_limits() -> None:
    """Forget the gate, so the next call re-reads `AUTOFORM_LLM_CONCURRENCY` (tests, and a
    caller that changed the environment)."""
    global _GATE
    with _GATE_LOCK:
        _GATE = None


def with_retries(call):
    """Run `call()` under the gate, retrying transient failures with jittered backoff. The
    sleep is outside the gate, so a call waiting to retry occupies no slot."""
    retries = _env_number("AUTOFORM_LLM_RETRIES", 3, 0)
    base = _env_number("AUTOFORM_LLM_BACKOFF", 2.0, 0.0, float)
    cap = _env_number("AUTOFORM_LLM_BACKOFF_MAX", 60.0, 0.0, float)
    g = gate()
    for attempt in range(retries + 1):
        g.acquire()
        outcome, failure = "other", None
        try:
            result = call()
            outcome = "ok"
            return result
        except TransientLLMError as exc:
            outcome, failure = ("throttle" if exc.throttle else "other"), exc
        finally:
            g.release(outcome)
        if attempt == retries:
            raise failure
        if failure.retry_after is not None:
            delay = min(cap, failure.retry_after) + random.uniform(0, 1)
        else:
            delay = random.uniform(0, min(cap, base * 2**attempt))
        _sleep(delay)


ALLOWED_ENV = "AUTOFORM_LLM_ALLOWED_BACKENDS"


def allowed_backends(environ=None) -> tuple | None:
    """The egress allow-list, or None when no policy is set. Set but empty allows nothing:
    a policy that was meant to restrict must never read as no policy."""
    raw = (os.environ if environ is None else environ).get(ALLOWED_ENV)
    if raw is None:
        return None
    names = tuple(dict.fromkeys(n.strip().lower() for n in raw.split(",") if n.strip()))
    unknown = [n for n in names if n not in AUTH_MODES]
    if unknown:
        raise LLMError(
            f"{ALLOWED_ENV}: unknown backend {', '.join(map(repr, unknown))}; "
            f"expected a comma list of {', '.join(AUTH_MODES)}"
        )
    return names


def require_backend(backend: str, what: str, environ=None) -> None:
    """Refuse `backend` unless the egress policy allows it. Called before any model call."""
    allowed = allowed_backends(environ)
    if allowed is not None and backend not in allowed:
        raise LLMError(
            f"{what} uses the {backend} backend, which {ALLOWED_ENV}={','.join(allowed) or '(empty)'} "
            "does not allow; nothing was sent"
        )


def cli_backend(mode: str, environ=None) -> str:
    """The backend a `claude` CLI child reaches under `mode`. Only the exact value autoform
    itself sets counts as forcing the child elsewhere; anything else is judged unforced."""
    env = os.environ if environ is None else environ
    if mode == "bedrock" or env.get("CLAUDE_CODE_USE_BEDROCK", "").strip() == "1":
        return "bedrock"
    return "login" if mode == "login" else "api-key"


def claude_auth() -> str:
    mode = os.environ.get("AUTOFORM_CLAUDE_AUTH", "login").strip().lower()
    if mode not in AUTH_MODES:
        raise LLMError(f"AUTOFORM_CLAUDE_AUTH must be one of {', '.join(AUTH_MODES)}, not {mode!r}")
    # login/api-key are the CLI: judged by where the child goes, so a child forced onto an
    # allowed backend (CLAUDE_CODE_USE_BEDROCK=1) is not refused for its nominal mode.
    require_backend(
        mode if mode in SDK_MODES else cli_backend(mode), f"AUTOFORM_CLAUDE_AUTH={mode}"
    )
    return mode


def policy_report(environ=None) -> dict:
    """The egress policy as data, for `autoform doctor`; never raises."""
    env = os.environ if environ is None else environ
    mode = (env.get("AUTOFORM_CLAUDE_AUTH") or "login").strip().lower()
    out = dict(
        env=ALLOWED_ENV,
        backend=mode,
        allowed=None,
        backend_allowed=True,
        cli_backend=None,
        cli_allowed=True,
        cache=str(CACHE),
    )
    try:
        allowed = allowed_backends(env)
    except LLMError as exc:
        return dict(out, backend_allowed=False, cli_allowed=False, error=str(exc))
    out["allowed"] = None if allowed is None else list(allowed)
    if mode not in AUTH_MODES:
        return dict(
            out,
            backend_allowed=False,
            cli_allowed=False,
            error=f"AUTOFORM_CLAUDE_AUTH must be one of {', '.join(AUTH_MODES)}, not {mode!r}",
        )
    out["cli_backend"] = cli_backend(mode, env)
    if allowed is not None:
        out.update(
            backend_allowed=(mode if mode in SDK_MODES else out["cli_backend"]) in allowed,
            cli_allowed=out["cli_backend"] in allowed,
        )
    return out


def private_write(path: Path, text: str) -> bool:
    """Write a cache entry readable by its owner only (directory 0700, file 0600): cached
    model output is derived from the analysed code. A directory that cannot be made private
    is not written to; False says nothing was cached."""
    path = Path(path)
    path.parent.parent.mkdir(parents=True, exist_ok=True)
    path.parent.mkdir(mode=0o700, exist_ok=True)
    try:
        os.chmod(path.parent, 0o700)  # also tightens a cache an older version left 0755
    except OSError:
        return False
    # Write beside the target and rename over it: a reader (or a crash) never sees a half-written
    # entry. mkstemp creates the file 0600.
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=".tmp-")
    try:
        with os.fdopen(fd, "w") as stream:
            stream.write(text)
        os.replace(tmp, path)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise
    return True


def read_cache(path: Path) -> str | None:
    """The cached text, or None when the entry is missing, unreadable or malformed (a cache
    entry left by a crash must cost a re-ask, not the run)."""
    try:
        text = json.loads(Path(path).read_text())["text"]
    except (OSError, ValueError, KeyError, TypeError):
        return None
    return text if isinstance(text, str) else None


_API_CLIENT = None


def sdk_available() -> bool:
    return importlib.util.find_spec("anthropic") is not None


def available() -> bool:
    """Whether the configured backend can answer at all (no call is made)."""
    try:
        mode = claude_auth()  # an unknown mode, or one the egress policy refuses
        if mode not in SDK_MODES:
            claude_env()  # the CLI child's own backend must be allowed too
    except LLMError:
        return False
    if mode == "api":
        # A client already built (or injected by a test over a fake transport) answers
        # without the SDK being importable; otherwise both the key and the SDK are needed.
        return _API_CLIENT is not None or (
            bool(os.environ.get("ANTHROPIC_API_KEY")) and sdk_available()
        )
    if mode == "bedrock":
        # Credentials come from the AWS chain and cannot be checked without a call, so this
        # reports only what can be: the SDK and a region (or an injected client).
        return _API_CLIENT is not None or (sdk_available() and bool(bedrock_region()))
    return shutil.which("claude") is not None


def claude_env() -> dict:
    """The environment for a `claude` child process under the chosen authentication.
    Raises LLMError when the egress policy does not allow the backend the child reaches."""
    mode = claude_auth()
    backend = cli_backend(mode)
    require_backend(backend, f"the claude CLI (AUTOFORM_CLAUDE_AUTH={mode})")
    if mode == "bedrock":
        # The proving agents run the claude CLI; this routes it through Bedrock with the
        # same AWS credentials and region the SDK client uses.
        env = dict(os.environ, CLAUDE_CODE_USE_BEDROCK="1")
    elif mode in ("api-key", "api"):
        env = dict(os.environ)
    else:
        env = {k: v for k, v in os.environ.items() if k != "ANTHROPIC_API_KEY"}
    # The child goes to Bedrock (forced by autoform, or by CLAUDE_CODE_USE_BEDROCK=1): hand it
    # the profile autoform was told to use, which the AWS SDKs read from AWS_PROFILE.
    explicit = os.environ.get(PROFILE_ENV, "").strip()
    if backend == "bedrock" and explicit:
        env["AWS_PROFILE"] = explicit
    return env


def bedrock_region() -> str:
    return os.environ.get("AWS_REGION") or os.environ.get("AWS_DEFAULT_REGION") or ""


PROFILE_ENV = "AUTOFORM_AWS_PROFILE"


def bedrock_profile() -> str:
    """The AWS profile Bedrock calls use: `AUTOFORM_AWS_PROFILE`, else the standard
    `AWS_PROFILE`, else "" (boto3's default credential chain)."""
    return os.environ.get(PROFILE_ENV, "").strip() or os.environ.get("AWS_PROFILE", "").strip()


def aws_profile_files() -> tuple[Path, Path]:
    """(shared credentials file, config file), honouring the standard override variables."""
    home = Path.home() / ".aws"
    return (
        Path(os.environ.get("AWS_SHARED_CREDENTIALS_FILE") or home / "credentials"),
        Path(os.environ.get("AWS_CONFIG_FILE") or home / "config"),
    )


def aws_profile_exists(profile: str) -> bool:
    """Whether `profile` is defined in the AWS credentials or config file. `default` is always
    accepted: boto3 resolves it from the environment or a role when no file defines it. Only the
    section names are read, never a secret."""
    import configparser

    if not profile or profile == "default":
        return True
    credentials, config = aws_profile_files()
    for path, prefix in ((credentials, ""), (config, "profile ")):
        parser = configparser.RawConfigParser(strict=False)
        try:
            parser.read(path, encoding="utf-8")
        except (OSError, configparser.Error, UnicodeDecodeError):
            continue
        if any(name.strip() == prefix + profile for name in parser.sections()):
            return True
    return False


def check_bedrock_profile() -> str:
    """The profile in effect, or "" for the default chain; LLMError if a named one is not
    defined anywhere, before a call fails with a botocore traceback halfway through a run."""
    profile = bedrock_profile()
    if profile and not aws_profile_exists(profile):
        credentials, config = aws_profile_files()
        raise LLMError(
            f"AWS profile {profile!r} (from "
            f"{PROFILE_ENV if os.environ.get(PROFILE_ENV, '').strip() else 'AWS_PROFILE'}) is "
            f"defined in neither {credentials} nor {config}; see `aws configure list-profiles`"
        )
    return profile


def _aws_hint(exc: BaseException) -> str:
    """What to do about a credential failure, appended to the error; "" for anything else."""
    name, profile = type(exc).__name__, bedrock_profile()
    flag = f" --profile {profile}" if profile else ""
    if name in ("SSOTokenLoadError", "UnauthorizedSSOTokenError", "TokenRetrievalError") or (
        "ExpiredToken" in str(exc) or "expired" in str(exc).lower()
    ):
        return f" (credentials expired or not logged in: run `aws sso login{flag}` or refresh them)"
    if name in ("NoCredentialsError", "PartialCredentialsError", "CredentialRetrievalError"):
        where = f"profile {profile!r}" if profile else "the default chain"
        return f" (no usable AWS credentials from {where}; set {PROFILE_ENV} or AWS_PROFILE)"
    if name == "ProfileNotFound":
        return f" (see `aws configure list-profiles`; {PROFILE_ENV} or AWS_PROFILE names it)"
    return ""


def api_model(model: str | None = None) -> str:
    chosen = model or os.environ.get("AUTOFORM_LLM_MODEL")
    if claude_auth() == "bedrock":
        if not chosen:
            raise LLMError(
                "AUTOFORM_CLAUDE_AUTH=bedrock needs AUTOFORM_LLM_MODEL: a Bedrock model id or "
                "inference profile (for example one from `aws bedrock list-inference-profiles`)"
            )
        return chosen
    return chosen or DEFAULT_API_MODEL


def price_row(model: str) -> tuple:
    """The PRICES row for `model`: an exact name for the Messages API; for Bedrock the longest
    PRICES name that appears inside the Bedrock id (`us.anthropic.claude-opus-5-5-v1:0`)."""
    if model in PRICES:
        return PRICES[model]
    if claude_auth() == "bedrock":
        names = [name for name in PRICES if name in model]
        if names:
            return PRICES[max(names, key=len)]
    raise LLMError(
        f"no price for model {model!r} in autoform.nl.llm.PRICES (dated {PRICES_DATE}); add a row"
        + (
            "; Bedrock ids are matched by the Claude model name inside them"
            if claude_auth() == "bedrock"
            else ""
        )
    )


def api_cost_usd(model: str, usage) -> float:
    """USD for one Messages API response from its `usage` (an SDK object or a dict)."""
    row = price_row(model)
    get = usage.get if isinstance(usage, dict) else lambda k: getattr(usage, k, None)
    tokens = [
        float(get(k) or 0)
        for k in (
            "input_tokens",
            "output_tokens",
            "cache_creation_input_tokens",
            "cache_read_input_tokens",
        )
    ]
    return sum(n * price for n, price in zip(tokens, row)) / 1e6


def api_client():
    """The SDK client (built once). Tests replace this with a client over a fake transport."""
    global _API_CLIENT
    if _API_CLIENT is None:
        if claude_auth() == "bedrock":
            region = bedrock_region()
            if not region:
                raise LLMError(
                    "AUTOFORM_CLAUDE_AUTH=bedrock but neither AWS_REGION nor AWS_DEFAULT_REGION is set"
                )
            # A profile the AWS config does not define is refused first, so the message is the
            # same whether or not the SDK is installed.
            profile = check_bedrock_profile()
            try:
                import anthropic

                kwargs = dict(aws_region=region)
                if profile:
                    kwargs["aws_profile"] = profile
                _API_CLIENT = anthropic.AnthropicBedrock(**kwargs)
            except ImportError as exc:
                raise LLMError(
                    "AUTOFORM_CLAUDE_AUTH=bedrock needs the anthropic SDK with its Bedrock extra: "
                    'pip install -e ".[bedrock]" (anthropic[bedrock]>=1,<2: boto3 resolves the AWS '
                    "credentials)"
                ) from exc
            return _API_CLIENT
        key = os.environ.get("ANTHROPIC_API_KEY")
        if not key:
            raise LLMError("AUTOFORM_CLAUDE_AUTH=api but ANTHROPIC_API_KEY is not set")
        try:
            import anthropic
        except ImportError as exc:
            raise LLMError(
                'AUTOFORM_CLAUDE_AUTH=api needs the anthropic SDK: pip install -e ".[llm]" '
                "(anthropic>=1,<2; optional, the default claude backend needs no package)"
            ) from exc
        _API_CLIENT = anthropic.Anthropic(api_key=key)
    return _API_CLIENT


def _api_errors() -> tuple:
    try:
        import anthropic
    except ImportError:  # a fake client in tests; nothing to translate
        return ()
    errors = (anthropic.APIError,)
    if claude_auth() == "bedrock":
        # Credentials are resolved when a request is signed, so a missing profile, expired
        # token or unreachable metadata service arrives as a botocore error, not an APIError.
        try:
            from botocore.exceptions import BotoCoreError

            errors += (BotoCoreError,)
        except ImportError:
            pass
    return errors


_CONNECTION_ERRORS = {
    "APIConnectionError",
    "APITimeoutError",
    "EndpointConnectionError",
    "ConnectTimeoutError",
    "ReadTimeoutError",
}


def _api_failure_kind(exc: BaseException) -> str | None:
    status = getattr(exc, "status_code", None)
    name = type(exc).__name__
    if status in (429, 529) or name == "RateLimitError":
        return "throttle"
    if (
        name in _CONNECTION_ERRORS
        or status in (408, 409)
        or (isinstance(status, int) and status >= 500)
    ):
        return "transient"
    return None


def _retry_after(exc: BaseException) -> float | None:
    try:
        return float(exc.response.headers["retry-after"])
    except (AttributeError, KeyError, TypeError, ValueError):
        return None


def ask_api(prompt: str, *, model: str | None = None, timeout: int = 1800) -> tuple[str, float]:
    """One Messages API call; (text, cost_usd) with the cost priced from the response usage."""
    model = api_model(model)
    price_row(model)  # refuse an unpriced model before any call is made
    client = api_client()
    try:
        resp = client.with_options(timeout=float(timeout)).messages.create(
            model=model, max_tokens=API_MAX_TOKENS, messages=[{"role": "user", "content": prompt}]
        )
    except _api_errors() as exc:  # the SDK's APIError family: status, connection and timeout errors
        hint = _aws_hint(exc) if claude_auth() == "bedrock" else ""
        raise _failure(
            f"model error ({type(exc).__name__}): {str(exc)[:500]}{hint}",
            _api_failure_kind(exc),
            _retry_after(exc),
        ) from exc
    except ImportError as exc:  # boto3 is imported when the first Bedrock request is signed
        if claude_auth() == "bedrock":
            raise LLMError(
                "AUTOFORM_CLAUDE_AUTH=bedrock needs boto3 to sign requests: "
                f'pip install -e ".[bedrock]" ({exc})'
            ) from exc
        raise
    cost = api_cost_usd(model, resp.usage)
    text = "".join(b.text for b in resp.content if getattr(b, "type", "") == "text")
    if resp.stop_reason == "refusal":
        details = getattr(resp, "stop_details", None)
        raise LLMError(f"model refused ({getattr(details, 'category', None)}) after ${cost:.4f}")
    # stop_reason 'max_tokens': the text is truncated; ask_json's repair round deals with it
    return text, cost


def prompt_key(
    prompt: str, tools: str = TOOLS_NONE, max_turns: int = 1, model: str | None = None
) -> str:
    """The cache key of a call: sha256 over the prompt and the call options. Stages record
    it as the provenance of what the model produced (e.g. Statement.prompt_hash)."""
    return hashlib.sha256(json.dumps([prompt, tools, max_turns, model]).encode()).hexdigest()


def ask(
    prompt: str,
    cwd: Path | str = ".",
    *,
    tools: str = TOOLS_NONE,
    max_turns: int = 1,
    timeout: int = 1800,
    model: str | None = None,
    cache: bool = True,
) -> tuple[str, float]:
    """Return (text, cost_usd). Tool-using calls (tools != '') are never cached."""
    key = prompt_key(prompt, tools, max_turns, model)
    hit = CACHE / (key + ".json")
    if not cache or tools:
        return _ask_backend(prompt, cwd, tools, max_turns, timeout, model)
    while True:
        cached = read_cache(hit)
        if cached is not None:
            return cached, 0.0
        with _FLIGHT_LOCK:
            flight = _FLIGHTS.get(key)
            if flight is None:
                _FLIGHTS[key] = threading.Event()
                break
        # Another thread is already asking this exact question: wait for it, then re-read the
        # cache (if it failed, the first waiter to wake asks for itself).
        flight.wait()
    try:
        text, cost = _ask_backend(prompt, cwd, tools, max_turns, timeout, model)
        if text:
            private_write(hit, json.dumps({"text": text}))
        return text, cost
    finally:
        with _FLIGHT_LOCK:
            _FLIGHTS.pop(key).set()


def _ask_backend(prompt, cwd, tools, max_turns, timeout, model) -> tuple[str, float]:
    if claude_auth() in SDK_MODES:
        if tools:
            raise LLMError(
                f"the {claude_auth()} backend runs no tools; AUTOFORM_CLAUDE_AUTH=login or api-key for a "
                f"call with tools={tools!r}"
            )
        return with_retries(lambda: ask_api(prompt, model=model, timeout=timeout))
    return with_retries(
        lambda: ask_cli(prompt, cwd, tools=tools, max_turns=max_turns, timeout=timeout, model=model)
    )


def ask_cli(
    prompt: str,
    cwd: Path | str = ".",
    *,
    tools: str = TOOLS_NONE,
    max_turns: int = 1,
    timeout: int = 1800,
    model: str | None = None,
) -> tuple[str, float]:
    """Headless Claude Code (`claude -p`); the cost is the CLI's own `total_cost_usd`."""
    if shutil.which("claude") is None:
        raise LLMError("claude CLI not found on PATH")
    cmd = ["claude", "-p", prompt, "--output-format", "json", "--max-turns", str(max_turns)]
    if tools:
        cmd += ["--allowedTools", tools, "--permission-mode", "acceptEdits"]
    else:
        # `--allowedTools ''` alone does not stop the model from *attempting* a tool call, which
        # ends a one-turn session with error_max_turns and no text; `--tools ''` removes them.
        cmd += ["--allowedTools", "", "--tools", ""]
    if model or os.environ.get("AUTOFORM_LLM_MODEL"):
        cmd += ["--model", model or os.environ["AUTOFORM_LLM_MODEL"]]
    env = claude_env()
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)  # the agent may have spawned lean processes
        except (ProcessLookupError, PermissionError):  # exited; macOS says EPERM
            pass
        proc.communicate()
        raise LLMError(f"model call timed out after {timeout}s")
    try:
        data = json.loads(out)
    except ValueError:
        tail = (out or err)[-500:]
        raise _failure("unparseable CLI output: " + tail, classify_failure(err or out)) from None
    if data.get("is_error"):
        detail = str(data.get("result") or [data.get("subtype"), data.get("errors")])[:500]
        raise _failure("model error: " + detail, classify_failure(detail))
    return data.get("result") or "", float(data.get("total_cost_usd") or 0)


def extract(tag: str, text: str) -> str | None:
    found = re.findall(rf"<{tag}>\s*(.*?)\s*</{tag}>", text, re.S)
    return found[-1] if found else None


def json_suffix(keys: list) -> str:
    """What `ask_json` appends to a prompt; `prompt_key(prompt + json_suffix(keys))` is the
    cache key of that call's first attempt."""
    return (
        "\n\nAnswer with a single JSON object between <json> and </json> tags, with keys: "
        + ", ".join(keys)
        + "."
    )


def ask_json(prompt: str, keys: list, **kw) -> tuple[dict, float]:
    """Ask for <json>{...}</json>; validate top-level keys; one repair round."""
    suffix = json_suffix(keys)
    text, cost = ask(prompt + suffix, **kw)
    for attempt in range(2):
        body = extract("json", text) or text
        try:
            data = json.loads(body)
            missing = [k for k in keys if k not in data]
            if not missing:
                return data, cost
            problem = f"missing keys {missing}"
        except ValueError as exc:
            problem = f"invalid JSON: {exc}"
        if attempt == 0:
            text, c = ask(
                prompt + suffix + f"\n\nYour previous answer was rejected ({problem}). "
                "Reply again with only the corrected <json> object.",
                **dict(kw, cache=False),
            )
            cost += c
    raise LLMError("no valid JSON after repair: " + problem)


# --- per-run budget ---------------------------------------------------------------------


def over_budget(spent: float, budget_usd: float | None, estimate: float = 0.0) -> bool:
    """True when no further call may start: the spend has reached the budget, or the next
    call (estimated from what the stage has measured so far) would cross it."""
    if budget_usd is None:
        return False
    return spent >= budget_usd - 1e-9 or spent + max(float(estimate or 0), 0.0) > budget_usd + 1e-9


def budget_skip(
    function: str, spent: float, budget_usd: float, estimate: float = 0.0, **extra
) -> dict:
    """A budget.json record: the skipped function by name and the amount spent at that point."""
    reason = f"budget: ${spent:.2f} of ${budget_usd:.2f} spent"
    if estimate:
        reason += f"; the next call (about ${estimate:.2f}) would cross it"
    return dict(
        function=function,
        reason=reason,
        spent_usd=round(spent, 4),
        budget_usd=budget_usd,
        estimate_usd=round(float(estimate or 0), 4),
        **extra,
    )


def record_skips(out, stage: str, items: list):
    """Replace `stage`'s budget/cap skips in budget.json (the report's "Spent vs budget"
    section). Each item names a function (and optionally a property) with its reason."""
    from .schema import FILES

    f = Path(out) / FILES["budget"]
    if not items and not f.is_file():
        return
    data = json.loads(f.read_text()) if f.is_file() else {"skipped": []}
    data["skipped"] = [s for s in data["skipped"] if s.get("stage") != stage] + [
        dict(s, stage=stage) for s in items
    ]
    f.write_text(json.dumps(data, indent=1, ensure_ascii=False))
