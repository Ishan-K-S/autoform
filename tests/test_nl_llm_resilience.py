"""Backpressure, retries, single flight and the cache in autoform.nl.llm.

No network and no model: the CLI backend (`llm.ask_cli`) is replaced by a fake, and the
backoff sleep is recorded instead of slept.
"""

from __future__ import annotations

import json
import os
import stat
import sys
import threading
import time
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from autoform.nl import llm  # noqa: E402


@pytest.fixture(autouse=True)
def env(monkeypatch, tmp_path):
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "login")
    for name in (
        "AUTOFORM_LLM_CONCURRENCY",
        "AUTOFORM_LLM_RETRIES",
        "AUTOFORM_LLM_BACKOFF",
        "AUTOFORM_LLM_BACKOFF_MAX",
        "AUTOFORM_LLM_MODEL",
    ):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setattr(llm, "CACHE", tmp_path / "cache")
    sleeps = []
    monkeypatch.setattr(llm, "_sleep", sleeps.append)
    llm.reset_limits()
    yield sleeps
    llm.reset_limits()


def backend(monkeypatch, behaviour):
    """Install `behaviour(call_number, prompt)` as the CLI backend; returns the call log."""
    calls, lock = [], threading.Lock()

    def fake(prompt, cwd=".", **kw):
        with lock:
            calls.append(prompt)
            n = len(calls)
        return behaviour(n, prompt)

    monkeypatch.setattr(llm, "ask_cli", fake)
    return calls


def transient(throttle=False, retry_after=None):
    return llm.TransientLLMError("boom", throttle=throttle, retry_after=retry_after)


# --- classification ------------------------------------------------------------------------


@pytest.mark.parametrize(
    "text,kind",
    [
        ("API Error: 429 rate_limit_error", "throttle"),
        ("529 overloaded_error", "throttle"),
        ("Too Many Requests", "throttle"),
        ("503 Service Unavailable", "transient"),
        ("read ECONNRESET", "transient"),
        ("fetch failed", "transient"),
        ("Claude AI usage limit reached|1760000000", None),  # waiting cannot fix an empty plan
        ("Credit balance is too low", None),
        ("invalid api key", None),
        ("model refused", None),
        ("", None),
    ],
)
def test_classify_failure(text, kind):
    assert llm.classify_failure(text) == kind


def test_api_exception_mapping():
    def exc(name, status=None, retry_after=None):
        headers = {"retry-after": retry_after} if retry_after else {}
        response = type("R", (), {"headers": headers})()
        return type(name, (Exception,), {"status_code": status, "response": response})()

    assert llm._api_failure_kind(exc("RateLimitError", 429)) == "throttle"
    assert llm._api_failure_kind(exc("APIStatusError", 529)) == "throttle"
    assert llm._api_failure_kind(exc("InternalServerError", 500)) == "transient"
    assert llm._api_failure_kind(exc("APIConnectionError")) == "transient"
    assert llm._api_failure_kind(exc("APITimeoutError")) == "transient"
    assert llm._api_failure_kind(exc("BadRequestError", 400)) is None
    assert llm._api_failure_kind(exc("AuthenticationError", 401)) is None
    assert llm._retry_after(exc("RateLimitError", 429, "7")) == 7.0
    assert llm._retry_after(exc("RateLimitError", 429)) is None


# --- retries -------------------------------------------------------------------------------


def test_transient_failures_are_retried_until_success(monkeypatch, env):
    calls = backend(
        monkeypatch,
        lambda n, p: (_ for _ in ()).throw(transient()) if n < 3 else ("answer", 0.5),
    )
    assert llm.ask("q") == ("answer", 0.5)
    assert len(calls) == 3
    assert len(env) == 2 and all(0 <= d <= 4 for d in env)  # jitter within base * 2**attempt


def test_a_permanent_failure_is_not_retried(monkeypatch, env):
    calls = backend(monkeypatch, lambda n, p: (_ for _ in ()).throw(llm.LLMError("refused")))
    with pytest.raises(llm.LLMError, match="refused"):
        llm.ask("q")
    assert len(calls) == 1 and env == []


def test_retries_are_bounded_and_the_last_error_surfaces(monkeypatch, env):
    monkeypatch.setenv("AUTOFORM_LLM_RETRIES", "2")
    calls = backend(monkeypatch, lambda n, p: (_ for _ in ()).throw(transient()))
    with pytest.raises(llm.TransientLLMError):
        llm.ask("q")
    assert len(calls) == 3 and len(env) == 2


def test_retries_can_be_switched_off(monkeypatch, env):
    monkeypatch.setenv("AUTOFORM_LLM_RETRIES", "0")
    calls = backend(monkeypatch, lambda n, p: (_ for _ in ()).throw(transient()))
    with pytest.raises(llm.LLMError):
        llm.ask("q")
    assert len(calls) == 1 and env == []


def test_retry_after_is_honoured_and_capped(monkeypatch, env):
    monkeypatch.setenv("AUTOFORM_LLM_BACKOFF_MAX", "10")
    backend(
        monkeypatch,
        lambda n, p: (
            (_ for _ in ()).throw(transient(retry_after=5.0 if n == 1 else 500.0))
            if n < 3
            else ("ok", 0.0)
        ),
    )
    llm.ask("q")
    assert 5.0 <= env[0] <= 6.0  # the server's hint, plus up to a second of jitter
    assert 10.0 <= env[1] <= 11.0  # a huge hint is capped by AUTOFORM_LLM_BACKOFF_MAX


def test_a_failed_attempt_costs_nothing_and_is_never_cached(monkeypatch, tmp_path):
    backend(
        monkeypatch,
        lambda n, p: (_ for _ in ()).throw(transient()) if n == 1 else ("fine", 0.25),
    )
    assert llm.ask("q") == ("fine", 0.25)  # only the successful attempt reports a cost
    assert llm.ask("q") == ("fine", 0.0)  # and it is now cached


def test_the_backoff_sleep_holds_no_slot(monkeypatch):
    seen = []
    monkeypatch.setattr(llm, "_sleep", lambda d: seen.append(llm.gate().inflight))
    backend(
        monkeypatch,
        lambda n, p: (_ for _ in ()).throw(transient()) if n == 1 else ("ok", 0.0),
    )
    llm.ask("q")
    assert seen == [0]


# --- backpressure --------------------------------------------------------------------------


def test_concurrency_is_capped_across_threads(monkeypatch):
    monkeypatch.setenv("AUTOFORM_LLM_CONCURRENCY", "3")
    state = {"now": 0, "peak": 0}
    lock = threading.Lock()

    def slow(n, prompt):
        with lock:
            state["now"] += 1
            state["peak"] = max(state["peak"], state["now"])
        time.sleep(0.02)
        with lock:
            state["now"] -= 1
        return prompt, 0.0

    backend(monkeypatch, slow)
    results = []
    threads = [
        threading.Thread(target=lambda i=i: results.append(llm.ask(f"p{i}")[0])) for i in range(24)
    ]
    for t in threads:
        t.start()
    for t in threads:
        t.join(timeout=30)
    assert sorted(results) == sorted(f"p{i}" for i in range(24))
    assert 1 < state["peak"] <= 3


def test_gate_halves_once_per_burst_and_recovers(monkeypatch):
    clock = [100.0]
    monkeypatch.setattr(llm, "_now", lambda: clock[0])
    g = llm._Gate(8)

    def run(outcome):
        g.acquire()
        g.release(outcome)

    for _ in range(5):  # a burst of throttles is one signal, not five
        run("throttle")
    assert g.limit == 4
    clock[0] += 3.0
    run("throttle")
    assert g.limit == 2
    for _ in range(2):  # `limit` successes win one slot back
        run("ok")
    assert g.limit == 3
    for _ in range(100):
        run("ok")
    assert g.limit == 8  # and never past the configured maximum
    clock[0] += 3.0
    for _ in range(10):
        run("throttle")
        clock[0] += 3.0
    assert g.limit == 1  # never below one


def test_a_throttled_call_shrinks_the_live_gate(monkeypatch):
    monkeypatch.setenv("AUTOFORM_LLM_CONCURRENCY", "8")
    backend(
        monkeypatch,
        lambda n, p: (_ for _ in ()).throw(transient(throttle=True)) if n == 1 else ("ok", 0.0),
    )
    llm.ask("q")
    assert llm.gate().limit == 4


@pytest.mark.parametrize(
    "name,value", [("AUTOFORM_LLM_CONCURRENCY", "0"), ("AUTOFORM_LLM_RETRIES", "x")]
)
def test_bad_settings_name_the_variable(monkeypatch, name, value):
    monkeypatch.setenv(name, value)
    backend(monkeypatch, lambda n, p: ("ok", 0.0))
    with pytest.raises(llm.LLMError, match=name):
        llm.ask("q")


# --- single flight -------------------------------------------------------------------------


def test_identical_concurrent_calls_share_one_backend_call(monkeypatch):
    def slow(n, prompt):
        time.sleep(0.15)
        return "shared", 0.4

    calls = backend(monkeypatch, slow)
    out = []
    threads = [threading.Thread(target=lambda: out.append(llm.ask("same"))) for _ in range(8)]
    for t in threads:
        t.start()
    for t in threads:
        t.join(timeout=30)
    assert len(calls) == 1
    assert sorted(out) == [("shared", 0.0)] * 7 + [("shared", 0.4)]  # one payer, seven free


def test_a_failed_leader_does_not_strand_the_followers(monkeypatch):
    def fail(n, prompt):
        time.sleep(0.05)
        raise llm.LLMError("nope")

    calls = backend(monkeypatch, fail)
    outcomes = []

    def go():
        try:
            llm.ask("same")
        except llm.LLMError as exc:
            outcomes.append(str(exc))

    threads = [threading.Thread(target=go) for _ in range(4)]
    for t in threads:
        t.start()
    for t in threads:
        t.join(timeout=30)
    assert not any(t.is_alive() for t in threads)
    assert outcomes == ["nope"] * 4 and len(calls) == 4  # each asked for itself, one at a time
    assert llm._FLIGHTS == {}


def test_tool_calls_and_uncached_calls_bypass_the_cache(monkeypatch):
    calls = backend(monkeypatch, lambda n, p: (f"r{n}", 0.0))
    assert llm.ask("q", tools=llm.TOOLS_LEAN)[0] == "r1"
    assert llm.ask("q", tools=llm.TOOLS_LEAN)[0] == "r2"
    assert llm.ask("u", cache=False)[0] == "r3"
    assert llm.ask("u", cache=False)[0] == "r4"
    assert len(calls) == 4


# --- the cache -----------------------------------------------------------------------------


def test_a_corrupt_cache_entry_is_a_miss_and_is_repaired(monkeypatch, tmp_path):
    calls = backend(monkeypatch, lambda n, p: ("fresh", 0.1))
    llm.ask("q")
    entry = next((tmp_path / "cache").glob("*.json"))
    entry.write_text('{"text": "trunc')  # what a crash mid-write used to leave behind
    assert llm.ask("q") == ("fresh", 0.1)
    assert json.loads(entry.read_text()) == {"text": "fresh"}
    assert len(calls) == 2


@pytest.mark.parametrize("junk", ["", "[]", '{"text": 5}', '{"other": "x"}', "\x00\x01"])
def test_read_cache_rejects_malformed_entries(tmp_path, junk):
    path = tmp_path / "e.json"
    path.write_text(junk)
    assert llm.read_cache(path) is None
    assert llm.read_cache(tmp_path / "absent.json") is None


def test_cache_writes_are_atomic_private_and_leave_nothing_behind(tmp_path):
    path = tmp_path / "cache" / "k.json"
    assert llm.private_write(path, '{"text": "x"}')
    assert stat.S_IMODE(os.stat(path).st_mode) == 0o600
    assert stat.S_IMODE(os.stat(path.parent).st_mode) == 0o700
    llm.private_write(path, '{"text": "y"}')  # overwrite replaces, never truncates in place
    assert json.loads(path.read_text()) == {"text": "y"}
    assert [p.name for p in path.parent.iterdir()] == ["k.json"]
