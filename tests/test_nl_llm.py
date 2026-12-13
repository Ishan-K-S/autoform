"""The model backends of the autoformalizer (autoform.nl.llm) and the per-run budget.

No network and no real key: the api backend is exercised through a fake transport under
the real SDK (skipped when `anthropic` is not installed) and through a duck-typed fake
client that needs no SDK. Nothing here was run against the live Messages API.
"""

import json
import os
import re
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from autoform.nl import describe, llm, pipeline  # noqa: E402
from autoform.nl.schema import FILES  # noqa: E402

PRICE = llm.PRICES["claude-opus-5-5"]


def _usage(inp=0, out=0, write=0, read=0):
    return {
        "input_tokens": inp,
        "output_tokens": out,
        "cache_creation_input_tokens": write,
        "cache_read_input_tokens": read,
    }


@pytest.fixture
def api_env(monkeypatch, tmp_path):
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "api")
    monkeypatch.setenv("ANTHROPIC_API_KEY", "sk-ant-test-not-a-real-key")
    monkeypatch.delenv("AUTOFORM_LLM_MODEL", raising=False)
    monkeypatch.setattr(llm, "CACHE", tmp_path / "llm-cache")
    monkeypatch.setattr(llm, "_API_CLIENT", None)
    return tmp_path


# --- a fake transport under the real SDK --------------------------------------------------


def _sdk_client(handler):
    """An `anthropic.Anthropic` whose HTTP layer is `handler(request) -> httpx2.Response`."""
    anthropic = pytest.importorskip("anthropic")
    httpx2 = pytest.importorskip("httpx2")
    return anthropic.Anthropic(
        api_key="sk-ant-test-not-a-real-key",
        max_retries=0,
        http_client=anthropic.DefaultHttpxClient(transport=httpx2.MockTransport(handler)),
    )


def _message(text, usage, model="claude-opus-5-5", stop="end_turn"):
    return {
        "id": "msg_fake",
        "type": "message",
        "role": "assistant",
        "model": model,
        "content": [{"type": "text", "text": text}],
        "stop_reason": stop,
        "stop_sequence": None,
        "usage": usage,
    }


def test_api_backend_prices_usage_and_caches(api_env, monkeypatch):
    httpx2 = pytest.importorskip("httpx2")
    seen = []

    def handler(request):
        body = json.loads(request.content)
        seen.append(body)
        assert (
            request.url.path == "/v1/messages"
            and request.headers["x-api-key"] == "sk-ant-test-not-a-real-key"
        )
        return httpx2.Response(
            200,
            json=_message(
                '<json>{"a": 1}</json>', _usage(1200, 300, 100, 1000), model=body["model"]
            ),
        )

    monkeypatch.setattr(llm, "_API_CLIENT", _sdk_client(handler))
    text, cost = llm.ask("hello", api_env)
    assert text == '<json>{"a": 1}</json>'
    assert cost == pytest.approx(
        (1200 * PRICE[0] + 300 * PRICE[1] + 100 * PRICE[2] + 1000 * PRICE[3]) / 1e6
    )
    assert seen[0]["model"] == llm.DEFAULT_API_MODEL == "claude-opus-5-5"
    assert (
        seen[0]["messages"] == [{"role": "user", "content": "hello"}]
        and seen[0]["max_tokens"] == llm.API_MAX_TOKENS
    )
    assert "tools" not in seen[0] and "thinking" not in seen[0]
    # The same prompt is a cache hit: no request, no spend.
    assert llm.ask("hello", api_env) == (text, 0.0) and len(seen) == 1
    # ask_json validates keys and sums the cost of the repair round.
    data, cost2 = llm.ask_json("question", ["a"])
    assert data == {"a": 1} and cost2 == pytest.approx(cost) and len(seen) == 2
    # AUTOFORM_LLM_MODEL picks the model; a model without a price row is refused before any call.
    monkeypatch.setenv("AUTOFORM_LLM_MODEL", "claude-sonnet-5-5")
    _, c = llm.ask("other", api_env)
    assert seen[-1]["model"] == "claude-sonnet-5-5" and c == pytest.approx(
        (1200 * 2 + 300 * 10 + 100 * 2.5 + 1000 * 0.20) / 1e6
    )
    monkeypatch.setenv("AUTOFORM_LLM_MODEL", "claude-unpriced-9")
    with pytest.raises(llm.LLMError, match="no price for model"):
        llm.ask("third", api_env)
    assert len(seen) == 3


def test_api_backend_errors_are_llm_errors(api_env, monkeypatch):
    monkeypatch.setenv("AUTOFORM_LLM_RETRIES", "0")  # this test is about error translation
    httpx2 = pytest.importorskip("httpx2")
    calls = []

    def handler(request):
        calls.append(1)
        if len(calls) == 1:
            return httpx2.Response(
                500, json={"type": "error", "error": {"type": "api_error", "message": "boom"}}
            )
        return httpx2.Response(200, json=_message("", _usage(10, 0), stop="refusal"))

    monkeypatch.setattr(llm, "_API_CLIENT", _sdk_client(handler))
    with pytest.raises(llm.LLMError, match=r"model error \(InternalServerError\)"):
        llm.ask("p1", api_env)
    with pytest.raises(llm.LLMError, match="refused"):
        llm.ask("p2", api_env)
    # A tool-using call cannot be served by the Messages API backend: refused, not faked.
    with pytest.raises(llm.LLMError, match="runs no tools"):
        llm.ask("p3", api_env, tools=llm.TOOLS_LEAN)
    assert len(calls) == 2
    assert not (api_env / "llm-cache").exists()  # a failed call is never cached


def test_api_backend_needs_key_and_sdk(api_env, monkeypatch):
    monkeypatch.delenv("ANTHROPIC_API_KEY")
    assert llm.available() is False
    with pytest.raises(llm.LLMError, match="ANTHROPIC_API_KEY is not set"):
        llm.ask("p", api_env)
    monkeypatch.setenv("ANTHROPIC_API_KEY", "x")
    monkeypatch.setitem(sys.modules, "anthropic", None)  # import anthropic -> ImportError
    monkeypatch.setattr(llm, "sdk_available", lambda: False)
    assert llm.available() is False
    with pytest.raises(llm.LLMError, match="needs the anthropic SDK"):
        llm.ask("p", api_env)
    errors, warnings = pipeline.preflight(ROOT, needs_model=True)
    assert any("anthropic SDK is not installed" in e for e in errors)
    monkeypatch.setattr(pipeline.shutil, "which", lambda name: None)
    _, warnings = pipeline.preflight(ROOT, needs_model=True)
    assert any("prove and refine agents need the CLI" in w for w in warnings)


def test_auth_modes(monkeypatch):
    monkeypatch.setenv("ANTHROPIC_API_KEY", "k")
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "login")
    assert "ANTHROPIC_API_KEY" not in llm.claude_env()
    for mode in ("api-key", "api"):
        monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", mode)
        assert llm.claude_env()["ANTHROPIC_API_KEY"] == "k" and llm.claude_auth() == mode
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "bogus")
    with pytest.raises(llm.LLMError, match="login, api-key, api"):
        llm.claude_auth()


def test_price_table_is_dated_and_complete():
    assert re.fullmatch(r"\d{4}-\d{2}-\d{2}", llm.PRICES_DATE)
    assert llm.DEFAULT_API_MODEL in llm.PRICES
    for model, row in llm.PRICES.items():
        assert len(row) == 4 and all(p > 0 for p in row), model
        assert row[2] == pytest.approx(row[0] * 1.25) and row[3] < row[0], model
    assert llm.api_cost_usd("claude-opus-5-5", _usage(1_000_000)) == pytest.approx(4.0)
    assert llm.api_cost_usd(
        "claude-opus-5-5", SimpleNamespace(**_usage(0, 1_000_000))
    ) == pytest.approx(20.0)


def test_budget_rule_and_skip_records(tmp_path):
    assert not llm.over_budget(4.0, None, 100.0)
    assert not llm.over_budget(2.0, 5.0, 2.0)  # 4 <= 5: the next call fits
    assert llm.over_budget(4.0, 5.0, 2.0)  # 6 > 5: it would cross
    assert llm.over_budget(5.0, 5.0) and not llm.over_budget(4.99, 5.0)
    sk = llm.budget_skip("m.py:<module>.f", 4.0, 5.0, 2.0, property="p1")
    assert sk["function"] == "m.py:<module>.f" and sk["property"] == "p1" and sk["spent_usd"] == 4.0
    assert sk["reason"].startswith(
        "budget: $4.00 of $5.00 spent; the next call (about $2.00) would cross it"
    )
    llm.record_skips(tmp_path, "describe", [sk])
    llm.record_skips(tmp_path, "formalize", [dict(function="g", reason="r")])
    llm.record_skips(
        tmp_path, "describe", [dict(function="h", reason="again")]
    )  # replaces its own stage
    data = json.loads((tmp_path / FILES["budget"]).read_text())
    assert [(s["stage"], s["function"]) for s in data["skipped"]] == [
        ("formalize", "g"),
        ("describe", "h"),
    ]
    llm.record_skips(tmp_path / "none", "model", [])  # nothing to record, no file
    assert not (tmp_path / "none" / FILES["budget"]).exists()


# --- a run with --budget-usd stops at the budget and the report names the skips -------------


class FakeClient:
    """Duck-typed stand-in for anthropic.Anthropic: every answer costs `usage` at list price."""

    def __init__(self, usage):
        self.usage, self.prompts, self.options = usage, [], []
        self.messages = SimpleNamespace(create=self._create)

    def with_options(self, **kw):
        self.options.append(kw)
        return self

    def _create(self, *, model, max_tokens, messages):
        prompt = messages[0]["content"]
        self.prompts.append(prompt)
        keys = re.findall(r'"key": "(f\d+)"', prompt)
        answer = {
            "functions": [
                {
                    "key": k,
                    "summary": f"Function {k}.",
                    "properties": [
                        {
                            "id": "p1",
                            "text": f"{k} returns an integer.",
                            "kind": "postcondition",
                            "evidence": ["implementation"],
                        }
                    ],
                }
                for k in keys
            ]
        }
        return SimpleNamespace(
            model=model,
            stop_reason="end_turn",
            stop_details=None,
            content=[SimpleNamespace(type="text", text="<json>" + json.dumps(answer) + "</json>")],
            usage=SimpleNamespace(**self.usage),
        )


def test_run_with_budget_stops_at_the_budget_and_reports_spend(api_env, monkeypatch, capsys):
    from test_nl_prove_pipeline import Stubs, _src

    client = FakeClient(_usage(500_000))  # $2.00 per call at the opus-5-5 input price
    monkeypatch.setattr(llm, "_API_CLIENT", client)
    stubs = Stubs()
    real_describe = describe.describe

    def impl(name):
        if name == "describe":  # one function per call, so the stage can stop between functions
            return lambda t, out, **kw: real_describe(t, out, batch_size=1, parallel=1, **kw)
        return stubs.impl(name)

    monkeypatch.setattr(pipeline, "_impl", impl)
    src, out = _src(api_env), api_env / "run"
    argv = [
        str(src),
        "PipelinePython",
        "--deep",
        "--no-prove",
        "--judge",
        "none",
        "--skip-preflight",
        "--lean-root",
        str(ROOT),
        "--out",
        str(out),
        "--budget-usd",
        "5",
    ]
    rc = pipeline.main(argv)
    stdout = capsys.readouterr().out
    assert rc in (0, 1)
    run = json.loads((out / "run.json").read_text())
    # add ($2) and fraction ($2) were described; quotient would have crossed $5 and was not started.
    assert (
        len(client.prompts) == 2
        and run["stages"]["describe"]["cost_usd"] == 4.0
        and run["cost_usd"] == 4.0
    )
    assert run["budget_usd"] == 5.0 and run["stages"]["describe"]["status"] == "ok"
    english = json.loads((out / FILES["english"]).read_text())
    assert [e["function"].split(".")[-1] for e in english] == ["add", "fraction"]
    budget = json.loads((out / FILES["budget"]).read_text())
    assert budget["skipped"] == [
        {
            "function": "numbers.py:<module>.quotient",
            "stage": "describe",
            "reason": "budget: $4.00 of $5.00 spent; the next call (about $2.00) would cross it",
            "spent_usd": 4.0,
            "budget_usd": 5.0,
            "estimate_usd": 2.0,
        }
    ]
    meta = json.loads((out / "english.meta.json").read_text())
    assert meta["skipped"][0]["function"].endswith("quotient") and meta["cost_usd"] == 4.0
    # The pipeline went on to the report, which shows the spend and names the skip.
    rep = json.loads((out / FILES["report"]).read_text())
    assert (
        rep["run"]["stages"]["report"]["status"] == "ok"
        and rep["run"]["stages"]["check"]["status"] == "ok"
    )
    assert rep["budget"]["budget_usd"] == 5.0 and rep["budget"]["spent_usd"] == 4.0
    assert rep["budget"]["by_stage"]["describe"] == 4.0
    assert [s["function"] for s in rep["budget"]["skipped"]["describe"]] == [
        "numbers.py:<module>.quotient"
    ]
    quotient = next(f for f in rep["functions"] if f["name"].endswith("quotient"))
    assert quotient["budget_skips"][0]["stage"] == "describe"
    md = (out / "report.md").read_text()
    assert "## Spent vs budget" in md and "- budget: $5.00; spent: $4.00" in md
    assert re.search(r"- skipped at describe: 1 — numbers\.py:<module>\.quotient", md)
    assert re.search(r"describe\s+ok\s+\S+s\s+\$4\.0", stdout)
    # A bigger budget reruns describe (its inputs include the budget); the two described
    # functions are cache hits and only quotient is paid for.
    rc = pipeline.main(argv[:-1] + ["10"])
    run = json.loads((out / "run.json").read_text())
    assert len(client.prompts) == 3 and run["stages"]["describe"]["cost_usd"] == 2.0
    assert [
        e["function"].split(".")[-1] for e in json.loads((out / FILES["english"]).read_text())
    ] == ["add", "fraction", "quotient"]
    assert json.loads((out / FILES["budget"]).read_text())["skipped"] == []
    assert json.loads((out / FILES["report"]).read_text())["budget"]["skipped"] == {}


def test_describe_without_a_budget_is_unchanged(api_env, monkeypatch):
    from test_nl_prove_pipeline import fixture

    client = FakeClient(_usage(500_000))
    monkeypatch.setattr(llm, "_API_CLIENT", client)
    specs = describe.describe(fixture(), api_env / "d", batch_size=1, parallel=2)
    assert len(specs) == 3 and len(client.prompts) == 3
    assert not (api_env / "d" / FILES["budget"]).exists()
    meta = json.loads((api_env / "d" / "english.meta.json").read_text())
    assert meta["cost_usd"] == 6.0 and meta["model"] == "claude-code"


def test_formalize_stops_at_a_function_under_budget(tmp_path, monkeypatch):
    from autoform.nl import formalize as fz
    from test_nl_prove_pipeline import fixture

    calls = []

    def one(translation, fn, spec, prop, scratch, repairs=3, ask=None):
        calls.append(fn["name"])
        from autoform.nl.schema import Statement

        sid = fz.statement_id(fn["name"], prop["id"])
        return (
            Statement(
                sid,
                fn["name"],
                prop["id"],
                prop["text"],
                "True",
                [],
                "true",
                "true",
                elaborates=True,
            ),
            {"id": sid, "elaborates": True, "attempts": 1, "cost_usd": 1.5, "seconds": 0.0},
        )

    monkeypatch.setattr(fz, "formalize_one", one)
    t = fixture()
    english = [
        {
            "function": f["name"],
            "summary": "",
            "properties": [
                {"id": "p1", "text": "x", "kind": "postcondition", "evidence": []},
                {"id": "p2", "text": "y", "kind": "postcondition", "evidence": []},
            ],
        }
        for f in t["functions"]
    ]
    out = tmp_path / "f"
    stmts = fz.formalize(t, english, out, parallel=2, budget_usd=5.0)
    # add costs $3 (two properties); fraction would make $6 > $5, so it and quotient are skipped by name.
    assert len(stmts) == 2 and set(calls) == {"numbers.py:<module>.add"}
    budget = json.loads((out / FILES["budget"]).read_text())
    assert [
        (s["function"].split(".")[-1], s["property"], s["spent_usd"]) for s in budget["skipped"]
    ] == [
        ("fraction", "p1", 3.0),
        ("fraction", "p2", 3.0),
        ("quotient", "p1", 3.0),
        ("quotient", "p2", 3.0),
    ]
    stats = json.loads((out / "formalize-stats.json").read_text())
    assert stats["cost_usd"] == 3.0 and len(stats["skipped"]) == 4
    # Without a budget every property is formalized and nothing is recorded.
    calls.clear()
    stmts = fz.formalize(t, english, tmp_path / "g", parallel=2)
    assert len(stmts) == 6 and not (tmp_path / "g" / FILES["budget"]).exists()


def test_requirements_name_the_optional_sdk():
    # The SDK is an extra, not a hard requirement: the default backend is the CLI, and
    # CI's `pip install -r requirements.txt` must not pull a package no gate uses.
    text = (ROOT / "requirements.txt").read_text()
    assert not re.search(r"^anthropic", text, re.M) and "'.[llm]'" in text
    assert 'llm = ["anthropic>=1,<2"]' in (ROOT / "pyproject.toml").read_text()
    assert "AUTOFORM_CLAUDE_AUTH=api" in (ROOT / "docs/autoformalize.md").read_text()


# --- the bedrock backend: same client interface, AWS region and model id, no network -----------

BEDROCK_MODEL = "us.anthropic.claude-opus-5-5-v1:0"


@pytest.fixture
def bedrock_env(monkeypatch, tmp_path):
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "bedrock")
    monkeypatch.setenv("AWS_REGION", "us-east-1")
    monkeypatch.setenv("AUTOFORM_LLM_MODEL", BEDROCK_MODEL)
    monkeypatch.delenv("ANTHROPIC_API_KEY", raising=False)
    # Hermetic: ignore the developer's own AWS setup.
    monkeypatch.delenv("AWS_PROFILE", raising=False)
    monkeypatch.delenv("AUTOFORM_AWS_PROFILE", raising=False)
    monkeypatch.setenv("AWS_CONFIG_FILE", str(tmp_path / "aws-config"))
    monkeypatch.setenv("AWS_SHARED_CREDENTIALS_FILE", str(tmp_path / "aws-credentials"))
    monkeypatch.setattr(llm, "CACHE", tmp_path / "llm-cache")
    monkeypatch.setattr(llm, "_API_CLIENT", None)
    return tmp_path


class _BedrockFake:
    def __init__(self, usage=None):
        self.usage = usage or _usage(1000, 500)
        self.calls = []
        self.messages = SimpleNamespace(create=self._create)

    def with_options(self, **kw):
        return self

    def _create(self, *, model, max_tokens, messages):
        self.calls.append(model)
        return SimpleNamespace(
            model=model,
            stop_reason="end_turn",
            stop_details=None,
            content=[SimpleNamespace(type="text", text="ok")],
            usage=SimpleNamespace(**self.usage),
        )


def test_bedrock_prices_by_the_claude_name_inside_the_id(bedrock_env, monkeypatch):
    fake = _BedrockFake(_usage(1_000_000, 1_000_000))
    monkeypatch.setattr(llm, "_API_CLIENT", fake)
    text, cost = llm.ask("hello", bedrock_env)
    assert text == "ok" and fake.calls == [BEDROCK_MODEL]
    assert cost == pytest.approx(PRICE[0] + PRICE[1])
    # the longest name wins: 'claude-opus-5-5' is not read as 'claude-opus-5'
    assert llm.price_row("anthropic.claude-opus-5-5-v1:0") == llm.PRICES["claude-opus-5-5"]
    assert llm.price_row("eu.anthropic.claude-sonnet-5-v2:0") == llm.PRICES["claude-sonnet-5"]


def test_bedrock_refuses_what_it_cannot_price_or_name(bedrock_env, monkeypatch):
    monkeypatch.setattr(llm, "_API_CLIENT", _BedrockFake())
    monkeypatch.setenv(
        "AUTOFORM_LLM_MODEL", "arn:aws:bedrock:us-east-1:123456789012:inference-profile/custom-x"
    )
    with pytest.raises(llm.LLMError, match="no price for model"):
        llm.ask("p1", bedrock_env)
    monkeypatch.delenv("AUTOFORM_LLM_MODEL")
    with pytest.raises(llm.LLMError, match="needs AUTOFORM_LLM_MODEL"):
        llm.ask("p2", bedrock_env)
    monkeypatch.setenv("AUTOFORM_LLM_MODEL", BEDROCK_MODEL)
    with pytest.raises(llm.LLMError, match="runs no tools"):
        llm.ask("p3", bedrock_env, tools=llm.TOOLS_LEAN)
    assert not (bedrock_env / "llm-cache").exists()  # nothing failed is cached


def test_bedrock_client_is_built_with_the_region_and_needs_one(bedrock_env, monkeypatch):
    built = []

    class Recorder:
        def __init__(self, **kw):
            built.append(kw)

    anthropic = pytest.importorskip("anthropic")
    monkeypatch.setattr(anthropic, "AnthropicBedrock", Recorder)
    assert isinstance(llm.api_client(), Recorder) and built == [{"aws_region": "us-east-1"}]
    monkeypatch.setattr(llm, "_API_CLIENT", None)
    monkeypatch.delenv("AWS_REGION")
    monkeypatch.delenv("AWS_DEFAULT_REGION", raising=False)
    assert llm.available() is False
    with pytest.raises(llm.LLMError, match="AWS_REGION"):
        llm.api_client()
    monkeypatch.setenv("AWS_DEFAULT_REGION", "eu-west-1")
    assert llm.bedrock_region() == "eu-west-1"


def test_bedrock_cli_agents_are_routed_through_bedrock(bedrock_env, monkeypatch):
    env = llm.claude_env()
    assert env["CLAUDE_CODE_USE_BEDROCK"] == "1" and env["AWS_REGION"] == "us-east-1"
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "api-key")
    assert "CLAUDE_CODE_USE_BEDROCK" not in llm.claude_env()


def test_bedrock_preflight_names_each_missing_piece(bedrock_env, monkeypatch):
    monkeypatch.delenv("AWS_REGION")
    monkeypatch.delenv("AWS_DEFAULT_REGION", raising=False)
    monkeypatch.delenv("AUTOFORM_LLM_MODEL")
    monkeypatch.setattr(llm, "sdk_available", lambda: False)
    errors, warnings = pipeline.preflight(ROOT, needs_model=True)
    text = " | ".join(errors)
    assert "AWS_REGION" in text and "AUTOFORM_LLM_MODEL" in text and "[bedrock]" in text, errors
    assert any("credentials come from the standard chain" in w for w in warnings), warnings


# --- egress policy (AUTOFORM_LLM_ALLOWED_BACKENDS), private cache, secrets in records --------


@pytest.fixture(autouse=True)
def _no_egress_policy(monkeypatch):
    """A policy in the developer's shell must not change what the other tests see."""
    monkeypatch.delenv(llm.ALLOWED_ENV, raising=False)
    monkeypatch.delenv("CLAUDE_CODE_USE_BEDROCK", raising=False)


def _no_cli(*args, **kwargs):
    raise AssertionError("a claude CLI child was launched under a policy that refuses it")


def test_policy_refuses_an_unlisted_backend_before_anything_is_sent(api_env, monkeypatch):
    client = FakeClient(_usage(10))
    monkeypatch.setattr(llm, "_API_CLIENT", client)
    monkeypatch.setattr(llm.subprocess, "Popen", _no_cli)
    monkeypatch.setenv(llm.ALLOWED_ENV, "bedrock")
    assert llm.available() is False
    with pytest.raises(
        llm.LLMError,
        match=r"AUTOFORM_CLAUDE_AUTH=api uses the api backend, which "
        r"AUTOFORM_LLM_ALLOWED_BACKENDS=bedrock does not allow; nothing was sent",
    ):
        llm.ask("proprietary source", api_env)
    errors, _ = pipeline.preflight(ROOT, needs_model=True)
    assert any(llm.ALLOWED_ENV in e for e in errors), errors
    # The CLI backends are refused the same way, and no `claude` process is started.
    monkeypatch.setattr(llm.shutil, "which", lambda name: "/bin/claude")
    for mode in ("login", "api-key"):
        monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", mode)
        assert llm.available() is False
        with pytest.raises(llm.LLMError, match=f"uses the {mode} backend"):
            llm.ask("proprietary source", api_env)
        with pytest.raises(llm.LLMError, match=llm.ALLOWED_ENV):
            llm.claude_env()
    # Set but empty allows nothing; a typo is an error, never an open policy.
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "api")
    monkeypatch.setenv(llm.ALLOWED_ENV, " ")
    with pytest.raises(llm.LLMError, match=r"=\(empty\) does not allow"):
        llm.ask("proprietary source", api_env)
    monkeypatch.setenv(llm.ALLOWED_ENV, "api,bedrok")
    with pytest.raises(llm.LLMError, match="unknown backend 'bedrok'"):
        llm.claude_auth()
    assert client.prompts == []


@pytest.mark.parametrize(
    "backend, allowed, refused",
    [("any-remote", "api,login,api-key,bedrock", True), ("ollama", "", False)],
)
def test_tier3_proposer_obeys_the_policy(tmp_path, backend, allowed, refused):
    import subprocess

    env = dict(
        os.environ,
        AUTOFORM_NEURAL="1",
        AUTOFORM_NEURAL_BACKEND=backend,
        OLLAMA_HOST="http://127.0.0.1:9",
        **{llm.ALLOWED_ENV: allowed},
    )  # port 9: nothing listens
    out = subprocess.run(
        [sys.executable, str(ROOT / "scripts/prover/propose.py")],
        input="True",
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
    ).stdout
    assert ("# refused (%s)" % backend in out) is refused, out


def test_policy_allows_a_listed_backend_but_not_its_unlisted_cli_children(api_env, monkeypatch):
    client = FakeClient(_usage(10))
    monkeypatch.setattr(llm, "_API_CLIENT", client)
    monkeypatch.setenv(llm.ALLOWED_ENV, " API ")
    text, _ = llm.ask("allowed", api_env)
    assert text and len(client.prompts) == 1
    # The api mode hands its key to the CLI agents, which is the api-key backend: refused.
    with pytest.raises(
        llm.LLMError, match=r"the claude CLI \(AUTOFORM_CLAUDE_AUTH=api\) uses the api-key backend"
    ):
        llm.claude_env()
    _, warnings = pipeline.preflight(ROOT, needs_model=True)
    assert any(
        "prove and refine agents run the claude CLI and will be refused" in w for w in warnings
    ), warnings
    from autoform.harness import generator, prover

    monkeypatch.setattr(prover.shutil, "which", lambda name: "/bin/claude")
    with pytest.raises(llm.LLMError, match="api-key backend"):
        prover.ClaudeCodeAgent()
    # A CLI child forced onto an allowed backend is not refused for its nominal mode.
    monkeypatch.setenv(llm.ALLOWED_ENV, "bedrock")
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "login")
    monkeypatch.setenv("CLAUDE_CODE_USE_BEDROCK", "1")
    assert llm.claude_auth() == "login" and llm.claude_env()["CLAUDE_CODE_USE_BEDROCK"] == "1"
    monkeypatch.setenv("CLAUDE_CODE_USE_BEDROCK", "yes")  # not the value autoform sets: unforced
    with pytest.raises(llm.LLMError, match="uses the login backend"):
        llm.claude_env()
    # The candidate generator calls the SDK directly (the api backend).
    _, notes = generator.generators("llm")
    assert any("the llm candidate generator uses the api backend" in n for n in notes), notes


def test_doctor_reports_the_egress_policy():
    from autoform import cli

    env = dict(os.environ, AUTOFORM_CLAUDE_AUTH="login", **{llm.ALLOWED_ENV: "api"})
    warnings = []
    policy = cli.llm_policy_report(env, warnings)
    assert policy["allowed"] == ["api"] and policy["backend"] == "login"
    assert policy["backend_allowed"] is False and policy["cli_backend"] == "login"
    assert any(
        "AUTOFORM_CLAUDE_AUTH=login is not in AUTOFORM_LLM_ALLOWED_BACKENDS" in w for w in warnings
    )
    env["AUTOFORM_CLAUDE_AUTH"] = "api"
    warnings = []
    policy = cli.llm_policy_report(env, warnings)
    assert policy["backend_allowed"] is True and policy["cli_allowed"] is False
    assert any("prove and refine agents will refuse" in w for w in warnings)
    del env[llm.ALLOWED_ENV]
    warnings = []
    assert cli.llm_policy_report(env, warnings)["allowed"] is None and warnings == []


def test_prompt_cache_is_never_readable_by_others(api_env, monkeypatch):
    monkeypatch.setattr(llm, "_API_CLIENT", FakeClient(_usage(10)))
    old = os.umask(0o022)
    try:
        llm.ask("first", api_env)
        cache = api_env / "llm-cache"
        (entry,) = cache.iterdir()
        assert cache.stat().st_mode & 0o777 == 0o700
        assert entry.stat().st_mode & 0o777 == 0o600
        # A cache an older version left world-readable is tightened on the next write.
        os.chmod(cache, 0o755)
        os.chmod(entry, 0o644)
        llm.ask("second", api_env)
        assert cache.stat().st_mode & 0o777 == 0o700
        assert all(p.stat().st_mode & 0o077 == 0 for p in cache.iterdir() if p != entry)
        from autoform.harness import prover

        prover._cache_put(api_env / "proofs", "k", "by rfl", [])
        assert (api_env / "proofs").stat().st_mode & 0o777 == 0o700
        assert (api_env / "proofs" / "k.json").stat().st_mode & 0o777 == 0o600
    finally:
        os.umask(old)


# Values planted under secret-shaped names (*_KEY, *_TOKEN, *SECRET*, *PASSWORD*, cloud
# credential variables); none may reach any file a run writes.
SECRETS = {
    "GH_TOKEN": "planted-token-2",
    "CLOUD_SECRET_ACCESS_KEY": "planted-secret-access-3",
    "DB_PASSWORD": "planted-password-4",
    "SERVICE_SESSION_TOKEN": "planted-session-5",
    "MY_CLIENT_SECRET": "planted-client-6",
}


def test_run_records_hold_no_secret_environment_values(api_env, monkeypatch):
    from test_nl_prove_pipeline import Stubs, _src

    for name, value in SECRETS.items():
        monkeypatch.setenv(name, value)
    client = FakeClient(_usage(1000))
    monkeypatch.setattr(llm, "_API_CLIENT", client)
    stubs = Stubs()
    # The real describe stage, so the prompt really goes to the (fake) model with the key set.
    monkeypatch.setattr(
        pipeline,
        "_impl",
        lambda name: describe.describe if name == "describe" else stubs.impl(name),
    )
    src, out = _src(api_env), api_env / "run"
    pipeline.main(
        [
            str(src),
            "PipelinePython",
            "--deep",
            "--no-prove",
            "--judge",
            "none",
            "--skip-preflight",
            "--lean-root",
            str(ROOT),
            "--out",
            str(out),
            "--budget-usd",
            "5",
        ]
    )
    files = [p for p in out.rglob("*") if p.is_file()]
    # Not vacuous: the model was called (with the planted key in the environment) and records exist.
    assert client.prompts and (out / "run.json").is_file() and len(files) > 3, files
    planted = dict(SECRETS, api_key="sk-ant-test-not-a-real-key")  # the key api_env sets
    for path in files:
        data = path.read_bytes()
        for name, value in planted.items():
            assert value.encode() not in data, f"{name} written to {path.relative_to(out)}"


# --- AWS profiles for bedrock ---------------------------------------------------------------


def _aws_files(tmp_path):
    (tmp_path / "aws-config").write_text(
        "[default]\nregion = us-east-1\n\n[profile dev]\nsso_session = s\n\n[sso-session s]\n"
    )
    (tmp_path / "aws-credentials").write_text("[prod]\naws_access_key_id = AKIAFAKE\n")


def test_profile_lookup_reads_section_names_from_both_files(bedrock_env):
    _aws_files(bedrock_env)
    assert llm.aws_profile_exists("dev")  # `[profile dev]` in the config file
    assert llm.aws_profile_exists("prod")  # `[prod]` in the credentials file
    assert llm.aws_profile_exists("default") and llm.aws_profile_exists("")
    assert not llm.aws_profile_exists("s")  # an sso-session is not a profile
    assert not llm.aws_profile_exists("staging")


def test_explicit_profile_beats_aws_profile_and_reaches_the_client(bedrock_env, monkeypatch):
    _aws_files(bedrock_env)
    built = []

    class Recorder:
        def __init__(self, **kw):
            built.append(kw)

    anthropic = pytest.importorskip("anthropic")
    monkeypatch.setattr(anthropic, "AnthropicBedrock", Recorder)
    monkeypatch.setenv("AWS_PROFILE", "prod")
    llm.api_client()
    assert built[-1] == {"aws_region": "us-east-1", "aws_profile": "prod"}  # AWS_PROFILE alone
    monkeypatch.setattr(llm, "_API_CLIENT", None)
    monkeypatch.setenv("AUTOFORM_AWS_PROFILE", "dev")
    llm.api_client()
    assert built[-1] == {"aws_region": "us-east-1", "aws_profile": "dev"}  # the explicit one wins
    monkeypatch.setattr(llm, "_API_CLIENT", None)
    monkeypatch.delenv("AUTOFORM_AWS_PROFILE")
    monkeypatch.delenv("AWS_PROFILE")
    llm.api_client()
    assert built[-1] == {"aws_region": "us-east-1"}  # no profile: the default chain, as before


def test_an_undefined_profile_is_refused_even_without_the_sdk(bedrock_env, monkeypatch):
    """The profile check runs before the SDK import, so a runner without `anthropic` still
    names the undefined profile instead of asking for the extra."""
    _aws_files(bedrock_env)
    monkeypatch.setenv("AUTOFORM_AWS_PROFILE", "staging")
    monkeypatch.setitem(sys.modules, "anthropic", None)  # `import anthropic` raises ImportError
    with pytest.raises(llm.LLMError, match=r"'staging'.*AUTOFORM_AWS_PROFILE"):
        llm.api_client()


def test_an_undefined_profile_is_refused_before_any_call(bedrock_env, monkeypatch):
    _aws_files(bedrock_env)
    monkeypatch.setenv("AUTOFORM_AWS_PROFILE", "staging")
    with pytest.raises(llm.LLMError, match=r"'staging'.*AUTOFORM_AWS_PROFILE"):
        llm.api_client()
    monkeypatch.delenv("AUTOFORM_AWS_PROFILE")
    monkeypatch.setenv("AWS_PROFILE", "nope")
    with pytest.raises(llm.LLMError, match=r"'nope'.*AWS_PROFILE"):
        llm.api_client()


def test_the_claude_child_gets_the_explicit_profile_only_on_bedrock(bedrock_env, monkeypatch):
    monkeypatch.setenv("AUTOFORM_AWS_PROFILE", "dev")
    assert llm.claude_env()["AWS_PROFILE"] == "dev"  # bedrock mode
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "login")
    monkeypatch.setenv("CLAUDE_CODE_USE_BEDROCK", "1")  # a child forced onto bedrock from outside
    assert llm.claude_env()["AWS_PROFILE"] == "dev"
    monkeypatch.delenv("CLAUDE_CODE_USE_BEDROCK")
    assert "AWS_PROFILE" not in llm.claude_env()  # login backend: nothing to route
    monkeypatch.setenv("AUTOFORM_CLAUDE_AUTH", "api-key")
    assert "AWS_PROFILE" not in llm.claude_env()


@pytest.mark.parametrize(
    "build,expect",
    [
        (lambda e: e.SSOTokenLoadError(error_msg="expired"), "aws sso login --profile dev"),
        (lambda e: e.NoCredentialsError(), "profile 'dev'"),
        (lambda e: e.ProfileNotFound(profile="dev"), "aws configure list-profiles"),
    ],
)
def test_credential_failures_say_what_to_do(bedrock_env, monkeypatch, build, expect):
    exceptions = pytest.importorskip("botocore.exceptions")
    _aws_files(bedrock_env)
    monkeypatch.setenv("AUTOFORM_AWS_PROFILE", "dev")
    failure = build(exceptions)

    class Client:
        def with_options(self, **kw):
            return self

        class messages:
            @staticmethod
            def create(**kw):
                raise failure

    monkeypatch.setattr(llm, "_API_CLIENT", Client())
    with pytest.raises(llm.LLMError, match="model error") as caught:
        llm.ask("hello", bedrock_env)
    assert expect in str(caught.value)
    assert not isinstance(caught.value, llm.TransientLLMError)  # never retried


def test_preflight_reports_an_undefined_profile(bedrock_env, monkeypatch):
    _aws_files(bedrock_env)
    monkeypatch.setattr(pipeline.shutil, "which", lambda name: "/usr/bin/claude")
    monkeypatch.setenv("AUTOFORM_AWS_PROFILE", "staging")
    errors, warnings = pipeline.preflight(None)
    assert any("'staging'" in e for e in errors)
    monkeypatch.setenv("AUTOFORM_AWS_PROFILE", "dev")
    errors, warnings = pipeline.preflight(None)
    assert not any("profile" in e for e in errors)
    assert any("profile 'dev'" in w for w in warnings)
