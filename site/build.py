#!/usr/bin/env python3
"""Build the autoform documentation site into _site/.

    python site/build.py [--out _site] [--check]

Pages are Markdown in site/pages (front matter: title, group, order, summary). Anything
quantitative is generated from the repository at build time, so it cannot drift from the code:
the Core constructor lists, numeric presets, trusted-base sizes, environment variables, artifact
and exit-code tables (parsed from docs/cli.md), the workflow list, and an index of every source
file's own docstring. A `{{file path}}` reference to a path that does not exist fails the build.
"""
from __future__ import annotations

import argparse
import ast
import html
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

import markdown

SITE = Path(__file__).resolve().parent
URL = "https://mbhatt1.github.io/autoform/"
ROOT = SITE.parent
REPO = "mbhatt1/autoform"
BLOB = f"https://github.com/{REPO}/blob/main/"
GROUPS = [
    ("start", "Start here"),
    ("understand", "Learn, in order"),
    ("trust", "Trust and evidence"),
    ("reference", "Look things up"),
    ("project", "Project"),
]
errors: list[str] = []


def esc(s: str) -> str:
    return html.escape(s, quote=True)


def run(*cmd, cwd=ROOT) -> str:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True).stdout


def need(path: str) -> str:
    if not (ROOT / path).exists():
        errors.append(f"referenced path does not exist: {path}")
    return path


def wrap_path(p: str) -> str:
    """Escape a path and allow line breaks only after a slash or underscore, or before a dot."""
    return esc(p).replace("/", "/<wbr>").replace("_", "_<wbr>").replace(".", "<wbr>.")


def gh(path: str, text: str | None = None) -> str:
    need(path)
    return f'<a class="src" href="{BLOB}{esc(path)}"><code>{wrap_path(text or path)}</code></a>'


# ---- generated facts -----------------------------------------------------------------------


def table(headers, rows, cls="", filt=False) -> str:
    out = []
    if filt:
        out.append('<input class="tfilter" type="search" placeholder="Filter this table…" aria-label="Filter table">')
    out.append(f'<div class="tablewrap"><table class="{cls}"><thead><tr>')
    out += [f"<th>{h}</th>" for h in headers]
    out.append("</tr></thead><tbody>")
    for r in rows:
        out.append("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>")
    out.append("</tbody></table></div>")
    return "".join(out)


def md_inline(t: str) -> str:
    t = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", t)  # keep link text, drop targets that would not resolve here
    t = esc(t)
    t = re.sub(r"`([^`]+)`", r"<code>\1</code>", t)
    t = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", t)
    return t


def md_table(path: str, heading: str):
    """Rows (list of cell strings) of the first table after the heading line in a Markdown file."""
    lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
    start = next((i for i, l in enumerate(lines) if re.match(rf"#+ {re.escape(heading)}\s*$", l)), None)
    if start is None:
        errors.append(f"{path}: heading {heading!r} not found")
        return [], []
    i = start + 1
    while i < len(lines) and not lines[i].startswith("|"):
        i += 1
    rows = []
    while i < len(lines) and lines[i].startswith("|"):
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", lines[i].strip().strip("|"))]
        rows.append(cells)
        i += 1
    head, body = rows[0], [r for r in rows[2:]]
    return head, body


def gen_cli_table(heading, cols=None, filt=True) -> str:
    head, body = md_table("docs/cli.md", heading)
    return table([esc(h) for h in head], [[md_inline(c) for c in r] for r in body], filt=filt)


def lean_ctors(name: str) -> list[str]:
    t = (ROOT / "Autoform/Lang/Core/Syntax.lean").read_text().split("\n")
    i = next(i for i, l in enumerate(t) if l.startswith(f"inductive {name} "))
    out = []
    for l in t[i + 1 :]:
        if re.match(r"^(inductive|structure|def|abbrev|namespace|end|theorem|instance|mutual|open)\b", l):
            break
        m = re.match(r"\s+\| (\w+)", l)
        if m:
            out.append(m.group(1))
    return out


def gen_core() -> str:
    rows = []
    desc = {
        "Dialect": "the language whose semantics a program carries",
        "Val": "runtime values",
        "Expr": "expressions",
        "Stmt": "statements",
        "EResult": "outcome of evaluating an expression",
    }
    for n in ("Dialect", "Val", "Expr", "Stmt", "EResult"):
        c = lean_ctors(n)
        rows.append([f"<code>{n}</code>", str(len(c)), desc[n], " ".join(f"<code>{x}</code>" for x in c)])
    return table(["type", "constructors", "is", "all constructors"], rows) + (
        "<p class='note'>Counted from <code>Autoform/Lang/Core/Syntax.lean</code> when the site is built.</p>"
    )


def gen_numconfig() -> str:
    t = (ROOT / "Autoform/Lang/Core/Numeric.lean").read_text()
    names = re.findall(r"^def (python|c32|c32Wrapv|c64Wrapv|u32|java32|java64|go64) : NumConfig", t, re.M)
    return "<p>" + " ".join(f"<code>NumConfig.{n}</code>" for n in names) + "</p>"


def gen_tcb() -> str:
    out = run(sys.executable, "scripts/tcb_size.py")
    rows = []
    for l in out.splitlines():
        m = re.match(r"^([a-z0-9-]+)\s+(\d+)\s+(\d+)\s*(.*)$", l)
        if m:
            rows.append([f"<code>{m[1]}</code>", f"{int(m[2]):,}", m[3], esc(m[4])])
        elif l.startswith("TOTAL"):
            m = re.match(r"^TOTAL\s+(\d+)\s+(\d+)", l)
            rows.append(["<strong>TOTAL</strong>", f"<strong>{int(m[1]):,}</strong>", m[2], "distinct repository files; external components not counted"])
    return table(["component", "lines", "files", "notes"], rows) + (
        "<p class='note'>From <code>scripts/tcb_size.py</code>, run when the site is built. "
        "What each component can get wrong, and the check that bounds it, is in "
        f"{gh('docs/trusted-base.md')}.</p>"
    )


def first_doc_line(path: Path) -> str:
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return ""
    if path.suffix == ".py":
        try:
            d = ast.get_docstring(ast.parse(text)) or ""
        except SyntaxError:
            d = ""
        line = next((l.strip() for l in d.splitlines() if l.strip()), "")
        line = re.sub(r"^[\w./-]+\.py\s*[-—:–]+\s*", "", line)
        return line
    if path.suffix == ".lean":
        m = re.search(r"/-!\s*(.*?)(?:\n\n|-/)", text, re.S)
        if m:
            line = next((l.strip() for l in m.group(1).splitlines() if l.strip()), "")
            return re.sub(r"^#+\s*", "", line)
        return ""
    for l in text.splitlines()[:25]:
        s = re.sub(r"\s*\*+/\s*$", "", l.strip().lstrip("/*#-").strip())
        if len(s) > 12 and not s.startswith(("import", "package", "!")):
            return s
    return ""


def gen_modules() -> str:
    sections = [
        ("Lean: Core language", "Autoform/Lang/Core", "*.lean"),
        ("Lean: other languages and support", "Autoform", "*.lean"),
        ("Lean: Imp and p-code semantics", "Autoform/Lang/Imp", "*.lean"),
        ("Lean: p-code", "Autoform/Lang/PCode", "*.lean"),
        ("Lean: proof harness", "Autoform/Harness", "*.lean"),
        ("Exporter and renderer", "cartographer", "*"),
        ("Source compiler", "cartographer/compiler", "*.scala"),
        ("Pipeline scripts", "scripts", "*.py"),
        ("Python package: command line", "src/autoform", "*.py"),
        ("Python package: autoformalize (nl)", "src/autoform/nl", "*.py"),
        ("Python package: formalize (harness)", "src/autoform/harness", "*.py"),
    ]
    out = ['<input class="tfilter" type="search" placeholder="Filter files by name or description…" aria-label="Filter">']
    seen = set()
    for title, d, pat in sections:
        files = sorted(p for p in (ROOT / d).glob(pat) if p.is_file() and p.suffix in (".py", ".lean", ".scala", ".sc", ".sh"))
        files = [p for p in files if str(p) not in seen]
        if not files:
            continue
        rows = []
        for p in files:
            seen.add(str(p))
            rel = p.relative_to(ROOT).as_posix()
            n = sum(1 for _ in p.open(encoding="utf-8", errors="ignore"))
            rows.append([f'<a class="src" href="{BLOB}{rel}"><code>{wrap_path(rel)}</code></a>', f"{n:,}", esc(first_doc_line(p))])
        out.append(f"<h3>{esc(title)}</h3>")
        out.append(table(["file", "lines", "what it says it is"], rows, cls="modules"))
    return "".join(out)


def gen_workflows() -> str:
    rows = []
    for p in sorted((ROOT / ".github/workflows").glob("*.yml")):
        t = p.read_text()
        name = re.search(r"^name:\s*(.+)$", t, re.M)
        on = re.search(r"^on:\s*\n((?:[ \t].*\n|\n)+)", t, re.M)
        trig = sorted(set(re.findall(r"^  ([a-z_]+):", on.group(1), re.M))) if on else []
        rows.append([f'<a class="src" href="{BLOB}.github/workflows/{p.name}"><code>{p.name}</code></a>', esc(name.group(1) if name else ""), esc(", ".join(trig))])
    return table(["file", "name", "triggers"], rows)


def gen_docs_index() -> str:
    rows = []
    for p in sorted((ROOT / "docs").glob("*.md")):
        t = p.read_text(encoding="utf-8")
        title = re.search(r"^#\s+(.+)$", t, re.M)
        body = next((l.strip() for l in t.splitlines() if l.strip() and not l.startswith(("#", "|", "```", "-", ">", "!", "<"))), "")
        rows.append([f'<a href="{BLOB}docs/{p.name}"><code>{p.name}</code></a>', md_inline((title.group(1) if title else p.stem)[:90]), md_inline(body[:170])])
    return table(["file", "title", "opening line"], rows, filt=True)


def gen_stats() -> str:
    def count(pat):
        return len(list(ROOT.glob(pat)))

    lean = len([p for p in ROOT.glob("Autoform/**/*.lean") if "Generated" not in p.parts and "SpecsGen" not in p.parts])
    items = [
        (f"{count('tests/test_*.py')}", "test files"),
        (f"{count('scripts/*.py') + count('scripts/*.sh')}", "scripts"),
        (f"{lean}", "hand-written Lean modules"),
        (f"{count('.github/workflows/*.yml')}", "CI workflows"),
        (f"{count('docs/*.md')}", "documents"),
        (f"{count('docs/diagrams/*.svg')}", "diagrams"),
    ]
    return '<div class="stats">' + "".join(f'<div class="stat"><b>{a}</b><span>{b}</span></div>' for a, b in items) + "</div>"


GLOSS = json.loads((SITE / "glossary.json").read_text())
_GIDS = {g["term"]: re.sub(r"[^a-z0-9]+", "-", g["term"].lower()).strip("-") for g in GLOSS}


def term_html(name: str, shown: str | None = None) -> str:
    g = next((g for g in GLOSS if g["term"].lower() == name.lower()), None)
    if g is None:
        errors.append(f"unknown glossary term {name}")
        return name
    return f'<a class="term" href="glossary.html#{_GIDS[g["term"]]}" data-def="{esc(g["def"])}">{esc(shown or name)}</a>'


def gen_glossary() -> str:
    rows = [
        [f'<span id="{_GIDS[g["term"]]}"><code>{esc(g["term"])}</code></span>', esc(g["def"])]
        for g in sorted(GLOSS, key=lambda g: g["term"].lower())
    ]
    return table(["term", "meaning"], rows, filt=True)


_SKIP = {"a", "code", "pre", "h1", "h2", "h3", "h4", "button", "script", "style", "template", "figcaption", "th", "summary"}


def autolink(html_text: str) -> str:
    """Link the first plain-text mention of each glossary term on a page to its definition."""
    pats = [(g, re.compile(rf"\b({g['auto']})\b", re.I)) for g in GLOSS if g["auto"]]
    done: set[str] = set()
    out, depth = [], 0
    for part in re.split(r"(<[^>]+>)", html_text):
        if part.startswith("<"):
            m = re.match(r"<(/?)([a-zA-Z0-9]+)", part)
            if m and m[2].lower() in _SKIP and not part.endswith("/>"):
                depth += -1 if m[1] else 1
                depth = max(depth, 0)
            out.append(part)
            continue
        if depth == 0 and part.strip():
            hits = []
            for g, pat in pats:
                if g["term"] in done:
                    continue
                m = pat.search(part)
                if m:
                    hits.append((m.start(), m.end(), g["term"], m.group(1)))
            hits.sort()
            pieces, pos = [], 0
            for a, b, t, shown in hits:
                if a < pos:  # overlaps an earlier hit in this text run
                    continue
                done.add(t)
                pieces += [part[pos:a], term_html(t, shown)]
                pos = b
            part = "".join(pieces) + part[pos:]
        out.append(part)
    return "".join(out)


# Numbers quoted on the Results page. Each must still appear in README.md, so the page cannot
# drift from the repository's own record (which scripts/check_docs.py binds to run artifacts).
CORPORA = [  # name, version, hole-free, total, core, agree, diverge, specs
    ("cachetools", "7.1.7", 204, 209, 150, 94, 0, None),
    ("requests", "2.32.5", 226, 260, 134, 180, 0, 35),
    ("click", "8.2.1", 475, 549, 264, 210, 0, 73),
    ("jinja2", "3.1.6", 662, 817, 439, 209, 0, 68),
]
README_CLAIMS = [
    "94 agree, 0 divergences, 133 INCONCLUSIVE",
    "**204 of 209**", "requests 2.32.5 — 226/260 hole-free, core 134, 180 agree / 0 diverge, 35 specs",
    "click 8.2.1 — 475/549, core 264, 210 / 0, 73 specs", "jinja2 3.1.6 — 662/817, core 439, 209 / 0, 68 specs",
    "104 of 109 (95.4%)", "10,658 functions", "244 s at 3.3 GB", "459 s at 16.7 GB",
    "fmod(6, -9)", "3,833 of 9,352",
]


def check_readme_claims() -> None:
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    for c in README_CLAIMS:
        if c not in readme:
            errors.append(f"Results page quotes a figure that README.md no longer contains: {c!r}")


def gen_corpus_table() -> str:
    rows = []
    for n, v, hf, tot, core, ag, dv, sp in CORPORA:
        pct = 100 * hf / tot
        bar = f'<div class="bar"><i style="width:{pct:.1f}%"></i></div>'
        rows.append([f"<b>{n}</b> <small>{v}</small>", f"{hf} / {tot}<br>{bar}<small>{pct:.0f}% hole-free</small>", str(core), f"{ag} agree · {dv} diverge", "—" if sp is None else str(sp)])
    return table(["corpus", "functions translated without a hole", "verifiable core", "runtime comparison", "proved specs"], rows, cls="results") + (
        "<p class='note'>From the README's “Fidelity, measured” section: re-landed 2026-10-09 on the current exporter. "
        "“Hole-free” is an upper bound; the verifiable core additionally needs every callee to resolve. "
        "Cachetools also has 133 further cases the oracle could not compare (INCONCLUSIVE), each with a named reason.</p>"
    )


def gen_install() -> str:
    cfg = json.loads((SITE / "release.json").read_text())
    if cfg.get("on_pypi"):
        return (
            "```sh\npython -m pip install autoform-lean\nautoform setup     # installs any missing Lean, Joern or JDK\nautoform doctor    # checks every tool against the pinned versions\n```\n\n"
            "Then, to work from source instead: `git clone https://github.com/mbhatt1/autoform`."
        )
    return (
        "Autoform is not on PyPI yet, so install it from a checkout:\n\n"
        "```sh\ngit clone https://github.com/mbhatt1/autoform && cd autoform\n"
        "python -m pip install .\nautoform setup     # installs any missing Lean, Joern or JDK\nautoform doctor    # checks every tool against the pinned versions\n```"
    )


FIG = json.loads((SITE / "figures.json").read_text())
FIGS = {f[0]: f for f in FIG}


def fig_html(n: int, link=True) -> str:
    _, id_, title, cap, src = FIGS[n]
    need(f"docs/diagrams/{n:02d}-{id_}.svg")
    capr = md_inline(cap)
    src = re.sub(r"\s*\((?:lines?|~)[^)]*\)", "", src)
    return (
        f'<figure class="diagram" id="fig-{n}"><button class="zoom" aria-label="Enlarge figure {n}">'
        f'<img src="diagrams/{n:02d}-{id_}.svg" alt="{esc(title)}" loading="lazy"></button>'
        f"<figcaption><b>Figure {n}.</b> {esc(title)}<br><span>{capr}</span>"
        f'<span class="code">Code: {md_inline(src)}</span></figcaption></figure>'
    )


TAGS = {
    "start": [1, 2, 20],
    "pipeline": [2, 3, 16, 17, 20],
    "evidence": [4, 5, 6, 7, 11, 12, 13, 14, 15],
    "trust": [8, 22, 23],
    "paths": [1, 9, 10, 18, 19],
    "engineering": [21, 22, 23, 24],
}


def gen_gallery() -> str:
    cards = []
    for n in sorted(FIGS):
        _, id_, title, cap, src = FIGS[n]
        tags = " ".join(t for t, ns in TAGS.items() if n in ns)
        cards.append(
            f'<a class="card fig" data-tags="{tags}" data-text="{esc((title + " " + cap).lower())}" href="#fig-{n}">'
            f'<img src="diagrams/{n:02d}-{id_}.svg" alt="" loading="lazy"><span><b>{n}.</b> {esc(title)}</span></a>'
        )
    chips = "".join(f'<button class="chip" data-tag="{t}">{t}</button>' for t in TAGS)
    gal = f'<div class="gallery-tools"><input class="gfilter" type="search" placeholder="Search diagrams…" aria-label="Search diagrams"><div class="chips"><button class="chip on" data-tag="">all</button>{chips}</div></div><div class="grid">{"".join(cards)}</div>'
    full = "".join(f'<section class="galfig" data-text="{esc((FIGS[n][2] + " " + FIGS[n][3]).lower())}" data-tags="{" ".join(t for t, ns in TAGS.items() if n in ns)}">{fig_html(n)}</section>' for n in sorted(FIGS))
    return gal + full


SHORT = {
    "core": gen_core,
    "numconfig": gen_numconfig,
    "tcb": gen_tcb,
    "modules": gen_modules,
    "workflows": gen_workflows,
    "docs_index": gen_docs_index,
    "stats": gen_stats,
    "gallery": gen_gallery,
    "glossary": gen_glossary,
    "corpora": gen_corpus_table,
    "install": gen_install,
    "env": lambda: gen_cli_table("Environment variables"),
    "subcommands": lambda: gen_cli_table("Subcommands", filt=False),
    "artifacts": lambda: gen_cli_table("What a run leaves behind"),
}


def expand(text: str) -> str:
    text = re.sub(r"\{\{fig (\d+)\}\}", lambda m: f"\n\n{fig_html(int(m[1]))}\n\n", text)
    text = re.sub(r"\{\{file ([^}\s]+)(?: ([^}]+))?\}\}", lambda m: gh(m[1], m[2]), text)
    text = re.sub(r"\{\{term ([^}|]+)(?:\|([^}]+))?\}\}", lambda m: term_html(m[1].strip(), m[2]), text)
    text = re.sub(r"\{\{doc ([^}\s]+)(?: ([^}]+))?\}\}", lambda m: f'<a href="{BLOB}docs/{need("docs/" + m[1])[5:]}">{esc(m[2] or m[1])}</a>', text)

    def gen(m):
        if m[1] not in SHORT:
            errors.append(f"unknown generator {m[1]}")
            return ""
        out = SHORT[m[1]]()
        if out.lstrip().startswith("<"):
            out = f'<div markdown="0">{out}</div>'
        return f"\n\n{out}\n\n"

    return re.sub(r"\{\{gen (\w+)\}\}", gen, text)


# ---- pages ---------------------------------------------------------------------------------


def load_pages():
    pages = []
    for p in sorted((SITE / "pages").glob("*.md")):
        raw = p.read_text(encoding="utf-8")
        m = re.match(r"---\n(.*?)\n---\n(.*)", raw, re.S)
        meta = dict(l.split(": ", 1) for l in m.group(1).splitlines() if ": " in l)
        pages.append(dict(slug=p.stem, body=m.group(2), **meta))
    pages.sort(key=lambda p: (list(dict(GROUPS)).index(p["group"]), int(p["order"])))
    return pages


_TOP_FILES = (".md", ".sh")


def link_repo_files(html_text: str) -> str:
    """Turn `<code>path</code>` into a source link when the path is a file in the repository.

    Only paths with a folder, or top-level .md and .sh files, are linked, so the names of output
    artifacts (guarantee.json, audit.json) stay plain text.
    """
    def one(m):
        path = html.unescape(m[1])
        linkable = "/" in path or path.endswith(_TOP_FILES)
        if linkable and (ROOT / path).is_file():
            return gh(path)
        return m[0]

    pieces, depth = [], 0
    for part in re.split(r"(<code>[^<]*</code>|<[^>]+>)", html_text):
        if part.startswith("<code>") and depth == 0:
            pieces.append(re.sub(r"<code>([^<]*)</code>", one, part))
            continue
        m = re.match(r"<(/?)(a|pre)\b", part)
        if m:
            depth = max(depth + (-1 if m[1] else 1), 0)
        pieces.append(part)
    return "".join(pieces)


def render(page, md):
    body = expand(page["body"])
    html_body = link_repo_files(md.convert(body))
    if page["slug"] != "glossary":
        html_body = autolink(html_body)
    toc = md.toc_tokens
    md.reset()
    return html_body, toc


def toc_html(tokens, depth=0):
    out = ["<ul>"]
    for t in tokens:
        if t["level"] > 3:
            continue
        out.append(f'<li><a href="#{t["id"]}">{t["name"]}</a>')
        if t["children"] and depth < 1:
            out.append(toc_html(t["children"], depth + 1))
        out.append("</li>")
    out.append("</ul>")
    return "".join(out)


_EXT = re.compile(r'<a ([^>]*?)href="(https?://[^"]+)"([^>]*)>(.*?)</a>', re.S)


def mark_external(html_text: str) -> str:
    """Off-site links open in a new tab and carry a visible and a spoken marker."""

    def one(m):
        before, href, after, inner = m.groups()
        attrs = before + after
        if href.startswith(URL):
            return m[0]
        if 'class="' in attrs:
            attrs = attrs.replace('class="', 'class="ext ', 1)
        else:
            attrs += ' class="ext"'
        attrs = " ".join(attrs.split())
        return f'<a href="{href}" {attrs} target="_blank" rel="noopener">{inner}<span class="vh"> (opens in a new tab)</span></a>'

    return _EXT.sub(one, html_text)


def plain(html_text: str) -> str:
    t = re.sub(r"<(script|style)[^>]*>.*?</\1>", " ", html_text, flags=re.S)
    t = re.sub(r"<[^>]+>", " ", t)
    return re.sub(r"\s+", " ", html.unescape(t)).strip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(ROOT / "_site"))
    ap.add_argument("--check", action="store_true", help="build, report problems, write nothing")
    a = ap.parse_args()
    out = Path(a.out)
    check_readme_claims()
    pages = load_pages()
    md = markdown.Markdown(extensions=["tables", "fenced_code", "toc", "attr_list", "md_in_html", "sane_lists"], extension_configs={"toc": {"permalink": "#", "toc_depth": "2-3"}})
    sha = (run("git", "rev-parse", "--short", "HEAD").strip() or "dev")
    template = (SITE / "template.html").read_text(encoding="utf-8")
    rendered = []
    for p in pages:
        h, toc = render(p, md)
        rendered.append((p, h, toc))
    if errors:
        print("\n".join("ERROR: " + e for e in errors), file=sys.stderr)
        sys.exit(1)
    if a.check:
        print(f"ok: {len(pages)} pages")
        return
    if out.exists():
        shutil.rmtree(out)
    (out / "assets").mkdir(parents=True)
    (out / "diagrams").mkdir()
    for f in (SITE / "assets").iterdir():
        shutil.copy(f, out / "assets" / f.name)
    for f in (ROOT / "docs/diagrams").glob("*.svg"):
        shutil.copy(f, out / "diagrams" / f.name)
    nav = []
    for g, gname in GROUPS:
        items = [p for p, _, _ in rendered if p["group"] == g]
        if not items:
            continue
        nav.append(f'<div class="navgroup" data-g="{g}"><h4>{esc(gname)}</h4>')
        for p in items:
            nav.append(f'<a data-slug="{p["slug"]}" href="{p["slug"]}.html" title="{esc(p.get("summary", ""))}">{esc(p["title"])}</a>')
        nav.append("</div>")
    index = []
    for i, (p, h, toc) in enumerate(rendered):
        prev = rendered[i - 1][0] if i else None
        nxt = rendered[i + 1][0] if i + 1 < len(rendered) else None
        if p.get("next"):
            nxt = next(q for q, _, _ in rendered if q["slug"] == p["next"])
        pn = "<nav class='pn'>" + (f'<a class="prev" href="{prev["slug"]}.html"><small>Previous</small>{esc(prev["title"])}</a>' if prev else "<span></span>") + (f'<a class="next" href="{nxt["slug"]}.html"><small>Next</small>{esc(nxt["title"])}</a>' if nxt else "<span></span>") + "</nav>"
        page_html = (
            template.replace("{{title}}", esc(p["title"]))
            .replace("{{summary}}", esc(p.get("summary", "")))
            .replace("{{nav}}", "".join(nav))
            .replace("{{toc}}", toc_html(toc))
            .replace("{{content}}", h + pn)
            .replace("{{slug}}", p["slug"])
            .replace("{{edit}}", f"https://github.com/{REPO}/edit/main/site/pages/{p['slug']}.md")
            .replace("{{sha}}", sha)
            .replace("{{url}}", URL + ("" if p["slug"] == "index" else p["slug"] + ".html"))
        )
        if "<a " not in toc_html(toc):
            page_html = re.sub(r'\s*<aside class="toc".*?</aside>', "", page_html, flags=re.S)
        page_html = mark_external(page_html)
        # A new build changes these addresses, so browsers do not keep using an old copy.
        page_html = page_html.replace('assets/site.css"', f'assets/site.css?v={sha}"').replace('assets/site.js"', f'assets/site.js?v={sha}"')
        (out / f"{p['slug']}.html").write_text(page_html, encoding="utf-8")
        heads = [dict(t=t["name"], a=t["id"]) for t in toc]
        for t in toc:
            heads += [dict(t=c["name"], a=c["id"]) for c in t["children"]]
        index.append(dict(slug=p["slug"], title=p["title"], summary=p.get("summary", ""), heads=heads, text=plain(h)[:6000]))
    (out / "assets" / "search-index.json").write_text(json.dumps(index), encoding="utf-8")
    (out / ".nojekyll").write_text("")
    shutil.copy(SITE / "assets" / "favicon.svg", out / "favicon.svg")
    urls = [URL if p["slug"] == "index" else f"{URL}{p['slug']}.html" for p, _, _ in rendered]
    (out / "sitemap.xml").write_text('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' + "".join(f"<url><loc>{u}</loc></url>\n" for u in urls) + "</urlset>\n")
    (out / "robots.txt").write_text(f"User-agent: *\nAllow: /\nSitemap: {URL}sitemap.xml\n")
    nf = (SITE / "template.html").read_text(encoding="utf-8")
    nf = nf.replace("{{title}}", "Page not found").replace("{{summary}}", "That page does not exist.").replace("{{nav}}", "".join(nav)).replace("{{toc}}", "").replace("{{slug}}", "404").replace("{{edit}}", f"https://github.com/{REPO}").replace("{{sha}}", sha).replace("{{url}}", URL)
    nf = re.sub(r'\s*<aside class="toc".*?</aside>', "", nf, flags=re.S)
    nf = nf.replace("{{content}}", '<p>Try the <a href="index.html">home page</a>, the <a href="glossary.html">glossary</a>, or press <kbd>/</kbd> to search.</p>')
    nf = nf.replace('href="assets/', 'href="/autoform/assets/').replace('src="assets/', 'src="/autoform/assets/').replace('href="index.html"', 'href="/autoform/"')
    (out / "404.html").write_text(mark_external(nf), encoding="utf-8")
    print(f"built {len(pages)} pages -> {out}")


if __name__ == "__main__":
    main()
