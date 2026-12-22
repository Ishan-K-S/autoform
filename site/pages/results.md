---
title: Results
group: start
order: 3
next: trust
summary: What autoform has been measured on, what it found, and what it could not compare.
---
This page lists the project's own measurements, from the "Fidelity, measured" and "Findings" sections of the
README. The four corpora are Python libraries, last exported with the current exporter on 2026-10-09. When a figure
comes from a run artifact, `scripts/check_docs.py` fails if the README disagrees with it; the README marks the rows
that no check covers. The site build fails if a figure on this page no longer appears in the README.

<div class="callout warn"><b>These are measurements, not a guarantee.</b> “Agree” means the Lean model and the real
runtime returned the same result on an input that the project's own tests used. Inputs the tests never used are not
covered, and Autoform does not claim that a whole program is correct.</div>

## Four libraries

{{gen corpora}}

On all four, the model and the real runtime never disagreed. When the oracle cannot compare a call, it records the
reason: on cachetools, 133 of 227 cases are `INCONCLUSIVE`, each with a named reason, and none of them is counted as
agreement.

{{fig 4}}

## Mutation testing of the theorems

If a theorem still holds after the code is deliberately broken, it does not say anything about that code. The
mutation gate tests for this. On cachetools it killed **104 of 109 theorem-mutant checks (95.4%)** across 60 mutants,
with none invalid and none inconclusive. Each surviving mutant is listed in `mutation.json`.

## Scale

Peak memory used to grow with the size of the generated module. When the model is split into several modules,
Django's `django/` package (10,658 functions after lowering) builds in **244 s at 3.3 GB** peak, compared with
**459 s at 16.7 GB** as a single module. A proof by `rfl` shows that the split program equals the single one. The
commands are in {{doc scale.md scale.md}}, which also records the next known limits.

## Bugs found

Each of these problems was found by one of the project's own checks.

<div class="finds">
<div><b>Python and C disagree about <code>fmod(6, -9)</code></b><p>In the first differential run, CPython returned −3 and the Lean model returned 6. Python rounds the quotient down and C rounds it toward zero, so the semantics now take the dialect as a parameter.</p></div>
<div><b>A stale build artifact gave wrong oracle results</b><p>It reported ten divergences that came from an older version of the semantics. The oracles now record a hash of each artifact they read, and run again if one changes.</p></div>
<div><b>Fixing a wrong result raised the hole count</b><p>Reading a <code>@property</code> returned <code>unit</code> without any warning. It is now a hole, which increased the hole count by 18.</p></div>
<div><b>The mutation gate's 100% score was wrong</b><p>A pattern for reading Lean's error messages never matched, so every kill came from a fallback check. Kills are now attributed per theorem, and the fallback has been removed.</p></div>
<div><b>41% of the FVSpec benchmark is vacuous</b><p>Static screening flags 3,833 of its 9,352 problems. Most are determinism tests, which reduce to <code>rfl</code> for a pure function and so prove nothing.</p></div>
<div><b>One theorem used 63 GB of memory</b><p>A spec module for click ran in swap for 90 minutes, although 47 of its 59 theorems prove in seconds on their own. Each candidate theorem is now tried alone, under a resource budget.</p></div>
</div>

Details are in {{file STRATEGY.md}} and in the README's list of findings.

## Limits

Autoform has not shown:

- That any whole program is correct.
- How the code behaves on inputs the project's own tests never used.
- Anything about code it could not translate. Such code becomes a named hole, and the table above gives the share of functions without one (in cachetools, 5 of 209 functions have a hole).

Planned work is listed in the README under “Not yet built”. See also the <a href="trust.html">trust model</a>.
