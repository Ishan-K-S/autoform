---
title: Results
group: start
order: 3
summary: What autoform has been measured on, what it found, and what it could not compare.
---
These are the project's own recorded measurements, taken from the README's "Fidelity, measured" and "Findings" sections.
The corpora were re-landed on the current exporter on 2026-10-09, against four real Python libraries. Where a figure is read from a run artifact, `scripts/check_docs.py` fails if the README disagrees with it; rows that no check binds are marked unbound in the README. The build checks that every figure here still
appears in the README.

<div class="callout warn"><b>Read these as measurements, not as a guarantee.</b> “Agree” means the Lean model and the real
runtime gave the same answer on an input the project's own tests exercised. It says nothing about inputs the tests never
reached. Autoform does not claim whole-program correctness.</div>

## Four libraries

{{gen corpora}}

No divergence was found between the model and the real runtime on any of the four. Where the oracle could not compare a
call, it says why: on cachetools, 133 of 227 cases are `INCONCLUSIVE`, each with a named reason, and they are never counted
as agreement.

{{fig 4}}

## Specifications that constrain something

A theorem that still holds after you break the code proves nothing. The mutation gate checks that. On cachetools it killed
**104 of 109 theorem-mutant checks (95.4%)** across 60 mutants, with none invalid and none inconclusive. Every survivor is
listed in `mutation.json`.

## Scale

Peak memory used to grow with the size of the generated module. With sharded rendering, Django's `django/` package
(10,658 functions after lowering) builds in **244 s at 3.3 GB** peak, against **459 s at 16.7 GB** as a single module. The
sharded program is proved equal to the unsharded one by `rfl`. The commands are in {{doc scale.md scale.md}}, which also
records where the pipeline breaks next.

## What it found

Each of these was found by an independent check, not designed in.

<div class="finds">
<div><b>Python and C disagree about <code>fmod(6, -9)</code></b><p>The first differential run showed CPython returning −3 and the Lean model 6. Python floors, C truncates. The semantics became parameterised by dialect.</p></div>
<div><b>A stale build artifact made the oracle lie</b><p>It produced ten fictitious divergences from a previous semantics. Oracles now fingerprint the artifacts they read and re-run if they moved.</p></div>
<div><b>A metric that fell when a wrong answer was corrected would have measured the wrong thing</b><p>A <code>@property</code> read silently computed <code>unit</code>. It now becomes a hole, which <em>raised</em> the hole count by 18.</p></div>
<div><b>The mutation gate's “100%” was an artifact of the gate</b><p>A diagnostic pattern never matched the toolchain, so every kill came from a coarse fallback. Attribution is now per theorem and the fallback is gone.</p></div>
<div><b>41% of the FVSpec benchmark is vacuous under static screening</b><p>3,833 of 9,352 problems, mostly determinism tests that purity turns into <code>rfl</code>, so they say nothing.</p></div>
<div><b>One theorem held 63 GB of memory</b><p>A click spec module sat in swap for 90 minutes; 47 of its 59 theorems prove alone in seconds. Candidates are now probed alone, under a budget.</p></div>
</div>

The full account is in `STRATEGY.md` and the README's findings list.

## What it has not shown

- Correctness of any whole program.
- Behaviour on inputs the project's own tests never exercised.
- Anything about code outside the translated subset: a construct it cannot model becomes a named hole, and the share of functions with no hole is in the table above (for example 5 of 209 functions in cachetools have one).

The things not yet built are listed in the README under “Not yet built”. See also the <a href="trust.html">trust model</a>.
