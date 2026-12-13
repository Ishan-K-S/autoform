import Autoform.Lang.Imp.Syntax
import Autoform.Lang.Imp.Semantics
import Autoform.Lang.PCode.Semantics
import Autoform.Lang.PCode.Properties
import Autoform.Harness.Audit
import Autoform.Lang.Core.Syntax
import Autoform.Lang.Core.Semantics
import Autoform.Lang.Core.Observation
import Autoform.Lang.Core.ExcSafe
import Autoform.Ledger
import Autoform.Harness.Conformance
import Autoform.Tactics.Portfolio
import Autoform.Refine
import Autoform.Overflow
import Autoform.FuelMono
import Autoform.CallingConvention

-- The synthesised specification modules. These were NOT in the build until this merge,
-- and the omission was not cosmetic: `lake build` was green, `audit_all.py` printed PASS,
-- and CI counted `theorem` lines with grep -- while `Autoform/SpecsGen/Cachetools.lean`,
-- the home of the repository's 79 headline theorems, had not elaborated since
-- `Autoform/SpecsGen/Basis.lean` changed shape under it. A proof nobody runs is a
-- claim, not a proof; grep is not an oracle. Importing them here puts every theorem in
-- them through the kernel on every build, and through `leanchecker` in the audit.
import Autoform.SpecsGen.Basis
-- Structural `DecidableEq` for Core values, used by the NL autoformalizer's generated
-- `Autoform/NL/NL<Module>.lean` entry points (those are per-run and not imported here).
import Autoform.NL.Basis

-- ---------------------------------------------------------------------------
-- Shared corpus specifications imported below participate in this replay graph.
--
-- Until today each `Autoform/Generated/<M>.lean` declared `namespace Autoform.Generated`
-- and defined `program` inside it, so importing two generated corpora failed outright:
-- "environment already contains 'Autoform.Generated.program'". At most one corpus could
-- be in any single import graph, and `Autoform.Overflow` (above) took the slot with
-- `Generated.CMath`. That is why `Autoform/BuiltinBase.lean`, `Autoform/Contracts.lean`,
-- `Autoform/Specs/CachetoolsSpec.lean`, `Autoform/SpecsGen/Cachetools.lean` and
-- `Autoform/Specs/V8Spec.lean` sat outside this file, gated by a separate CI step -- and
-- therefore outside `leanchecker --fresh`, which replays only what is reachable from
-- `Autoform`.
--
-- `cartographer/render_lean.py` now emits `namespace Autoform.Generated.<Module>`, so the
-- programs are `Autoform.Generated.Cachetools.program`, `Autoform.Generated.V8Base.program`
-- and so on, and any number of corpora coexist. The consequence below is the one this
-- change existed for: theorems about cachetools (Python) and theorems about V8 (C++) are
-- in ONE build, kernel-checked together, replayed together by `leanchecker --fresh`.
import Autoform.BuiltinBase
import Autoform.Contracts
-- Hand-written, split by hand on 2026-10-10 into `Autoform/Specs/CachetoolsSpec/Base.lean`
-- + `Part1..6.lean` (theorems moved verbatim, same namespace) after measuring every
-- theorem alone: the single file held 13.6 GB; two constructor theorems hold ~11 GB each
-- in parts of their own and every other part is under 2.2 GB (figures in ci.yml).
import Autoform.Specs.CachetoolsSpec
-- Split by `scripts/synth_specs.py --split-gb` (2026-10-10): an umbrella over
-- `Autoform/SpecsGen/Cachetools/Base.lean` + `Part1..9.lean`, the same shape as V8Base
-- below, so that no part but one holds more than 2.3 GB (the single-file module held
-- 13.0 GB). The umbrella's header names the one theorem no split bounds.
import Autoform.SpecsGen.Cachetools
import Autoform.Specs.V8Spec
import Autoform.SpecsGen.V8BaseSample
import Autoform.SpecsGen.LinuxLib
import Autoform.SpecsGen.LinuxLibSample
import Autoform.Specs.CppCastSpec
-- The first non-Python corpus at scale: commons-lang3 3.17.0 (Java, 9 files of
-- `org.apache.commons.lang3`, 488 functions), observation theorems from the JVM oracle.
import Autoform.SpecsGen.CommonsLang3

-- V8 `src/base` laws: 73 modules, with the shared context and all 73 domains in
-- `V8Base.Base`. One Lean process retains every `rfl` term it elaborates, and each of
-- these evaluates the interpreter over a domain against a 1,920-function program; 63 in
-- one module reached 15.3 GB after 76 minutes without finishing, and every part was also
-- re-proving `C_tfFree`, an `rfl` over all 1,920 bodies. Split plus a shared base builds
-- 73/73 in about ten minutes.
import Autoform.SpecsGen.V8Base
import Autoform.Specs.DoWhileSpec
import Autoform.Specs.CharLiteralSpec
import Autoform.Specs.VariadicSpec

-- The split V8Base specification modules are imported above and participate in
-- both the build and fresh replay. Generated.SC and the experimental V8Exp/V8Exp2
-- specification modules remain outside this graph; audit them explicitly before
-- treating their statements as replayed evidence. See docs/integrity.md.
