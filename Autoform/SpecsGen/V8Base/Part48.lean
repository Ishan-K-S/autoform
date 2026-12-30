import Autoform.SpecsGen.Basis
import Autoform.Harness.Audit
import Autoform.Generated.V8Base
import Autoform.SpecsGen.V8Base.Base

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Autoform.Core Autoform.Refine Autoform.SpecsGen
open Autoform.SpecsGen.V8Base.Base
open Autoform.Generated.V8Base

namespace Autoform.SpecsGen.V8Base.Part48

def ob_involutive_v8_base_internal_MakeStrictNum_StrictNumeric_T : Prop :=
  ∀ fuel, FUEL ≤ fuel → ((dom_involutive_v8_base_internal_MakeStrictNum_StrictNumeric_T).all (lawInvolutive C fuel f_v8_base_internal_MakeStrictNum_StrictNumeric_T_)) = true


-- Holds at `FUEL` by kernel computation. The forall-fuel transport is recorded as
-- ob_heappure_v8_base_internal_RangeCheck___init rather than proved; see the module header for the measured cost.
theorem heappure_v8_base_internal_RangeCheck___init_at_FUEL : ((dom_heappure_v8_base_internal_RangeCheck___init).all (lawHeapPreserved C FUEL f_v8_base_internal_RangeCheck___init__)) = true := by decide +kernel

-- Transported to every fuel budget at or above FUEL.
theorem heappure_v8_base_internal_RangeCheck___init : ∀ fuel, FUEL ≤ fuel → ((dom_heappure_v8_base_internal_RangeCheck___init).all (lawHeapPreserved C fuel f_v8_base_internal_RangeCheck___init__)) = true := by
  intro fuel hf
  exact all_transfer dom_heappure_v8_base_internal_RangeCheck___init (gRun C FUEL f_v8_base_internal_RangeCheck___init__) (lawHeapPreserved C FUEL f_v8_base_internal_RangeCheck___init__) (lawHeapPreserved C fuel f_v8_base_internal_RangeCheck___init__)
    (fun c hgc hlc =>
      lawHeapPreserved_fuel_mono (hctx := C_tfFree) (hfn := (by rfl : tfFreeS f_v8_base_internal_RangeCheck___init__.body = true))
        (hk := hf) (hg := hgc) (h := hlc))
    (by rfl) (by decide +kernel)


def ob_heappure_v8_base_internal_RangeCheck___init : Prop :=
  ∀ fuel, FUEL ≤ fuel → ((dom_heappure_v8_base_internal_RangeCheck___init).all (lawHeapPreserved C fuel f_v8_base_internal_RangeCheck___init__)) = true


-- REFUTED by computation: `lawIdempotent` does not hold for `f_v8_base_internal_RangeCheck___init__` over its own
-- domain at `FUEL`. The generator emitted a law its refutation pass should have
-- killed before emission; that is a defect in scripts/synth_specs.py.

end Autoform.SpecsGen.V8Base.Part48
