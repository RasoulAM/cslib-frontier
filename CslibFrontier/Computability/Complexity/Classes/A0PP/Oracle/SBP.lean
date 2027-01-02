/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.A0PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Complexity.Classes.A0PP.Threshold
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Products

/-!
# Fixed-target oracle SBP is contained in oracle A₀PP

The relativized count can keep querying the same arbitrary language oracle. Only the threshold
is postprocessed in ordinary polynomial time, then used without queries in the target model.

## Main results

* `Cslib.Complexity.SBPWithFixedTarget_subset_A0PPWithOracle`: oracle SBP with an ordinary
  threshold embeds into oracle A₀PP.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- The oracle-verifier version of `SBP_subset_A0PP`. Double the oracle count `f` and use the
signed threshold `2 * k - 1`. If `k = 0` on an input, that input must be a member, and the
new threshold there is `-1`. No assumption is made on how to decide membership in `A`. -/
theorem SBPWithFixedTarget_subset_A0PPWithOracle (A : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) : SBPWithFixedTarget A enc ⊆ A0PPWithOracle A enc := by
  rintro L ⟨f, hf, k, hk, hL⟩
  have hT : ComputableInPolyTime (fun a => 2 * (k a : ℤ) - 1) enc encIntBin := by fun_prop
  refine ⟨_, SharpPWithOracle.natCast_mem_GapPWithOracle (SharpPWithOracle.add_mem hf hf), _,
    hT.computableInPolyTimeWithOracle A, fun a => ?_⟩
  simpa only [Pi.add_apply] using sbp_to_a0pp_bounds (hL a)

-- Query the input itself: f is 3 on members (f = k) and 1 on nonmembers (2 * f = k - 1).
private example (A : Set (List Bool)) : A ∈ A0PPWithOracle A encBits := by
  classical
  have hf := indicator_mem_SharpPWithOracle_self A
  refine SBPWithFixedTarget_subset_A0PPWithOracle A encBits
    ⟨_, SharpPWithOracle.add_mem (SharpPWithOracle.add_mem hf hf) SharpPWithOracle.one_mem,
      fun _ => 3, by fun_prop, fun x => ?_⟩
  by_cases hx : x ∈ A <;> simp [hx, Pi.add_apply]

-- At k = 0 even a zero count passes, since the signed cutoff is negative.
private example (A : Set (List Bool)) : (Set.univ : Set (List Bool)) ∈ A0PPWithOracle A encBits :=
  SBPWithFixedTarget_subset_A0PPWithOracle A encBits
    ⟨0, SharpPWithOracle.zero_mem, fun _ => 0, by fun_prop, by simp⟩

end Cslib.Complexity
