/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games.PolyRounds
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Arthur-Merlin Concrete Boundary Witnesses

Consolidated boundary witnesses for `MAEXP` padding validation and empty-domain encoding.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf

open Cslib.Complexity Cslib.Circuits.Boolean _root_.Turing.MultiTapeTM

/-- Encoding boundary witness: on `Empty`, every problem is in `PPolyOn`, so `MAEXP enc ⊆ PPolyOn
enc` holds trivially. -/
example :
    let encEmpty : Empty ↪ List Bool := ⟨Empty.elim, fun a => a.elim⟩
    MAEXP encEmpty ⊆ PPolyOn encEmpty := fun _ _ =>
  ⟨0, PPoly.zero_mem, fun a => a.elim⟩

end CslibFrontierTests.Computability.Complexity.Classes.ArthurMerlin.BuhrmanFortnowThierauf

namespace Cslib.Tests.ArthurMerlinExp

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Concrete positive padding witness: `expPadWord 2 [true, false]` has length `21`,
decodes back to `([true, false], 16)`, and passes `isValidExpPad 2`. -/
example :
    (ArthurMerlin.expPadWord 2 [true, false]).length = 21 ∧
    ArthurMerlin.expPadDec.decode (ArthurMerlin.expPadWord 2 [true, false]) = ([true, false], 16) ∧
    ArthurMerlin.isValidExpPad 2 (ArthurMerlin.expPadWord 2 [true, false]) = true := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using ArthurMerlin.length_expPadWord 2 [true, false]
  · simpa using ArthurMerlin.expPadDec_expPadWord 2 [true, false]
  · exact (ArthurMerlin.isValidExpPad_eq_true_iff 2 _).mpr ⟨[true, false], rfl⟩

/-- Concrete negative boundary witness: `[]` is not a valid `expPadWord 1` word. -/
example : ArthurMerlin.isValidExpPad 1 [] = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨x, hx⟩ := (ArthurMerlin.isValidExpPad_eq_true_iff 1 []).mp h
  have hlen := ArthurMerlin.length_expPadWord 1 x
  rw [← hx, List.length_nil] at hlen
  have := Nat.one_le_two_pow (n := x.length ^ 1)
  omega

/-- Positive witness for `MATIME`: `MA` coincides with `⋃ k, MATIME (· ^ k)`. -/
example : MA encBits = ⋃ k, MATIME encBits (· ^ k) := by
  ext A
  simp only [Set.mem_iUnion, mem_MA_iff_exists_mem_MATIME]

/-- Sublinear-floor boundary witness for `MATIME`: under the threshold-length verifier convention,
`MATIME` at `t = 0` already contains `DTIME _ id`, including the non-trivial first-bit language
`{x : List Bool | x.headD false = true}` under `encList encBool`. -/
example :
    DTIME (encList encBool) id ⊆ MATIME (encList encBool) (fun _ => 0) ∧
    {x : List Bool | x.headD false = true} ∈ MATIME (encList encBool) (fun _ => 0) :=
  ⟨DTIME_id_subset_MATIME_zero, DTIME_id_subset_MATIME_zero
    (setOf_mem_DTIME_of_computableInO (ComputableInOWithOutput.headD' (enc := encBool) false)
      fun _ => le_rfl)⟩

/-- Positive witness for `AMPolyRounds`: on unary polynomial-time round counts, `AMPolyRounds` is
monotone and contains `P` (in particular `∅ ∈ AMPolyRounds encBits id`). -/
example :
    P encBits ⊆ AMPolyRounds encBits id ∧
    (∅ : Set (List Bool)) ∈ AMPolyRounds encBits id := by
  have hsub : P encBits ⊆ AMPolyRounds encBits id := by
    rw [← AMk_zero, AMk_eq_AMPolyRounds]
    exact AMPolyRounds_mono (fun _ => Nat.zero_le _) ComputableInPolyTime.id'
  exact ⟨hsub, hsub empty_mem_P⟩

/-- Superpolynomial collapse witness for `AMPolyRounds`: under exact-pattern semantics,
`AMPolyRounds encBits (fun n => 2 ^ n) = ∅`. -/
example : AMPolyRounds encBits (fun n => 2 ^ n) = ∅ := by
  refine AMPolyRounds_eq_empty_of_not_computableInPolyTime fun h => ?_
  obtain ⟨c, d, hcd⟩ := h.polyBounded_length.exists_le
  have hpb : PolynomiallyBounded (fun n : ℕ => c * (n + 1) ^ d) := by fun_prop
  obtain ⟨n, hn⟩ := hpb.eventually_lt_two_pow.exists
  have hle := hcd n
  simp only [encUnary_apply, List.length_replicate] at hle
  omega

/-- Bounded non-poly-time collapse witness for `AMPolyRounds`: there exists `k : ℕ → ℕ` with
`1 ≤ k n ≤ 2` everywhere such that `AMPolyRounds encBits k = ∅`. -/
example : ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n ∧ k n ≤ 2) ∧ AMPolyRounds encBits k = ∅ := by
  classical
  obtain ⟨e, he⟩ := (countable_P encUnary).exists_eq_range ⟨∅, empty_mem_P⟩
  let S : Set ℕ := {n | n ∉ e n}
  have hS : S ∉ P encUnary := fun h => by
    obtain ⟨n, hn⟩ := he ▸ h
    have hmem := congrFun (congrArg Membership.mem hn) n
    simp only [S, Set.mem_ofPred_eq] at hmem
    tauto
  let k : ℕ → ℕ := fun n => if n ∈ S then 2 else 1
  refine ⟨k, ?_, AMPolyRounds_eq_empty_of_not_computableInPolyTime fun hk => hS ?_⟩
  · intro n
    dsimp only [k]
    split_ifs <;> omega
  · refine ⟨fun n => decide (k n = 2),
      ComputableInPolyTime.decide_eq' hk (ComputableInPolyTime.const 2), fun n => ?_⟩
    simp only [k, decide_eq_true_eq]
    split_ifs with hn <;> simp [hn]

end Cslib.Tests.ArthurMerlinExp
