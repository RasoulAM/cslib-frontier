/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Basic

/-!
# Computable uniform nonzero-scalar sampling in `ZMod n`

This module defines `sampleNonzeroZMod n`, a computable uniform sampler for nonzero residues in
`ZMod n` (`1 ≤ k < n`), built directly from `ProbComp.unifFin (n - 2)` so large moduli never
enumerate `ZMod.fintype`. For `n = 1`, `sampleNonzeroZMod 1` returns `0 : ZMod 1` with
probability `1` (matching `PMF.uniformOfFintype (ZMod 1)`).

## Main definitions

* `Cslib.Probability.sampleNonzeroZMod`: computable uniform nonzero `ZMod n` sampler.

## Main results

* `Cslib.Probability.eval_sampleNonzeroZMod_one`: at `n = 1`, `sampleNonzeroZMod 1` equals
  `PMF.uniformOfFintype (ZMod 1)`.
* `Cslib.Probability.eval_sampleNonzeroZMod_apply`: for `1 < n`, exact `PMF` evaluation (`0` at
  `0`, and `((n - 1 : ℕ) : ℝ≥0∞)⁻¹` on every nonzero scalar).
* `Cslib.Probability.mem_support_sampleNonzeroZMod_iff`: for `1 < n`, the support of
  `sampleNonzeroZMod n` consists of all nonzero elements of `ZMod n`.
-/

public section

namespace Cslib.Probability

open Cslib
open scoped ENNReal

/-- Computable uniform sampler for nonzero scalars in `ZMod n` (`1 ≤ k < n`), built directly from
`ProbComp.unifFin (n - 2)` so large moduli never enumerate `ZMod.fintype`. For `n = 1`, it returns
`0 : ZMod 1` with probability `1`. -/
@[expose] def sampleNonzeroZMod (n : ℕ) : ProbComp (ZMod n) :=
  (fun i : Fin (n - 2 + 1) => ((i.val + 1 : ℕ) : ZMod n)) <$> ProbComp.unifFin (n - 2)

private theorem natCast_succ_ne_zero {n : ℕ} {i : Fin (n - 2 + 1)} (hn : 1 < n) :
    ((i.val + 1 : ℕ) : ZMod n) ≠ 0 := by
  have _ : NeZero n := ⟨by omega⟩
  intro hz
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

/-- At modulus `1`, `sampleNonzeroZMod 1` agrees with `PMF.uniformOfFintype (ZMod 1)` (the unique
point mass on `0 : ZMod 1`). -/
@[simp] theorem eval_sampleNonzeroZMod_one :
    ProbComp.eval (sampleNonzeroZMod 1) = PMF.uniformOfFintype (ZMod 1) := by
  ext k
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  simp only [sampleNonzeroZMod, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply,
    PMF.uniformOfFintype_apply, ZMod.card, Fintype.card_fin, tsum_fintype,
    Subsingleton.elim _ (0 : ZMod 1), ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Nat.reduceSub, Nat.reduceAdd, one_nsmul]

/-- Exact point-mass probability of `sampleNonzeroZMod n` on `ZMod n` (for `1 < n`):
`0` at `0` and `((n - 1 : ℕ) : ℝ≥0∞)⁻¹` on every nonzero scalar. -/
theorem eval_sampleNonzeroZMod_apply {n : ℕ} (hn : 1 < n) (k : ZMod n) :
    ProbComp.eval (sampleNonzeroZMod n) k =
      if k = 0 then 0 else ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have _ : NeZero n := ⟨by omega⟩
  simp only [sampleNonzeroZMod, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply,
    PMF.uniformOfFintype_apply, Fintype.card_fin]
  split_ifs with hk
  · subst hk
    exact tsum_eq_zero_iff.mpr fun i => ite_eq_right_iff.mpr fun h =>
      absurd h.symm (natCast_succ_ne_zero hn)
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero k).mp hk)
    have hklt : k.val < n := ZMod.val_lt k
    let i₀ : Fin (n - 2 + 1) := ⟨k.val - 1, by omega⟩
    rw [tsum_eq_single i₀]
    · have hi₀ : k = ((i₀.val + 1 : ℕ) : ZMod n) := by
        simp only [i₀, Nat.sub_add_cancel hkpos, ZMod.natCast_zmod_val]
      rw [ite_eq_left_iff.mpr (fun h => absurd hi₀ h), show n - 2 + 1 = n - 1 by omega]
    · intro i hi
      refine ite_eq_right_iff.mpr fun heq => absurd (Fin.ext ?_) hi
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega)] at hval
      dsimp only [i₀]
      omega

/-- The support of `sampleNonzeroZMod n` consists of all nonzero elements of `ZMod n`
(for `1 < n`). -/
theorem mem_support_sampleNonzeroZMod_iff {n : ℕ} (hn : 1 < n) (k : ZMod n) :
    k ∈ (ProbComp.eval (sampleNonzeroZMod n)).support ↔ k ≠ 0 := by
  rw [PMF.mem_support_iff, eval_sampleNonzeroZMod_apply hn]
  split_ifs with hk
  · exact ⟨fun h => absurd rfl h, fun h => absurd hk h⟩
  · exact ⟨fun _ => hk, fun _ => ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)⟩

end Cslib.Probability
