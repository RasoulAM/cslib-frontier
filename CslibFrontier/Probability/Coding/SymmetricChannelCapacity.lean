/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.AdditiveChannel
public import CslibFrontier.Probability.Coding.SymmetricChannel
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy

/-!
# Symmetric channel postprocessing and information capacity

Exercises 6.2 and 6.6 of [GuruswamiRudraSudan2025]. We correct the printed threshold
`p′ > 1 − 1/2` on p. 129 to `p′ > 1 − 1/q` following §6.2 (p. 117). Replace the observed
symbol by a uniformly chosen different symbol. This reduces the crossover to the usual
range. The information capacity calculation itself works throughout the unit interval.
-/

public section

namespace Cslib.Code

open Finset Real Probability

variable {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F] [Nontrivial F] {p : ℝ}

/-- The information capacity in bits, including the high-noise regime. Divide by `logb 2 q`
to measure the rate in alphabet symbols. -/
theorem infoCapacity_qarySymmetric (hp : p ∈ Set.Icc 0 1) :
    PMF.infoCapacity (qarySymmetric (F := F) hp) =
      logb 2 (Fintype.card F) - qaryEntropy (Fintype.card F) p / log 2 := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := F))
  have h : (q - 1) * negMulLog (p / (q - 1)) = p * log (q - 1) + negMulLog p := by
    rcases hp.1.eq_or_lt with hz | hpos
    · simp [← hz]
    rw [negMulLog, negMulLog, log_div hpos.ne' (sub_pos.mpr hq).ne']
    have := (sub_pos.mpr hq).ne'
    field_simp
    ring
  have hadd : qarySymmetric (F := F) hp = PMF.additiveChannel (qaryNoise hp) := by
    funext x
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [qarySymmetric_apply_toReal, PMF.additiveChannel]
    change _ = ((qaryNoise hp).map (Equiv.addLeft x) y).toReal
    rw [PMF.map_equiv_apply, qaryNoise_apply_toReal]
    simp only [ne_eq, ite_not, Equiv.symm_apply_eq, Equiv.coe_addLeft, add_zero]
  rw [hadd]
  rw [PMF.infoCapacity_additiveChannel, PMF.entropy_eq_sum, qaryEntropy_eq _ hp.1 hp.2,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [qaryNoise_apply_toReal, apply_ite negMulLog, sum_ite, not_ne_iff, filter_eq',
    ite_eq_left (mem_univ _), card_singleton, one_mul, sum_const, nsmul_eq_mul, filter_ne',
    card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (Fintype.card_pos), Nat.cast_one]
  unfold q at h
  rw [h]
  ring

private theorem bind_change_symbol (hp : p ∈ Set.Icc 0 1)
    (hr : 1 - p / (Fintype.card F - 1 : ℝ) ∈ Set.Icc 0 1) (x : F) :
    (qarySymmetric hp x).bind (qarySymmetric (p := 1) (by simp)) =
      qarySymmetric hr x := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [PMF.bind_apply_toReal]
  let μ := qarySymmetric hp x
  have hs : ∑ z ∈ univ.erase y, (μ z).toReal = 1 - (μ y).toReal :=
    eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ y)).trans (PMF.sum_toReal μ))
  rw [← sum_erase_add _ _ (mem_univ y)]
  have he : ∀ z ∈ univ.erase y, (qarySymmetric (p := 1) (by simp) z y).toReal =
      1 / (Fintype.card F - 1 : ℝ) := fun z hz => by
    rw [qarySymmetric_apply_toReal, ite_eq_right (ne_of_mem_erase hz).symm]
  rw [sum_congr rfl (fun z hz => congrArg ((μ z).toReal * ·) (he z hz)),
    ← sum_mul, hs]
  unfold μ
  simp only [qarySymmetric_apply_toReal, ↓reduceIte, sub_self, mul_zero, add_zero]
  split <;> ring

/-- Exercise 6.2 with the corrected threshold `1 − 1/q`. The block crossover falls strictly
below uniform exactly when the input crossover is strictly above uniform. Each coordinate
undergoes independent uniform replacement by a different symbol. This is a
distributional reduction. -/
theorem exists_qarySymmetric_postprocess (hp : p ∈ Set.Icc 0 1) :
    let q : ℝ := Fintype.card F
    let r := 1 - p / (q - 1)
    (r < 1 - 1 / q ↔ 1 - 1 / q < p) ∧ ∃ hr : r ∈ Set.Icc 0 1,
      ∀ (n : ℕ) (x : Fin n → F),
        (PMF.pi (qarySymmetric hp ∘ x)).bind
          (fun y => PMF.pi (qarySymmetric (p := 1) (by simp) ∘ y)) =
            PMF.pi (qarySymmetric hr ∘ x) := by
  intro q r
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have hq' : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have h0 : 0 ≤ 1 - p / (q - 1) := sub_nonneg.mpr ((div_le_one hq').mpr (by linarith [hp.2]))
  refine ⟨?_, ⟨h0, sub_le_self _ (div_nonneg hp.1 hq'.le)⟩, fun n x => ?_⟩
  · unfold r
    rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hq0 hq', sub_lt_comm, lt_div_iff₀ hq0]
    constructor <;> intro h <;> linarith
  exact (PMF.pi_bind (qarySymmetric hp ∘ x)
    (fun _ => qarySymmetric (p := 1) (by simp))).symm.trans
      (congrArg PMF.pi (funext fun i => bind_change_symbol hp _ (x i)))

end Cslib.Code
