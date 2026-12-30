/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BinaryKL

/-!
# Balancing the two exponents in the erasure-channel converse

For a rate above the capacity of the q-ary erasure channel, a threshold
strictly between the rate deficit and the erasure probability equalizes the
two exponents in the finite converse. We use binary relative entropy in nats
and divide by the logarithm of the alphabet size for the threshold equation.
-/

public section

namespace Cslib.Code

open Real Set
open Cslib.Probability (binaryKL binaryKL_complement binaryKL_self continuous_binaryKL_left
  hasDerivAt_binaryKL_left two_mul_sq_le_binaryKL)

/-- At rate `R` strictly below erasure capacity `1-p`, there is a unique
threshold in `(p,1-R)` which balances the two exponents in Roth's q-ary
erasure-channel achievability bound [Roth2006], Problem 4.33(3), p. 136. -/
theorem existsUnique_erasureAchievability_threshold {q p R : ℝ}
    (hq : 1 < q) (hp : p ∈ Ioo (0 : ℝ) 1) (hR : R ∈ Ico 0 (1 - p)) :
    ∃! θ, θ ∈ Ioo p (1 - R) ∧ θ + binaryKL θ p / log q = 1 - R := by
  let b := 1 - R
  let f (t : ℝ) := t + binaryKL t p / log q
  have hb : b ≤ 1 := sub_le_self _ hR.1
  have hpb : p < b := by dsimp [b]; linarith [hR.2]
  have hlq : 0 < log q := log_pos hq
  have hcont : Continuous f := continuous_id.add ((continuous_binaryKL_left p).div_const _)
  have hmono : StrictMonoOn f (Icc p b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc p b) hcont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    have ht0 : 0 < t := hp.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans_le hb
    have htLog : 0 ≤ log (t / p) := log_nonneg ((one_le_div hp.1).2 ht.1.le)
    have hpLog : log ((1 - t) / (1 - p)) ≤ 0 := log_nonpos
      (div_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hp.2.le))
      ((div_le_one (sub_pos.mpr hp.2)).2 (sub_le_sub_left ht.1.le _))
    have hd : HasDerivAt f (1 + (log (t / p) - log ((1 - t) / (1 - p))) / log q) t :=
      (hasDerivAt_id t).add ((hasDerivAt_binaryKL_left ht0 ht1 hp.1 hp.2).div_const _)
    rw [hd.deriv]
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sub_nonneg.mpr (hpLog.trans htLog))
      hlq.le)
  have hK : 0 < binaryKL b p :=
    (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hpb.ne'))).trans_le
      (two_mul_sq_le_binaryKL ⟨hp.1.le.trans hpb.le, hb⟩ hp.1 hp.2)
  have hfp : f p = p := by simp [f]
  have hfb : b < f b := lt_add_of_pos_right _ (div_pos hK hlq)
  obtain ⟨θ, hθ, hθf⟩ := intermediate_value_Icc hpb.le hcont.continuousOn
    (a := p) (b := b) (show b ∈ Icc (f p) (f b) from ⟨hfp.symm ▸ hpb.le, hfb.le⟩)
  have hθ' : θ ∈ Ioo p b :=
    ⟨lt_of_le_of_ne hθ.1 (fun h => hpb.ne (hfp.symm.trans (by simpa only [← h] using hθf))),
      lt_of_le_of_ne hθ.2 (fun h => hfb.ne (by simpa only [h] using hθf.symm))⟩
  refine ⟨θ, ⟨hθ', hθf⟩, fun t ht => ?_⟩
  exact hmono.injOn ⟨ht.1.1.le, ht.1.2.le⟩ hθ (ht.2.trans hθf.symm)

/-- At rate `R` strictly above erasure capacity `1-p`, there is a unique
threshold in `(1-R,p)` which balances the two exponents in Roth's q-ary
erasure converse [Roth2006], Problem 4.32(5), p. 135. -/
theorem existsUnique_erasureConverse_threshold {q p R : ℝ}
    (hq : 1 < q) (hp : p ∈ Ioo (0 : ℝ) 1) (hR : R ∈ Ioc (1 - p) 1) :
    ∃! θ, θ ∈ Ioo (1 - R) p ∧ θ - binaryKL θ p / log q = 1 - R := by
  have hp' : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self _ hp.1⟩
  have hR' : 1 - R ∈ Ico 0 (1 - (1 - p)) := ⟨by linarith [hR.2], by linarith [hR.1]⟩
  obtain ⟨u, hu, huniq⟩ := existsUnique_erasureAchievability_threshold hq hp' hR'
  rw [sub_sub_cancel] at hu
  have hdu : binaryKL u (1 - p) = binaryKL (1 - u) p := by
    rw [← binaryKL_complement (1 - u), sub_sub_cancel]
  refine ⟨1 - u, ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩, ?_⟩, ?_⟩
  · rw [← hdu]
    linarith only [hu.2]
  · intro θ hθ
    have hcomp : 1 - θ = u := huniq (1 - θ)
      ⟨⟨by linarith [hθ.1.2], by linarith [hθ.1.1]⟩, by
        rw [binaryKL_complement]
        linarith only [hθ.2]⟩
    linarith

/-- At the balancing threshold the product of the two factors in the finite
erasure converse strictly exceeds the simplified exponential bound in
[Roth2006], Problem 4.32(5). Exponential arguments are given in nats. -/
theorem erasureConverse_exponential_bound_at_threshold
    {q p R θ ε : ℝ} (hq : 1 < q) (n : ℕ)
    (hθ : θ - binaryKL θ p / log q = 1 - R)
    (hε : (1 - exp (((n : ℝ) * (1 - θ - R)) * log q)) *
      (1 - exp (-(n : ℝ) * binaryKL θ p)) ≤ ε) :
    1 - 2 * exp (-(n : ℝ) * binaryKL θ p) < ε := by
  have hlog : log q ≠ 0 := (log_pos hq).ne'
  have hEq : (1 - θ - R) * log q = -binaryKL θ p := by
    have h : 1 - θ - R = -binaryKL θ p / log q := by
      rw [neg_div]
      linarith
    rw [h, div_mul_cancel₀ _ hlog]
  simp only [mul_assoc, hEq, mul_neg, neg_mul] at hε ⊢
  nlinarith [sq_pos_of_pos (exp_pos (-((n : ℝ) * binaryKL θ p)))]

end Cslib.Code
