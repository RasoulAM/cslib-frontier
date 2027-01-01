/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.SymmetricChannel
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic error exponent for linear codes

Exercises 6.3 and 6.4 of [GuruswamiRudraSudan2025], generalized from binary to finite fields.
At the comparison crossover, the exponent in nats is a binary relative entropy. Pinsker's
inequality then bounds it below by a constant times the squared rate gap.
-/

public section

namespace Cslib.Code

open Real Probability Set

/-- Below the uniform crossover the coefficient is independent of the block length and rate. -/
theorem exists_pos_sq_le_qaryInnerExponent {q : ℕ} (hq : 2 ≤ q) {p : ℝ}
    (hp : p ∈ Ico 0 (1 - 1 / q : ℝ)) :
    ∃ c > 0, ∀ r ∈ Ico 0 (1 - qaryEntropy q p / log q),
      c * (1 - qaryEntropy q p / log q - r) ^ 2 ≤ qaryInnerExponent q p r := by
  rcases hp.1.eq_or_lt with hz | hp0
  · subst p
    refine ⟨1, one_pos, fun r hr => ?_⟩
    simp only [qaryEntropy_zero, zero_div, sub_zero, qaryInnerExponent, ↓reduceIte] at hr ⊢
    nlinarith [hr.1, hr.2]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog := log_pos hq1
  let L := log (q - 1 : ℝ) + log (1 - p) - log p
  obtain ⟨hL, ht⟩ := qaryInnerExponent_slope hq (p := p) ⟨hp0, hp.2⟩
  change 0 < L at hL
  change _ = p * L - _ at ht
  refine ⟨2 * log q / L ^ 2, by positivity, fun r hr => ?_⟩
  obtain ⟨_, θ, hθ, he, hex⟩ := qaryInnerExponent_spec hq ⟨hp0, hp.2⟩ hr
  change θ * L = _ at he
  have hθ0 := hp0.trans hθ.1
  have hθ1 : θ < 1 := hθ.2.trans (sub_lt_self _ (by positivity))
  have hgap : 1 - qaryEntropy q p / log q - r = (θ - p) * L / log q := by
    rw [ht, sub_mul, he]
    field_simp
    ring
  have hk := two_mul_sq_le_binaryKL (q := θ) ⟨hθ0.le, hθ1.le⟩ hp0 (hθ.1.trans hθ1)
  rw [binaryKL_eq_neg_binEntropy_sub hp0 (hθ.1.trans hθ1)] at hk
  rw [hgap, hex, qaryEntropy_eq q hθ0.le hθ1.le]
  calc
    _ = 2 * (θ - p) ^ 2 / log q := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ hlog, sub_mul, sub_mul, div_mul_cancel₀ _ hlog.ne']
      unfold L at he
      linarith

/-- For any positive rate gap, including arbitrarily small ones, one injective linear encoder
works simultaneously for every message and every choice of nearest-decoder tie breaking.
Take `F = ZMod 2` for Exercises 6.3 and 6.4. -/
theorem exists_linear_qarySymmetric_error_le_quadratic (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {p : ℝ} (hp : p ∈ Icc 0 1) (hp' : p < 1 - 1 / (Fintype.card F : ℝ)) :
    let q := Fintype.card F
    ∃ c > 0, ∀ ε > 0, ∀ n k : ℕ, (k : ℝ) ≤ (1 - qaryEntropy q p / log q - ε) * n →
      ∃ E : (Fin k → F) →ₗ[F] (Fin n → F), Function.Injective E ∧
        ∀ D, BitString.IsNearestDecoder E D → ∀ m,
          memorylessError (qarySymmetric hp) (E m) D m ≤
            (q : ℝ) ^ (-(n : ℝ) * (c * ε ^ 2)) := by
  intro q
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨c, hc, h⟩ := exists_pos_sq_le_qaryInnerExponent hq (p := p) ⟨hp.1, hp'⟩
  refine ⟨c, hc, fun ε hε n k hk => ?_⟩
  have hr := sub_lt_self (1 - qaryEntropy q p / log q) hε
  obtain ⟨E, hi, he⟩ := exists_linear_qarySymmetric_error_le F hp hp' hr hk
  refine ⟨E, hi, fun D hd m => (he D hd m).trans ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hbound := h _ ⟨nonneg_of_mul_nonneg_left ((Nat.cast_nonneg k).trans hk)
    (by exact_mod_cast hn : (0 : ℝ) < n), hr⟩
  rw [sub_sub_cancel] at hbound
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q))
    (mul_le_mul_of_nonpos_left hbound (by simp))

end Cslib.Code
