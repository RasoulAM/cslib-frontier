/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.Probability.BinaryEntropy

/-!
# A modulus of continuity for inverse entropy

Bernoulli Pinsker bounds the difference of entropy values on the increasing branch
from below. This proves Proposition 3.3.7 and Lemma 3.3.9 of
[Guruswami, Rudra and Sudan][GuruswamiRudraSudan2025], including the endpoints.
-/

public section

namespace Cslib.Code

open Real Set

/-- On the increasing branch the entropy gain in nats dominates twice the squared
increment. Taking `y = 1 - 1/q` gives the quadratic deficit in Proposition 3.3.7. -/
theorem two_mul_sq_le_qaryEntropy_sub {q : ℕ} (hq : 2 ≤ q) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 - 1 / (q : ℝ)) :
    2 * (y - x) ^ 2 ≤ qaryEntropy q y - qaryEntropy q x := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have h : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hq0 := zero_lt_one.trans h
  have hy0 := hx.trans_lt hxy
  have hy1 := hy.trans_lt (sub_lt_self _ (one_div_pos.mpr hq0))
  have hx1 := hxy.trans hy1
  have ht : y ≤ ((q : ℝ) - 1) * (1 - y) := by
    have hh := (div_le_iff₀ hq0).mp (show 1 / (q : ℝ) ≤ 1 - y by linarith)
    linarith
  have hl := log_le_log hy0 ht
  rw [log_mul (sub_pos.mpr h).ne' (sub_pos.mpr hy1).ne'] at hl
  have hk := Probability.two_mul_sq_le_mul_log_div hx hx1.le hy0 hy1
  have he : x * log (x / y) = x * (log x - log y) := by
    rcases hx.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [log_div h0.ne' hy0.ne']
  rw [he, log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hy1).ne'] at hk
  rw [qaryEntropy_eq q hy0.le hy1.le, qaryEntropy_eq q hx hx1.le,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog]
  linarith only [hk, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxy.le)]

/-- Lemma 3.3.9 with `c' = 1 + log q`. The input decrement can be any nonnegative
amount at most `2 ε² / log q` that stays in the domain, including at level one. -/
theorem invQaryEntropy_sub_le {q : ℕ} (hq : 2 ≤ q) {s t ε : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hε : 0 ≤ ε)
    (hgap : (t - s) * log q ≤ 2 * ε ^ 2) :
    invQaryEntropy q t - ε ≤ invQaryEntropy q s := by
  have hlog := log_pos (show 1 < (q : ℝ) by exact_mod_cast (show 1 < q from hq))
  obtain ⟨hx, hxs⟩ := (invQaryEntropy_eq_iff hq ⟨hs, hst.trans ht⟩).mp rfl
  obtain ⟨hy, hyt⟩ := (invQaryEntropy_eq_iff hq ⟨hs.trans hst, ht⟩).mp rfl
  rcases le_total (invQaryEntropy q s) (invQaryEntropy q t) with h | h
  · have hd := two_mul_sq_le_qaryEntropy_sub hq hx.1 h hy.2
    rw [(div_eq_iff hlog.ne').mp hxs, (div_eq_iff hlog.ne').mp hyt] at hd
    by_contra! hlt
    have hsquare := pow_lt_pow_left₀ (show ε < invQaryEntropy q t - invQaryEntropy q s by
      linarith) hε (by decide : 2 ≠ 0)
    linarith
  · exact (sub_le_self _ hε).trans h

end Cslib.Code
