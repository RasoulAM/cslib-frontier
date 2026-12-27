/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Dyadic block sizes for Odd Cycle Transversal

For parameter `k`, put `m = k + 1`. Try all powers of two up to `m` as denominators of
the block size. The SAT exponent is evaluated at a common padded arity for each index,
so it need not be monotone. The minimum bounds this family analytically. Choosing an
index during the analysis requires no access to real numbers in the schedule.

## Main results

* `Cslib.Complexity.OCT.Rates.best_witness` finds an admissible index at every budget.
* `Cslib.Complexity.OCT.Rates.best_sublinear` transfers a sublinear SAT exponent to the
  minimum over the family.

## References

Adapted from SiliconRaven's [OCT/Rates.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Rates.lean
-/

public section

namespace Cslib.Complexity.OCT.Rates

open Real Filter Asymptotics

/-- Block size at index `i` for a boundary of size at most `m`. -/
@[expose] def block (m i : ℕ) : ℕ := m ⌈/⌉ (2 ^ i : ℕ)

/-- Padded SAT arity at index `i`, with fixed variable factor `C`. -/
@[expose] def padded (C m i : ℕ) : ℕ := C * m * 2 ^ i

/-- The block is nonempty and fits the boundary bound. Multiplying by the denominator
recovers the boundary size up to a rounding error strictly below that denominator. -/
theorem block_bounds {m i : ℕ} (hm : 0 < m) :
    0 < block m i ∧ block m i ≤ m ∧ m ≤ 2 ^ i * block m i ∧
      2 ^ i * block m i < m + 2 ^ i := by
  have hd : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hl : m ≤ 2 ^ i * block m i := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  refine ⟨Nat.pos_of_mul_pos_left (hm.trans_le hl),
    (ceilDiv_le_iff_le_mul hd).mpr (Nat.le_mul_of_pos_left m hd), hl, ?_⟩
  rw [block, Nat.ceilDiv_eq_add_pred_div, mul_comm]
  exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)

/-- Natural-logarithm terms for the isolation list and the block of size `b`. -/
@[expose] noncomputable def overhead (m b : ℕ) : ℝ :=
  log ((m : ℝ) + 2) ^ 2 + b * log (2 * (m : ℝ) / b)

/-- Sum of the scaled overhead and the SAT exponent at the padded arity. -/
@[expose] noncomputable def cost (A : ℝ) (C : ℕ) (f : ℕ → ℝ) (m i : ℕ) : ℝ :=
  A * overhead m (block m i) + f (padded C m i)

/-- Nonnegative envelope of the minimum over the scheduled indices. At `k = 0` the
index set is the singleton containing zero. -/
noncomputable def best (A : ℝ) (C : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  max 0 ((Finset.range (Nat.log 2 (k + 1) + 1)).inf'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (cost A C f (k + 1)))

/-- The envelope is nonnegative even for a signed SAT exponent. -/
theorem best_nonneg (A : ℝ) (C : ℕ) (f : ℕ → ℝ) (k : ℕ) : 0 ≤ best A C f k :=
  le_max_left _ _

/-- At least one of the scheduled indices has cost at most the envelope. -/
theorem best_witness (A : ℝ) (C : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    ∃ i ≤ Nat.log 2 (k + 1), cost A C f (k + 1) i ≤ best A C f k := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (Nat.log 2 (k + 1) + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (cost A C f (k + 1))
  exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), he.ge.trans (le_max_right _ _)⟩

/-- A nonnegative estimate at any scheduled index bounds the envelope. -/
theorem best_le {A : ℝ} {C : ℕ} {f : ℕ → ℝ} {k i : ℕ} {x : ℝ}
    (hi : i ≤ Nat.log 2 (k + 1)) (hx : 0 ≤ x) (h : cost A C f (k + 1) i ≤ x) :
    best A C f k ≤ x :=
  max_le hx ((Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans h)

private lemma log_shift {x : ℝ} (hx : 2 ≤ x) :
    log (x + 2) ^ 2 ≤ 4 * log x ^ 2 := by
  have h := log_le_log (by linarith : 0 < x + 2) (by nlinarith : x + 2 ≤ x ^ 2)
  rw [log_pow] at h
  norm_num at h
  nlinarith [log_nonneg (by linarith : 1 ≤ x + 2)]

/-- Rounding the denominator down to a power of two within a factor of two gives
a uniform upper bound on the overhead. -/
theorem overhead_bounds {m i : ℕ} {q : ℝ} (hi : 2 ^ i ≤ m)
    (hl : (2 : ℝ) ^ i ≤ q) (hu : q ≤ 2 * 2 ^ i) :
    0 ≤ overhead m (block m i) ∧
      overhead m (block m i) ≤ log ((m : ℝ) + 2) ^ 2 + (4 * m / q) * log (2 * q) := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hb, hb', h₁, h₂⟩ := block_bounds (i := i) (lt_of_lt_of_le (by positivity) hi)
  have hp : (0 : ℝ) < block m i := Nat.cast_pos.mpr hb
  have h₃ : (2 : ℝ) ^ i * block m i ≤ m + m := by
    exact_mod_cast h₂.le.trans (Nat.add_le_add_left hi m)
  have hbq : (block m i : ℝ) ≤ 4 * m / q := by
    apply (le_div_iff₀ hq).mpr
    linarith [mul_le_mul_of_nonneg_right hu hp.le]
  have hlo : (1 : ℝ) ≤ 2 * m / block m i := by
    apply (le_div_iff₀ hp).mpr
    linarith [show (block m i : ℝ) ≤ m from Nat.cast_le.mpr hb']
  have hhi : (2 : ℝ) * m / block m i ≤ 2 * q := by
    apply (div_le_iff₀ hp).mpr
    cast_linarith only [h₁, mul_le_mul_of_nonneg_right hl hp.le]
  exact ⟨add_nonneg (sq_nonneg _) (mul_nonneg hp.le (log_nonneg hlo)),
    add_le_add le_rfl
      (mul_le_mul hbq (log_le_log (zero_lt_one.trans_le hlo) hhi)
        (log_nonneg hlo) (by positivity))⟩

private lemma padded_sublinear {f : ℕ → ℝ} (hf : f =o[atTop] fun n : ℕ => (n : ℝ))
    (C i : ℕ) : (fun m => f (padded C m i)) =o[atTop] fun m : ℕ => (m : ℝ) := by
  by_cases h : C = 0
  · simpa only [padded, h, zero_mul, Function.comp_def, id_eq] using
      (isLittleO_const_id_atTop (f 0)).comp_tendsto tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun m => padded C m i) atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero h)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))) tendsto_id
  apply (hf.comp_tendsto ht).trans_isBigO
  simpa only [Function.comp_def, padded, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_right_comm (C : ℝ)] using
    (isBigO_refl (fun m : ℕ => (m : ℝ)) atTop).const_mul_left ((C : ℝ) * 2 ^ i)

/-- Each positive tolerance admits one fixed index for all sufficiently large inputs.
Neither the tolerance nor a convergence rate for the SAT exponent enters the schedule. -/
private theorem qualitative {A : ℝ} {C : ℕ} {f : ℕ → ℝ}
    (hf : f =o[atTop] fun n : ℕ => (n : ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ i : ℕ, ∀ᶠ m : ℕ in atTop, i ≤ Nat.log 2 m ∧ cost A C f m i ≤ ε * m := by
  let δ := ε / (24 * (|A| + 1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨i, hi⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)).eventually
    (isLittleO_log_id_atTop.bound hd)).exists
  let q : ℝ := 2 ^ i
  have hq : 0 < q := by unfold q; positivity
  have hlog : log (2 * q) ≤ δ * (2 * q) := by
    change ‖log ((2 : ℝ) ^ (i + 1))‖ ≤ δ * ‖(2 : ℝ) ^ (i + 1)‖ at hi
    rw [norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (i + 1)), pow_succ'] at hi
    exact (Real.le_norm_self _).trans hi
  refine ⟨i, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop (2 ^ i : ℕ),
    (padded_sublinear hf C i).bound (by positivity : 0 < ε / 2),
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_pow_log_id_atTop (n := 2)).bound hd)]
    with m hm him hsat hs
  rw [id_eq, Real.norm_natCast, norm_of_nonneg (sq_nonneg _)] at hs
  rw [Real.norm_natCast] at hsat
  refine ⟨Nat.le_log_of_pow_le (by decide) him, ?_⟩
  obtain ⟨hn, ho⟩ := overhead_bounds (q := q) him le_rfl (by linarith)
  have hb : overhead m (block m i) ≤ 12 * δ * m := calc
    _ ≤ 4 * log m ^ 2 + (4 * m / q) * log (2 * q) :=
      ho.trans (add_le_add_left (log_shift (by exact_mod_cast hm)) _)
    _ ≤ 4 * (δ * m) + (4 * m / q) * (δ * (2 * q)) := by gcongr
    _ = _ := by field_simp; ring
  have hcoef : |A| * (12 * δ) ≤ ε / 2 := calc
    _ ≤ (|A| + 1) * (12 * δ) := by gcongr; linarith
    _ = _ := by unfold δ; field_simp; ring
  unfold cost
  linarith [mul_le_mul (le_abs_self A) hb hn (abs_nonneg _), Real.le_norm_self (f (padded C m i)),
    mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) m)]

/-- The same family works for every sublinear SAT exponent, without a monotonicity
assumption. At zero padding the SAT term is constant. -/
theorem best_sublinear (A : ℝ) (C : ℕ) {f : ℕ → ℝ}
    (hf : f =o[atTop] fun n : ℕ => (n : ℝ)) :
    best A C f =o[atTop] fun k : ℕ => (k : ℝ) := by
  apply IsLittleO.of_bound
  intro ε he
  obtain ⟨i, hi⟩ := qualitative (A := A) (C := C) hf (by positivity : 0 < ε / 2)
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_add_atTop_nat 1).eventually hi]
    with k hk h
  rw [norm_of_nonneg (best_nonneg _ _ _ _), Real.norm_natCast]
  refine best_le h.1 (by positivity) (h.2.trans ?_)
  cast_nlinarith only [hk, he]

end Cslib.Complexity.OCT.Rates
