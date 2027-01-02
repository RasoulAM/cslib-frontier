/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.LoopExit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counter `while`-loops and the one-sided geometric distribution on `ℕ`

This module provides:

* **Step-dependent counter `while`-loops (`counterLoopBody`, `counterLoopExit_apply`):** starting
  from `(0, true)`, at state `(m, true)` flip `coin (q m)` and transition to `(m + 1, true)` on
  `true` or stop at `(m, false)` on `false`. Whenever the survival product
  `∏ i ∈ Finset.range N, (q i : ℝ)` tends to `0`, the exact `loopExit` mass at `(m, false)` is
  `(∏ i ∈ Finset.range m, (q i : ℝ)) * (1 - (q m : ℝ))`.
* **One-sided geometric distribution (`geometric`):** assigns each `k : ℕ` mass `(1 - p) * p ^ k`
  for `p ∈ [0, 1)`, with upper tails `Pr[G ≥ m] = p ^ m` (`geometric_toOuterMeasure_ge`),
  integer-quotient closure `⌊G / n⌋ ~ geometric (p ^ n)` (`geometric_map_div`,
  [CanonneKamathSteinke2020, Fact 35], generalized from `p ∈ (0, 1]` to `p ∈ [0, 1)` since `p = 1`
  gives zero mass rather than a probability law), exact `counterLoopBody` `loopExit` realization
  (`geometric_eq_loopExit`), and exact expectations `E[G] = p / (1 - p)` and
  `E[G + 1] = (1 - p)⁻¹` (`geometric_tsum_expect`, `geometric_tsum_succ_expect`).

## Main definitions

* `Cslib.Probability.PMF.counterLoopBody`: one step of a counter `while`-loop with step-dependent
  continuation coin `q : ℕ → unitInterval`.
* `Cslib.Probability.PMF.geometric`: the one-sided geometric distribution on `ℕ` with ratio `p`.

## Main results

* `Cslib.Probability.PMF.counterLoopExit_apply`: exact `loopExit` distribution of a counter
  `while`-loop whose survival product tends to `0`.
* `Cslib.Probability.PMF.geometric_apply`, `Cslib.Probability.PMF.geometric_apply_toReal`,
  `Cslib.Probability.PMF.geometric_toOuterMeasure_ge`: masses and tails.
* `Cslib.Probability.PMF.geometric_map_div`: integer-quotient closure
  [CanonneKamathSteinke2020, Fact 35].
* `Cslib.Probability.PMF.geometric_eq_loopExit`: Las Vegas `while`-loop realization.
* `Cslib.Probability.PMF.geometric_tsum_expect`,
  `Cslib.Probability.PMF.geometric_tsum_succ_expect`: exact expected counts.

## References

* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
-/

open scoped ENNReal

public section

namespace Cslib.Probability.PMF

section CounterLoop

/-- One step of a counter `while`-loop with step-dependent continuation coin `q : ℕ → unitInterval`:
at state `(m, true)`, flip `coin (q m)`; on `true` increment `m` and stay active, on `false` stop
at `(m, false)`. -/
@[expose] noncomputable def counterLoopBody (q : ℕ → unitInterval) (s : ℕ × Bool) :
    PMF (ℕ × Bool) :=
  (coin (q s.1)).map fun b => if b then (s.1 + 1, true) else (s.1, false)

/-- Exact `N`-step law of a counter `while`-loop starting from active state `(k, true)`:
stopped states `(m, false)` (`k ≤ m < k + N`) have mass `(∏ i ∈ [k, m), q i) * (1 - q m)`,
and the unique remaining active state `(k + N, true)` carries the survival product
`∏ i ∈ [k, k + N), q i`. -/
theorem counterLoopIter_apply (q : ℕ → unitInterval) (N k : ℕ) (s : ℕ × Bool) :
    loopIter (fun u : ℕ × Bool => u.2 = true) (counterLoopBody q) N (k, true) s =
      if s.2 = false then
        if k ≤ s.1 ∧ s.1 < k + N then
          ENNReal.ofReal ((∏ i ∈ Finset.Ico k s.1, (q i : ℝ)) * (1 - (q s.1 : ℝ)))
        else 0
      else if s.1 = k + N then
        ENNReal.ofReal (∏ i ∈ Finset.Ico k (k + N), (q i : ℝ))
      else 0 := by
  induction N generalizing k with
  | zero =>
    rcases s with ⟨m, b⟩
    cases b with
    | false => simp [loopIter_zero, PMF.pure_apply]
    | true =>
      by_cases hmk : m = k
      · subst hmk
        simp [loopIter_zero, PMF.pure_apply]
      · simp [loopIter_zero, PMF.pure_apply, hmk]
  | succ N ih =>
    have hstep :
        loopIter (fun u : ℕ × Bool => u.2 = true) (counterLoopBody q) (N + 1) (k, true) =
          (coin (q k)).bind fun b =>
            if b then loopIter (fun u : ℕ × Bool => u.2 = true) (counterLoopBody q) N (k + 1, true)
            else PMF.pure (k, false) := by
      rw [loopIter_succ, loopStep_of_holds (cond := fun u : ℕ × Bool => u.2 = true) rfl,
        counterLoopBody, PMF.bind_map]
      refine congrArg ((coin (q k)).bind ·) (funext fun b => ?_)
      cases b
      · exact loopIter_of_not_holds (by simp) N
      · rfl
    rw [hstep, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [coin_apply, ↓reduceIte, Bool.false_eq_true, ih, PMF.pure_apply]
    have hprod (a b : ℕ) (hab : a < b) :
        (q a : ℝ) * ∏ i ∈ Finset.Ico (a + 1) b, (q i : ℝ) = ∏ i ∈ Finset.Ico a b, (q i : ℝ) := by
      rw [← Finset.insert_Ico_succ_left_eq_Ico hab, Finset.prod_insert (by simp)]
      rfl
    rcases s with ⟨m, b⟩
    cases b with
    | false =>
      simp only [↓reduceIte, Prod.mk.injEq, and_true]
      by_cases hmk : m = k
      · subst hmk
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
        simp
      · by_cases hlt : k + 1 ≤ m ∧ m < k + 1 + N
        · rw [ite_eq_left hlt, ite_eq_right hmk, ite_eq_left (by omega), mul_zero, add_zero,
            ← ENNReal.ofReal_mul (q k).property.1, ← mul_assoc, hprod k m (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right hmk, ite_eq_right (by omega), mul_zero, mul_zero,
            add_zero]
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte, Prod.mk.injEq, and_false, mul_zero, add_zero]
      by_cases hmeq : m = k + 1 + N
      · rw [ite_eq_left hmeq, ite_eq_left (by omega), ← ENNReal.ofReal_mul (q k).property.1,
          show k + 1 + N = k + (N + 1) by omega, hprod k (k + (N + 1)) (by omega)]
      · rw [ite_eq_right hmeq, ite_eq_right (by omega), mul_zero]

/-- **Exact `loopExit` distribution of a counter `while`-loop:** whenever the survival product
`∏ i ∈ Finset.range N, (q i : ℝ)` tends to `0`, the loop exits almost surely with mass
`(∏ i ∈ Finset.range m, (q i : ℝ)) * (1 - (q m : ℝ))` at `(m, false)` and `0` at active states. -/
theorem counterLoopExit_apply (q : ℕ → unitInterval)
    (hzero : Filter.Tendsto (fun N : ℕ => ∏ i ∈ Finset.range N, (q i : ℝ)) Filter.atTop (nhds 0))
    (s : ℕ × Bool) :
    loopExit (fun u : ℕ × Bool => u.2 = true) (counterLoopBody q) (0, true) s =
      if s.2 = false then
        ENNReal.ofReal ((∏ i ∈ Finset.range s.1, (q i : ℝ)) * (1 - (q s.1 : ℝ)))
      else 0 := by
  have hsup (u : ℕ × Bool) :
      (⨆ N : ℕ, Set.indicator {z : ℕ × Bool | ¬z.2 = true}
        (loopIter (fun v : ℕ × Bool => v.2 = true) (counterLoopBody q) N (0, true)) u) =
        if u.2 = false then
          ENNReal.ofReal ((∏ i ∈ Finset.range u.1, (q i : ℝ)) * (1 - (q u.1 : ℝ)))
        else 0 := by
    rcases u with ⟨m, b⟩
    cases b with
    | false =>
      simp only [↓reduceIte]
      refine le_antisymm (iSup_le fun N => ?_) (le_iSup_of_le (m + 1) ?_)
      · rw [Set.indicator_of_mem (show (m, false) ∈ {z : ℕ × Bool | ¬z.2 = true} from
            Bool.false_ne_true), counterLoopIter_apply]
        dsimp only
        rw [ite_eq_left rfl, Nat.Ico_zero_eq_range]
        split_ifs
        · exact le_rfl
        · exact zero_le
      · rw [Set.indicator_of_mem (show (m, false) ∈ {z : ℕ × Bool | ¬z.2 = true} from
            Bool.false_ne_true), counterLoopIter_apply]
        dsimp only
        rw [ite_eq_left rfl, ite_eq_left ⟨Nat.zero_le m, by omega⟩, Nat.Ico_zero_eq_range]
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq,
        not_true_eq_false, ciSup_const]
  have hnn (m : ℕ) : 0 ≤ (∏ i ∈ Finset.range m, (q i : ℝ)) * (1 - (q m : ℝ)) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => (q i).property.1) (sub_nonneg.mpr (q m).property.2)
  have hreal : HasSum (fun m : ℕ => (∏ i ∈ Finset.range m, (q i : ℝ)) * (1 - (q m : ℝ))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hpart (N : ℕ) :
        (∑ m ∈ Finset.range N, (∏ i ∈ Finset.range m, (q i : ℝ)) * (1 - (q m : ℝ))) =
          1 - ∏ i ∈ Finset.range N, (q i : ℝ) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
        ring
    simp_rw [hpart]
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  have hhasSum : HasSum (fun u : ℕ × Bool => ⨆ N : ℕ, Set.indicator {z : ℕ × Bool | ¬z.2 = true}
      (loopIter (fun v : ℕ × Bool => v.2 = true) (counterLoopBody q) N (0, true)) u) 1 := by
    simp_rw [hsup]
    let f : ℕ → Bool → ℝ≥0∞ := fun m b =>
      if b = false then ENNReal.ofReal ((∏ i ∈ Finset.range m, (q i : ℝ)) * (1 - (q m : ℝ)))
      else 0
    rw [CompleteLattice.summable.hasSum_iff]
    change (∑' u : ℕ × Bool, f u.1 u.2) = 1
    rw [tsum_prod]
    have hinner (m : ℕ) : (∑' b : Bool, f m b) =
        ENNReal.ofReal ((∏ i ∈ Finset.range m, (q i : ℝ)) * (1 - (q m : ℝ))) := by
      rw [tsum_fintype, Fintype.sum_bool]
      simp [f]
    simp_rw [hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hreal.summable, hreal.tsum_eq, ENNReal.ofReal_one]
  rw [loopExit_apply_of_hasSum hhasSum, hsup]

end CounterLoop

section Geometric

variable {p : ℝ}

/-- The masses `(1 - p) * p ^ k` sum to `1` for `p ∈ [0, 1)`. -/
private theorem hasSum_geometric_pmf (h0 : 0 ≤ p) (h1 : p < 1) :
    HasSum (fun k : ℕ => ENNReal.ofReal ((1 - p) * p ^ k)) 1 := by
  have hreal : HasSum (fun k : ℕ => (1 - p) * p ^ k) 1 := by
    convert (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - p) using 1
    have hne : (1 - p) ≠ 0 := sub_ne_zero.mpr h1.ne'
    field_simp [hne]
  rw [CompleteLattice.summable.hasSum_iff,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg h0 k))
      hreal.summable, hreal.tsum_eq, ENNReal.ofReal_one]

/-- The one-sided geometric distribution on `ℕ` with continuation ratio `p ∈ [0, 1)` (stopping
probability `1 - p`): `k : ℕ` has mass `(1 - p) * p ^ k`. -/
noncomputable def geometric (p : ℝ) (h0 : 0 ≤ p) (h1 : p < 1) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal ((1 - p) * p ^ k), hasSum_geometric_pmf h0 h1⟩

/-- Pointwise mass formula for `geometric`. -/
theorem geometric_apply (h0 : 0 ≤ p) (h1 : p < 1) (k : ℕ) :
    geometric p h0 h1 k = ENNReal.ofReal ((1 - p) * p ^ k) := by
  rfl

/-- Real-valued pointwise mass formula for `geometric`. -/
theorem geometric_apply_toReal (h0 : 0 ≤ p) (h1 : p < 1) (k : ℕ) :
    (geometric p h0 h1 k).toReal = (1 - p) * p ^ k :=
  ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg h0 k))

/-- Upper tail of `geometric`: `Pr[G ≥ m] = p ^ m` for every `m : ℕ`. -/
theorem geometric_toOuterMeasure_ge (h0 : 0 ≤ p) (h1 : p < 1) (m : ℕ) :
    (geometric p h0 h1).toOuterMeasure {k : ℕ | m ≤ k} = ENNReal.ofReal (p ^ m) := by
  have htail : HasSum (fun k : ℕ => if m ≤ k then (1 - p) * p ^ k else 0) (p ^ m) := by
    rw [← hasSum_nat_add_iff' m,
      Finset.sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)), sub_zero]
    have hmul : HasSum (fun k : ℕ => (1 - p) * p ^ m * p ^ k) (p ^ m) := by
      convert (hasSum_geometric_of_lt_one h0 h1).mul_left ((1 - p) * p ^ m) using 1
      have hne : (1 - p) ≠ 0 := sub_ne_zero.mpr h1.ne'
      field_simp [hne]
    refine hmul.congr_fun fun k => ?_
    rw [ite_eq_left (Nat.le_add_left m k), pow_add]
    ring
  rw [PMF.toOuterMeasure_apply, ← htail.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k => by
      split_ifs
      · exact mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg h0 k)
      · exact le_rfl) htail.summable]
  refine tsum_congr fun k => ?_
  by_cases hk : m ≤ k
  · simp [Set.indicator_of_mem, hk, geometric_apply]
  · simp [Set.indicator_of_notMem, hk]

/-- **Quotient closure of geometric distributions** ([CanonneKamathSteinke2020, Fact 35]):
if `G ~ geometric p` (`0 ≤ p < 1`) and `n > 0`, then `⌊G / n⌋ ~ geometric (p ^ n)`. -/
theorem geometric_map_div (h0 : 0 ≤ p) (h1 : p < 1) {n : ℕ} (hn : 0 < n) :
    (geometric p h0 h1).map (· / n) =
      geometric (p ^ n) (pow_nonneg h0 n) (pow_lt_one₀ h0 h1 hn.ne') := by
  ext k
  rw [PMF.map_apply, geometric_apply]
  have hiff (a : ℕ) : k = a / n ↔ a ∈ Finset.Ico (k * n) ((k + 1) * n) := by
    rw [Finset.mem_Ico]
    have hle : k ≤ a / n ↔ k * n ≤ a := Nat.le_div_iff_mul_le hn
    have hlt : a / n < k + 1 ↔ a < (k + 1) * n := Nat.div_lt_iff_lt_mul hn
    omega
  refine (tsum_eq_sum (s := Finset.Ico (k * n) ((k + 1) * n)) fun a ha => by
    simp [mt (hiff a).mp ha]).trans ?_
  have hsum_eq : (∑ a ∈ Finset.Ico (k * n) ((k + 1) * n),
      @ite ℝ≥0∞ (k = a / n) (Classical.propDecidable _) (geometric p h0 h1 a) 0) =
      ∑ a ∈ Finset.Ico (k * n) ((k + 1) * n), ENNReal.ofReal ((1 - p) * p ^ a) :=
    Finset.sum_congr rfl fun a ha => by simp [(hiff a).mpr ha, geometric_apply]
  rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun a _ =>
    mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg h0 a)]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range,
    show (k + 1) * n - k * n = n by rw [add_mul, one_mul, Nat.add_sub_cancel_left]]
  have hfactor :
      (∑ j ∈ Finset.range n, (1 - p) * p ^ (k * n + j)) =
        p ^ (k * n) * ((1 - p) * ∑ j ∈ Finset.range n, p ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hfactor, mul_comm (1 - p), geom_sum_mul_neg, mul_comm k n, pow_mul]
  ring

/-- **Las Vegas `while`-loop realization of `geometric`:** starting from `(0, true)` and repeatedly
flipping `coin p` via `counterLoopBody (fun _ => p)`, the exit counter has exact distribution
`geometric p`. -/
theorem geometric_eq_loopExit (p : unitInterval) (hp : (p : ℝ) < 1) :
    (loopExit (fun s : ℕ × Bool => s.2 = true) (counterLoopBody fun _ => p) (0, true)).map
        Prod.fst =
      geometric (p : ℝ) p.property.1 hp := by
  have hzero : Filter.Tendsto (fun N : ℕ => ∏ _i ∈ Finset.range N, (p : ℝ)) Filter.atTop
      (nhds 0) := by
    simpa only [Finset.prod_const, Finset.card_range] using
      tendsto_pow_atTop_nhds_zero_of_lt_one p.property.1 hp
  ext m
  rw [PMF.map_apply, geometric_apply, tsum_eq_single (m, false)]
  · rw [ite_eq_left rfl, counterLoopExit_apply _ hzero]
    simp only [↓reduceIte, Finset.prod_const, Finset.card_range, mul_comm]
  · rintro ⟨k, c⟩ hne
    by_cases hmk : m = k
    · subst hmk
      have hc : c = true := by
        cases c
        · exact absurd rfl hne
        · rfl
      subst hc
      rw [ite_eq_left rfl, counterLoopExit_apply _ hzero]
      simp
    · rw [ite_eq_right hmk]

/-- Expected value of `G ~ geometric p`: `E[G] = p / (1 - p)`. -/
theorem geometric_tsum_expect (h0 : 0 ≤ p) (h1 : p < 1) :
    (∑' k : ℕ, (geometric p h0 h1 k).toReal * (k : ℝ)) = p / (1 - p) := by
  have hnorm : ‖p‖ < 1 := by
    rw [Real.norm_of_nonneg h0]
    exact h1
  have hcoe := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (1 - p)
  have heq : (fun k : ℕ => (geometric p h0 h1 k).toReal * (k : ℝ)) =
      fun k : ℕ => (1 - p) * ((k : ℝ) * p ^ k) := by
    funext k
    rw [geometric_apply_toReal]
    ring
  rw [heq, hcoe.tsum_eq]
  have hne : (1 - p) ≠ 0 := sub_ne_zero.mpr h1.ne'
  field_simp [hne]

/-- Expected number of trials `G + 1` until the first stop under `geometric p`:
`E[G + 1] = (1 - p)⁻¹`. -/
theorem geometric_tsum_succ_expect (h0 : 0 ≤ p) (h1 : p < 1) :
    (∑' k : ℕ, (geometric p h0 h1 k).toReal * ((k : ℝ) + 1)) = (1 - p)⁻¹ := by
  have hnorm : ‖p‖ < 1 := by
    rw [Real.norm_of_nonneg h0]
    exact h1
  have hs1 : Summable fun k : ℕ => (geometric p h0 h1 k).toReal * (k : ℝ) := by
    have := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 - p)
    refine this.congr fun k => ?_
    rw [geometric_apply_toReal]
    ring
  have hs2 : Summable fun k : ℕ => (geometric p h0 h1 k).toReal := by
    have := (hasSum_geometric_of_lt_one h0 h1).summable.mul_left (1 - p)
    exact this.congr fun k => (geometric_apply_toReal h0 h1 k).symm
  have hsplit : (∑' k : ℕ, (geometric p h0 h1 k).toReal * ((k : ℝ) + 1)) =
      (∑' k : ℕ, (geometric p h0 h1 k).toReal * (k : ℝ)) +
        ∑' k : ℕ, (geometric p h0 h1 k).toReal := by
    simp_rw [mul_add, mul_one]
    exact hs1.tsum_add hs2
  have hsum1 : (∑' k : ℕ, (geometric p h0 h1 k).toReal) = 1 := by
    have hreal : HasSum (fun k : ℕ => (1 - p) * p ^ k) 1 := by
      convert (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - p) using 1
      have hne : (1 - p) ≠ 0 := sub_ne_zero.mpr h1.ne'
      field_simp [hne]
    exact (hreal.congr_fun fun k => geometric_apply_toReal h0 h1 k).tsum_eq
  rw [hsplit, geometric_tsum_expect h0 h1, hsum1]
  have hne : (1 - p) ≠ 0 := sub_ne_zero.mpr h1.ne'
  field_simp [hne]
  ring

end Geometric

end Cslib.Probability.PMF
