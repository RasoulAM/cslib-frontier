/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.NearNeighbor.Hamming
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the LSH near-neighbour structure

1. Concrete runs of `candidates`, `query` and `queryRepeat` on `Fin 8` with two tables keyed by
   bits 0 and 1, plus simp/grind normal-form smoke checks. The stop rule decides the outcome: with
   `T ≤ 2` the two far candidates exhaust the budget, and with `T = 3` the near candidate is
   returned.
2. The failure bound `e⁻¹ + 1 / 3` is below `1` (`exp_neg_one_add_one_third_lt_one`), so the
   guarantee is not vacuous, and `numRepeats` amplifies failure below any `δ > 0`.
3. Concrete parameters: `numHashes 16 (1 / 2) = 4`, `numTables 16 (1 / 2) (1 / 4) = 8`, parameter
   ceiling bounds (`numHashes_lt`, `numTables_lt`, `numRepeats_lt`), and `ρ ≤ 1 / 2` for bit
   sampling with `r / d = 1 / 4`, `c = 2`.
4. Nonvacuity and active-`3L`-truncation checks for Hamming bit sampling (`|P| = 3` and `|P| = 5`
   with 4 far words so the Markov `3 L` far-overflow event has strictly positive probability),
   positive `(c, r)`-NN reporting, and `δ`-target repetition amplification.
5. Failing boundary counterexamples when theorem hypotheses are dropped: `c * r = d` (`p₂ = 0`,
   where `numHashes = 0` gives failure probability `1 > e⁻¹ + 1 / 3`) and `c = 1` (`p₁ = p₂`, where
   failure probability is `1`).
-/

public section

namespace CslibFrontierTests.NearNeighbor

open Cslib.Probability Cslib.DataStructure.NearNeighbor
open scoped Cslib.DataStructure.NearNeighbor

/-! ### Concrete runs -/

/-- Two bit-extraction hashes on `Fin 8`: seed `false` reads bit 0, seed `true` reads bit 1. -/
def toyHash (b : Bool) (x : Fin 8) : Bool :=
  if b then (x.val / 2) % 2 == 1 else x.val % 2 == 1

/-- Far means differing by at least `2`. -/
@[expose] def toyFar (x y : Fin 8) : Prop := 2 ≤ Int.natAbs ((x.val : ℤ) - y.val)

instance : DecidableRel toyFar := fun x y =>
  inferInstanceAs (Decidable (2 ≤ Int.natAbs ((x.val : ℤ) - y.val)))

/-- Table `0` reads bit 0 and table `1` reads bit 1. -/
def toySeeds : Fin 2 → Bool := ![false, true]

-- Query `5` (odd, bit 1 clear) against `[0, 7, 4]`: table 0 (odd words) gives `7`, table 1
-- (bit 1 clear) gives `0, 4`.
example : candidates toyHash toySeeds [0, 7, 4] 5 = [7, 0, 4] := by decide

-- `7` and `0` are far from `5`, `4` is not: the stop rule decides.
example : query toyHash toyFar toySeeds 1 [0, 7, 4] 5 = none := by decide
example : query toyHash toyFar toySeeds 2 [0, 7, 4] 5 = none := by decide
example : query toyHash toyFar toySeeds 3 [0, 7, 4] 5 = some 4 := by decide

-- Repetition: the second structure (both tables on bit 1) succeeds with `T = 2`.
example : queryRepeat toyHash toyFar ![toySeeds, ![true, true]] 2 [0, 7, 4] 5 = some 4 := by
  decide

-- Normal-form `@[simp]` / `scoped grind` smoke checks on empty datasets, zero budgets, and
-- zero tables.
example (s : Fin 0 → Bool) (P : List (Fin 8)) (q : Fin 8) :
    candidates toyHash s P q = [] ∧ candidates toyHash toySeeds [] q = [] ∧
      query toyHash toyFar toySeeds 3 [] q = none ∧
      query toyHash toyFar toySeeds 0 P q = none ∧
      queryRepeat toyHash toyFar ![toySeeds] 3 [] q = none ∧
      queryRepeat toyHash toyFar ![toySeeds] 0 P q = none := by
  simp

example (s : Fin 2 → Bool) (P : List (Fin 8)) (q : Fin 8) :
    (query toyHash toyFar s 3 P q = none ↔ ∀ x ∈ (candidates toyHash s P q).take 3, toyFar x q) ∧
      (queryRepeat toyHash toyFar ![s] 3 P q = none ↔
        ∀ r : Fin 1, query toyHash toyFar (![s] r) 3 P q = none) := by
  grind

/-! ### Numerics -/

/-- The single-structure failure bound is below `1`. -/
example : Real.exp (-1) + 1 / 3 < 1 :=
  exp_neg_one_add_one_third_lt_one

/-- With `R = 10` repetitions the failure bound drops below `0.03`. -/
example : (Real.exp (-1) + 1 / 3) ^ 10 < 0.03 := by
  have h0 : 0 ≤ Real.exp (-1) + 1 / 3 := by positivity
  have h1 : Real.exp (-1) + 1 / 3 ≤ 0.702 := by
    have := Real.exp_neg_one_lt_d9
    norm_num at this ⊢
    linarith
  calc (Real.exp (-1) + 1 / 3) ^ 10 ≤ (0.702 : ℝ) ^ 10 := pow_le_pow_left₀ h0 h1 10
    _ < 0.03 := by norm_num

/-- `k = ⌈log 16 / log 2⌉ = 4`. -/
example : numHashes 16 (1 / 2) = 4 := by
  have h : Real.log (16 : ℕ) / Real.log (1 / (1 / 2)) = 4 := by
    rw [one_div_one_div, show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
    norm_num
  rw [numHashes, h]
  norm_num

/-- Exact evaluation of exposed `numTables`: `rho (1 / 2) (1 / 4) = 1 / 2`, so
`numTables 16 (1 / 2) (1 / 4) = ⌈16 ^ (1 / 2) / (1 / 2)⌉₊ = 8`. -/
example : numTables 16 (1 / 2) (1 / 4) = 8 := by
  have hrho : rho (1 / 2) (1 / 4) = 1 / 2 := by
    rw [rho, one_div_one_div, one_div_one_div, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
    norm_num
  have hpow : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [numTables, hrho, Nat.cast_ofNat, hpow]
  norm_num

/-- Parameter ceiling bounds (`numHashes_lt`, `numTables_lt`, `numRepeats_lt`) and exposed
`numTables` lower bound on their intended domains. -/
example :
    (16 : ℝ) ^ rho (1 / 2) (1 / 4) / (1 / 2) ≤ numTables 16 (1 / 2) (1 / 4) ∧
      (numHashes 16 (1 / 4) : ℝ) < Real.log (16 : ℕ) / Real.log (1 / (1 / 4)) + 1 ∧
      (numTables 16 (1 / 2) (1 / 4) : ℝ) < (16 : ℝ) ^ rho (1 / 2) (1 / 4) / (1 / 2) + 1 ∧
      (numRepeats (1 / 10) : ℝ) <
        Real.log (1 / 10) / Real.log (Real.exp (-1) + 1 / 3) + 1 :=
  ⟨Nat.le_ceil _,
    numHashes_lt (by norm_num) (by norm_num) (by norm_num),
    numTables_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    numRepeats_lt (by norm_num) (by norm_num)⟩

/-- Bit sampling with `r / d = 1 / 4` and `c = 2` has `ρ ≤ 1 / 2`. -/
example : rho (1 - 1 / 4) (1 - 2 * (1 / 4)) ≤ 1 / 2 :=
  rho_one_sub_le (by norm_num) (by norm_num) (by norm_num)

/-! ### Nonvacuity, active `3 L` truncation, and reporting in Hamming space -/

/-- A query and a word at Hamming distance `1` from it. -/
def word₀ : Fin 8 → Bool := fun _ => false
def word₁ : Fin 8 → Bool := fun i => i = 0

/-- Four distinct far words at Hamming distances `2, 3, 4, 5` from `word₀`, each matching `word₀`
at coordinate `0` (where `word₁` differs from `word₀`). -/
private def farWord₁ : Fin 8 → Bool := fun i => i.val = 1 ∨ i.val = 2
private def farWord₂ : Fin 8 → Bool := fun i => 1 ≤ i.val ∧ i.val ≤ 3
private def farWord₃ : Fin 8 → Bool := fun i => 1 ≤ i.val ∧ i.val ≤ 4
private def farWord₄ : Fin 8 → Bool := fun i => 1 ≤ i.val ∧ i.val ≤ 5

example : hammingDist word₁ word₀ = 1 := by decide

/-- The hypotheses of `toOuterMeasure_query_bitSampling_eq_none_le` hold with `r = 1`, `c = 2`,
`d = 8`, for `word₁`, the all-ones word and the singleton at bit 7. -/
example :
    ((PMF.iid (PMF.iid (PMF.uniformOfFintype (Fin 8))
        (numHashes 3 (1 - 2 * 1 / Fintype.card (Fin 8))))
        (numTables 3 (1 - 1 / Fintype.card (Fin 8))
          (1 - 2 * 1 / Fintype.card (Fin 8)))).toOuterMeasure
        {s | query (andHash (fun i (z : Fin 8 → Bool) => z i)
          (numHashes 3 (1 - 2 * 1 / Fintype.card (Fin 8))))
          (fun x y => 2 * 1 ≤ (hammingDist x y : ℝ)) s
          (3 * numTables 3 (1 - 1 / Fintype.card (Fin 8)) (1 - 2 * 1 / Fintype.card (Fin 8)))
          [word₁, fun _ => true, fun i => i = 7] word₀ = none}).toReal ≤
      Real.exp (-1) + 1 / 3 :=
  toOuterMeasure_query_bitSampling_eq_none_le (P := [word₁, fun _ => true, fun i => i = 7])
    (x₀ := word₁) one_pos one_lt_two (by simp only [Fintype.card_fin]; norm_num)
    List.mem_cons_self (by norm_num [show hammingDist word₁ word₀ = 1 by decide])

/-- Active-`3 L` truncation witness (`|P| = 5`, 4 far words + 1 near word) for Hamming bit
sampling with `r = 1`, `c = 2`, `d = 8`: the Markov far-overflow event
`{s | 3 * L ≤ countP far (candidates ...)}` has strictly positive probability (all 4 far words
collide on coordinate `0`, giving `4 * L ≥ 3 * L`), `query` fails with strictly positive
probability at most `e⁻¹ + 1 / 3`, and reports a valid near word with probability at least
`1 - (e⁻¹ + 1 / 3) > 0`. -/
example :
    let P : List (Fin 8 → Bool) := [farWord₁, farWord₂, farWord₃, farWord₄, word₁]
    let p₁ : ℝ := 1 - 1 / Fintype.card (Fin 8)
    let p₂ : ℝ := 1 - 2 * 1 / Fintype.card (Fin 8)
    let k := numHashes P.length p₂
    let L := numTables P.length p₁ p₂
    let μ := PMF.iid (PMF.iid (PMF.uniformOfFintype (Fin 8)) k) L
    let g := andHash (fun i (z : Fin 8 → Bool) => z i) k
    let far : (Fin 8 → Bool) → (Fin 8 → Bool) → Prop :=
      fun x y => 2 * 1 ≤ (hammingDist x y : ℝ)
    0 < (μ.toOuterMeasure
          {s | 3 * L ≤ (candidates g s P word₀).countP fun y => decide (far y word₀)}).toReal ∧
      0 < (μ.toOuterMeasure {s | query g far s (3 * L) P word₀ = none}).toReal ∧
      (μ.toOuterMeasure {s | query g far s (3 * L) P word₀ = none}).toReal ≤
        Real.exp (-1) + 1 / 3 ∧
      1 - (Real.exp (-1) + 1 / 3) ≤
        (μ.toOuterMeasure
          {s | ∃ x ∈ P, ¬ far x word₀ ∧ query g far s (3 * L) P word₀ = some x}).toReal := by
  intro P p₁ p₂ k L μ g far
  have hcard : (Fintype.card (Fin 8) : ℝ) = 8 := by simp
  have hp₂ : 0 < p₂ := by simp only [p₂, hcard]; norm_num
  have hp₂₁ : p₂ < p₁ := by simp only [p₁, p₂, hcard]; norm_num
  have hp₁ : p₁ ≤ 1 := by simp only [p₁, hcard]; norm_num
  have hk_pos : 0 < k := by
    change 0 < ⌈Real.log (5 : ℕ) / Real.log (1 / p₂)⌉₊
    rw [Nat.ceil_pos]
    exact div_pos (Real.log_pos (by norm_num))
      (Real.log_pos (one_lt_one_div hp₂ (hp₂₁.trans_le hp₁)))
  let s₀ : Fin L → Fin k → Fin 8 := fun _ _ => 0
  have hs₀_supp : s₀ ∈ μ.support := by
    rw [PMF.mem_support_iid_iff]
    intro _
    rw [PMF.mem_support_iid_iff]
    intro _
    simp
  have hfar1 : far farWord₁ word₀ := by simp [far, show hammingDist farWord₁ word₀ = 2 by decide]
  have hfar2 : far farWord₂ word₀ := by simp [far, show hammingDist farWord₂ word₀ = 3 by decide]
  have hfar3 : far farWord₃ word₀ := by simp [far, show hammingDist farWord₃ word₀ = 4 by decide]
  have hfar4 : far farWord₄ word₀ := by simp [far, show hammingDist farWord₄ word₀ = 5 by decide]
  have hcoll (j : Fin L) :
      g (s₀ j) farWord₁ = g (s₀ j) word₀ ∧ g (s₀ j) farWord₂ = g (s₀ j) word₀ ∧
        g (s₀ j) farWord₃ = g (s₀ j) word₀ ∧ g (s₀ j) farWord₄ = g (s₀ j) word₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext _ <;>
      simp [g, andHash, s₀, farWord₁, farWord₂, farWord₃, farWord₄, word₀]
  have hmiss (j : Fin L) : g (s₀ j) word₁ ≠ g (s₀ j) word₀ := fun h => by
    have h0 := congrFun h ⟨0, hk_pos⟩
    simp [g, andHash, s₀, word₁, word₀] at h0
  have hover : 3 * L ≤ (candidates g s₀ P word₀).countP fun y => decide (far y word₀) := by
    rw [countP_candidates]
    have htab (j : Fin L) :
        (P.countP fun x => decide (g (s₀ j) x = g (s₀ j) word₀ ∧ far x word₀)) = 4 := by
      obtain ⟨c1, c2, c3, c4⟩ := hcoll j
      simp [P, c1, c2, c3, c4, hfar1, hfar2, hfar3, hfar4, hmiss j]
    simp only [htab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hnone : query g far s₀ (3 * L) P word₀ = none := by
    rw [query_eq_none_iff]
    intro x hx
    obtain ⟨hxP, j, hj⟩ := mem_candidates.1 (List.mem_of_mem_take hx)
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hxP
    rcases hxP with rfl | rfl | rfl | rfl | rfl
    · exact hfar1
    · exact hfar2
    · exact hfar3
    · exact hfar4
    · exact absurd hj (hmiss j)
  have hx₀ : word₁ ∈ P := by simp [P]
  have hnear : (hammingDist word₁ word₀ : ℝ) ≤ 1 := by
    norm_num [show hammingDist word₁ word₀ = 1 by decide]
  refine ⟨(Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff μ _).2 ⟨s₀, hover, hs₀_supp⟩,
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff μ _).2 ⟨s₀, hnone, hs₀_supp⟩,
    toOuterMeasure_query_bitSampling_eq_none_le one_pos one_lt_two
      (by simp only [Fintype.card_fin]; norm_num) hx₀ hnear,
    one_sub_le_toOuterMeasure_query_numTables_eq_some
      (isLocalitySensitive_bitSampling (1 : ℝ) (2 * 1)) hp₂ hp₂₁ hp₁ hx₀ hnear⟩

/-- `δ`-target repetition amplification (`δ = 1 / 10`) on the `|P| = 5` Hamming instance gives
failure at most `1 / 10` and valid reporting at least `9 / 10`. -/
example :
    let P : List (Fin 8 → Bool) := [farWord₁, farWord₂, farWord₃, farWord₄, word₁]
    let p₁ : ℝ := 1 - 1 / Fintype.card (Fin 8)
    let p₂ : ℝ := 1 - 2 * 1 / Fintype.card (Fin 8)
    let k := numHashes P.length p₂
    let L := numTables P.length p₁ p₂
    let R := numRepeats (1 / 10)
    let μ := PMF.iid (PMF.iid (PMF.iid (PMF.uniformOfFintype (Fin 8)) k) L) R
    let g := andHash (fun i (z : Fin 8 → Bool) => z i) k
    let far : (Fin 8 → Bool) → (Fin 8 → Bool) → Prop :=
      fun x y => 2 * 1 ≤ (hammingDist x y : ℝ)
    (μ.toOuterMeasure {s | queryRepeat g far s (3 * L) P word₀ = none}).toReal ≤ 1 / 10 ∧
      9 / 10 ≤ (μ.toOuterMeasure
        {s | ∃ x ∈ P, ¬ far x word₀ ∧ queryRepeat g far s (3 * L) P word₀ = some x}).toReal := by
  intro P p₁ p₂ k L R μ g far
  have hcard : (Fintype.card (Fin 8) : ℝ) = 8 := by simp
  have hp₂ : 0 < p₂ := by simp only [p₂, hcard]; norm_num
  have hp₂₁ : p₂ < p₁ := by simp only [p₁, p₂, hcard]; norm_num
  have hp₁ : p₁ ≤ 1 := by simp only [p₁, hcard]; norm_num
  have hx₀ : word₁ ∈ P := by simp [P]
  have hnear : (hammingDist word₁ word₀ : ℝ) ≤ 1 := by
    norm_num [show hammingDist word₁ word₀ = 1 by decide]
  refine ⟨toOuterMeasure_queryRepeat_numRepeats_eq_none_le
      (isLocalitySensitive_bitSampling (1 : ℝ) (2 * 1)) hp₂ hp₂₁ hp₁ (by norm_num) hx₀ hnear, ?_⟩
  exact (by norm_num : (9 / 10 : ℝ) ≤ 1 - 1 / 10).trans
    (one_sub_le_toOuterMeasure_queryRepeat_numRepeats_eq_some
      (isLocalitySensitive_bitSampling (1 : ℝ) (2 * 1)) hp₂ hp₂₁ hp₁ (δ := 1 / 10) (by norm_num)
      hx₀ hnear)

/-! ### Failing boundary counterexamples -/

/-- Boundary counterexample A (`c * r = d`, i.e., `p₂ = 0`, dropping `hcr : c * r < |κ|` and
`hp₂ : 0 < p₂`): on `Fin 4 → Bool` with `r = 2`, `c = 2`, `p₁ = 1 / 2`, `p₂ = 0`, and
`P = List.replicate 6 (fun _ => true) ++ [x₀]` (`|P| = 7`), `numHashes 7 0 = 0` hashes zero bits
and `numTables 7 (1 / 2) 0 = 2` (`T = 6`). Every far point collides in table `0`, exhausting
`T = 6` and making `query` return `none` with probability `1 > e⁻¹ + 1 / 3`. -/
example :
    let q : Fin 4 → Bool := fun _ => false
    let y : Fin 4 → Bool := fun _ => true
    let x₀ : Fin 4 → Bool := ![false, false, true, true]
    let P : List (Fin 4 → Bool) := List.replicate 6 y ++ [x₀]
    let p₁ : ℝ := 1 - 2 / Fintype.card (Fin 4)
    let p₂ : ℝ := 1 - 2 * 2 / Fintype.card (Fin 4)
    let k := numHashes P.length p₂
    let L := numTables P.length p₁ p₂
    let μ := PMF.iid (PMF.iid (PMF.uniformOfFintype (Fin 4)) k) L
    let g := andHash (fun i (z : Fin 4 → Bool) => z i) k
    let far : (Fin 4 → Bool) → (Fin 4 → Bool) → Prop :=
      fun x z => 2 * 2 ≤ (hammingDist x z : ℝ)
    (hammingDist x₀ q : ℝ) ≤ 2 ∧ k = 0 ∧ L = 2 ∧
      (μ.toOuterMeasure {s | query g far s (3 * L) P q = none}).toReal = 1 ∧
      Real.exp (-1) + 1 / 3 <
        (μ.toOuterMeasure {s | query g far s (3 * L) P q = none}).toReal := by
  intro q y x₀ P p₁ p₂ k L μ g far
  have hcard : (Fintype.card (Fin 4) : ℝ) = 4 := by simp
  have hp₁ : p₁ = 1 / 2 := by simp only [p₁, hcard]; norm_num
  have hp₂ : p₂ = 0 := by simp only [p₂, hcard]; norm_num
  have hk : k = 0 := by
    change numHashes P.length p₂ = 0
    rw [numHashes, hp₂, div_zero, Real.log_zero, div_zero, Nat.ceil_zero]
  have hL : L = 2 := by
    have hrho : rho p₁ p₂ = 0 := by rw [rho, hp₂, div_zero, Real.log_zero, div_zero]
    change numTables P.length p₁ p₂ = 2
    rw [numTables, hrho, hp₁, Real.rpow_zero]
    norm_num
  have hnear : (hammingDist x₀ q : ℝ) ≤ 2 := by
    norm_num [show hammingDist x₀ q = 2 by decide]
  have hfary : far y q := by norm_num [far, show hammingDist y q = 4 by decide]
  have hall : ∀ s : Fin L → Fin k → Fin 4, query g far s (3 * L) P q = none := by
    intro s
    have hcoll (j : Fin L) (x : Fin 4 → Bool) : g (s j) x = g (s j) q := by
      funext i
      exact (hk ▸ i).elim0
    have hcand : candidates g s P q = (List.finRange L).flatMap fun _ => P := by
      simp only [candidates]
      congr 1
      funext j
      exact List.filter_eq_self.2 fun x _ => decide_eq_true (hcoll j x)
    have htake : (candidates g s P q).take (3 * L) = List.replicate 6 y := by
      have hfin2 : List.finRange 2 = [0, 1] := by decide
      rw [hcand, hL, hfin2]
      simp [P]
    rw [query_eq_none_iff, htake]
    intro x hx
    rw [(List.mem_replicate.1 hx).2]
    exact hfary
  have hprob : (μ.toOuterMeasure {s | query g far s (3 * L) P q = none}).toReal = 1 := by
    have hset : {s : Fin L → Fin k → Fin 4 | query g far s (3 * L) P q = none} = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [hset, (PMF.toOuterMeasure_apply_eq_one_iff μ Set.univ).2 (Set.subset_univ _),
      ENNReal.toReal_one]
  exact ⟨hnear, hk, hL, hprob, by rw [hprob]; exact exp_neg_one_add_one_third_lt_one⟩

/-- Boundary counterexample B (`c = 1`, i.e., `p₁ = p₂`, dropping `hc : 1 < c` and
`hp₂₁ : p₂ < p₁`): on `Fin 8 → Bool` with `r = 1`, `c = 1`, `P = [word₁]`, `q = word₀`, `word₁` is
both near (`hammingDist = 1 ≤ 1`) and far (`1 * 1 ≤ 1`), so `query` returns `none` for every seed
with probability `1 > e⁻¹ + 1 / 3`. -/
example :
    let P : List (Fin 8 → Bool) := [word₁]
    let p₁ : ℝ := 1 - 1 / Fintype.card (Fin 8)
    let k := numHashes P.length p₁
    let L := numTables P.length p₁ p₁
    let μ := PMF.iid (PMF.iid (PMF.uniformOfFintype (Fin 8)) k) L
    let g := andHash (fun i (z : Fin 8 → Bool) => z i) k
    let far : (Fin 8 → Bool) → (Fin 8 → Bool) → Prop :=
      fun x y => 1 * 1 ≤ (hammingDist x y : ℝ)
    (hammingDist word₁ word₀ : ℝ) ≤ 1 ∧
      (μ.toOuterMeasure {s | query g far s (3 * L) P word₀ = none}).toReal = 1 ∧
      Real.exp (-1) + 1 / 3 <
        (μ.toOuterMeasure {s | query g far s (3 * L) P word₀ = none}).toReal := by
  intro P p₁ k L μ g far
  have hdist : (hammingDist word₁ word₀ : ℝ) = 1 := by
    norm_num [show hammingDist word₁ word₀ = 1 by decide]
  have hall : ∀ s : Fin L → Fin k → Fin 8, query g far s (3 * L) P word₀ = none := by
    intro s
    rw [query_eq_none_iff]
    intro x hx
    obtain ⟨hxP, -⟩ := mem_candidates.1 (List.mem_of_mem_take hx)
    rcases List.mem_singleton.1 hxP with rfl
    change (1 : ℝ) * 1 ≤ (hammingDist word₁ word₀ : ℝ)
    linarith
  have hprob : (μ.toOuterMeasure {s | query g far s (3 * L) P word₀ = none}).toReal = 1 := by
    have hset : {s : Fin L → Fin k → Fin 8 | query g far s (3 * L) P word₀ = none} = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [hset, (PMF.toOuterMeasure_apply_eq_one_iff μ Set.univ).2 (Set.subset_univ _),
      ENNReal.toReal_one]
  exact ⟨hdist.le, hprob, by rw [hprob]; exact exp_neg_one_add_one_third_lt_one⟩

end CslibFrontierTests.NearNeighbor
