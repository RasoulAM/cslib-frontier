/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation

/-!
# Client tests for `AdaptiveShrinkageCorrelation`

Concrete strict-`module` client instantiations of:
* `DMFormula.occ`, `DMFormula.sum_occ_eq_leafSize`, and `DMFormula.restrictSimplify`
  (computable evaluation in strict-`module` mode);
* `DMFormula.IsSiblingClean` (both positive and negative witnesses) and `DMFormula.siblingClean`;
* `DMFormula.min_drop_false_add_true_ge` on a sibling-clean 2-leaf formula;
* `card_dmFormula_eval_le` on the 4 single-literal 2-bit Boolean functions (plus `L = 0` boundary);
* `exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr` at `β = 1 / 20`,
  `δ = 1 / 10` (non-explicit one-sided agreement upper bound at sparse lengths `N = n + k * ℓ`
  and super-quadratic `N ^ (9 / 4)` with advantage `2 ^ (-3 ⌊n ^ (1 / 20)⌋₊)`);
* `card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr` at `β = 1 / 4`, `δ = 1 / 4` (one-sided
  agreement upper bound with `IsSmallBias` discharged unconditionally);
* `abs_agree_kaneWilliamsB_sub_half_lt_of_leafSize_lt_exp_corr` at `β = 1 / 20`, `δ = 1 / 10`
  (two-sided correlation bound instantiated concretely on both `Formula.input` and its negation
  `F.not`).
-/

namespace CslibFrontierTests.FormulaAdaptiveShrinkage

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Formula.Hastad Finset Probability
open scoped BigOperators

/-- Variable occurrence counts and computable single-variable restriction on `x₀ ∧ (¬x₀ ∨ x₁)`. -/
example :
    let F : DMFormula 2 := .and (.lit 0 false) (.or (.lit 0 true) (.lit 1 false))
    F.occ 0 = 2 ∧ F.occ 1 = 1 ∧ (∑ v : Fin 2, F.occ v) = 3 ∧
      F.restrictSimplify 0 false = .const false ∧
      F.restrictSimplify 0 true = .lit 1 false ∧
      (F.restrictSimplify 0 true).eval ![false, true] = true ∧
      (F.restrictSimplify 0 true).occ 0 = 0 := by
  intro F
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, DMFormula.occ_restrictSimplify_self F 0 true⟩
  · rw [DMFormula.sum_occ_eq_leafSize]
    simp [F]
  · rw [DMFormula.eval_restrictSimplify]
    simp only [F, DMFormula.eval_and, DMFormula.eval_or, DMFormula.eval_lit]
    decide

/-- Positive and negative `IsSiblingClean` witnesses plus `siblingClean` specification on
`x₀ ∧ (¬x₀ ∨ x₁)`. -/
example :
    let Fclean : DMFormula 2 := .and (.lit 0 false) (.lit 1 false)
    let Fdirty : DMFormula 2 := .and (.lit 0 false) (.or (.lit 0 true) (.lit 1 false))
    let Fconst : DMFormula 2 := .and (.const true) (.lit 0 false)
    Fclean.IsSiblingClean ∧ ¬ Fdirty.IsSiblingClean ∧ ¬ Fconst.IsSiblingClean ∧
      Fdirty.siblingClean.IsSiblingClean ∧
      Fdirty.siblingClean.leafSize ≤ 3 ∧
      Fdirty.siblingClean.occ 0 ≤ 2 ∧
      Fdirty.siblingClean.eval ![true, true] = true ∧
      Fdirty.siblingClean.eval ![true, false] = false := by
  intro Fclean Fdirty Fconst
  refine ⟨?_, ?_, ?_, Fdirty.isSiblingClean_siblingClean,
    (Fdirty.leafSize_siblingClean_le).trans (by simp [Fdirty]),
    (Fdirty.occ_siblingClean_le 0).trans (by rfl), ?_, ?_⟩
  · exact .and (.lit 0 false) (.lit 1 false)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by
        cases h
        decide)
      (fun _ _ h => by
        cases h
        decide)
  · intro h
    dsimp only [Fdirty] at h
    cases h with
    | and _ _ _ _ hdisj _ =>
      have h0 := hdisj 0 false rfl
      have h1 : (DMFormula.or (.lit 0 true) (.lit 1 false) : DMFormula 2).occ 0 = 1 := rfl
      rw [h1] at h0
      cases h0
  · intro h
    dsimp only [Fconst] at h
    cases h with
    | and _ _ hnc _ _ _ => exact hnc true rfl
  · rw [DMFormula.eval_siblingClean]
    simp only [Fdirty, DMFormula.eval_and, DMFormula.eval_or, DMFormula.eval_lit]
    decide
  · rw [DMFormula.eval_siblingClean]
    simp only [Fdirty, DMFormula.eval_and, DMFormula.eval_or, DMFormula.eval_lit]
    decide

/-- Pointwise truncated Subbotovskaya drop lemma on the sibling-clean 2-leaf formula `x₀ ∧ x₁`. -/
example :
    let F : DMFormula 2 := .and (.lit 0 false) (.lit 1 false)
    3 ≤ min (F.leafSize - (F.restrictSimplify 0 false).leafSize) 2 +
        min (F.leafSize - (F.restrictSimplify 0 true).leafSize) 2 := by
  intro F
  have hc : F.IsSiblingClean :=
    .and (.lit 0 false) (.lit 1 false)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by
        cases h
        decide)
      (fun _ _ h => by
        cases h
        decide)
  have hocc : F.occ 0 = 1 := rfl
  have hdrop := DMFormula.min_drop_false_add_true_ge hc (by simp [F]) 0
  rwa [hocc] at hdrop

/-- Prefix-free Polish formula counting bound on the 4 single-literal 2-bit Boolean functions and
on the `L = 0` constant-function boundary. -/
example :
    let S : Finset (BooleanFunction 2) :=
      {(fun x => x 0), (fun x => !x 0), (fun x => x 1), (fun x => !x 1)}
    let Sc : Finset (BooleanFunction 2) := {(fun _ => false), (fun _ => true)}
    S.card ≤ 2 ^ (1 * (4 + Nat.clog 2 2) + 2) ∧ Sc.card ≤ 2 ^ (0 * (4 + Nat.clog 2 2) + 2) := by
  intro S Sc
  refine ⟨card_dmFormula_eval_le 2 1 S fun f hf => ?_, card_dmFormula_eval_le 2 0 Sc fun f hf => ?_⟩
  · simp only [S, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨.lit 0 false, by simp, funext fun x => by simp⟩
    · exact ⟨.lit 0 true, by simp, funext fun x => by simp⟩
    · exact ⟨.lit 1 false, by simp, funext fun x => by simp⟩
    · exact ⟨.lit 1 true, by simp, funext fun x => by simp⟩
  · simp only [Sc, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨.const false, by simp, funext fun x => by simp⟩
    · exact ⟨.const true, by simp, funext fun x => by simp⟩

/-- Unconditional non-explicit super-quadratic one-sided agreement upper bound for canonical De
Morgan `Formula signature` at sparse input lengths `N = n + k * ℓ`: leaf size `< N ^ (9 / 4)`
(witnessed concretely by `Formula.const false`) implies agreement `< 1 / 2 + 2 ^ (-3 ⌊n ^ (1/20)⌋₊)`
with `kaneWilliamsB`, retaining `IsSmallBias` on `r_rows`. -/
example :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      let r := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
      let k := 16 * r
      let ℓ := n / k
      ∃ r_rows : BitString k → BitString n,
        IsSmallBias ((1 / 2) ^ (7 * r)) ((PMF.uniformOfFintype (BitString k)).map r_rows) ∧
        (#{w | (Formula.const false :
            Cslib.Circuits.Formula signature (n + k * ℓ)).eval interpretation w =
            kaneWilliamsB r_rows ℓ w} : ℝ) <
          (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + k * ℓ) ∧
        ∀ F : Cslib.Circuits.Formula signature (n + k * ℓ),
          (F.leafSize : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (9 / 4 : ℝ) →
          (#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) <
            (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + k * ℓ) := by
  obtain ⟨n₀, h⟩ := exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr
    (β := 1 / 20) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max n₀ 1, fun {n} hn => ?_⟩
  obtain ⟨r_rows, hrows, hF⟩ := h (le_trans (le_max_left _ _) hn) rfl rfl rfl
  have h94 : (5 / 2 : ℝ) - 3 * (1 / 20) - 1 / 10 = 9 / 4 := by norm_num
  have hall : ∀ F : Cslib.Circuits.Formula signature (n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
        (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊))),
      (F.leafSize : ℝ) < ((n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
        (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)) : ℕ) : ℝ) ^ (9 / 4 : ℝ) →
      (#{w | F.eval interpretation w =
        kaneWilliamsB r_rows (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)) w} : ℝ) <
        (1 / 2 + (1 / 2 : ℝ) ^ (3 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)) *
          (2 : ℝ) ^ (n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
            (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊))) :=
    fun F hL => hF F (by rw [h94]; exact hL)
  refine ⟨r_rows, hrows, hall (Formula.const false) ?_, hall⟩
  rw [Formula.leafSize_const, Nat.cast_zero]
  have hpos : (0 : ℝ) < ((n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
      (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)) : ℕ) : ℝ) := by
    have : 0 < n := le_trans (le_max_right n₀ 1) hn
    exact_mod_cast (by omega : 0 < n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
      (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)))
  exact Real.rpow_pos_of_pos hpos _

/-- Non-explicit one-sided agreement upper bound for canonical `Formula signature` at sparse
lengths `N = n + k * ℓ` with `β = 1 / 4`, `δ = 1 / 4` (`N ^ (3 / 2)` at advantage
`2 ^ (-3 ⌊n ^ (1 / 4)⌋₊)`), retaining `IsSmallBias` on `r_rows` and instantiating
`Formula.const false`. -/
example :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      let r := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let k := 16 * r
      let ℓ := n / k
      ∃ r_rows : BitString k → BitString n,
        IsSmallBias ((1 / 2) ^ (7 * r)) ((PMF.uniformOfFintype (BitString k)).map r_rows) ∧
        (#{w | (Formula.const false :
            Cslib.Circuits.Formula signature (n + k * ℓ)).eval interpretation w =
            kaneWilliamsB r_rows ℓ w} : ℝ) <
          (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + k * ℓ) ∧
        ∀ F : Cslib.Circuits.Formula signature (n + k * ℓ),
          (F.leafSize : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (3 / 2 : ℝ) →
          (#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) <
            (1 / 2 + (1 / 2 : ℝ) ^ (3 * r)) * (2 : ℝ) ^ (n + k * ℓ) := by
  obtain ⟨n₁, h1⟩ := card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr
    (β := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₂, h2⟩ := exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr
    (β := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max (max n₁ n₂) 1, fun {n} hn => ?_⟩
  obtain ⟨r_rows, hrows, -⟩ :=
    h2 (le_trans (le_max_right n₁ n₂) (le_trans (le_max_left _ _) hn)) rfl rfl rfl
  have h32 : (5 / 2 : ℝ) - 3 * (1 / 4) - 1 / 4 = 3 / 2 := by norm_num
  have hall : ∀ F : Cslib.Circuits.Formula signature (n + 16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ *
        (n / (16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊))),
      (F.leafSize : ℝ) < ((n + 16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ *
        (n / (16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊)) : ℕ) : ℝ) ^ (3 / 2 : ℝ) →
      (#{w | F.eval interpretation w =
        kaneWilliamsB r_rows (n / (16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊)) w} : ℝ) <
        (1 / 2 + (1 / 2 : ℝ) ^ (3 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊)) *
          (2 : ℝ) ^ (n + 16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ *
            (n / (16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊))) :=
    fun F hL => h1 (le_trans (le_max_left n₁ n₂) (le_trans (le_max_left _ _) hn))
      rfl rfl rfl r_rows hrows F (by rw [h32]; exact hL)
  refine ⟨r_rows, hrows, hall (Formula.const false) ?_, hall⟩
  rw [Formula.leafSize_const, Nat.cast_zero]
  have hpos : (0 : ℝ) < ((n + 16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ *
      (n / (16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊)) : ℕ) : ℝ) := by
    have : 0 < n := le_trans (le_max_right _ 1) hn
    exact_mod_cast (by omega : 0 < n + 16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ *
      (n / (16 * ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊)))
  exact Real.rpow_pos_of_pos hpos _

/-- Two-sided non-explicit correlation corollary at sparse lengths `N = n + k * ℓ` (`β = 1 / 20`,
`δ = 1 / 10`, leaf size `< N ^ (9 / 4)`), instantiated concretely on both a single-input formula
`F := Formula.input ⟨0, ...⟩` and its negation `F.not` (preserving `leafSize = 1`). -/
example :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      let r := ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊
      let k := 16 * r
      let ℓ := n / k
      ∃ r_rows : BitString k → BitString n,
        IsSmallBias ((1 / 2) ^ (7 * r)) ((PMF.uniformOfFintype (BitString k)).map r_rows) ∧
        (∃ F : Cslib.Circuits.Formula signature (n + k * ℓ),
          F.leafSize = 1 ∧ F.not.leafSize = 1 ∧
          |(#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) /
              (2 : ℝ) ^ (n + k * ℓ) - 1 / 2| < (1 / 2 : ℝ) ^ (3 * r) ∧
          |(#{w | F.not.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) /
              (2 : ℝ) ^ (n + k * ℓ) - 1 / 2| < (1 / 2 : ℝ) ^ (3 * r)) ∧
        ∀ F : Cslib.Circuits.Formula signature (n + k * ℓ),
          (F.leafSize : ℝ) < ((n + k * ℓ : ℕ) : ℝ) ^ (9 / 4 : ℝ) →
          |(#{w | F.eval interpretation w = kaneWilliamsB r_rows ℓ w} : ℝ) /
              (2 : ℝ) ^ (n + k * ℓ) - 1 / 2| <
            (1 / 2 : ℝ) ^ (3 * r) := by
  obtain ⟨n₁, h1⟩ := abs_agree_kaneWilliamsB_sub_half_lt_of_leafSize_lt_exp_corr
    (β := 1 / 20) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₂, h2⟩ := exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr
    (β := 1 / 20) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max (max n₁ n₂) 2, fun {n} hn => ?_⟩
  obtain ⟨r_rows, hrows, -⟩ :=
    h2 (le_trans (le_max_right n₁ n₂) (le_trans (le_max_left _ _) hn)) rfl rfl rfl
  have h94 : (5 / 2 : ℝ) - 3 * (1 / 20) - 1 / 10 = 9 / 4 := by norm_num
  have hall : ∀ F : Cslib.Circuits.Formula signature (n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
        (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊))),
      (F.leafSize : ℝ) < ((n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
        (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)) : ℕ) : ℝ) ^ (9 / 4 : ℝ) →
      |(#{w | F.eval interpretation w =
        kaneWilliamsB r_rows (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)) w} : ℝ) /
          (2 : ℝ) ^ (n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
            (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊))) - 1 / 2| <
        (1 / 2 : ℝ) ^ (3 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊) :=
    fun F hL => h1 (le_trans (le_max_left n₁ n₂) (le_trans (le_max_left _ _) hn))
      rfl rfl rfl r_rows hrows F (h94 ▸ hL)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ 2) hn
  let F0 : Cslib.Circuits.Formula signature (n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
      (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊))) :=
    Formula.input ⟨0, by omega⟩
  have h1lt : (1 : ℝ) < ((n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
      (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)) : ℕ) : ℝ) ^ (9 / 4 : ℝ) :=
    Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n + 16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊ *
      (n / (16 * ⌊(n : ℝ) ^ (1 / 20 : ℝ)⌋₊)))) (by norm_num)
  have hF0_sz : F0.leafSize = 1 := rfl
  have hF0_not_sz : F0.not.leafSize = 1 := by rw [Formula.leafSize_not, hF0_sz]
  refine ⟨r_rows, hrows, ⟨F0, hF0_sz, hF0_not_sz, hall F0 (by simpa [hF0_sz] using h1lt),
    hall F0.not (by simpa [hF0_not_sz] using h1lt)⟩, hall⟩

end CslibFrontierTests.FormulaAdaptiveShrinkage
