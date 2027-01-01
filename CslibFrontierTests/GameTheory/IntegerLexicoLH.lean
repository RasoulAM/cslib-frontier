/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Bimatrix.LexicoLemkeHowson
import CslibFrontier.GameTheory.Bimatrix.SymmetricLemkeHowson

set_option linter.privateModule false

/-!
# Checked tests for exact integer pivoting and lexicographic Lemke–Howson

Non-vacuous checked witnesses exercising `IntegerTableau` and `LexicoLemkeHowson` against
[vonStengel2007], Sections 3.5–3.6 and Exercises 3.7–3.10:

1. **Integer tableau pivoting on game (3.3)** ([vonStengel2007], eqs. (3.11)–(3.16), Exercise 3.8):
   reproduces exact intermediate tableaux (3.13) (`detVal = 6`) and (3.16) (`detVal = 16`), exact
   divisibility, and exact involution back to (3.11).
2. **Exercise 3.7 (p. 78)**: traces integer pivoting on player 2's system `r + A y = 1` for (3.3),
   obtaining vertex `p = (0, 1/6)` and then `q = (1/12, 1/6)`, matching `lexLHRun` for missing
   label `1` (`k = 2` in 1-based numbering) returning `((0, 1/3, 2/3), (1/3, 2/3))`.
3. **Exercise 3.9 (p. 78) on degenerate game (3.18)**: verifies degeneracy of `(3.18)`, proves the
   algebraic failure of naive Lemke–Howson at `(a, p)` when label `5` is dropped first, and checks
   that `lexLHRun` terminates with exact rational Nash equilibria for all five missing labels.
4. **Exercise 3.10 (p. 78) and arbitrary rational games**: checks `lexLHOfInt` on the maximally
   degenerate zero game `0` and `lexLHOfRat` on a signed rational Matching Pennies game.
-/


namespace CslibFrontierTests.GameTheory.IntegerLexicoLH

open Cslib.Algorithms.Lean.Simplex Cslib.GameTheory Cslib.GameTheory.BimatrixGame Matrix

/-! ### 1. Integer pivoting trace (3.11)–(3.16) and Exercise 3.7 on game (3.3) -/

/-- Payoff matrix `A` of von Stengel's `3 × 2` game (3.3). -/
abbrev stengelA : Matrix (Fin 3) (Fin 2) ℤ := !![3, 3; 2, 5; 0, 6]

/-- Payoff matrix `B` of von Stengel's `3 × 2` game (3.3). -/
abbrev stengelB : Matrix (Fin 3) (Fin 2) ℤ := !![3, 2; 2, 6; 3, 1]

/-- Initial tableau (3.11) for `Bᵀ x + s = 1`. -/
abbrev tabP0 : IntegerTableau 2 (Fin 3 ⊕ Fin 2) :=
  IntegerTableau.init (lexLHMatP stengelB) 1 Sum.inr

/-- Tableau (3.13) after entering `x_2` (`Sum.inl 1`) and leaving `s_5` (`row 1`). -/
abbrev tabP1 : IntegerTableau 2 (Fin 3 ⊕ Fin 2) := tabP0.pivot 1 (.inl 1)

/-- Tableau (3.16) after entering `x_3` (`Sum.inl 2`) and leaving `s_4` (`row 0`). -/
abbrev tabP2 : IntegerTableau 2 (Fin 3 ⊕ Fin 2) := tabP1.pivot 0 (.inl 2)

/-- Exact match with tableau (3.13) (`detVal = 6`, rows `14 x₁ + 16 x₃ + 6 s₄ - 2 s₅ = 4` and
`2 x₁ + 6 x₂ + x₃ + s₅ = 1`). -/
theorem stengel_tableau_313 :
    tabP0.lexMinRatioRow? Sum.inr (.inl 1) = some 1 ∧
      tabP1.detVal = 6 ∧
      tabP1.rhs 0 = 4 ∧ tabP1.rhs 1 = 1 ∧
      tabP1.mat 0 (.inl 0) = 14 ∧ tabP1.mat 0 (.inl 1) = 0 ∧ tabP1.mat 0 (.inl 2) = 16 ∧
      tabP1.mat 0 (.inr 0) = 6 ∧ tabP1.mat 0 (.inr 1) = -2 ∧
      tabP1.mat 1 (.inl 0) = 2 ∧ tabP1.mat 1 (.inl 1) = 6 ∧ tabP1.mat 1 (.inl 2) = 1 ∧
      tabP1.mat 1 (.inr 0) = 0 ∧ tabP1.mat 1 (.inr 1) = 1 := by
  decide

/-- Exact match with tableau (3.16) (`detVal = 16`, rows `14 x₁ + 16 x₃ + 6 s₄ - 2 s₅ = 4` and
`3 x₁ + 16 x₂ - s₄ + 3 s₅ = 2`, basic solution `x = (0, 1/8, 1/4)`). -/
theorem stengel_tableau_316 :
    tabP1.lexMinRatioRow? Sum.inr (.inl 2) = some 0 ∧
      tabP2.detVal = 16 ∧
      tabP2.rhs 0 = 4 ∧ tabP2.rhs 1 = 2 ∧
      tabP2.mat 0 (.inl 0) = 14 ∧ tabP2.mat 0 (.inl 1) = 0 ∧ tabP2.mat 0 (.inl 2) = 16 ∧
      tabP2.mat 0 (.inr 0) = 6 ∧ tabP2.mat 0 (.inr 1) = -2 ∧
      tabP2.mat 1 (.inl 0) = 3 ∧ tabP2.mat 1 (.inl 1) = 16 ∧ tabP2.mat 1 (.inl 2) = 0 ∧
      tabP2.mat 1 (.inr 0) = -1 ∧ tabP2.mat 1 (.inr 1) = 3 ∧
      tabP2.basicSolRat (.inl 0) = 0 ∧
      tabP2.basicSolRat (.inl 1) = 1 / 8 ∧
      tabP2.basicSolRat (.inl 2) = 1 / 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · have hf :
        ((List.finRange 2).find? fun i => decide (tabP2.basis i = .inl 0)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  · have hf :
        ((List.finRange 2).find? fun i => decide (tabP2.basis i = .inl 1)) = some 1 := by decide
    have hr : tabP2.rhs 1 = 2 := by decide
    have hd : tabP2.detVal = 16 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  · have hf :
        ((List.finRange 2).find? fun i => decide (tabP2.basis i = .inl 2)) = some 0 := by decide
    have hr : tabP2.rhs 0 = 4 := by decide
    have hd : tabP2.detVal = 16 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num

/-- Concrete check of `lexPivot_involutive`: pivoting `s_5` back into (3.13) restores (3.11). -/
theorem stengel_pivot_involution :
    tabP1.lexMinRatioRow? Sum.inr (.inr 1) = some 1 ∧
      tabP1.pivot 1 (.inr 1) = tabP0 := by
  have h0 : tabP0.IsValid (lexLHMatP stengelB) 1 :=
    IntegerTableau.isValid_init (lexLHMatP_submatrix_inr stengelB)
  have hlex0 : tabP0.IsLexFeasible Sum.inr :=
    IntegerTableau.isLexFeasible_init (lexLHMatP_submatrix_inr stengelB) (fun _ => zero_le_one)
  exact h0.lexPivot_involutive (lexLHMatP_submatrix_inr stengelB) hlex0 (.inl 1)
    stengel_tableau_313.1

/-- **Exercise 3.7** ([vonStengel2007], p. 78): integer pivoting on `r + A y = 1` for game (3.3),
entering `y_5` (`Sum.inr 1`) to reach vertex `p = (0, 1/6)` and then entering `y_4` (`Sum.inr 0`)
to reach vertex `q = (1/12, 1/6)`. -/
abbrev tabQ0 : IntegerTableau 3 (Fin 3 ⊕ Fin 2) :=
  IntegerTableau.init (lexLHMatQ stengelA) 1 Sum.inl

abbrev tabQ1 : IntegerTableau 3 (Fin 3 ⊕ Fin 2) := tabQ0.pivot 2 (.inr 1)

abbrev tabQ2 : IntegerTableau 3 (Fin 3 ⊕ Fin 2) := tabQ1.pivot 1 (.inr 0)

theorem exercise_3_7_trace_Q :
    tabQ0.lexMinRatioRow? Sum.inl (.inr 1) = some 2 ∧
      tabQ1.detVal = 6 ∧
      tabQ1.basicSolRat (.inr 0) = 0 ∧ tabQ1.basicSolRat (.inr 1) = 1 / 6 ∧
      tabQ1.lexMinRatioRow? Sum.inl (.inr 0) = some 1 ∧
      tabQ2.detVal = 12 ∧
      tabQ2.basicSolRat (.inr 0) = 1 / 12 ∧ tabQ2.basicSolRat (.inr 1) = 1 / 6 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · have hf :
        ((List.finRange 3).find? fun i => decide (tabQ1.basis i = .inr 0)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  · have hf :
        ((List.finRange 3).find? fun i => decide (tabQ1.basis i = .inr 1)) = some 2 := by decide
    have hr : tabQ1.rhs 2 = 1 := by decide
    have hd : tabQ1.detVal = 6 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  · have hf :
        ((List.finRange 3).find? fun i => decide (tabQ2.basis i = .inr 0)) = some 1 := by decide
    have hr : tabQ2.rhs 1 = 1 := by decide
    have hd : tabQ2.detVal = 12 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  · have hf :
        ((List.finRange 3).find? fun i => decide (tabQ2.basis i = .inr 1)) = some 2 := by decide
    have hr : tabQ2.rhs 2 = 2 := by decide
    have hd : tabQ2.detVal = 12 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num

/-- Standalone `lexLHTableaux` and `lexLHRun` on game (3.3): missing label `2` (`Sum.inl 1`)
reaches `(tabP2, tabQ2)` and rescales to `((0, 1/3, 2/3), (1/3, 2/3))`, while missing label `1`
(`Sum.inl 0`) reaches the pure equilibrium `((1, 0, 0), (1, 0))`. -/
theorem stengel_lexLHTableaux_label1 :
    lexLHTableaux stengelA stengelB (.inl 1) = some (tabP2, tabQ2) := by
  have h1 : tabP0.lexMinRatioRow? Sum.inr (.inl 1) = some 1 := by decide
  have h2 : tabQ0.lexMinRatioRow? Sum.inl (.inr 1) = some 2 := by decide
  have h3 : tabP1.lexMinRatioRow? Sum.inr (.inl 2) = some 0 := by decide
  have h4 : tabQ1.lexMinRatioRow? Sum.inl (.inr 0) = some 1 := by decide
  have hb1 : tabP0.basis 1 = .inr 1 := by decide
  have hb2 : tabQ0.basis 2 = .inl 2 := by decide
  have hb3 : tabP1.basis 0 = .inr 0 := by decide
  have hb4 : tabQ1.basis 1 = .inl 1 := by decide
  change lexLHLoop (.inl 1) 101 tabP0 tabQ0 false (.inl 1) = some (tabP2, tabQ2)
  rw [lexLHLoop, h1]; dsimp only; rw [hb1, ite_eq_right (by decide)]
  rw [lexLHLoop, h2]; dsimp only; rw [hb2, ite_eq_right (by decide)]
  rw [lexLHLoop, h3]; dsimp only; rw [hb3, ite_eq_right (by decide)]
  rw [lexLHLoop, h4]; dsimp only; rw [hb4, ite_eq_left rfl]

theorem stengel_lexLHRun_label1 :
    lexLHRun stengelA stengelB (.inl 1) = some (![0, 1 / 3, 2 / 3], ![1 / 3, 2 / 3]) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hx0, hx1, hx2⟩ := stengel_tableau_316
  obtain ⟨-, -, -, -, -, -, hy0, hy1⟩ := exercise_3_7_trace_Q
  rw [lexLHRun, stengel_lexLHTableaux_label1, Option.map_some]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;>
      dsimp only [extractRatStrategies] <;>
      norm_num [Fin.sum_univ_three, hx0, hx1, hx2]
  · fin_cases j <;>
      dsimp only [extractRatStrategies] <;>
      norm_num [Fin.sum_univ_two, hy0, hy1]

theorem stengel_lexLHRun_label0 :
    lexLHRun stengelA stengelB (.inl 0) = some (![1, 0, 0], ![1, 0]) := by
  have h1 : tabP0.lexMinRatioRow? Sum.inr (.inl 0) = some 0 := by decide
  have hb1 : tabP0.basis 0 = .inr 0 := by decide
  have h2 : tabQ0.lexMinRatioRow? Sum.inl (.inr 0) = some 0 := by decide
  have hb2 : tabQ0.basis 0 = .inl 0 := by decide
  have htab : lexLHTableaux stengelA stengelB (.inl 0) =
      some (tabP0.pivot 0 (.inl 0), tabQ0.pivot 0 (.inr 0)) := by
    change lexLHLoop (.inl 0) 101 tabP0 tabQ0 false (.inl 0) = _
    rw [lexLHLoop, h1]; dsimp only; rw [hb1, ite_eq_right (by decide)]
    rw [lexLHLoop, h2]; dsimp only; rw [hb2, ite_eq_left rfl]
  have hx0 : (tabP0.pivot 0 (.inl 0)).basicSolRat (.inl 0) = 1 / 3 := by
    have hf : ((List.finRange 2).find? fun i =>
        decide ((tabP0.pivot 0 (.inl 0)).basis i = .inl 0)) = some 0 := by decide
    have hr : (tabP0.pivot 0 (.inl 0)).rhs 0 = 1 := by decide
    have hd : (tabP0.pivot 0 (.inl 0)).detVal = 3 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  have hx1 : (tabP0.pivot 0 (.inl 0)).basicSolRat (.inl 1) = 0 := by
    have hf : ((List.finRange 2).find? fun i =>
        decide ((tabP0.pivot 0 (.inl 0)).basis i = .inl 1)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  have hx2 : (tabP0.pivot 0 (.inl 0)).basicSolRat (.inl 2) = 0 := by
    have hf : ((List.finRange 2).find? fun i =>
        decide ((tabP0.pivot 0 (.inl 0)).basis i = .inl 2)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  have hy0 : (tabQ0.pivot 0 (.inr 0)).basicSolRat (.inr 0) = 1 / 3 := by
    have hf : ((List.finRange 3).find? fun i =>
        decide ((tabQ0.pivot 0 (.inr 0)).basis i = .inr 0)) = some 0 := by decide
    have hr : (tabQ0.pivot 0 (.inr 0)).rhs 0 = 1 := by decide
    have hd : (tabQ0.pivot 0 (.inr 0)).detVal = 3 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  have hy1 : (tabQ0.pivot 0 (.inr 0)).basicSolRat (.inr 1) = 0 := by
    have hf : ((List.finRange 3).find? fun i =>
        decide ((tabQ0.pivot 0 (.inr 0)).basis i = .inr 1)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  rw [lexLHRun, htab, Option.map_some]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;>
      dsimp only [extractRatStrategies] <;>
      norm_num [Fin.sum_univ_three, hx0, hx1, hx2]
  · fin_cases j <;>
      dsimp only [extractRatStrategies] <;>
      norm_num [Fin.sum_univ_two, hy0, hy1]

/-! ### 2. Exercise 3.9: degenerate game (3.18) and naive LH failure vs. lexicographic LH -/

/-- Payoff matrix `B` of the degenerate `3 × 2` game (3.18) (`b₁₅ = 3` instead of `2`). -/
abbrev degenB : Matrix (Fin 3) (Fin 2) ℤ := !![3, 3; 2, 6; 3, 1]

/-- Real bimatrix game (3.18). -/
def degenGame : BimatrixGame (Fin 3) (Fin 2) :=
  ⟨stengelA.map Int.cast, degenB.map Int.cast⟩

/-- Game (3.18) is degenerate: playing pure row `0` makes player 2 indifferent between both columns
(`3 = 3`), giving `2 > 1` pure best responses. -/
theorem degenGame_not_isNondegenerate : ¬ degenGame.IsNondegenerate := by
  intro hnd
  have h1 := (isNondegenerate_iff.1 hnd).1 (Pi.single 0 1) (isMixedStrategy_single 0)
  have hall : {j | degenGame.IsPureBestResponse₂ (Pi.single (0 : Fin 3) (1 : ℝ)) j} = Set.univ :=
    Set.eq_univ_of_forall fun j => isPureBestResponse₂_iff.2 fun j' => by
      fin_cases j <;> fin_cases j' <;>
        norm_num [degenGame, degenB, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hsupp : Function.support (Pi.single (0 : Fin 3) (1 : ℝ)) = {0} :=
    Pi.support_single_of_ne one_ne_zero
  rw [hall, hsupp, Set.ncard_univ, Set.ncard_singleton, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h1
  omega

/-- **Exercise 3.9** ([vonStengel2007], pp. 65–66, 78): in game (3.18), vertex `a = (1/3, 0, 0)` of
`P` carries four labels `{2, 3, 4, 5}` (degeneracy). If naive LH for missing label `1` (`Sum.inl 0`)
drops label `5` (`Sum.inr 1`) in `Q` to reach `p = (0, 1/6)` (labels `{3, 4}`), then label `3`
(`Sum.inl 2`) is duplicate, yet neither edge of `P` leaving `a` off facet `3` — towards
`d = (0, 1/8, 1/4)` or `e = (0, 0, 1/3)` — yields a `1`-almost completely labelled pair with `p`
(label `2` = `Sum.inl 1` is missing at `(d, p)` and label `5` = `Sum.inr 1` is missing at `(e, p)`).
-/
theorem exercise_3_9_naive_lh_fails :
    let a : Fin 3 → ℝ := ![1 / 3, 0, 0]
    let d : Fin 3 → ℝ := ![0, 1 / 8, 1 / 4]
    let e : Fin 3 → ℝ := ![0, 0, 1 / 3]
    let p : Fin 2 → ℝ := ![0, 1 / 6]
    (Sum.inl 1 ∈ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) a ∧
     Sum.inl 2 ∈ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) a ∧
     Sum.inr 0 ∈ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) a ∧
     Sum.inr 1 ∈ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) a) ∧
    (Sum.inl 1 ∉ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) d ∧
     Sum.inl 1 ∉ tightRows degenGame.matQ (rhsQ (Fin 3) (Fin 2)) p) ∧
    (Sum.inr 1 ∉ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) e ∧
     Sum.inr 1 ∉ tightRows degenGame.matQ (rhsQ (Fin 3) (Fin 2)) p) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.mem_tightRows, matP_mulVec_inl, matP_mulVec_inr, matQ_mulVec_inl,
      matQ_mulVec_inr, rhsP_inl, rhsP_inr, rhsQ_inl, rhsQ_inr] <;>
    norm_num [degenGame, stengelA, degenB, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three]

/-- In contrast, lexicographic integer Lemke–Howson (`lexLHRun`) resolves degeneracy on (3.18) and
terminates with an exact rational Nash equilibrium for every missing label `k : Fin 3 ⊕ Fin 2`. -/
theorem degen318_lexLHRun_all_labels (k : Fin 3 ⊕ Fin 2) :
    ∃ x y, lexLHRun stengelA degenB k = some (x, y) ∧
      degenGame.IsNash (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) := by
  refine lexLHRun_isNash (A := stengelA) (B := degenB)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun j => by fin_cases j <;> exact ⟨0, by decide⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> exact ⟨0, by decide⟩) k

/-- Concrete evaluation of `lexLHTableaux` and `lexLHRun` on degenerate game (3.18) for missing
label `1` (`Sum.inl 0`): lexicographic tie-breaking cleanly reaches an exact Nash equilibrium. -/
theorem degen318_lexLHRun_label0 :
    (lexLHTableaux stengelA degenB (.inl 0)).isSome = true := by
  decide

/-! ### 3. Exercise 3.10: maximally degenerate zero game and signed rational Matching Pennies -/

/-- `lexLHOfInt` succeeds on the maximally degenerate `2 × 2` zero game. -/
theorem zeroGame_lexLHOfInt :
    ∃ x y, lexLHOfInt (0 : Matrix (Fin 2) (Fin 2) ℤ) 0 (.inl 0) = some (x, y) ∧
      (BimatrixGame.mk ((0 : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)
        ((0 : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) :=
  lexLHOfInt_isNash 0 0 (.inl 0)

/-- Signed rational Matching Pennies with non-integer and negative payoffs. -/
abbrev ratPenniesA : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, -1 / 3; -1 / 3, 1 / 2]
abbrev ratPenniesB : Matrix (Fin 2) (Fin 2) ℚ := !![-1 / 2, 1 / 3; 1 / 3, -1 / 2]

/-- `lexLHOfRat` clears denominators, shifts positive, and terminates with an exact rational Nash
equilibrium of signed rational Matching Pennies. -/
theorem ratPennies_lexLHOfRat :
    ∃ x y, lexLHOfRat ratPenniesA ratPenniesB (.inl 0) = some (x, y) ∧
      (BimatrixGame.mk (ratPenniesA.map Rat.cast) (ratPenniesB.map Rat.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) :=
  lexLHOfRat_isNash ratPenniesA ratPenniesB (.inl 0)

end CslibFrontierTests.GameTheory.IntegerLexicoLH

/-!
# Client tests for `CslibFrontier.GameTheory.Bimatrix.SymmetricLemkeHowson`

Exercises the single-polytope symmetric Lemke–Howson API on:
1. **Example 2.2 / Figure 2.1** ([Papadimitriou2007], pp. 30–31 and 35–36): the `3 × 3` symmetric
   game `A = !![0, 3, 0; 0, 0, 3; 2, 2, 2]`, verifying boundedness (despite zero entries),
   complete representation of `z* = (0, 1/6, 1/3)`, symmetric Nash equilibrium `(0, 1/3, 2/3)`,
   and nondegeneracy of `P`.
2. **Diagonal identity boundary test** (`A = I₂`): exercises the subtle boundary where `VertexAdj`
   holds between `(0, 0)` and `(1, 0)` (both completely represented), yet dropping label `0`
   immediately re-enters label `0`, so `(0, 0)` and `(1, 0)` are *not* adjacent in
   `symLHGraph G 1`, preserving degree `1` at the origin.
-/


namespace CslibFrontierTests.GameTheory.SymmetricLemkeHowson

open Cslib.GameTheory Cslib.GameTheory.BimatrixGame Finset Matrix

/-! ### Example 2.2 / Figure 2.1 (`A = [[0, 3, 0], [0, 0, 3], [2, 2, 2]]`) -/

/-- The `3 × 3` symmetric game of [Papadimitriou2007], Example 2.2 (p. 30) and Figure 2.1 (p. 35).
-/
def example22Game : BimatrixGame (Fin 3) (Fin 3) :=
  ofSymmetric !![(0 : ℝ), 3, 0; 0, 0, 3; 2, 2, 2]

theorem example22Game_isSymmetric : example22Game.IsSymmetric :=
  isSymmetric_ofSymmetric _

theorem example22Game_nonneg (i j : Fin 3) : 0 ≤ example22Game.A i j := by
  fin_cases i <;> fin_cases j <;> norm_num [example22Game]

theorem example22Game_noZeroCol (j : Fin 3) : ∃ i : Fin 3, 0 < example22Game.A i j := by
  exact ⟨2, by fin_cases j <;> norm_num [example22Game]⟩

/-- The completely represented vertex `z* = (0, 1/6, 1/3)` of Figure 2.1 (p. 35). -/
noncomputable def example22Vertex : Fin 3 → ℝ := ![0, 1 / 6, 1 / 3]

theorem example22Vertex_feasible :
    example22Game.matP *ᵥ example22Vertex ≤ rhsP (Fin 3) (Fin 3) := by
  rw [example22Game_isSymmetric.matP_mulVec_le_iff]
  refine ⟨fun i => by fin_cases i <;> norm_num [example22Vertex], fun i => ?_⟩
  fin_cases i <;>
    simp [example22Game, example22Vertex, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

theorem example22Vertex_symCompletelyLabeled :
    SymCompletelyLabeled example22Game example22Vertex := by
  intro i
  rw [symRepresented_iff_of_isSymmetric example22Game_isSymmetric]
  fin_cases i
  · exact .inl (by simp [example22Vertex])
  · exact .inr (by
      simp [example22Game, example22Vertex, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  · exact .inr (by
      simp [example22Game, example22Vertex, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num)

theorem example22_symNash :
    example22Game.IsSymmetricNash ![0, 1 / 3, 2 / 3] := by
  have hne : example22Vertex ≠ 0 := fun h => by
    have := congrFun h 2
    norm_num [example22Vertex] at this
  have h := example22Game_isSymmetric.isSymmetricNash_of_symCompletelyLabeled
    example22Vertex_feasible hne example22Vertex_symCompletelyLabeled
  convert h using 1
  funext i
  fin_cases i <;>
    simp [example22Vertex, Fin.sum_univ_three] <;>
    norm_num

/-! ### Boundary witness: diagonal `2 × 2` identity game -/

/-- The `2 × 2` diagonal symmetric game `A = I₂`, whose polytope `P = [0, 1]²` has four
completely represented vertices `(0, 0), (1, 0), (0, 1), (1, 1)`. -/
def diag2Game : BimatrixGame (Fin 2) (Fin 2) :=
  ofSymmetric !![(1 : ℝ), 0; 0, 1]

theorem diag2Game_isSymmetric : diag2Game.IsSymmetric :=
  isSymmetric_ofSymmetric _

theorem diag2Game_isNondegenerateSystem :
    IsNondegenerateSystem diag2Game.matP (rhsP (Fin 2) (Fin 2)) := by
  rw [isNondegenerateSystem_iff]
  intro z hz
  obtain ⟨hnn, hAz⟩ := diag2Game_isSymmetric.matP_mulVec_le_iff.1 hz
  have hcard : ∀ i : Fin 2, ¬ (.inl i ∈ tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) z ∧
      .inr i ∈ tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) z) := by
    intro i ⟨hL, hR⟩
    rw [inl_mem_tightRows_matP] at hL
    rw [diag2Game_isSymmetric.inr_mem_tightRows_matP] at hR
    fin_cases i <;>
      simp [diag2Game, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hL hR <;>
      linarith
  have hdisj : Disjoint (tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) z).toLeft
      (tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) z).toRight := by
    rw [Finset.disjoint_left]
    intro i hL hR
    exact hcard i ⟨Finset.mem_toLeft.1 hL, Finset.mem_toRight.1 hR⟩
  rw [← Finset.card_toLeft_add_card_toRight, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

theorem diag2Game_odd_symNash :
    Odd {x : Fin 2 → ℝ | diag2Game.IsSymmetricNash x}.ncard :=
  diag2Game_isSymmetric.odd_ncard_isSymmetricNash diag2Game_isNondegenerateSystem
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [diag2Game])
    (fun j => ⟨j, by fin_cases j <;> norm_num [diag2Game]⟩)

/-- Boundary test: `(0, 0)` and `(1, 0)` are adjacent vertices of `P = [0, 1]²`, yet are *not*
adjacent in `symLHGraph diag2Game 1` because their shared tight row `{.inl 1}` omits strategy `0`.
-/
theorem diag2Game_origin_not_adj_e0 :
    let v0 : SymLHNode diag2Game 1 := symLHOrigin diag2Game 1
    let e0 : Fin 2 → ℝ := ![1, 0]
    ∃ hv : IsVertex diag2Game.matP (rhsP (Fin 2) (Fin 2)) e0,
      let v1 : SymLHNode diag2Game 1 := ⟨e0, hv, fun i _ => by
        rw [symRepresented_iff_of_isSymmetric diag2Game_isSymmetric]
        fin_cases i
        · exact .inr (by simp [diag2Game, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        · exact .inl (by simp [e0])⟩
      VertexAdj diag2Game.matP (rhsP (Fin 2) (Fin 2)) v0.z v1.z ∧
        ¬ (symLHGraph diag2Game 1).Adj v0 v1 := by
  have hrec : ∀ v, diag2Game.matP *ᵥ v ≤ 0 → v = 0 := fun _ hv =>
    diag2Game_isSymmetric.eq_zero_of_matP_mulVec_nonpos
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [diag2Game])
      (fun j => ⟨j, by fin_cases j <;> norm_num [diag2Game]⟩) hv
  let e0 : Fin 2 → ℝ := ![1, 0]
  have hfeas : diag2Game.matP *ᵥ e0 ≤ rhsP (Fin 2) (Fin 2) := by
    rw [diag2Game_isSymmetric.matP_mulVec_le_iff]
    refine ⟨fun i => by fin_cases i <;> norm_num [e0], fun i => ?_⟩
    fin_cases i <;> simp [diag2Game, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcl : SymCompletelyLabeled diag2Game e0 := fun i => by
    rw [symRepresented_iff_of_isSymmetric diag2Game_isSymmetric]
    fin_cases i
    · exact .inr (by simp [diag2Game, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    · exact .inl (by simp [e0])
  have hv : IsVertex diag2Game.matP (rhsP (Fin 2) (Fin 2)) e0 :=
    isVertex_of_symCompletelyLabeled diag2Game_isNondegenerateSystem hrec hfeas hcl
  refine ⟨hv, ?_, ?_⟩
  · simp only [symLHOrigin_z]
    refine (Cslib.ForMathlib.Matrix.vertexAdj_iff_card diag2Game_isNondegenerateSystem).2
      ⟨diag2Game.isVertex_matP_zero, hv, ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      norm_num [e0] at this
    · have hmem : .inl (1 : Fin 2) ∈
          tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) 0 ∩
          tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) e0 := by
        rw [Finset.mem_inter, inl_mem_tightRows_matP, inl_mem_tightRows_matP]
        exact ⟨rfl, rfl⟩
      have hpos : 0 < #(tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) 0 ∩
          tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) e0) :=
        Finset.card_pos.2 ⟨_, hmem⟩
      simpa only [Fintype.card_fin] using Nat.succ_le_of_lt (Nat.succ_lt_succ hpos)
  · intro hadj
    have h0 := (symLHGraph_adj.1 hadj).2 0 (by decide)
    rcases h0 with hL | hR
    · have h1 := inl_mem_tightRows_matP.1 (Finset.mem_inter.1 hL).2
      norm_num [e0] at h1
    · have h1 := diag2Game_isSymmetric.inr_mem_tightRows_matP.1 (Finset.mem_inter.1 hR).1
      rw [symLHOrigin_z] at h1
      simp [diag2Game, Matrix.mulVec, dotProduct] at h1

end CslibFrontierTests.GameTheory.SymmetricLemkeHowson
