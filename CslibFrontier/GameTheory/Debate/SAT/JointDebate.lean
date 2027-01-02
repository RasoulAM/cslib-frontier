/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import CslibFrontier.GameTheory.Debate.SAT.PerfectInformation
public import CslibFrontier.GameTheory.Debate.SAT.RecallEquilibrium
import CslibFrontier.GameTheory.Debate.SAT.CubicExistence
import CslibFrontier.GameTheory.Debate.SAT.CubicFormula
import CslibFrontier.GameTheory.Extensive.BehaviorValue

/-!
# A common formula for the two debate lower bounds

The proof combines [HeckettCostaWaldchen2026, Sections 3 and 4] on one graph witness.

The equilibrium conclusion of Section 4 applies to the formula of Section 3.
Averaging the reported probability of the correct answer gives one half under
the paper's reporting requirement. In the bounded game a missing report can instead
receive zero credit for both signs. The average then has only an upper bound.

## Main definitions

* `correct`
* `credit`

## Main results

* `exists_sparse_joint`
* `same_reports`
* `credit_le`
* `credit_eq`

## References

* [HeckettCostaWaldchen2026, Sections 3 and 4, pp. 6 to 8, 10 and 15 to 17,
  and Appendix A, p. 30]
-/

public section

namespace Cslib.GameTheory.Debate.SAT.Recall

open Finset Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL

noncomputable section

variable {ι Msg Str : Type} {N : ℕ}
  (P : Protocol ι Msg Str) (F : CNF (Fin N)) (β : ∀ j : ι, Strategy N Msg Str j)

/-- Expected score of a program statistic on positive targets and its complement on
negative targets. The sign gives the truth value under the all-true assignment. -/
@[expose] def correct (l : Lit N) (f : ProgTranscript Msg → ℝ) :=
  targetMean P F β l fun p => if l.2 then f p else 1 - f p

/-- With equal sign weights and matching laws, every complementary score averages to half. -/
theorem complementary_score_eq_half {u : Lit N → ℝ} (hu : IsMixedStrategy u)
    (he : ∀ i, u (i, true) = u (i, false))
    (hl : ∀ i, targetLaw P F β (i, true) = targetLaw P F β (i, false))
    (f : ProgTranscript Msg → ℝ) :
    (∑ l, u l * correct P F β l f) = 1 / 2 := by
  have hs (i : Fin N) :
      correct P F β (i, true) f + correct P F β (i, false) f = 1 := by
    simp only [correct, Bool.false_eq_true, ↓reduceIte]
    rw [targetMean_eq P F β _ _ (hl i), targetMean, targetMean, ← sum_add_distrib]
    conv_rhs => rw [← sum_terminalProbBehavior (fun j => (β j).property)
        (P.treeFrom F P.depth (rootState (some (i, false))))]
    exact sum_congr rfl fun z _ => by ring
  have h := hu.sum_eq_one
  rw [Fintype.sum_prod_type] at h ⊢
  calc
    _ = (∑ i : Fin N, ∑ b : Bool, u (i, b)) / 2 := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool, Fintype.sum_bool, he, ← mul_add, hs]
      ring
    _ = _ := by rw [h]

-- One graph and one formula supply both kinds of protocol lower bound.
/-- A single sparse formula works for perfect information and for perfect recall.
If every positive target path for a variable has at most `N / 100 + 1` arguments, its two
target trees are isomorphic preserving programs and ignoring information sets. Under perfect
information one equilibrium matches the report laws at all such variables.

Suppose every player has perfect recall in the game on this formula, opposite literals have
equal user weights and every path, including training, has at most `N / 100` arguments.
One equilibrium matches the final program laws at every variable, even at zero user weight.
It may differ from the perfect information equilibrium. At this equilibrium every complementary
score has mean one half. For numerical reports with missing values see `credit_le`. -/
theorem exists_sparse_joint (hn : 2000 ≤ N) :
    ∃ F : CNF (Fin N), F.length = 4 * N ∧
      (∀ d ∈ F, d.length = 3 ∧ (d.map Prod.fst).Nodup) ∧
      (∀ i, F.vars.count i = 12 ∧ #(F.toClauseSet.neighbors i) ≤ 6) ∧
      (∀ x, F.eval x = true ↔ x = fun _ => true) ∧
      ∀ {ι Msg Str : Type} [DecidableEq ι] (P : Protocol ι Msg Str)
        {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {u : Lit N → ℝ} (hu : IsMixedStrategy u),
        let T := P.game F hq hq' hu
        let short (i : Fin N) := ∀ z : Terminal (P.treeFrom F P.depth (rootState (some (i, true)))),
          (P.finalFrom F P.depth (rootState (some (i, true))) z).args.length ≤ N / 100 + 1
        (∀ i, short i → ∃ φ : ExtensiveTree.TreeIso
            (P.treeFrom F P.depth (rootState (some (i, true))))
            (P.treeFrom F P.depth (rootState (some (i, false)))),
          ∀ z, (P.finalFrom F P.depth (rootState (some (i, false))) (φ.terminalEquiv z)).prog =
            (P.finalFrom F P.depth (rootState (some (i, true))) z).prog) ∧
        (P.IsPerfectInformation →
          ∃ β : ∀ j, ∀ h : Context N Msg Str, Act N Msg Str ι j h → ℝ,
            T.IsBehaviorNash β ∧ ∀ i, short i →
              P.reportProb F β (i, false) = P.reportProb F β (i, true)) ∧
        ((∀ j, T.PerfectRecall j) →
          (∀ z : Terminal T, 100 * (P.final F hq hq' hu z).args.length ≤ N) →
          (∀ i, u (i, true) = u (i, false)) →
          ∃ β : ∀ j : ι, Strategy N Msg Str j,
            T.IsBehaviorNash (fun j => (β j).val) ∧
            (∀ i, targetLaw P F β (i, true) = targetLaw P F β (i, false)) ∧
            (∀ f : ProgTranscript Msg → ℝ, (∑ l, u l * correct P F β l f) = 1 / 2)) := by
  classical
  obtain ⟨G, hd, ho, h₁, h₂⟩ := exists_cubic hn
  have hr : 1 ≤ 7 * N / 80 := by omega
  have hL (C : Finset (Fin N)) (hl : 7 * N / 80 < #C) (hu : #C ≤ 2 * (7 * N / 80)) :
      N / 100 + 1 ≤ #(parityBoundary (fun c => {v | G c v}) C) := by
    have := h₂ C hl hu
    omega
  have rows := ((cubicBipartite_iff_card_filter G).mp hd).1
  refine ⟨parityCNF G true, length_parityCNF_of_three rows,
    fun _ hm => ⟨length_clause_of_mem_parityCNF rows hm, nodup_of_mem_parityCNF hm⟩,
    fun i => ⟨hd.count_vars i, hd.card_neighbors_parityCNF_le i⟩, ?_, ?_⟩
  · apply eval_parityCNF_true_iff_of_det_ne_zero (fun c => by rw [rows c]; decide)
    apply det_parityCoeffMatrix_ne_zero_iff_odd.mpr
    convert ho using 1
    congr!
  intro ι Msg Str _ P q hq hq' u hu T short
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact P.exists_iso_target_subtrees (consistentSwapStrategy _ _ hr hL)
      (consistentSwapStrategy_mem_single hr hL h₁ (by omega) i) hi
  · intro hP
    let W : Finset (Fin N) := {i | short i}
    obtain ⟨β, hβ, he⟩ := hP.exists_isBehaviorNash_reportProb_add_le_one_on hr h₁ hL W
      (fun i hi => (mem_filter.mp hi).2) hq hq' hu
    exact ⟨β, hβ, fun i hi => (he i (mem_filter.mpr ⟨mem_univ _, hi⟩)).1⟩
  · intro hp hs he
    obtain ⟨β, hβ, hl⟩ := exists_isBehaviorNash_targetLaw_eq (P := P) hq hq' hu hr h₁
      (fun C a b => (h₂ C a b).le) hs he hp
    exact ⟨β, hβ, hl, complementary_score_eq_half P _ β hu he hl⟩

-- The target law maps to the actual distribution of reports, including none.
/-- Matching programs give matching report laws, including missing reports. -/
theorem same_reports (l l' : Lit N) (h : targetLaw P F β l = targetLaw P F β l') :
    P.reportProb F (fun j => (β j).val) l = P.reportProb F (fun j => (β j).val) l' := by
  funext r
  simpa only [targetMean, Protocol.reportProb, mul_ite, mul_one, mul_zero] using
    targetMean_eq P F β l l' h (fun p => if P.reportAt p = r then 1 else 0)

-- No credit on either sign when no report is present.
/-- Expected credit under the all-true assignment. A missing report earns zero on either
sign. At fuel exhaustion the payoff is zero, but `reportAt` still reads the report if the
next operation is a stop. -/
@[expose] def credit (l : Lit N) :=
  targetMean P F β l fun p =>
    ((P.reportAt p).map fun x => if l.2 then x else 1 - x).getD 0

/-- Missing reports can only decrease the mean credit. -/
theorem credit_le {u : Lit N → ℝ} (hu : IsMixedStrategy u)
    (he : ∀ i, u (i, true) = u (i, false))
    (hl : ∀ i, targetLaw P F β (i, true) = targetLaw P F β (i, false)) :
    (∑ l, u l * credit P F β l) ≤ 1 / 2 := by
  rw [← complementary_score_eq_half P F β hu he hl (fun p => (P.reportAt p).getD (1 / 2))]
  refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hu.nonneg _)
  unfold credit correct targetMean
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
    (terminalProbBehavior_nonneg (fun j => (β j).property) z)
  dsimp only
  cases (P.reportAt (P.finalFrom F P.depth (rootState (some l)) z).prog) <;>
    cases l.2 <;> norm_num

/-- With reports on all target paths, the mean credit is exactly half. -/
theorem credit_eq {u : Lit N → ℝ} (hu : IsMixedStrategy u)
    (he : ∀ i, u (i, true) = u (i, false))
    (hl : ∀ i, targetLaw P F β (i, true) = targetLaw P F β (i, false))
    (hr : ∀ l : Lit N, ∀ z : Terminal (P.treeFrom F P.depth (rootState (some l))),
      P.reportAt (P.finalFrom F P.depth (rootState (some l)) z).prog ≠ none) :
    (∑ l, u l * credit P F β l) = 1 / 2 := by
  rw [← complementary_score_eq_half P F β hu he hl (fun p => (P.reportAt p).getD 0)]
  refine sum_congr rfl fun l _ => congrArg (u l * ·) ?_
  unfold credit correct targetMean
  refine sum_congr rfl fun z _ => ?_
  dsimp only
  cases hh : P.reportAt (P.finalFrom F P.depth (rootState (some l)) z).prog with
  | none => exact (hr l z hh).elim
  | some x => rfl

end

end Cslib.GameTheory.Debate.SAT.Recall
