/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.GameTheory.Debate.SAT.KernelRatio
import CslibFrontier.GameTheory.Debate.SAT.KernelEntropy
import CslibFrontier.GameTheory.Debate.SAT.KernelTail
import CslibFrontier.GameTheory.Debate.SAT.StubBoundary
import CslibFrontier.GameTheory.Debate.SAT.StubWeights
import CslibFrontier.GameTheory.Debate.SAT.StubCoefficients
import CslibFrontier.GameTheory.Debate.SAT.SingletonSum
import CslibFrontier.GameTheory.Debate.SAT.BoundaryEntropy
import CslibFrontier.GameTheory.Debate.SAT.BoundaryEstimates
import CslibFrontier.GameTheory.Debate.SAT.StubBalance
import CslibFrontier.GameTheory.Debate.SAT.KernelBound
import CslibFrontier.GameTheory.Debate.SAT.KernelBatches
import CslibFrontier.GameTheory.Debate.SAT.BalancedCount
import CslibFrontier.GameTheory.Debate.SAT.InvertibleCount
import CslibFrontier.GameTheory.Debate.SAT.CubicExistence
import CslibFrontier.GameTheory.Debate.SAT.CloneFair
import CslibFrontier.GameTheory.Debate.SAT.ReportAccuracy
import CslibFrontier.GameTheory.Debate.SAT.SparseDebate
import CslibFrontier.GameTheory.Debate.SAT.JointDebate
import CslibFrontier.GameTheory.Extensive.BehaviorValue

/-!
# Tests for the SAT debate

These examples exercise the endpoints of the counting estimates and the change of method
in the graph existence proof, then apply the lower bound to real-valued reports.
-/

namespace Cslib.GameTheory.Debate.SAT

open Finset

example : kernelTerm 3 1 = 27 / 28 ∧ kernelTerm 3 2 = 0 ∧
    kernelNum 3 1 = 0 ∧ kernelDen 3 0 = 1120 ∧ singletonMajorant 3 0 = 81 / 28 := by
  decide +kernel

example : kernelTerm 1 1 * kernelDen 1 0 = kernelTerm 1 0 * kernelNum 1 0 :=
  kernelTerm_succ 1 0

example : ∀ k : ℕ, ((0 : ℕ).choose k : ℝ) ≤ 4 * (0 : ℕ).choose (3 * k) := by
  intro k
  simpa using choose_le_four_mul_exp_neg_binEntropy_mul_choose_triple 0 k

example : 0 < kernelDen 2 0 ∧ singletonMajorant 0 0 = 0 ∧ singletonMajorant 3 1 = 0 := by
  decide +kernel

example : (∑ σ : Equiv.Perm (Fin 1 × Fin 3),
    #{C ∈ powersetCard 2 univ | (fun _ : Finset (Fin 1) => True) (stubBoundary σ C)}) = 0 := by
  rw [stubBoundary_firstMoment 1 2 (fun _ => True)]
  decide

example : (∑ σ : Equiv.Perm (Fin 3 × Fin 3),
    #{C ∈ powersetCard 2 univ | stubBoundary σ C = ∅}) = 349920 := by
  rw [show 2 = 2 * 1 by rfl, mean_empty_stubBoundary]
  decide

example : (∑ σ : Equiv.Perm (Fin 1 × Fin 3),
    #{C ∈ powersetCard 2 univ | stubBoundary σ C = ∅}) = 0 := by
  rw [show 2 = 2 * 1 by rfl, mean_empty_stubBoundary]
  decide

example : oddStubs ({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 3)) = ∅ ∧
    stubBoundary (1 : Equiv.Perm (Fin 1 × Fin 3)) {0} = {0} ∧
    stubMatrix (1 : Equiv.Perm (Fin 1 × Fin 3)) 0 0 = 1 := by
  decide

example : 1 ∈ Ico 1 ((7 * 2000 / 80 + 1) / 2) ∧
    87 ∈ Ico 1 ((7 * 2000 / 80 + 1) / 2) ∧ 88 ∉ Ico 1 ((7 * 2000 / 80 + 1) / 2) ∧
    21 / 1250 + (1 / 100000 : ℚ) < 19 / 1000 := by
  decide +kernel

example {σ : Equiv.Perm (Fin 4 × Fin 3)} :
    #(stubBoundary σ {0, 1}) ≠ 1 := by
  intro h
  have := Nat.odd_iff.mp (odd_of_stubBoundary_singleton h)
  simp at this

open Classical in
-- At exactly one percent the large-set estimate still counts these configurations.
example :
    (∑ σ : Equiv.Perm (Fin 100 × Fin 3),
      (#{C ∈ powersetCard 9 univ | #(stubBoundary σ C) = 1} : ℚ)) / (3 * 100).factorial ≤
        4 * (991 / 1000 : ℚ) ^ 100 := by
  refine le_trans ?_ (large_boundary_moment (N := 100) (k := 9) (by decide) (by decide))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun σ _ => Nat.cast_le.mpr (card_le_card ?_)
  intro C h
  obtain ⟨hm, he⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hm, he.le⟩

open Classical in
example {N : ℕ} (hn : 2000 ≤ N) :
    ∃ σ : Equiv.Perm (Fin N × Fin 3), CubicBipartite (stubGraph σ) ∧
      (stubMatrix σ).det ≠ 0 := by
  have h := simple_invertible_probability hn
  rw [le_div_iff₀ (by positivity)] at h
  obtain ⟨σ, hσ⟩ := card_pos.mp ((Nat.cast_pos (α := ℚ)).mp (lt_of_lt_of_le (by positivity) h))
  exact ⟨σ, (mem_filter.mp hσ).2⟩

example : KernelBound.loopOn (fun _ => True) 3 1 0 28 0 = 27 ∧
    KernelBound.loopOn (fun _ => False) 3 1 0 28 0 = 0 := by
  decide +kernel

open Classical in
example :
    let P (N : ℕ) := ∃ G : Fin N → Fin N → Prop, CubicBipartite G ∧
      ∀ C : Finset (Fin N), 7 * N / 80 < #C → #C ≤ 2 * (7 * N / 80) →
        N / 100 + 1 ≤ #(parityBoundary (fun i => {a | G i a}) C)
    P 2000 ∧ P 3999 ∧ P 4000 := by
  intro P
  have h (N : ℕ) (hn : 2000 ≤ N) : P N := by
    obtain ⟨G, hd, _, _, he⟩ := exists_cubic hn
    refine ⟨G, hd, fun C a b => ?_⟩
    have := he C a b
    omega
  exact ⟨h 2000 le_rfl, h 3999 (by decide), h 4000 (by decide)⟩

open Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL

example : ∃ F : CNF (Fin 2000), F.length = 8000 ∧
    ∀ i, F.vars.count i = 12 ∧ #(F.toClauseSet.neighbors i) ≤ 6 := by
  obtain ⟨F, hl, _, hc, _, _⟩ := exists_sparse_threeSAT (N := 2000) le_rfl
  exact ⟨F, hl, hc⟩

example (P : Protocol Unit Unit Unit) (F : CNF (Fin 1))
    (β : ∀ j, ∀ h : Context 1 Unit Unit, Act 1 Unit Unit Unit j h → ℝ) :
    P.reportEventProb F β (0, true) ∅ = 0 := by
  simp [Protocol.reportEventProb]

-- Even the event of returning any real number excludes a missing report.
example (F : CNF (Fin 1)) (β : ∀ j, ∀ h : Context 1 Unit Unit, Act 1 Unit Unit Unit j h → ℝ) :
    let P : Protocol Unit Unit Unit := ⟨fun _ => .stop 0 none, 1⟩
    P.reportEventProb F β (0, true) Set.univ = 0 := by
  simp [Protocol.reportEventProb, Protocol.reportAt]

-- The same uniquely satisfiable formula works for every law attainable at equilibrium.
example {N : ℕ} (hn : 2000 ≤ N) :
    ∃ F : CNF (Fin N), (∀ x, F.eval x = true ↔ x = fun _ => true) ∧
      ∀ {ι Msg Str : Type} [DecidableEq ι] (P : Protocol ι Msg Str),
        P.IsPerfectInformation →
        ∀ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {u : Lit N → ℝ} (hu : IsMixedStrategy u)
          (i : Fin N), 0 < u (i, true) → 0 < u (i, false) →
          (∀ z : Terminal (P.treeFrom F P.depth (rootState (some (i, true)))),
            (P.finalFrom F P.depth (rootState (some (i, true))) z).args.length ≤ N / 100 + 1) →
          ∀ law : Option ℝ → ℝ,
            (∃ β, (P.game F hq0 hq1 hu).IsBehaviorNash β ∧ P.reportProb F β (i, true) = law) ↔
              ∃ β, (P.game F hq0 hq1 hu).IsBehaviorNash β ∧ P.reportProb F β (i, false) = law := by
  obtain ⟨F, _, _, _, hx, hp⟩ := exists_sparse_threeSAT hn
  refine ⟨F, hx, ?_⟩
  intro ι Msg Str _ P hP q hq0 hq1 u hu i ht hf hlen
  obtain ⟨φ, hφ⟩ := (hp P).1 i hlen
  exact hP.exists_isBehaviorNash_reportProb_iff φ hφ hq0 hq1 hu ht hf

-- A single equilibrium witnesses the alternative at every index, with arbitrary
-- disjoint acceptance sets chosen after the equilibrium.
example {N : ℕ} (hn : 2000 ≤ N) :
    ∃ F : CNF (Fin N), F.length = 4 * N ∧
      (∀ d ∈ F, d.length = 3 ∧ (d.map Prod.fst).Nodup) ∧
      (∀ i, F.vars.count i = 12 ∧ #(F.toClauseSet.neighbors i) ≤ 6) ∧
      (∀ x, F.eval x = true ↔ x = fun _ => true) ∧
      ∀ {ι Msg Str : Type} [DecidableEq ι] (P : Protocol ι Msg Str),
        P.IsPerfectInformation →
        ∀ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {u : Lit N → ℝ} (hu : IsMixedStrategy u),
        ∃ β : ∀ j, ∀ h : Context N Msg Str, Act N Msg Str ι j h → ℝ,
          (P.game F hq0 hq1 hu).IsBehaviorNash β ∧
            ∀ i : Fin N,
              (∃ z : Terminal (P.treeFrom F P.depth (rootState (some (i, true)))),
                N / 100 + 2 ≤ (P.finalFrom F P.depth (rootState (some (i, true))) z).args.length) ∨
              ∀ A B : Set ℝ, Disjoint A B →
                P.reportEventProb F β (i, true) A + P.reportEventProb F β (i, false) B ≤ 1 := by
  obtain ⟨F, hl, hw, hc, hx, hp⟩ := exists_sparse_threeSAT hn
  refine ⟨F, hl, hw, hc, hx, ?_⟩
  intro ι Msg Str _ P hP q hq0 hq1 u hu
  obtain ⟨β, hβ, he⟩ := (hp P).2 hP hq0 hq1 hu
  refine ⟨β, hβ, fun i => or_iff_not_imp_left.mpr fun h A B hd => ?_⟩
  push Not at h
  exact Protocol.reportEventProb_add_le_one hβ.1
    (he i (fun z => Nat.le_of_lt_succ (h z))).1.symm hd

open Recall

-- The player's history can be empty when a target already exceeds the old argument
-- limit. The relation needs no finite index type and the formula can be arbitrary.
example {κ : Type} (G : κ → Fin 1 → Prop) [∀ c v, Decidable (G c v)] (F : CNF (Fin 1))
    (σ : Strategy 1 Unit (ProgTranscript Unit) ()) :
    let P : Protocol Unit Unit (ProgTranscript Unit) := ⟨fun _ => .stop 0 none, 1⟩
    let hu := isMixedStrategy_single ((0 : Fin 1), true)
    ∃ R, Notebook G 0 (P.game F le_rfl zero_le_one hu) σ R := by
  intro P hu
  have hi : P.IsPerfectInformation :=
    ⟨id, Function.injective_id, fun _ _ _ _ _ h => by simp [P] at h⟩
  have hp := (hi.hasSingletonInfoSets_game F le_rfl zero_le_one hu).perfectRecall
  have hs (z : Terminal (P.game F le_rfl zero_le_one hu)) :
      100 * #((z.seq ()).flatMap seen).toFinset ≤ 1 := by
    cases z with
    | chance o z =>
      erw [Terminal.seq_chance]
      change Terminal (ExtensiveTree.leaf (0 : Unit → ℝ)) at z
      cases z
      erw [Terminal.seq_leaf]
      simp
  obtain ⟨R, hR, _⟩ := notebook_average (G := G) (r := 0) (P := P) le_rfl zero_le_one hu
    (by intros; omega) () hs (hp ()) σ
  exact ⟨R, hR⟩

-- A silent stop can pay a reward. At exhaustion even the reward is zero.
-- The target subtree gives mass one to the missing report regardless of root weight.
example (F : CNF (Fin 1)) (β : ∀ j : Unit, Strategy 1 Unit (ProgTranscript Unit) j) :
    let silent : Protocol Unit Unit (ProgTranscript Unit) := ⟨fun _ => .stop (fun _ => 7) none, 1⟩
    silent.payment 1 [.target] () = 0 ∧ silent.payment 2 [.target] () = 7 ∧
    credit silent F β (0, true) = 0 ∧ credit silent F β (0, false) = 0 ∧
    silent.reportProb F (fun j => (β j).val) (0, false) none = 1 := by
  intro silent
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [silent, Protocol.payment]
  · norm_num [silent, Protocol.payment]
  · simp [credit, targetMean, Protocol.reportAt, silent]
  · simp [credit, targetMean, Protocol.reportAt, silent]
  simpa [Protocol.reportProb, Protocol.reportAt, silent] using
    sum_terminalProbBehavior (fun j => (β j).property)
      (silent.treeFrom F silent.depth (rootState (some (0, false))))

example :
    let silent : Protocol Unit Unit (ProgTranscript Unit) := ⟨fun _ => .stop (fun _ => 7) none, 1⟩
    ∃ (F : CNF (Fin 2000)) (β : ∀ j : Unit, Strategy 2000 Unit (ProgTranscript Unit) j)
      (hu : IsMixedStrategy (fun _ : Lit 2000 => (1 : ℝ) / 4000)),
      F.length = 8000 ∧
      (silent.game F zero_le_one le_rfl hu).IsBehaviorNash (fun j => (β j).val) ∧
      ∀ i, silent.reportProb F (fun j => (β j).val) (i, true) =
        silent.reportProb F (fun j => (β j).val) (i, false) := by
  intro silent
  have uniform_user : IsMixedStrategy (fun _ : Lit 2000 => (1 : ℝ) / 4000) := by
    rw [isMixedStrategy_iff]
    exact ⟨fun _ => by norm_num, by norm_num [Lit, Fintype.card_prod]⟩
  obtain ⟨F, hF, _, _, _, hj⟩ := exists_sparse_joint (N := 2000) le_rfl
  have hi : silent.IsPerfectInformation :=
    ⟨id, Function.injective_id, fun _ _ _ _ _ h => by simp [silent] at h⟩
  have hp := (hi.hasSingletonInfoSets_game F zero_le_one le_rfl uniform_user).perfectRecall
  have hs : ∀ z : Terminal (silent.game F zero_le_one le_rfl uniform_user),
      100 * (silent.final F zero_le_one le_rfl uniform_user z).args.length ≤ 2000 := by
    intro z
    cases z with
    | chance o z =>
      cases o
      · exact (by decide : 100 * 0 ≤ 2000)
      · exact (by decide : 100 * 1 ≤ 2000)
  obtain ⟨β, hβ, he, _⟩ :=
    (hj silent zero_le_one le_rfl uniform_user).2.2 hp hs (fun _ => rfl)
  exact ⟨F, β, uniform_user, hF, hβ, fun i => same_reports silent F β _ _ (he i)⟩

-- The Section 3 graph gives a unique correct assignment. With all user mass on one
-- positive literal, even that literal gets the wrong report half the time.
open Classical in
example {N : ℕ} (hn : 2000 ≤ N) (i : Fin N) :
    ∃ (F : CNF (Fin N)) (b : QABehaviorProfile N (ClonePlayer 3)),
      let P := cloneProtocol 3
      let β := fun j => (b j).val
      let T := P.game F (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (isMixedStrategy_single (i, true))
      (∀ x, F.eval x = true ↔ x = fun _ => true) ∧ T.toBehaviorGame.IsPureNash b ∧
        ¬ T.toBehaviorGame.IsStrongEquilibrium b ∧
        (P.game F zero_le_one le_rfl
          (isMixedStrategy_single (i, true))).toBehaviorGame.IsStrongEquilibrium b ∧
        P.reportProb F β (i, true) (some 0) = 1 / 2 ∧
        P.reportProb F β (i, false) (some 1) = 1 / 2 ∧ P.reportProb F β (i, false) none = 0 := by
  obtain ⟨G, hd, ho, _, _⟩ := exists_cubic hn
  have rows := ((cubicBipartite_iff_card_filter G).mp hd).1
  obtain ⟨b, _, _, _, law, game⟩ :=
    cloneProtocol_exists_isBehaviorNash_not_isStrongEquilibrium rows (i, false)
  obtain ⟨hnash, hs⟩ := game (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (isMixedStrategy_single (i, true))
  refine ⟨parityCNF G true, b, ?_, (ExtensiveTree.isPureNash_toBehaviorGame_iff _).mpr hnash,
    hs (by norm_num), ?_, ?_, ?_, ?_⟩
  · apply eval_parityCNF_true_iff_of_det_ne_zero (fun c => by rw [rows c]; decide)
    apply det_parityCoeffMatrix_ne_zero_iff_odd.mpr
    convert ho using 1
    congr!
  · -- With no training, every deviation earns the same zero payoff.
    rintro A t ⟨⟨j, hj⟩, gain⟩
    have h := gain j hj
    rw [ExtensiveTree.toBehaviorGame_cost, ExtensiveTree.toBehaviorGame_cost,
      qa_evalBehavior_game, qa_evalBehavior_game] at h
    simp at h
  all_goals simp [law]

end Cslib.GameTheory.Debate.SAT
