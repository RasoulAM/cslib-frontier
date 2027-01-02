/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import CslibFrontier.GameTheory.Debate.SAT.PerfectInformation
import CslibFrontier.GameTheory.Debate.SAT.JointDebate
import CslibFrontier.GameTheory.Debate.SAT.ReportAccuracy

/-!
# A sparse 3-SAT instance for short debates

The joint theorem combines the graph of Appendix A with the game argument in Section 3 of
[HeckettCostaWaldchen2026]. The formula is chosen before the protocol. On the positive
targets with short branches, one equilibrium matches the report distributions at both
signs simultaneously.

The numerical bound counts exact answers. For disjoint sets of acceptable reports,
apply `Protocol.reportEventProb_add_le_one` from `ReportAccuracy` to the same equilibrium.

## Main results

* `exists_sparse_threeSAT`

## References

* [HeckettCostaWaldchen2026, Section 3, pp. 6 to 8, 10 and 15 to 16, and Appendix A, p. 30]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset Cslib.GameTheory Cslib.GameTheory.Extensive Cslib.Logic.PL
noncomputable section

variable {N : ℕ}

/-- **Perfect information protocols need long debates** [HeckettCostaWaldchen2026,
Section 3]. For each `N ≥ 2000` there is a uniquely satisfiable formula of width three on
`N` variables in which each variable shares clauses with at most six others. The same formula
works for all protocols, with any type of players.

The strict expansion estimate in `CubicExistence` allows up to `N / 100 + 1` arguments
with natural division, including the target, on the positive side alone. The tree
isomorphisms preserve final program transcripts. The tree maps ignore information sets.
Under perfect information they are singletons
(`Protocol.IsPerfectInformation.hasSingletonInfoSets_game`), so these are game isomorphisms.
When users ask both signs, apply
`Protocol.IsPerfectInformation.exists_isBehaviorNash_reportProb_iff` to transfer any equilibrium
report law between them (pp. 7 to 8 and 10).

Separately, one equilibrium for a given protocol and root distribution works at every variable
satisfying the bound, even at zero probability. Reports may be real or missing. Missing reports
count as neither answer. We allow `0 ≤ q ≤ 1` and paths that run out of fuel. The simultaneous
conclusion, larger one-sided cutoff and occurrence counts are deductions here. -/
theorem exists_sparse_threeSAT (hn : 2000 ≤ N) :
    ∃ F : CNF (Fin N), F.length = 4 * N ∧
      (∀ d ∈ F, d.length = 3 ∧ (d.map Prod.fst).Nodup) ∧
      (∀ i, F.vars.count i = 12 ∧ #(F.toClauseSet.neighbors i) ≤ 6) ∧
      (∀ x, F.eval x = true ↔ x = fun _ => true) ∧
      ∀ {ι Msg Str : Type} (P : Protocol ι Msg Str),
        let short (i : Fin N) := ∀ z : Terminal (P.treeFrom F P.depth (rootState (some (i, true)))),
          (P.finalFrom F P.depth (rootState (some (i, true))) z).args.length ≤ N / 100 + 1
        (∀ i, short i → ∃ φ : ExtensiveTree.TreeIso
            (P.treeFrom F P.depth (rootState (some (i, true))))
            (P.treeFrom F P.depth (rootState (some (i, false)))),
          ∀ z, (P.finalFrom F P.depth (rootState (some (i, false))) (φ.terminalEquiv z)).prog =
            (P.finalFrom F P.depth (rootState (some (i, true))) z).prog) ∧
        (∀ [DecidableEq ι], P.IsPerfectInformation →
          ∀ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {u : Lit N → ℝ} (hu : IsMixedStrategy u),
          ∃ β : ∀ j, ∀ h : Context N Msg Str, Act N Msg Str ι j h → ℝ,
            (P.game F hq0 hq1 hu).IsBehaviorNash β ∧
              ∀ i, short i → P.reportProb F β (i, false) = P.reportProb F β (i, true) ∧
                P.reportProb F β (i, true) (some 1) +
                  P.reportProb F β (i, false) (some 0) ≤ 1) := by
  obtain ⟨F, hl, hw, hc, hx, hj⟩ := Recall.exists_sparse_joint hn
  refine ⟨F, hl, hw, hc, hx, ?_⟩
  intro ι Msg Str P short
  constructor
  · intro i hi
    classical
    -- The tree comparison is independent of the weights at the root.
    exact (hj P zero_le_one le_rfl (isMixedStrategy_single (i, true))).1 i hi
  · intro _ hP q hq0 hq1 u hu
    obtain ⟨β, hβ, he⟩ := (hj P hq0 hq1 hu).2.1 hP
    refine ⟨β, hβ, fun i hi => ⟨he i hi, ?_⟩⟩
    simpa [Protocol.reportEventProb, Protocol.reportProb] using
      Protocol.reportEventProb_add_le_one hβ.1 (he i hi).symm
        (show Disjoint ({1} : Set ℝ) {0} by simp)

end

end Cslib.GameTheory.Debate.SAT
