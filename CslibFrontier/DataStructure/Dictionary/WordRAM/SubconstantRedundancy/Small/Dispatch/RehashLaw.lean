/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashExec
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Depth-Two Truncated Rehash Laws and Query-Cost Bounds (`Small.Dispatch.RehashLaw`)

Intermediate building block toward `#5349`: pure, schedule-general `TreeSchedule.TruncSeeds 2`
transition-kernel and quadratic resampling-cost lemmas for the Section 4 small-redundancy dynamic
dictionary of [LiLiangYuZhou2024] (`arXiv:2310.20536v1`, Section 5.5, Lemma 5.3, printed p. 33 /
PDF p. 34, proof printed p. 34 / PDF p. 35; Appendix C, printed pp. 43–44 / PDF pp. 44–45).

* **Single-step kernel:** `stepTruncLaw` wraps the `seeds` marginal of
  `TreeSchedule.stepIdealTrunc 2` under `P.goodSeedLaw hcr`, reducing to `PMF.pure ts` when levels
  `0` and `1` remain good (`stepTruncLaw_eq_pure_of_good`, reusing
  `TreeSchedule.stepIdealTrunc_of_good`) and to a single-coordinate level-`1` resample when level
  `0` and all other level-`1` roots remain good (`stepTruncLaw_eq_single_of_one_bad`).
* **Quadratic resampling weight:** `truncTwoRehashSqCost` charges `P.nFloor 0 ^ 2` when a level-`0`
  seed fails, `P.nFloor 1 ^ 2` when level `0` is good and some level-`1` seed fails, and `0`
  otherwise. It is bounded above by `P.cap ^ 2` and by the expected `TreeSchedule.sqQueryCost` of
  `stepIdealTrunc 2` (reusing `TreeSchedule.nFloor_sq_le_expectedCost_of_bad`).
* **Scope:** pure `OracleComp` and `PMF` identities over `TreeSchedule` only; no Word-RAM programs
  or running-time claims. Depth-general prefix monotonicity of `runIdealTruncSteps` lives in
  `RehashExec` (`TreeSchedule.expectedCost_runIdealTruncSteps_restrict_le`).

## Main definitions

* `stepTruncLaw`: `noncomputable` single-step `TruncSeeds 2` transition kernel induced by
  `TreeSchedule.stepIdealTrunc 2`.
* `truncTwoRehashSqCost`: `noncomputable` two-level quadratic rehash-size weight on
  `TreeSchedule.TruncSeeds 2`.

## Main results

* `stepTruncLaw_eq_pure_of_good`: `stepTruncLaw` is `PMF.pure ts` when all level-`0` and level-`1`
  seeds of `ts` are good on `S'`.
* `stepTruncLaw_eq_single_of_one_bad`: `stepTruncLaw` resamples only root `u` when level `0` is
  good and `u` is the unique bad level-`1` root on `S'`.
* `truncTwoRehashSqCost_le_cap_sq`: `truncTwoRehashSqCost P ts S' ≤ P.cap ^ 2`.
* `truncTwoRehashSqCost_le_expectedCost`: `truncTwoRehashSqCost P ts S'` is at most the expected
  `P.sqQueryCost` of `P.stepIdealTrunc 2` on any root-window-valid `S'`.

## Implementation notes

* `expectedCost_runIdealTruncSteps_cons` is a short unfolding lemma rewriting the expected query
  cost of `P.runIdealTruncSteps 2` on `st :: sts` through `stepTruncLaw` via
  `TreeSchedule.runIdealTruncSteps_cons`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.Dispatch

open Cslib.OracleComp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule (StepTruncResult)

/-! ## Single-step `TruncSeeds 2` transition kernel -/

/-- `noncomputable` single-step `TruncSeeds 2` transition kernel given by the `seeds` marginal of
`P.stepIdealTrunc 2` under `P.goodSeedLaw hcr`. -/
@[expose] noncomputable def stepTruncLaw (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S' : Finset (Fin P.paddedUniv)) (ts : P.TruncSeeds 2) : PMF (P.TruncSeeds 2) :=
  evalWith (P.goodSeedLaw hcr)
    (StepTruncResult.seeds <$>
      P.stepIdealTrunc 2 (Nat.le_succ_of_le P.two_le_depth) S' ts)

private theorem stepIdealTrunc_succ_of_one_bad {P : TreeSchedule} {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    {S' : Finset (Fin P.paddedUniv)} (ts : P.TruncSeeds (ℓ + 1)) (u : Fin (P.numNodes ℓ))
    (hanc : ∀ (j : ℕ) (hj : j < ℓ) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (ts.seed j (Nat.lt_succ_of_lt hj) hjd v)
        (ts.toFull.primSetAt S' j hjd v))
    (hbad : ¬P.IsGoodNodeSeed ℓ (ts.seed ℓ (Nat.lt_succ_self ℓ) hℓ u)
      (ts.toFull.primSetAt S' ℓ hℓ u))
    (hother : ∀ v : Fin (P.numNodes ℓ), v ≠ u →
      P.IsGoodNodeSeed ℓ (ts.seed ℓ (Nat.lt_succ_self ℓ) hℓ v)
        (ts.toFull.primSetAt S' ℓ hℓ v)) :
    StepTruncResult.seeds <$> P.stepIdealTrunc (ℓ + 1) (Nat.succ_le_succ hℓ) S' ts =
      (fun g => ts.restrict.extend (Function.update (ts.lastRow hℓ) u g)) <$>
        P.queryGoodOrArb ℓ hℓ (ts.toFull.primSetAt S' ℓ hℓ u) := by
  classical
  have hprev := TreeSchedule.stepIdealTrunc_of_good ℓ (Nat.le_succ_of_le hℓ) ts.restrict
    fun j hj hjd v => by
      rw [ts.primSetAt_restrict_eq S' hj.le hjd v]
      exact hanc j hj hjd v
  dsimp only [TreeSchedule.stepIdealTrunc]
  rw [hprev, pure_bind]
  have hneed (v : Fin (P.numNodes ℓ)) :
      ((⟨ts.restrict, fun _ _ => false⟩ : P.StepTruncResult ℓ).parentRehashed v ||
        !decide (P.IsGoodNodeSeed ℓ (ts.lastRow hℓ v)
          (ts.restrict.toFull.primSetAt S' ℓ hℓ v))) = decide (v = u) := by
    rw [show (⟨ts.restrict, fun _ _ => false⟩ : P.StepTruncResult ℓ).parentRehashed v = false
          by cases ℓ <;> rfl,
      Bool.false_or, ts.primSetAt_restrict_eq S' le_rfl hℓ v,
      show ts.lastRow hℓ v = ts.seed ℓ (Nat.lt_succ_self ℓ) hℓ v from rfl]
    by_cases hvu : v = u
    · subst hvu
      rw [decide_eq_false hbad, Bool.not_false, decide_eq_true rfl]
    · rw [decide_eq_true (hother v hvu), Bool.not_true, decide_eq_false hvu]
  simp only [hneed, decide_eq_true_eq]
  have hprog :
      (fun v : Fin (P.numNodes ℓ) =>
        if v = u then P.queryGoodOrArb ℓ hℓ (ts.restrict.toFull.primSetAt S' ℓ hℓ v)
        else pure (ts.lastRow hℓ v)) =
      fun v =>
        if v = u then P.queryGoodOrArb ℓ hℓ (ts.toFull.primSetAt S' ℓ hℓ u)
        else pure (ts.lastRow hℓ v) := by
    funext v
    by_cases hvu : v = u
    · subst hvu
      rw [ite_eq_left rfl, ite_eq_left rfl, ts.primSetAt_restrict_eq S' le_rfl hℓ]
    · rw [ite_eq_right hvu, ite_eq_right hvu]
  rw [hprog, OracleComp.pi_single (ts.lastRow hℓ) u, Functor.map_map, Functor.map_map]

/-- When every level-`0` and level-`1` seed of `ts` is good on `S'`, `stepTruncLaw` returns
`PMF.pure ts`. -/
theorem stepTruncLaw_eq_pure_of_good {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {S' : Finset (Fin P.paddedUniv)} (ts : P.TruncSeeds 2)
    (hgood : ∀ (j : ℕ) (hj : j < 2) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (ts.seed j hj hjd v) (ts.toFull.primSetAt S' j hjd v)) :
    stepTruncLaw P hcr S' ts = PMF.pure ts := by
  dsimp only [stepTruncLaw]
  rw [TreeSchedule.stepIdealTrunc_of_good 2 (Nat.le_succ_of_le P.two_le_depth) ts hgood, map_pure,
    evalWith_pure]

/-- When every level-`0` seed of `ts` is good on `S'` and `u` is the unique level-`1` root whose
seed is not good on `S'`, `stepTruncLaw` resamples only coordinate `u` from
`P.queryGoodOrArb 1`. -/
theorem stepTruncLaw_eq_single_of_one_bad {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {S' : Finset (Fin P.paddedUniv)} (ts : P.TruncSeeds 2) (u : Fin (P.numNodes 1))
    (h0 : ∀ v : Fin (P.numNodes 0),
      P.IsGoodNodeSeed 0 (ts.seed 0 (by decide) (Nat.zero_le _) v)
        (ts.toFull.primSetAt S' 0 (Nat.zero_le _) v))
    (hbad : ¬P.IsGoodNodeSeed 1 (ts.seed 1 (by decide) (Nat.one_le_of_lt P.two_le_depth) u)
      (ts.toFull.primSetAt S' 1 (Nat.one_le_of_lt P.two_le_depth) u))
    (hother : ∀ v : Fin (P.numNodes 1), v ≠ u →
      P.IsGoodNodeSeed 1 (ts.seed 1 (by decide) (Nat.one_le_of_lt P.two_le_depth) v)
        (ts.toFull.primSetAt S' 1 (Nat.one_le_of_lt P.two_le_depth) v)) :
    let h1 : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
    stepTruncLaw P hcr S' ts =
      (evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb 1 h1 (ts.toFull.primSetAt S' 1 h1 u))).map
        (fun g => ts.restrict.extend (Function.update (ts.lastRow h1) u g)) := by
  intro h1
  dsimp only [stepTruncLaw]
  rw [stepIdealTrunc_succ_of_one_bad h1 ts u
      (fun j hj _ v => by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        exact h0 v)
      hbad hother,
    evalWith_map]

/-! ## Quadratic resampling weight and `runIdealTruncSteps` bounds -/

open scoped Classical in
/-- `noncomputable` two-level quadratic rehash-size weight on `ts : P.TruncSeeds 2`:
`P.nFloor 0 ^ 2` if some level-`0` seed fails on `S'`, `P.nFloor 1 ^ 2` if level `0` is good and
some level-`1` seed fails on `S'`, and `0` otherwise. -/
@[expose] noncomputable def truncTwoRehashSqCost (P : TreeSchedule)
    (ts : P.TruncSeeds 2) (S' : Finset (Fin P.paddedUniv)) : ℕ :=
  let h0 : 0 ≤ P.depth := Nat.zero_le _
  let h1 : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  if ∃ v : Fin (P.numNodes 0),
      ¬P.IsGoodNodeSeed 0 (ts.seed 0 (by decide) h0 v) (ts.toFull.primSetAt S' 0 h0 v) then
    P.nFloor 0 ^ 2
  else if ∃ v : Fin (P.numNodes 1),
      ¬P.IsGoodNodeSeed 1 (ts.seed 1 (by decide) h1 v) (ts.toFull.primSetAt S' 1 h1 v) then
    P.nFloor 1 ^ 2
  else 0

/-- `truncTwoRehashSqCost` never exceeds `P.cap ^ 2`. -/
theorem truncTwoRehashSqCost_le_cap_sq (P : TreeSchedule)
    (ts : P.TruncSeeds 2) (S' : Finset (Fin P.paddedUniv)) :
    truncTwoRehashSqCost P ts S' ≤ P.cap ^ 2 := by
  classical
  dsimp only [truncTwoRehashSqCost]
  split_ifs
  · exact Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_left _ (P.numNodes_pos _)).trans
        (P.numNodes_mul_nFloor_le_cap (Nat.zero_le _))) 2
  · exact Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_left _ (P.numNodes_pos _)).trans
        (P.numNodes_mul_nFloor_le_cap (Nat.one_le_of_lt P.two_le_depth))) 2
  · exact Nat.zero_le _

/-- On any root-window-valid target set `S'`, `truncTwoRehashSqCost P ts S'` is at most the
expected `P.sqQueryCost` of `P.stepIdealTrunc 2` starting from `ts`. -/
theorem truncTwoRehashSqCost_le_expectedCost {P : TreeSchedule}
    (hl : (q : P.GoodSeedQuery) → PMF (P.goodSeedSpec q))
    (ts : P.TruncSeeds 2) {S' : Finset (Fin P.paddedUniv)}
    (hS' : P.nLow 0 ≤ S'.card ∧ S'.card ≤ P.nHigh 0) :
    (truncTwoRehashSqCost P ts S' : ℝ≥0∞) ≤
      expectedCost hl P.sqQueryCost
        (P.stepIdealTrunc 2 (Nat.le_succ_of_le P.two_le_depth) S' ts) := by
  classical
  dsimp only [truncTwoRehashSqCost]
  split_ifs with hb0 hb1
  · obtain ⟨v, hv⟩ := hb0
    rw [Nat.cast_pow]
    exact TreeSchedule.nFloor_sq_le_expectedCost_of_bad hl (Nat.le_succ_of_le P.two_le_depth)
      ts hS' (by decide) v hv
  · obtain ⟨v, hv⟩ := hb1
    rw [Nat.cast_pow]
    exact TreeSchedule.nFloor_sq_le_expectedCost_of_bad hl (Nat.le_succ_of_le P.two_le_depth)
      ts hS' (by decide) v hv
  · rw [Nat.cast_zero]
    exact zero_le

/-- Unfold the expected query cost of `P.runIdealTruncSteps 2` on `st :: sts` through
`stepTruncLaw`. -/
theorem expectedCost_runIdealTruncSteps_cons {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (cost : P.GoodSeedQuery → ℝ≥0∞) (st : P.PaddedStep) (sts : List P.PaddedStep)
    (ts : P.TruncSeeds 2) :
    let h2 : 2 ≤ P.depth + 1 := Nat.le_succ_of_le P.two_le_depth
    expectedCost (P.goodSeedLaw hcr) cost (P.runIdealTruncSteps 2 h2 (st :: sts) ts) =
      expectedCost (P.goodSeedLaw hcr) cost (P.stepIdealTrunc 2 h2 st.postSet ts) +
        ∑' ts', stepTruncLaw P hcr st.postSet ts ts' *
          expectedCost (P.goodSeedLaw hcr) cost (P.runIdealTruncSteps 2 h2 sts ts') := by
  intro h2
  rw [TreeSchedule.runIdealTruncSteps_cons, expectedCost_bind, expectedCost_map]
  rfl

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.Dispatch

end
