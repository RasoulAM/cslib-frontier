/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopDensity
import CslibFrontier.Probability.PMF.Pointwise

/-!
# Depth-Two Truncated Seed-Row Laws for Initialization and Global Rehashing

Intermediate building block toward `#5349`: pure, schedule-general `PMF` and `OracleComp`
identities relating a sequential `foldStepPMF` sweep over the `P.numNodes 1` level-`1` root seeds
to `TreeSchedule.initIdealTrunc 2` and `TreeSchedule.stepIdealTrunc 2`
([LiLiangYuZhou2024, Section 5.5 and Appendix C], `arXiv:2310.20536v1`, PDF p. 34 / printed p. 33
and PDF pp. 44–46 / printed pp. 43–45).

* **Scope:** pure `OracleComp` and `PMF` identities over `TreeSchedule`'s regime-switched
  `P.NodeSeed` adaptation (one `P.NodeSeed 0` and one `P.NodeSeed 1` per level-`1` root node); no
  Word-RAM programs, key migration, or running-time claims. The depth-general one-level
  `TruncSeeds.restrict` marginal identities live in `SeedTruncExec`
  (`TreeSchedule.initIdealTrunc_succ_map_restrict`,
  `TreeSchedule.stepIdealTrunc_succ_map_restrict`), restricting `TruncSeeds (P.depth + 1)` to
  `TruncSeeds 2` in one step at `P.depth = 2` (and by iteration at larger depths).
* **Out-of-window fallback:** `rootRowStepPMF` and `rootRowPMF` delegate to
  `TreeSchedule.queryGoodOrArb`, which returns `pure default` without querying the oracle whenever
  `P.validPrimBounds` fails on the node's primitive-ID set.

## Main definitions

* `truncOneOf`: embeds a single level-`0` node seed into `P.TruncSeeds 1`.
* `withTruncRootSeed`: updates root `u`'s level-`1` seed inside `P.TruncSeeds 2`.
* `rootRowStepPMF`: single-root Markov kernel resampling level-`1` node `k` via
  `TreeSchedule.queryGoodOrArb`.
* `rootRowPMF`: conditional `P.TruncSeeds 2` law extending `truncOneOf P g0` by an independent
  `OracleComp.pi` draw of all `P.numNodes 1` level-`1` seeds.

## Main results

* `foldRootRow_eq_rootRowPMF`: sweeping `rootRowStepPMF` across `0, …, P.numNodes 1 - 1` produces
  `rootRowPMF` depending only on the initial level-`0` seed.
* `bind_rootRowPMF_eq_initIdealTrunc_two`: drawing `g0` from `queryGoodOrArb 0` on `primSetZero`
  and binding `rootRowPMF` equals `evalWith (P.goodSeedLaw hcr) (P.initIdealTrunc 2 _ S)`.
* `stepIdealTrunc_two_eq_initIdealTrunc_of_root_bad`: when the level-`0` seed fails on
  `primSetZero P S'`, the `seeds` projection of `stepIdealTrunc 2` equals `initIdealTrunc 2` as an
  `OracleComp` (hence under any oracle law).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.Init

open Cslib.WordRAM (foldStepPMF)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample (primSetZero)

/-- Embed a single level-`0` node seed `g0` as the unique root entry of `P.TruncSeeds 1`. -/
@[expose] def truncOneOf (P : TreeSchedule) (g0 : P.NodeSeed 0) : P.TruncSeeds 1 :=
  TreeSchedule.TruncSeeds.empty.extend (fun _ => g0)

/-- Replace root `u`'s level-`1` seed in `ts : P.TruncSeeds 2` with `g1`, preserving level `0` and
all other level-`1` roots. -/
@[expose] def withTruncRootSeed {P : TreeSchedule} (ts : P.TruncSeeds 2)
    (u : Fin (P.numNodes 1)) (g1 : P.NodeSeed 1) : P.TruncSeeds 2 :=
  ts.restrict.extend (Function.update (ts.lastRow (Nat.one_le_of_lt P.two_le_depth)) u g1)

/-- Single-step Markov kernel resampling level-`1` root `k` (when `k < P.numNodes 1`) from
`P.queryGoodOrArb 1` on `ts.toFull.primSetAt S 1 _ ⟨k, hk⟩` (falling back to `pure default` when
`P.validPrimBounds 1` fails), and acting as the identity otherwise. -/
@[expose] noncomputable def rootRowStepPMF (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (k : ℕ) (ts : P.TruncSeeds 2) : PMF (P.TruncSeeds 2) :=
  if hk : k < P.numNodes 1 then
    let h1 : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
    let u : Fin (P.numNodes 1) := ⟨k, hk⟩
    (Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
      (P.queryGoodOrArb 1 h1 (ts.toFull.primSetAt S 1 h1 u))).map (withTruncRootSeed ts u)
  else
    PMF.pure ts

/-- Conditional `P.TruncSeeds 2` distribution fixing level `0` to `g0` and independently drawing
every level-`1` root seed from `P.queryGoodOrArb 1` on `S` (falling back to `pure default` at any
root where `P.validPrimBounds 1` fails). -/
@[expose] noncomputable def rootRowPMF (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (g0 : P.NodeSeed 0) : PMF (P.TruncSeeds 2) :=
  let h1 : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let anc := truncOneOf P g0
  Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
    (anc.extend <$> Cslib.OracleComp.pi fun v : Fin (P.numNodes 1) =>
      P.queryGoodOrArb 1 h1 (anc.toFull.primSetAt S 1 h1 v))

/-- Folding `rootRowStepPMF` over `0, …, P.numNodes 1 - 1` yields `rootRowPMF` at `ts₀`'s level-`0`
seed, forgetting all prior level-`1` entries of `ts₀`. -/
theorem foldRootRow_eq_rootRowPMF {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (ts₀ : P.TruncSeeds 2) :
    foldStepPMF (rootRowStepPMF P hcr S) 0 (P.numNodes 1) ts₀ =
      rootRowPMF P hcr S (ts₀.seed 0 (by decide) (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩) := by
  let h1 : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let g0 := ts₀.seed 0 (by decide) (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
  let anc := truncOneOf P g0
  let p : Fin (P.numNodes 1) → PMF (P.NodeSeed 1) := fun v =>
    Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
      (P.queryGoodOrArb 1 h1 (anc.toFull.primSetAt S 1 h1 v))
  let rowStep (k : ℕ) (row : Fin (P.numNodes 1) → P.NodeSeed 1) :
      PMF (Fin (P.numNodes 1) → P.NodeSeed 1) :=
    if hk : 0 + k < P.numNodes 1 then
      (p ⟨0 + k, hk⟩).map fun a => Function.update row ⟨0 + k, hk⟩ a
    else PMF.pure row
  have hts0 : anc.extend (ts₀.lastRow h1) = ts₀ := by
    have hres : ts₀.restrict = anc := by
      ext j hj hjd u
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rw [Subsingleton.elim u ⟨0, P.numNodes_pos 0⟩]
      rfl
    exact hres ▸ ts₀.extend_restrict_lastRow h1
  have hfold : ∀ (m i : ℕ) (row : Fin (P.numNodes 1) → P.NodeSeed 1),
      foldStepPMF (rootRowStepPMF P hcr S) i m (anc.extend row) =
        (foldStepPMF rowStep i m row).map anc.extend := by
    intro m
    induction m with
    | zero =>
      intro i row
      simp only [Cslib.WordRAM.foldStepPMF_zero, PMF.pure_map]
    | succ m ih =>
      intro i row
      rw [Cslib.WordRAM.foldStepPMF_succ, Cslib.WordRAM.foldStepPMF_succ, PMF.map_bind]
      have hstep : rootRowStepPMF P hcr S i (anc.extend row) = (rowStep i row).map anc.extend := by
        dsimp only [rootRowStepPMF, rowStep]
        simp only [Nat.zero_add]
        by_cases hk : i < P.numNodes 1
        · rw [dite_eq_left hk, dite_eq_left hk, PMF.map_comp,
            anc.primSetAt_extend_eq row S le_rfl h1 ⟨i, hk⟩]
          refine congrArg (PMF.map · _) (funext fun g1 => ?_)
          dsimp only [withTruncRootSeed, Function.comp_apply]
          rw [anc.restrict_extend, anc.lastRow_extend]
        · rw [dite_eq_right hk, dite_eq_right hk, PMF.pure_map]
      rw [hstep, PMF.bind_map]
      exact congrArg _ (funext fun row' => ih (i + 1) row')
  nth_rw 1 [← hts0]
  rw [hfold]
  dsimp only [rootRowPMF]
  rw [Cslib.OracleComp.evalWith_map]
  refine congrArg (PMF.map anc.extend) ?_
  ext row
  rw [Cslib.WordRAM.foldStepPMF_updateRange_apply p 0 (P.numNodes 1) (Nat.zero_add _).le,
    ite_eq_left (fun j hj => absurd hj (by omega)),
    Cslib.OracleComp.evalWith_pi_eq_piFin, Cslib.Probability.PMF.piFin_apply]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [Nat.zero_add, Fin.eta]
  rfl

/-- Sampling `g0` from `queryGoodOrArb 0` on `primSetZero P S` and then sampling the level-`1` row
via `rootRowPMF` matches `P.initIdealTrunc 2`. -/
theorem bind_rootRowPMF_eq_initIdealTrunc_two {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) :
    (Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P S))).bind (rootRowPMF P hcr S) =
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.initIdealTrunc 2 (Nat.le_succ_of_le P.two_le_depth) S) := by
  dsimp only [TreeSchedule.initIdealTrunc]
  rw [Cslib.OracleComp.evalWith_bind, Cslib.OracleComp.evalWith_bind,
    Cslib.OracleComp.evalWith_pure, PMF.pure_bind, Cslib.OracleComp.evalWith_map,
    Cslib.OracleComp.evalWith_pi_eq_piFin, PMF.bind_map]
  have h0 : Cslib.Probability.PMF.piFin (fun v : Fin (P.numNodes 0) =>
      Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb 0 (Nat.zero_le _) (TreeSchedule.TruncSeeds.empty.toFull.primSetAt S 0
          (Nat.zero_le _) v))) =
      (Cslib.OracleComp.evalWith (P.goodSeedLaw hcr)
        (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P S))).map
          (fun g0 _ => g0) := by
    ext row
    rw [Cslib.Probability.PMF.piFin_apply, Fintype.prod_subsingleton _ ⟨0, P.numNodes_pos 0⟩,
      SubtreeSample.primSetAt_zero, _root_.Cslib.Probability.PMF.map_apply_eq_of_unique _
        (funext fun v => congrArg row (Subsingleton.elim ⟨0, P.numNodes_pos 0⟩ v))
        (fun _ _ he => congrFun he ⟨0, P.numNodes_pos 0⟩)]
  rw [h0, PMF.bind_map]
  refine congrArg _ (funext fun g0 => ?_)
  dsimp only [rootRowPMF, truncOneOf, Function.comp_apply]

/-- When the level-`0` seed of `ts` is not good on `primSetZero P S'`, the `seeds` projection of
`P.stepIdealTrunc 2` equals `P.initIdealTrunc 2` as an `OracleComp`. -/
theorem stepIdealTrunc_two_eq_initIdealTrunc_of_root_bad {P : TreeSchedule}
    (S' : Finset (Fin P.paddedUniv)) (ts : P.TruncSeeds 2)
    (hbad : ¬P.IsGoodNodeSeed 0 (ts.seed 0 (by decide) (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
      (primSetZero P S')) :
    TreeSchedule.StepTruncResult.seeds <$>
        P.stepIdealTrunc 2 (Nat.le_succ_of_le P.two_le_depth) S' ts =
      P.initIdealTrunc 2 (Nat.le_succ_of_le P.two_le_depth) S' := by
  classical
  dsimp only [TreeSchedule.stepIdealTrunc, TreeSchedule.initIdealTrunc]
  have hneed0 : ∀ (rh : 0 < 0 → Fin (P.numNodes (0 - 1)) → Bool) (v : Fin (P.numNodes 0)),
      ((⟨TreeSchedule.TruncSeeds.empty, rh⟩ : P.StepTruncResult 0).parentRehashed v ||
        !decide (P.IsGoodNodeSeed 0 (ts.restrict.lastRow (Nat.zero_le _) v)
          (primSetZero P S'))) = true := by
    intro rh v
    have hbad' : ¬P.IsGoodNodeSeed 0 (ts.restrict.lastRow (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
        (primSetZero P S') := hbad
    rw [show (⟨TreeSchedule.TruncSeeds.empty, rh⟩ :
        P.StepTruncResult 0).parentRehashed v = false from rfl, Bool.false_or,
      Subsingleton.elim v ⟨0, P.numNodes_pos 0⟩, decide_eq_false hbad', Bool.not_false]
  simp only [pure_bind, map_bind, Functor.map_map, bind_map_left, SubtreeSample.primSetAt_zero]
  simp only [hneed0, ↓reduceIte]
  refine congrArg (Cslib.OracleComp.pi (fun v => P.queryGoodOrArb 0 (Nat.zero_le _)
    (primSetZero P S')) >>= ·) (funext fun row0 => ?_)
  have hneed1 : ∀ v : Fin (P.numNodes 1),
      ((⟨TreeSchedule.TruncSeeds.empty.extend row0, fun _ _ => true⟩ :
          P.StepTruncResult 1).parentRehashed v ||
        !decide (P.IsGoodNodeSeed 1 (ts.lastRow (Nat.one_le_of_lt P.two_le_depth) v)
          ((TreeSchedule.TruncSeeds.empty.extend row0).toFull.primSetAt S' 1
            (Nat.one_le_of_lt P.two_le_depth) v))) = true :=
    fun _ => Bool.true_or _
  simp only [hneed1, ↓reduceIte]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.Init

end
