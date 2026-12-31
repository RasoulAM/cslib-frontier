/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.OpsResizePeak
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.OpsResizeRealize
import CslibFrontier.Tactic.RealizeStore
import Mathlib.Tactic.FinCases

/-!
# Word-RAM Random-Swap Split-Tape Execution and Resize Runners

This module realizes `RandomSwap.execRmwPlan` and re-exports `RandomSwap.resizeClient`
realization (`OpsResize`, `OpsStageRealize`, `OpsResizePeak`, `OpsResizeRealize`) over multi-port
`Store.Prog` on `Basis.exact` (#5349), corresponding to
[LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5]
([arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39). All definitions and results are original formalization infrastructure.

* **Scope:** Fixed-seed deterministic simulation only (`192 ≤ wCell`, `L_r ∈ [wCell / 64,
  wCell / 32]`; probabilistic bounds in `Succinct.RandomSwap.Prob` and randomized seed sampling
  in `WordRAM.RandomSwap.Init` separate; #5349).
* **Shared `SplitOps` interface:** Parameterized by a six-operation `SplitOps` bundle (`rmwWord`,
  `rmwBit`, `allocWord`, `releaseWord`, `allocBit`, `releaseBit`) with state-dependent operation
  costs and a `maxTotal` peak-bit cap on allocations, shared with the standalone three-port
  instantiation in `CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.Port`.

## Main definitions

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ExecPlanArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encExecPlanArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.execRmwPlanProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ExecRmwPlanPre`: generic `execRmwPlan` runner
  and its `Basis.exact` precondition (re-exporting `RmwOpArgs`, `SplitOps`, `ResizeInfoArgs`, and
  `resizeFromInfoProg` from `OpsResize`).

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.execRmwPlanProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_execRmwPlan`: generic `StoreTriple`
  simulation and zero-work `Store.Realizes` for `execRmwPlanProg` (re-exporting
  `resizeFromInfoProg_storeTriple` and `realizes_resizeFromInfo`).

## Implementation notes

Supporting peak-frontier lemma:
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.execRmwPlanProg_peak_le` (re-exporting
`resizeFromInfoProg_peak_le`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.RandomSwap

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore Fits)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store
  (StoreTriple peak_bind peak_bind_pure post_of_storeTriple storeBind₀ storeBranchEqConst
    storeCallWith storePureConst storeTriple_bind_same storeWire)
open Cslib.DataStructure.Succinct (RmwPlan SplitOp)
open Cslib.DataStructure.Succinct.RandomSwap (execRmwPlan)

universe u

/-! ## Generic `execRmwPlan` runner -/

/-- Seven-word argument bundle for `execRmwPlanProg`. -/
structure ExecPlanArgs where
  /-- Five-word encoded `RmwPlan`. -/
  plan : PlanWords
  /-- Logical-slot bitmask. -/
  mask : ℕ
  /-- Logical-slot replacement value. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful seven-word encoding of `ExecPlanArgs`. -/
word_enc_structure encExecPlanArgs : ExecPlanArgs where
  plan : encPlanWords, mask : wordWords, val : wordWords

instance : WordEncoding ExecPlanArgs := ⟨7, encExecPlanArgs⟩

private theorem plan_hasWord_eq_one_iff {a : ExecPlanArgs} {pl : RmwPlan}
    (hpl : a.plan = PlanWords.ofRmwPlan pl) : a.plan.hasWord = 1 ↔ pl.hasWord = true := by
  rw [hpl]
  cases hb : pl.hasWord
  · simp only [PlanWords.ofRmwPlan, hb, Bool.toNat_false, Bool.false_eq_true, Nat.zero_ne_one]
  · simp only [PlanWords.ofRmwPlan, hb, Bool.toNat_true]

/-- Execute an encoded `RmwPlan` against any `SplitOps` backend. -/
def execRmwPlanProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) : ExecPlanArgs × Ctx → Store.Prog σ ℕ
  | (a, ctx) => do
    let wPart ←
      if a.plan.hasWord = 1 then do
        let old ← ops.rmwWord (ctx, ⟨a.plan.wIdx, a.mask &&& a.plan.wMask, a.val⟩)
        pure (old &&& a.plan.wMask)
      else
        pure 0
    let bPart ← rmwBitsProg ops.rmwBit (⟨a.plan.bOff, a.plan.bLen, a.mask, a.val⟩, ctx)
    pure (wPart ||| bPart)

/-- Exact-basis precondition for `execRmwPlanProg`, discharged by `execRmwPlanProg_storeTriple`. -/
@[expose] def ExecRmwPlanPre {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) (safe : SplitOps.Safe ι Ctx)
    (w : ℕ) (x : ExecPlanArgs × Ctx) (s : AddressSpaceStore ι) : Prop :=
  ∃ (wCell : ℕ) (pl : RmwPlan) (F : StoreFootprint ι)
    (opCost : SplitTape.State wCell → SplitOp → ℕ)
    (Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop) (e : SplitTape.State wCell),
    1 ≤ w ∧ x.1.plan = PlanWords.ofRmwPlan pl ∧ pl.bLen ≤ w ∧ pl.bOff + pl.bLen ≤ 2 ^ w ∧
      ops.RmwContract safe w wCell x.2 F opCost Rep ∧ Rep e s ∧
      (SplitTape.spec wCell).ValidHistory e
        ((SplitTape.spec wCell).clientHistory e (execRmwPlan pl x.1.mask x.1.val))

/-- Paired `ExecRmwPlanPre` and `StoreTriple` showing `execRmwPlanProg` simulates
`RandomSwap.execRmwPlan` with at most the accumulated `opCost`. -/
theorem execRmwPlanProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}
    {w wCell : ℕ} {a : ExecPlanArgs} {pl : RmwPlan} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    (hw : 1 ≤ w) (hpl : a.plan = PlanWords.ofRmwPlan pl)
    (hlen : pl.bLen ≤ w) (hbd : pl.bOff + pl.bLen ≤ 2 ^ w)
    (hc : ops.RmwContract safe w wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (execRmwPlan pl a.mask a.val))) :
    let p := execRmwPlan pl a.mask a.val
    ExecRmwPlanPre ops safe w (a, ctx) s ∧
      StoreTriple (σ := σ) w s (execRmwPlanProg ops (a, ctx))
        ((SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e p))
        F fun r s' =>
          r = (SplitTape.spec wCell).clientResult e p ∧
            Rep ((SplitTape.spec wCell).clientState e p) s' := by
  refine ⟨⟨wCell, pl, F, opCost, Rep, e, hw, hpl, hlen, hbd, hc, hrep, hv⟩, ?_⟩
  dsimp only [execRmwPlanProg, execRmwPlan]
  have hhas := plan_hasWord_eq_one_iff hpl
  rw [congrArg PlanWords.bOff hpl, congrArg PlanWords.bLen hpl]
  by_cases hwt : pl.hasWord = true
  · have hwIdx : a.plan.wIdx = pl.wIdx := congrArg PlanWords.wIdx hpl
    have hwMask : a.plan.wMask = pl.wMask := congrArg PlanWords.wMask hpl
    dsimp only [execRmwPlan] at hv ⊢
    simp only [hhas.mpr hwt, hwt, ↓reduceIte, hwIdx, hwMask, client_simps,
      StateTransitionSpec.run_nil, StateTransitionSpec.totalCost_nil, Nat.zero_add,
      Nat.add_zero] at hv ⊢
    obtain ⟨hv1, _, hv2, _⟩ := hv
    simp only [pure_bind]
    refine storeTriple_bind_same
      (hc.rmwWord_ok e s pl.wIdx (a.mask &&& pl.wMask) a.val hrep hv1.1).2
      (fun r1 s1 hr1 => ?_) le_rfl
    refine storeTriple_bind_same
      (rmwBitsProg_storeTriple (a := ⟨pl.bOff, pl.bLen, a.mask, a.val⟩)
        (fun e' s' p m v hr hv'' => (hc.rmwBit_ok e' s' p m v hr hv'').2) hr1.2 hv2)
      (fun r2 s2 hr2 => StoreTriple.pure
        ⟨by
          rw [hr1.1, hr2.1]
          rfl,
        hr2.2⟩) (Nat.add_zero _).le
  · have hwf : a.plan.hasWord ≠ 1 := fun h => hwt (hhas.mp h)
    dsimp only [execRmwPlan] at hv ⊢
    simp only [hwf, hwt, Bool.false_eq_true, ↓reduceIte, client_simps,
      StateTransitionSpec.run_nil, StateTransitionSpec.totalCost_nil, Nat.zero_add,
      Nat.add_zero] at hv ⊢
    obtain ⟨_, hv', _⟩ := hv
    simp only [pure_bind]
    refine storeTriple_bind_same
      (rmwBitsProg_storeTriple (a := ⟨pl.bOff, pl.bLen, a.mask, a.val⟩)
        (fun e' s' p m v hr hv'' => (hc.rmwBit_ok e' s' p m v hr hv'').2) hrep hv')
      (fun r2 s2 hr2 => StoreTriple.pure
        ⟨by rw [hr2.1, Nat.zero_or], hr2.2⟩) (Nat.add_zero _).le

/-- Unconditional per-port peak-frontier bound for `execRmwPlanProg` whenever `rmwWord` and
`rmwBit` preserve port `q`'s frontier and never raise its peak frontier. -/
theorem execRmwPlanProg_peak_le {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} (ops : SplitOps σ Ctx) (a : ExecPlanArgs) (ctx : Ctx)
    (s : AddressSpaceStore ι) (q : ι)
    (hword : ∀ t x, Store.peak (ops.rmwWord x) t q ≤ (t q).frontier ∧
      ((Store.spec σ 0).clientState t (ops.rmwWord x) q).frontier = (t q).frontier)
    (hbit : ∀ t x, Store.peak (ops.rmwBit x) t q ≤ (t q).frontier ∧
      ((Store.spec σ 0).clientState t (ops.rmwBit x) q).frontier = (t q).frontier) :
    Store.peak (execRmwPlanProg ops (a, ctx)) s q ≤ (s q).frontier := by
  have hbits : ∀ t (b : RmwBitsArgs),
      Store.peak (rmwBitsProg ops.rmwBit (b, ctx)) t q ≤ (t q).frontier := fun t b => by
    let wc := b.off + b.len + 1
    let init0 := SplitTape.State.empty wc (by omega)
    let init := (SplitTape.spec wc).clientState init0
      (SplitTape.repeatProg (SplitTape.call .allocBit) (b.off + b.len))
    have hrep : init0.bitLen + (b.off + b.len) < 2 * wc := by
      change 0 + (b.off + b.len) < 2 * (b.off + b.len + 1)
      omega
    have ha := SplitTape.repeatProg_allocBit init0 hrep
    have hv := SplitTape.rmwBits_valid init b.off b.len b.mask b.val (by
      rw [ha.2.2.1]
      exact Nat.le_add_left _ _)
    exact rmwBitsProg_peak_le (Rep := fun _ u => (u q).frontier = (t q).frontier)
      (fun _ _ hr _ _ => hr.le)
      (fun _ u _ _ _ hr _ _ _ => ⟨(hbit u _).1.trans_eq hr, (hbit u _).2.trans hr⟩)
      rfl hv
  dsimp only [execRmwPlanProg]
  by_cases hw : a.plan.hasWord = 1
  · simp only [hw, ↓reduceIte, pure_bind]
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, PFunctor.FreeM.bind_eq_bind, peak_bind_pure]
    exact max_le (hword s _).1 ((hbits _ _).trans_eq (hword s _).2)
  · simp only [hw, ↓reduceIte, pure_bind, peak_bind_pure]
    exact hbits s _

private def execWordArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ExecPlanArgs → Store.Prog σ RmwOpArgs
  | a => pure ⟨a.plan.wIdx, a.mask &&& a.plan.wMask, a.val⟩

private theorem realizes_execWordArg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Store.Realizes σ .exact execWordArgProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => Fits w (a.mask &&& a.plan.wMask)) (fun _ _ => 0) := by
  realize

private def execWordResProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ExecPlanArgs × ℕ → Store.Prog σ ℕ
  | (a, old) => pure (old &&& a.plan.wMask)

private theorem realizes_execWordRes {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Store.Realizes σ .exact execWordResProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def execBitsArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ExecPlanArgs → Store.Prog σ RmwBitsArgs
  | a => pure ⟨a.plan.bOff, a.plan.bLen, a.mask, a.val⟩

private theorem realizes_execBitsArg {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Store.Realizes σ .exact execBitsArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def execPlanOutProg {ι : Type u} {σ : AddressSpaceSig ι} : ℕ × ℕ → Store.Prog σ ℕ
  | (wPart, bPart) => pure (wPart ||| bPart)

private theorem realizes_execPlanOut {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} :
    Store.Realizes σ .exact execPlanOutProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  exact Nat.or_lt_two_pow (Wire.fst.encode_word d ▸ hwords _) (Wire.snd.encode_word d ▸ hwords _)

private theorem realizes_execRmwPlan_word {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} [WordEncoding Ctx] {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}
    (hword : Store.Realizes σ .exact ops.rmwWord WordEncoding.encode WordEncoding.encode
      safe.rmwWord (fun _ _ => 0)) :
    Store.Realizes σ .exact
      (fun ((a, ctx) : ExecPlanArgs × Ctx) =>
        if a.plan.hasWord = 1 then do
          let old ← ops.rmwWord (ctx, ⟨a.plan.wIdx, a.mask &&& a.plan.wMask, a.val⟩)
          pure (old &&& a.plan.wMask)
        else pure 0)
      WordEncoding.encode WordEncoding.encode
      (fun w ((a, ctx) : ExecPlanArgs × Ctx) s =>
        1 ≤ w ∧
          (a.plan.hasWord = 1 →
            Fits w (a.mask &&& a.plan.wMask) ∧
              safe.rmwWord w (ctx, ⟨a.plan.wIdx, a.mask &&& a.plan.wMask, a.val⟩) s))
      (fun _ _ => 0) := by
  let wHas : Wire (fun a : ExecPlanArgs => a.plan.hasWord) :=
    { ix := fun _ => ⟨0, by decide⟩, encode_eq := fun _ i => by
        fin_cases i
        rfl }
  let h2 := storeCallWith Wire.fst (realizes_execWordArg (σ := σ)) Wire.snd hword
  let wRes : Wire (fun x : (ExecPlanArgs × Ctx) × ℕ => (x.1.1, x.2)) :=
    (Wire.fst.comp Wire.fst).prod Wire.snd
  let hpos : Store.Realizes σ .exact
      (fun ((a, ctx) : ExecPlanArgs × Ctx) => do
        let old ← ops.rmwWord (ctx, ⟨a.plan.wIdx, a.mask &&& a.plan.wMask, a.val⟩)
        pure (old &&& a.plan.wMask))
      WordEncoding.encode WordEncoding.encode
      (fun w ((a, ctx) : ExecPlanArgs × Ctx) s => Fits w (a.mask &&& a.plan.wMask) ∧
        safe.rmwWord w (ctx, ⟨a.plan.wIdx, a.mask &&& a.plan.wMask, a.val⟩) s)
      (fun _ _ => 0) :=
    ((storeBind₀ h2 (storeWire wRes (realizes_execWordRes (σ := σ)))).congr
      fun (a, ctx) => by
        simp only [execWordArgProg, execWordResProg, PFunctor.FreeM.bind_eq_bind,
          pure_bind]).consequence_valid fun w ⟨a, ctx⟩ s _ _ _ ⟨hf, hs⟩ => by
      refine ⟨⟨hf, ?_⟩, trivial⟩
      simpa only [execWordArgProg, StateTransitionSpec.clientResult_pure,
        StateTransitionSpec.clientState_pure] using hs
  refine (storeBranchEqConst (wHas.comp Wire.fst) 1 hpos (storePureConst 0)).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _ ⟨hw, hbr⟩
  refine ⟨Nat.one_lt_two_pow (Nat.ne_of_gt hw), ?_⟩
  by_cases hf : a.plan.hasWord = 1
  · rw [ite_eq_left hf]
    exact hbr hf
  · rw [ite_eq_right hf]
    exact Nat.two_pow_pos w

private theorem execRmwPlan_bits_pre {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}
    {w K : ℕ} {a : ExecPlanArgs} {ctx : Ctx}
    {s : AddressSpaceStore ι} {pl : RmwPlan} {F : StoreFootprint ι}
    {opCost : SplitTape.State K → SplitOp → ℕ}
    {Rep : SplitTape.State K → AddressSpaceStore ι → Prop}
    {e : SplitTape.State K} (hw1 : 1 ≤ w) (hpl : a.plan = PlanWords.ofRmwPlan pl)
    (hlen : pl.bLen ≤ w) (hbd : pl.bOff + pl.bLen ≤ 2 ^ w)
    (hc : ops.RmwContract safe w K ctx F opCost Rep)
    (hrep : Rep e s)
    (hv : (SplitTape.spec K).ValidHistory e
      ((SplitTape.spec K).clientHistory e (execRmwPlan pl a.mask a.val))) :
    RmwBitsPre ops.rmwBit safe.rmwBit w (⟨a.plan.bOff, a.plan.bLen, a.mask, a.val⟩, ctx)
      ((Store.spec σ 0).clientState s (if a.plan.hasWord = 1 then do
        let old ← ops.rmwWord (ctx, ⟨a.plan.wIdx, a.mask &&& a.plan.wMask, a.val⟩)
        pure (old &&& a.plan.wMask) else pure 0)) := by
  have hhas := plan_hasWord_eq_one_iff hpl
  by_cases hwf : a.plan.hasWord = 1
  · have hwt : pl.hasWord = true := hhas.mp hwf
    dsimp only [execRmwPlan] at hv
    simp only [hwt, ite_eq_left, client_simps, StateTransitionSpec.run_nil] at hv
    obtain ⟨hv1, _, hv2, _⟩ := hv
    have hrw := hc.rmwWord_ok e s pl.wIdx (a.mask &&& pl.wMask) a.val hrep hv1.1
    have hst :
        (Store.spec σ 0).clientState s
          (if a.plan.hasWord = 1 then do
            let old ← ops.rmwWord (ctx, ⟨a.plan.wIdx, a.mask &&& a.plan.wMask, a.val⟩)
            pure (old &&& a.plan.wMask)
          else pure 0) =
        (Store.spec σ 0).clientState s
          (ops.rmwWord (ctx, ⟨pl.wIdx, a.mask &&& pl.wMask, a.val⟩)) := by
      simp only [ite_eq_left hwf, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_pure, congrArg PlanWords.wIdx hpl,
        congrArg PlanWords.wMask hpl]
      dsimp only [PlanWords.ofRmwPlan]
    rw [hst]
    refine ⟨K, F, opCost, Rep, _, hw1, congrArg PlanWords.bLen hpl ▸ hlen,
      congrArg PlanWords.bOff hpl ▸ congrArg PlanWords.bLen hpl ▸ hbd,
      hc.rmwBit_ok, (post_of_storeTriple hrw.2).2,
      congrArg PlanWords.bOff hpl ▸ congrArg PlanWords.bLen hpl ▸ hv2⟩
  · have hwt : pl.hasWord = false := by
      cases hc_b : pl.hasWord
      · rfl
      · exact False.elim (hwf (hhas.mpr hc_b))
    dsimp only [execRmwPlan] at hv
    simp only [hwt, Bool.false_eq_true, ↓reduceIte, client_simps, StateTransitionSpec.run_nil] at hv
    have hst :
        (Store.spec σ 0).clientState s
          (if a.plan.hasWord = 1 then do
            let old ← ops.rmwWord (ctx, ⟨a.plan.wIdx, a.mask &&& a.plan.wMask, a.val⟩)
            pure (old &&& a.plan.wMask)
          else pure 0) = s := by
      simp only [ite_eq_right hwf, StateTransitionSpec.clientState_pure]
    rw [hst]
    exact ⟨K, F, opCost, Rep, e, hw1, congrArg PlanWords.bLen hpl ▸ hlen,
      congrArg PlanWords.bOff hpl ▸ congrArg PlanWords.bLen hpl ▸ hbd,
      hc.rmwBit_ok, hrep,
      congrArg PlanWords.bOff hpl ▸ congrArg PlanWords.bLen hpl ▸ hv.2.1⟩

/-- Zero-work exact-basis realization of `execRmwPlanProg` from `rmwWord` and `rmwBit` alone. -/
theorem realizes_execRmwPlan {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} [WordEncoding Ctx] {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}
    (hword : Store.Realizes σ .exact ops.rmwWord WordEncoding.encode WordEncoding.encode
      safe.rmwWord (fun _ _ => 0))
    (hbit : Store.Realizes σ .exact ops.rmwBit WordEncoding.encode WordEncoding.encode
      safe.rmwBit (fun _ _ => 0))
    (hcost : ∀ w x s, safe.rmwBit w x s → 1 ≤ Store.cost (ops.rmwBit x) s) :
    Store.Realizes σ .exact (execRmwPlanProg ops) WordEncoding.encode WordEncoding.encode
      (ExecRmwPlanPre ops safe) (fun _ _ => 0) := by
  have hbits := realizes_rmwBits hbit fun w (c, a) s hs => hcost w _ s hs
  let wBArgs : Wire (fun x : ExecPlanArgs × Ctx => x.1) := Wire.fst
  let wBCall : Wire (fun x : (ExecPlanArgs × Ctx) × RmwBitsArgs => (x.2, x.1.2)) :=
    Wire.snd.prod (Wire.snd.comp Wire.fst)
  have htail : Store.Realizes σ .exact
      (fun ((a, ctx) : ExecPlanArgs × Ctx) =>
        rmwBitsProg ops.rmwBit (⟨a.plan.bOff, a.plan.bLen, a.mask, a.val⟩, ctx))
      WordEncoding.encode WordEncoding.encode
      (fun w ((a, ctx) : ExecPlanArgs × Ctx) s =>
        RmwBitsPre ops.rmwBit safe.rmwBit w
          (⟨a.plan.bOff, a.plan.bLen, a.mask, a.val⟩, ctx) s)
      (fun _ _ => 0) :=
    ((storeBind₀ (storeWire wBArgs (realizes_execBitsArg (σ := σ)))
      (storeWire wBCall hbits)).congr fun (a, ctx) => by
        dsimp only [execBitsArgProg]
        rw [PFunctor.FreeM.bind_eq_bind, pure_bind]).consequence_valid (by
      rintro w ⟨a, ctx⟩ s _ _ _ h
      refine ⟨trivial, ?_⟩
      simp only [execBitsArgProg, StateTransitionSpec.clientResult_pure,
        StateTransitionSpec.clientState_pure]
      exact h)
  let wOut : Wire (fun x : ((ExecPlanArgs × Ctx) × ℕ) × ℕ => (x.1.2, x.2)) :=
    (Wire.snd.comp Wire.fst).prod Wire.snd
  have hfull := (storeBind₀ (realizes_execRmwPlan_word hword)
      (storeBind₀ (storeWire Wire.fst htail)
        (storeWire wOut (realizes_execPlanOut (σ := σ))))).congr
      (p' := execRmwPlanProg ops) fun (a, ctx) => by
        dsimp only [execRmwPlanProg, execPlanOutProg]
        by_cases hw : a.plan.hasWord = 1
        · simp only [hw, ↓reduceIte, PFunctor.FreeM.bind_eq_bind, bind_assoc]
        · simp only [hw, ↓reduceIte, PFunctor.FreeM.bind_eq_bind]
  refine hfull.consequence_valid ?_
  rintro w ⟨a, ctx⟩ s hfits _ _ ⟨wCell, pl, F, opCost, Rep, e, hw1, hpl, hlen, hbd, hc, hrep, hv⟩
  have hhas := plan_hasWord_eq_one_iff hpl
  refine ⟨⟨hw1, ?_⟩, ⟨?_, trivial⟩⟩
  · intro hwf
    have hwt : pl.hasWord = true := hhas.mp hwf
    dsimp only [execRmwPlan] at hv
    simp only [hwt, ite_eq_left, client_simps] at hv
    have hm : a.mask < 2 ^ w := by
      have hf5 := hfits (Fin.castAdd (WordEncoding.width Ctx) ⟨5, by decide⟩)
      simp only [WordEncoding.encode, Function.Embedding.trans_apply,
        Function.Embedding.prodMap, Equiv.coe_toEmbedding, Fin.appendEquiv,
        Equiv.coe_fn_mk, Fin.append_left] at hf5
      exact hf5
    exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left hm,
      congrArg PlanWords.wIdx hpl ▸ congrArg PlanWords.wMask hpl ▸
        (hc.rmwWord_ok e s pl.wIdx (a.mask &&& pl.wMask) a.val hrep hv.1.1).1⟩
  · exact execRmwPlan_bits_pre hw1 hpl hlen hbd hc hrep hv

end Cslib.DataStructure.Succinct.WordRAM.RandomSwap

end
