/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch.Core
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.PhysCommon
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch.Wrappers
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.Exec
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import Mathlib.Tactic.Ring

/-!
# Seven-Port Sentinel-Padded Dispatcher (`Dispatch.Phys`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5). Composes the eight deterministic primitives from `Dispatch.Wrappers` with
`SubtreeRehash.exists_subtreeRehash_core` (levels `1 ≤ ℓ₀ ≤ depth`) and
`GlobalRehash.exists_globalRehash_phys` (level `0`) into the parameter-free, width-free
(`¬ReadsWidth`) seven-port `physSig` dictionary dispatcher `exists_opPhys`.

Every quiescent state holds `P.cap` internal keys with `padCard = 1` (untouched after
initialization). Each call loads constants `0, 1, 2` and runs a deterministic `query` on the target
key: queries return immediately in `764 * cQ * (maxLevelStepCost q_min p_max + 1) + 6` steps
(`CodeExecPeak`), present inserts overwrite in place, absent deletes return immediately, and absent
inserts or present deletes write the updated sentinel counter and execute a delete-then-insert swap
of two padded steps on `physSig` (telescoped via `CodeExecDist.seq_potential`).

## Main definitions

* `OpPhysConsts`: universal scratch-count, potential-weight, and cost constants returned by
  `exists_opPhys`.
* `updAmortBound`: `noncomputable` parameterized per-update amortized cost expression in `ℝ≥0∞`.
* `OpPhysSpec`: full width-independence, deterministic-query, and coupled-update contract for a
  seven-port `physSig` dispatcher.

## Main results

* `exists_opPhys`: existence of universal constants `OpPhysConsts` and a parameter-free seven-port
  `physSig` emitter satisfying `OpPhysSpec`.

## Implementation notes

* `updAmortBound` is `noncomputable` because it calls `leafRoundsOf`, `rehashSqCost`, and
  `idealStepSeedLaw`.
* Fixed registers `0..15` hold `tag`, `argU`, `argV`, `resTag`, `resVal`, `0`, `1`, `2`, `depth`,
  the five swap arguments `(dTag, dIdx, iTag, iIdx, iVal)`, `sentCount`, and the path-check result;
  registers `16 .. 16 + nWk - 1` form the shared scratch bank. End-to-end closed boundary witnesses
  live in `Dispatch.Ops`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

open Cslib.WordRAM
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak)
open Cslib.WordRAM.AddressSpace.CodeExecDist (of_codeExecPeak_eq)
open Cslib.WordRAM.AddressSpace.Code
  (readsWidth_branch readsWidth_mapPort readsWidth_op readsWidth_seq readsWidth_skip)
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState
  (hasBadSeedOn not_isGoodNodeSeed_at_changed seeds_rawOverwrite sentCount_rawOverwrite
    wellFormedPadded_normalDeleteMem wellFormedPadded_rawOverwrite)
open Cslib.Probability.PMF
  (bind_congr_on_support map_congr_on_support tsum_map_mul tsum_pure_mul)
open GlobalRehash Layout RootStorage SubtreePrePass SubtreeRebuild SubtreeRehash
open SubtreeSample SubtreeSpace
open scoped ENNReal

/-! ## Section 1: Public Seven-Port Dispatcher Contracts -/

/-- Universal parameter-free scratch-register count, potential weight, and cost multipliers
witnessed by `exists_opPhys`. -/
structure OpPhysConsts where
  /-- Number of scratch registers above the `16` fixed dispatch registers (`3 ≤ nWk`). -/
  nWk : ℕ
  /-- Shared `rootForestPot` multiplier. -/
  potWeight : ℕ
  /-- Query realization factor (query runs in `764 * cQ * (maxLevelStepCost + 1) + 6` steps). -/
  cQ : ℕ
  /-- Base per-update multiplier of `(maxLevelStepCost + 1) * (depth + 1)`. -/
  cBase : ℕ
  /-- Rehash multiplier of `(maxLevelStepCost + 1)` times the quadratic rehash-size weight. -/
  cReh : ℕ

/-- `noncomputable` parameterized per-update amortized cost bound in `ℝ≥0∞` (base `cB`,
leaf-matching rounds `cR`, and quadratic rehash `cH`), shared between the seven-port dispatcher and
its flat lowering. -/
@[expose] noncomputable def updAmortBound {U V n R p_min q_min p_max q_max : ℕ}
    (cB cR cH : ℕ) (h : ValidRegime U V n R p_min q_min p_max q_max)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (s : Dictionary.State U) (o : Dynamic.Op U)
    (sw : (canonicalSchedule h).SeedAssignment × WaitEntries) : ℝ≥0∞ :=
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  let Mq := maxLevelStepCost q_min p_max + 1
  let D := P.depth + 1
  match opSwapKeys h s o with
  | none => ((cB * Mq * D : ℕ) : ℝ≥0∞)
  | some (z, x) =>
    let S₀ := canonPaddedSet h s
    let S₁ := S₀.erase z
    let S₂ := Insert.insert x S₁
    ((cB * Mq * D : ℕ) : ℝ≥0∞) +
      ((cR * leafRoundsOf P scheme sw S₀ z : ℕ) : ℝ≥0∞) +
      ((cH * Mq : ℕ) : ℝ≥0∞) *
        ((rehashSqCost P sw.1 S₁ : ℝ≥0∞) +
          ∑' g₁, idealStepSeedLaw P hcr S₁ sw.1 g₁ * (rehashSqCost P g₁ S₂ : ℝ≥0∞))

/-- Full contract of a parameter-free seven-port `physSig` dictionary dispatcher: `3 ≤ c.nWk`,
width independence, deterministic `O_{q_min, p_max}(1)` queries, and coupled `opSeedWaitLaw`
updates with exact initial-frontier peaks and an amortized `rootForestPot` expected-time bound. -/
@[expose] def OpPhysSpec (c : OpPhysConsts)
    (emit : ∀ {r : ℕ}, 16 + c.nWk ≤ r → Cslib.WordRAM.AddressSpace.Code physSig .exact r) : Prop :=
  3 ≤ c.nWk ∧
  ∀ {r : ℕ} (hr : 16 + c.nWk ≤ r),
    ¬(emit hr).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {s : Dictionary.State U} (x : Cslib.WordRAM.AddressSpace.Data PhysPort r),
      let fe := (canonicalTreeLayout h w 0).fe
      let xm := (x.addressSpaces .core).mem
      let h5 : 5 ≤ r := Nat.le_trans (by decide) ((Nat.le_add_right 16 _).trans hr)
      Fits w U → Fits w V → PhysRehashReady h w x → CoreTreeRep h w scheme s xm →
      (∀ u : Fin U,
        x.regs ⟨0, Nat.lt_of_lt_of_le (by decide) h5⟩ = 0 →
        x.regs ⟨1, Nat.lt_of_lt_of_le (by decide) h5⟩ = u.val →
        ∃ y : Cslib.WordRAM.AddressSpace.Data PhysPort r,
          CodeExecPeak w (emit hr) x
            (fun z pk => z = y ∧ ∀ q, pk q = (x.addressSpaces q).frontier)
            (764 * c.cQ * (maxLevelStepCost q_min p_max + 1) + 6) ∧
          y.regs ⟨3, Nat.lt_of_lt_of_le (by decide) h5⟩ = (if (s u).isSome then 1 else 0) ∧
          y.regs ⟨4, Nat.lt_of_lt_of_le (by decide) h5⟩ = (s u).getD 0 ∧
          CoreTreeRep h w scheme s (y.addressSpaces .core).mem ∧
          rootForestPot fe (y.addressSpaces .core).mem = rootForestPot fe xm ∧
          obsSWMem h w (y.addressSpaces .core).mem = obsSWMem h w xm) ∧
      (∀ o : Dynamic.Op U, (∀ u, o ≠ .query u) → Dynamic.valid V n s o →
        opPhysArgMatch (Nat.le_trans (by decide) h5) o x.regs →
        ∃ (μ : PMF (Cslib.WordRAM.AddressSpace.Data PhysPort r)) (T : ℝ≥0∞),
          CodeExecDist w (emit hr) x (fun q => (x.addressSpaces q).frontier) T μ ∧
          μ.map (fun z => obsSWMem h w (z.addressSpaces .core).mem) =
            opSeedWaitLaw h s o (obsSWMem h w xm) ∧
          (∀ z ∈ μ.support,
            CoreTreeRep h w scheme (Dynamic.step s o).1 (z.addressSpaces .core).mem) ∧
          T + ∑' z, μ z *
              ((c.potWeight * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
            ((c.potWeight * rootForestPot fe xm : ℕ) : ℝ≥0∞) +
              updAmortBound c.cBase (112 * c.potWeight) c.cReh
                h scheme s o (obsSWMem h w xm))

/-! ## Section 2: Emitter Bundle, Register Layout, and `physSig` Glue -/

private abbrev PhCode (r : ℕ) := Cslib.WordRAM.AddressSpace.Code physSig .exact r
private abbrev PhCCode (r : ℕ) := Cslib.WordRAM.AddressSpace.Code coreSig .exact r
private abbrev PhData (r : ℕ) := Cslib.WordRAM.AddressSpace.Data PhysPort r
private abbrev PhCData (r : ℕ) := Cslib.WordRAM.AddressSpace.Data CorePort r

private def PhSubSpec (nS cPot cTot : ℕ)
    (emit : ∀ {r : ℕ}, (Fin 7 → Fin r) → (Fin (1 + nS) → Fin r) → PhCCode r) : Prop :=
  ∀ {r : ℕ} (src : Fin 7 → Fin r) (tmp : Fin (1 + nS) → Fin r),
    Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
    ¬(emit src tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w padCard ℓ₀ : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {st : (canonicalSchedule h).TreeState} {d d' : (canonicalSchedule h).PaddedDict}
      {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
      {key : Fin (canonicalSchedule h).paddedUniv} {a : PrePassArgs} (x : PhCData r),
      CoreRehashReady h w x → x.regs ∘ src = encode a →
      ∀ ctx : RehashFullCtx h w padCard ℓ₀ hℓ₀ scheme st d d' storeLvl key a
        (x.addressSpaces .core).mem,
      let P := canonicalSchedule h
      let fe := (canonicalTreeLayout h w 0).fe
      let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ key
      let B := cTot * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2
      ∃ (μ : PMF (PhCData r)) (T : ℝ≥0∞),
        CodeExecDist w (emit src tmp) x (fun t => (x.addressSpaces t).frontier) T μ ∧
        (¬ P.IsGoodNodeSeed ℓ₀ (st.seeds.seed ℓ₀ hℓ₀ u₀)
            (st.seeds.primSetAt (P.paddedDom d') ℓ₀ hℓ₀ u₀) →
          μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
            idealStepSeedLaw P (canonicalSchedule_concentrationReady h) (P.paddedDom d') st.seeds) ∧
        (∀ z ∈ μ.support, CoreRehashFrame h w tmp x z ∧
          RebuildSpliceOut h w padCard ℓ₀ a.opMode ctx.lvl_pos hℓ₀ scheme st
            (coreSeedsOf h w (z.addressSpaces .core).mem) d d' key (z.addressSpaces .core).mem) ∧
        ∀ K, cPot ≤ K → T + ∑' z, μ z *
            ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
          ((K * rootForestPot fe (x.addressSpaces .core).mem + K * B : ℕ) : ℝ≥0∞)

private def PhGlobSpec (nS cTot : ℕ)
    (emit : ∀ {r : ℕ}, (Fin 4 → Fin r) → (Fin nS → Fin r) → PhCode r) : Prop :=
  ∀ {r : ℕ} (src : Fin 4 → Fin r) (tmp : Fin nS → Fin r),
    Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
    ¬(emit src tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      (c : GlobalSampleCtx h) (insVal : ℕ) (d' : (canonicalSchedule h).PaddedDict) (x : PhData r),
      let P := canonicalSchedule h
      let fe := (canonicalTreeLayout h c.w 0).fe
      let B := cTot * (maxLevelStepCost q_min p_max + 1) * n ^ 2
      GlobalRehashDictMode c insVal d' → PhysRehashReady h c.w x →
      x.regs ∘ src = encode (⟨c.opMode, c.tag, c.idx, insVal⟩ : GlobalRehashArgs) →
      TreeStoreRep h c.w c.scheme c.st c.padCard (coreView h c.w 0 (x.addressSpaces .core).mem) →
      ∃ (μ : PMF (PhData r)) (T : ℝ≥0∞),
        CodeExecDist c.w (emit src tmp) x (fun q => (x.addressSpaces q).frontier) T μ ∧
        (¬ P.IsGoodNodeSeed 0 (c.st.seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
            (primSetZero P c.S') →
          μ.map (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
            idealStepSeedLaw P (canonicalSchedule_concentrationReady h) c.S' c.st.seeds) ∧
        (∀ z ∈ μ.support, GlobalRehashPost c d' tmp x z) ∧
        ∀ K : ℕ, T + ∑' z, μ z *
            ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
          ((K * rootForestPot fe (x.addressSpaces .core).mem + B + K * (10100 * n) : ℕ) : ℝ≥0∞)

private structure PhBundle where
  W : DispatchPrimOps
  (nSub cPot cSub : ℕ)
  eSub : ∀ {r : ℕ}, (Fin 7 → Fin r) → (Fin (1 + nSub) → Fin r) → PhCCode r
  (nGlob cGlob : ℕ)
  eGlob : ∀ {r : ℕ}, (Fin 4 → Fin r) → (Fin nGlob → Fin r) → PhCode r
  hSub : PhSubSpec nSub cPot cSub eSub
  hGlob : PhGlobSpec nGlob cGlob eGlob

private abbrev PhBundle.nWk (E : PhBundle) : ℕ := max E.W.nPrim (max (1 + E.nSub) E.nGlob)
private abbrev PhBundle.K (E : PhBundle) : ℕ := max 1 (max E.cPot (max E.W.cIns E.W.cDel))
private abbrev PhBundle.cReh0 (E : PhBundle) : ℕ := E.K * max E.cSub (E.cGlob + 10100)
private abbrev PhBundle.cReh (E : PhBundle) : ℕ := E.cReh0 + 100 * E.W.cCI
private abbrev PhBundle.cPadDel (E : PhBundle) : ℕ := 242 * E.W.cCD + 710 * E.K + 5
private abbrev PhBundle.cPadIns (E : PhBundle) : ℕ := 310 * E.W.cCI + 1848 * E.K + 5
private abbrev PhBundle.cSwap (E : PhBundle) : ℕ := 2 + 92 * E.W.cWS + E.cPadDel + E.cPadIns
private abbrev PhBundle.cSwapArm (E : PhBundle) : ℕ := 90 * E.W.cRS + 7 + E.cSwap
private abbrev PhBundle.cBase (E : PhBundle) : ℕ :=
  764 * E.W.cQ + 822 * E.W.cOW + 90 * E.W.cRS + 92 * E.W.cWS + E.cPadDel + E.cPadIns + 20

private theorem PhBundle.prim_le (E : PhBundle) : E.W.nPrim ≤ E.nWk := Nat.le_max_left _ _
private theorem PhBundle.sub_le (E : PhBundle) : 1 + E.nSub ≤ E.nWk :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
private theorem PhBundle.glob_le (E : PhBundle) : E.nGlob ≤ E.nWk :=
  (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
private theorem PhBundle.prim_r {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) :
    16 + E.W.nPrim ≤ r := (Nat.add_le_add_left E.prim_le 16).trans hr
private theorem PhBundle.sub_r {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) :
    16 + (1 + E.nSub) ≤ r := (Nat.add_le_add_left E.sub_le 16).trans hr
private theorem PhBundle.glob_r {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) :
    16 + E.nGlob ≤ r := (Nat.add_le_add_left E.glob_le 16).trans hr
private theorem PhBundle.le18 {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : 18 ≤ r := by
  have h3 := E.W.three_le_nPrim
  have hp := E.prim_r hr
  omega
private theorem PhBundle.cSwap_le (E : PhBundle) :
    2 + 92 * E.W.cWS + (E.cPadDel + E.cPadIns) ≤ E.cSwap := (Nat.add_assoc _ _ _).symm.le
private theorem PhBundle.cBase_of (E : PhBundle) {cArm g : ℕ}
    (hc : cArm ≤ 822 * E.W.cOW ∨ cArm ≤ E.cSwapArm) (hg : g ≤ 6) :
    764 * E.W.cQ + cArm + 5 + g ≤ E.cBase := by
  dsimp only [PhBundle.cBase, PhBundle.cSwapArm, PhBundle.cSwap] at hc ⊢
  omega

private abbrev phReg {r : ℕ} (h18 : 18 ≤ r) (i : ℕ) (hi : i < 18 := by decide) : Fin r :=
  ⟨i, hi.trans_le h18⟩
private abbrev phWk {r : ℕ} (k : ℕ) (hk : 16 + k ≤ r) : Fin k → Fin r := grRegSlice id 16 k hk
private abbrev phPWk {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : Fin E.W.nPrim → Fin r :=
  phWk E.W.nPrim (E.prim_r hr)
private theorem phWk_inj {r k : ℕ} (hk : 16 + k ≤ r) : Function.Injective (phWk k hk) :=
  Layout.slice_inj Function.injective_id hk
private theorem phNe_wk {r k : ℕ} (hk : 16 + k ≤ r) {a : Fin r} (ha : a.val < 16) (j : Fin k) :
    a ≠ phWk k hk j := grNe_regSlice Function.injective_id hk ha j
private theorem phPWk_inj {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) :
    Function.Injective (phPWk E hr) := phWk_inj (E.prim_r hr)
private theorem phNe_pwk {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    (i : ℕ) (ha : i < 16) (j : Fin E.W.nPrim) :
    phReg (E.le18 hr) i (Nat.lt_trans ha (by decide)) ≠ phPWk E hr j :=
  phNe_wk (E.prim_r hr) ha j
private theorem phSet_ne {r v i k : ℕ} {h18 : 18 ≤ r} {hi : i < 18} {hk : k < 18}
    {x : PhData r} (hne : i ≠ k) :
    (x.set (phReg h18 k hk) v).regs (phReg h18 i hi) = x.regs (phReg h18 i hi) :=
  grSet_regs_ne (a := phReg h18 i hi) (b := phReg h18 k hk) Function.injective_id hne
private theorem phSet_self {r v i : ℕ} {h18 : 18 ≤ r} {hi : i < 18} {x : PhData r} :
    (x.set (phReg h18 i hi) v).regs (phReg h18 i hi) = v := by
  rw [AddressSpace.Data.set_regs, Function.update_self]

private theorem phPeak_seq {r w b₁ b₂ : ℕ} {c₁ c₂ : PhCode r} {x y z : PhData r}
    (h₁ : CodeExecPeak w c₁ x (fun u p => u = y ∧ ∀ q, p q = (x.addressSpaces q).frontier) b₁)
    (hfr : ∀ q, (y.addressSpaces q).frontier = (x.addressSpaces q).frontier)
    (h₂ : CodeExecPeak w c₂ y (fun u p => u = z ∧ ∀ q, p q = (y.addressSpaces q).frontier) b₂) :
    CodeExecPeak w (.seq c₁ c₂) x
      (fun u p => u = z ∧ ∀ q, p q = (x.addressSpaces q).frontier) (b₁ + b₂) :=
  h₁.seq_eq_same (fun q => (hfr q).ge)
    (h₂.mono (fun _ _ ⟨hu, hp⟩ => ⟨hu, fun q => (hp q).trans (hfr q)⟩) le_rfl)

private def phCopy5 {r : ℕ} (h18 : 18 ≤ r) (s0 s1 s2 s3 s4 : Fin r) : PhCode r :=
  .seq (.op (.copy (phReg h18 9) s0)) <|
  .seq (.op (.copy (phReg h18 10) s1)) <|
  .seq (.op (.copy (phReg h18 11) s2)) <|
  .seq (.op (.copy (phReg h18 12) s3))
    (.op (.copy (phReg h18 13) s4))

private theorem phCopy5_nrw {r : ℕ} (h18 : 18 ≤ r) (s0 s1 s2 s3 s4 : Fin r) :
    ¬(phCopy5 h18 s0 s1 s2 s3 s4).ReadsWidth := by
  simp only [phCopy5, readsWidth_seq, readsWidth_op, not_or]
  exact ⟨id, id, id, id, id⟩
private abbrev phOut913 (i : ℕ) : Prop := i < 9 ∨ (14 ≤ i ∧ i < 18)
private theorem phOut913_lt {i : ℕ} (h : phOut913 i) : i < 18 := by
  rcases h with h | ⟨_, h⟩ <;> omega

private theorem phCopy5_exec {r w : ℕ} (h18 : 18 ≤ r) (s0 s1 s2 s3 s4 : ℕ) {x : PhData r}
    (hbd : x.Bounded w) (h0 : s0 < 18) (h1 : phOut913 s1) (h2 : phOut913 s2)
    (h3 : phOut913 s3) (h4 : phOut913 s4) :
    ∃ y : PhData r,
      CodeExecPeak w (phCopy5 h18 (phReg h18 s0 h0) (phReg h18 s1 (phOut913_lt h1))
          (phReg h18 s2 (phOut913_lt h2)) (phReg h18 s3 (phOut913_lt h3))
          (phReg h18 s4 (phOut913_lt h4))) x
        (fun z p => z = y ∧ ∀ q, p q = (x.addressSpaces q).frontier) 5 ∧
      y.Bounded w ∧ y.addressSpaces = x.addressSpaces ∧
      y.regs (phReg h18 9) = x.regs (phReg h18 s0 h0) ∧
      y.regs (phReg h18 10) = x.regs (phReg h18 s1 (phOut913_lt h1)) ∧
      y.regs (phReg h18 11) = x.regs (phReg h18 s2 (phOut913_lt h2)) ∧
      y.regs (phReg h18 12) = x.regs (phReg h18 s3 (phOut913_lt h3)) ∧
      y.regs (phReg h18 13) = x.regs (phReg h18 s4 (phOut913_lt h4)) ∧
      ∀ (i : ℕ) (hi : phOut913 i),
        y.regs (phReg h18 i (phOut913_lt hi)) = x.regs (phReg h18 i (phOut913_lt hi)) := by
  let r0 := phReg h18 s0 h0
  let r1 := phReg h18 s1 (phOut913_lt h1)
  let r2 := phReg h18 s2 (phOut913_lt h2)
  let r3 := phReg h18 s3 (phOut913_lt h3)
  let r4 := phReg h18 s4 (phOut913_lt h4)
  let x1 := x.set (phReg h18 9) (x.regs r0)
  let x2 := x1.set (phReg h18 10) (x1.regs r1)
  let x3 := x2.set (phReg h18 11) (x2.regs r2)
  let x4 := x3.set (phReg h18 12) (x3.regs r3)
  let x5 := x4.set (phReg h18 13) (x4.regs r4)
  have hb1 : x1.Bounded w := hbd.set (hbd.1 r0)
  have hb2 : x2.Bounded w := hb1.set (hb1.1 r1)
  have hb3 : x3.Bounded w := hb2.set (hb2.1 r2)
  have hb4 : x4.Bounded w := hb3.set (hb3.1 r3)
  have hne {i k : ℕ} (hi : phOut913 i) (hk : 9 ≤ k ∧ k ≤ 13) : i ≠ k := by
    rcases hi with hi | ⟨hi, _⟩ <;> omega
  have hex := phPeak_seq (CodeExecPeak.copy (w := w) (x := x) (d := phReg h18 9) (s := r0))
    (fun _ => rfl) (phPeak_seq (CodeExecPeak.copy (d := phReg h18 10) (s := r1)) (fun _ => rfl)
    (phPeak_seq (CodeExecPeak.copy (d := phReg h18 11) (s := r2)) (fun _ => rfl)
    (phPeak_seq (CodeExecPeak.copy (d := phReg h18 12) (s := r3)) (fun _ => rfl)
      (CodeExecPeak.copy (d := phReg h18 13) (s := r4)))))
  have hs1 : x1.regs r1 = x.regs r1 := phSet_ne (hne h1 (by decide))
  have hs2 : x2.regs r2 = x.regs r2 :=
    (phSet_ne (hne h2 (by decide))).trans (phSet_ne (hne h2 (by decide)))
  have hs3 : x3.regs r3 = x.regs r3 :=
    (phSet_ne (hne h3 (by decide))).trans
      ((phSet_ne (hne h3 (by decide))).trans (phSet_ne (hne h3 (by decide))))
  have hs4 : x4.regs r4 = x.regs r4 :=
    (phSet_ne (hne h4 (by decide))).trans ((phSet_ne (hne h4 (by decide))).trans
      ((phSet_ne (hne h4 (by decide))).trans (phSet_ne (hne h4 (by decide)))))
  refine ⟨x5, hex, hb4.set (hb4.1 r4), rfl, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · exact (phSet_ne (by decide)).trans ((phSet_ne (by decide)).trans ((phSet_ne (by decide)).trans
      ((phSet_ne (by decide)).trans (phSet_self))))
  · exact (phSet_ne (by decide)).trans ((phSet_ne (by decide)).trans ((phSet_ne (by decide)).trans
      ((phSet_self).trans hs1)))
  · exact (phSet_ne (by decide)).trans ((phSet_ne (by decide)).trans
      ((phSet_self).trans hs2))
  · exact (phSet_ne (by decide)).trans ((phSet_self).trans hs3)
  · exact (phSet_self).trans hs4
  · exact (phSet_ne (hne hi (by decide))).trans ((phSet_ne (hne hi (by decide))).trans
      ((phSet_ne (hne hi (by decide))).trans ((phSet_ne (hne hi (by decide))).trans
        (phSet_ne (hne hi (by decide))))))

private theorem phReady_of_as {U V n R p_min q_min p_max q_max r w : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {x y : PhData r}
    (hx : PhysRehashReady h w x) (hbd : y.Bounded w) (has : y.addressSpaces = x.addressSpaces) :
    PhysRehashReady h w y := by
  rcases hx with ⟨_, hc, hcw, hcf, hcff, hnw, hnf, hnff, hsw, hsf, hsff⟩
  exact ⟨hbd, has ▸ hc, has ▸ hcw, has ▸ hcf, has ▸ hcff, has ▸ hnw, has ▸ hnf, has ▸ hnff,
    has ▸ hsw, has ▸ hsf, has ▸ hsff⟩

private theorem phWait_withSentCount {P : TreeSchedule} (st : P.TreeState) (sc : ℕ) :
    waitEntriesOf P { st with sentCount := sc } = waitEntriesOf P st := by
  funext ℓ u
  dsimp only [waitEntriesOf]
  split_ifs with hc
  · rcases hc with ⟨h2, hℓ, hu⟩
    rw [st.nodeWait_withSentCount sc h2 hℓ ⟨u, hu⟩]
  · rfl

private theorem phBase_add_le {a c₁ c₂ M D : ℕ} (hM : 0 < M) (hD : 0 < D) (hc : a + c₁ ≤ c₂) :
    a + c₁ * M * D ≤ c₂ * M * D := by
  have ha : a ≤ a * M * D := (Nat.le_mul_of_pos_right a hM).trans (Nat.le_mul_of_pos_right _ hD)
  have hsum : a * M * D + c₁ * M * D = (a + c₁) * M * D := by ring
  have hle := Nat.mul_le_mul_right D (Nat.mul_le_mul_right M hc)
  omega

private theorem phEnn_shift {T E₀ P₀ B : ℝ≥0∞} {a b c : ℕ}
    (h : T + E₀ ≤ P₀ + ((b : ℕ) : ℝ≥0∞) + B) (hab : a + b ≤ c) :
    ((a : ℕ) : ℝ≥0∞) + T + E₀ ≤ P₀ + ((c : ℕ) : ℝ≥0∞) + B := by
  calc ((a : ℕ) : ℝ≥0∞) + T + E₀
      = ((a : ℕ) : ℝ≥0∞) + (T + E₀) := add_assoc _ _ _
    _ ≤ ((a : ℕ) : ℝ≥0∞) + (P₀ + ((b : ℕ) : ℝ≥0∞) + B) := add_le_add le_rfl h
    _ = P₀ + ((a + b : ℕ) : ℝ≥0∞) + B := by
        rw [Nat.cast_add a b]
        ring
    _ ≤ P₀ + ((c : ℕ) : ℝ≥0∞) + B := add_le_add (add_le_add le_rfl (Nat.cast_le.mpr hab)) le_rfl

private theorem phEnn_nat_add {T E₀ : ℝ≥0∞} {p₀ a b c : ℕ}
    (h : T + E₀ ≤ ((p₀ + b : ℕ) : ℝ≥0∞)) (hab : a + b ≤ c) :
    ((a : ℕ) : ℝ≥0∞) + T + E₀ ≤ ((p₀ + c : ℕ) : ℝ≥0∞) :=
  ((add_assoc (a : ℝ≥0∞) T E₀).le.trans (add_le_add le_rfl h)).trans
    ((Nat.cast_add (R := ℝ≥0∞) a (p₀ + b)).symm.le.trans (Nat.cast_le.mpr (by omega)))

private theorem phT0 {r w : ℕ} {cd : PhCode r} {y : PhData r} {pk : PhysPort → ℕ}
    {T : ℝ≥0∞} {μ : PMF (PhData r)} (h : CodeExecDist w cd y pk T μ) :
    CodeExecDist w cd y pk (T + ((0 : ℕ) : ℝ≥0∞)) μ :=
  h.mono (le_of_eq (by rw [Nat.cast_zero, add_zero]))
private theorem phDPos {r w g : ℕ} {cond : Cond r} {p q : PhCode r} {y : PhData r}
    {pk : PhysPort → ℕ} {T : ℝ≥0∞} {μ : PMF (PhData r)}
    (hc : cond.Holds ⟨y.regs, fun _ => 0⟩) (h : CodeExecDist w p y pk (T + (g : ℝ≥0∞)) μ) :
    CodeExecDist w (.branch cond p q) y pk (T + ((g + 1 : ℕ) : ℝ≥0∞)) μ :=
  (CodeExecDist.branch_pos hc h).mono (le_of_eq (by rw [Nat.cast_add g 1, Nat.cast_one, add_assoc]))
private theorem phDNeg {r w g : ℕ} {cond : Cond r} {p q : PhCode r} {y : PhData r}
    {pk : PhysPort → ℕ} {T : ℝ≥0∞} {μ : PMF (PhData r)}
    (hc : ¬cond.Holds ⟨y.regs, fun _ => 0⟩) (h : CodeExecDist w q y pk (T + (g : ℝ≥0∞)) μ) :
    CodeExecDist w (.branch cond p q) y pk (T + ((g + 2 : ℕ) : ℝ≥0∞)) μ :=
  (CodeExecDist.branch_neg hc h).mono (le_of_eq (by
    rw [Nat.cast_add g 2, Nat.cast_ofNat, add_assoc]))

/-! ## Section 3: Unified Single-Padded-Step Dispatcher -/

private abbrev phPadTmp {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : Fin (1 + E.nWk) → Fin r :=
  grRegSlice id 15 (1 + E.nWk) (by omega)

private theorem phNe_pad {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    (a : Fin r) (ha : a.val < 15) (j : Fin (1 + E.nWk)) : phPadTmp E hr j ≠ a :=
  (grNe_regSlice Function.injective_id (by omega) ha j).symm

private theorem phWk_sub_pad {r k : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    (hk : 16 + k ≤ r) (hle : k ≤ E.nWk) (j : Fin k) :
    ∃ m : Fin (1 + E.nWk), phPadTmp E hr m = phWk k hk j :=
  ⟨⟨1 + j.val, by omega⟩, Fin.ext (show 15 + (1 + j.val) = 16 + j.val by omega)⟩

private theorem phSrc4_disj {r k : ℕ} (hk : 16 + k ≤ r) {r0 r1 r2 r3 : Fin r}
    (h0 : r0.val < 16) (h1 : r1.val < 16) (h2 : r2.val < 16) (h3 : r3.val < 16)
    (i : Fin 4) (j : Fin k) : (![r0, r1, r2, r3] : Fin 4 → Fin r) i ≠ phWk k hk j :=
  match i with
  | ⟨0, _⟩ => phNe_wk hk h0 j | ⟨1, _⟩ => phNe_wk hk h1 j
  | ⟨2, _⟩ => phNe_wk hk h2 j | ⟨3, _⟩ => phNe_wk hk h3 j

private theorem phSrc7_disj {r k : ℕ} (h18 : 18 ≤ r) (hk : 16 + k ≤ r) {r0 r1 r2 r3 : Fin r}
    (h0 : r0.val < 16) (h1 : r1.val < 16) (h2 : r2.val < 16) (h3 : r3.val < 16)
    (i : Fin 7) (j : Fin k) :
    (![phReg h18 15, r0, r1, r2, phReg h18 5, phReg h18 5, r3] : Fin 7 → Fin r) i ≠
      phWk k hk j :=
  match i with
  | ⟨0, _⟩ => phNe_wk hk (show 15 < 16 by decide) j
  | ⟨1, _⟩ => phNe_wk hk h0 j | ⟨2, _⟩ => phNe_wk hk h1 j | ⟨3, _⟩ => phNe_wk hk h2 j
  | ⟨4, _⟩ => phNe_wk hk (show 5 < 16 by decide) j
  | ⟨5, _⟩ => phNe_wk hk (show 5 < 16 by decide) j | ⟨6, _⟩ => phNe_wk hk h3 j

private def phEmitPadBranch {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    (normCode : PhCode r) (rOp rTag rIdx rVal : Fin r) : PhCode r :=
  let h18 := E.le18 hr
  let rZero := phReg h18 5
  let rRes := phReg h18 15
  .branch (.lt (phReg h18 8) rRes) normCode <|
  .branch (.eq rRes rZero)
    (E.eGlob ![rOp, rTag, rIdx, rVal] (phWk E.nGlob (E.glob_r hr)))
    ((E.eSub ![rRes, rOp, rTag, rIdx, rZero, rZero, rVal]
      (phWk (1 + E.nSub) (E.sub_r hr))).mapPort CorePort.toPhys coreSig_le_physSig)

private def phEmitPadStep {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    (chkCode normCode : PhCode r) (rOp rTag rIdx rVal : Fin r) : PhCode r :=
  let h18 := E.le18 hr
  .seq chkCode <|
  .seq (.op (.copy (phReg h18 15) (phReg h18 16)))
    (phEmitPadBranch E hr normCode rOp rTag rIdx rVal)

private theorem phEmitPadStep_nrw {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {chkCode normCode : PhCode r} {rOp rTag rIdx rVal : Fin r}
    (hc : ¬chkCode.ReadsWidth) (hn : ¬normCode.ReadsWidth)
    (h0 : rOp.val < 15) (h1 : rTag.val < 15) (h2 : rIdx.val < 15) (h3 : rVal.val < 15) :
    ¬(phEmitPadStep E hr chkCode normCode rOp rTag rIdx rVal).ReadsWidth := by
  dsimp only [phEmitPadStep, phEmitPadBranch]
  simp only [readsWidth_seq, readsWidth_branch, readsWidth_op, readsWidth_mapPort, not_or]
  exact ⟨hc, id, hn,
    (E.hGlob _ _ (phWk_inj (E.glob_r hr))
      (phSrc4_disj (E.glob_r hr) (by omega) (by omega) (by omega) (by omega))).1,
    (E.hSub _ _ (phWk_inj (E.sub_r hr))
      (phSrc7_disj (E.le18 hr) (E.sub_r hr) (by omega) (by omega) (by omega) (by omega))).1⟩

section PadStep

variable {U V n R p_min q_min p_max q_max : ℕ}
variable {h : ValidRegime U V n R p_min q_min p_max q_max}

private abbrev PhPadState (c : GlobalSampleCtx h) (d' : (canonicalSchedule h).PaddedDict)
    (mem : ℕ → ℕ) : Prop :=
  ∃ (st' : (canonicalSchedule h).TreeState) (sl' : Fin (canonicalSchedule h).paddedUniv → ℕ),
    st'.sentCount = c.st.sentCount ∧
    TreeMemRep h c.w 0 c.scheme st' c.padCard mem ∧
    st'.WellFormedPadded c.scheme d' sl'

private abbrev phPot (h : ValidRegime U V n R p_min q_min p_max q_max) (w K : ℕ)
    (mem : ℕ → ℕ) : ℕ := K * rootForestPot (canonicalTreeLayout h w 0).fe mem
private theorem phToMem {w padCard : ℕ}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {m : ℕ → ℕ} (hU : U ≤ 2 ^ w)
    (hsr : TreeStoreRep h w scheme st padCard (coreView h w 0 m)) :
    TreeMemRep h w 0 scheme st padCard m :=
  (treeMemRep_iff_treeStoreRep (fr := 0 + totalSpaceWords h w) h hU le_rfl scheme st m).mpr hsr

private abbrev PhPadArmOut {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    (c : GlobalSampleCtx h) (d' : (canonicalSchedule h).PaddedDict)
    (code : PhCode r) (y : PhData r) (B : ℕ) : Prop :=
  let P := canonicalSchedule h
  ∃ (μ : PMF (PhData r)) (T : ℝ≥0∞),
    CodeExecDist c.w code y (fun q => (y.addressSpaces q).frontier) T μ ∧
    μ.map (fun z => obsSWMem h c.w (z.addressSpaces .core).mem) =
      stepSeedWaitLaw P (canonicalSchedule_concentrationReady h) c.opMode (P.paddedDom c.d)
        c.S' c.x (c.st.seeds, waitEntriesOf P c.st) ∧
    (∀ z ∈ μ.support, PhysRehashFrame h c.w (phPadTmp E hr) y z ∧
      PhPadState c d' (z.addressSpaces .core).mem) ∧
    T + ∑' z, μ z * ((phPot h c.w E.K (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
      ((phPot h c.w E.K (y.addressSpaces .core).mem + B : ℕ) : ℝ≥0∞)

private theorem phObsLaw_of_seed {r : ℕ} (c : GlobalSampleCtx h) {μ : PMF (PhData r)}
    (hseed : μ.map (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
      idealStepSeedLaw (canonicalSchedule h) (canonicalSchedule_concentrationReady h)
        c.S' c.st.seeds)
    (hpt : ∀ z ∈ μ.support,
      let P := canonicalSchedule h
      let m := (z.addressSpaces .core).mem
      obsSWMem h c.w m = (coreSeedsOf h c.w m,
        stepWaitPadded P c.opMode (P.paddedDom c.d) c.S' c.x c.st.seeds (coreSeedsOf h c.w m)
          (waitEntriesOf P c.st))) :
    μ.map (fun z => obsSWMem h c.w (z.addressSpaces .core).mem) =
      stepSeedWaitLaw (canonicalSchedule h) (canonicalSchedule_concentrationReady h)
        c.opMode ((canonicalSchedule h).paddedDom c.d) c.S' c.x
        (c.st.seeds, waitEntriesOf (canonicalSchedule h) c.st) := by
  refine (map_congr_on_support μ _ _ hpt).trans ?_
  rw [stepSeedWaitLaw, ← hseed, PMF.map_comp]
  rfl

private theorem phPadArm_global {r insVal : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {c : GlobalSampleCtx h} {d' : (canonicalSchedule h).PaddedDict}
    {rOp rTag rIdx rVal : Fin r} {y : PhData r}
    (hd' : GlobalRehashDictMode c insVal d') (hy : PhysRehashReady h c.w y)
    (hmr : TreeMemRep h c.w 0 c.scheme c.st c.padCard (y.addressSpaces .core).mem)
    (hlt : rOp.val < 16 ∧ rTag.val < 16 ∧ rIdx.val < 16 ∧ rVal.val < 16)
    (hregs : y.regs rOp = c.opMode ∧ y.regs rTag = c.tag ∧
      y.regs rIdx = c.idx ∧ y.regs rVal = insVal)
    (hm0 : minBadLevel (canonicalSchedule h) c.st.seeds c.S' = 0)
    (hbad : hasBadSeedOn c.st.seeds c.S' 0) :
    PhPadArmOut E hr c d' (E.eGlob ![rOp, rTag, rIdx, rVal] (phWk E.nGlob (E.glob_r hr))) y
      (E.cReh0 * (maxLevelStepCost q_min p_max + 1) *
        rehashSqCost (canonicalSchedule h) c.st.seeds c.S') := by
  let P := canonicalSchedule h
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hlt
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hregs
  let a : GlobalRehashArgs := ⟨c.opMode, c.tag, c.idx, insVal⟩
  have hin : y.regs ∘ ![rOp, rTag, rIdx, rVal] = encode a := funext fun i : Fin 4 => match i with
    | ⟨0, _⟩ => hr0.trans (encGlobalRehashArgs_coord_0 a).symm
    | ⟨1, _⟩ => hr1.trans (encGlobalRehashArgs_coord_1 a).symm
    | ⟨2, _⟩ => hr2.trans (encGlobalRehashArgs_coord_2 a).symm
    | ⟨3, _⟩ => hr3.trans (encGlobalRehashArgs_coord_3 a).symm
  have hsr := (treeMemRep_iff_treeStoreRep (fr := 0 + totalSpaceWords h c.w) h c.u_fit.le le_rfl
    c.scheme c.st (y.addressSpaces .core).mem).mp hmr
  obtain ⟨μ, T, hex, hstep, hsup, ham⟩ :=
    (E.hGlob ![rOp, rTag, rIdx, rVal] (phWk E.nGlob (E.glob_r hr)) (phWk_inj (E.glob_r hr))
      (phSrc4_disj (E.glob_r hr) hl0 hl1 hl2 hl3)).2 c insVal d' y hd' hy hin hsr
  obtain ⟨_, u, hu⟩ := hbad
  have hu0 : u = ⟨0, P.numNodes_pos 0⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (u.isLt.trans_eq P.numNodes_zero))
  rw [hu0, primSetAt_zero] at hu
  have hlaw := phObsLaw_of_seed c (hstep hu) fun z hz => by
    obtain ⟨st', _, hsd, _, hsr', _, hwe⟩ := (hsup z hz).state
    dsimp only [stepWaitPadded]
    rw [obsSWMem_of_treeMemRep (phToMem c.u_fit.le hsr'), hwe, hsd, ite_eq_left hm0]
  have hrsq : rehashSqCost P c.st.seeds c.S' = n ^ 2 := by
    dsimp only [rehashSqCost]
    rw [hm0, ite_eq_left (Nat.zero_le _), P.nFloor_zero, canonicalSchedule_cap]
  let Mq := maxLevelStepCost q_min p_max + 1
  have hB : E.cGlob * Mq * n ^ 2 + E.K * (10100 * n) ≤ E.cReh0 * Mq * n ^ 2 := by
    have h1 : E.cGlob * Mq * n ^ 2 ≤ E.K * E.cGlob * Mq * n ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_left _ (Nat.le_max_left 1 _)))
    have h2 : E.K * (10100 * n) ≤ E.K * 10100 * Mq * n ^ 2 := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        (Nat.le_self_pow (by decide) n)
    have h3 : E.K * E.cGlob * Mq * n ^ 2 + E.K * 10100 * Mq * n ^ 2 =
        E.K * (E.cGlob + 10100) * Mq * n ^ 2 := by ring
    have h4 : E.K * (E.cGlob + 10100) * Mq * n ^ 2 ≤ E.cReh0 * Mq * n ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _)))
    omega
  refine ⟨μ, T, hex, hlaw, fun z hz => ?_, (ham E.K).trans (Nat.cast_le.mpr
    ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
      (hB.trans_eq (congrArg (E.cReh0 * Mq * ·) hrsq.symm)) _)))⟩
  obtain ⟨st', sl', _, hsc', hsr', hwf', _⟩ := (hsup z hz).state
  exact ⟨(PhysRehashFrame.refl _ hy.bounded).trans (hsup z hz).frame
      (phWk_sub_pad E hr (E.glob_r hr) E.glob_le), st', sl', hsc', phToMem c.u_fit.le hsr', hwf'⟩

private theorem phPadArm_sub {r insVal : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {c : GlobalSampleCtx h} {d' : (canonicalSchedule h).PaddedDict}
    {rOp rTag rIdx rVal : Fin r} {y : PhData r}
    (hd' : GlobalRehashDictMode c insVal d') (hy : PhysRehashReady h c.w y)
    (hmr : TreeMemRep h c.w 0 c.scheme c.st c.padCard (y.addressSpaces .core).mem)
    (hlt : rOp.val < 16 ∧ rTag.val < 16 ∧ rIdx.val < 16 ∧ rVal.val < 16)
    (hregs : y.regs rOp = c.opMode ∧ y.regs rTag = c.tag ∧
      y.regs rIdx = c.idx ∧ y.regs rVal = insVal)
    (hz0 : y.regs (phReg (E.le18 hr) 5) = 0)
    (hres : y.regs (phReg (E.le18 hr) 15) = minBadLevel (canonicalSchedule h) c.st.seeds c.S')
    (h1₀ : 1 ≤ minBadLevel (canonicalSchedule h) c.st.seeds c.S')
    (hℓ₀ : minBadLevel (canonicalSchedule h) c.st.seeds c.S' ≤ (canonicalSchedule h).depth)
    (hbad : hasBadSeedOn c.st.seeds c.S' (minBadLevel (canonicalSchedule h) c.st.seeds c.S'))
    (hmin : ∀ j < minBadLevel (canonicalSchedule h) c.st.seeds c.S',
      ¬ hasBadSeedOn c.st.seeds c.S' j) :
    let h18 := E.le18 hr
    PhPadArmOut E hr c d'
      ((E.eSub ![phReg h18 15, rOp, rTag, rIdx, phReg h18 5, phReg h18 5, rVal]
        (phWk (1 + E.nSub) (E.sub_r hr))).mapPort CorePort.toPhys coreSig_le_physSig) y
      (E.cReh0 * (maxLevelStepCost q_min p_max + 1) *
        rehashSqCost (canonicalSchedule h) c.st.seeds c.S') := by
  intro h18
  let P := canonicalSchedule h
  let ℓ₀ := minBadLevel P c.st.seeds c.S'
  let a : PrePassArgs := ⟨ℓ₀, c.opMode, c.tag, c.idx, 0, 0, insVal⟩
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hlt
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hregs
  have hdom := hd'.paddedDom_eq
  have hmode : RehashFullMode h c.d d' c.x a := by
    rcases c.trigger with ⟨hop, hfr, _, hhi⟩ | ⟨hop, hm, _, hlo⟩
    · exact Or.inl ⟨hop, hfr, hd'.ins_eq hop, hdom.symm ▸ hhi⟩
    · exact Or.inr ⟨hop, hm, hd'.del_eq hop, hdom.symm ▸ hlo⟩
  have hctx : RehashFullCtx h c.w c.padCard ℓ₀ hℓ₀ c.scheme c.st c.d d' c.storeLvl c.x a
      (y.addressSpaces .core).mem :=
    ⟨c.v_fit, h1₀, rfl, (treeMemRep_iff_treeStoreRep (fr := 0 + totalSpaceWords h c.w) h c.u_fit.le
        le_rfl c.scheme c.st _).mp hmr,
      c.wf_pad, ⟨c.u_fit, c.key_enc⟩, hmode, fun j hj => Classical.byContradiction fun hb =>
        hmin j hj ⟨hj.le.trans hℓ₀, _, hdom ▸ hb⟩⟩
  obtain ⟨μc, T, hexc, hstep, hsupc, hamc⟩ :=
    (E.hSub ![phReg h18 15, rOp, rTag, rIdx, phReg h18 5, phReg h18 5, rVal]
      (phWk (1 + E.nSub) (E.sub_r hr)) (phWk_inj (E.sub_r hr))
      (phSrc7_disj h18 (E.sub_r hr) hl0 hl1 hl2 hl3)).2
      (physToCore y) hy.toCore (grEncPrePassArgs_eq (a := a) hres hr0 hr1 hr2 hz0 hz0 hr3) hctx
  obtain ⟨μ, hex, hml, hsup⟩ := liftCoreDist
    (P := fun _ m => RebuildSpliceOut h c.w c.padCard ℓ₀ c.opMode h1₀ hℓ₀ c.scheme c.st
      (coreSeedsOf h c.w m) c.d d' c.x m) (obs := fun m => m) hy hexc hsupc
  obtain ⟨_, wb, hwb⟩ := hbad
  have hdiff : ∀ z, (z ∈ c.S' ↔ z ∈ P.paddedDom c.d) ∨ z = c.x := fun z =>
    (eq_or_ne z c.x).elim Or.inr fun hne => Or.inl (by
      rcases c.trigger with ⟨_, _, hS', _⟩ | ⟨_, _, hS', _⟩
      · rw [hS', Finset.mem_insert, or_iff_right hne]
      · rw [hS', Finset.mem_erase, and_iff_right hne])
  have hu0_bad := not_isGoodNodeSeed_at_changed c.wf_pad.goodSeeds hdiff hℓ₀ hwb
  have hseed : μ.map (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
      idealStepSeedLaw P (canonicalSchedule_concentrationReady h) c.S' c.st.seeds := by
    have hm := congrArg (PMF.map (coreSeedsOf h c.w)) hml
    simp only [PMF.map_comp, Function.comp_def] at hm
    exact hm.trans (hdom ▸ hstep (hdom.symm ▸ hu0_bad))
  have hlaw := phObsLaw_of_seed c hseed fun z hz => by
    obtain ⟨_, _, st', _, hsd, _, hsr', _, hwe⟩ := hsup z hz
    dsimp only [stepWaitPadded]
    rw [obsSWMem_of_treeMemRep (phToMem c.u_fit.le hsr'), hwe, hsd, hdom,
      ite_eq_right (Nat.ne_of_gt h1₀), dite_eq_left ⟨h1₀, hℓ₀⟩]
  have hpeq : ∑' z, μ z * ((phPot h c.w E.K (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) =
      ∑' zc, μc zc * ((phPot h c.w E.K (zc.addressSpaces .core).mem : ℕ) : ℝ≥0∞) := by
    rw [← tsum_map_mul μ (fun z => (z.addressSpaces .core).mem)
        (fun m => ((phPot h c.w E.K m : ℕ) : ℝ≥0∞)), hml, tsum_map_mul]
  have hB : E.K * (E.cSub * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2) ≤
      E.cReh0 * (maxLevelStepCost q_min p_max + 1) * rehashSqCost P c.st.seeds c.S' := by
    dsimp only [rehashSqCost]
    rw [ite_eq_left hℓ₀, ← Nat.mul_assoc E.K, ← Nat.mul_assoc E.K]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _)))
  refine ⟨μ, T, hex, hlaw, fun z hz => ?_, ?_⟩
  · obtain ⟨hf, _, st', sl', _, hsc', hsr', hwf', _⟩ := hsup z hz
    exact ⟨(PhysRehashFrame.refl _ hy.bounded).trans hf
        (phWk_sub_pad E hr (E.sub_r hr) E.sub_le), st', sl', hsc', phToMem c.u_fit.le hsr', hwf'⟩
  · rw [hpeq]
    exact (hamc E.K ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))).trans
      (Nat.cast_le.mpr (Nat.add_le_add_left hB _))

private theorem phPadBranch_exec {r insVal bNorm : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {c : GlobalSampleCtx h} {d' : (canonicalSchedule h).PaddedDict}
    {normCode : PhCode r} {rOp rTag rIdx rVal : Fin r} {y : PhData r} {m₀ : ℕ → ℕ}
    (hd' : GlobalRehashDictMode c insVal d') (hy : PhysRehashReady h c.w y)
    (hlt : rOp.val < 16 ∧ rTag.val < 16 ∧ rIdx.val < 16 ∧ rVal.val < 16)
    (hregs : y.regs rOp = c.opMode ∧ y.regs rTag = c.tag ∧
      y.regs rIdx = c.idx ∧ y.regs rVal = insVal)
    (hz0 : y.regs (phReg (E.le18 hr) 5) = 0)
    (hdep : y.regs (phReg (E.le18 hr) 8) = (canonicalSchedule h).depth)
    (hres : y.regs (phReg (E.le18 hr) 15) = minBadLevel (canonicalSchedule h) c.st.seeds c.S')
    (hcp : CheckMemPost h c.w c.padCard c.scheme c.st c.S' m₀
      (minBadLevel (canonicalSchedule h) c.st.seeds c.S') (y.addressSpaces .core).mem)
    (hnorm : c.st.seeds.AllGoodSeeds c.S' →
      minBadLevel (canonicalSchedule h) c.st.seeds c.S' = (canonicalSchedule h).depth + 1 →
      PhPadArmOut E hr c d' normCode y bNorm) :
    PhPadArmOut E hr c d' (phEmitPadBranch E hr normCode rOp rTag rIdx rVal) y
      (bNorm + 4 + E.cReh0 * (maxLevelStepCost q_min p_max + 1) *
        rehashSqCost (canonicalSchedule h) c.st.seeds c.S') := by
  by_cases hgt : (canonicalSchedule h).depth < minBadLevel (canonicalSchedule h) c.st.seeds c.S'
  · have heq := Nat.le_antisymm hcp.le_sentinel hgt
    obtain ⟨μ, T, hex, hlaw, hsup, ham⟩ := hnorm (hcp.eq_sentinel_iff.mp heq) heq
    have hltc : (Cond.lt (phReg (E.le18 hr) 8) (phReg (E.le18 hr) 15)).Holds
        ⟨y.regs, fun _ => 0⟩ :=
      show y.regs (phReg (E.le18 hr) 8) < y.regs (phReg (E.le18 hr) 15) by omega
    exact ⟨μ, ((1 : ℕ) : ℝ≥0∞) + T,
      (phDPos hltc (phT0 hex)).mono (le_of_eq (add_comm _ _)), hlaw, hsup,
      phEnn_nat_add ham (by omega)⟩
  · have hngt : ¬(Cond.lt (phReg (E.le18 hr) 8) (phReg (E.le18 hr) 15)).Holds
        ⟨y.regs, fun _ => 0⟩ :=
      show ¬(y.regs (phReg (E.le18 hr) 8) < y.regs (phReg (E.le18 hr) 15)) by omega
    obtain ⟨hbad, hmin⟩ := hcp.lt_sentinel_spec (by omega)
    by_cases h0 : minBadLevel (canonicalSchedule h) c.st.seeds c.S' = 0
    · obtain ⟨μ, T, hex, hlaw, hsup, ham⟩ :=
        phPadArm_global E hr hd' hy hcp.rep hlt hregs h0 (h0 ▸ hbad)
      have he0 : (Cond.eq (phReg (E.le18 hr) 15) (phReg (E.le18 hr) 5)).Holds
          ⟨y.regs, fun _ => 0⟩ := hres.trans (h0.trans hz0.symm)
      exact ⟨μ, ((3 : ℕ) : ℝ≥0∞) + T,
        (phDNeg hngt (phDPos he0 (phT0 hex))).mono (le_of_eq (add_comm _ _)), hlaw, hsup,
        phEnn_nat_add ham (by omega)⟩
    · obtain ⟨μ, T, hex, hlaw, hsup, ham⟩ :=
        phPadArm_sub E hr hd' hy hcp.rep hlt hregs hz0 hres (by omega) (by omega) hbad hmin
      have hne0 : ¬(Cond.eq (phReg (E.le18 hr) 15) (phReg (E.le18 hr) 5)).Holds
          ⟨y.regs, fun _ => 0⟩ :=
        show y.regs (phReg (E.le18 hr) 15) ≠ y.regs (phReg (E.le18 hr) 5) by omega
      exact ⟨μ, ((4 : ℕ) : ℝ≥0∞) + T,
        (phDNeg hngt (phDNeg hne0 (phT0 hex))).mono (le_of_eq (add_comm _ _)), hlaw, hsup,
        phEnn_nat_add ham (by omega)⟩

private theorem phEmitPadStep_exec {r insVal tChk bNorm : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {c : GlobalSampleCtx h} {d' : (canonicalSchedule h).PaddedDict}
    {chkCode normCode : PhCode r} {rOp rTag rIdx rVal : Fin r} {x : PhData r}
    (hd' : GlobalRehashDictMode c insVal d') (hx : PhysRehashReady h c.w x)
    (hlt : rOp.val < 15 ∧ rTag.val < 15 ∧ rIdx.val < 15 ∧ rVal.val < 15)
    (hregs : x.regs rOp = c.opMode ∧ x.regs rTag = c.tag ∧
      x.regs rIdx = c.idx ∧ x.regs rVal = insVal)
    (hz0 : x.regs (phReg (E.le18 hr) 5) = 0)
    (hdep : x.regs (phReg (E.le18 hr) 8) = (canonicalSchedule h).depth)
    (hchk : ∃ (res : ℕ) (y₁ : PhData r),
      CodeExecPeak c.w chkCode x
        (fun z p => z = y₁ ∧ ∀ q, p q = (x.addressSpaces q).frontier) tChk ∧
      PhysRehashFrame h c.w (phPWk E hr) x y₁ ∧
      y₁.regs (phReg (E.le18 hr) 16) = res ∧
      CheckMemPost h c.w c.padCard c.scheme c.st c.S' (x.addressSpaces .core).mem res
        (y₁.addressSpaces .core).mem)
    (hnorm : ∀ y₂ : PhData r, PhysRehashReady h c.w y₂ →
      TreeMemRep h c.w 0 c.scheme c.st c.padCard (y₂.addressSpaces .core).mem →
      y₂.regs rTag = c.tag → y₂.regs rIdx = c.idx → y₂.regs rVal = insVal →
      c.st.seeds.AllGoodSeeds c.S' →
      minBadLevel (canonicalSchedule h) c.st.seeds c.S' = (canonicalSchedule h).depth + 1 →
      PhPadArmOut E hr c d' normCode y₂ bNorm) :
    PhPadArmOut E hr c d' (phEmitPadStep E hr chkCode normCode rOp rTag rIdx rVal) x
      (tChk + bNorm + 5 + E.cReh0 * (maxLevelStepCost q_min p_max + 1) *
        rehashSqCost (canonicalSchedule h) c.st.seeds c.S') := by
  let h18 := E.le18 hr
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hlt
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hregs
  obtain ⟨res, y₁, hex1, hf1, hout1, hcp⟩ := hchk
  have hres_eq := hcp.res_eq
  subst hres_eq
  let y₂ := y₁.set (phReg h18 15) (y₁.regs (phReg h18 16))
  have hf1' := (PhysRehashFrame.refl (phPadTmp E hr) hx.bounded).trans hf1
    (phWk_sub_pad E hr (E.prim_r hr) E.prim_le)
  have hf2 : PhysRehashFrame h c.w (phPadTmp E hr) x y₂ :=
    hf1'.setReg ⟨0, Nat.add_pos_left Nat.one_pos _⟩ (hf1.bounded.1 _)
  have hkeep {i : Fin r} (hi : i.val < 15) : y₂.regs i = x.regs i :=
    hf2.regs_eq i (phNe_pad E hr i hi)
  obtain ⟨μ, T, hexB, hlaw, hsup, ham⟩ := phPadBranch_exec E hr hd' (hf2.toReady hx) (by omega)
    ⟨(hkeep hl0).trans hr0, (hkeep hl1).trans hr1, (hkeep hl2).trans hr2, (hkeep hl3).trans hr3⟩
    ((hkeep (i := phReg h18 5) (show 5 < 15 by decide)).trans hz0)
    ((hkeep (i := phReg h18 8) (show 8 < 15 by decide)).trans hdep)
    ((phSet_self).trans hout1) hcp
    (hnorm y₂ (hf2.toReady hx) hcp.rep ((hkeep hl1).trans hr1) ((hkeep hl2).trans hr2)
      ((hkeep hl3).trans hr3))
  have hd1 := of_codeExecPeak_eq hex1 (fun _ => le_rfl)
  have hd2 := of_codeExecPeak_eq (CodeExecPeak.copy (σ := physSig) (B := .exact) (w := c.w)
    (x := y₁) (d := phReg h18 15) (s := phReg h18 16)) (fun q => (hf1.frontier_eq q).le)
  have hexAll := (hd1.seq_pure (hd2.seq_pure
    (hexB.mono_peak fun q => (hf2.frontier_eq q).le))).mono
    (le_of_eq ((add_assoc _ _ _).symm.trans (congrArg (· + T) (Nat.cast_add tChk 1).symm)))
  have hpot2 : phPot h c.w E.K (y₂.addressSpaces .core).mem =
      phPot h c.w E.K (x.addressSpaces .core).mem := congrArg (E.K * ·) hcp.pot_eq
  rw [hpot2] at ham
  exact ⟨μ, ((tChk + 1 : ℕ) : ℝ≥0∞) + T, hexAll, hlaw,
    fun z hz => ⟨hf2.trans (hsup z hz).1 (fun j => ⟨j, rfl⟩), (hsup z hz).2⟩,
    phEnn_nat_add ham (by omega)⟩

private theorem phPadArm_of_det {r t b : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {c : GlobalSampleCtx h} {d' : (canonicalSchedule h).PaddedDict}
    {code : PhCode r} {y z : PhData r}
    {st' : (canonicalSchedule h).TreeState} {sl' : Fin (canonicalSchedule h).paddedUniv → ℕ}
    (hy : y.Bounded c.w)
    (hex : CodeExecPeak c.w code y (fun u p => u = z ∧ ∀ q, p q = (y.addressSpaces q).frontier) t)
    (hf : PhysRehashFrame h c.w (phPWk E hr) y z)
    (hgood : c.st.seeds.AllGoodSeeds c.S')
    (hmr' : TreeMemRep h c.w 0 c.scheme st' c.padCard (z.addressSpaces .core).mem)
    (hsd : st'.seeds = c.st.seeds) (hsc : st'.sentCount = c.st.sentCount)
    (hwf' : st'.WellFormedPadded c.scheme d' sl')
    (hwe : waitEntriesOf (canonicalSchedule h) st' =
      stepWaitPadded (canonicalSchedule h) c.opMode ((canonicalSchedule h).paddedDom c.d)
        c.S' c.x c.st.seeds c.st.seeds (waitEntriesOf (canonicalSchedule h) c.st))
    (ham : t + phPot h c.w E.K (z.addressSpaces .core).mem ≤
      phPot h c.w E.K (y.addressSpaces .core).mem + b) :
    PhPadArmOut E hr c d' code y b := by
  refine ⟨PMF.pure z, (t : ℝ≥0∞), of_codeExecPeak_eq hex (fun _ => le_rfl), ?_, fun u hu => ?_,
    ?_⟩
  · rw [PMF.pure_map, stepSeedWaitLaw, idealStepSeedLaw_of_allGoodSeeds _ hgood.2, PMF.pure_map,
      obsSWMem_of_treeMemRep hmr', hsd, hwe]
  · rw [(PMF.mem_support_pure_iff _ _).mp hu]
    exact ⟨(PhysRehashFrame.refl _ hy).trans hf (phWk_sub_pad E hr (E.prim_r hr) E.prim_le),
      st', sl', hsc, hmr', hwf'⟩
  · rw [tsum_pure_mul, ← Nat.cast_add t]
    exact Nat.cast_le.mpr ham

private def phEmitPadDel {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : PhCode r :=
  let h18 := E.le18 hr
  phEmitPadStep E hr
    (E.W.eCD (phReg h18 9) (phReg h18 10) (phPWk E hr))
    (E.W.eDel (phReg h18 9) (phReg h18 10) (phPWk E hr))
    (phReg h18 7) (phReg h18 9) (phReg h18 10) (phReg h18 5)

private def phEmitPadIns {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : PhCode r :=
  let h18 := E.le18 hr
  phEmitPadStep E hr
    (E.W.eCI (phReg h18 11) (phReg h18 12) (phPWk E hr))
    (E.W.eIns (phReg h18 11) (phReg h18 12) (phReg h18 13) (phPWk E hr))
    (phReg h18 6) (phReg h18 11) (phReg h18 12) (phReg h18 13)

private theorem phPadDel_exec {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {c : GlobalSampleCtx h} {x : PhData r}
    (hop : c.opMode = 2) (hz_mem : c.x ∈ (canonicalSchedule h).paddedDom c.d)
    (hS' : c.S' = ((canonicalSchedule h).paddedDom c.d).erase c.x)
    (hlo0 : (canonicalSchedule h).nLow 0 ≤ c.S'.card)
    (hx : PhysRehashReady h c.w x)
    (hmr : TreeMemRep h c.w 0 c.scheme c.st c.padCard (x.addressSpaces .core).mem)
    (hz0 : x.regs (phReg (E.le18 hr) 5) = 0) (ht2 : x.regs (phReg (E.le18 hr) 7) = 2)
    (hdep : x.regs (phReg (E.le18 hr) 8) = (canonicalSchedule h).depth)
    (hdt : x.regs (phReg (E.le18 hr) 9) = c.tag) (hdi : x.regs (phReg (E.le18 hr) 10) = c.idx) :
    let P := canonicalSchedule h
    let Mq := maxLevelStepCost q_min p_max + 1
    let lr := DynamicMatching.rounds c.scheme
      (c.st.leaves (c.st.seeds.nodeAt P.depth le_rfl c.x)).dom
    PhPadArmOut E hr c (Function.update c.d c.x none) (phEmitPadDel E hr) x
      (E.cPadDel * Mq * (P.depth + 1) + 112 * E.K * lr +
        E.cReh * Mq * rehashSqCost P c.st.seeds c.S') := by
  intro P Mq lr
  have hd' : GlobalRehashDictMode c 0 (Function.update c.d c.x none) :=
    ⟨fun h1 => absurd (hop.symm.trans h1) (by decide), fun _ => rfl⟩
  obtain ⟨μ, T, hex, hlaw, hsup, ham⟩ := phEmitPadStep_exec E hr
    (chkCode := E.W.eCD (phReg (E.le18 hr) 9) (phReg (E.le18 hr) 10) (phPWk E hr))
    (normCode := E.W.eDel (phReg (E.le18 hr) 9) (phReg (E.le18 hr) 10) (phPWk E hr))
    (tChk := 242 * E.W.cCD * Mq * (P.depth + 1))
    (bNorm := E.K * (710 * Mq * (P.depth + 1) + 112 * lr))
    hd' hx ⟨show 7 < 15 by decide, show 9 < 15 by decide,
      show 10 < 15 by decide, show 5 < 15 by decide⟩
    ⟨ht2.trans hop.symm, hdt, hdi, hz0⟩ hz0 hdep
    (by
      obtain ⟨res, y₁, he, hf, ho, hcp⟩ :=
        (E.W.hCD (phReg (E.le18 hr) 9) (phReg (E.le18 hr) 10) (phPWk E hr) (phPWk_inj E hr)
          (phNe_pwk E hr 9 (by decide)) (phNe_pwk E hr 10 (by decide))).2
          c.x c.u_fit c.v_fit hx hmr c.wf_pad c.key_enc hz_mem (hS' ▸ hlo0) hdt hdi
      exact ⟨res, y₁, he, hf, ho, hS'.symm ▸ hcp⟩)
    (fun y₂ hy₂ hmr₂ hrt hri _ hgood hmD => by
      obtain ⟨t, z, he, hf, hmr', ham'⟩ :=
        (E.W.hDel (phReg (E.le18 hr) 9) (phReg (E.le18 hr) 10) (phPWk E hr) (phPWk_inj E hr)
          (phNe_pwk E hr 9 (by decide)) (phNe_pwk E hr 10 (by decide))).2
          c.x c.u_fit c.v_fit hy₂ hmr₂ c.wf_pad c.key_enc hz_mem (hS' ▸ hgood) hrt hri
      obtain ⟨hsc', hsd', sl', hwf'⟩ :=
        wellFormedPadded_normalDeleteMem c.wf_pad hz_mem (hS' ▸ hgood)
      refine phPadArm_of_det E hr hy₂.bounded he hf hgood hmr' hsd' hsc' hwf' ?_
        (ham' E.K (((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)).trans
          (Nat.le_max_right _ _)))
      dsimp only [stepWaitPadded]
      rw [waitEntriesOf_normalDeleteMem c.wf_pad hz_mem,
        ite_eq_right (show minBadLevel (canonicalSchedule h) c.st.seeds c.S' ≠ 0 by omega),
        dite_eq_right (by omega), ite_eq_right (show c.opMode ≠ 1 by omega)])
  have h5 := phBase_add_le (a := 5) (c₁ := 242 * E.W.cCD + 710 * E.K) (c₂ := E.cPadDel)
    (M := Mq) (D := P.depth + 1) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.add_comm _ _).le
  have hR : E.cReh0 * Mq * rehashSqCost P c.st.seeds c.S' ≤
      E.cReh * Mq * rehashSqCost P c.st.seeds c.S' :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hring : 242 * E.W.cCD * Mq * (P.depth + 1) + E.K * (710 * Mq * (P.depth + 1) + 112 * lr) =
      (242 * E.W.cCD + 710 * E.K) * Mq * (P.depth + 1) + 112 * E.K * lr := by ring
  exact ⟨μ, T, hex, hlaw, hsup, ham.trans (Nat.cast_le.mpr (by
    dsimp only [P, Mq] at h5 hR hring ⊢
    omega))⟩

private theorem phPadIns_exec {r insVal : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {c : GlobalSampleCtx h} {x : PhData r} (hv : insVal < V)
    (hop : c.opMode = 1) (hfresh : c.x ∉ (canonicalSchedule h).paddedDom c.d)
    (hS' : c.S' = Insert.insert c.x ((canonicalSchedule h).paddedDom c.d))
    (hhi0 : c.S'.card ≤ (canonicalSchedule h).nHigh 0)
    (hx : PhysRehashReady h c.w x)
    (hmr : TreeMemRep h c.w 0 c.scheme c.st c.padCard (x.addressSpaces .core).mem)
    (hz0 : x.regs (phReg (E.le18 hr) 5) = 0) (ho1 : x.regs (phReg (E.le18 hr) 6) = 1)
    (hdep : x.regs (phReg (E.le18 hr) 8) = (canonicalSchedule h).depth)
    (hit : x.regs (phReg (E.le18 hr) 11) = c.tag) (hii : x.regs (phReg (E.le18 hr) 12) = c.idx)
    (hiv : x.regs (phReg (E.le18 hr) 13) = insVal) :
    let P := canonicalSchedule h
    let Mq := maxLevelStepCost q_min p_max + 1
    let vF : Fin P.valBound := ⟨insVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩
    PhPadArmOut E hr c (Function.update c.d c.x (some vF)) (phEmitPadIns E hr) x
      (E.cPadIns * Mq * (P.depth + 1) + E.cReh * Mq * rehashSqCost P c.st.seeds c.S') := by
  intro P Mq vF
  have hd' : GlobalRehashDictMode c insVal (Function.update c.d c.x (some vF)) :=
    ⟨fun _ => ⟨hv, rfl⟩, fun h2 => absurd (hop.symm.trans h2) (by decide)⟩
  obtain ⟨μ, T, hex, hlaw, hsup, ham⟩ := phEmitPadStep_exec E hr
    (chkCode := E.W.eCI (phReg (E.le18 hr) 11) (phReg (E.le18 hr) 12) (phPWk E hr))
    (normCode := E.W.eIns (phReg (E.le18 hr) 11) (phReg (E.le18 hr) 12)
      (phReg (E.le18 hr) 13) (phPWk E hr))
    (tChk := 310 * E.W.cCI * Mq * (P.depth + 1) +
      100 * E.W.cCI * Mq * rehashSqCost P c.st.seeds c.S')
    (bNorm := E.K * (1848 * Mq * (P.depth + 1)))
    hd' hx ⟨show 6 < 15 by decide, show 11 < 15 by decide,
      show 12 < 15 by decide, show 13 < 15 by decide⟩
    ⟨ho1.trans hop.symm, hit, hii, hiv⟩ hz0 hdep
    (by
      obtain ⟨res, y₁, he, hf, ho, hcp⟩ :=
        (E.W.hCI (phReg (E.le18 hr) 11) (phReg (E.le18 hr) 12) (phPWk E hr) (phPWk_inj E hr)
          (phNe_pwk E hr 11 (by decide)) (phNe_pwk E hr 12 (by decide))).2
          c.x c.u_fit c.v_fit hx hmr c.wf_pad c.key_enc hfresh (hS' ▸ hhi0) hit hii
      rw [← hS'] at he hcp
      exact ⟨res, y₁, he, hf, ho, hcp⟩)
    (fun y₂ hy₂ hmr₂ hrt hri hrv hgood hmD => by
      have hg' : c.st.seeds.AllGoodSeeds (Insert.insert c.x (P.paddedDom c.d)) := hS' ▸ hgood
      obtain ⟨t, z, he, hf, hmr', ham'⟩ :=
        (E.W.hIns (phReg (E.le18 hr) 11) (phReg (E.le18 hr) 12) (phReg (E.le18 hr) 13)
          (phPWk E hr) (phPWk_inj E hr) (phNe_pwk E hr 11 (by decide))
          (phNe_pwk E hr 12 (by decide)) (phNe_pwk E hr 13 (by decide))).2
          c.x vF c.u_fit c.v_fit hy₂ hmr₂ c.wf_pad c.key_enc hfresh hg' hrt hri hrv
      refine phPadArm_of_det E hr hy₂.bounded he hf hgood hmr'
        (c.st.seeds_normalInsertFresh c.wf_pad c.x vF hfresh hg')
        (c.st.sentCount_normalInsertFresh c.wf_pad c.x vF hfresh hg')
        (c.st.wellFormedPadded_normalInsertFresh c.wf_pad c.x vF hfresh hg') ?_
        (ham' E.K (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans
          (Nat.le_max_right _ _)))
      dsimp only [stepWaitPadded]
      rw [waitEntriesOf_normalInsertFresh c.wf_pad c.x vF hfresh hg',
        ite_eq_right (show minBadLevel (canonicalSchedule h) c.st.seeds c.S' ≠ 0 by omega),
        dite_eq_right (by omega), ite_eq_left hop])
  have h5 := phBase_add_le (a := 5) (c₁ := 310 * E.W.cCI + 1848 * E.K) (c₂ := E.cPadIns)
    (M := Mq) (D := P.depth + 1) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.add_comm _ _).le
  have hring : 310 * E.W.cCI * Mq * (P.depth + 1) +
      100 * E.W.cCI * Mq * rehashSqCost P c.st.seeds c.S' +
      E.K * (1848 * Mq * (P.depth + 1)) + E.cReh0 * Mq * rehashSqCost P c.st.seeds c.S' =
      (310 * E.W.cCI + 1848 * E.K) * Mq * (P.depth + 1) +
        E.cReh * Mq * rehashSqCost P c.st.seeds c.S' := by
    dsimp only [PhBundle.cReh]
    ring
  exact ⟨μ, T, hex, hlaw, hsup, ham.trans (Nat.cast_le.mpr (by
    dsimp only [P, Mq] at h5 hring ⊢
    omega))⟩

/-! ## Section 4: Delete-Then-Insert Swap -/

private def phEmitSwapPre {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : PhCode r :=
  let h18 := E.le18 hr
  .seq ((emitCfgWords 1 ![16] ![phReg h18 8]).mapPort CorePort.toPhys coreSig_le_physSig)
    (E.W.eWS (phReg h18 14) (phPWk E hr))

private def phEmitSwap {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : PhCode r :=
  .seq (phEmitSwapPre E hr) (.seq (phEmitPadDel E hr) (phEmitPadIns E hr))

private theorem phEmitSwap_nrw {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) :
    ¬(phEmitSwap E hr).ReadsWidth := by
  dsimp only [phEmitSwap, phEmitSwapPre]
  simp only [readsWidth_seq, readsWidth_mapPort, not_or]
  exact ⟨⟨emitCfgWords_not_readsWidth _ _ _,
      (E.W.hWS _ _ (phPWk_inj E hr) (phNe_pwk E hr 14 (by decide))).1⟩,
    phEmitPadStep_nrw E hr
      (E.W.hCD _ _ _ (phPWk_inj E hr) (phNe_pwk E hr 9 (by decide))
        (phNe_pwk E hr 10 (by decide))).1
      (E.W.hDel _ _ _ (phPWk_inj E hr) (phNe_pwk E hr 9 (by decide))
        (phNe_pwk E hr 10 (by decide))).1
      (show 7 < 15 by decide) (show 9 < 15 by decide)
      (show 10 < 15 by decide) (show 5 < 15 by decide),
    phEmitPadStep_nrw E hr
      (E.W.hCI _ _ _ (phPWk_inj E hr) (phNe_pwk E hr 11 (by decide))
        (phNe_pwk E hr 12 (by decide))).1
      (E.W.hIns _ _ _ _ (phPWk_inj E hr) (phNe_pwk E hr 11 (by decide))
        (phNe_pwk E hr 12 (by decide)) (phNe_pwk E hr 13 (by decide))).1
      (show 6 < 15 by decide) (show 11 < 15 by decide)
      (show 12 < 15 by decide) (show 13 < 15 by decide)⟩

private structure PhSwapRegs {r : ℕ} (h18 : 18 ≤ r) (regs : Fin r → ℕ)
    (dTag dIdx iTag iIdx iVal sc' : ℕ) : Prop where
  r0 : regs (phReg h18 5) = 0
  r1 : regs (phReg h18 6) = 1
  r2 : regs (phReg h18 7) = 2
  dt : regs (phReg h18 9) = dTag
  di : regs (phReg h18 10) = dIdx
  it : regs (phReg h18 11) = iTag
  ii : regs (phReg h18 12) = iIdx
  iv : regs (phReg h18 13) = iVal
  sc : regs (phReg h18 14) = sc'

private theorem phSwapPre_exec {r w sc' : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {x : PhData r}
    (hU : Fits w U) (hV : Fits w V) (hx : PhysRehashReady h w x)
    (hmr : TreeMemRep h w 0 scheme st 1 (x.addressSpaces .core).mem)
    (hsc' : sc' ≤ (canonicalSchedule h).cap)
    (hrsc : x.regs (phReg (E.le18 hr) 14) = sc') :
    ∃ y : PhData r,
      CodeExecPeak w (phEmitSwapPre E hr) x
        (fun u p => u = y ∧ ∀ q, p q = (x.addressSpaces q).frontier) (2 + 92 * E.W.cWS) ∧
      PhysRehashReady h w y ∧
      (∀ q, (y.addressSpaces q).frontier = (x.addressSpaces q).frontier) ∧
      RepPot h w 1 scheme { st with sentCount := sc' }
        (x.addressSpaces .core).mem (y.addressSpaces .core).mem ∧
      y.regs (phReg (E.le18 hr) 8) = (canonicalSchedule h).depth ∧
      ∀ (i : ℕ) (hi : i < 16), i ≠ 8 →
        y.regs (phReg (E.le18 hr) i (by omega)) = x.regs (phReg (E.le18 hr) i (by omega)) := by
  let h18 := E.le18 hr
  obtain ⟨y₁, he1, hf1, has1, hout1⟩ := emitCfgWordsPhys_exec ![16] ![phReg h18 8] hx hU.le hV.le
    (fun a b _ => Subsingleton.elim a b) (fun i => match i with | ⟨0, _⟩ => show 16 < 95 by decide)
  have hk1 (i : ℕ) (hi : i < 18) (hn : i ≠ 8) :
      y₁.regs (phReg h18 i hi) = x.regs (phReg h18 i hi) :=
    hf1.regs_eq _ fun j => match j with | ⟨0, _⟩ => Fin.ne_of_val_ne hn.symm
  obtain ⟨y₂, he2, hf2, hmr2, hpot2⟩ :=
    (E.W.hWS (phReg h18 14) (phPWk E hr) (phPWk_inj E hr) (phNe_pwk E hr 14 (by decide))).2
      hU hV (hf1.toReady hx) (has1 ▸ hmr) hsc' ((hk1 14 (by decide) (by decide)).trans hrsc)
  have hk2 (i : ℕ) (hi : i < 16) :
      y₂.regs (phReg h18 i (by omega)) = y₁.regs (phReg h18 i (by omega)) :=
    hf2.regs_eq _ fun j => (phNe_pwk E hr i hi j).symm
  exact ⟨y₂, phPeak_seq he1 hf1.frontier_eq he2, hf2.toReady (hf1.toReady hx),
    fun q => (hf2.frontier_eq q).trans (hf1.frontier_eq q),
    ⟨hmr2, hpot2.trans (by rw [has1])⟩, (hk2 8 (by decide)).trans (hout1 0),
    fun i hi hn8 => (hk2 i hi).trans (hk1 i (by omega) hn8)⟩

private abbrev PhInsCont {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    (c₁ : GlobalSampleCtx h) (d₂ : (canonicalSchedule h).PaddedDict)
    (xk : Fin (canonicalSchedule h).paddedUniv) (x y : PhData r) (bIns : ℕ)
    (μ₂ : PMF (PhData r)) (T₂ : ℝ≥0∞) : Prop :=
  let P := canonicalSchedule h
  let S₂ := Insert.insert xk c₁.S'
  let sw₁ := obsSWMem h c₁.w (y.addressSpaces .core).mem
  CodeExecDist c₁.w (phEmitPadIns E hr) y (fun q => (x.addressSpaces q).frontier) T₂ μ₂ ∧
  μ₂.map (fun z => obsSWMem h c₁.w (z.addressSpaces .core).mem) =
    stepSeedWaitLaw P (canonicalSchedule_concentrationReady h) 1 c₁.S' S₂ xk sw₁ ∧
  (∀ z ∈ μ₂.support, PhPadState c₁ d₂ (z.addressSpaces .core).mem) ∧
  T₂ + ∑' z, μ₂ z * ((phPot h c₁.w E.K (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
    ((phPot h c₁.w E.K (y.addressSpaces .core).mem +
      (bIns + E.cReh * (maxLevelStepCost q_min p_max + 1) * rehashSqCost P sw₁.1 S₂) : ℕ) : ℝ≥0∞)

private theorem phSwap_compose {r bDel bIns : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {c₁ : GlobalSampleCtx h} {d₁ d₂ : (canonicalSchedule h).PaddedDict}
    {xk : Fin (canonicalSchedule h).paddedUniv} {x : PhData r}
    (hdel : PhPadArmOut E hr c₁ d₁ (phEmitPadDel E hr) x
      (bDel + E.cReh * (maxLevelStepCost q_min p_max + 1) *
        rehashSqCost (canonicalSchedule h) c₁.st.seeds c₁.S'))
    (hins : ∀ y : PhData r, PhysRehashFrame h c₁.w (phPadTmp E hr) x y →
      PhPadState c₁ d₁ (y.addressSpaces .core).mem →
      ∃ μ₂ T₂, PhInsCont E hr c₁ d₂ xk x y bIns μ₂ T₂) :
    let P := canonicalSchedule h
    let hcr := canonicalSchedule_concentrationReady h
    let S₂ := Insert.insert xk c₁.S'
    let sw₀ := (c₁.st.seeds, waitEntriesOf P c₁.st)
    ∃ (μ : PMF (PhData r)) (T : ℝ≥0∞),
      CodeExecDist c₁.w (.seq (phEmitPadDel E hr) (phEmitPadIns E hr)) x
        (fun q => (x.addressSpaces q).frontier) T μ ∧
      μ.map (fun z => obsSWMem h c₁.w (z.addressSpaces .core).mem) =
        (stepSeedWaitLaw P hcr c₁.opMode (P.paddedDom c₁.d) c₁.S' c₁.x sw₀).bind
          (stepSeedWaitLaw P hcr 1 c₁.S' S₂ xk) ∧
      (∀ z ∈ μ.support, PhPadState c₁ d₂ (z.addressSpaces .core).mem) ∧
      T + ∑' z, μ z * ((phPot h c₁.w E.K (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
        ((phPot h c₁.w E.K (x.addressSpaces .core).mem : ℕ) : ℝ≥0∞) +
          ((bDel + bIns : ℕ) : ℝ≥0∞) +
          ((E.cReh * (maxLevelStepCost q_min p_max + 1) : ℕ) : ℝ≥0∞) *
            ((rehashSqCost P sw₀.1 c₁.S' : ℝ≥0∞) +
              ∑' g₁, idealStepSeedLaw P hcr c₁.S' sw₀.1 g₁ * (rehashSqCost P g₁ S₂ : ℝ≥0∞)) := by
  classical
  intro P hcr S₂ sw₀
  obtain ⟨μ₁, T₁, hex₁, hlaw₁, hsup₁, ham₁⟩ := hdel
  have h2 (y : PhData r) (hy : y ∈ μ₁.support) := hins y (hsup₁ y hy).1 (hsup₁ y hy).2
  let k (y : PhData r) := if hy : y ∈ μ₁.support then (h2 y hy).choose else PMF.pure y
  let τ (y : PhData r) := if hy : y ∈ μ₁.support then (h2 y hy).choose_spec.choose else 0
  have hk (y : PhData r) (hy : y ∈ μ₁.support) : PhInsCont E hr c₁ d₂ xk x y bIns (k y) (τ y) := by
    simp only [k, τ, dite_eq_left hy]
    exact (h2 y hy).choose_spec.choose_spec
  let obs (z : PhData r) := obsSWMem h c₁.w (z.addressSpaces .core).mem
  let cRM : ℕ := E.cReh * (maxLevelStepCost q_min p_max + 1)
  let Φ₂ (z : PhData r) : ℝ≥0∞ := ((phPot h c₁.w E.K (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞)
  let rsq₂ (g : P.SeedAssignment) : ℝ≥0∞ := (rehashSqCost P g S₂ : ℝ≥0∞)
  let Φ₁ (y : PhData r) : ℝ≥0∞ := Φ₂ y + (cRM : ℝ≥0∞) * rsq₂ (obs y).1
  have hseed₁ : μ₁.map (fun y => (obs y).1) = idealStepSeedLaw P hcr c₁.S' c₁.st.seeds := by
    have hm := congrArg (PMF.map Prod.fst) hlaw₁
    rw [PMF.map_comp, stepSeedWaitLaw_map_fst] at hm
    exact hm
  have hts : ∑' y, μ₁ y * ((cRM : ℝ≥0∞) * rsq₂ (obs y).1) =
      (cRM : ℝ≥0∞) * ∑' g₁, idealStepSeedLaw P hcr c₁.S' c₁.st.seeds g₁ * rsq₂ g₁ := by
    simp only [mul_left_comm _ (cRM : ℝ≥0∞), ENNReal.tsum_mul_left]
    rw [← tsum_map_mul μ₁ (fun y => (obs y).1) rsq₂, hseed₁]
  have hp₁ : T₁ + ∑' y, μ₁ y * Φ₁ y ≤
      ((phPot h c₁.w E.K (x.addressSpaces .core).mem +
          (bDel + cRM * rehashSqCost P c₁.st.seeds c₁.S') : ℕ) : ℝ≥0∞) +
        (cRM : ℝ≥0∞) * ∑' g₁, idealStepSeedLaw P hcr c₁.S' c₁.st.seeds g₁ * rsq₂ g₁ := by
    dsimp only [Φ₁]
    simp only [mul_add, tsum_add]
    rw [hts, ← add_assoc]
    exact add_le_add ham₁ le_rfl
  obtain ⟨hex, ham⟩ := CodeExecDist.seq_potential (Φ₁ := Φ₁) (Φ₂ := Φ₂)
    (B₂ := (bIns : ℝ≥0∞)) hex₁ (fun y hy => (hk y hy).1) hp₁ fun y hy => by
      obtain ⟨_, _, _, ha⟩ := hk y hy
      refine ha.trans_eq ?_
      dsimp only [Φ₁, Φ₂, rsq₂, obs, cRM]
      simp only [Nat.cast_add, Nat.cast_mul]
      ring
  refine ⟨μ₁.bind k, _, hex, ?_, fun z hz => ?_, ?_⟩
  · rw [PMF.map_bind, bind_congr_on_support μ₁ _
      (stepSeedWaitLaw P hcr 1 c₁.S' S₂ xk ∘ obs)
      (fun y hy => by
        obtain ⟨_, hl, _, _⟩ := hk y hy
        exact hl), ← PMF.bind_map μ₁ obs (stepSeedWaitLaw P hcr 1 c₁.S' S₂ xk), hlaw₁]
  · obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨_, _, hs, _⟩ := hk y hy
    exact hs z hzy
  · refine ham.trans_eq ?_
    dsimp only [rsq₂, sw₀, cRM]
    simp only [Nat.cast_add, Nat.cast_mul]
    ring

private noncomputable abbrev phSwapTail (E : PhBundle)
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (S₀ : Finset (Fin (canonicalSchedule h).paddedUniv))
    (z xk : Fin (canonicalSchedule h).paddedUniv)
    (sw : (canonicalSchedule h).SeedAssignment × WaitEntries) : ℝ≥0∞ :=
  let P := canonicalSchedule h
  let S₁ := S₀.erase z
  ((112 * E.K * leafRoundsOf P scheme sw S₀ z : ℕ) : ℝ≥0∞) +
    ((E.cReh * (maxLevelStepCost q_min p_max + 1) : ℕ) : ℝ≥0∞) *
      ((rehashSqCost P sw.1 S₁ : ℝ≥0∞) +
        ∑' g₁, idealStepSeedLaw P (canonicalSchedule_concentrationReady h) S₁ sw.1 g₁ *
          (rehashSqCost P g₁ (Insert.insert xk S₁) : ℝ≥0∞))

private theorem phEmitSwap_exec {r w dTag dIdx iTag iIdx iVal sc' : ℕ}
    (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {dp : (canonicalSchedule h).PaddedDict}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {z xk : Fin (canonicalSchedule h).paddedUniv} {x : PhData r}
    (hU : Fits w U) (hV : Fits w V) (hv : iVal < V) (hsc' : sc' ≤ (canonicalSchedule h).cap)
    (hx : PhysRehashReady h w x) (hmr : TreeMemRep h w 0 scheme st 1 (x.addressSpaces .core).mem)
    (hwfp : st.WellFormedPadded scheme dp sl)
    (hcard : ((canonicalSchedule h).paddedDom dp).card = (canonicalSchedule h).cap)
    (hz_enc : PaddedKeyEnc U n dTag dIdx z) (hx_enc : PaddedKeyEnc U n iTag iIdx xk)
    (hz_mem : z ∈ (canonicalSchedule h).paddedDom dp)
    (hx_fresh : xk ∉ ((canonicalSchedule h).paddedDom dp).erase z)
    (hregs : PhSwapRegs (E.le18 hr) x.regs dTag dIdx iTag iIdx iVal sc') :
    let P := canonicalSchedule h
    let S₀ := P.paddedDom dp
    let S₁ := S₀.erase z
    let sw₀ := (st.seeds, waitEntriesOf P st)
    let vF : Fin P.valBound := ⟨iVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩
    let d₂ := Function.update (Function.update dp z none) xk (some vF)
    ∃ (μ : PMF (PhData r)) (T : ℝ≥0∞),
      CodeExecDist w (phEmitSwap E hr) x (fun q => (x.addressSpaces q).frontier) T μ ∧
      μ.map (fun u => obsSWMem h w (u.addressSpaces .core).mem) =
        (stepSeedWaitLaw P (canonicalSchedule_concentrationReady h) 2 S₀ S₁ z sw₀).bind
          (stepSeedWaitLaw P (canonicalSchedule_concentrationReady h) 1 S₁
            (Insert.insert xk S₁) xk) ∧
      (∀ u ∈ μ.support, ∃ st' sl', st'.sentCount = sc' ∧
        TreeMemRep h w 0 scheme st' 1 (u.addressSpaces .core).mem ∧
        st'.WellFormedPadded scheme d₂ sl') ∧
      T + ∑' u, μ u * ((phPot h w E.K (u.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
        ((phPot h w E.K (x.addressSpaces .core).mem : ℕ) : ℝ≥0∞) +
          ((E.cSwap * (maxLevelStepCost q_min p_max + 1) * (P.depth + 1) : ℕ) : ℝ≥0∞) +
          phSwapTail E h scheme S₀ z xk sw₀ := by
  intro P S₀ S₁ sw₀ vF d₂
  obtain ⟨y₂, heP, hy2, hfr2, ⟨hmr2, hpot2⟩, hdep2, hkr⟩ :=
    phSwapPre_exec E hr hU hV hx hmr hsc' hregs.sc
  let st₀ : P.TreeState := { st with sentCount := sc' }
  have hlo1 := (TreeSchedule.card_erase_bounds_of_eq_cap hz_mem hcard).1
  have hc1 := (Finset.card_erase_of_mem hz_mem).trans (congrArg (· - 1) hcard)
  have hhi2 := (TreeSchedule.card_insert_bounds_of_eq_pred_cap hx_fresh hc1).2
  let c₁ : GlobalSampleCtx h := ⟨w, scheme, st₀, dp, sl, 1, 2, dTag, dIdx, z, S₁, hU, hV,
    hwfp.withSentCount sc', hz_enc, Or.inr ⟨rfl, hz_mem, rfl, hlo1⟩⟩
  have hdel := phPadDel_exec E hr (c := c₁) rfl hz_mem rfl hlo1 hy2 hmr2
    ((hkr 5 (by decide) (by decide)).trans hregs.r0)
    ((hkr 7 (by decide) (by decide)).trans hregs.r2) hdep2
    ((hkr 9 (by decide) (by decide)).trans hregs.dt)
    ((hkr 10 (by decide) (by decide)).trans hregs.di)
  have hd1_dom : P.paddedDom (Function.update dp z none) = S₁ := P.paddedDom_update_none dp z
  obtain ⟨μ, T, hexC, hlawC, hsupC, hamC⟩ := phSwap_compose E hr (c₁ := c₁) (d₂ := d₂) (xk := xk)
    (bIns := E.cPadIns * (maxLevelStepCost q_min p_max + 1) * (P.depth + 1))
    hdel fun y hfy ⟨st₁, sl₁, hsc₁, hmr₁, hwf₁⟩ => by
      have hky (i : ℕ) (hi : i < 15) := hfy.regs_eq (phReg (E.le18 hr) i (by omega))
        (phNe_pad E hr (phReg (E.le18 hr) i (by omega)) hi)
      let c₂ : GlobalSampleCtx h := ⟨w, scheme, st₁, Function.update dp z none, sl₁, 1, 1,
        iTag, iIdx, xk, Insert.insert xk S₁, hU, hV, hwf₁, hx_enc,
        Or.inl ⟨rfl, hd1_dom.symm ▸ hx_fresh, congrArg (Insert.insert xk) hd1_dom.symm, hhi2⟩⟩
      obtain ⟨μ₂, T₂, he, hl, hs, ha⟩ := phPadIns_exec E hr (c := c₂) hv rfl
        (hd1_dom.symm ▸ hx_fresh) (congrArg (Insert.insert xk) hd1_dom.symm) hhi2
        (hfy.toReady hy2) hmr₁
        ((hky 5 (by decide)).trans ((hkr 5 (by decide) (by decide)).trans hregs.r0))
        ((hky 6 (by decide)).trans ((hkr 6 (by decide) (by decide)).trans hregs.r1))
        ((hky 8 (by decide)).trans hdep2)
        ((hky 11 (by decide)).trans ((hkr 11 (by decide) (by decide)).trans hregs.it))
        ((hky 12 (by decide)).trans ((hkr 12 (by decide) (by decide)).trans hregs.ii))
        ((hky 13 (by decide)).trans ((hkr 13 (by decide) (by decide)).trans hregs.iv))
      have hobs1 := obsSWMem_of_treeMemRep hmr₁
      refine ⟨μ₂, T₂, he.mono_peak fun q => (hfy.frontier_eq q).le, ?_, fun u hu => ?_, ?_⟩
      · dsimp only [c₂] at hl
        rwa [hd1_dom, ← hobs1] at hl
      · obtain ⟨st₂, sl₂, hsc₂, hmr₂, hwf₂⟩ := (hs u hu).2
        exact ⟨st₂, sl₂, hsc₂.trans hsc₁, hmr₂, hwf₂⟩
      · dsimp only [c₁]
        rwa [hobs1]
  have hlr :
      DynamicMatching.rounds c₁.scheme
        (c₁.st.leaves (c₁.st.seeds.nodeAt (canonicalSchedule h).depth le_rfl c₁.x)).dom =
      leafRoundsOf P scheme sw₀ S₀ z := by
    dsimp only [c₁, leafRoundsOf, sw₀, st₀, S₀, P]
    rewrite [st.seeds_withSentCount sc', leafDom_eq_of_wellFormedPadded hwfp]
    rfl
  refine ⟨μ, ((2 + 92 * E.W.cWS : ℕ) : ℝ≥0∞) + T,
    (of_codeExecPeak_eq heP (fun _ => le_rfl)).seq_pure (hexC.mono_peak fun q => (hfr2 q).le),
    ?_, hsupC, phEnn_shift
      (b := (E.cPadDel + E.cPadIns) * (maxLevelStepCost q_min p_max + 1) * (P.depth + 1))
      (hamC.trans_eq (by
        rw [hlr]
        dsimp only [c₁, phSwapTail, sw₀, st₀, S₁, P, phPot]
        rw [congrArg (E.K * ·) hpot2, st.seeds_withSentCount sc']
        simp only [Nat.cast_add, Nat.cast_mul]
        ring))
      (phBase_add_le (Nat.succ_pos _) (Nat.succ_pos _) E.cSwap_le)⟩
  dsimp only [c₁, sw₀, st₀] at hlawC ⊢
  rwa [st.seeds_withSentCount sc', phWait_withSentCount st sc'] at hlawC

/-! ## Section 5: Full Seven-Port Dispatcher and `exists_opPhys` -/

private def phEmitPrologue {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : PhCode r :=
  let h18 := E.le18 hr
  .seq (.op (.const (phReg h18 5) 0)) <|
  .seq (.op (.const (phReg h18 6) 1)) <|
  .seq (.op (.const (phReg h18 7) 2)) <|
  .seq (E.W.eQ (phReg h18 1) (phPWk E hr)) <|
  .seq (.op (.copy (phReg h18 3) (phReg h18 16)))
    (.op (.copy (phReg h18 4) (phReg h18 17)))

private def phEmitReadSent {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : PhCode r :=
  .seq (E.W.eRS (phPWk E hr)) (.op (.copy (phReg (E.le18 hr) 14) (phReg (E.le18 hr) 16)))
private def phInsPrep {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : PhCode r :=
  let h18 := E.le18 hr
  .seq (phEmitReadSent E hr) <|
  .seq (.op (.exactBin .sub (phReg h18 14) (phReg h18 14) (phReg h18 6)))
    (phCopy5 h18 (phReg h18 6) (phReg h18 14) (phReg h18 5) (phReg h18 1) (phReg h18 2))
private def phDelPrep {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : PhCode r :=
  let h18 := E.le18 hr
  .seq (phEmitReadSent E hr) <|
  .seq (phCopy5 h18 (phReg h18 5) (phReg h18 1) (phReg h18 6) (phReg h18 14) (phReg h18 5))
    (.op (.exactBin .add (phReg h18 14) (phReg h18 14) (phReg h18 6)))

private def phEmitOpPhys {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) : PhCode r :=
  let h18 := E.le18 hr
  .seq (phEmitPrologue E hr) <|
  .branch (.eq (phReg h18 0) (phReg h18 5)) .skip <|
  .branch (.eq (phReg h18 0) (phReg h18 6))
    (.branch (.eq (phReg h18 3) (phReg h18 6))
      (E.W.eOW (phReg h18 1) (phReg h18 2) (phPWk E hr))
      (.seq (phInsPrep E hr) (phEmitSwap E hr)))
    (.branch (.eq (phReg h18 3) (phReg h18 5)) .skip
      (.seq (phDelPrep E hr) (phEmitSwap E hr)))

private theorem phEmitOpPhys_nrw {r : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r) :
    ¬(phEmitOpPhys E hr).ReadsWidth := by
  have hrs : ¬(phEmitReadSent E hr).ReadsWidth := by
    simp only [phEmitReadSent, readsWidth_seq, readsWidth_op, not_or]
    exact ⟨(E.W.hRS _ (phPWk_inj E hr)).1, id⟩
  have hsw := phEmitSwap_nrw E hr
  dsimp only [phEmitOpPhys, phEmitPrologue, phInsPrep, phDelPrep]
  simp only [readsWidth_seq, readsWidth_branch, readsWidth_op, not_or]
  exact ⟨⟨id, id, id, (E.W.hQ _ _ (phPWk_inj E hr) (phNe_pwk E hr 1 (by decide))).1, id, id⟩,
    readsWidth_skip,
    ⟨(E.W.hOW _ _ _ (phPWk_inj E hr) (phNe_pwk E hr 1 (by decide))
        (phNe_pwk E hr 2 (by decide))).1,
      ⟨hrs, show ¬Basis.exact.ReadsWidth (.bin .sub) by decide, phCopy5_nrw _ _ _ _ _ _⟩, hsw⟩,
    readsWidth_skip,
    ⟨hrs, phCopy5_nrw _ _ _ _ _ _, show ¬Basis.exact.ReadsWidth (.bin .add) by decide⟩, hsw⟩

private structure PhProPost {r : ℕ} (w : ℕ) (h18 : 18 ≤ r)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (st : (canonicalSchedule h).TreeState) (ans : Option ℕ) (x y : PhData r) : Prop where
  ready : PhysRehashReady h w y
  fr_eq : ∀ q, (y.addressSpaces q).frontier = (x.addressSpaces q).frontier
  rep : TreeMemRep h w 0 scheme st 1 (y.addressSpaces .core).mem
  pot_eq : rootForestPot (canonicalTreeLayout h w 0).fe (y.addressSpaces .core).mem =
    rootForestPot (canonicalTreeLayout h w 0).fe (x.addressSpaces .core).mem
  keep0 : y.regs (phReg h18 0) = x.regs (phReg h18 0)
  keep1 : y.regs (phReg h18 1) = x.regs (phReg h18 1)
  keep2 : y.regs (phReg h18 2) = x.regs (phReg h18 2)
  res3 : y.regs (phReg h18 3) = if ans.isSome then 1 else 0
  res4 : y.regs (phReg h18 4) = ans.getD 0
  c0 : y.regs (phReg h18 5) = 0
  c1 : y.regs (phReg h18 6) = 1
  c2 : y.regs (phReg h18 7) = 2

private theorem phPrologue_exec {r w : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {s : Dictionary.State U} {u : Fin U} {x : PhData r}
    (hU : Fits w U) (hV : Fits w V) (hx : PhysRehashReady h w x)
    (hmr : TreeMemRep h w 0 scheme st 1 (x.addressSpaces .core).mem)
    (hwfd : st.WellFormed scheme (castDict h s))
    (hu : x.regs (phReg (E.le18 hr) 1) = u.val) :
    ∃ y : PhData r,
      CodeExecPeak w (phEmitPrologue E hr) x
        (fun z p => z = y ∧ ∀ q, p q = (x.addressSpaces q).frontier)
        (764 * E.W.cQ * (maxLevelStepCost q_min p_max + 1) + 5) ∧
      PhProPost w (E.le18 hr) scheme st (s u) x y := by
  let h18 := E.le18 hr
  have hf (v : ℕ) (hv : v ≤ 2) : Fits w v := fits_of_le_n h hU.le (hv.trans h.two_le_n)
  let x1 := x.set (phReg h18 5) 0
  let x2 := x1.set (phReg h18 6) 1
  let x3 := x2.set (phReg h18 7) 2
  have hx3 : PhysRehashReady h w x3 := phReady_of_as hx
    (((hx.bounded.set (hf 0 (by decide))).set (hf 1 (by decide))).set (hf 2 le_rfl)) rfl
  have hk3 (i : ℕ) (hi : i < 3) :
      x3.regs (phReg h18 i (by omega)) = x.regs (phReg h18 i (by omega)) :=
    (phSet_ne (by omega)).trans ((phSet_ne (by omega)).trans (phSet_ne (by omega)))
  let u' : Fin (canonicalSchedule h).univ :=
    ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩
  obtain ⟨x4, heQ, hfQ, ho0, ho1, hmr4, hpot4⟩ :=
    (E.W.hQ (phReg h18 1) (phPWk E hr) (phPWk_inj E hr) (phNe_pwk E hr 1 (by decide))).2
      u' hU hV hx3 hmr hwfd ((hk3 1 (by decide)).trans hu)
  let x5 := x4.set (phReg h18 3) (x4.regs (phReg h18 16))
  let x6 := x5.set (phReg h18 4) (x5.regs (phReg h18 17))
  have hb5 : x5.Bounded w := hfQ.bounded.set (hfQ.bounded.1 _)
  have hx6 : PhysRehashReady h w x6 := phReady_of_as (hfQ.toReady hx3) (hb5.set (hb5.1 _)) rfl
  have hk6 (i : ℕ) (hi : i < 16) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      x6.regs (phReg h18 i (by omega)) = x3.regs (phReg h18 i (by omega)) :=
    (phSet_ne h4).trans ((phSet_ne h3).trans
      (hfQ.regs_eq _ fun j => (phNe_pwk E hr i hi j).symm))
  have hex : CodeExecPeak w (phEmitPrologue E hr) x
      (fun z p => z = x6 ∧ ∀ q, p q = (x.addressSpaces q).frontier)
      (764 * E.W.cQ * (maxLevelStepCost q_min p_max + 1) + 5) :=
    (phPeak_seq (CodeExecPeak.const (d := phReg h18 5) (hf 0 (by decide))) (fun _ => rfl)
    (phPeak_seq (CodeExecPeak.const (d := phReg h18 6) (hf 1 (by decide))) (fun _ => rfl)
    (phPeak_seq (CodeExecPeak.const (d := phReg h18 7) (hf 2 le_rfl)) (fun _ => rfl)
    (phPeak_seq heQ hfQ.frontier_eq
    (phPeak_seq (CodeExecPeak.copy (d := phReg h18 3) (s := phReg h18 16)) (fun _ => rfl)
      (CodeExecPeak.copy (d := phReg h18 4) (s := phReg h18 17))))))).mono_bound (by omega)
  refine ⟨x6, hex, hx6, hfQ.frontier_eq, hmr4, hpot4,
    (hk6 0 (by decide) (by decide) (by decide)).trans (hk3 0 (by decide)),
    (hk6 1 (by decide) (by decide) (by decide)).trans (hk3 1 (by decide)),
    (hk6 2 (by decide) (by decide) (by decide)).trans (hk3 2 (by decide)),
    (phSet_ne (by decide)).trans ((phSet_self).trans ho0),
    (phSet_self).trans ((phSet_ne (by decide)).trans ho1),
    (hk6 5 (by decide) (by decide) (by decide)).trans
      ((phSet_ne (by decide)).trans ((phSet_ne (by decide)).trans (phSet_self))),
    (hk6 6 (by decide) (by decide) (by decide)).trans
      ((phSet_ne (by decide)).trans (phSet_self)),
    (hk6 7 (by decide) (by decide) (by decide)).trans (phSet_self)⟩

private theorem phReadSent_exec {r w : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {y : PhData r}
    (hU : Fits w U) (hV : Fits w V) (hy : PhysRehashReady h w y)
    (hmr : TreeMemRep h w 0 scheme st 1 (y.addressSpaces .core).mem) :
    ∃ z : PhData r,
      CodeExecPeak w (phEmitReadSent E hr) y
        (fun u p => u = z ∧ ∀ q, p q = (y.addressSpaces q).frontier) (90 * E.W.cRS + 1) ∧
      PhysRehashReady h w z ∧
      (∀ q, (z.addressSpaces q).frontier = (y.addressSpaces q).frontier) ∧
      (z.addressSpaces .core).mem = (y.addressSpaces .core).mem ∧
      z.regs (phReg (E.le18 hr) 14) = st.sentCount ∧
      ∀ (i : ℕ) (hi : i < 14),
        z.regs (phReg (E.le18 hr) i (by omega)) = y.regs (phReg (E.le18 hr) i (by omega)) := by
  let h18 := E.le18 hr
  obtain ⟨y₁, he, hf, ho, hmem⟩ := (E.W.hRS (phPWk E hr) (phPWk_inj E hr)).2 hU hV hy hmr
  let z := y₁.set (phReg h18 14) (y₁.regs (phReg h18 16))
  exact ⟨z, phPeak_seq he hf.frontier_eq
      (CodeExecPeak.copy (d := phReg h18 14) (s := phReg h18 16)),
    phReady_of_as (hf.toReady hy) (hf.bounded.set (hf.bounded.1 _)) rfl,
    hf.frontier_eq, hmem, (phSet_self).trans ho,
    fun i hi => (phSet_ne (by omega)).trans
      (hf.regs_eq _ fun j => (phNe_pwk E hr i (by omega) j).symm)⟩

private abbrev PhUpdArm {r : ℕ} (w : ℕ) (E : PhBundle)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (st : (canonicalSchedule h).TreeState) (s : Dictionary.State U) (o : Dynamic.Op U)
    (code : PhCode r) (y : PhData r) (cArm : ℕ) : Prop :=
  let sw₀ := (st.seeds, waitEntriesOf (canonicalSchedule h) st)
  ∃ (μ : PMF (PhData r)) (T : ℝ≥0∞),
    CodeExecDist w code y (fun q => (y.addressSpaces q).frontier) T μ ∧
    μ.map (fun u => obsSWMem h w (u.addressSpaces .core).mem) = opSeedWaitLaw h s o sw₀ ∧
    (∀ u ∈ μ.support, CoreTreeRep h w scheme (Dynamic.step s o).1 (u.addressSpaces .core).mem) ∧
    T + ∑' u, μ u * ((phPot h w E.K (u.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
      ((phPot h w E.K (y.addressSpaces .core).mem : ℕ) : ℝ≥0∞) +
        updAmortBound cArm (112 * E.K) E.cReh h scheme s o sw₀

private theorem phUpdBound_add {c₁ c₂ cR cH a : ℕ}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {o : Dynamic.Op U}
    {sw : (canonicalSchedule h).SeedAssignment × WaitEntries} {T E₀ P₀ : ℝ≥0∞}
    (ham : T + E₀ ≤ P₀ + updAmortBound c₁ cR cH h scheme s o sw)
    (hle : a + c₁ * (maxLevelStepCost q_min p_max + 1) * ((canonicalSchedule h).depth + 1) ≤
      c₂ * (maxLevelStepCost q_min p_max + 1) * ((canonicalSchedule h).depth + 1)) :
    ((a : ℕ) : ℝ≥0∞) + T + E₀ ≤ P₀ + updAmortBound c₂ cR cH h scheme s o sw := by
  dsimp only [updAmortBound] at ham ⊢
  cases hsw : opSwapKeys h s o with
  | none =>
    rw [hsw] at ham
    dsimp only at ham ⊢
    exact (phEnn_shift (B := 0) (ham.trans_eq (add_zero _).symm) hle).trans_eq (add_zero _)
  | some zx =>
    rw [hsw] at ham
    rcases zx with ⟨z, xk⟩
    dsimp only at ham ⊢
    rw [add_assoc (a : ℝ≥0∞)]
    refine (add_le_add le_rfl ham).trans (le_trans (le_of_eq ?_)
      (add_le_add le_rfl (add_le_add (add_le_add (Nat.cast_le.mpr hle) le_rfl) le_rfl)))
    rw [Nat.cast_add a
      (c₁ * (maxLevelStepCost q_min p_max + 1) * ((canonicalSchedule h).depth + 1))]
    ring

private theorem phSwapArm_finish {r w dTag dIdx iTag iIdx iVal sc' : ℕ}
    (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {dp : (canonicalSchedule h).PaddedDict}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {s : Dictionary.State U} {o : Dynamic.Op U}
    {z xk : Fin (canonicalSchedule h).paddedUniv} {y w₀ : PhData r} {prep : PhCode r}
    (hU : Fits w U) (hV : Fits w V) (hv : iVal < V) (hsc' : sc' ≤ (canonicalSchedule h).cap)
    (hm : (canonicalSchedule h).MatchesExternal dp st.sentCount (castDict h s))
    (hsc : st.sentCount = n - (Dictionary.dom s).card)
    (hwfp : st.WellFormedPadded scheme dp sl)
    (hval : Dynamic.valid V n s o) (hsw : opSwapKeys h s o = some (z, xk))
    (hz_enc : PaddedKeyEnc U n dTag dIdx z) (hx_enc : PaddedKeyEnc U n iTag iIdx xk)
    (hm' : (canonicalSchedule h).MatchesExternal
      (Function.update (Function.update dp z none) xk
        (some ⟨iVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩))
      sc' (castDict h (Dynamic.step s o).1))
    (hsc_new : sc' = n - (Dictionary.dom (Dynamic.step s o).1).card)
    (hprep : CodeExecPeak w prep y
      (fun u p => u = w₀ ∧ ∀ q, p q = (y.addressSpaces q).frontier) (90 * E.W.cRS + 7))
    (hw₀ : PhysRehashReady h w w₀)
    (hfr : ∀ q, (w₀.addressSpaces q).frontier = (y.addressSpaces q).frontier)
    (hmem : (w₀.addressSpaces .core).mem = (y.addressSpaces .core).mem)
    (hmr : TreeMemRep h w 0 scheme st 1 (y.addressSpaces .core).mem)
    (hregs : PhSwapRegs (E.le18 hr) w₀.regs dTag dIdx iTag iIdx iVal sc') :
    PhUpdArm w E scheme st s o (.seq prep (phEmitSwap E hr)) y E.cSwapArm := by
  have hdom := paddedDom_eq_canonPaddedSet hm hsc
  have hs_le : (Dictionary.dom s).card ≤ n := by
    have hle := (canonicalSchedule h).matchesExternal_card_dom_le hm
    rwa [card_dom_castDict, canonicalSchedule_cap] at hle
  obtain ⟨hz_m, hx_f, -⟩ := opSwapKeys_some_spec h hs_le hval hsw
  obtain ⟨μ, T, hex, hlaw, hsup, ham⟩ := phEmitSwap_exec E hr hU hV hv hsc' hw₀ (hmem ▸ hmr) hwfp
    (hdom.symm ▸ card_canonPaddedSet h hs_le) hz_enc hx_enc (hdom.symm ▸ hz_m)
    (hdom.symm ▸ hx_f) hregs
  rw [hmem, hdom] at ham
  refine ⟨μ, ((90 * E.W.cRS + 7 : ℕ) : ℝ≥0∞) + T,
    (of_codeExecPeak_eq hprep (fun _ => le_rfl)).seq_pure
      (hex.mono_peak fun q => (hfr q).le), ?_,
    fun u hu => by
      obtain ⟨st', sl', hsc'', hmr', hwf'⟩ := hsup u hu
      exact ⟨st', _, sl', hmr', hsc''.symm ▸ hm', hwf', hsc''.trans hsc_new⟩, ?_⟩
  · dsimp only [opSeedWaitLaw]
    rw [hsw, ← hdom]
    exact hlaw
  · refine (phEnn_shift ham (phBase_add_le (Nat.succ_pos _) (Nat.succ_pos _) le_rfl)).trans_eq ?_
    dsimp only [updAmortBound, phSwapTail]
    rw [hsw]
    dsimp only
    ring

private theorem phUpd_ow {r w v vOld : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {dp : (canonicalSchedule h).PaddedDict}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {s : Dictionary.State U} {u : Fin U} {x y : PhData r}
    (hU : Fits w U) (hV : Fits w V) (hv : v < V) (hsu : s u = some vOld)
    (hm : (canonicalSchedule h).MatchesExternal dp st.sentCount (castDict h s))
    (hsc : st.sentCount = n - (Dictionary.dom s).card)
    (hwfp : st.WellFormedPadded scheme dp sl)
    (hpro : PhProPost w (E.le18 hr) scheme st (s u) x y)
    (hu : x.regs (phReg (E.le18 hr) 1) = u.val) (hvr : x.regs (phReg (E.le18 hr) 2) = v) :
    PhUpdArm w E scheme st s (.insert u v)
      (E.W.eOW (phReg (E.le18 hr) 1) (phReg (E.le18 hr) 2) (phPWk E hr)) y (822 * E.W.cOW) := by
  let P := canonicalSchedule h
  let u' : Fin P.univ := ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩
  let vF : Fin P.valBound := ⟨v, hv.trans_eq (canonicalSchedule_valBound h).symm⟩
  have hsome : (s u).isSome = true := congrArg Option.isSome hsu
  obtain ⟨_, hdp, -⟩ := Option.map_eq_some_iff.mp ((hm.real_eq u').trans hsu)
  have hds : (dp (P.embedReal u')).isSome := congrArg Option.isSome hdp
  obtain ⟨z, he, _, hmr', hpot'⟩ :=
    (E.W.hOW (phReg (E.le18 hr) 1) (phReg (E.le18 hr) 2) (phPWk E hr) (phPWk_inj E hr)
      (phNe_pwk E hr 1 (by decide)) (phNe_pwk E hr 2 (by decide))).2
      u' vF hU hV hpro.ready hpro.rep hwfp (hpro.keep1.trans hu) (hpro.keep2.trans hvr)
  have hsw : opSwapKeys h s (.insert u v) = none := ite_eq_left hsome
  refine ⟨PMF.pure z, _, of_codeExecPeak_eq he (fun _ => le_rfl), ?_, fun q hq => ?_, ?_⟩
  · dsimp only [opSeedWaitLaw]
    rw [PMF.pure_map, hsw, obsSWMem_of_treeMemRep hmr']
    exact congrArg PMF.pure (Prod.ext
      (seeds_rawOverwrite _ _ _ _) (waitEntriesOf_rawOverwrite _ _ _))
  · rw [(PMF.mem_support_pure_iff _ _).mp hq]
    have hsc_ow := sentCount_rawOverwrite scheme st (P.embedReal u') vF
    refine ⟨_, _, sl, hmr', ?_,
      wellFormedPadded_rawOverwrite hwfp ((P.mem_paddedDom_iff dp _).mpr hds) vF, ?_⟩
    · dsimp only [Dynamic.step]
      rw [hsc_ow, castDict_update]
      exact hm.overwrite hds vF
    · dsimp only [Dynamic.step]
      rw [hsc_ow, hsc, Dictionary.card_dom_insert_eq_of_isSome hsome v]
  · dsimp only [updAmortBound]
    rw [tsum_pure_mul, hsw, show phPot h w E.K (z.addressSpaces .core).mem =
      phPot h w E.K (y.addressSpaces .core).mem from congrArg (E.K * ·) hpot', add_comm]
    exact add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.succ_pos P.depth)))

private theorem phUpd_insAbs {r w v : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {dp : (canonicalSchedule h).PaddedDict}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {s : Dictionary.State U} {u : Fin U} {x y : PhData r}
    (hU : Fits w U) (hV : Fits w V) (hsu : s u = none)
    (hm : (canonicalSchedule h).MatchesExternal dp st.sentCount (castDict h s))
    (hsc : st.sentCount = n - (Dictionary.dom s).card)
    (hwfp : st.WellFormedPadded scheme dp sl)
    (hval : Dynamic.valid V n s (.insert u v))
    (hpro : PhProPost w (E.le18 hr) scheme st (s u) x y)
    (hu : x.regs (phReg (E.le18 hr) 1) = u.val) (hvr : x.regs (phReg (E.le18 hr) 2) = v) :
    PhUpdArm w E scheme st s (.insert u v) (.seq (phInsPrep E hr) (phEmitSwap E hr)) y
      E.cSwapArm := by
  let h18 := E.le18 hr
  let P := canonicalSchedule h
  let u' : Fin P.univ := ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩
  have hcap' := canonicalSchedule_cap h
  have hcap : P.cap = n := hcap'
  have hcs := card_dom_castDict h s
  have hns := Option.not_isSome_iff_eq_none.mpr hsu
  have hlt : (Dictionary.dom s).card < n := hval.1.resolve_right hns
  obtain ⟨y₁, he1, hy1, hfr1, hm1, hsc1, hk1⟩ := phReadSent_exec E hr hU hV hpro.ready hpro.rep
  have hfit : Fits w (st.sentCount - 1) := fits_of_le_n h hU.le (by omega)
  have he2 := CodeExecPeak.exactBin (σ := physSig) (w := w) (x := y₁) (f := .sub)
    (d := phReg h18 14) (i := phReg h18 14) (j := phReg h18 6) (v := st.sentCount - 1)
    (by
      dsimp only [BinOp.evalExact]
      rw [hsc1, hk1 6 (by decide), hpro.c1,
        ite_eq_left (show 1 ≤ st.sentCount by omega)]) hfit
  let y₂ := y₁.set (phReg h18 14) (st.sentCount - 1)
  obtain ⟨y₃, he3, hb3, has3, hr9, hr10, hr11, hr12, hr13, hk3⟩ :=
    phCopy5_exec h18 6 14 5 1 2 (x := y₂) (hy1.bounded.set hfit)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hky (i : ℕ) (hi : i < 9) :
      y₂.regs (phReg h18 i (by omega)) = y.regs (phReg h18 i (by omega)) :=
    (phSet_ne (by omega)).trans (hk1 i (by omega))
  let z : Fin P.paddedUniv := P.sentinelKey ⟨st.sentCount - 1, by omega⟩
  have hsw : opSwapKeys h s (.insert u v) = some (z, P.embedReal u') := by
    dsimp only [opSwapKeys]
    rw [ite_eq_right hns]
    exact congrArg (fun k => some (P.sentinelKey k, P.embedReal u')) (Fin.ext (by
      dsimp only
      omega))
  have hfresh : P.embedReal u' ∉ P.paddedDom dp := fun hmem => by
    obtain ⟨_, hdp⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff dp _).mp hmem)
    have hc := (hm.real_eq u').symm.trans (congrArg (Option.map Fin.val) hdp)
    rw [show castDict h s u' = none from hsu] at hc
    cases hc
  have hcard : (P.paddedDom dp).card = P.cap := (P.card_paddedDom_eq hm).trans (by omega)
  refine phSwapArm_finish (sc' := st.sentCount - 1) E hr hU hV hval.2 (by omega) hm hsc hwfp
    hval hsw
    (Or.inr ⟨rfl, by omega, congrArg (· + (st.sentCount - 1)) (canonicalSchedule_univ h)⟩)
    (Or.inl ⟨rfl, u.isLt, rfl⟩) ?_ ?_
    ((phPeak_seq he1 hfr1 (phPeak_seq he2 (fun _ => rfl) he3)).mono_bound (by omega))
    (phReady_of_as (phReady_of_as hy1 (hy1.bounded.set hfit) rfl) hb3 has3)
    (fun q => (congrArg Cslib.WordRAM.AddressSpace.frontier (congrFun has3 q)).trans (hfr1 q))
    ((congrArg Cslib.WordRAM.AddressSpace.mem (congrFun has3 PhysPort.core)).trans hm1) hpro.rep
    ⟨(hk3 5 (by decide)).trans ((hky 5 (by decide)).trans hpro.c0),
     (hk3 6 (by decide)).trans ((hky 6 (by decide)).trans hpro.c1),
     (hk3 7 (by decide)).trans ((hky 7 (by decide)).trans hpro.c2),
     hr9.trans ((hky 6 (by decide)).trans hpro.c1), hr10.trans (phSet_self),
     hr11.trans ((hky 5 (by decide)).trans hpro.c0),
     hr12.trans ((hky 1 (by decide)).trans (hpro.keep1.trans hu)),
     hr13.trans ((hky 2 (by decide)).trans (hpro.keep2.trans hvr)),
     (hk3 14 (by decide)).trans (phSet_self)⟩
  · dsimp only [Dynamic.step]
    rw [castDict_update]
    exact hm.insert_fresh_full hfresh (not_lt_of_ge hcard.ge) ⟨by omega, by omega⟩ _
  · dsimp only [Dynamic.step]
    rw [Dictionary.card_dom_insert_eq_of_eq_none hsu v]
    omega

private theorem phUpd_delPres {r w vOld : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {dp : (canonicalSchedule h).PaddedDict}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {s : Dictionary.State U} {u : Fin U} {x y : PhData r}
    (hU : Fits w U) (hV : Fits w V) (hsu : s u = some vOld)
    (hm : (canonicalSchedule h).MatchesExternal dp st.sentCount (castDict h s))
    (hsc : st.sentCount = n - (Dictionary.dom s).card)
    (hwfp : st.WellFormedPadded scheme dp sl)
    (hpro : PhProPost w (E.le18 hr) scheme st (s u) x y)
    (hu : x.regs (phReg (E.le18 hr) 1) = u.val) :
    PhUpdArm w E scheme st s (.delete u) (.seq (phDelPrep E hr) (phEmitSwap E hr)) y
      E.cSwapArm := by
  let h18 := E.le18 hr
  let P := canonicalSchedule h
  let u' : Fin P.univ := ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩
  have hcap' := canonicalSchedule_cap h
  have hcs := card_dom_castDict h s
  have hs_le := P.matchesExternal_card_dom_le hm
  have ⟨hcap, hcap2⟩ : P.cap = n ∧ 2 ≤ P.cap := ⟨hcap', P.two_le_cap⟩
  have hsome : (s u).isSome = true := congrArg Option.isSome hsu
  have hmem_u : u ∈ Dictionary.dom s := (Dictionary.mem_dom_iff_isSome (s := s)).mpr hsome
  have hpos : 0 < (Dictionary.dom s).card := Finset.card_pos.mpr ⟨u, hmem_u⟩
  obtain ⟨y₁, he1, hy1, hfr1, hm1, hsc1, hk1⟩ := phReadSent_exec E hr hU hV hpro.ready hpro.rep
  obtain ⟨y₂, he2, hb2, has2, hr9, hr10, hr11, hr12, hr13, hk2⟩ :=
    phCopy5_exec h18 5 1 6 14 5 (x := y₁) hy1.bounded
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfit : Fits w (st.sentCount + 1) := fits_of_le_n h hU.le (by omega)
  have he3 := CodeExecPeak.exactBin (σ := physSig) (w := w) (x := y₂) (f := .add)
    (d := phReg h18 14) (i := phReg h18 14) (j := phReg h18 6) (v := st.sentCount + 1)
    (by
      dsimp only [BinOp.evalExact]
      rw [hk2 14 (by decide), hsc1, hk2 6 (by decide), hk1 6 (by decide), hpro.c1]) hfit
  have hsw : opSwapKeys h s (.delete u) =
      some (P.embedReal u', P.sentinelKey ⟨st.sentCount, by omega⟩) := by
    dsimp only [opSwapKeys]
    rw [dite_eq_left hsome]
    exact congrArg (fun k => some (P.embedReal u', P.sentinelKey k))
      (Fin.ext (show P.cap - (Dictionary.dom (castDict h s)).card = st.sentCount by omega))
  obtain ⟨_, hdp, -⟩ := Option.map_eq_some_iff.mp ((hm.real_eq u').trans hsu)
  have hmem_dp : P.embedReal u' ∈ P.paddedDom dp :=
    (P.mem_paddedDom_iff dp _).mpr (congrArg Option.isSome hdp)
  have hcard : (P.paddedDom dp).card = P.cap := (P.card_paddedDom_eq hm).trans (by omega)
  have hcard1 : (P.paddedDom (Function.update dp (P.embedReal u') none)).card < P.cap :=
    (congrArg Finset.card (P.paddedDom_update_none dp _)).trans_lt
      ((Finset.card_erase_of_mem hmem_dp).trans_lt (by omega))
  have hky (i : ℕ) (hi : i < 9) :
      (y₂.set (phReg h18 14) (st.sentCount + 1)).regs (phReg h18 i (by omega)) =
        y.regs (phReg h18 i (by omega)) :=
    (phSet_ne (by omega)).trans ((hk2 i (Or.inl hi)).trans (hk1 i (by omega)))
  refine phSwapArm_finish (iVal := 0) (sc' := st.sentCount + 1) E hr hU hV h.val_pos (by omega)
    hm hsc hwfp trivial hsw (Or.inl ⟨rfl, u.isLt, rfl⟩)
    (Or.inr ⟨rfl, by omega, congrArg (· + st.sentCount) (canonicalSchedule_univ h)⟩) ?_ ?_
    ((phPeak_seq he1 hfr1 (phPeak_seq he2 (fun q =>
      congrArg Cslib.WordRAM.AddressSpace.frontier (congrFun has2 q)) he3)).mono_bound (by omega))
    (phReady_of_as (phReady_of_as hy1 hb2 has2) (hb2.set hfit) rfl)
    (fun q => (congrArg Cslib.WordRAM.AddressSpace.frontier (congrFun has2 q)).trans (hfr1 q))
    ((congrArg Cslib.WordRAM.AddressSpace.mem (congrFun has2 PhysPort.core)).trans hm1) hpro.rep
    ⟨(hky 5 (by decide)).trans hpro.c0, (hky 6 (by decide)).trans hpro.c1,
     (hky 7 (by decide)).trans hpro.c2,
     (phSet_ne (by decide)).trans (hr9.trans ((hk1 5 (by decide)).trans hpro.c0)),
     (phSet_ne (by decide)).trans (hr10.trans ((hk1 1 (by decide)).trans (hpro.keep1.trans hu))),
     (phSet_ne (by decide)).trans (hr11.trans ((hk1 6 (by decide)).trans hpro.c1)),
     (phSet_ne (by decide)).trans (hr12.trans hsc1),
     (phSet_ne (by decide)).trans (hr13.trans ((hk1 5 (by decide)).trans hpro.c0)),
     phSet_self⟩
  · dsimp only [Dynamic.step]
    rw [castDict_update]
    exact ((hm.delete_ge hmem_dp hcard.ge).push_sentinel (not_le_of_gt hcard1) (by omega)).1
  · dsimp only [Dynamic.step]
    rw [Dynamic.card_dom_delete_eq_of_isSome hsome]
    omega

private theorem phWrap_upd {r w g cArm : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {s : Dictionary.State U} {o : Dynamic.Op U}
    {ans : Option ℕ} {x y : PhData r} {body : PhCode r} {μ : PMF (PhData r)} {T : ℝ≥0∞}
    (heP : CodeExecPeak w (phEmitPrologue E hr) x
      (fun z p => z = y ∧ ∀ q, p q = (x.addressSpaces q).frontier)
      (764 * E.W.cQ * (maxLevelStepCost q_min p_max + 1) + 5))
    (hpro : PhProPost w (E.le18 hr) scheme st ans x y)
    (hmr : TreeMemRep h w 0 scheme st 1 (x.addressSpaces .core).mem)
    (hexB : CodeExecDist w body y (fun q => (y.addressSpaces q).frontier) (T + (g : ℝ≥0∞)) μ)
    (hlaw : μ.map (fun u => obsSWMem h w (u.addressSpaces .core).mem) =
      opSeedWaitLaw h s o (st.seeds, waitEntriesOf (canonicalSchedule h) st))
    (hsup : ∀ u ∈ μ.support,
      CoreTreeRep h w scheme (Dynamic.step s o).1 (u.addressSpaces .core).mem)
    (ham : T + ∑' u, μ u * ((phPot h w E.K (u.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
      ((phPot h w E.K (y.addressSpaces .core).mem : ℕ) : ℝ≥0∞) +
        updAmortBound cArm (112 * E.K) E.cReh h scheme s o
          (st.seeds, waitEntriesOf (canonicalSchedule h) st))
    (hc : 764 * E.W.cQ + cArm + 5 + g ≤ E.cBase) :
    ∃ (μ' : PMF (PhData r)) (T' : ℝ≥0∞),
      CodeExecDist w (.seq (phEmitPrologue E hr) body) x
        (fun q => (x.addressSpaces q).frontier) T' μ' ∧
      μ'.map (fun u => obsSWMem h w (u.addressSpaces .core).mem) =
        opSeedWaitLaw h s o (obsSWMem h w (x.addressSpaces .core).mem) ∧
      (∀ u ∈ μ'.support, CoreTreeRep h w scheme (Dynamic.step s o).1 (u.addressSpaces .core).mem) ∧
      T' + ∑' u, μ' u * ((phPot h w E.K (u.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
        ((phPot h w E.K (x.addressSpaces .core).mem : ℕ) : ℝ≥0∞) +
          updAmortBound E.cBase (112 * E.K) E.cReh h scheme s o
            (obsSWMem h w (x.addressSpaces .core).mem) := by
  let Mq := maxLevelStepCost q_min p_max + 1
  let D := (canonicalSchedule h).depth + 1
  let a := 764 * E.W.cQ * Mq + 5 + g
  have hobs := obsSWMem_of_treeMemRep hmr
  have hex := ((of_codeExecPeak_eq heP (fun _ => le_rfl)).seq_pure
    (hexB.mono_peak fun q => (hpro.fr_eq q).le)).mono
    (show ((764 * E.W.cQ * Mq + 5 : ℕ) : ℝ≥0∞) + (T + (g : ℝ≥0∞)) ≤ (a : ℝ≥0∞) + T from
      le_of_eq (by
        dsimp only [a]
        rw [Nat.cast_add (764 * E.W.cQ * Mq + 5) g]
        ring))
  have hle : a + cArm * Mq * D ≤ E.cBase * Mq * D := by
    have hq : 764 * E.W.cQ * Mq ≤ 764 * E.W.cQ * Mq * D :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hb := phBase_add_le (a := 5 + g) (c₁ := 764 * E.W.cQ + cArm) (c₂ := E.cBase)
      (M := Mq) (D := D) (Nat.succ_pos _) (Nat.succ_pos _) (by omega)
    have hring : 764 * E.W.cQ * Mq * D + cArm * Mq * D = (764 * E.W.cQ + cArm) * Mq * D := by ring
    omega
  rw [show phPot h w E.K (y.addressSpaces .core).mem = phPot h w E.K (x.addressSpaces .core).mem
    from congrArg (E.K * ·) hpro.pot_eq] at ham
  exact ⟨μ, (a : ℝ≥0∞) + T, hex, hobs.symm ▸ hlaw, hsup, hobs.symm ▸ phUpdBound_add ham hle⟩

private theorem phEmitOpPhys_upd {r w : ℕ} (E : PhBundle) (hr : 16 + E.nWk ≤ r)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s : Dictionary.State U} {x : PhData r}
    (hU : Fits w U) (hV : Fits w V) (hx : PhysRehashReady h w x)
    (htr : CoreTreeRep h w scheme s (x.addressSpaces .core).mem)
    (o : Dynamic.Op U) (hnq : ∀ u, o ≠ .query u) (hval : Dynamic.valid V n s o)
    (harg : opPhysArgMatch (Nat.le_trans (by decide : 3 ≤ 16)
      ((Nat.le_add_right 16 _).trans hr)) o x.regs) :
    let xm := (x.addressSpaces .core).mem
    ∃ (μ : PMF (PhData r)) (T : ℝ≥0∞),
      CodeExecDist w (phEmitOpPhys E hr) x (fun q => (x.addressSpaces q).frontier) T μ ∧
      μ.map (fun z => obsSWMem h w (z.addressSpaces .core).mem) =
        opSeedWaitLaw h s o (obsSWMem h w xm) ∧
      (∀ z ∈ μ.support, CoreTreeRep h w scheme (Dynamic.step s o).1 (z.addressSpaces .core).mem) ∧
      T + ∑' z, μ z * ((phPot h w E.K (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
        ((phPot h w E.K xm : ℕ) : ℝ≥0∞) +
          updAmortBound E.cBase (112 * E.K) E.cReh h scheme s o (obsSWMem h w xm) := by
  let h18 := E.le18 hr
  obtain ⟨st, dp, sl, hmr, hm, hwfp, hsc⟩ := htr
  have hne {y : PhData r} {i j : Fin r} {a b : ℕ} (hi : y.regs i = a) (hj : y.regs j = b)
      (hab : a ≠ b) : ¬(Cond.eq i j).Holds ⟨y.regs, fun _ => 0⟩ :=
    fun he => hab (hi.symm.trans (he.trans hj))
  cases o with
  | query u => exact absurd rfl (hnq u)
  | insert u v =>
    obtain ⟨ht0, hu, hvr⟩ := harg
    obtain ⟨y, heP, hpro⟩ := phPrologue_exec E hr hU hV hx hmr ⟨dp, sl, hm, hwfp⟩ hu
    have hn0 := hne (hpro.keep0.trans ht0) hpro.c0 (by decide)
    have he1 : (Cond.eq (phReg h18 0) (phReg h18 6)).Holds ⟨y.regs, fun _ => 0⟩ :=
      (hpro.keep0.trans ht0).trans hpro.c1.symm
    cases hsu : s u with
    | some _ =>
      obtain ⟨μ, T, he, hl, hs, ha⟩ := phUpd_ow E hr hU hV hval.2 hsu hm hsc hwfp hpro hu hvr
      have hr1 : y.regs (phReg h18 3) = 1 :=
        hpro.res3.trans (ite_eq_left (congrArg Option.isSome hsu))
      exact phWrap_upd (g := 4) E hr heP hpro hmr
        (phDNeg hn0 (phDPos he1 (phDPos (cond := .eq (phReg h18 3) (phReg h18 6))
          (hr1.trans hpro.c1.symm) (phT0 he))))
        hl hs ha (E.cBase_of (Or.inl le_rfl) (by decide))
    | none =>
      obtain ⟨μ, T, he, hl, hs, ha⟩ := phUpd_insAbs E hr hU hV hsu hm hsc hwfp hval hpro hu hvr
      have hr0 : y.regs (phReg h18 3) = 0 :=
        hpro.res3.trans (ite_eq_right (Option.not_isSome_iff_eq_none.mpr hsu))
      exact phWrap_upd (g := 5) E hr heP hpro hmr
        (phDNeg hn0 (phDPos he1 (phDNeg (hne hr0 hpro.c1 (by decide)) (phT0 he))))
        hl hs ha (E.cBase_of (Or.inr le_rfl) (by decide))
  | delete u =>
    obtain ⟨ht0, hu⟩ := harg
    obtain ⟨y, heP, hpro⟩ := phPrologue_exec E hr hU hV hx hmr ⟨dp, sl, hm, hwfp⟩ hu
    have hn0 := hne (hpro.keep0.trans ht0) hpro.c0 (by decide)
    have hn1 := hne (hpro.keep0.trans ht0) hpro.c1 (by decide)
    cases hsu : s u with
    | none =>
      have hns := Option.not_isSome_iff_eq_none.mpr hsu
      have hr0 : y.regs (phReg h18 3) = 0 := hpro.res3.trans (ite_eq_right hns)
      have hsw : opSwapKeys h s (.delete u) = none := dite_eq_right hns
      have hsk := of_codeExecPeak_eq (CodeExecPeak.skip (σ := physSig) (B := .exact) (w := w)
        (x := y) ⟨rfl, fun _ => rfl⟩) (fun _ => le_rfl)
      refine phWrap_upd (g := 5) (cArm := 0) E hr heP hpro hmr
        (phDNeg hn0 (phDNeg hn1 (phDPos (cond := .eq (phReg h18 3) (phReg h18 5))
          (hr0.trans hpro.c0.symm) (phT0 hsk))))
        ?_ (fun q hq => ?_) ?_ (E.cBase_of (Or.inl (Nat.zero_le _)) (by decide))
      · dsimp only [opSeedWaitLaw]
        rw [PMF.pure_map, hsw, obsSWMem_of_treeMemRep hpro.rep]
      · rw [(PMF.mem_support_pure_iff _ _).mp hq]
        dsimp only [Dynamic.step]
        rw [← hsu, Function.update_eq_self]
        exact ⟨st, dp, sl, hpro.rep, hm, hwfp, hsc⟩
      · rw [tsum_pure_mul, Nat.cast_zero, zero_add]
        exact le_self_add
    | some _ =>
      obtain ⟨μ, T, he, hl, hs, ha⟩ := phUpd_delPres E hr hU hV hsu hm hsc hwfp hpro hu
      have hr1 : y.regs (phReg h18 3) = 1 :=
        hpro.res3.trans (ite_eq_left (congrArg Option.isSome hsu))
      exact phWrap_upd (g := 6) E hr heP hpro hmr
        (phDNeg hn0 (phDNeg hn1 (phDNeg (hne hr1 hpro.c0 (by decide)) (phT0 he))))
        hl hs ha (E.cBase_of (Or.inr le_rfl) le_rfl)

end PadStep

/-- Parameter-free, width-free (`¬ReadsWidth`) seven-port `physSig` dictionary dispatcher
satisfying `OpPhysSpec`: deterministic `O_{q_min, p_max}(1)` queries and coupled `opSeedWaitLaw`
updates with exact initial-frontier peaks and an amortized `rootForestPot` expected-time bound. -/
theorem exists_opPhys :
    ∃ (c : OpPhysConsts)
      (emit : ∀ {r : ℕ}, 16 + c.nWk ≤ r → Cslib.WordRAM.AddressSpace.Code physSig .exact r),
      OpPhysSpec c emit := by
  obtain ⟨W⟩ := exists_dispatchPrimOps
  obtain ⟨nSub, cPot, cSub, eSub, hSub0⟩ := exists_subtreeRehash_core
  obtain ⟨nGlob, cGlob, eGlob, hGlob0⟩ := exists_globalRehash_phys
  let E : PhBundle :=
    { W := W, nSub := nSub, cPot := cPot, cSub := cSub, eSub := eSub,
      nGlob := nGlob, cGlob := cGlob, eGlob := eGlob,
      hSub := fun src tmp ht hd => by
        obtain ⟨hnw, _, hfull⟩ := hSub0 src tmp ht hd
        refine ⟨hnw, fun x hx hin ctx => ?_⟩
        obtain ⟨μ, T, he, _, hst, hsup, ham⟩ := hfull x hx hin ctx
        exact ⟨μ, T, he, hst, fun z hz => ⟨(hsup z hz).1, (hsup z hz).2.splice⟩, ham⟩
      hGlob := fun src tmp ht hd => by
        obtain ⟨hnw, hrun⟩ := hGlob0 src tmp ht hd
        refine ⟨hnw, fun c iv d' x hd' hx hin hsr => ?_⟩
        obtain ⟨μ, T, he, _, hst, hsup, _, ham⟩ := hrun c iv d' x hd' hx hin hsr
        exact ⟨μ, T, he, hst, hsup, ham⟩ }
  refine ⟨⟨E.nWk, E.K, E.W.cQ, E.cBase, E.cReh⟩, fun hr => phEmitOpPhys E hr,
    W.three_le_nPrim.trans (le_max_left _ _), fun hr => ⟨phEmitOpPhys_nrw E hr, ?_⟩⟩
  intro U V n R p_min q_min p_max q_max w h scheme s x fe xm h5 hU hV hx htr
  refine ⟨fun u ht0 hu => ?_, fun o hnq hval harg =>
    phEmitOpPhys_upd E hr hU hV hx htr o hnq hval harg⟩
  obtain ⟨st, dp, sl, hmr, hm, hwfp, hsc⟩ := htr
  obtain ⟨y, heP, hpro⟩ := phPrologue_exec E hr hU hV hx hmr ⟨dp, sl, hm, hwfp⟩ hu
  have heq0 : (Cond.eq (phReg (E.le18 hr) 0) (phReg (E.le18 hr) 5)).Holds ⟨y.regs, fun _ => 0⟩ :=
    (hpro.keep0.trans ht0).trans hpro.c0.symm
  exact ⟨y, CodeExecPeak.mono_bound (phPeak_seq heP hpro.fr_eq
      (CodeExecPeak.branch_pos heq0 (CodeExecPeak.skip ⟨rfl, fun _ => rfl⟩))) (by
        dsimp only
        omega),
    hpro.res3, hpro.res4,
    ⟨st, dp, sl, hpro.rep, hm, hwfp, hsc⟩, hpro.pot_eq,
    (obsSWMem_of_treeMemRep hpro.rep).trans (obsSWMem_of_treeMemRep hmr).symm⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

end
