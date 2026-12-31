/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.Ops
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.RealizeStore
import Mathlib.Tactic.FinCases

/-!
# Word-RAM Random-Swap Standalone Three-Port Instantiation

This module instantiates the generic `SplitOps` runners of
`CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.Ops`
([LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39) on a standalone three-port address-space signature `SwapPort` with a read-only
table port `.tab` (holding the packed seed and `logL` table) and two fully resizable read-write
ports `.words` (width `wCell`) and `.bits` (width `1`). All definitions and results are original
formalization infrastructure (#5349).

* **Scope:** Fixed-seed deterministic `rmwProg` and `resizeProg` (`192 ≤ wCell`,
  `1 ≤ ts.bitLen / wCell`, `L_r ∈ [wCell / 64, wCell / 32]`; probabilistic bounds in
  `Succinct.RandomSwap.Prob` and randomized seed sampling in `WordRAM.RandomSwap.Init` separate;
  #5349). Callers pass `a.env.seed.w = w` as a register input (`work = 0`, `¬ReadsWidth`).
* **Masked pure-read preservation:** Masked cell updates use
  `Cslib.DataStructure.Succinct.maskUpdate` and skip `Store.write` when `mask = 0`, so `mask = 0`
  proves `s' = s` under `StoreFootprint.only {.words, .bits}`.

## Main definitions

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SwapPort`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.swapSig`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.tapesResizeFootprint`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.portSplitOps`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.portSafe`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.PortSplitRep`: three-port signature,
  write/resize footprint, direct `SplitOps` backend, trivial safety bundle, and representation
  predicate.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.RmwArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encRmwArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.rmwProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.RmwPre`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.resizeProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ResizePre`: standalone masked
  read-modify-write and single-step resize programs, argument bundle, and preconditions.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.rmwProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_rmw`: standalone read-modify-write
  specification (cost at most `12 + 2 * rmwCount`) and zero-work `Store.Realizes`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.resizeProg_storeTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_resize`: standalone single-step resize
  specification (cost at most `24 + 2 * resizeOps`) and zero-work `Store.Realizes`.

## Implementation notes

Supporting direct-port backend and peak-frontier lemmas:
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.portSplitOps_rmwContract`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.portSplitOps_contract`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.portSplitOps_realized`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.portSplitOps_peakBound`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.peak_rmwProg`, and
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.resizeProg_peak_le`.

`peak_rmwProg` holds unconditionally for all `a` and `s`, and `resizeProg_peak_le` follows directly
from `resizeFromInfoProg_peak_le` (with `portSplitOps_contract` and `portSplitOps_peakBound`),
keeping `execRmwPlanProg` and `resizeFromInfoProg` opaque.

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
open Cslib.DataStructure.WordRAM.AddressSpace.Store (StoreTriple storeBind₀ storeWire)
open Cslib.DataStructure.Succinct (maskUpdate)
open Cslib.DataStructure.Succinct.RandomSwap
  (Seed ValidLen ResizeStep wordLen bitLen encode rmwCount execRmwPlan_spec
    execRmwPlan_cost resizeClient_spec resizeClient_cost resizeOps rmwPlan execRmwPlan
    resizeClient)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
  (writeBitsAt writeBitsAt_lt_two_pow readBitsAt readBitsAt_writeBitsAt_of_disjoint
    readBitsAt_writeBitsAt_self)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray (packedWords readBitSlice_zero)

/-! ## Direct three-port `SplitOps` backend -/

/-- Port index for the standalone three-port random-swap tape. -/
inductive SwapPort where
  /-- Read-only port holding the packed seed and `logL` table. -/
  | tab
  /-- Read-write fully resizable `wCell`-bit word tape. -/
  | words
  /-- Read-write fully resizable `1`-bit extra-bit tape. -/
  | bits
  deriving DecidableEq, Repr

/-- Capability signature for `SwapPort`: `.tab` is read-only and `.words`/`.bits` are fully
resizable read-write ports. -/
@[expose] def swapSig : AddressSpaceSig SwapPort
  | .tab => .readOnly
  | .words => .readWrite .full
  | .bits => .readWrite .full

/-- Store footprint permitting writes and resizes on `.words` and `.bits` while keeping `.tab`
unchanged. -/
@[expose] def tapesResizeFootprint : StoreFootprint SwapPort where
  bits t := Set.ofPred fun _ => t = .words ∨ t = .bits
  resize := {.words, .bits}

private def portRmwCell (t : SwapPort) (ht : (swapSig t).canWrite = true) :
    Unit × RmwOpArgs → Store.Prog swapSig ℕ
  | (_, a) => do
    let old ← Store.read t a.idx
    if a.mask = 0 then
      pure old
    else
      let _ ← Store.write t ht a.idx (maskUpdate old a.mask a.val)
      pure old

/-- Direct `SplitOps` backend over `SwapPort`, updating masked cells with `maskUpdate` and skipping
`Store.write` when `mask = 0`. -/
def portSplitOps : SplitOps swapSig Unit where
  rmwWord := portRmwCell .words rfl
  rmwBit := portRmwCell .bits rfl
  allocWord := fun _ => do
    let _ ← Store.grow .words rfl
    pure ()
  releaseWord := fun _ => Store.shrink .words rfl
  allocBit := fun _ => do
    let _ ← Store.grow .bits rfl
    pure ()
  releaseBit := fun _ => Store.shrink .bits rfl

/-- Trivial safety bundle for `portSplitOps`. -/
@[expose] def portSafe : SplitOps.Safe SwapPort Unit where
  rmwWord := fun _ _ _ => True
  rmwBit := fun _ _ _ => True
  allocWord := fun _ _ _ => True
  releaseWord := fun _ _ _ => True
  allocBit := fun _ _ _ => True
  releaseBit := fun _ _ _ => True

/-- Representation predicate matching `s .words` and `s .bits` with a `SplitTape.State wCell`. -/
@[expose] def PortSplitRep {wCell : ℕ} (e : SplitTape.State wCell)
    (s : AddressSpaceStore SwapPort) : Prop :=
  s .words = e.store .words ∧ s .bits = e.store .bits

private theorem mem_tapesResize_bits (t : SwapPort) (ht : t = .words ∨ t = .bits) (j : ℕ) :
    j ∈ tapesResizeFootprint.bits t := ht

private theorem mem_only_words_bits (t : SwapPort) (ht : t = .words ∨ t = .bits) (j : ℕ) :
    j ∈ (StoreFootprint.only {.words, .bits}).bits t := ht

private theorem frontier_update_write? (t : SwapPort) (s : AddressSpaceStore SwapPort)
    (i nv : ℕ) (q : SwapPort) :
    (Function.update s t (((s t).write? i nv).getD (s t)) q).frontier = (s q).frontier := by
  rcases eq_or_ne q t with rfl | hne
  · dsimp only [Cslib.WordRAM.AddressSpace.write?]
    rw [Function.update_self]
    split_ifs <;> rfl
  · exact congrArg Cslib.WordRAM.AddressSpace.frontier (Function.update_of_ne hne _ _)

private theorem peak_portRmwCell (t : SwapPort) (ht : (swapSig t).canWrite = true)
    (a : RmwOpArgs) (s : AddressSpaceStore SwapPort) (q : SwapPort) :
    Store.peak (portRmwCell t ht ((), a)) s q = (s q).frontier := by
  dsimp only [portRmwCell]
  rw [← PFunctor.FreeM.bind_eq_bind, Store.peak_bind]
  have hread : Store.peak (Store.read (σ := swapSig) t a.idx) s q = (s q).frontier :=
    Nat.max_self _
  have hst : (Store.spec swapSig 0).clientState s (Store.read t a.idx) = s := rfl
  have hres : (Store.spec swapSig 0).clientResult s (Store.read t a.idx) = (s t).mem a.idx := rfl
  rw [hread, hst, hres]
  by_cases hm : a.mask = 0
  · simp only [hm, ↓reduceIte]
    exact Nat.max_self _
  · simp only [hm, ↓reduceIte]
    rw [← PFunctor.FreeM.bind_eq_bind, Store.peak_bind]
    have hwrite : Store.peak (Store.write (σ := swapSig) t ht a.idx
        (maskUpdate ((s t).mem a.idx) a.mask a.val)) s q = (s q).frontier :=
      Nat.max_eq_left (frontier_update_write? t s a.idx _ q).le
    have hwst : Store.peak (pure ((s t).mem a.idx) : Store.Prog swapSig ℕ)
        ((Store.spec swapSig 0).clientState s (Store.write t ht a.idx
          (maskUpdate ((s t).mem a.idx) a.mask a.val))) q = (s q).frontier :=
      frontier_update_write? t s a.idx _ q
    rw [hwrite, hwst, Nat.max_self, Nat.max_self]

private theorem clientState_frontier_portRmwCell (t : SwapPort) (ht : (swapSig t).canWrite = true)
    (a : RmwOpArgs) (s : AddressSpaceStore SwapPort) (q : SwapPort) :
    ((Store.spec swapSig 0).clientState s (portRmwCell t ht ((), a)) q).frontier =
      (s q).frontier := by
  dsimp only [portRmwCell]
  simp only [StateTransitionSpec.clientState_bind]
  by_cases hm : a.mask = 0
  · simp only [hm, ↓reduceIte, StateTransitionSpec.clientState_pure]
    rfl
  · simp only [hm, ↓reduceIte, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
    exact frontier_update_write? t s a.idx _ q

private theorem modifiesStore_update_port {F : StoreFootprint SwapPort}
    {s : AddressSpaceStore SwapPort} {t : SwapPort} {t' : Cslib.WordRAM.AddressSpace}
    (ht_w : t'.width = (s t).width)
    (ht_fr : t ∉ F.resize → t'.frontier = (s t).frontier)
    (hFt : ∀ j, j ∈ F.bits t)
    (ht_bd : (s t).Bounded → t'.Bounded) :
    ModifiesStore F s (Function.update s t t') := by
  refine ⟨fun q => ?_, fun q hq => ?_, fun hb q => ?_, fun q j hj => ?_⟩
  · rcases eq_or_ne q t with hqt | hne
    · rw [hqt, Function.update_self]
      exact ht_w
    · rw [Function.update_of_ne hne]
  · rcases eq_or_ne q t with hqt | hne
    · rw [hqt, Function.update_self]
      exact ht_fr (hqt ▸ hq)
    · rw [Function.update_of_ne hne]
  · rcases eq_or_ne q t with hqt | hne
    · rw [hqt, Function.update_self]
      exact ht_bd (hb t)
    · rw [Function.update_of_ne hne]
      exact hb q
  · rcases eq_or_ne q t with hqt | hne
    · exact False.elim (hj (hqt ▸ hFt j))
    · rw [Function.update_of_ne hne]

private theorem portRmwCell_storeTriple (t : SwapPort) (ht : (swapSig t).canWrite = true)
    {w : ℕ} {s : AddressSpaceStore SwapPort} {i m v : ℕ} {F : StoreFootprint SwapPort}
    (hF : ∀ j, j ∈ F.bits t) (hbd : i < (s t).frontier)
    (hw_cell : (s t).width ≤ w) (hmem : Fits (s t).width ((s t).mem i))
    (hm : Fits (s t).width m) :
    let nv := maskUpdate ((s t).mem i) m v
    let s' := if m = 0 then s else Function.update s t ⟨(s t).width, (s t).frontier,
      Function.update (s t).mem i nv⟩
    StoreTriple w s (portRmwCell t ht ((), ⟨i, m, v⟩)) 2 F fun r s₁ =>
      r = (s t).mem i ∧ s₁ = s' := by
  have hmem_w : Fits w ((s t).mem i) :=
    hmem.trans_le (Nat.pow_le_pow_right Nat.two_pos hw_cell)
  refine StoreTriple.read_bind hbd hmem_w ?_
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceIte]
    exact StoreTriple.mono (StoreTriple.pure ⟨rfl, rfl⟩) (by decide)
      (fun _ => Set.Subset.rfl) Set.Subset.rfl (fun _ _ _ h => h)
  · simp only [hm0, ↓reduceIte]
    have hfit : Fits (s t).width (maskUpdate ((s t).mem i) m v) :=
      maskUpdate_lt_two_pow v hmem hm
    have hwr : ((s t).write? i (maskUpdate ((s t).mem i) m v)).getD (s t) =
        ⟨(s t).width, (s t).frontier,
          Function.update (s t).mem i (maskUpdate ((s t).mem i) m v)⟩ := by
      rw [Cslib.WordRAM.AddressSpace.write?_eq_some.mpr ⟨hbd, hfit, rfl⟩, Option.getD_some]
    have hst : StoreTriple w s
        (Store.write (σ := swapSig) t ht i (maskUpdate ((s t).mem i) m v)) 1 F fun _ s₁ =>
          s₁ = Function.update s t
            ⟨(s t).width, (s t).frontier,
              Function.update (s t).mem i (maskUpdate ((s t).mem i) m v)⟩ := by
      refine Store.storeTriple_iff.mpr ⟨⟨⟨hbd, hfit⟩, trivial⟩, le_rfl, ?_, ?_⟩
      · change ModifiesStore F s
          (Function.update s t (((s t).write? i (maskUpdate ((s t).mem i) m v)).getD (s t)))
        have hwt : (s t).write? i (maskUpdate ((s t).mem i) m v) =
            some ⟨(s t).width, (s t).frontier,
              Function.update (s t).mem i (maskUpdate ((s t).mem i) m v)⟩ :=
          Cslib.WordRAM.AddressSpace.write?_eq_some.mpr ⟨hbd, hfit, rfl⟩
        rw [hwr]
        exact modifiesStore_update_port rfl (fun _ => rfl) hF fun hb => hb.write? hwt
      · change Function.update s t (((s t).write? i (maskUpdate ((s t).mem i) m v)).getD (s t)) = _
        rw [hwr]
    exact StoreTriple.bind hst (fun _ s₁ hs₁ => StoreTriple.pure ⟨rfl, hs₁⟩)
      (fun _ => Set.Subset.rfl) Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl le_rfl

private theorem portRmwContract_gen {w wCell : ℕ} {tabSpace : Cslib.WordRAM.AddressSpace}
    (hwc : wCell ≤ w) {F : StoreFootprint SwapPort}
    (hFw : ∀ j, j ∈ F.bits .words) (hFb : ∀ j, j ∈ F.bits .bits) :
    portSplitOps.RmwContract portSafe w wCell () F (fun _ _ => 2)
      (fun e s => s .tab = tabSpace ∧ PortSplitRep e s) where
  rmwWord_ok e s i m v hrep hv := by
    obtain ⟨htab, ⟨hw, hb⟩⟩ := hrep
    have hwc_s : (s .words).width ≤ w := by
      rw [hw, e.words_width]
      exact hwc
    have hfit_s : Fits (s .words).width ((s .words).mem i) := by
      rw [hw, e.words_width]
      exact e.word_fits i
    have hm_s : Fits (s .words).width m := by
      rw [hw, e.words_width]
      exact hv.2.1
    refine ⟨trivial, StoreTriple.mono (portRmwCell_storeTriple .words rfl hFw
        (hw ▸ hv.1) hwc_s hfit_s hm_s)
      le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl (fun r s' _ ⟨hr, hs'⟩ => ?_)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr, hw]
      rfl
    · rw [hs']
      split_ifs <;> simp only [Function.update_of_ne (by decide : SwapPort.tab ≠ .words), htab]
    · rw [hs']
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, SplitTape.step_rmwWord_zero, hw]
      · simp only [hm0, ↓reduceIte, Function.update_self, SplitTape.step_rmwWord_words e m v hv.1,
          hw, e.words_width, Nat.and_two_pow_sub_one_of_lt_two_pow hv.2.1]
    · rw [hs']
      split_ifs <;>
        simp only [Function.update_of_ne (by decide : SwapPort.bits ≠ .words), hb] <;> rfl
  rmwBit_ok e s p m v hrep hv := by
    obtain ⟨htab, ⟨hw, hb⟩⟩ := hrep
    have hw_cell1 : 1 ≤ wCell := Nat.pos_of_ne_zero fun h0 =>
      Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.bitLen_lt (by rw [h0, Nat.mul_zero]))
    have hw1 : 1 ≤ w := hw_cell1.trans hwc
    refine ⟨trivial, StoreTriple.mono (portRmwCell_storeTriple .bits rfl hFb
        (hb ▸ hv.1) (hb ▸ e.bits_width ▸ hw1) (hb ▸ e.bits_width ▸ e.bits_mem_lt_two p)
        (hb ▸ e.bits_width ▸ hv.2.1))
      le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl (fun r s' _ ⟨hr, hs'⟩ => ?_)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr, hb]
      rfl
    · rw [hs']
      split_ifs <;> simp only [Function.update_of_ne (by decide : SwapPort.tab ≠ .bits), htab]
    · rw [hs']
      split_ifs <;> simp only [Function.update_of_ne (by decide : SwapPort.words ≠ .bits), hw]
      all_goals rfl
    · rw [hs']
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, SplitTape.step_rmwBit_zero, hb]
      · simp only [hm0, ↓reduceIte, Function.update_self, SplitTape.step_rmwBit_bits e m v hv.1,
          hb, e.bits_width]
        rw [show m &&& 1 = m from Nat.and_two_pow_sub_one_of_lt_two_pow (n := 1) hv.2.1]

private theorem grow_storeTriple (t : SwapPort) (hg : (swapSig t).canGrow = true)
    {w : ℕ} {s : AddressSpaceStore SwapPort} (hfit : Fits w ((s t).frontier + 1))
    (hres : t ∈ tapesResizeFootprint.resize) (hFt : ∀ j, j ∈ tapesResizeFootprint.bits t) :
    StoreTriple w s (Store.grow (σ := swapSig) t hg >>= fun _ => pure ()) 2
      tapesResizeFootprint fun _ s' => s' = Function.update s t (((s t).push? 0).getD (s t)) := by
  have hp : (s t).push? 0 = some ⟨(s t).width, (s t).frontier + 1,
      Function.update (s t).mem (s t).frontier 0⟩ :=
    Cslib.WordRAM.AddressSpace.push?_eq_some.mpr ⟨Cslib.WordRAM.fits_zero _, rfl⟩
  have hm : ModifiesStore tapesResizeFootprint s
      (Function.update s t (((s t).push? 0).getD (s t))) := by
    rw [Cslib.WordRAM.AddressSpace.push_zero_getD]
    exact modifiesStore_update_port rfl (fun h => False.elim (h hres)) hFt fun hb => hb.push? hp
  have hgrow : StoreTriple w s (Store.grow (σ := swapSig) t hg) 1 tapesResizeFootprint
      fun _ s' => s' = Function.update s t (((s t).push? 0).getD (s t)) := by
    refine Store.storeTriple_iff.mpr ⟨⟨hfit, trivial⟩, le_rfl, ?_, rfl⟩
    change ModifiesStore tapesResizeFootprint s (Function.update s t (((s t).push? 0).getD (s t)))
    exact hm
  exact StoreTriple.bind hgrow (fun _ s' hs' => StoreTriple.pure hs')
    (fun _ => Set.Subset.rfl) Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
    (by decide)

private theorem shrink_storeTriple (t : SwapPort) (hs_op : (swapSig t).canShrink = true)
    {w : ℕ} {s : AddressSpaceStore SwapPort} (hfr : 1 ≤ (s t).frontier)
    (hres : t ∈ tapesResizeFootprint.resize) (hFt : ∀ j, j ∈ tapesResizeFootprint.bits t) :
    StoreTriple w s (Store.shrink (σ := swapSig) t hs_op) 2 tapesResizeFootprint
      fun _ s' => s' = Function.update s t ((s t).pop?.getD (s t)) := by
  have hp : (s t).pop? = some ⟨(s t).width, (s t).frontier - 1,
      Function.update (s t).mem ((s t).frontier - 1) 0⟩ :=
    Cslib.WordRAM.AddressSpace.pop?_eq_some.mpr ⟨hfr, rfl⟩
  have hm : ModifiesStore tapesResizeFootprint s
      (Function.update s t ((s t).pop?.getD (s t))) := by
    rw [hp, Option.getD_some]
    exact modifiesStore_update_port rfl (fun h => False.elim (h hres)) hFt fun hb => hb.pop? hp
  refine Store.storeTriple_iff.mpr ⟨⟨hfr, trivial⟩, show (1 : ℕ) ≤ 2 from Nat.le_succ 1, ?_, rfl⟩
  change ModifiesStore tapesResizeFootprint s (Function.update s t ((s t).pop?.getD (s t)))
  exact hm

/-- Non-resizing `RmwContract` for `portSplitOps` at cost at most `2` per operation. -/
theorem portSplitOps_rmwContract {w wCell : ℕ} {tabSpace : Cslib.WordRAM.AddressSpace}
    (hwc : wCell ≤ w) :
    portSplitOps.RmwContract portSafe w wCell () (StoreFootprint.only {.words, .bits})
      (fun _ _ => 2) (fun e s => s .tab = tabSpace ∧ PortSplitRep e s) :=
  portRmwContract_gen hwc (mem_only_words_bits .words (Or.inl rfl))
    (mem_only_words_bits .bits (Or.inr rfl))

private theorem portSplitOps_allocWord_ok {w wCell maxTotal : ℕ}
    {tabSpace : Cslib.WordRAM.AddressSpace} (hfit : Fits w maxTotal)
    {e : SplitTape.State wCell} {s : AddressSpaceStore SwapPort}
    (hrep : s .tab = tabSpace ∧ PortSplitRep e s) (htot : e.totalBits + wCell ≤ maxTotal) :
    portSafe.allocWord w () s ∧
      StoreTriple w s (portSplitOps.allocWord ()) 2 tapesResizeFootprint fun _ s' =>
        s' .tab = tabSpace ∧ PortSplitRep (SplitTape.step wCell e .allocWord).1 s' := by
  obtain ⟨htab, ⟨hw, hb⟩⟩ := hrep
  have hw1 : 1 ≤ wCell := Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.bitLen_lt (by rw [h0, Nat.mul_zero]))
  have hwl_lt : (s .words).frontier + 1 < 2 ^ w := by
    have hmul : e.wordLen ≤ wCell * e.wordLen := Nat.le_mul_of_pos_left _ hw1
    have hle : e.wordLen + 1 ≤ maxTotal := by
      dsimp only [SplitTape.State.totalBits] at htot
      omega
    have hfr : e.wordLen = (s .words).frontier :=
      congrArg Cslib.WordRAM.AddressSpace.frontier hw.symm
    exact (hfr ▸ hle).trans_lt hfit
  refine ⟨trivial, StoreTriple.mono
    (grow_storeTriple .words rfl hwl_lt (Or.inl rfl) (mem_tapesResize_bits .words (Or.inl rfl)))
    le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ s' _ hs' => ?_⟩
  dsimp only [PortSplitRep]
  rw [hs', Function.update_of_ne (by decide : SwapPort.tab ≠ .words),
    Function.update_self, Function.update_of_ne (by decide : SwapPort.bits ≠ .words)]
  refine ⟨htab, ?_, hb⟩
  rw [SplitTape.step_allocWord_words e, hw, Cslib.WordRAM.AddressSpace.push_zero_getD,
    e.words_width, Function.update_eq_self_iff.mpr ((e.bounded .words).zero_above le_rfl).symm]

private theorem portSplitOps_allocBit_ok {w wCell maxTotal : ℕ}
    {tabSpace : Cslib.WordRAM.AddressSpace} (hfit : Fits w maxTotal)
    {e : SplitTape.State wCell} {s : AddressSpaceStore SwapPort}
    (hrep : s .tab = tabSpace ∧ PortSplitRep e s) (hv : SplitTape.valid wCell e .allocBit)
    (htot : e.totalBits + 1 ≤ maxTotal) :
    portSafe.allocBit w () s ∧
      StoreTriple w s (portSplitOps.allocBit ()) 2 tapesResizeFootprint fun _ s' =>
        s' .tab = tabSpace ∧ PortSplitRep (SplitTape.step wCell e .allocBit).1 s' := by
  obtain ⟨htab, ⟨hw, hb⟩⟩ := hrep
  have hbl_lt : (s .bits).frontier + 1 < 2 ^ w := by
    have hle : e.bitLen + 1 ≤ maxTotal := by
      dsimp only [SplitTape.State.totalBits] at htot
      omega
    have hfr : e.bitLen = (s .bits).frontier :=
      congrArg Cslib.WordRAM.AddressSpace.frontier hb.symm
    exact (hfr ▸ hle).trans_lt hfit
  obtain ⟨hsw, hsb⟩ := SplitTape.step_allocBit_tapes e hv
  refine ⟨trivial, StoreTriple.mono
    (grow_storeTriple .bits rfl hbl_lt (Or.inr rfl) (mem_tapesResize_bits .bits (Or.inr rfl)))
    le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ s' _ hs' => ?_⟩
  dsimp only [PortSplitRep]
  rw [hs', Function.update_of_ne (by decide : SwapPort.tab ≠ .bits),
    Function.update_of_ne (by decide : SwapPort.words ≠ .bits), Function.update_self]
  refine ⟨htab, hsw ▸ hw, ?_⟩
  rw [hsb, hb, Cslib.WordRAM.AddressSpace.push_zero_getD, e.bits_width,
    Function.update_eq_self_iff.mpr ((e.bounded .bits).zero_above le_rfl).symm]

/-- Full `Contract` for `portSplitOps` at cost at most `2` per operation whenever `wCell ≤ w` and
`Fits w maxTotal`. -/
theorem portSplitOps_contract {w wCell maxTotal : ℕ} {tabSpace : Cslib.WordRAM.AddressSpace}
    (hwc : wCell ≤ w) (hfit : Fits w maxTotal) :
    portSplitOps.Contract portSafe w wCell () maxTotal tapesResizeFootprint
      (fun _ _ => 2) (fun e s => s .tab = tabSpace ∧ PortSplitRep e s) := by
  have hrmw := portRmwContract_gen (wCell := wCell) (tabSpace := tabSpace) hwc
    (F := tapesResizeFootprint) (mem_tapesResize_bits .words (Or.inl rfl))
    (mem_tapesResize_bits .bits (Or.inr rfl))
  refine
    { rmwWord_ok := hrmw.rmwWord_ok
      rmwBit_ok := hrmw.rmwBit_ok
      allocWord_ok := fun _ _ hrep htot => portSplitOps_allocWord_ok hfit hrep htot
      releaseWord_ok := fun e s ⟨htab, ⟨hw, hb⟩⟩ hv => by
        refine ⟨trivial, StoreTriple.mono
          (shrink_storeTriple .words rfl (hw ▸ hv) (Or.inl rfl)
            (mem_tapesResize_bits .words (Or.inl rfl)))
          le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ s' _ hs' => ?_⟩
        dsimp only [PortSplitRep]
        rw [hs', Function.update_of_ne (by decide : SwapPort.tab ≠ .words),
          Function.update_self, Function.update_of_ne (by decide : SwapPort.bits ≠ .words)]
        exact ⟨htab, by
          rw [SplitTape.step_releaseWord_words e hv, hw,
            Cslib.WordRAM.AddressSpace.pop?_eq_some.mpr ⟨hv, rfl⟩, Option.getD_some,
            e.words_width], hb⟩
      allocBit_ok := fun _ _ hrep hv htot => portSplitOps_allocBit_ok hfit hrep hv htot
      releaseBit_ok := fun e s ⟨htab, ⟨hw, hb⟩⟩ hv => by
        refine ⟨trivial, StoreTriple.mono
          (shrink_storeTriple .bits rfl (hb ▸ hv) (Or.inr rfl)
            (mem_tapesResize_bits .bits (Or.inr rfl)))
          le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl fun _ s' _ hs' => ?_⟩
        dsimp only [PortSplitRep]
        rw [hs', Function.update_of_ne (by decide : SwapPort.tab ≠ .bits),
          Function.update_of_ne (by decide : SwapPort.words ≠ .bits), Function.update_self]
        exact ⟨htab, hw, by
          rw [SplitTape.step_releaseBit_bits e hv, hb,
            Cslib.WordRAM.AddressSpace.pop?_eq_some.mpr ⟨hv, rfl⟩, Option.getD_some,
            e.bits_width]⟩ }

private theorem cost_portRmwCell (t : SwapPort) (ht : (swapSig t).canWrite = true)
    (a : RmwOpArgs) (s : AddressSpaceStore SwapPort) :
    1 ≤ Store.cost (portRmwCell t ht ((), a)) s := by
  dsimp only [portRmwCell, Store.cost]
  rw [StateTransitionSpec.clientHistory_bind, StateTransitionSpec.totalCost_append]
  exact Nat.le_add_right 1 _

private theorem realizes_portRmwCell (t : SwapPort) (ht : (swapSig t).canWrite = true) :
    Store.Realizes swapSig .exact (portRmwCell t ht) WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  have hRead : Store.Realizes swapSig .exact (fun ((_, a) : Unit × RmwOpArgs) => Store.read t a.idx)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
    Store.Realizes.read (WordEncoding.encode (α := Unit × RmwOpArgs)) t ⟨0, by decide⟩
  have hBody : Store.Realizes swapSig .exact
      (fun (((_, a), old) : (Unit × RmwOpArgs) × ℕ) =>
        if a.mask = 0 then pure old
        else do
          let _ ← Store.write t ht a.idx (maskUpdate old a.mask a.val)
          pure old)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
    realize
    all_goals
      have hOld : Fits w d.2 :=
        (show WordEncoding.encode d ⟨3, by decide⟩ = d.2 from rfl) ▸ hwords ⟨3, by decide⟩
      have hMask : Fits w d.1.2.mask :=
        (show WordEncoding.encode d ⟨1, by decide⟩ = d.1.2.mask from rfl) ▸ hwords ⟨1, by decide⟩
      have hVal : Fits w d.1.2.val :=
        (show WordEncoding.encode d ⟨2, by decide⟩ = d.1.2.val from rfl) ▸ hwords ⟨2, by decide⟩
      first
      | exact Nat.xor_lt_two_pow hOld hVal
      | exact Nat.xor_lt_two_pow hOld (Nat.lt_of_le_of_lt Nat.and_le_right hMask)
  exact ((storeBind₀ hRead hBody).congr fun (_, a) => rfl).consequence_valid
    fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩

/-- Zero-work realization and positive loop-body cost for `portSplitOps`. -/
theorem portSplitOps_realized : portSplitOps.Realized portSafe :=
  { rmwWord := realizes_portRmwCell .words rfl
    rmwBit := realizes_portRmwCell .bits rfl
    allocWord := by
      dsimp only [portSplitOps]
      realize
    releaseWord := Store.Realizes.shrink (ι := SwapPort) (σ := swapSig)
      (WordEncoding.encode (α := Unit)) .words rfl
    allocBit := by
      dsimp only [portSplitOps]
      realize
    releaseBit := Store.Realizes.shrink (ι := SwapPort) (σ := swapSig)
      (WordEncoding.encode (α := Unit)) .bits rfl
    rmwBit_cost := fun _ (_, a) s _ => cost_portRmwCell .bits rfl a s
    allocWord_cost := fun _ _ _ _ => le_rfl
    releaseWord_cost := fun _ _ _ _ => le_rfl
    allocBit_cost := fun _ _ _ _ => le_rfl
    releaseBit_cost := fun _ _ _ _ => le_rfl }

/-! ## Standalone `rmwProg` and `resizeProg` -/

/-- Thirteen-word argument bundle for standalone `rmwProg`. -/
structure RmwArgs where
  /-- Combined seed and `logL` table descriptor. -/
  env : SwapEnv
  /-- Current logical bit length `M`. -/
  bitLen : ℕ
  /-- Logical slot index `idx ≤ M / wCell`. -/
  idx : ℕ
  /-- Bitmask selecting which bits of the slot to overwrite (`0` for a pure read). -/
  mask : ℕ
  /-- Replacement value for the masked bits. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful thirteen-word encoding of `RmwArgs`. -/
word_enc_structure encRmwArgs : RmwArgs where
  env : encSwapEnv, bitLen : wordWords, idx : wordWords, mask : wordWords, val : wordWords

instance : WordEncoding RmwArgs := ⟨13, encRmwArgs⟩

/-- Standalone three-port masked read-modify-write: query `readRmwPlanProg` on `.tab` and execute
the plan on `.words` and `.bits`. -/
def rmwProg (a : RmwArgs) : Store.Prog swapSig ℕ := do
  let pw ← readRmwPlanProg .tab ⟨a.env, a.bitLen, a.idx⟩
  execRmwPlanProg portSplitOps (⟨pw, a.mask, a.val⟩, ())

/-- Exact-basis precondition for `rmwProg`, discharged by `rmwProg_storeTriple`. -/
@[expose] def RmwPre (w : ℕ) (a : RmwArgs) (s : AddressSpaceStore SwapPort) : Prop :=
  ReadRmwPlanPre .tab w ⟨a.env, a.bitLen, a.idx⟩ s ∧
    ExecRmwPlanPre portSplitOps portSafe w
      (⟨(Store.spec swapSig 0).clientResult s (readRmwPlanProg .tab ⟨a.env, a.bitLen, a.idx⟩),
        a.mask, a.val⟩, ()) s

/-- Paired `RmwPre` and `StoreTriple` for standalone `rmwProg` at cost at most
`12 + 2 * rmwCount`, preserving `.tab` (and all of `s` when `a.mask = 0`). -/
theorem rmwProg_storeTriple {w totalBits : ℕ} {s : AddressSpaceStore SwapPort} {a : RmwArgs}
    {sd : Seed a.env.seed.wCell a.env.seed.maxScale} {ts : TailedSpace.State}
    (hw192 : 192 ≤ a.env.seed.wCell) (hw_eq : a.env.seed.w = w)
    (hv : a.env.Valid totalBits (s .tab).frontier)
    (htab_mem : ∀ addr < (s .tab).frontier, Fits w ((s .tab).mem addr))
    (hrep : SwapRep a.env sd (s .tab).mem)
    (hport : PortSplitRep (encode a.env.seed.wCell (by omega) sd ts) s)
    (hlen : a.bitLen = ts.bitLen)
    (hlo : 1 ≤ ts.bitLen / a.env.seed.wCell)
    (hhi : ts.bitLen / a.env.seed.wCell ≤ 2 ^ a.env.seed.maxScale)
    (hmax : a.bitLen / a.env.seed.wCell ≤ a.env.maxLen)
    (hidx : a.idx ≤ ts.bitLen / a.env.seed.wCell)
    (hval : Fits a.env.seed.wCell a.val) :
    RmwPre w a s ∧
      StoreTriple w s (rmwProg a) (12 + 2 * rmwCount a.env.seed.wCell sd a.bitLen a.idx)
        (StoreFootprint.only {.words, .bits}) fun r s' =>
        s' .tab = s .tab ∧
          (a.mask = 0 → s' = s) ∧
          r = ts.readSlot a.env.seed.wCell a.idx ∧
          PortSplitRep
            (encode a.env.seed.wCell (by omega) sd
              (ts.rmwSlot a.env.seed.wCell a.idx a.mask a.val)) s' := by
  obtain ⟨hpre_r, htr_r⟩ := readRmwPlanProg_storeTriple (σ := swapSig) .tab
    (a := ⟨a.env, a.bitLen, a.idx⟩) hw_eq hv htab_mem hrep hmax
  let e := encode a.env.seed.wCell (by omega) sd ts
  have hwc : a.env.seed.wCell ≤ w := hw_eq ▸ hv.1.wCell_le_w
  have hspec := execRmwPlan_spec (wCell := a.env.seed.wCell) hw192 sd ts hlo hhi hidx
    (m := a.mask) hval
  have hT : a.bitLen % a.env.seed.wCell < a.env.seed.wCell := Nat.mod_lt _ (by omega)
  have hbd_bits : (rmwPlan a.env.seed.wCell sd a.bitLen a.idx).bOff +
      (rmwPlan a.env.seed.wCell sd a.bitLen a.idx).bLen ≤
      bitLen a.env.seed.wCell sd a.bitLen ∧
      (rmwPlan a.env.seed.wCell sd a.bitLen a.idx).bLen ≤ a.env.seed.wCell := by
    dsimp only [rmwPlan, bitLen]
    split_ifs <;> refine ⟨?_, ?_⟩ <;> dsimp only <;> omega
  have hbit_lt : bitLen a.env.seed.wCell sd a.bitLen < 2 ^ w :=
    (Cslib.DataStructure.Succinct.RandomSwap.bitLen_lt (by omega) sd a.bitLen).trans_le
      ((Nat.mul_le_mul_left 2 hwc).trans (Nat.two_mul_lt_two_pow (by omega)).le)
  have hc := portSplitOps_rmwContract (w := w) (wCell := a.env.seed.wCell)
    (tabSpace := s .tab) hwc
  obtain ⟨hpre_e, htr_e⟩ := execRmwPlanProg_storeTriple (w := w) (wCell := a.env.seed.wCell)
    (a := ⟨PlanWords.ofRmwPlan (rmwPlan a.env.seed.wCell sd a.bitLen a.idx), a.mask, a.val⟩)
    (pl := rmwPlan a.env.seed.wCell sd a.bitLen a.idx) (ctx := ()) (by omega) rfl
    (hbd_bits.2.trans hwc) (hbd_bits.1.trans hbit_lt.le) hc ⟨rfl, hport⟩ (hlen ▸ hspec.1)
  have hcost := execRmwPlan_cost e (rmwPlan a.env.seed.wCell sd a.bitLen a.idx) a.mask a.val
  have htot2 : (SplitTape.spec a.env.seed.wCell).totalCost (fun _ _ => 2) e
      ((SplitTape.spec a.env.seed.wCell).clientHistory e
        (execRmwPlan (rmwPlan a.env.seed.wCell sd a.bitLen a.idx) a.mask a.val)) =
      2 * rmwCount a.env.seed.wCell sd a.bitLen a.idx := by
    rw [StateTransitionSpec.totalCost_const, Nat.mul_comm, hcost.2.2.1, hlen]
    rfl
  obtain ⟨_, _, _, hr_res, _⟩ := Store.storeTriple_iff.mp htr_r
  rw [Store.clientResult_width w] at hr_res
  refine ⟨⟨hpre_r, hr_res ▸ hpre_e⟩, StoreTriple.bind_eq_only (S₁ := ∅) (S := {.words, .bits})
    (Set.empty_subset _) htr_r (StoreTriple.mono (htot2 ▸ htr_e) le_rfl (fun _ => Set.Subset.rfl)
      Set.Subset.rfl fun r s' _ ⟨hr, htab', hp'⟩ => ⟨htab', fun hm0 => by
        have hp'' : PortSplitRep (encode a.env.seed.wCell (by omega) sd ts) s' := by
          rw [hlen] at hp'
          have hp0 := hspec.2.2 ▸ hp'
          rwa [hm0, TailedSpace.State.rmwSlot_zero] at hp0
        funext q
        cases q with
        | tab => exact htab'
        | words => exact hp''.1.trans hport.1.symm
        | bits => exact hp''.2.trans hport.2.symm,
        by
          rw [hr, hlen]
          exact hspec.2.1,
        by
          rw [hlen] at hp'
          exact hspec.2.2 ▸ hp'⟩) le_rfl⟩

/-- `rmwProg` never raises any port's peak frontier. -/
theorem peak_rmwProg (a : RmwArgs) (s : AddressSpaceStore SwapPort) (q : SwapPort) :
    Store.peak (rmwProg a) s q = (s q).frontier := by
  dsimp only [rmwProg]
  rw [← PFunctor.FreeM.bind_eq_bind, Store.peak_bind, peak_readRmwPlanProg,
    ← Store.clientState_width 0, clientState_readRmwPlanProg]
  have hpk := execRmwPlanProg_peak_le portSplitOps
    ⟨(Store.spec swapSig 0).clientResult s (readRmwPlanProg .tab ⟨a.env, a.bitLen, a.idx⟩),
      a.mask, a.val⟩ () s q
    (fun t x => ⟨(peak_portRmwCell .words rfl x.2 t q).le,
      clientState_frontier_portRmwCell .words rfl x.2 t q⟩)
    (fun t x => ⟨(peak_portRmwCell .bits rfl x.2 t q).le,
      clientState_frontier_portRmwCell .bits rfl x.2 t q⟩)
  exact Nat.le_antisymm (max_le le_rfl hpk) (Nat.le_max_left _ _)

/-- Zero-work exact-basis realization of standalone `rmwProg`. -/
theorem realizes_rmw :
    Store.Realizes swapSig .exact rmwProg WordEncoding.encode WordEncoding.encode
      RmwPre (fun _ _ => 0) := by
  let wPlanIn : Wire (fun a : RmwArgs => (⟨a.env, a.bitLen, a.idx⟩ : RmwPlanArgs)) :=
    { ix := Fin.castAdd 2, encode_eq := fun _ i => by
        fin_cases i <;> rfl }
  let wExecIn : Wire (fun x : RmwArgs × PlanWords =>
      ((⟨x.2, x.1.mask, x.1.val⟩ : ExecPlanArgs), ())) :=
    { ix := fun i =>
        match i.val with
        | 0 => ⟨13, by decide⟩ | 1 => ⟨14, by decide⟩ | 2 => ⟨15, by decide⟩
        | 3 => ⟨16, by decide⟩ | 4 => ⟨17, by decide⟩ | 5 => ⟨11, by decide⟩
        | _ => ⟨12, by decide⟩
      encode_eq := fun _ i => by
        fin_cases i <;> rfl }
  have hexec := realizes_execRmwPlan portSplitOps_realized.rmwWord portSplitOps_realized.rmwBit
    portSplitOps_realized.rmwBit_cost
  refine ((storeBind₀ (storeWire wPlanIn (realizes_readRmwPlan (σ := swapSig) .tab))
    (storeWire wExecIn hexec)).congr fun a => rfl).consequence_valid ?_
  rintro w a s _ _ _ ⟨h1, h2⟩
  rw [clientState_readRmwPlanProg]
  exact ⟨h1, h2⟩

/-- Standalone three-port single-step resize: query `readSwapInfoProg` for `oldLen` and `newLen` on
`.tab`, then execute `resizeFromInfoProg` on `.words` and `.bits`. -/
def resizeProg (a : ResizeArgs) : Store.Prog swapSig Unit := do
  let info0 ← readSwapInfoProg .tab (a.env, a.oldLen)
  let info1 ← readSwapInfoProg .tab (a.env, a.newLen)
  resizeFromInfoProg portSplitOps (⟨a.env.seed.wCell, a.oldLen, a.newLen, info0, info1⟩, ())

/-- Exact-basis precondition for `resizeProg`, discharged by `resizeProg_storeTriple`. -/
@[expose] def ResizePre (w : ℕ) (a : ResizeArgs) (s : AddressSpaceStore SwapPort) : Prop :=
  ReadSwapInfoPre .tab w (a.env, a.oldLen) s ∧
    ReadSwapInfoPre .tab w (a.env, a.newLen) s ∧
    ResizeFromInfoPre portSplitOps portSafe w
      (⟨a.env.seed.wCell, a.oldLen, a.newLen,
        (Store.spec swapSig 0).clientResult s (readSwapInfoProg .tab (a.env, a.oldLen)),
        (Store.spec swapSig 0).clientResult s (readSwapInfoProg .tab (a.env, a.newLen))⟩, ()) s

/-- Paired `ResizePre` and `StoreTriple` for standalone `resizeProg` at cost at most
`24 + 2 * resizeOps`, preserving `.tab`. -/
theorem resizeProg_storeTriple {w totalBits : ℕ} {s : AddressSpaceStore SwapPort}
    {a : ResizeArgs} {sd : Seed a.env.seed.wCell a.env.seed.maxScale} {ts : TailedSpace.State}
    (hw192 : 192 ≤ a.env.seed.wCell) (hw_eq : a.env.seed.w = w)
    (hv : a.env.Valid totalBits (s .tab).frontier)
    (htab_mem : ∀ addr < (s .tab).frontier, Fits w ((s .tab).mem addr))
    (hrep : SwapRep a.env sd (s .tab).mem)
    (hport : PortSplitRep (encode a.env.seed.wCell (by omega) sd ts) s)
    (hold : a.oldLen = ts.bitLen)
    (hvl : ValidLen a.env.seed.wCell a.env.seed.maxScale ts.bitLen)
    (hvl' : ValidLen a.env.seed.wCell a.env.seed.maxScale a.newLen)
    (hstep : ResizeStep a.env.seed.wCell ts.bitLen a.newLen)
    (hmax₀ : a.oldLen / a.env.seed.wCell ≤ a.env.maxLen)
    (hmax₁ : a.newLen / a.env.seed.wCell ≤ a.env.maxLen)
    (hfit₀ : Fits w a.oldLen) (hfit₁ : Fits w a.newLen) :
    ResizePre w a s ∧
      StoreTriple w s (resizeProg a)
        (24 + 2 * resizeOps a.env.seed.wCell sd a.oldLen a.newLen)
        tapesResizeFootprint fun _ s' =>
        s' .tab = s .tab ∧
          PortSplitRep (encode a.env.seed.wCell (by omega) sd (ts.resize a.newLen)) s' := by
  obtain ⟨hpre₀, htr₀⟩ := readSwapInfoProg_storeTriple (σ := swapSig) .tab (M := a.oldLen)
    hw_eq hv htab_mem hrep hmax₀
  obtain ⟨hpre₁, htr₁⟩ := readSwapInfoProg_storeTriple (σ := swapSig) .tab (M := a.newLen)
    hw_eq hv htab_mem hrep hmax₁
  let e := encode a.env.seed.wCell (by omega) sd ts
  have hwc : a.env.seed.wCell ≤ w := hw_eq ▸ hv.1.wCell_le_w
  have hspec := resizeClient_spec (wCell := a.env.seed.wCell) hw192 sd ts hvl hvl' hstep
  have hc := portSplitOps_contract (w := w) (wCell := a.env.seed.wCell)
    (maxTotal := max a.oldLen a.newLen) (tabSpace := s .tab) hwc (max_lt hfit₀ hfit₁)
  obtain ⟨hpre_e, htr_e⟩ := resizeFromInfoProg_storeTriple (w := w)
    (a := ⟨a.env.seed.wCell, a.oldLen, a.newLen,
      SwapInfo.ofSeed a.env.seed.wCell sd a.oldLen,
      SwapInfo.ofSeed a.env.seed.wCell sd a.newLen⟩)
    (sd := sd) (ctx := ()) (maxTotal := max a.oldLen a.newLen)
    (show 2 ≤ a.env.seed.wCell from by omega) hwc rfl rfl hc
    ⟨rfl, hport⟩ (hold ▸ hspec.1) (hold ▸ hspec.2.2)
  have hcost := resizeClient_cost e sd a.oldLen a.newLen
  have htot2 : (SplitTape.spec a.env.seed.wCell).totalCost (fun _ _ => 2) e
      ((SplitTape.spec a.env.seed.wCell).clientHistory e
        (resizeClient a.env.seed.wCell sd a.oldLen a.newLen)) =
      2 * resizeOps a.env.seed.wCell sd a.oldLen a.newLen := by
    rw [StateTransitionSpec.totalCost_const, Nat.mul_comm, hcost.2]
  obtain ⟨_, _, _, hr₀, _⟩ := Store.storeTriple_iff.mp htr₀
  obtain ⟨_, _, _, hr₁, _⟩ := Store.storeTriple_iff.mp htr₁
  rw [Store.clientResult_width w] at hr₀ hr₁
  refine ⟨⟨hpre₀, hpre₁, hr₀ ▸ hr₁ ▸ hpre_e⟩, StoreTriple.bind htr₀
    (fun i₀ s₁ ⟨hi₀, hs₁⟩ => by
      subst i₀ hs₁
      refine StoreTriple.bind htr₁ (fun i₁ s₂ ⟨hi₁, hs₂⟩ => by
        subst i₁ hs₂
        exact StoreTriple.mono (htot2 ▸ htr_e) le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
          fun _ s' _ ⟨htab', hp'⟩ => ⟨htab', by
            rw [hold, hspec.2.1] at hp'
            exact hp'⟩)
        (fun _ _ h => False.elim h) (Set.empty_subset _) (fun _ => Set.Subset.rfl)
        Set.Subset.rfl le_rfl)
    (fun _ _ h => False.elim h) (Set.empty_subset _) (fun _ => Set.Subset.rfl) Set.Subset.rfl
    (by omega)⟩

/-- Per-port `SplitOps.PeakBound` for `portSplitOps` on `.words` and `.bits`. -/
theorem portSplitOps_peakBound {wCell maxTotal maxWords maxBits : ℕ}
    {tabSpace : Cslib.WordRAM.AddressSpace} {q : SwapPort} (hq : q = .words ∨ q = .bits) :
    let bound := if q = .words then maxWords else maxBits
    portSplitOps.PeakBound wCell () maxTotal maxWords maxBits
      (fun (e : SplitTape.State wCell) s => s .tab = tabSpace ∧ PortSplitRep e s) q bound := by
  intro bound
  have hfr : ∀ (e : SplitTape.State wCell) s, (s .tab = tabSpace ∧ PortSplitRep e s) →
      e.wordLen ≤ maxWords → e.bitLen ≤ maxBits → (s q).frontier ≤ bound := by
    intro e s ⟨_, ⟨hw, hb⟩⟩ hwl hbl
    rcases hq with rfl | rfl
    · simpa only [bound, ↓reduceIte, hw] using hwl
    · simpa only [bound, show (SwapPort.bits = .words) ↔ False by decide, ↓reduceIte, hb] using
        hbl
  have hshr : ∀ (t : SwapPort) (ht : (swapSig t).canShrink = true) s,
      Store.peak (Store.shrink (σ := swapSig) t ht) s q ≤ (s q).frontier := fun t ht s => by
    have h := Store.peak_shrinkBy (σ := swapSig) t ht 1 s q
    dsimp only [Store.shrinkBy] at h
    rw [Store.peak_bind] at h
    exact (Nat.le_max_left _ _).trans_eq h
  refine
    { frontier_le := hfr
      rmwWord_le := fun e s i m v hr hwl hbl _ =>
        (peak_portRmwCell .words rfl ⟨i, m, v⟩ s q).trans_le (hfr e s hr hwl hbl)
      rmwBit_le := fun e s p m v hr hwl hbl _ =>
        (peak_portRmwCell .bits rfl ⟨p, m, v⟩ s q).trans_le (hfr e s hr hwl hbl)
      allocWord_le := fun e s ⟨_, ⟨hw, hb⟩⟩ _ hwl hbl => by
        have hpk : Store.peak (portSplitOps.allocWord ()) s q =
            if q = .words then (s .words).frontier + 1 else (s q).frontier :=
          Store.peak_growBy (σ := swapSig) .words rfl 1 s q
        rw [hpk]
        rcases hq with rfl | rfl
        · simpa only [bound, ↓reduceIte, hw] using hwl
        · simpa only [bound, show (SwapPort.bits = .words) ↔ False by decide, ↓reduceIte, hb]
            using hbl
      releaseWord_le := fun e s hr hwl hbl _ => (hshr .words rfl s).trans (hfr e s hr hwl hbl)
      allocBit_le := fun e s ⟨_, ⟨hw, hb⟩⟩ _ _ hwl hbl => by
        have hpk : Store.peak (portSplitOps.allocBit ()) s q =
            if q = .bits then (s .bits).frontier + 1 else (s q).frontier :=
          Store.peak_growBy (σ := swapSig) .bits rfl 1 s q
        rw [hpk]
        rcases hq with rfl | rfl
        · simpa only [bound, show (SwapPort.words = .bits) ↔ False by decide, ↓reduceIte, hw]
            using hwl
        · simpa only [bound, show (SwapPort.bits = .words) ↔ False by decide, ↓reduceIte, hb]
            using hbl
      releaseBit_le := fun e s hr hwl hbl _ => (hshr .bits rfl s).trans (hfr e s hr hwl hbl) }

/-- Per-port peak-frontier bounds for standalone `resizeProg`: `.tab` is unchanged, and each tape
never exceeds the maximum of its initial and target lengths. -/
theorem resizeProg_peak_le {w totalBits : ℕ} {s : AddressSpaceStore SwapPort}
    {a : ResizeArgs} {sd : Seed a.env.seed.wCell a.env.seed.maxScale} {ts : TailedSpace.State}
    (hw192 : 192 ≤ a.env.seed.wCell) (hw_eq : a.env.seed.w = w)
    (hv : a.env.Valid totalBits (s .tab).frontier)
    (htab_mem : ∀ addr < (s .tab).frontier, Fits w ((s .tab).mem addr))
    (hrep : SwapRep a.env sd (s .tab).mem)
    (hport : PortSplitRep (encode a.env.seed.wCell (by omega) sd ts) s)
    (hold : a.oldLen = ts.bitLen)
    (hvl : ValidLen a.env.seed.wCell a.env.seed.maxScale ts.bitLen)
    (hvl' : ValidLen a.env.seed.wCell a.env.seed.maxScale a.newLen)
    (hstep : ResizeStep a.env.seed.wCell ts.bitLen a.newLen)
    (hmax₀ : a.oldLen / a.env.seed.wCell ≤ a.env.maxLen)
    (hmax₁ : a.newLen / a.env.seed.wCell ≤ a.env.maxLen) :
    Store.peak (resizeProg a) s .tab = (s .tab).frontier ∧
      Store.peak (resizeProg a) s .words ≤
        max (s .words).frontier (wordLen a.env.seed.wCell sd a.newLen) ∧
      Store.peak (resizeProg a) s .bits ≤
        max (s .bits).frontier (bitLen a.env.seed.wCell sd a.newLen) := by
  have htab : Store.peak (resizeProg a) s .tab = (s .tab).frontier :=
    Store.peak_eq_of_not_canGrow (resizeProg a) s (t := .tab) rfl
  obtain ⟨_, _, _, hr₀, hs₀⟩ := Store.storeTriple_iff.mp
    (readSwapInfoProg_storeTriple (σ := swapSig) .tab (M := a.oldLen)
      hw_eq hv htab_mem hrep hmax₀).2
  obtain ⟨_, _, _, hr₁, hs₁⟩ := Store.storeTriple_iff.mp
    (readSwapInfoProg_storeTriple (σ := swapSig) .tab (M := a.newLen)
      hw_eq hv htab_mem hrep hmax₁).2
  let e := encode a.env.seed.wCell (by omega) sd ts
  let w' := a.env.seed.wCell + max a.oldLen a.newLen + 1
  have hfit' : Fits w' (max a.oldLen a.newLen) :=
    Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have hspec := resizeClient_spec (wCell := a.env.seed.wCell) hw192 sd ts hvl hvl' hstep
  have hc := portSplitOps_contract (w := w') (wCell := a.env.seed.wCell)
    (maxTotal := max a.oldLen a.newLen) (tabSpace := s .tab) (by omega) hfit'
  have hpk_tape : ∀ q : SwapPort, q = .words ∨ q = .bits →
      Store.peak (resizeProg a) s q ≤
        if q = .words then max (s .words).frontier (wordLen a.env.seed.wCell sd a.newLen)
        else max (s .bits).frontier (bitLen a.env.seed.wCell sd a.newLen) := by
    intro q hq
    dsimp only [resizeProg]
    rw [← PFunctor.FreeM.bind_eq_bind, Store.peak_bind, peak_readSwapInfoProg,
      ← Store.clientState_width w, ← Store.clientResult_width w, hs₀, hr₀,
      Store.peak_bind, peak_readSwapInfoProg,
      ← Store.clientState_width w, ← Store.clientResult_width w, hs₁, hr₁]
    have hpb := portSplitOps_peakBound (wCell := a.env.seed.wCell)
      (maxTotal := max a.oldLen a.newLen)
      (maxWords := max e.wordLen ((SplitTape.spec a.env.seed.wCell).clientState e
        (resizeClient a.env.seed.wCell sd a.oldLen a.newLen)).wordLen)
      (maxBits := max e.bitLen ((SplitTape.spec a.env.seed.wCell).clientState e
        (resizeClient a.env.seed.wCell sd a.oldLen a.newLen)).bitLen)
      hq (tabSpace := s .tab)
    have hrf := resizeFromInfoProg_peak_le (w := w') (a := ⟨a.env.seed.wCell, a.oldLen, a.newLen,
      SwapInfo.ofSeed a.env.seed.wCell sd a.oldLen,
      SwapInfo.ofSeed a.env.seed.wCell sd a.newLen⟩) (sd := sd) (ctx := ())
      (maxTotal := max a.oldLen a.newLen) rfl rfl hc hpb ⟨rfl, hport⟩
      (hold ▸ hspec.1) (hold ▸ hspec.2.2)
    have hew : ((SplitTape.spec a.env.seed.wCell).clientState e
        (resizeClient a.env.seed.wCell sd a.oldLen a.newLen)).wordLen =
        wordLen a.env.seed.wCell sd a.newLen := by
      rw [hold, hspec.2.1]
      rfl
    have heb : ((SplitTape.spec a.env.seed.wCell).clientState e
        (resizeClient a.env.seed.wCell sd a.oldLen a.newLen)).bitLen =
        bitLen a.env.seed.wCell sd a.newLen := by
      rw [hold, hspec.2.1]
      rfl
    rcases hq with rfl | rfl
    · simp only [↓reduceIte, hew, hport.1] at hrf ⊢
      exact max_le (Nat.le_max_left _ _) (max_le (Nat.le_max_left _ _) hrf)
    · simp only [show (SwapPort.bits = .words) ↔ False by decide, ↓reduceIte, heb,
        hport.2] at hrf ⊢
      exact max_le (Nat.le_max_left _ _) (max_le (Nat.le_max_left _ _) hrf)
  exact ⟨htab, hpk_tape .words (Or.inl rfl), hpk_tape .bits (Or.inr rfl)⟩

/-- Zero-work exact-basis realization of standalone `resizeProg`. -/
theorem realizes_resize :
    Store.Realizes swapSig .exact resizeProg WordEncoding.encode WordEncoding.encode
      ResizePre (fun _ _ => 0) := by
  let wInfo0 : Wire (fun a : ResizeArgs => (a.env, a.oldLen)) :=
    { ix := Fin.castAdd 1, encode_eq := fun _ i => by
        fin_cases i <;> rfl }
  let wInfo1 : Wire (fun x : ResizeArgs × SwapInfo => (x.1.env, x.1.newLen)) :=
    { ix := fun i =>
        match i.val with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
        | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩
        | 6 => ⟨6, by decide⟩ | 7 => ⟨7, by decide⟩ | 8 => ⟨8, by decide⟩
        | _ => ⟨10, by decide⟩
      encode_eq := fun _ i => by
        fin_cases i <;> rfl }
  let wResIn : Wire (fun x : (ResizeArgs × SwapInfo) × SwapInfo =>
      ((⟨x.1.1.env.seed.wCell, x.1.1.oldLen, x.1.1.newLen, x.1.2, x.2⟩ : ResizeInfoArgs), ())) :=
    { ix := fun i =>
        match i.val with
        | 0 => ⟨2, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
        | 3 => ⟨11, by decide⟩ | 4 => ⟨12, by decide⟩ | 5 => ⟨13, by decide⟩
        | 6 => ⟨14, by decide⟩ | 7 => ⟨15, by decide⟩ | 8 => ⟨16, by decide⟩
        | 9 => ⟨17, by decide⟩ | 10 => ⟨18, by decide⟩ | 11 => ⟨19, by decide⟩
        | 12 => ⟨20, by decide⟩ | 13 => ⟨21, by decide⟩ | _ => ⟨22, by decide⟩
      encode_eq := fun _ i => by
        fin_cases i <;> rfl }
  have hr₀ := storeWire wInfo0 (realizes_readSwapInfo (σ := swapSig) .tab)
  have hr₁ := storeWire wInfo1 (realizes_readSwapInfo (σ := swapSig) .tab)
  have hr_res := storeWire wResIn (realizes_resizeFromInfo portSplitOps_realized)
  refine ((storeBind₀ hr₀ (storeBind₀ hr₁ hr_res)).congr fun a => rfl).consequence_valid ?_
  rintro w a s _ _ _ ⟨h₀, h₁, h₂⟩
  rw [clientState_readSwapInfoProg, clientState_readSwapInfoProg]
  exact ⟨h₀, h₁, h₂⟩

/-- Non-vacuity witness instantiating `portSplitOps` (`Contract`, `Realized`, `PeakBound`),
`rmwProg` (`StoreTriple`, `peak_rmwProg`, `realizes_rmw`), and `resizeProg` (`StoreTriple`,
`resizeProg_peak_le`, `realizes_resize`) at `w = wCell = 192, K = 1, Lm = 2`. -/
private example :
    let sd : Seed 192 1 :=
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩, fun _ => ⟨0, Nat.two_pow_pos _⟩,
        fun _ => ⟨0, Nat.two_pow_pos _⟩⟩
    let env := SwapEnv.mkCanonical 192 0 192 1 2 0
    let mem := writeBitsAt 0 26 1 192 (fun _ => 0) 1
    let tabSpace : Cslib.WordRAM.AddressSpace := ⟨192, 3, mem⟩
    let ts := TailedSpace.State.empty.resize 384
    let e := encode 192 (by omega) sd ts
    let s0 : AddressSpaceStore SwapPort := fun
      | .tab => tabSpace
      | .words => e.store .words
      | .bits => e.store .bits
    let aRmw : RmwArgs := ⟨env, 384, 1, 1, 1⟩
    let aRes : ResizeArgs := ⟨env, 384, 385⟩
    portSplitOps.Contract portSafe 192 192 () 385 tapesResizeFootprint (fun _ _ => 2)
        (fun e' s => s .tab = tabSpace ∧ PortSplitRep e' s) ∧
      portSplitOps.Realized portSafe ∧
      portSplitOps.PeakBound 192 () 385 2 1
        (fun e' s => s .tab = tabSpace ∧ PortSplitRep e' s) .words 2 ∧
      RmwPre 192 aRmw s0 ∧
      StoreTriple 192 s0 (rmwProg aRmw) (12 + 2 * rmwCount 192 sd 384 1)
        (StoreFootprint.only {.words, .bits}) (fun r s' =>
          s' .tab = s0 .tab ∧ (aRmw.mask = 0 → s' = s0) ∧ r = ts.readSlot 192 1 ∧
            PortSplitRep (encode 192 (by omega) sd (ts.rmwSlot 192 1 1 1)) s') ∧
      Store.peak (rmwProg aRmw) s0 .words = (s0 .words).frontier ∧
      (∃ n C emit, Store.Realizes.Spec swapSig .exact rmwProg WordEncoding.encode
        WordEncoding.encode RmwPre (fun _ _ => 0) n C emit) ∧
      ResizePre 192 aRes s0 ∧
      StoreTriple 192 s0 (resizeProg aRes) (24 + 2 * resizeOps 192 sd 384 385)
        tapesResizeFootprint (fun _ s' =>
          s' .tab = s0 .tab ∧
            PortSplitRep (encode 192 (by omega) sd (ts.resize 385)) s') ∧
      Store.peak (resizeProg aRes) s0 .words ≤
        max (s0 .words).frontier (wordLen 192 sd 385) ∧
      ∃ n C emit, Store.Realizes.Spec swapSig .exact resizeProg WordEncoding.encode
        WordEncoding.encode ResizePre (fun _ _ => 0) n C emit := by
  intro sd env mem tabSpace ts e s0 aRmw aRes
  have hh : hdrBitsOf 192 = 8 := by decide
  have hl : logBitsOf 2 = 1 := by decide
  have hpow9 : (2 : ℕ) ^ 9 ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) (by decide)
  have hv : env.Valid 27 (s0 .tab).frontier := by
    have hpW : packedWords 27 1 192 = 3 := by decide
    refine SwapEnv.mkCanonical_valid (by decide) le_rfl (by decide)
      (by decide : 0 + totalBitsOf 192 1 2 ≤ 27)
      (Nat.lt_of_lt_of_le (by decide : 27 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by decide)))
      (by rw [hpW]) (by
        rw [hpW]
        exact Nat.le_trans (by decide : 3 ≤ 2 ^ 9) hpow9)
  have htab_mem : ∀ addr < (s0 .tab).frontier, Fits 192 ((s0 .tab).mem addr) := fun addr _ => by
    dsimp only [s0, tabSpace, mem, Fits]
    exact writeBitsAt_lt_two_pow (base := 0) (bitPos := 26) (k := 1) (w := 192)
      (by decide) (fun _ => Nat.two_pow_pos _) 1 addr
  have hdisj : ∀ off k, off + k ≤ 26 → readBitsAt 0 off k 192 mem = 0 := fun off k hk =>
    (readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr hk) (fun _ => 0) 1).trans
      (readBitSlice_zero rfl rfl)
  have hrep : SwapRep env sd (s0 .tab).mem := by
    refine ⟨⟨hdisj _ _ (by decide), hdisj _ _ (by decide),
        fun i => hdisj _ _ (by
          have := i.isLt
          dsimp only [env, SwapEnv.mkCanonical, SeedEnv.mkCanonical, SeedEnv.threshOff,
            SeedEnv.scaleBits] at *
          omega),
        fun i => hdisj _ _ (by
          have := i.isLt
          dsimp only [env, SwapEnv.mkCanonical, SeedEnv.mkCanonical, SeedEnv.slotOff,
            SeedEnv.scaleBits] at *
          omega)⟩,
      fun L hL => ?_⟩
    dsimp only [env, SwapEnv.mkCanonical, SeedEnv.mkCanonical, SwapEnv.logEnv,
      LogEnv.mkCanonical, LogEnv.entryOff] at hL ⊢
    rcases (by omega : L = 0 ∨ L = 1 ∨ L = 2) with rfl | rfl | rfl
    · exact (hdisj _ _ (by decide)).trans (by decide)
    · exact (hdisj _ _ (by decide)).trans (by decide)
    · rw [show (0 + seedBitsOf 192 1 + 2 * logBitsOf 2 : ℕ) = 26 by decide, hl]
      exact (readBitsAt_writeBitsAt_self 0 26 1 192 (fun _ => 0) (by decide)).trans (by decide)
  have hvl₁ : ValidLen aRes.env.seed.wCell aRes.env.seed.maxScale ts.bitLen :=
    ⟨by decide, by decide, fun _ => (by decide : 384 % 192 ≤ 15 * (384 / 192))⟩
  have hvl₂ : ValidLen aRes.env.seed.wCell aRes.env.seed.maxScale aRes.newLen :=
    ⟨by decide, by decide, fun _ => (by decide : 385 % 192 ≤ 15 * (385 / 192))⟩
  have hc := portSplitOps_contract (w := 192) (wCell := 192) (maxTotal := 385)
    (tabSpace := tabSpace) le_rfl (Nat.lt_of_lt_of_le (by decide : 385 < 2 ^ 9) hpow9)
  have hrmw := rmwProg_storeTriple (w := 192) (s := s0) (a := aRmw) (sd := sd) (ts := ts)
    le_rfl rfl hv htab_mem hrep ⟨rfl, rfl⟩ rfl (by decide) (by decide) (by decide) (by decide)
    (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 9) hpow9)
  have hres := resizeProg_storeTriple (w := 192) (s := s0) (a := aRes) (sd := sd) (ts := ts)
    le_rfl rfl hv htab_mem hrep ⟨rfl, rfl⟩ rfl hvl₁ hvl₂ (Or.inl rfl) (by decide) (by decide)
    (Nat.lt_of_lt_of_le (by decide : 384 < 2 ^ 9) hpow9)
    (Nat.lt_of_lt_of_le (by decide : 385 < 2 ^ 9) hpow9)
  have hpk := resizeProg_peak_le (w := 192) (s := s0) (a := aRes) (sd := sd) (ts := ts)
    le_rfl rfl hv htab_mem hrep ⟨rfl, rfl⟩ rfl hvl₁ hvl₂
    (Or.inl rfl) (by decide) (by decide)
  obtain ⟨n₁, C₁, e₁, hs₁⟩ := realizes_rmw
  obtain ⟨n₂, C₂, e₂, hs₂⟩ := realizes_resize
  exact ⟨hc, portSplitOps_realized, portSplitOps_peakBound (Or.inl rfl), hrmw.1, hrmw.2,
    peak_rmwProg aRmw s0 .words, ⟨n₁, C₁, e₁, hs₁⟩, hres.1, hres.2, hpk.2.1, n₂, C₂, e₂, hs₂⟩

end Cslib.DataStructure.Succinct.WordRAM.RandomSwap

end
