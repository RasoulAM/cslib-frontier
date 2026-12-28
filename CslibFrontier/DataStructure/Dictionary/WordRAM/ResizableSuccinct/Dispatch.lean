/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.ExecCtx
public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.RealizeStore
import CslibFrontier.Tactic.WramOmega

/-!
# In-Epoch Operational Dispatcher on a Single Resizable Address Space

This module formalizes the in-epoch operational dispatcher of the resizable succinct dynamic
dictionary on `AddressSpace.singleResizableSig` (`SCode rEpoch`, `SingleExec`). It expresses the
unified per-operation dispatcher as a single-port `Store.Prog` combining the
`RealizesBounded .exact` (`¬ReadsWidth`) subroutines from `Accessors.lean`, `SlotOps.lean`,
`BucketOps.lean`, and `RuntimeReducedKWise.lean` with `Store.growBy` and `Store.shrinkBy`, and
compiles it to a parameter-free `SCode rEpoch` program via `realize`:

1. **Parameter-Free Native Dispatcher (`inEpochOpCode`)**:
   Reads `n` from `base + 6`, returns `none` when `n = 0`, and otherwise loads `HashParams` and
   `CompParams` from `[base + 8, base + 63)`, extracts the key quotient, evaluates `h_q`, and
   branches on `rTag`:
   * `0` (query): runs `compQueryWithHashGenProg`;
   * `1` (insert): searches `(b, m)` via `compInsertSearchWithHashGenProg`, overwrites the existing
     slot in place via `compWritePhysValGenProg` on a hit, and on a miss grows the item stream by
     `Δ ≤ 2` zeroed words via `Store.growBy`, appends the new slot via
     `compInsertAppendNewGenProg`, and increments `n` at `base + 6`;
   * `2` (delete): runs two-phase deletion (`compDeletePrepWithHashGenProg`, second hash evaluation
     on `q_last`, and `compDeleteFinishWithHashGenProg`), shrinking the item stream by `Δ ≤ 2` words
     via `Store.shrinkBy` and decrementing `n` at `base + 6` when `found = 1`.
2. **Operational Invariant, `1 · OPT` Peak Space, and Expected Amortized $O(1)$ Cost**:
   * `inEpochOpCode_active_exec` and `inEpochOpCode_exec`: preserve `CompactedSplitRep` (with the
     same latent seed `θ`) and `CompactedRep` across every `InEpochValid` operation;
   * `inEpochOpCode_peakFrontierLe`: bounds the hardware word frontier at every intermediate step
     by `base + Dynamic.succinctWords 1355 441 U V w (max n n')` (`1 · OPT`, never `2 · OPT`);
   * `inEpochOpCode_codeExecDist` and `inEpochOpCode_expected_amortized`: lift execution to
     `CodeExecDist` and prove a parameter-free $O(1)$ expected amortized instruction bound
     `inEpochCharge` under a uniform `QuotHashSeed U N`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.rEpoch`, `eReg`, `rBase`, `rTag`,
  `rArgU`, `rArgV`, `rOutTag`, `rOutVal`, `inEpochFactor` (with interface lemmas `le_rEpoch`,
  `eReg_inj`, `val_eReg`, `eReg_ne`, `one_le_inEpochFactor`, `factor_wItemWords_le`):
  parameter-free register budget, ABI registers, and exchange factor.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.encode`, `argMatch`,
  `decodeOutputWords`, `decode` (with interface lemma `argMatch_encode`): ABI register and
  strict two-word output conventions for `Dynamic.Op U`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.inEpochPotential`,
  `inEpochBaseCharge`, `inEpochCharge`: potential and parameter-free $O(1)$ charge definitions.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.inEpochOpCode`: unified parameter-free
  `SCode rEpoch` operational dispatcher.

## Main results

* `not_readsWidth_inEpochOpCode`: `inEpochOpCode` does not inspect the ambient word width `w`.
* `inEpochOpCode_active_exec`, `inEpochOpCode_exec`: deterministic `SingleExec`
  preserving `CompactedSplitRep` / `CompactedRep` with `O(1 + probeExcess)` potential-amortized
  step bound.
* `inEpochOpCode_codeExecDist`, `inEpochOpCode_peakFrontierLe`: non-vacuous distributional
  execution and stepwise `1 · OPT` `PeakFrontierLe` certificates.
* `inEpochOpCode_expected_amortized`: uniform-seed $O(1)$ expected amortized instruction bound.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4 and 6][BenderFarachColtonKuszmaulKuszmaul2024]
* [W. Kuszmaul, J. Liang, and R. Zhou, *Succinct Dynamic Rank/Select*, SODA 2026,
  Section 5.1][KuszmaulLiangZhou2026]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecDist PeakFrontierLe singleResizableSig write?_eq_some)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
open Cslib.Probability
open scoped BigOperators ENNReal

attribute [local irreducible] searchBucketProg
attribute [local wram_arith] offScratch

/-! ## Section 1: Single-Port `Store.Prog` Helpers and Block Loaders -/

private abbrev SStore := AddressSpaceStore Unit
private abbrev SProg (α : Type) := Store.Prog singleResizableSig α
private abbrev sMem (s : SStore) : Memory.State := ⟨(s ()).mem, (s ()).frontier⟩
private abbrev sRes {α : Type} (s : SStore) (p : SProg α) : α :=
  (Store.spec singleResizableSig 0).clientResult s p
private abbrev sNext {α : Type} (s : SStore) (p : SProg α) : SStore :=
  (Store.spec singleResizableSig 0).clientState s p
private abbrev sUpd (s : SStore) (fr : ℕ) (mem : ℕ → ℕ) : SStore :=
  Function.update s () ⟨(s ()).width, fr, mem⟩
private abbrev OnPortOk {α : Type} (w : ℕ) (s : SStore) (p : Memory.Prog α) (pre : Prop) : Prop :=
  (s ()).width = w ∧ Fits w (s ()).frontier ∧ pre ∧
    ((Memory.spec 0).clientState (sMem s) p).frontier ≤ (s ()).frontier

private structure StoreOk (w : ℕ) (s : SStore) : Prop where
  bdd : (s ()).Bounded
  width_eq : (s ()).width = w
  frontier_fits : Fits w (s ()).frontier

private theorem StoreOk.wf {w : ℕ} {s : SStore} (h : StoreOk w s) :
    Memory.WellFormed w (sMem s) :=
  ⟨h.frontier_fits, fun a => h.width_eq ▸ h.bdd.mem_fits a⟩

private theorem StoreOk.zeroAbove {w : ℕ} {s : SStore} (h : StoreOk w s) :
    Memory.ZeroAbove (sMem s) :=
  fun _ ha => h.bdd.zero_above ha

private theorem StoreOk.toSingle {w : ℕ} {s : SStore} (h : StoreOk w s) :
    SingleBounded w (⟨Fin.elim0, s⟩ : SData 0) :=
  ⟨⟨fun i => i.elim0, fun ⟨⟩ => h.bdd⟩, h.width_eq, h.frontier_fits⟩

private structure StepOk {α : Type} (w : ℕ) (p : SProg α) (s : SStore) (L C : ℕ)
    (a : α) (s' : SStore) : Prop where
  valid : (Store.spec singleResizableSig w).ValidHistory s
    ((Store.spec singleResizableSig w).clientHistory s p)
  res : (Store.spec singleResizableSig 0).clientResult s p = a
  state : (Store.spec singleResizableSig 0).clientState s p = s'
  cost : Store.cost p s ≤ C
  peak : Store.peak p s () ≤ L
  ok : StoreOk w s'

private theorem StepOk.pure {α : Type} {w L : ℕ} {s : SStore} (hs : StoreOk w s)
    (hL : (s ()).frontier ≤ L) (a : α) :
    StepOk w (Pure.pure a) s L 0 a s :=
  ⟨trivial, rfl, rfl, le_rfl, hL, hs⟩

private theorem StepOk.bind {α β : Type} {w L C₁ C₂ : ℕ} {p : SProg α} {q : α → SProg β}
    {s s₁ s₂ : SStore} {a : α} {b : β}
    (h₁ : StepOk w p s L C₁ a s₁) (h₂ : StepOk w (q a) s₁ L C₂ b s₂) :
    StepOk w (p >>= q) s L (C₁ + C₂) b s₂ where
  valid := (Store.validHistory_bind w p q s).mpr ⟨h₁.valid, by
    rw [Store.clientState_width, Store.clientResult_width, h₁.state, h₁.res]
    exact h₂.valid⟩
  res := ((Store.spec singleResizableSig 0).clientResult_bind p q s).trans (by
    rw [h₁.state, h₁.res]
    exact h₂.res)
  state := ((Store.spec singleResizableSig 0).clientState_bind p q s).trans (by
    rw [h₁.state, h₁.res]
    exact h₂.state)
  cost := by
    change Store.cost (p.bind q) s ≤ C₁ + C₂
    rw [Store.cost_bind, h₁.res, h₁.state]
    exact Nat.add_le_add h₁.cost h₂.cost
  peak := by
    change Store.peak (p.bind q) s () ≤ L
    rw [Store.peak_bind, h₁.res, h₁.state]
    exact max_le h₁.peak h₂.peak
  ok := h₂.ok

private theorem StepOk.ite_pos {α : Type} {c : Prop} [Decidable c] {w L C : ℕ}
    {p q : SProg α} {s s' : SStore} {a : α} (hc : c) (h : StepOk w p s L C a s') :
    StepOk w (if c then p else q) s L C a s' := by
  rwa [ite_eq_left hc]

private theorem StepOk.ite_neg {α : Type} {c : Prop} [Decidable c] {w L C : ℕ}
    {p q : SProg α} {s s' : SStore} {a : α} (hc : ¬c) (h : StepOk w q s L C a s') :
    StepOk w (if c then p else q) s L C a s' := by
  rwa [ite_eq_right hc]

private theorem StepOk.read {w L a v : ℕ} {s : SStore} (hs : StoreOk w s)
    (hL : (s ()).frontier ≤ L) (ha : a < (s ()).frontier) (hv : (s ()).mem a = v) :
    StepOk w (Store.read () a) s L 1 v s :=
  ⟨⟨⟨ha, hs.wf.mem_fits a⟩, trivial⟩, hv, rfl, le_rfl, max_le hL hL, hs⟩

private theorem StepOk.write {w L a v : ℕ} {s : SStore} (hs : StoreOk w s)
    (hL : (s ()).frontier ≤ L) (ha : a < (s ()).frontier) (hv : Fits w v) :
    StepOk w (Store.write () sCanWrite a v) s L 1 ()
      (sUpd s (s ()).frontier (Function.update (s ()).mem a v)) := by
  have hfv : Fits (s ()).width v := hs.width_eq.symm ▸ hv
  have hwr : (s ()).write? a v =
      some ⟨(s ()).width, (s ()).frontier, Function.update (s ()).mem a v⟩ :=
    write?_eq_some.mpr ⟨ha, hfv, rfl⟩
  have hget : ((s ()).write? a v).getD (s ()) =
      ⟨(s ()).width, (s ()).frontier, Function.update (s ()).mem a v⟩ := by
    rw [hwr, Option.getD_some]
  exact ⟨⟨⟨ha, hfv⟩, trivial⟩, rfl, congrArg (Function.update s ()) hget, le_rfl,
    max_le hL ((congrArg Cslib.WordRAM.AddressSpace.frontier hget).le.trans hL),
    ⟨hs.bdd.write? hwr, hs.width_eq, hs.frontier_fits⟩⟩

private theorem StepOk.onPort {α : Type} {w L C : ℕ} {s : SStore} {p : Memory.Prog α}
    {pre : Prop} {a : α} (hs : StoreOk w s) (hL : (s ()).frontier ≤ L)
    (hpre : pre)
    (hv : (Memory.spec w).ValidHistory (sMem s) ((Memory.spec w).clientHistory (sMem s) p))
    (hfr : ((Memory.spec 0).clientState (sMem s) p).frontier = (s ()).frontier)
    (hres : (Memory.spec 0).clientResult (sMem s) p = a)
    (hcost : memoryCost p (sMem s) ≤ C) :
    OnPortOk w s p pre ∧
      StepOk w (Store.onPort () sCanWrite p) s L C a
        (sUpd s (s ()).frontier ((Memory.spec 0).clientState (sMem s) p).mem) := by
  have hfrw : ((Memory.spec w).clientState (sMem s) p).frontier ≤ (s ()).frontier := by
    rw [clientState_width, hfr]
  have hwf' := wellFormed_clientState hs.wf hv
  have hza' : Memory.ZeroAbove ((Memory.spec 0).clientState (sMem s) p) := by
    rw [← clientState_width w]
    exact Memory.invariant_clientState Memory.ZeroAbove.step hs.zeroAbove hv
  refine ⟨⟨hs.width_eq, hs.frontier_fits, hpre, hfr.le⟩,
    (Store.validHistory_onPort () sCanWrite w p s hs.width_eq
      (fun b _ => hs.wf.mem_fits b) hfrw).mpr hv,
    (Store.clientResult_width w _ s).symm.trans
      ((Store.clientResult_onPort () sCanWrite w p s hs.width_eq.ge hv hfrw).trans
        ((clientResult_width w p (sMem s)).trans hres)),
    (Store.clientState_width w _ s).symm.trans
      ((Store.clientState_onPort () sCanWrite w p s hs.width_eq.ge hv hfrw).trans
        (congrArg (fun m => sUpd s (s ()).frontier m.mem) (clientState_width w p (sMem s)))),
    (Store.cost_onPort () sCanWrite w p s hs.width_eq.ge hv hfrw).le.trans hcost,
    (Store.peak_onPort () sCanWrite p s ()).le.trans hL,
    ⟨⟨fun b _ => hs.width_eq.symm ▸ hwf'.mem_fits b, fun b hb => hza' b (hfr.le.trans hb)⟩,
      hs.width_eq, hs.frontier_fits⟩⟩

private theorem StepOk.onPort_ro {α : Type} {w L C : ℕ} {s : SStore} {p : Memory.Prog α}
    {pre : Prop} {a : α} (hs : StoreOk w s) (hL : (s ()).frontier ≤ L)
    (hpre : pre)
    (hv : (Memory.spec w).ValidHistory (sMem s) ((Memory.spec w).clientHistory (sMem s) p))
    (hst : (Memory.spec 0).clientState (sMem s) p = sMem s)
    (hres : (Memory.spec 0).clientResult (sMem s) p = a)
    (hcost : memoryCost p (sMem s) ≤ C) :
    OnPortOk w s p pre ∧ StepOk w (Store.onPort () sCanWrite p) s L C a s := by
  obtain ⟨hok, hst'⟩ :=
    StepOk.onPort hs hL hpre hv (congrArg Memory.State.frontier hst) hres hcost
  rw [hst] at hst'
  have heq : sUpd s (s ()).frontier (sMem s).mem = s := Function.update_eq_self () s
  rw [heq] at hst'
  exact ⟨hok, hst'⟩

private theorem StepOk.onPort_frame {U V w N n n_init m_cap base L C : ℕ}
    {θ : QuotHashSeed U N} {s_fix : Memory.State} {s : SStore}
    {p : Memory.Prog Unit} {pre : Prop}
    (hs : StoreOk w s) (hL : (s ()).frontier ≤ L) (hpre : pre)
    (hv : (Memory.spec w).ValidHistory (sMem s) ((Memory.spec w).clientHistory (sMem s) p))
    (hfr : CompOpFrame base (base + offCompItems U w N) U V w N m_cap (sMem s)
      ((Memory.spec 0).clientState (sMem s) p))
    (hcost : memoryCost p (sMem s) ≤ C)
    (hhdr : RootHeaderValid U V w N n n_init base (s ()).mem)
    (hpar : EpochParamsStored U V w N base (s ()).mem)
    (hhash : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ (s ()).mem)
    (hcpl : FixedCoupled base (base + offCompItems U w N) U V w N s_fix
      ((Memory.spec 0).clientState (sMem s) p)) :
    OnPortOk w s p pre ∧
    ∃ s' : SStore,
      StepOk w (Store.onPort () sCanWrite p) s L C () s' ∧
      (s' ()).frontier = (s ()).frontier ∧
      (s' ()).mem = ((Memory.spec 0).clientState (sMem s) p).mem ∧
      RootHeaderValid U V w N n n_init base (s' ()).mem ∧
      EpochParamsStored U V w N base (s' ()).mem ∧
      ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
        (totalMicroBits N) 3 θ (s' ()).mem ∧
      (∀ addr < base, (s' ()).mem addr = (s ()).mem addr) ∧
      FixedCoupled base (base + offCompItems U w N) U V w N s_fix (sMem s') := by
  obtain ⟨hok, hst⟩ := StepOk.onPort hs hL hpre hv hfr.frontier_eq rfl hcost
  set s' := sUpd s (s ()).frontier ((Memory.spec 0).clientState (sMem s) p).mem
  have heq : sMem s' = (Memory.spec 0).clientState (sMem s) p :=
    Memory.State.ext rfl hfr.frontier_eq.symm
  obtain ⟨hhdr', hpar', hhash', hbelow⟩ :=
    hdr_params_hash_of_opFrame (s := sMem s) hhdr hpar hhash (heq.symm ▸ hfr)
  exact ⟨hok, s', hst, rfl, rfl, hhdr', hpar', hhash', hbelow, heq.symm ▸ hcpl⟩

private theorem StepOk.growBy {w L k : ℕ} {s : SStore} (hs : StoreOk w s)
    (hL : (s ()).frontier + k ≤ L) (hfit : Fits w ((s ()).frontier + k)) :
    StepOk w (Store.growBy () sCanGrow k) s L k ()
      (sUpd s ((s ()).frontier + k) (s ()).mem) :=
  ⟨(Store.validHistory_growBy () sCanGrow w k s).mpr (fun _ => hfit), rfl,
    Store.clientState_growBy () sCanGrow 0 k s hs.zeroAbove,
    (Store.cost_growBy () sCanGrow k s).le,
    by
      rw [Store.peak_growBy, ite_eq_left rfl]
      exact hL,
    ⟨⟨fun a _ => hs.bdd.mem_fits a, hs.zeroAbove.allocDirty k⟩, hs.width_eq, hfit⟩⟩

private theorem StepOk.shrinkBy {w L k : ℕ} {s : SStore} (hs : StoreOk w s)
    (hL : (s ()).frontier ≤ L) (hk : k ≤ (s ()).frontier) :
    StepOk w (Store.shrinkBy () sCanShrink k) s L k ()
      (sUpd s ((s ()).frontier - k) (clear (s ()).mem ((s ()).frontier - k) k)) :=
  ⟨(Store.validHistory_shrinkBy () sCanShrink w k s).mpr hk, rfl,
    Store.clientState_shrinkBy () sCanShrink 0 k s hk,
    (Store.cost_shrinkBy () sCanShrink k s).le,
    (Store.peak_shrinkBy () sCanShrink k s ()).le.trans hL,
    ⟨⟨fun a _ => hs.width_eq.symm ▸ (hs.wf.clear hs.frontier_fits).mem_fits a,
      hs.zeroAbove.clear (base := (s ()).frontier - k) (k := k) (f' := (s ()).frontier - k)
        fun a ha => by
          by_cases hlt : a < (s ()).frontier
          · exact .inl ⟨ha, show a < (s ()).frontier - k + k by omega⟩
          · exact .inr (Nat.le_of_not_lt hlt)⟩,
      hs.width_eq, lt_of_le_of_lt (Nat.sub_le _ _) hs.frontier_fits⟩⟩

private def loadBlockProg (startOff : ℕ) : (m : ℕ) → ℕ → SProg (Fin m → ℕ)
  | 0, _ => pure Fin.elim0
  | m + 1, base => do
    let prev ← loadBlockProg startOff m base
    let v ← Store.read () (base + startOff + m)
    pure fun i => if h : i.val < m then prev ⟨i.val, h⟩ else v

private theorem loadBlockProg_step {w L startOff base : ℕ} {s : SStore} (hs : StoreOk w s)
    (hL : (s ()).frontier ≤ L) :
    ∀ m, base + startOff + m ≤ (s ()).frontier →
      StepOk w (loadBlockProg startOff m base) s L m
        (fun i => (s ()).mem (base + startOff + i.val)) s ∧
      Store.cost (loadBlockProg startOff m base) s = m ∧
      Store.peak (loadBlockProg startOff m base) s () = (s ()).frontier
  | 0, _ => ⟨⟨trivial, funext fun i => i.elim0, rfl, le_rfl, hL, hs⟩, rfl, rfl⟩
  | m + 1, hb => by
    obtain ⟨ih, ihc, ihp⟩ :=
      loadBlockProg_step (startOff := startOff) (base := base) hs hL m (by omega)
    have hr := StepOk.read hs hL (a := base + startOff + m) (by omega) rfl
    let fn : Fin (m + 1) → ℕ := fun i =>
      if h : i.val < m then (s ()).mem (base + startOff + i.val)
      else (s ()).mem (base + startOff + m)
    have hfn : fn = fun i => (s ()).mem (base + startOff + i.val) := funext fun i => by
      by_cases h : i.val < m
      · exact dite_eq_left h
      · exact (dite_eq_right h).trans (by rw [show i.val = m by omega])
    have hstep : StepOk w (loadBlockProg startOff (m + 1) base) s L (m + 1) fn s :=
      ih.bind (hr.bind (C₂ := 0) (StepOk.pure hs hL fn))
    refine ⟨⟨hstep.valid, hstep.res.trans hfn, hstep.state, hstep.cost, hstep.peak, hstep.ok⟩,
      ?_, ?_⟩
    · change Store.cost ((loadBlockProg startOff m base).bind _) s = m + 1
      rw [Store.cost_bind, ihc, ih.state]
      rfl
    · change Store.peak ((loadBlockProg startOff m base).bind _) s () = (s ()).frontier
      rw [Store.peak_bind, ihp, ih.state]
      exact (congrArg (max _) (max_self _)).trans (max_self _)

private def LoadBlockSafe (startOff m w base : ℕ) (s : SStore) : Prop :=
  (s ()).width = w ∧ Fits w (s ()).frontier ∧ base + startOff + m ≤ (s ()).frontier

private theorem realizes_loadBlock (startOff m : ℕ) :
    Store.Realizes singleResizableSig .exact (loadBlockProg startOff (m + 1))
      (WordEncoding.encode (α := ℕ)) (Function.Embedding.refl (Fin (m + 1) → ℕ))
      (LoadBlockSafe startOff (m + 1)) (fun _ _ => 0) := by
  refine ⟨0, 3, fun src tmp =>
    loadBlockUpTo (src 0) (tmp (Fin.last (m + 1))) (tmp ∘ Fin.castAdd 1) startOff m
      (Nat.lt_succ_self m), fun src tmp hi hd => ?_⟩
  refine ⟨not_readsWidth_loadBlockUpTo _ _ _ _ _ _, fun w base x hx hin ⟨hw, hff, hb⟩ _ => ?_⟩
  have hne_last (i : Fin (m + 1)) : (tmp ∘ Fin.castAdd 1) i ≠ tmp (Fin.last (m + 1)) :=
    fun heq => Fin.castSucc_ne_last i (hi heq)
  have hs : StoreOk w x.addressSpaces := ⟨hx.2 (), hw, hff⟩
  obtain ⟨hst, hcost, hpeak⟩ := loadBlockProg_step hs le_rfl (m + 1) hb
  obtain ⟨y, hex, hyb, hym, hyf, hyd, hyr⟩ :=
    loadBlockUpTo_exec (src 0) (tmp (Fin.last (m + 1))) (hd 0 _)
      (tmp ∘ Fin.castAdd 1) (hi.comp (Fin.castAdd_injective _ _))
      (fun _ => (hd 0 _).symm) hne_last startOff m (Nat.lt_succ_self m)
      ⟨hx, hw, hff⟩ le_rfl (congrFun hin 0) hb
  refine ⟨y, Cslib.WordRAM.AddressSpace.CodeExecPeak.mono hex
      (fun _ _ ⟨hz, hp⟩ => And.intro hz fun ⟨⟩ => (hp ()).trans_eq hpeak.symm) (by
        rw [hcost]
        omega),
    ?_, fun i => ?_, fun reg htmp =>
      hyr reg (htmp (Fin.last (m + 1))).symm (fun i => htmp (Fin.castAdd 1 i))⟩
  · rw [Store.clientState_width, hst.state]
    exact funext fun ⟨⟩ => Cslib.WordRAM.AddressSpace.ext (hyb.width_eq.trans hw.symm) hyf hym
  · rw [Store.clientResult_width, hst.res]
    exact hyd i (Nat.lt_succ_iff.mp i.isLt)

private def loadHpProg (base : ℕ) : SProg HashParams := loadBlockProg offHashParams 19 base
private def loadCpProg (base : ℕ) : SProg CompParams := loadBlockProg offCompParams 36 base

private theorem realizes_loadHp :
    Store.Realizes singleResizableSig .exact loadHpProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := HashParams))
      (LoadBlockSafe offHashParams 19) (fun _ _ => 0) :=
  realizes_loadBlock offHashParams 18

private theorem realizes_loadCp :
    Store.Realizes singleResizableSig .exact loadCpProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := CompParams))
      (LoadBlockSafe offCompParams 36) (fun _ _ => 0) :=
  realizes_loadBlock offCompParams 35

/-! ## Section 2: `Store.Prog` Dispatcher and `realize` Certificates -/

private abbrev KeyHashArg := (CompParams × (ℕ × ℕ)) × (ℕ × ℕ)
private abbrev InsertArg := KeyHashArg × (ℕ × ℕ)
private abbrev DeleteArg := (KeyHashArg × ℕ) × (HashParams × (ℕ × ℕ))
private abbrev OpArg := (ℕ × ℕ) × (ℕ × ℕ)

private def inEpochInsertBody : InsertArg → SProg (Option ℕ)
  | (((cp, (base, itemBase)), (u, hq)), (n, v)) => do
    let d_sr := ((cp, (base, itemBase)), (u, hq))
    let res ← Store.onPort () sCanWrite (compInsertSearchWithHashGenProg d_sr)
    let fp := res.1
    if fp.1 = 1 then
      Store.onPort () sCanWrite (compWritePhysValGenProg (((cp, (base, itemBase)), fp.2), v))
      pure none
    else
      let Δ ← Store.onPort () sCanWrite (compGrowDeltaGenProg (cp, n))
      Store.growBy () sCanGrow Δ
      Store.onPort () sCanWrite
        (compInsertAppendNewGenProg (((cp, (base, itemBase)), res.2), (u, v)))
      Store.write () sCanWrite (base + 6) (n + 1)
      pure none

private def InsertBodySafe (w : ℕ) : InsertArg → SStore → Prop
  | (((cp, (base, itemBase)), (u, hq)), (n, v)), s =>
    let d_sr := ((cp, (base, itemBase)), (u, hq))
    let p_sr := Store.onPort () sCanWrite (compInsertSearchWithHashGenProg d_sr)
    let res := sRes s p_sr
    let fp := res.1
    let s₁ := sNext s p_sr
    OnPortOk w s (compInsertSearchWithHashGenProg d_sr) (CompQueryWithHashPre w d_sr (sMem s)) ∧
    Fits w 1 ∧
    if fp.1 = 1 then
      let d_wv := (((cp, (base, itemBase)), fp.2), v)
      OnPortOk w s₁ (compWritePhysValGenProg d_wv) (CompWritePhysValPre w d_wv (sMem s₁))
    else
      let p_gd := Store.onPort () sCanWrite (compGrowDeltaGenProg (cp, n))
      let Δ := sRes s₁ p_gd
      let s₂ := sNext s₁ p_gd
      let s₃ := sNext s₂ (Store.growBy () sCanGrow Δ)
      let d_app := (((cp, (base, itemBase)), res.2), (u, v))
      OnPortOk w s₁ (compGrowDeltaGenProg (cp, n)) (CompGrowDeltaPre w (cp, n) (sMem s₁)) ∧
      OnPortOk w s₃ (compInsertAppendNewGenProg d_app)
        (CompInsertAppendNewPre w d_app (sMem s₃)) ∧
      Fits w (base + 6) ∧ Fits w (n + 1)

private theorem realizes_inEpochInsertBody :
    Store.Realizes singleResizableSig .exact inEpochInsertBody
      (WordEncoding.encode (α := InsertArg)) (WordEncoding.encode (α := Option ℕ))
      InsertBodySafe (fun _ _ => 0) := by
  realize [realizesBounded_compInsertSearchWithHashGen, realizesBounded_compWritePhysValGen,
    realizesBounded_compGrowDeltaGen, realizesBounded_compInsertAppendNewGen,
    Store.Realizes.growBy () sCanGrow]
  all_goals
    rcases d with ⟨⟨⟨cp, base, itemBase⟩, u, hq⟩, n, v⟩
    simp only [InsertBodySafe, OnPortOk, sMem, sRes, sNext] at h
    proj_nf at h ⊢
    split_ifs at h <;> first | contradiction | realize_close_domain

private def inEpochDeleteBody : DeleteArg → SProg (Option ℕ)
  | ((((cp, (base, itemBase)), (u, hq)), n), (hp, (hashBase, scrBase))) => do
    let d_prep := ((cp, (base, itemBase)), (u, hq))
    let prep ← Store.onPort () sCanWrite (compDeletePrepWithHashGenProg d_prep)
    let hqLast ← Store.onPort () sCanWrite (evalHashGenProg (hp, hashBase, scrBase, prep.2))
    Store.onPort () sCanWrite (compDeleteFinishWithHashGenProg ((d_prep, prep.1), hqLast))
    if sbFound prep.1 = 1 then
      let Δ ← Store.onPort () sCanWrite (compShrinkDeltaGenProg (cp, n))
      Store.shrinkBy () sCanShrink Δ
      Store.write () sCanWrite (base + 6) (n - 1)
      pure none
    else
      pure none

private def DeleteBodySafe (w : ℕ) : DeleteArg → SStore → Prop
  | ((((cp, (base, itemBase)), (u, hq)), n), (hp, (hashBase, scrBase))), s =>
    let d_prep := ((cp, (base, itemBase)), (u, hq))
    let p_prep := Store.onPort () sCanWrite (compDeletePrepWithHashGenProg d_prep)
    let prep := sRes s p_prep
    let s₁ := sNext s p_prep
    let d_h2 := (hp, hashBase, scrBase, prep.2)
    let p_h2 := Store.onPort () sCanWrite (evalHashGenProg d_h2)
    let hqLast := sRes s₁ p_h2
    let s₂ := sNext s₁ p_h2
    let d_fin := ((d_prep, prep.1), hqLast)
    let s₃ := sNext s₂ (Store.onPort () sCanWrite (compDeleteFinishWithHashGenProg d_fin))
    OnPortOk w s (compDeletePrepWithHashGenProg d_prep)
      (CompQueryWithHashPre w d_prep (sMem s)) ∧
    OnPortOk w s₁ (evalHashGenProg d_h2) (EvalHashGenPre w d_h2 (sMem s₁)) ∧
    OnPortOk w s₂ (compDeleteFinishWithHashGenProg d_fin)
      (CompDeleteFinishWithHashPre w d_fin (sMem s₂)) ∧
    Fits w 1 ∧
    if sbFound prep.1 = 1 then
      OnPortOk w s₃ (compShrinkDeltaGenProg (cp, n)) (CompShrinkDeltaPre w (cp, n) (sMem s₃)) ∧
      Fits w (base + 6) ∧ 1 ≤ n
    else True

private theorem realizes_inEpochDeleteBody :
    Store.Realizes singleResizableSig .exact inEpochDeleteBody
      (WordEncoding.encode (α := DeleteArg)) (WordEncoding.encode (α := Option ℕ))
      DeleteBodySafe (fun _ _ => 0) := by
  realize [realizesBounded_compDeletePrepWithHashGen, realizesBounded_evalHashGen,
    realizesBounded_compDeleteFinishWithHashGen, realizesBounded_compShrinkDeltaGen,
    Store.Realizes.shrinkBy () sCanShrink]
  all_goals
    rcases d with ⟨⟨⟨⟨cp, base, itemBase⟩, u, hq⟩, n⟩, hp, hashBase, scrBase⟩
    simp only [DeleteBodySafe, OnPortOk, sMem, sRes, sNext] at h
    proj_nf at h ⊢
    split_ifs at h <;> first | contradiction | realize_close_domain

private def inEpochOpProg : OpArg → SProg (Option ℕ)
  | ((base, tag), (u, v)) => do
    let n ← Store.read () (base + 6)
    if n = 0 then
      pure none
    else
      let hp ← loadHpProg base
      let cp ← loadCpProg base
      let itemBase ← pure (base + cpOffItems cp)
      let hashBase ← pure (base + epochHdrWords)
      let scrBase ← pure (base + offScratch)
      let q ← Store.onPort () sCanWrite (compExtractQuotGenProg (cp, u))
      let hq ← Store.onPort () sCanWrite (evalHashGenProg (hp, hashBase, scrBase, q))
      let d_kh := ((cp, (base, itemBase)), (u, hq))
      if tag = 0 then
        Store.onPort () sCanWrite (compQueryWithHashGenProg d_kh)
      else if tag = 1 then
        inEpochInsertBody (d_kh, (n, v))
      else
        inEpochDeleteBody ((d_kh, n), (hp, (hashBase, scrBase)))

private def InEpochOpSafe (w : ℕ) : OpArg → SStore → Prop
  | ((base, tag), (u, v)), s =>
    let n := (s ()).mem (base + 6)
    Fits w (base + 6) ∧
    if n = 0 then True
    else
      let hp := sRes s (loadHpProg base)
      let s₁ := sNext s (loadHpProg base)
      let cp := sRes s₁ (loadCpProg base)
      let s₂ := sNext s₁ (loadCpProg base)
      let itemBase := base + cpOffItems cp
      let hashBase := base + epochHdrWords
      let scrBase := base + offScratch
      let p_eq := Store.onPort () sCanWrite (compExtractQuotGenProg (cp, u))
      let q := sRes s₂ p_eq
      let s₃ := sNext s₂ p_eq
      let d_h := (hp, hashBase, scrBase, q)
      let p_h := Store.onPort () sCanWrite (evalHashGenProg d_h)
      let hq := sRes s₃ p_h
      let s₄ := sNext s₃ p_h
      let d_kh := ((cp, (base, itemBase)), (u, hq))
      LoadBlockSafe offHashParams 19 w base s ∧
      LoadBlockSafe offCompParams 36 w base s₁ ∧
      Fits w itemBase ∧ Fits w hashBase ∧ Fits w scrBase ∧
      OnPortOk w s₂ (compExtractQuotGenProg (cp, u)) (CompExtractQuotPre w (cp, u) (sMem s₂)) ∧
      OnPortOk w s₃ (evalHashGenProg d_h) (EvalHashGenPre w d_h (sMem s₃)) ∧
      if tag = 0 then
        OnPortOk w s₄ (compQueryWithHashGenProg d_kh) (CompQueryWithHashPre w d_kh (sMem s₄))
      else
        Fits w 1 ∧
        if tag = 1 then InsertBodySafe w (d_kh, (n, v)) s₄
        else DeleteBodySafe w ((d_kh, n), (hp, (hashBase, scrBase))) s₄

private theorem realizes_inEpochOp :
    Store.Realizes singleResizableSig .exact inEpochOpProg
      (WordEncoding.encode (α := OpArg)) (WordEncoding.encode (α := Option ℕ))
      InEpochOpSafe (fun _ _ => 0) := by
  realize [realizes_loadHp, realizes_loadCp, realizesBounded_compExtractQuotGen,
    realizesBounded_evalHashGen, realizesBounded_compQueryWithHashGen,
    realizes_inEpochInsertBody, realizes_inEpochDeleteBody]
  all_goals
    rcases d with ⟨⟨base, tag⟩, u, v⟩
    simp only [InEpochOpSafe, OnPortOk, sMem, sRes, sNext] at h
    proj_nf at h ⊢
    split_ifs at h <;> first | contradiction | realize_close_domain

/-! ## Section 3: Register Bank, ABI, Charges, and Emitted `inEpochOpCode` -/

private noncomputable def nOp : ℕ := Classical.choose realizes_inEpochOp
private noncomputable def cOp : ℕ := Classical.choose (Classical.choose_spec realizes_inEpochOp)
private noncomputable def emitOp {r : ℕ} (src : Fin (WordEncoding.width OpArg) → Fin r)
    (tmp : Fin (WordEncoding.width (Option ℕ) + nOp + 1) → Fin r) : SCode r :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec realizes_inEpochOp)) src tmp
private theorem emitOp_spec :
    Store.Realizes.Spec singleResizableSig .exact inEpochOpProg
      (WordEncoding.encode (α := OpArg)) (WordEncoding.encode (α := Option ℕ))
      InEpochOpSafe (fun _ _ => 0) nOp cOp emitOp :=
  fun src tmp =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec realizes_inEpochOp))
      src tmp

/-- Parameter-free register budget for in-epoch resizable succinct dispatch (`0..87` reserved for
fixed ABI and control registers, `88..` scratch for the realized `inEpochOpCode`). -/
noncomputable def rEpoch : ℕ := 88 + (2 + nOp + 1)

theorem le_rEpoch : 88 ≤ rEpoch := Nat.le_add_right _ _

/-- Canonical embedding `Fin 88 → Fin rEpoch` for fixed control and ABI registers. -/
noncomputable def eReg : Fin 88 → Fin rEpoch :=
  Fin.castLE le_rEpoch

private theorem eReg_injective : Function.Injective eReg :=
  Fin.castLE_injective le_rEpoch

@[simp]
theorem eReg_inj {i j : Fin 88} : eReg i = eReg j ↔ i = j :=
  eReg_injective.eq_iff

@[simp]
theorem val_eReg (i : Fin 88) : (eReg i).val = i.val := by
  dsimp only [eReg]
  rfl

private theorem eReg_lt_88 (i : Fin 88) : (eReg i).val < 88 := i.isLt

theorem eReg_ne {i j : Fin 88} (h : i ≠ j) : eReg i ≠ eReg j :=
  fun heq => h (eReg_injective heq)

/-- Persistent base-address register `0`. -/
noncomputable abbrev rBase : Fin rEpoch := eReg 0
/-- Operation tag input register `2` (`0` = `query`, `1` = `insert`, `2` = `delete`). -/
noncomputable abbrev rTag : Fin rEpoch := eReg 2
/-- Input key register `3` (`u.val`). -/
noncomputable abbrev rArgU : Fin rEpoch := eReg 3
/-- Input value register `4` (`v` for `insert`; `encode` writes `0` on `.query` / `.delete`, while
`argMatch` and `inEpochOpCode` ignore it on those operations). -/
noncomputable abbrev rArgV : Fin rEpoch := eReg 4
/-- Output presence tag register `5` (`0` = `none`, `1` = `some`). -/
noncomputable abbrev rOutTag : Fin rEpoch := eReg 5
/-- Output value register `6` (`v` if found, `0` otherwise). -/
noncomputable abbrev rOutVal : Fin rEpoch := eReg 6

/-- Combined parameter-free exchange factor `≥ 1` dominating `wItemWords` and the realized
`inEpochOpCode` dispatcher. -/
noncomputable def inEpochFactor : ℕ := max 1 (max wItemWords.factor cOp)

theorem one_le_inEpochFactor : 1 ≤ inEpochFactor := le_max_left _ _

theorem factor_wItemWords_le : wItemWords.factor ≤ inEpochFactor :=
  le_max_of_le_right (le_max_left _ _)

private theorem factor_cOp_le : cOp ≤ inEpochFactor :=
  le_max_of_le_right (le_max_right _ _)

/-- Standalone register encoding for `Dynamic.Op U` on `Fin rEpoch` at epoch base `base`:
sets `rBase = base`, `rTag ∈ {0, 1, 2}`, `rArgU = u.val`, and `rArgV = v` on `.insert`
(`0` on `.query` / `.delete`). -/
@[expose]
noncomputable def encode {U : ℕ} (base : ℕ) : Dynamic.Op U → Fin rEpoch → ℕ
  | .query u, r =>
    if r = rBase then base else if r = rTag then 0 else if r = rArgU then u.val else 0
  | .insert u v, r =>
    if r = rBase then base else if r = rTag then 1 else if r = rArgU then u.val
    else if r = rArgV then v else 0
  | .delete u, r =>
    if r = rBase then base else if r = rTag then 2 else if r = rArgU then u.val else 0

/-- Argument-matching predicate for callers of `inEpochOpCode` at epoch base `base`: pins
`rBase = base`, `rTag`, `rArgU`, and (on `.insert`) `rArgV`. -/
@[expose]
noncomputable def argMatch {U : ℕ} (base : ℕ) : Dynamic.Op U → (Fin rEpoch → ℕ) → Prop
  | .query u, regs => regs rBase = base ∧ regs rTag = 0 ∧ regs rArgU = u.val
  | .insert u v, regs => regs rBase = base ∧ regs rTag = 1 ∧ regs rArgU = u.val ∧ regs rArgV = v
  | .delete u, regs => regs rBase = base ∧ regs rTag = 2 ∧ regs rArgU = u.val

/-- Strict two-word output decoder for `Dynamic.Op U`: decodes `(0, 0)` as `some none` and
`(1, val)` as `some (some val)` on `.query`, decodes `(0, 0)` as `some ()` on `.insert` /
`.delete`, and returns `none` on non-boolean tags `≥ 2`, malformed `(0, nonZero)` pairs, or
tag `1` on `.insert` / `.delete`. -/
@[expose]
def decodeOutputWords {U : ℕ} : (o : Dynamic.Op U) → ℕ → ℕ → Option o.Result
  | .query _, 0, 0 => some none
  | .query _, 1, val => some (some val)
  | .query _, _, _ => none
  | .insert _ _, 0, 0 | .delete _, 0, 0 => some ()
  | .insert _ _, _, _ | .delete _, _, _ => none

/-- Output decoder reading `o.Result` from `(rOutTag, rOutVal)` via `decodeOutputWords`. -/
@[expose]
noncomputable def decode {U : ℕ} (o : Dynamic.Op U) (regs : Fin rEpoch → ℕ) : Option o.Result :=
  decodeOutputWords o (regs rOutTag) (regs rOutVal)

/-- `encode base o` satisfies `argMatch base o` for every epoch base `base` and operation `o`. -/
theorem argMatch_encode {U : ℕ} (base : ℕ) (o : Dynamic.Op U) :
    argMatch base o (encode base o) := by
  cases o <;> simp [argMatch, encode]

private example : encode 16 (.query (⟨1, by decide⟩ : Fin 4)) rBase = 16 := rfl
private example : encode 16 (.insert (⟨1, by decide⟩ : Fin 4) 7) rBase = 16 := rfl
private example : encode 16 (.delete (⟨1, by decide⟩ : Fin 4)) rBase = 16 := rfl
private example :
    ¬argMatch 16 (.query (⟨0, by decide⟩ : Fin 4))
      (encode 0 (.query (⟨0, by decide⟩ : Fin 4))) := by
  dsimp only [argMatch, encode]; decide +kernel
private example :
    ¬argMatch 16 (.insert (⟨0, by decide⟩ : Fin 4) 3)
      (encode 0 (.insert (⟨0, by decide⟩ : Fin 4) 3)) := by
  dsimp only [argMatch, encode]; decide +kernel
private example :
    ¬argMatch 16 (.delete (⟨0, by decide⟩ : Fin 4))
      (encode 0 (.delete (⟨0, by decide⟩ : Fin 4))) := by
  dsimp only [argMatch, encode]; decide +kernel
private example : decode (.query (⟨0, by decide⟩ : Fin 4)) (fun _ => 0) = some none := rfl
private example :
    decode (.query (⟨0, by decide⟩ : Fin 4))
      (fun r => if r.val = 5 then 1 else if r.val = 6 then 7 else 0) = some (some 7) := rfl
private example :
    decode (.query (⟨0, by decide⟩ : Fin 4))
      (fun r => if r.val = 5 then 2 else if r.val = 6 then 7 else 0) = none := rfl
private example :
    decode (.query (⟨0, by decide⟩ : Fin 4))
      (fun r => if r.val = 6 then 7 else 0) = none := rfl
private example : decode (.insert (⟨0, by decide⟩ : Fin 4) 3) (fun _ => 0) = some () := rfl
private example :
    decode (.insert (⟨0, by decide⟩ : Fin 4) 3)
      (fun r => if r.val = 5 then 1 else 0) = none := rfl
private example :
    decode (.insert (⟨0, by decide⟩ : Fin 4) 3)
      (fun r => if r.val = 6 then 7 else 0) = none := rfl
private example : decode (.delete (⟨0, by decide⟩ : Fin 4)) (fun _ => 0) = some () := rfl
private example :
    decode (.delete (⟨0, by decide⟩ : Fin 4))
      (fun r => if r.val = 5 then 1 else 0) = none := rfl
private example :
    decode (.delete (⟨0, by decide⟩ : Fin 4))
      (fun r => if r.val = 6 then 7 else 0) = none := rfl

private theorem decode_query_optionWords {U : ℕ} (u : Fin U) (res : Option ℕ)
    (regs : Fin rEpoch → ℕ)
    (h0 : regs rOutTag = WordEncoding.encode res 0)
    (h1 : regs rOutVal = WordEncoding.encode res 1) :
    decode (.query u) regs = some res := by
  dsimp only [decode]
  rw [h0, h1]
  cases res <;> rfl

private theorem decode_none_unit {U : ℕ} {regs : Fin rEpoch → ℕ}
    (h0 : regs rOutTag = WordEncoding.encode (none : Option ℕ) 0)
    (h1 : regs rOutVal = WordEncoding.encode (none : Option ℕ) 1) :
    (∀ (u : Fin U) (v : ℕ), decode (.insert u v) regs = some ()) ∧
    (∀ (u : Fin U), decode (.delete u) regs = some ()) := by
  constructor
  · intro _ _
    dsimp only [decode]
    rw [h0, h1]
    rfl
  · intro _
    dsimp only [decode]
    rw [h0, h1]
    rfl

/-- Scaled slab/tail hysteresis potential `(98 * inEpochFactor) * slotPotential` for in-epoch
operations on a single resizable address space. -/
@[expose]
noncomputable def inEpochPotential (U w N base : ℕ) {r : ℕ} (x : SData r) : ℕ :=
  (98 * inEpochFactor) * slotPotential N (compGmAt base U w N x.mem)

/-- Parameter-free base instruction charge before adding `(12 * inEpochFactor) * probeExcess`
(`evalMemBound 3 = 45151`, so two hash evaluations plus bucket/slot updates cost at most
`90800 * inEpochFactor + 230` instructions). -/
@[expose]
noncomputable def inEpochBaseCharge : ℕ :=
  90800 * inEpochFactor + 230

/-- Parameter-free $O(1)$ expected amortized instruction charge per in-epoch operation under a
uniform `QuotHashSeed U N` (`5` bounds expected `probeExcess`, `12 * 5 = 60`). -/
@[expose]
noncomputable def inEpochCharge : ℕ :=
  inEpochBaseCharge + 60 * inEpochFactor

private noncomputable abbrev srcOp : Fin 4 → Fin rEpoch := ![rBase, rTag, rArgU, rArgV]
private noncomputable def tmpOp : Fin (2 + nOp + 1) → Fin rEpoch :=
  mkTmp (baseOff := 88) ![rOutTag, rOutVal] le_rfl

private theorem tmpOp_inj : Function.Injective tmpOp :=
  mkTmp_injective _ (outs2_inj (eReg_ne (by decide))) fun i => by
    fin_cases i <;> exact eReg_lt_88 _

private theorem srcOp_ne_tmpOp : ∀ i j, srcOp i ≠ tmpOp j :=
  src_ne_mkTmp _ (fun i => by fin_cases i <;> exact eReg_lt_88 _)
    (fun i a => by fin_cases i <;> fin_cases a <;> exact eReg_ne (by decide))

/-- Unified parameter-free in-epoch operational dispatcher (`SCode rEpoch`): branches on `rTag`
between query (`0`), insert (`1`), and delete (`2`). -/
noncomputable def inEpochOpCode : SCode rEpoch := emitOp srcOp tmpOp

/-- `inEpochOpCode` does not inspect the ambient word width `w` (`¬inEpochOpCode.ReadsWidth`). -/
theorem not_readsWidth_inEpochOpCode : ¬inEpochOpCode.ReadsWidth :=
  (emitOp_spec srcOp tmpOp tmpOp_inj srcOp_ne_tmpOp).1

private theorem inEpochOpCode_of_step {w L C base : ℕ} {x : SData rEpoch}
    {res : Option ℕ} {s' : SStore}
    (hx : SingleBounded w x) (hbase : x.regs rBase = base)
    (hsafe : InEpochOpSafe w ((base, x.regs rTag), (x.regs rArgU, x.regs rArgV)) x.addressSpaces)
    (hstep : StepOk w (inEpochOpProg ((base, x.regs rTag), (x.regs rArgU, x.regs rArgV)))
      x.addressSpaces L C res s') :
    ∃ y : SData rEpoch,
      SingleExec w L inEpochOpCode x (inEpochFactor * (C + 1)) (· = y) ∧
      SingleBounded w y ∧ y.addressSpaces = s' ∧ y.regs rBase = base ∧
      y.regs rOutTag = WordEncoding.encode res 0 ∧
      y.regs rOutVal = WordEncoding.encode res 1 := by
  let d : OpArg := ((base, x.regs rTag), (x.regs rArgU, x.regs rArgV))
  have hin : x.regs ∘ srcOp = WordEncoding.encode d := by
    funext i
    fin_cases i
    exacts [hbase, rfl, rfl, rfl]
  obtain ⟨y, hex, hm, hout, hframe⟩ :=
    (emitOp_spec srcOp tmpOp tmpOp_inj srcOp_ne_tmpOp).2 w d x hx.bdd hin hsafe hstep.valid
  obtain ⟨y₀, _, ⟨hy₀, _⟩, hyb⟩ := (hex.post_bounded hx.bdd).exists_post
  subst y₀
  have hys : y.addressSpaces = s' :=
    hm.trans ((Store.clientState_width w _ x.addressSpaces).trans hstep.state)
  have hres_w : (Store.spec singleResizableSig w).clientResult x.addressSpaces (inEpochOpProg d) =
      res := (Store.clientResult_width w _ x.addressSpaces).trans hstep.res
  have hT : cOp * (Store.cost (inEpochOpProg d) x.addressSpaces + 0 + 1) ≤
      inEpochFactor * (C + 1) :=
    Nat.mul_le_mul factor_cOp_le (Nat.add_le_add_right hstep.cost 1)
  have ho0 : y.regs rOutTag = WordEncoding.encode res 0 := by
    have h0 := hout 0
    rw [show tmpOp (Fin.castAdd (nOp + 1) 0) = rOutTag from mkTmp_castAdd _ _ 0, hres_w] at h0
    exact h0
  have ho1 : y.regs rOutVal = WordEncoding.encode res 1 := by
    have h1 := hout 1
    rw [show tmpOp (Fin.castAdd (nOp + 1) 1) = rOutVal from mkTmp_castAdd _ _ 1, hres_w] at h1
    exact h1
  have hok : StoreOk w y.addressSpaces := hys.symm ▸ hstep.ok
  exact ⟨y, hex.mono (fun _ _ ⟨hz, hp⟩ => And.intro hz fun ⟨⟩ => (hp ()).trans hstep.peak) hT,
    ⟨hyb, hok.width_eq, hok.frontier_fits⟩, hys,
    (hframe rBase fun j => (srcOp_ne_tmpOp 0 j).symm).trans hbase, ho0, ho1⟩

/-! ## Section 4: Per-Operation `Store.Prog` Safety and Execution Proofs -/

private theorem factor_mul_const_mul (k a : ℕ) :
    inEpochFactor * (k * a) = (k * inEpochFactor) * a := by
  rw [Nat.mul_left_comm, Nat.mul_assoc]

private theorem fits_four_add_compactedItemWords {U V w N m base : ℕ}
    (hm : 0 < m) (hfit : Fits w (base + compactedEpochWords U V w N m)) :
    Fits w (4 + compactedItemWords U V w N m) := by
  have hoff := le_offCompItems_225 U w N
  simp only [compactedEpochWords, hm.ne', ↓reduceIte] at hfit
  fits

private abbrev sPot (U w N base : ℕ) (s : SStore) : ℕ :=
  98 * slotPotential N (compGmAt base U w N (s ()).mem)

private noncomputable abbrev sProbe {U : ℕ} (N : ℕ) (θ : QuotHashSeed U N)
    (s_abs : Dictionary.State U) (u : Fin U) : ℕ :=
  12 * probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot (Dictionary.dom s_abs) u

private def ActiveStorePost {U : ℕ} (V w N n_init base L B : ℕ)
    (θ : QuotHashSeed U N) (s_abs : Dictionary.State U) (o : Dynamic.Op U)
    (p : SProg (Option ℕ)) (s : SStore) : Prop :=
  let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
  let n' := (Dictionary.dom s_abs').card
  ∃ (s' : SStore) (C : ℕ) (res : Option ℕ),
    StepOk w p s L C res s' ∧
    (res = match o with | .query u => s_abs u | .insert _ _ | .delete _ => none) ∧
    (s' ()).frontier = base + compactedEpochWords U V w N n' ∧
    CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs' (sMem s') ∧
    (∀ addr < base, (s' ()).mem addr = (s ()).mem addr) ∧
    C + sPot U w N base s' ≤ sPot U w N base s + B + sProbe N θ s_abs (opKey o)

private theorem compEpochEnv_of_store {U V w N n n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} {s : SStore}
    (hs : StoreOk w s) (hn : 0 < n) (hev : EpochValid U n N)
    (hfr : (s ()).frontier = base + compactedEpochWords U V w N n)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      (sMem s)) :
    CompEpochEnv U V w N base (base + offCompItems U w N) n (sMem s) ∧
      Fits w (base + offCompItems U w N) ∧ Fits w 1 := by
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hs.toSingle hsplit.root_hdr
  obtain ⟨hnN, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
  have hoff := le_offCompItems_225 U w N
  have hfr_pos : (s ()).frontier = base + offCompItems U w N + compactedItemWords U V w N n := by
    simp only [hfr, compactedEpochWords, ite_eq_right hn.ne', Nat.add_assoc]
  exact ⟨⟨hw, hn.trans_le hnN, hNU, hU, hV, le_rfl, hfr_pos.ge⟩,
    lt_of_le_of_lt (by omega) hs.frontier_fits, lt_of_le_of_lt (by omega) hs.frontier_fits⟩

private theorem evalHash_step {U V w N n n_init base L q : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} {s : SStore}
    (hs : StoreOk w s) (hn : 0 < n) (hev : EpochValid U n N)
    (hfr : (s ()).frontier = base + compactedEpochWords U V w N n)
    (hL : (s ()).frontier ≤ L)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      (sMem s))
    (hq_lt : q < 2 ^ quotientBits U N) :
    let d_eh := (mkHashParams w (epochQBits U N) (epochHashB N) (totalMicroBits N) 3,
      base + epochHdrWords, base + offScratch, q)
    OnPortOk w s (evalHashGenProg d_eh) (EvalHashGenPre w d_eh (sMem s)) ∧
    ∃ s' : SStore,
      StepOk w (Store.onPort () sCanWrite (evalHashGenProg d_eh)) s L 45151
        (hValOfSeed U N θ q) s' ∧
      (s' ()).frontier = (s ()).frontier ∧
      CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs (sMem s') ∧
      (∀ a, (a < base + offScratch ∨ base + epochHdrWords ≤ a) → (s' ()).mem a = (s ()).mem a) := by
  obtain ⟨hw, hU, _⟩ := rootHeaderValid_bounds hs.toSingle hsplit.root_hdr
  obtain ⟨_, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
  have hfr_pos : (s ()).frontier = base + offCompItems U w N + compactedItemWords U V w N n := by
    simp only [hfr, compactedEpochWords, ite_eq_right hn.ne', Nat.add_assoc]
  have hoff_ge := le_offCompItems_225 U w N
  have hfit_fr : Fits w (s ()).frontier := hs.frontier_fits
  have hw2 : 2 ≤ w := by
    by_contra h
    have := Nat.pow_le_pow_right two_pos (show w ≤ 1 by omega)
    have : 225 < 2 ^ w := lt_of_le_of_lt (by omega) hfit_fr
    omega
  have hfr_h : (base + epochHdrWords) +
      ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3 ≤ (s ()).frontier :=
    ((Nat.add_assoc base epochHdrWords _).symm ▸
      Nat.add_le_add_left (offCompLM_le_offCompItems U w N) base).trans (by omega)
  have hfit_h : Fits w ((base + epochHdrWords) +
      ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3) :=
    lt_of_le_of_lt hfr_h hfit_fr
  have hc_lt : 2 * reducedChunkBits
      (reducedTrinomialStep (qBits U N) (hashB N) (totalMicroBits N)) < w :=
    ReducedKWise.two_mul_reducedChunkBits_lt_of_fits_space
      (two_mul_reducedChunkBits_hash_le hw2 hNU hU.le) hfit_h
  have hfr_s : (base + offScratch) + scratchWords ≤ (s ()).frontier := by wram_omega
  have hdisj : (base + epochHdrWords) +
      ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3 ≤ base + offScratch ∨
      (base + offScratch) + scratchWords ≤ base + epochHdrWords := Or.inr (by wram_omega)
  let u_q : Fin (2 ^ quotientBits U N) := ⟨q, hq_lt⟩
  obtain ⟨hpre_eh, hv_eh, hcost_eh, hres_eh, hfr_eh, hout_eh⟩ :=
    evalHashGenProg_spec (u := u_q) (s₀ := sMem s)
      (qBits_pos U N) (qBits_le_of_le_pow hw hU.le)
      (two_pow_quotientBits_le_two_pow_qBits U N)
      (totalMicroBits_le_of_le_pow hNU hU.le) (by decide) hc_lt
      hfr_h hfit_h hfr_s (lt_of_le_of_lt hfr_s hfit_fr) hdisj hsplit.hash_rep
  have hu_eq : u_q = ⟨q % 2 ^ quotientBits U N, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hq_lt).symm
  have hres' : (Memory.spec 0).clientResult (sMem s)
      (evalHashGenProg (mkHashParams w (qBits U N) (hashB N) (totalMicroBits N) 3,
        base + epochHdrWords, base + offScratch, q)) = hValOfSeed U N θ q := by
    rw [hres_eh, hu_eq]
    rfl
  obtain ⟨hok, hst⟩ := StepOk.onPort hs hL hpre_eh hv_eh hfr_eh hres'
    (hcost_eh.trans_eq (by decide : evalMemBound 3 = 45151))
  exact ⟨hok, _, hst, rfl, compactedSplitRep_of_scratch_mod hw hsplit rfl hout_eh, hout_eh⟩

private theorem inEpochInsertMiss_spec {U V w N n n_init base L : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) (v : ℕ)
    {s_fix : Memory.State} {s : SStore}
    (hs : StoreOk w s) (hn : 0 < n) (hn_lt_N : n < N)
    (henv : CompEpochEnv U V w N base (base + offCompItems U w N) n (sMem s))
    (hL : (s ()).frontier ≤ L)
    (hL_peak : base + compactedEpochWords U V w N (n + 1) ≤ L)
    (hfit_peak : Fits w (base + compactedEpochWords U V w N (n + 1)))
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      (sMem s))
    (hinv : DictStateInv U V (ghostW w) N 0 θ s_abs s_fix)
    (htot : totalSlots N (compGmAt base U w N (s ()).mem) = n)
    (hcpl : FixedCoupled base (base + offCompItems U w N) U V w N s_fix (sMem s))
    (hfr : (s ()).frontier = base + compactedEpochWords U V w N n)
    (hv_lt_V : v < V) (hvals' : Dictionary.ValuesBounded V (Function.update s_abs u (some v)))
    (hn'_eq : (Dictionary.dom (Function.update s_abs u (some v))).card = n + 1)
    (hmiss : sbFound ((Memory.spec 0).clientResult s_fix
      (searchBucketProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, feistelBucket (bucketBits N) (hValOfSeed U N θ) u.val),
          keyQuotient (bucketBits N) u.val),
          mOfSeed U N θ (keyQuotient (bucketBits N) u.val)))) ≠ 1) :
    let cp := mkCompParams U V w N
    let itemBase := base + offCompItems U w N
    let bm := (feistelBucket (bucketBits N) (hValOfSeed U N θ) u.val,
      mOfSeed U N θ (keyQuotient (bucketBits N) u.val))
    let p_gd := Store.onPort () sCanWrite (compGrowDeltaGenProg (cp, n))
    let s₃ := sNext (sNext s p_gd) (Store.growBy () sCanGrow (sRes s p_gd))
    let d_app := (((cp, (base, itemBase)), bm), (u.val, v))
    (OnPortOk w s (compGrowDeltaGenProg (cp, n)) (CompGrowDeltaPre w (cp, n) (sMem s)) ∧
      OnPortOk w s₃ (compInsertAppendNewGenProg d_app)
        (CompInsertAppendNewPre w d_app (sMem s₃)) ∧
      Fits w (base + 6) ∧ Fits w (n + 1)) ∧
    ∃ (s' : SStore) (C : ℕ),
      StepOk (α := Option ℕ) w (do
        let k ← p_gd
        Store.growBy () sCanGrow k
        Store.onPort () sCanWrite (compInsertAppendNewGenProg d_app)
        Store.write () sCanWrite (base + 6) (n + 1)
        pure none) s L C none s' ∧
      (s' ()).frontier = base + compactedEpochWords U V w N (n + 1) ∧
      CompactedSplitRep base itemBase U V w N (n + 1) n_init θ
        (Function.update s_abs u (some v)) (sMem s') ∧
      (∀ addr < base, (s' ()).mem addr = (s ()).mem addr) ∧
      C + sPot U w N base s' ≤ sPot U w N base s + 203 := by
  have h8 : 8 ≤ compactedEpochWords U V w N n := eight_le_compactedEpochWords U V w N n
  have hce0 : compactedEpochWords U V w N n =
      offCompItems U w N + compactedItemWords U V w N n := ite_eq_right hn.ne'
  have hce1 : compactedEpochWords U V w N (n + 1) =
      offCompItems U w N + compactedItemWords U V w N (n + 1) :=
    ite_eq_right (Nat.succ_ne_zero n)
  have hpre_gd : CompGrowDeltaPre w (mkCompParams U V w N, n) (sMem s) :=
    ⟨U, V, N, henv.pos_w, hn_lt_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
      fits_four_add_compactedItemWords (Nat.succ_pos n) hfit_peak⟩
  obtain ⟨hok_gd, hst_gd⟩ := StepOk.onPort_ro (C := 0) hs hL hpre_gd
    (validProg_compGrowDeltaGen _ _ ⟨hs.wf, Nat.zero_le _⟩)
    (clientState_compGrowDeltaGenProg _ _)
    (clientResult_compGrowDeltaGenProg henv.pos_w (sMem s))
    (memoryCost_compGrowDeltaGenProg _ _).le
  set Δ := compactedItemWords U V w N (n + 1) - compactedItemWords U V w N n
  have hΔ_le2 : Δ ≤ 2 :=
    compactedItemWords_succ_sub_le_two henv.pos_w henv.lt_pow_U.le henv.le_pow_V
  have hfr_g : (s ()).frontier + Δ = base + compactedEpochWords U V w N (n + 1) := by
    have := compactedItemWords_mono (U := U) (V := V) (w := w) (N := N) (Nat.le_add_right n 1)
    dsimp only [Δ]
    omega
  have hLg : (s ()).frontier + Δ ≤ L := hfr_g.symm ▸ hL_peak
  have hst_gr := StepOk.growBy hs hLg (hfr_g.symm ▸ hfit_peak)
  set sg := sUpd s ((s ()).frontier + Δ) (s ()).mem
  have henv_g : CompEpochEnv U V w N base (base + offCompItems U w N) (n + 1) (sMem sg) :=
    ⟨henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, le_rfl,
      show _ ≤ (s ()).frontier + Δ by omega⟩
  obtain ⟨hpre_app, hfr_app, hcost_app, s_fix', hinv', hcpl'⟩ :=
    compInsertMiss_dict_spec (s := sMem s) henv_g rfl hinv hcpl
      (htot.symm ▸ hn_lt_N) (Nat.add_le_add_right htot.le 1) u v hv_lt_V hmiss
  obtain ⟨hok_app, sa, hst_app, hfr_a, hm_a, hhdr_a, hpar_a, hhash_a, hbelow_a, hcpl_a⟩ :=
    StepOk.onPort_frame hst_gr.ok hLg hpre_app
      (validProg_compInsertAppendNewGen hpre_app ⟨hst_gr.ok.wf, Nat.zero_le _⟩)
      hfr_app le_rfl hsplit.root_hdr hsplit.params_stored hsplit.hash_rep hcpl'
  have hLa : (sa ()).frontier ≤ L := hfr_a.le.trans hLg
  have hfit_n1 : Fits w (n + 1) := lt_of_le_of_lt (hn_lt_N.trans_le henv.le_U) henv.lt_pow_U
  have hst_wr := StepOk.write hst_app.ok (a := base + 6) hLa
    (lt_of_lt_of_eq (show base + 6 < (s ()).frontier + Δ by omega) hfr_a.symm) hfit_n1
  obtain ⟨hsplit_y, hgm_y⟩ := update_hdr_n_preserves_split (n_new := n + 1)
    henv.pos_w hhdr_a hpar_a hhash_a hn'_eq hvals' hinv' hcpl_a
  refine ⟨⟨hok_gd, ?_, lt_of_le_of_lt (by omega) hs.frontier_fits, hfit_n1⟩, _, _,
    hst_gd.bind (hst_gr.bind (hst_app.bind (hst_wr.bind (StepOk.pure hst_wr.ok hLa none)))),
    hfr_a.trans hfr_g, hsplit_y,
    fun addr haddr => (Function.update_of_ne (by omega) _ _).trans (hbelow_a addr haddr), ?_⟩
  · dsimp only [sRes, sNext]
    rw [hst_gd.res, hst_gd.state, hst_gr.state]
    exact hok_app
  · rw [← hm_a] at hcost_app
    have hgm : compGmAt base U w N
        (sUpd sa (sa ()).frontier (Function.update (sa ()).mem (base + 6) (n + 1)) ()).mem =
        compGmAt base U w N (sa ()).mem := hgm_y
    dsimp only [sPot, sMem] at hcost_app ⊢
    rw [hgm]
    omega

private theorem inEpochInsertBody_spec {U V w N n n_init base L : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) (v : ℕ) {s : SStore}
    (hs : StoreOk w s) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs (.insert u v))
    (hfr : (s ()).frontier = base + compactedEpochWords U V w N n)
    (hL : (s ()).frontier ≤ L)
    (hL_peak : base + inEpochPeakWords V w N n s_abs (.insert u v) ≤ L)
    (hfit_peak : Fits w (base + inEpochPeakWords V w N n s_abs (.insert u v)))
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      (sMem s)) :
    let d : InsertArg := (((mkCompParams U V w N, (base, base + offCompItems U w N)),
      (u.val, hValOfSeed U N θ (keyQuotient (bucketBits N) u.val))), (n, v))
    InsertBodySafe w d s ∧
      ActiveStorePost V w N n_init base L 45592 θ s_abs (.insert u v) (inEpochInsertBody d) s := by
  dsimp only [ActiveStorePost, Dynamic.spec, opKey, InsertBodySafe, sRes, sNext]
  set s_abs' := Function.update s_abs u (some v)
  set n' := (Dictionary.dom s_abs').card
  obtain ⟨hval_op, hev'⟩ := hval
  have hvals' : Dictionary.ValuesBounded V s_abs' :=
    Dynamic.valuesBounded_step_of_valid (n_max := U) hsplit.vals_lt hval_op
  obtain ⟨henv, hfit_off, hfit1⟩ := compEpochEnv_of_store hs hn hev hfr hsplit
  obtain ⟨s_fix, hinv, htot, hcpl⟩ := hsplit.coupled
  obtain ⟨hpre_sr, hst_sr_m, hres_sr, hf_iff, _, hcost_sr⟩ :=
    compInsertSearchWithHashGenProg_dict_spec henv hfit_off hinv hcpl htot.le u
  let q := keyQuotient (bucketBits N) u.val
  let res_sb := (Memory.spec 0).clientResult s_fix
    (searchBucketProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      (((0, feistelBucket (bucketBits N) (hValOfSeed U N θ) u.val), q), mOfSeed U N θ q))
  obtain ⟨hok_sr, hst_sr⟩ := StepOk.onPort_ro hs hL hpre_sr
    (validProg_compInsertSearchWithHashGen hpre_sr ⟨hs.wf, Nat.zero_le _⟩)
    hst_sr_m hres_sr hcost_sr
  simp only [hst_sr.res, hst_sr.state]
  by_cases hhit : sbFound res_sb = 1
  · have hn'_eq : n' = n :=
      (Dictionary.card_dom_insert_eq_of_isSome (hf_iff.mp hhit) v).trans hsplit.card_eq
    obtain ⟨hpre_wv, hfr_wv, hgm_wv, hcost_wv, s_fix', hinv', hcpl'⟩ :=
      compInsertHit_dict_spec henv hfit_off hinv hcpl htot.le u v hval_op.2 hhit
    obtain ⟨hok_wv, sw, hst_wv, hfr_w, hm_w, hhdr_w, hpar_w, hhash_w, hbelow_w, hcpl_w⟩ :=
      StepOk.onPort_frame hs hL hpre_wv
        (validProg_compWritePhysValGen hpre_wv ⟨hs.wf, Nat.zero_le _⟩)
        hfr_wv hcost_wv hsplit.root_hdr hsplit.params_stored hsplit.hash_rep hcpl'
    rw [← hm_w] at hgm_wv
    rw [ite_eq_left hhit]
    refine ⟨⟨hok_sr, hfit1, hok_wv⟩, sw, _, none,
      hst_sr.bind (StepOk.ite_pos hhit
        (hst_wv.bind (StepOk.pure hst_wv.ok (hfr_w.le.trans hL) none))),
      rfl, hn'_eq.symm ▸ (hfr_w.trans hfr),
      ⟨hn'_eq.symm ▸ hhdr_w, hpar_w, hhash_w, rfl, hvals', s_fix', hinv',
        (congrArg (totalSlots N) hgm_wv).trans (htot.trans hn'_eq.symm), hcpl_w⟩, hbelow_w, ?_⟩
    dsimp only [sPot, sProbe, sMem] at hgm_wv ⊢
    rw [hgm_wv]
    omega
  · have hn'_eq : n' = n + 1 := (Dictionary.card_dom_insert_eq_of_eq_none
      (Option.not_isSome_iff_eq_none.mp (mt hf_iff.mpr hhit)) v).trans
      (congrArg (· + 1) hsplit.card_eq)
    have hev_n' : EpochValid U n' N := hev'
    obtain ⟨hn_lt_N, _, _⟩ := epochValid_iff_capacity_bounds.mp (hn'_eq ▸ hev_n')
    have hpeak_eq : inEpochPeakWords V w N n s_abs (.insert u v) =
        compactedEpochWords U V w N (n + 1) := by
      change compactedEpochWords U V w N (max n n') = _
      rw [hn'_eq, max_eq_right (Nat.le_succ n)]
    obtain ⟨hsafe_m, s', Cm, hstep_m, hfr_m, hsplit_m, hbelow_m, hcost_m⟩ :=
      inEpochInsertMiss_spec u v hs hn hn_lt_N henv hL (hpeak_eq ▸ hL_peak)
        (hpeak_eq ▸ hfit_peak) hsplit hinv htot hcpl hfr hval_op.2 hvals' hn'_eq hhit
    rw [ite_eq_right hhit]
    exact ⟨⟨hok_sr, hfit1, hsafe_m⟩, s', _, none, hst_sr.bind (StepOk.ite_neg hhit hstep_m),
      rfl, hn'_eq.symm ▸ hfr_m, hn'_eq.symm ▸ hsplit_m, hbelow_m, by
        dsimp only [sProbe]
        omega⟩

private theorem inEpochDeleteHit_spec {U V w N n n_init base L : ℕ}
    {θ : QuotHashSeed U N} {s_abs' : Dictionary.State U} {s_fix' : Memory.State} {s : SStore}
    (hs : StoreOk w s) (hn : 0 < n) (hn'_pos : 0 < n - 1)
    (hcard' : (Dictionary.dom s_abs').card = n - 1)
    (hvals' : Dictionary.ValuesBounded V s_abs')
    (hev : EpochValid U n N)
    (hw : 0 < w) (hNU : N ≤ U) (hltU : U < 2 ^ w) (hleV : V ≤ 2 ^ w)
    (hL : (s ()).frontier ≤ L)
    (hhdr : RootHeaderValid U V w N n n_init base (s ()).mem)
    (hpar : EpochParamsStored U V w N base (s ()).mem)
    (hhash : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ (s ()).mem)
    (hinv' : DictStateInv U V (ghostW w) N 0 θ s_abs' s_fix')
    (hcpl : FixedCoupled base (base + offCompItems U w N) U V w N s_fix' (sMem s))
    (hfr : (s ()).frontier = base + compactedEpochWords U V w N n) :
    let cp := mkCompParams U V w N
    (OnPortOk w s (compShrinkDeltaGenProg (cp, n)) (CompShrinkDeltaPre w (cp, n) (sMem s)) ∧
      Fits w (base + 6) ∧ 1 ≤ n) ∧
    ∃ (s' : SStore) (C : ℕ),
      StepOk (α := Option ℕ) w (do
        let k ← Store.onPort () sCanWrite (compShrinkDeltaGenProg (cp, n))
        Store.shrinkBy () sCanShrink k
        Store.write () sCanWrite (base + 6) (n - 1)
        pure none) s L C none s' ∧
      (s' ()).frontier = base + compactedEpochWords U V w N (n - 1) ∧
      CompactedSplitRep base (base + offCompItems U w N) U V w N (n - 1) n_init θ s_abs'
        (sMem s') ∧
      (∀ addr < base, (s' ()).mem addr = (s ()).mem addr) ∧
      compGmAt base U w N (s' ()).mem = compGmAt base U w N (s ()).mem ∧
      C ≤ 3 := by
  have h8 : 8 ≤ compactedEpochWords U V w N n := eight_le_compactedEpochWords U V w N n
  have h8' : 8 ≤ compactedEpochWords U V w N (n - 1) :=
    eight_le_compactedEpochWords U V w N (n - 1)
  have hce_n : compactedEpochWords U V w N n =
      offCompItems U w N + compactedItemWords U V w N n := ite_eq_right hn.ne'
  have hce_n' : compactedEpochWords U V w N (n - 1) =
      offCompItems U w N + compactedItemWords U V w N (n - 1) := ite_eq_right hn'_pos.ne'
  have hpre_sd : CompShrinkDeltaPre w (mkCompParams U V w N, n) (sMem s) :=
    ⟨U, V, N, hw, hn, hNU, hltU, hleV, rfl,
      fits_four_add_compactedItemWords hn (hfr ▸ hs.frontier_fits)⟩
  obtain ⟨hok_sd, hst_sd⟩ := StepOk.onPort_ro (C := 0) hs hL hpre_sd
    (validProg_compShrinkDeltaGen _ _ ⟨hs.wf, Nat.zero_le _⟩)
    (clientState_compShrinkDeltaGenProg _ _)
    (clientResult_compShrinkDeltaGenProg hw (sMem s))
    (memoryCost_compShrinkDeltaGenProg _ _).le
  set Δ := compactedItemWords U V w N n - compactedItemWords U V w N (n - 1)
  have hΔ_le2 : Δ ≤ 2 := by
    have hn_eq : n = (n - 1) + 1 := by omega
    dsimp only [Δ]
    conv_lhs => rw [hn_eq]
    exact compactedItemWords_succ_sub_le_two hw hltU.le hleV
  have hm_iw := compactedItemWords_mono (U := U) (V := V) (w := w) (N := N) (Nat.sub_le n 1)
  have hΔ_eq : Δ = compactedItemWords U V w N n - compactedItemWords U V w N (n - 1) := rfl
  have hfr_s : (s ()).frontier - Δ = base + compactedEpochWords U V w N (n - 1) := by omega
  have hst_sh := StepOk.shrinkBy hs hL (k := Δ) (by omega)
  set ssh := sUpd s ((s ()).frontier - Δ) (clear (s ()).mem ((s ()).frontier - Δ) Δ)
  have hL_sh : (s ()).frontier - Δ ≤ L := (Nat.sub_le _ _).trans hL
  have hclr_below : ∀ a < base + compactedEpochWords U V w N (n - 1),
      (ssh ()).mem a = (s ()).mem a := fun a ha =>
    clear_of_not_owns (show ¬((s ()).frontier - Δ ≤ a ∧ a < (s ()).frontier - Δ + Δ) by omega)
  have hfr_sh : CompOpFrame base (base + offCompItems U w N) U V w N n
      (sMem s) ⟨(ssh ()).mem, (s ()).frontier⟩ :=
    ⟨rfl, fun a _ hi =>
      clear_of_not_owns (show ¬((s ()).frontier - Δ ≤ a ∧ a < (s ()).frontier - Δ + Δ) by omega)⟩
  obtain ⟨hhdr_s, hpar_s, hhash_s, _⟩ := hdr_params_hash_of_opFrame hhdr hpar hhash hfr_sh
  obtain ⟨hlm, hgm, htd, hdt⟩ := compMeta_congr (metaBase := base) (U := U) (N := N)
    hw fun a _ ha => hclr_below a (by omega)
  have htot' : epochTotalSlots N (compGmAt base U w N (s ()).mem) = n - 1 := by
    change totalSlots N (compGmAt base U w N (s ()).mem) = n - 1
    rw [hcpl.gm_eq]
    exact hinv'.htot.trans hcard'
  have hcpl_s : FixedCoupled base (base + offCompItems U w N) U V w N s_fix' (sMem ssh) :=
    hcpl.of_views_eq htot' hlm hgm htd hdt
      (compQuotAt_congr (itemBase := base + offCompItems U w N) (U := U) (V := V)
        (N := N) (n := n - 1) hw fun a ha => hclr_below a (by omega))
      (compValAt_congr (itemBase := base + offCompItems U w N) (U := U) (V := V)
        (N := N) (n := n - 1) hw fun a ha => hclr_below a (by omega))
  obtain ⟨hnN, _, _⟩ := epochValid_iff_capacity_bounds.mp hev
  have hst_wr := StepOk.write hst_sh.ok (a := base + 6) (v := n - 1) hL_sh
    (show base + 6 < (s ()).frontier - Δ by omega) (lt_of_le_of_lt (by omega) hltU)
  obtain ⟨hsplit_y, hgm_y⟩ := update_hdr_n_preserves_split (n_new := n - 1)
    hw hhdr_s hpar_s hhash_s hcard' hvals' hinv' hcpl_s
  exact ⟨⟨hok_sd, lt_of_le_of_lt (by omega) hs.frontier_fits, hn⟩, _, _,
    hst_sd.bind (hst_sh.bind (hst_wr.bind (StepOk.pure hst_wr.ok hL_sh none))),
    hfr_s, hsplit_y,
    fun addr haddr => (Function.update_of_ne (by omega) _ _).trans
      (hclr_below addr (Nat.lt_add_right _ haddr)),
    hgm_y.trans hgm, by omega⟩

private theorem inEpochDeleteBody_spec {U V w N n n_init base L : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) {s : SStore}
    (hs : StoreOk w s) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs (.delete u))
    (hfr : (s ()).frontier = base + compactedEpochWords U V w N n)
    (hL : (s ()).frontier ≤ L)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      (sMem s)) :
    let d : DeleteArg := ((((mkCompParams U V w N, (base, base + offCompItems U w N)),
      (u.val, hValOfSeed U N θ (keyQuotient (bucketBits N) u.val))), n),
      (mkHashParams w (epochQBits U N) (epochHashB N) (totalMicroBits N) 3,
        (base + epochHdrWords, base + offScratch)))
    DeleteBodySafe w d s ∧
      ActiveStorePost V w N n_init base L 45592 θ s_abs (.delete u) (inEpochDeleteBody d) s := by
  dsimp only [ActiveStorePost, Dynamic.spec, opKey, DeleteBodySafe, sRes, sNext]
  set s_abs' := Function.update s_abs u none
  set n' := (Dictionary.dom s_abs').card
  have hvals' : Dictionary.ValuesBounded V s_abs' := Dynamic.valuesBounded_delete hsplit.vals_lt u
  obtain ⟨henv, hfit_off, hfit1⟩ := compEpochEnv_of_store hs hn hev hfr hsplit
  obtain ⟨s_fix, hinv, htot, hcpl⟩ := hsplit.coupled
  obtain ⟨found0, j0, p0, ql0, hres0, _, hpre_p, hst_p, hql_lt, _⟩ :=
    compDeleteWithHashGenProg_dict_spec (s_mid := sMem s)
      henv hfit_off hinv hcpl htot.le rfl (fun _ _ => rfl) u
  obtain ⟨hok_p, hstep_p⟩ := StepOk.onPort_ro hs hL hpre_p
    (validProg_compDeletePrepWithHashGen hpre_p ⟨hs.wf, Nat.zero_le _⟩) hst_p hres0 le_rfl
  obtain ⟨hok_h2, s_mid, hstep_h2, hfr_mid, hsplit_mid, hout_mid⟩ :=
    evalHash_step hs hn hev hfr hL hsplit hql_lt
  have hlm : epochHdrWords ≤ offCompLM U w N := Nat.le_add_right _ _
  obtain ⟨found, j_del, phys_del, q_last, hres_p, hf_iff, _, _, _,
      hpre_f, hfr_f, ⟨s_fix', hinv', hcpl'⟩, hcost_del⟩ :=
    compDeleteWithHashGenProg_dict_spec (s_mid := sMem s_mid) henv hfit_off hinv hcpl htot.le
      hfr_mid (fun a ha => hout_mid a (Or.inr (by omega))) u
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ :
      ((found = found0 ∧ j_del = j0) ∧ phys_del = p0) ∧ q_last = ql0 := by
    simpa only [Prod.mk.injEq] using hres_p.symm.trans hres0
  obtain ⟨hok_f, s_fin, hstep_f, hfr_fe, hm_f, hhdr_f, hpar_f, hhash_f, hbelow_f, hcpl_f⟩ :=
    StepOk.onPort_frame hstep_h2.ok (hfr_mid.le.trans hL) hpre_f
      (validProg_compDeleteFinishWithHashGen hpre_f ⟨hstep_h2.ok.wf, Nat.zero_le _⟩)
      hfr_f le_rfl hsplit_mid.root_hdr hsplit_mid.params_stored hsplit_mid.hash_rep hcpl'
  have hL_f : (s_fin ()).frontier ≤ L := hfr_fe.le.trans (hfr_mid.le.trans hL)
  have hff_f := hfr_fe.trans (hfr_mid.trans hfr)
  have hbelow0 : ∀ a < base, (s_fin ()).mem a = (s ()).mem a := fun a ha =>
    (hbelow_f a ha).trans (hout_mid a (Or.inl (Nat.lt_add_right offScratch ha)))
  rw [← hm_f] at hcost_del
  simp only [hstep_p.res, hstep_p.state, hstep_h2.res, hstep_h2.state, hstep_f.state, sbFound]
  by_cases hhit : found = 1
  · have hn'_eq : n' = n - 1 :=
      (Dynamic.card_dom_delete_eq_of_isSome (hf_iff.mp hhit)).trans (by rw [hsplit.card_eq])
    obtain ⟨hnN, _, _⟩ := epochValid_iff_capacity_bounds.mp hev
    obtain ⟨_, hNn', _⟩ := epochValid_iff_capacity_bounds.mp (show EpochValid U n' N from hval.2)
    obtain ⟨hsafe_h, s', Ch, hstep_h, hfr_h, hsplit_h, hbelow_h, hgm_h, hCh⟩ :=
      inEpochDeleteHit_spec hstep_f.ok hn (by omega) hn'_eq hvals' hev henv.pos_w henv.le_U
        henv.lt_pow_U henv.le_pow_V hL_f hhdr_f hpar_f hhash_f hinv' hcpl_f hff_f
    rw [ite_eq_left hhit]
    refine ⟨⟨hok_p, hok_h2, hok_f, hfit1, hsafe_h⟩, s', _, none,
      hstep_p.bind (hstep_h2.bind (hstep_f.bind (StepOk.ite_pos hhit hstep_h))),
      rfl, hn'_eq.symm ▸ hfr_h, hn'_eq.symm ▸ hsplit_h,
      fun a ha => (hbelow_h a ha).trans (hbelow0 a ha), ?_⟩
    dsimp only [sPot, sProbe, sMem] at hcost_del ⊢
    rw [hgm_h]
    omega
  · have hn'_eq : n' = n := (Dynamic.card_dom_delete_eq_of_eq_none
      (Option.not_isSome_iff_eq_none.mp (mt hf_iff.mpr hhit))).trans hsplit.card_eq
    have htot_f := (congrArg (totalSlots N) hcpl_f.gm_eq).trans hinv'.htot
    rw [ite_eq_right hhit]
    refine ⟨⟨hok_p, hok_h2, hok_f, hfit1, trivial⟩, s_fin, _, none,
      hstep_p.bind (hstep_h2.bind (hstep_f.bind (StepOk.ite_neg hhit
        (StepOk.pure hstep_f.ok hL_f none)))),
      rfl, hn'_eq.symm ▸ hff_f,
      ⟨hn'_eq.symm ▸ hhdr_f, hpar_f, hhash_f, rfl, hvals', s_fix', hinv', htot_f, hcpl_f⟩,
      hbelow0, ?_⟩
    dsimp only [sPot, sProbe, sMem] at hcost_del ⊢
    omega

private theorem inEpochBranch_spec {U V w N n n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (o : Dynamic.Op U)
    {regs : Fin rEpoch → ℕ} {s : SStore}
    (hs : StoreOk w s) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs o)
    (hfr : (s ()).frontier = base + compactedEpochWords U V w N n)
    (hL : (s ()).frontier ≤ base + inEpochPeakWords V w N n s_abs o)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o))
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      (sMem s))
    (harg : argMatch base o regs) :
    let hp := mkHashParams w (epochQBits U N) (epochHashB N) (totalMicroBits N) 3
    let d_kh : KeyHashArg := ((mkCompParams U V w N, (base, base + offCompItems U w N)),
      ((opKey o).val, hValOfSeed U N θ (keyQuotient (bucketBits N) (opKey o).val)))
    let tag := regs rTag
    let v := regs rArgV
    (if tag = 0 then
        OnPortOk w s (compQueryWithHashGenProg d_kh) (CompQueryWithHashPre w d_kh (sMem s))
      else
        Fits w 1 ∧
        if tag = 1 then InsertBodySafe w (d_kh, (n, v)) s
        else DeleteBodySafe w ((d_kh, n), (hp, (base + epochHdrWords, base + offScratch))) s) ∧
    ActiveStorePost V w N n_init base (base + inEpochPeakWords V w N n s_abs o) 45592 θ s_abs o
      (if tag = 0 then Store.onPort () sCanWrite (compQueryWithHashGenProg d_kh)
       else if tag = 1 then inEpochInsertBody (d_kh, (n, v))
       else inEpochDeleteBody ((d_kh, n), (hp, (base + epochHdrWords, base + offScratch)))) s := by
  obtain ⟨henv, hfit_off, hfit1⟩ := compEpochEnv_of_store hs hn hev hfr hsplit
  cases o with
  | query u =>
    obtain ⟨_, htag, _⟩ := harg
    dsimp only [opKey]
    rw [htag, ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨s_fix, hinv, htot, hcpl⟩ := hsplit.coupled
    obtain ⟨hpre_q, hst_q, hres_q, hcost_q⟩ :=
      compQueryWithHashGenProg_dict_spec henv hfit_off hinv hcpl htot.le u
    obtain ⟨hok_q, hstep_q⟩ := StepOk.onPort_ro hs hL hpre_q
      (validProg_compQueryWithHashGen hpre_q ⟨hs.wf, Nat.zero_le _⟩) hst_q hres_q hcost_q
    refine ⟨hok_q, s, _, s_abs u, hstep_q, rfl,
      hsplit.card_eq.symm ▸ hfr, hsplit.card_eq.symm ▸ hsplit, fun _ _ => rfl, by
        dsimp only [sProbe, opKey]
        omega⟩
  | insert u v =>
    obtain ⟨_, htag, _, hv⟩ := harg
    dsimp only [opKey]
    rw [htag, hv, ite_eq_right (show (1 : ℕ) ≠ 0 by decide), ite_eq_left rfl,
      ite_eq_right (show (1 : ℕ) ≠ 0 by decide), ite_eq_left rfl]
    obtain ⟨hsafe, hpost⟩ :=
      inEpochInsertBody_spec u v hs hn hev hval hfr hL le_rfl hfit hsplit
    exact ⟨⟨hfit1, hsafe⟩, hpost⟩
  | delete u =>
    obtain ⟨_, htag, _⟩ := harg
    dsimp only [opKey]
    rw [htag, ite_eq_right (show (2 : ℕ) ≠ 0 by decide),
      ite_eq_right (show (2 : ℕ) ≠ 1 by decide), ite_eq_right (show (2 : ℕ) ≠ 0 by decide),
      ite_eq_right (show (2 : ℕ) ≠ 1 by decide)]
    obtain ⟨hsafe, hpost⟩ := inEpochDeleteBody_spec u hs hn hev hval hfr hL hsplit
    exact ⟨⟨hfit1, hsafe⟩, hpost⟩

attribute [local irreducible] loadBlockProg

private theorem inEpochOp_assemble {w L base tag u v n offItems q hq C_br : ℕ}
    {s s₄ s' : SStore} {hp : HashParams} {cp : CompParams} {d_kh : KeyHashArg} {res : Option ℕ}
    (hs : StoreOk w s) (hL : (s ()).frontier ≤ L) (h225 : base + 225 ≤ (s ()).frontier)
    (hn : n ≠ 0) (hcnt : (s ()).mem (base + 6) = n)
    (hhp_eq : ∀ i : Fin 19, (s ()).mem (base + offHashParams + i.val) = hp i)
    (hcp_eq : ∀ i : Fin 36, (s ()).mem (base + offCompParams + i.val) = cp i)
    (hoff : cpOffItems cp = offItems) (hfit_off : Fits w (base + offItems))
    (hok_eq : OnPortOk w s (compExtractQuotGenProg (cp, u))
      (CompExtractQuotPre w (cp, u) (sMem s)))
    (heq : StepOk w (Store.onPort () sCanWrite (compExtractQuotGenProg (cp, u))) s L 0 q s)
    (hok_h : OnPortOk w s (evalHashGenProg (hp, base + epochHdrWords, base + offScratch, q))
      (EvalHashGenPre w (hp, base + epochHdrWords, base + offScratch, q) (sMem s)))
    (hh : StepOk w
      (Store.onPort () sCanWrite
        (evalHashGenProg (hp, base + epochHdrWords, base + offScratch, q)))
      s L 45151 hq s₄)
    (hd : d_kh = ((cp, (base, base + offItems)), (u, hq)))
    (hsafe_br :
      if tag = 0 then
        OnPortOk w s₄ (compQueryWithHashGenProg d_kh) (CompQueryWithHashPre w d_kh (sMem s₄))
      else
        Fits w 1 ∧
        if tag = 1 then InsertBodySafe w (d_kh, (n, v)) s₄
        else DeleteBodySafe w ((d_kh, n), (hp, (base + epochHdrWords, base + offScratch))) s₄)
    (hbr : StepOk w
      (if tag = 0 then Store.onPort () sCanWrite (compQueryWithHashGenProg d_kh)
       else if tag = 1 then inEpochInsertBody (d_kh, (n, v))
       else inEpochDeleteBody ((d_kh, n), (hp, (base + epochHdrWords, base + offScratch))))
      s₄ L C_br res s') :
    InEpochOpSafe w ((base, tag), (u, v)) s ∧
      StepOk w (inEpochOpProg ((base, tag), (u, v))) s L (45207 + C_br) res s' := by
  subst d_kh offItems
  have hle : ∀ k ≤ 225, base + k ≤ (s ()).frontier :=
    fun _ hk => Nat.le_trans (Nat.add_le_add_left hk base) h225
  have hlt6 : base + 6 < (s ()).frontier :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 6 < 225) base) h225
  have h63 : base + 63 ≤ (s ()).frontier := hle 63 (by decide)
  have hhp_le : base + offHashParams + 19 ≤ (s ()).frontier :=
    Nat.le_trans (Nat.le_of_eq (Nat.add_assoc base 8 19)) (hle 27 (by decide))
  have hcp_le : base + offCompParams + 36 ≤ (s ()).frontier :=
    Nat.le_trans (Nat.le_of_eq (Nat.add_assoc base 27 36)) h63
  have hstep_n := StepOk.read hs hL hlt6 hcnt
  obtain ⟨hhp0, _⟩ :=
    loadBlockProg_step (startOff := offHashParams) (base := base) hs hL 19 hhp_le
  have hhp : StepOk w (loadHpProg base) s L 19 hp s :=
    ⟨hhp0.valid, hhp0.res.trans (funext hhp_eq), hhp0.state, hhp0.cost, hhp0.peak, hhp0.ok⟩
  obtain ⟨hcp0, _⟩ :=
    loadBlockProg_step (startOff := offCompParams) (base := base) hs hL 36 hcp_le
  have hcp : StepOk w (loadCpProg base) s L 36 cp s :=
    ⟨hcp0.valid, hcp0.res.trans (funext hcp_eq), hcp0.state, hcp0.cost, hcp0.peak, hcp0.ok⟩
  refine ⟨?_, ?_⟩
  · dsimp only [InEpochOpSafe, sRes, sNext]
    rw [hcnt, ite_eq_right hn, hhp.res, hhp.state, hcp.res, hcp.state,
      heq.res, heq.state, hh.res, hh.state]
    exact ⟨lt_of_le_of_lt hlt6.le hs.frontier_fits,
      ⟨hs.width_eq, hs.frontier_fits, hhp_le⟩,
      ⟨hs.width_eq, hs.frontier_fits, hcp_le⟩,
      hfit_off, lt_of_le_of_lt h225 hs.frontier_fits,
      lt_of_le_of_lt h63 hs.frontier_fits, hok_eq, hok_h, hsafe_br⟩
  · have hst : StepOk w (inEpochOpProg ((base, tag), (u, v))) s L
        (1 + (19 + (36 + (0 + (0 + (0 + (0 + (45151 + C_br)))))))) res s' :=
      hstep_n.bind (StepOk.ite_neg hn (hhp.bind (hcp.bind
        ((StepOk.pure hs hL (base + cpOffItems cp)).bind
          ((StepOk.pure hs hL (base + epochHdrWords)).bind
            ((StepOk.pure hs hL (base + offScratch)).bind (heq.bind (hh.bind hbr))))))))
    exact ⟨hst.valid, hst.res, hst.state,
      hst.cost.trans_eq (by simp only [Nat.zero_add, ← Nat.add_assoc]), hst.peak, hst.ok⟩

private theorem inEpochOp_active_spec {U V w N n n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (o : Dynamic.Op U)
    {regs : Fin rEpoch → ℕ} {s : SStore}
    (hs : StoreOk w s) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs o)
    (hfr : (s ()).frontier = base + compactedEpochWords U V w N n)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      (sMem s))
    (harg : argMatch base o regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    InEpochOpSafe w ((base, regs rTag), (regs rArgU, regs rArgV)) s ∧
      ActiveStorePost V w N n_init base (base + inEpochPeakWords V w N n s_abs o) 90799 θ s_abs o
        (inEpochOpProg ((base, regs rTag), (regs rArgU, regs rArgV))) s := by
  set L := base + inEpochPeakWords V w N n s_abs o
  have hL : (s ()).frontier ≤ L := hfr.symm ▸
    Nat.add_le_add_left (compactedEpochWords_mono (le_max_left _ _)) base
  obtain ⟨henv, hfit_off, _⟩ := compEpochEnv_of_store hs hn hev hfr hsplit
  have hfr_pos : (s ()).frontier = base + offCompItems U w N + compactedItemWords U V w N n := by
    simp only [hfr, compactedEpochWords, ite_eq_right hn.ne', Nat.add_assoc]
  have h225 : base + 225 ≤ (s ()).frontier :=
    Nat.le_trans (Nat.add_le_add_left (le_offCompItems_225 U w N) base)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hfr_pos.symm))
  have hu_eq : regs rArgU = (opKey o).val := by
    cases o with
    | insert _ _ => exact harg.2.2.1
    | query _ | delete _ => exact harg.2.2
  have hcp_fit := fits_mkCompParams (U := U) (V := V) (w := w) (N := N)
    henv.pos_w henv.le_U henv.lt_pow_U henv.le_pow_V hfit_off
  have hpre_eq : CompExtractQuotPre w (mkCompParams U V w N, (opKey o).val) (sMem s) :=
    ⟨(opKey o).isLt.trans henv.lt_pow_U, hcp_fit ⟨20, by decide⟩⟩
  obtain ⟨hok_eq, hstep_eq⟩ := StepOk.onPort_ro (C := 0) hs hL hpre_eq
    (validProg_compExtractQuotGen _ _ ⟨hs.wf, Nat.zero_le _⟩)
    (clientState_compExtractQuotGenProg _ _)
    (clientResult_compExtractQuotGenProg U V w N (opKey o).val (sMem s))
    (memoryCost_compExtractQuotGenProg _ _).le
  obtain ⟨hok_h, s₄, hstep_h, hfr₄, hsplit₄, hout₄⟩ :=
    evalHash_step hs hn hev hfr hL hsplit
      (keyQuotient_lt_two_pow_quotientBits henv.le_U (opKey o).isLt)
  obtain ⟨hsafe_br, s', C_br, res, hstep_br, hres_q, hfr', hsplit', hbelow', hcost_br⟩ :=
    inEpochBranch_spec o hstep_h.ok hn hev hval (hfr₄.trans hfr) (hfr₄.le.trans hL)
      hfit hsplit₄ harg
  obtain ⟨hsafe, hstep⟩ := inEpochOp_assemble hs hL h225 hn.ne' hsplit.root_hdr.hdr_n
    hsplit.params_stored.hp_eq hsplit.params_stored.cp_eq (cpOffItems_mk U V w N) hfit_off
    hok_eq hstep_eq hok_h hstep_h rfl hsafe_br hstep_br
  have hgm₄ := compGmAt_eq_of_scratch_mod (U := U) (N := N) henv.pos_w hout₄
  have hpot : sPot U w N base s₄ = sPot U w N base s :=
    congrArg (fun g => 98 * slotPotential N g) hgm₄
  rw [hpot] at hcost_br
  have hsum := Nat.add_le_add_left hcost_br 45207
  rw [hu_eq]
  refine ⟨hsafe, s', 45207 + C_br, res, hstep, hres_q, hfr', hsplit',
    fun a ha => (hbelow' a ha).trans (hout₄ a (Or.inl (Nat.lt_add_right offScratch ha))), ?_⟩
  rwa [← Nat.add_assoc, ← Nat.add_assoc 45207, Nat.add_left_comm 45207] at hsum

/-! ## Section 5: Main Operational Execution, `1 · OPT` `PeakFrontierLe`, and `O(1)` Expectation -/

/-- **Active-Epoch Seeded Operational Execution (`inEpochOpCode_active_exec`):**
For any active epoch (`0 < n`, latent seed `θ : QuotHashSeed U N`) and any `o : Dynamic.Op U`
satisfying `InEpochValid V N s_abs o`, `inEpochOpCode` executes deterministically in `steps`
instructions, keeps the hardware frontier `≤ base + inEpochPeakWords V w N n s_abs o` at every
step, decodes the exact `Dynamic.spec` result, preserves `CompactedSplitRep` at the **same** latent
seed `θ`, preserves `rBase` and caller memory `< base`, and satisfies the potential-amortized step
bound `steps + Φ(y) ≤ Φ(x) + inEpochBaseCharge + (12 * inEpochFactor) * probeExcess`. -/
theorem inEpochOpCode_active_exec {U V w N n n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : SData rEpoch}
    (hx : SingleBounded w x) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs o)
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (harg : argMatch base o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
    let n' := (Dictionary.dom s_abs').card
    ∃ (y : SData rEpoch) (steps : ℕ),
      SingleExec w (base + inEpochPeakWords V w N n s_abs o) inEpochOpCode x steps (· = y) ∧
      decode o y.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
      SingleBounded w y ∧
      y.frontier = base + compactedEpochWords U V w N n' ∧
      CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs'
        ⟨y.mem, y.frontier⟩ ∧
      y.regs rBase = base ∧
      (∀ addr < base, y.mem addr = x.mem addr) ∧
      steps + inEpochPotential U w N base y ≤
        inEpochPotential U w N base x + inEpochBaseCharge +
          (12 * inEpochFactor) *
            probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
              (Dictionary.dom s_abs) (opKey o) := by
  have hbase : x.regs rBase = base := by cases o <;> exact harg.1
  have hs : StoreOk w x.addressSpaces := ⟨hx.bdd.2 (), hx.width_eq, hx.frontier_fits⟩
  obtain ⟨hsafe, s', C, res, hstep, hres_q, hfr', hsplit', hbelow, hcost⟩ :=
    inEpochOp_active_spec o hs hn hev hval hfr hsplit harg hfit
  obtain ⟨y, hex, hyb, hys, hy_base, ho0, ho1⟩ :=
    inEpochOpCode_of_step hx hbase hsafe hstep
  subst s'
  have hdec : decode o y.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 := by
    rw [hres_q] at ho0 ho1
    cases o with
    | query u => exact decode_query_optionWords u (s_abs u) y.regs ho0 ho1
    | insert u v => exact (decode_none_unit ho0 ho1).1 u v
    | delete u => exact (decode_none_unit ho0 ho1).2 u
  have hmul := Nat.mul_le_mul_left inEpochFactor hcost
  refine ⟨y, _, hex, hdec, hyb, hfr', hsplit', hy_base, hbelow, ?_⟩
  unfold inEpochPotential inEpochBaseCharge
  dsimp only [SData.mem, sPot, sProbe] at hmul ⊢
  simp only [mul_add, mul_one, factor_mul_const_mul] at hmul ⊢
  omega

/-- **In-Epoch Compacted Representation Execution (`inEpochOpCode_exec`):**
For every resting `CompactedRep U V w N n n_init base s_abs x` (both `n = 0` and `0 < n`) and every
`o : Dynamic.Op U` satisfying `InEpochValid V N s_abs o`, `inEpochOpCode` executes without faulting
under peak hardware frontier `base + inEpochPeakWords V w N n s_abs o`, returns the `Dynamic.spec`
output via `decode o`, and preserves `CompactedRep`, `rBase`, and caller memory `< base`. -/
theorem inEpochOpCode_exec {U V w N n n_init base : ℕ}
    {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : SData rEpoch}
    (hrep : CompactedRep U V w N n n_init base s_abs x)
    (hval : InEpochValid V N s_abs o)
    (harg : argMatch base o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
    let n' := (Dictionary.dom s_abs').card
    ∃ (y : SData rEpoch) (steps : ℕ),
      SingleExec w (base + inEpochPeakWords V w N n s_abs o) inEpochOpCode x steps (· = y) ∧
      decode o y.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
      CompactedRep U V w N n' n_init base s_abs' y ∧
      y.regs rBase = base ∧
      (∀ addr < base, y.mem addr = x.mem addr) := by
  intro s_abs' n'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hN0 : N = 0 := by rcases hrep.epoch_inv with ⟨_, hN0⟩ | ⟨h1, _, _, _⟩ <;> omega
    subst hN0
    have hs_none : ∀ u : Fin U, s_abs u = none := fun u => by
      by_contra hne
      exact Finset.notMem_empty u ((Finset.card_eq_zero.mp hrep.card_eq) ▸
        Dictionary.mem_dom_iff_isSome.mpr (Option.ne_none_iff_isSome.mp hne))
    set L_peak := base + inEpochPeakWords V w 0 0 s_abs o
    have hfr0 := hrep.frontier_eq
    have hL : x.frontier ≤ L_peak := hfr0.symm ▸
      Nat.add_le_add_left (compactedEpochWords_mono (Nat.zero_le _)) base
    have h8 := eight_le_compactedEpochWords U V w 0 0
    have hlt6 : base + 6 < x.frontier := by omega
    have hcnt : (x.addressSpaces ()).mem (base + 6) = 0 := hrep.root_hdr.hdr_n
    have hs0 : StoreOk w x.addressSpaces :=
      ⟨hrep.bounded.bdd.2 (), hrep.bounded.width_eq, hrep.bounded.frontier_fits⟩
    have hsafe0 : InEpochOpSafe w ((base, x.regs rTag), (x.regs rArgU, x.regs rArgV))
        x.addressSpaces := by
      dsimp only [InEpochOpSafe]
      rw [hcnt, ite_eq_left rfl]
      exact ⟨lt_of_le_of_lt hlt6.le hrep.bounded.frontier_fits, trivial⟩
    have hstep0 : StepOk w (inEpochOpProg ((base, x.regs rTag), (x.regs rArgU, x.regs rArgV)))
        x.addressSpaces L_peak 1 none x.addressSpaces :=
      (StepOk.read hs0 hL hlt6 hcnt).bind (C₂ := 0) (StepOk.ite_pos rfl (StepOk.pure hs0 hL none))
    obtain ⟨y, hex, hyb, hys, hy_base, ho0, ho1⟩ :=
      inEpochOpCode_of_step hrep.bounded (by cases o <;> exact harg.1) hsafe0 hstep0
    have hyf : y.frontier = x.frontier := congrArg (fun s => (s ()).frontier) hys
    have hym : y.mem = x.mem := congrArg (fun s => (s ()).mem) hys
    have hy_rep : CompactedRep U V w 0 0 n_init base s_abs y :=
      ⟨hyb, hyf.trans hfr0, hym.symm ▸ hrep.root_hdr, hrep.fits_U, hrep.pos_U, hrep.pos_V,
        hrep.card_eq, hrep.vals_lt, hrep.epoch_inv, fun h0 => (Nat.not_lt_zero 0 h0).elim⟩
    cases o with
    | query u =>
      exact ⟨y, _, hex, (decode_query_optionWords u none y.regs ho0 ho1).trans
          (congrArg some (hs_none u).symm),
        by
          rw [show n' = 0 from hrep.card_eq]
          exact hy_rep,
        hy_base, fun addr _ => congrFun hym addr⟩
    | insert u v =>
      exfalso
      have hn'_pos : 1 ≤ n' := Finset.card_pos.mpr
        ⟨u, (Dictionary.dom_insert s_abs u v).symm ▸ Finset.mem_insert_self u _⟩
      obtain ⟨hnN, _, _⟩ := epochValid_iff_capacity_bounds.mp (show EpochValid U n' 0 from hval.2)
      omega
    | delete u =>
      have hs_eq : s_abs' = s_abs := Function.update_eq_self_iff.mpr (hs_none u).symm
      have hn'_eq : n' = 0 :=
        (congrArg (fun d => (Dictionary.dom d).card) hs_eq).trans hrep.card_eq
      exact ⟨y, _, hex, (decode_none_unit ho0 ho1).2 u, by
          rw [hn'_eq, hs_eq]
          exact hy_rep,
        hy_base, fun addr _ => congrFun hym addr⟩
  · obtain ⟨θ, hsplit⟩ := hrep.active_inv hn
    obtain ⟨y, steps, hex, hdec, hyb, hyf, hsplit_y, hy_base, hbelow, _⟩ :=
      inEpochOpCode_active_exec o hrep.bounded hn hrep.epoch_inv hval hrep.frontier_eq
        hsplit harg hfit
    exact ⟨y, steps, hex, hdec, compactedRep_of_split hyb hyf hval.2 hsplit_y, hy_base, hbelow⟩

/-- **In-Epoch Distributional Execution (`inEpochOpCode_codeExecDist`):**
Lifts `inEpochOpCode_exec` directly to `CodeExecDist`, certifying fault-freedom, exact
`CompactedRep` preservation, and `1 · OPT` peak hardware frontier bounded by
`base + Dynamic.succinctWords 1355 441 U V w (max n n')`. -/
theorem inEpochOpCode_codeExecDist {U V w N n n_init base : ℕ}
    {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : SData rEpoch}
    (hrep : CompactedRep U V w N n n_init base s_abs x)
    (hval : InEpochValid V N s_abs o)
    (harg : argMatch base o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
    let n' := (Dictionary.dom s_abs').card
    ∃ (y : SData rEpoch) (steps : ℕ),
      CodeExecDist w inEpochOpCode x
        (fun _ => base + Dynamic.succinctWords 1355 441 U V w (max n n')) steps (PMF.pure y) ∧
      decode o y.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
      CompactedRep U V w N n' n_init base s_abs' y ∧
      y.regs rBase = base ∧
      (∀ addr < base, y.mem addr = x.mem addr) := by
  obtain ⟨hw, _, _⟩ := rootHeaderValid_bounds hrep.bounded hrep.root_hdr
  obtain ⟨y, steps, hex, hdec, hy_rep, hy_base, hbelow⟩ :=
    inEpochOpCode_exec o hrep hval harg hfit
  have hle_succ := Nat.add_le_add_left
    (inEpochPeakWords_le_succinctWords hw hrep.fits_U hrep.pos_U hrep.pos_V hrep.epoch_inv hval)
    base
  exact ⟨y, steps, (CodeExecDist.of_codeExecPeak hex).mono_peak fun _ => hle_succ,
    hdec, hy_rep, hy_base, hbelow⟩

/-- **Stepwise `1 · OPT` Hardware-Frontier Certificate (`inEpochOpCode_peakFrontierLe`):**
Throughout execution of `inEpochOpCode.program` on any valid in-epoch operation, the active
hardware word frontier never exceeds `base + Dynamic.succinctWords 1355 441 U V w (max n n')`. -/
theorem inEpochOpCode_peakFrontierLe {U V w N n n_init base : ℕ}
    {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : SData rEpoch}
    (hrep : CompactedRep U V w N n n_init base s_abs x)
    (hval : InEpochValid V N s_abs o)
    (harg : argMatch base o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    PeakFrontierLe w inEpochOpCode.program ⟨0, x⟩
      (fun _ => base + Dynamic.succinctWords 1355 441 U V w
        (max n (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card)) := by
  obtain ⟨_, _, hex_dist, _, _, _, _⟩ :=
    inEpochOpCode_codeExecDist o hrep hval harg hfit
  exact hex_dist.toExecProgramDist.peakLe

/-- **Uniform-Seed $O(1)$ Expected Amortized In-Epoch Bound (`inEpochOpCode_expected_amortized`):**
For any seed-indexed family `xOf : QuotHashSeed U N → SData rEpoch` representing `s_abs` in an
active epoch (`0 < n`, `EpochValid U n N`, `InEpochValid V N s_abs o`), `inEpochOpCode` transitions
each `xOf θ` to `yOf θ` in `stepsOf θ` instructions with expected amortized cost at most the
parameter-free constant `inEpochCharge` under `PMF.uniformOfFintype (QuotHashSeed U N)`. -/
theorem inEpochOpCode_expected_amortized {U V w N n n_init base : ℕ}
    {s_abs : Dictionary.State U} (o : Dynamic.Op U)
    (xOf : QuotHashSeed U N → SData rEpoch)
    (hn : 0 < n) (hev : EpochValid U n N) (hval : InEpochValid V N s_abs o)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o))
    (hx_bdd : ∀ θ, SingleBounded w (xOf θ))
    (hx_fr : ∀ θ, (xOf θ).frontier = base + compactedEpochWords U V w N n)
    (hx_split : ∀ θ, CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨(xOf θ).mem, (xOf θ).frontier⟩)
    (hx_arg : ∀ θ, argMatch base o (xOf θ).regs) :
    let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
    let n' := (Dictionary.dom s_abs').card
    let μ := PMF.uniformOfFintype (QuotHashSeed U N)
    ∃ (yOf : QuotHashSeed U N → SData rEpoch) (stepsOf : QuotHashSeed U N → ℕ),
      (∀ θ,
        SingleExec w (base + inEpochPeakWords V w N n s_abs o) inEpochOpCode
          (xOf θ) (stepsOf θ) (· = yOf θ) ∧
        decode o (yOf θ).regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
        SingleBounded w (yOf θ) ∧
        (yOf θ).frontier = base + compactedEpochWords U V w N n' ∧
        CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs'
          ⟨(yOf θ).mem, (yOf θ).frontier⟩ ∧
        (yOf θ).regs rBase = base ∧
        (∀ addr < base, (yOf θ).mem addr = (xOf θ).mem addr)) ∧
      (∑' θ, μ θ * ((stepsOf θ + inEpochPotential U w N base (yOf θ) : ℕ) : ℝ≥0∞)) ≤
        (∑' θ, μ θ * (inEpochPotential U w N base (xOf θ) : ℝ≥0∞)) + inEpochCharge := by
  intro s_abs' n' μ
  choose yOf stepsOf hspec using fun θ =>
    inEpochOpCode_active_exec o (hx_bdd θ) hn hev hval (hx_fr θ) (hx_split θ) (hx_arg θ) hfit
  refine ⟨yOf, stepsOf, fun θ => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hspec θ
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨hnN, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
    obtain ⟨θ₀⟩ : Nonempty (QuotHashSeed U N) := inferInstance
    have hpr_le := tsum_uniform_probeExcess_reducedPolyHash_le_five hNU (Dictionary.dom s_abs)
      (opKey o) ((Finset.card_erase_le ..).trans ((hx_split θ₀).card_eq ▸ hnN))
    have hpt : ∀ θ ∈ μ.support,
        ((stepsOf θ + inEpochPotential U w N base (yOf θ) : ℕ) : ℝ≥0∞) ≤
          (inEpochPotential U w N base (xOf θ) : ℝ≥0∞) +
            ((12 * inEpochFactor : ℝ≥0∞) *
              (probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
                (Dictionary.dom s_abs) (opKey o) : ℝ≥0∞) +
              (inEpochBaseCharge : ℝ≥0∞)) := fun θ _ => by
      obtain ⟨_, _, _, _, _, _, _, hle⟩ := hspec θ
      have hc := (Nat.cast_le (α := ℝ≥0∞)).mpr hle
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc ⊢
      rw [add_assoc, add_comm (inEpochBaseCharge : ℝ≥0∞)] at hc
      exact hc
    calc (∑' θ, μ θ * ((stepsOf θ + inEpochPotential U w N base (yOf θ) : ℕ) : ℝ≥0∞))
        ≤ ∑' θ, μ θ * ((inEpochPotential U w N base (xOf θ) : ℝ≥0∞) +
            ((12 * inEpochFactor : ℝ≥0∞) *
              (probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
                (Dictionary.dom s_abs) (opKey o) : ℝ≥0∞) +
              (inEpochBaseCharge : ℝ≥0∞))) :=
          Cslib.Probability.PMF.tsum_mul_mono_support μ hpt
      _ = (∑' θ, μ θ * (inEpochPotential U w N base (xOf θ) : ℝ≥0∞)) +
            ((12 * inEpochFactor : ℝ≥0∞) *
              (∑' θ, μ θ * (probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
                (Dictionary.dom s_abs) (opKey o) : ℝ≥0∞)) +
              (inEpochBaseCharge : ℝ≥0∞)) := by
          simp only [mul_add _ (inEpochPotential U w N base (xOf _) : ℝ≥0∞),
            CompleteLattice.summable.tsum_add CompleteLattice.summable]
          congr 1
          exact Cslib.Probability.PMF.tsum_mul_affine μ _ _ _
      _ ≤ (∑' θ, μ θ * (inEpochPotential U w N base (xOf θ) : ℝ≥0∞)) +
            ((12 * inEpochFactor : ℝ≥0∞) * 5 + (inEpochBaseCharge : ℝ≥0∞)) := by
          gcongr
      _ = (∑' θ, μ θ * (inEpochPotential U w N base (xOf θ) : ℝ≥0∞)) + inEpochCharge := by
          have h60 : (12 * inEpochFactor : ℝ≥0∞) * 5 = (60 : ℝ≥0∞) * inEpochFactor := by
            rw [mul_right_comm]
            exact congrArg (· * (inEpochFactor : ℝ≥0∞)) (by norm_cast)
          rw [inEpochCharge, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h60,
            add_comm (60 * (inEpochFactor : ℝ≥0∞))]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
