/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.AddressSpace.Pack
public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StoreTriple
import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro.Structured
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.AddressSpace.ToFlat
import CslibFrontier.Computability.WordRAM.BoundedExecStore

/-!
# Shared Seven-Port Configuration Loaders and `k = 6` Flat Lowering

Original formalization infrastructure factoring the register layout (`CoreFlatRegs`), read-only
configuration-port loaders (`emitCfgWordsAt`, `loadCfgSliceAt`, `loadCfgWidthCode`), seven-port
decoding (`decodeStoreOf`, `decodeDataOf`, `FlatFrame`), packing round-trip
(`exists_pack_decodeStoreOf`), and signature-parametric `k = 6` flat lowering (`compileToFlat`)
shared by `Layout.Ports` and `Small.Layout.Ports`.

## Main definitions

* `CoreFlatRegs`, `CoreFlatRegs.mkContiguous`: packed-to-flat register layout connecting an
  `r_c`-register seven-port callee through `PackRegs 6 r_c r_p` and `Code.toFlat` into an
  `r'`-register flat machine, together with its canonical contiguous constructor.
* `PackSpec`: witness packaging six prefix ports (`pOf : Fin 6 → ι`), one tail port (`tail : ι`),
  and an injective embedding `toPack : ι → Fin 6 ⊕ Unit`.
* `decodeStoreOf`, `decodeDataOf`, `FlatFrame`: slice projection from flat memory `[0, L)` packed at
  `base` with prefix lengths `lp : Fin 6 → ℕ` to a seven-port store/data, and shared exit-framing
  predicate preserving `[0, base)`, the `6`-word header, read-only non-tail ports, and unused flat
  registers.
* `emitCfgWordsAt`, `loadCfgSliceAt`, `loadCfgWidthCode`: width-free constant-index `cfg` gather
  emitter (`2 * m` steps), `Store.Prog` slice loader reading `[off, off + m)`, and `3`-instruction
  flat prologue loading `w` from `cfg` slot `2` (`base + 8`).
* `compileToFlat`: computable lowering of any fixed-capability seven-port `AddressSpace.Code` via
  `Code.mapPort`, `packWithHeaderAt` (`k = 6`), and `Code.toFlat`.

## Main results

* `emitCfgWordsAt_not_readsWidth`, `emitCfgWordsAt_exec`: width-blindness and `2 * m`-step
  soundness of `emitCfgWordsAt`.
* `loadCfgSliceAt_run`, `loadCfgSliceAt_triple`, `realizes_loadCfgSliceAt`: exact evaluation,
  `Store.StoreTriple`, and zero-work exact-basis realization of `loadCfgSliceAt`.
* `loadCfgWidth_not_readsWidth`, `loadCfgWidth_execMem`, `loadCfgWidth_execStore`:
  width-blindness and `3`-step flat soundness of `loadCfgWidthCode`.
* `exists_pack_decodeStoreOf`: round-trip packing of any bounded width-`w` seven-port store into
  flat memory with a valid `6`-word header.
* `compileToFlat_not_readsWidth`, `compileToFlat_execBounded`, `compileToFlat_execDist`:
  width-blindness, deterministic (`26 + 3 * T` steps), and distributional (`26 + 3 * T` expected
  steps, `RepInv`-coupled along `decodeDataOf`) flat soundness with `FlatFrame`.

## Implementation notes

* Keeping `toPack : ι → Fin 6 ⊕ Unit` explicit in `decodeStoreOf`, `decodeDataOf`, and `FlatFrame`
  allows port-specific aliases to unfold cleanly without unfolding `PackSpec`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.Probability.PMF (RepInv)
open Cslib.WordRAM
open Cslib.WordRAM.AddressSpace
  (CodeExecDist CodeExecPeak HasPackHeaderAt PackExitRelAt PackRegs codeExecDist_tighten_fixed
    codeExecPeak_fixed_eq embedFlat embedFlat_regs_apply embedFlat_regs_of_notMem
    embedPeak_apply_self hasPackHeader_packBank packBank packBank_frontier packDecodeAt packOffset
    packWithHeaderAt packWithHeaderAt_execDist packWithHeaderAt_execPeak
    packWithHeaderAt_not_readsWidth prependBank prependMem prependMem_add prependMem_lt
    slice_packBank_prefix slice_packBank_tail slice_prependBank_add)
open Cslib.WordRAM.RegisterReduce (exactAdditive)
open Cslib.WordRAM.Realization
open Cslib.DataStructure.WordRAM.AddressSpace
open scoped ENNReal

/-! ## Section 1: Register Layout and Seven-Port Decoding -/

/-- Register layout connecting an `r_c`-register seven-port callee through `PackRegs 6 r_c r_p`
(`r_c + 14` slots plus external `rBase0`) and `Code.toFlat` into an `r'`-register flat machine. -/
structure CoreFlatRegs (r_c r_p r' : ℕ) where
  /-- Packed `r_c + 14`-register layout for the six prefix ports and tail port. -/
  pack : PackRegs 6 r_c r_p
  /-- External register holding the runtime base offset `base`. -/
  rBase0 : Fin r_p
  /-- `rBase0` sits outside `pack.slot`. -/
  rBase0_notMem : rBase0 ∉ Set.range pack.slot
  /-- Embedding of the `r_p` packed-caller registers into the flat machine. -/
  rm : Fin r_p → Fin r'
  /-- `rm` is injective. -/
  rm_inj : Function.Injective rm
  /-- Flat register holding the host frontier `L`. -/
  rLen : Fin r'
  /-- `rLen` sits outside `Set.range rm`. -/
  rLen_notMem : rLen ∉ Set.range rm
  /-- Flat register supplying the stored cell width `w` when `Op.addressSpaceWidth` occurs. -/
  rW : Fin r'
  /-- `rW` sits outside `Set.range rm`. -/
  rW_notMem : rW ∉ Set.range rm

/-- Canonical contiguous `CoreFlatRegs` placing the `r_c + 14` packed slots in `[0, r_c + 14)`,
`rBase0` at `r_c + 14`, `rLen` at `r_c + 15`, and `rW` at `r_c + 16`. -/
@[expose] def CoreFlatRegs.mkContiguous (r_c : ℕ) :
    CoreFlatRegs r_c (r_c + 2 * 6 + 2 + 1) (r_c + 2 * 6 + 2 + 1 + 2) where
  pack := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  rBase0 := Fin.last _
  rBase0_notMem := fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi
  rm := Fin.castAdd 2
  rm_inj := Fin.castAdd_injective _ 2
  rLen := ⟨r_c + 2 * 6 + 2 + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (r_c + 2 * 6 + 2 + 1))⟩
  rLen_notMem := fun h => Exists.elim h fun i hi =>
    Nat.ne_of_lt i.isLt (congrArg Fin.val hi)
  rW := ⟨r_c + 2 * 6 + 2 + 1 + 1, Nat.lt_succ_self (r_c + 2 * 6 + 2 + 1 + 1)⟩
  rW_notMem := fun h => Exists.elim h fun i hi =>
    Nat.ne_of_lt (Nat.lt_succ_of_lt i.isLt) (congrArg Fin.val hi)

/-- Witness packaging six prefix ports (`pOf`), one tail port (`tail`), and an injective embedding
`toPack : ι → Fin 6 ⊕ Unit` for `k = 6` packing. -/
structure PackSpec (ι : Type*) where
  /-- Prefix ports occupying slots `0, …, 5`. -/
  pOf : Fin 6 → ι
  /-- Tail port occupying `.inr ()`. -/
  tail : ι
  /-- Embedding into `Fin 6 ⊕ Unit`. -/
  toPack : ι → Fin 6 ⊕ Unit
  /-- Each prefix port maps to `.inl j`. -/
  toPack_pOf : ∀ j : Fin 6, toPack (pOf j) = .inl j
  /-- The tail port maps to `.inr ()`. -/
  toPack_tail : toPack tail = .inr ()
  /-- `toPack` is injective. -/
  toPack_injective : Function.Injective toPack

private theorem PackSpec.eq_pOf {ι : Type*} (pk : PackSpec ι) {p : ι} {j : Fin 6}
    (h : pk.toPack p = .inl j) : p = pk.pOf j :=
  pk.toPack_injective (h.trans (pk.toPack_pOf j).symm)

private theorem PackSpec.eq_tail {ι : Type*} (pk : PackSpec ι) {p : ι}
    (h : pk.toPack p = .inr ()) : p = pk.tail :=
  pk.toPack_injective (h.trans pk.toPack_tail.symm)

/-- Decode seven ports indexed by `toPack : ι → Fin 6 ⊕ Unit` from flat memory `[0, L)` packed at
`base` with prefix lengths `lp`. When `L ≥ base + packOffset lp 6`, each prefix port `j` has
frontier `lp j` and the tail port covers `[base + packOffset lp 6, L)`; when
`L < base + packOffset lp 6`, the tail port is truncated to frontier `0` and `AddressSpace.slice`
likewise truncates any prefix port extending past `L`. -/
@[expose] def decodeStoreOf {ι : Type*} (toPack : ι → Fin 6 ⊕ Unit) (lp : Fin 6 → ℕ)
    (w base L : ℕ) (mem : ℕ → ℕ) : AddressSpaceStore ι :=
  let host := Cslib.WordRAM.AddressSpace.ofMem w L mem
  fun p => match toPack p with
    | .inl j => host.slice (base + packOffset lp j.val) (lp j)
    | .inr () => host.slice (base + packOffset lp 6) (L - (base + packOffset lp 6))

/-- Decode a flat machine state into a seven-port machine state along `rg` and `decodeStoreOf`. -/
abbrev decodeDataOf {ι : Type*} (toPack : ι → Fin 6 ⊕ Unit) {r_c r_p r' : ℕ}
    (lp : Fin 6 → ℕ) (w base L : ℕ) (rg : CoreFlatRegs r_c r_p r')
    (z : Cslib.WordRAM.Data r') : Cslib.WordRAM.AddressSpace.Data ι r_c :=
  ⟨z.regs ∘ rg.rm ∘ rg.pack.regMap, decodeStoreOf toPack lp w base L z.mem⟩

/-- Shared flat exit-framing predicate for `compileToFlat`: boundedness, writes restricted to
`Finset.range L`, preservation of `[0, base)`, the `6`-word header, every read-only non-tail port of
`σ`, and every flat register outside `Set.range (rg.rm ∘ rg.pack.slot)`. -/
structure FlatFrame {ι : Type*} (toPack : ι → Fin 6 ⊕ Unit) {r_c r_p r' : ℕ}
    (σ : AddressSpaceSig ι) (lp : Fin 6 → ℕ) (w base L : ℕ) (rg : CoreFlatRegs r_c r_p r')
    (x₀ z : Cslib.WordRAM.Data r') : Prop where
  /-- All registers and memory cells of `z` remain `w`-bit bounded. -/
  bounded : z.Bounded w
  /-- Memory writes lie strictly inside `Finset.range L`. -/
  modifies : Cslib.WordRAM.Modifies (Finset.range L) x₀.mem z.mem
  /-- Every flat cell strictly below `base` is unchanged from `x₀`. -/
  below_eq : ∀ a < base, z.mem a = x₀.mem a
  /-- The `6`-word runtime length header at `[base, base + 6)` is preserved. -/
  header : HasPackHeaderAt base lp (Cslib.WordRAM.AddressSpace.ofMem w L z.mem)
  /-- Every non-tail port marked read-only by `σ` is unchanged from `x₀`. -/
  ro_eq : ∀ p : ι, toPack p ≠ .inr () → (σ p).canWrite = false →
    decodeStoreOf toPack lp w base L z.mem p = decodeStoreOf toPack lp w base L x₀.mem p
  /-- Every flat register outside `Set.range (rg.rm ∘ rg.pack.slot)` is unchanged from `x₀`. -/
  regs_out : ∀ j : Fin r', j ∉ Set.range (rg.rm ∘ rg.pack.slot) → z.regs j = x₀.regs j

/-! ## Section 2: Generic Configuration-Port Loaders -/

/-- Emit `2 * m` instructions loading `m` constant-index words `slots 0, …, slots (m - 1)` from
`cfgPort` into `dst 0, …, dst (m - 1)` with no extra scratch registers. -/
def emitCfgWordsAt {ι : Type*} {σ : AddressSpaceSig ι} (cfgPort : ι) {r : ℕ} :
    (m : ℕ) → (Fin m → ℕ) → (Fin m → Fin r) → Cslib.WordRAM.AddressSpace.Code σ .exact r
  | 0, _, _ => .skip
  | m + 1, slots, dst =>
    .seq (.op (.const (dst 0) (slots 0))) <|
    .seq (.op (.load (dst 0) cfgPort (dst 0)))
      (emitCfgWordsAt cfgPort m (slots ∘ Fin.succ) (dst ∘ Fin.succ))

/-- `emitCfgWordsAt` does not read the CPU word width. -/
theorem emitCfgWordsAt_not_readsWidth {ι : Type*} {σ : AddressSpaceSig ι} (cfgPort : ι) {r : ℕ} :
    ∀ (m : ℕ) (slots : Fin m → ℕ) (dst : Fin m → Fin r),
      ¬(emitCfgWordsAt (σ := σ) cfgPort m slots dst).ReadsWidth
  | 0, _, _ => Cslib.WordRAM.AddressSpace.Code.readsWidth_skip
  | m + 1, slots, dst => by
    dsimp only [emitCfgWordsAt]
    simp only [Cslib.WordRAM.AddressSpace.Code.readsWidth_seq,
      Cslib.WordRAM.AddressSpace.Code.readsWidth_op, not_or]
    exact ⟨id, id, emitCfgWordsAt_not_readsWidth cfgPort m (slots ∘ Fin.succ) (dst ∘ Fin.succ)⟩

/-- Soundness of `emitCfgWordsAt` in at most `2 * m` steps with unchanged address spaces and exact
initial-frontier peaks, loading `(x.addressSpaces cfgPort).mem (slots i)` into `dst i`. -/
theorem emitCfgWordsAt_exec {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} (cfgPort : ι)
    {r w : ℕ} :
    ∀ (m : ℕ) (slots : Fin m → ℕ) (dst : Fin m → Fin r)
      (x : Cslib.WordRAM.AddressSpace.Data ι r),
      Function.Injective dst →
      (∀ i : Fin m, Fits w (slots i)) →
      (∀ i : Fin m, slots i < (x.addressSpaces cfgPort).frontier ∧
        Fits w ((x.addressSpaces cfgPort).mem (slots i))) →
      ∃ y : Cslib.WordRAM.AddressSpace.Data ι r,
        CodeExecPeak w (emitCfgWordsAt (σ := σ) cfgPort m slots dst) x
          (fun z pk => z = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier) (2 * m) ∧
        y.addressSpaces = x.addressSpaces ∧
        (∀ i : Fin m, y.regs (dst i) = (x.addressSpaces cfgPort).mem (slots i)) ∧
        ∀ j, (∀ i, dst i ≠ j) → y.regs j = x.regs j
  | 0, _, _, x, _, _, _ =>
    ⟨x, CodeExecPeak.skip ⟨rfl, fun _ => rfl⟩, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | m + 1, slots, dst, x, hdst, hfit, hok => by
    obtain ⟨ha, hfv⟩ := hok 0
    let x₁ := x.set (dst 0) (slots 0)
    let x₂ := x₁.set (dst 0) ((x.addressSpaces cfgPort).mem (slots 0))
    have hx₁r : x₁.regs (dst 0) = slots 0 := Function.update_self _ _ _
    have hld := CodeExecPeak.load (σ := σ) (B := .exact) (w := w) (x := x₁)
      (d := dst 0) (a := dst 0) (t := cfgPort) (by rwa [hx₁r]) (by rwa [hx₁r])
    rw [hx₁r] at hld
    obtain ⟨y, hy, hys, hyout, hyfr⟩ :=
      emitCfgWordsAt_exec cfgPort m (slots ∘ Fin.succ) (dst ∘ Fin.succ) x₂
        (hdst.comp (Fin.succ_injective m)) (fun i => hfit i.succ) (fun i => hok i.succ)
    refine ⟨y, ((CodeExecPeak.const (σ := σ) (B := .exact) (w := w) (x := x) (d := dst 0)
        (v := slots 0) (hfit 0)).seq_eq_same
        (fun _ => le_rfl) (hld.seq_eq_same (fun _ => le_rfl) hy)).mono_bound (by omega),
      hys, Fin.cases ((hyfr (dst 0) fun i he => Fin.succ_ne_zero i (hdst he)).trans
        (Function.update_self _ _ _)) hyout,
      fun j hj => (hyfr j fun i => hj i.succ).trans
        ((Function.update_of_ne (hj 0).symm _ _).trans (Function.update_of_ne (hj 0).symm _ _))⟩

/-- Read `m` contiguous words `[off, off + m)` from `cfgPort` (`m` store operations). -/
def loadCfgSliceAt {ι : Type*} {σ : AddressSpaceSig ι} (cfgPort : ι) :
    (m : ℕ) → ℕ → Store.Prog σ (Fin m → ℕ)
  | 0, _ => pure Fin.elim0
  | m + 1, off => do
    let v ← Store.read cfgPort off
    let rest ← loadCfgSliceAt cfgPort m (off + 1)
    pure (Fin.cons v rest)

/-- Exact result, state, unit-charge cost (`m`), and peak-frontier equations for
`loadCfgSliceAt`. -/
theorem loadCfgSliceAt_run {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} (cfgPort : ι)
    (m off : ℕ) (s : AddressSpaceStore ι) :
    (Store.spec σ 0).clientResult s (loadCfgSliceAt (σ := σ) cfgPort m off) =
      (fun i : Fin m => (s cfgPort).mem (off + i.val)) ∧
    (Store.spec σ 0).clientState s (loadCfgSliceAt (σ := σ) cfgPort m off) = s ∧
    Store.cost (loadCfgSliceAt (σ := σ) cfgPort m off) s = m ∧
    ∀ t, Store.peak (loadCfgSliceAt (σ := σ) cfgPort m off) s t = (s t).frontier := by
  induction m generalizing off with
  | zero => exact ⟨funext fun i => i.elim0, rfl, rfl, fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨hr, hs, hc, hp⟩ := ih (off + 1)
    let k : (Fin m → ℕ) → Store.Prog σ (Fin (m + 1) → ℕ) :=
      fun rest => pure (Fin.cons ((s cfgPort).mem off) rest)
    refine ⟨?_, ?_, ?_, fun t => ?_⟩
    · change (Store.spec σ 0).clientResult s (loadCfgSliceAt cfgPort m (off + 1) >>= k) = _
      rw [StateTransitionSpec.clientResult_bind, hr]
      exact funext (Fin.cases rfl fun i => congrArg (s cfgPort).mem
        ((Nat.add_assoc off 1 i.val).trans (congrArg (off + ·) (Nat.add_comm 1 i.val))))
    · change (Store.spec σ 0).clientState s (loadCfgSliceAt cfgPort m (off + 1) >>= k) = s
      rw [StateTransitionSpec.clientState_bind, hs]
      rfl
    · change 1 + Store.cost ((loadCfgSliceAt cfgPort m (off + 1)).bind k) s = m + 1
      rw [Store.cost_bind, hc]
      change 1 + (m + 0) = m + 1
      omega
    · change max (s t).frontier (Store.peak ((loadCfgSliceAt cfgPort m (off + 1)).bind k) s t) = _
      rw [Store.peak_bind, hp t, hs]
      exact (congrArg (max _) (Nat.max_self _)).trans (Nat.max_self _)

private theorem loadCfgSliceAt_valid_of_history {ι : Type*} [DecidableEq ι]
    {σ : AddressSpaceSig ι} (cfgPort : ι) {w : ℕ} :
    ∀ (m off : ℕ) (s : AddressSpaceStore ι),
      (Store.spec σ w).ValidHistory s
        ((Store.spec σ w).clientHistory s (loadCfgSliceAt (σ := σ) cfgPort m off)) →
      ∀ i : Fin m, off + i.val < (s cfgPort).frontier ∧ Fits w ((s cfgPort).mem (off + i.val))
  | 0, _, _, _, i => i.elim0
  | m + 1, off, s, hv, i => by
    obtain ⟨⟨ha, hfv⟩, hv_tail⟩ := hv
    have hrec := loadCfgSliceAt_valid_of_history cfgPort m (off + 1) s
      ((Store.validHistory_bind w (loadCfgSliceAt (σ := σ) cfgPort m (off + 1)) _ s).mp hv_tail).1
    refine Fin.cases ⟨ha, hfv⟩ (fun j => ?_) i
    rw [Fin.val_succ, Nat.add_comm j.val 1, ← Nat.add_assoc]
    exact hrec j

/-- Read-only `Store.StoreTriple` (`cost ≤ m`, empty footprint) for `loadCfgSliceAt`. -/
theorem loadCfgSliceAt_triple {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} (cfgPort : ι)
    {w : ℕ} (m off : ℕ) (s : AddressSpaceStore ι)
    (hfr : off + m ≤ (s cfgPort).frontier)
    (hfit : ∀ i < m, Fits w ((s cfgPort).mem (off + i))) :
    Store.StoreTriple w s (loadCfgSliceAt (σ := σ) cfgPort m off) m (StoreFootprint.only ∅)
      fun c s' => c = (fun i : Fin m => (s cfgPort).mem (off + i.val)) ∧ s' = s := by
  induction m generalizing off with
  | zero => exact Store.StoreTriple.pure ⟨funext fun i => i.elim0, rfl⟩
  | succ m ih =>
    refine Store.StoreTriple.read_bind (by omega)
      ((Nat.add_zero off).symm ▸ hfit 0 (Nat.succ_pos m)) ?_
    exact Store.StoreTriple.bind
      (ih (off + 1) (by omega) fun i hi => by
        rw [Nat.add_assoc, Nat.add_comm 1 i]
        exact hfit (i + 1) (by omega))
      (fun rest s' ⟨hrest, hs'⟩ =>
        Store.StoreTriple.pure ⟨hrest ▸ funext (Fin.cases rfl fun i => congrArg (s cfgPort).mem
          ((Nat.add_assoc off 1 i.val).trans (congrArg (off + ·) (Nat.add_comm 1 i.val)))), hs'⟩)
      (fun _ => Set.Subset.rfl) Set.Subset.rfl
      (fun _ => Set.Subset.rfl) Set.Subset.rfl (Nat.add_zero m).le

attribute [local irreducible] loadCfgSliceAt

/-- Zero-work exact-basis realization (`work = 0`, `0` extra scratch, `2` ops/word) of
`loadCfgSliceAt cfgPort (m + 1) off` under `Fits w (off + m)`. -/
theorem realizes_loadCfgSliceAt {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} (cfgPort : ι)
    (m off : ℕ) :
    Store.Realizes σ .exact (fun _ : Unit => loadCfgSliceAt (σ := σ) cfgPort (m + 1) off)
      (WordEncoding.encode (α := Unit)) (Function.Embedding.refl (Fin (m + 1) → ℕ))
      (fun w _ _ => Fits w (off + m)) (fun _ _ => 0) := by
  refine ⟨0, 2, fun _ tmp =>
      emitCfgWordsAt cfgPort (m + 1) (fun i => off + i.val) (tmp ∘ Fin.castAdd (0 + 1)),
    fun _ tmp hi _ => ⟨emitCfgWordsAt_not_readsWidth cfgPort _ _ _,
      fun w _ x _ _ (hfit : Fits w (off + m)) hv => ?_⟩⟩
  obtain ⟨hr, hs, hc, hp⟩ := loadCfgSliceAt_run (σ := σ) cfgPort (m + 1) off x.addressSpaces
  obtain ⟨y, hy, hys, hyout, hyfr⟩ :=
    emitCfgWordsAt_exec cfgPort (w := w) (m + 1) (fun i => off + i.val)
      (tmp ∘ Fin.castAdd (0 + 1)) x (hi.comp (Fin.castAdd_injective _ _))
      (fun i => (show off + i.val ≤ off + m by omega).trans_lt hfit)
      (loadCfgSliceAt_valid_of_history cfgPort (m + 1) off x.addressSpaces hv)
  exact ⟨y, CodeExecPeak.mono hy
      (fun _ _ ⟨hz, hpk⟩ => And.intro hz fun t => ((hpk t).trans (hp t).symm).le)
      (Nat.mul_le_mul_left 2 (hc.symm.le.trans (Nat.le_succ _))),
    hys.trans (hs.symm.trans (Store.clientState_width w
      (loadCfgSliceAt (σ := σ) cfgPort (m + 1) off) _).symm),
    fun i => (hyout i).trans (congrFun (hr.symm.trans
      (Store.clientResult_width w (loadCfgSliceAt (σ := σ) cfgPort (m + 1) off) _).symm) i),
    fun j hj => hyfr j fun i => hj (Fin.castAdd (0 + 1) i)⟩

/-- Three-instruction flat `Basis.exact` prologue loading the stored word width `w` from `cfg`
slot `2` (flat address `base + 8`) into `rW` using `rBase`. -/
def loadCfgWidthCode {r' : ℕ} (rBase rW : Fin r') : Cslib.WordRAM.Code .exact r' :=
  .seq (.op (.const rW 8))
    (.seq (.op (.exactBin .add rW rBase rW)) (.op (.load rW rW)))

/-- `loadCfgWidthCode` does not read the CPU word width. -/
theorem loadCfgWidth_not_readsWidth {r' : ℕ} (rBase rW : Fin r') :
    ¬(loadCfgWidthCode rBase rW).ReadsWidth := by
  simp only [loadCfgWidthCode, Code.ReadsWidth, Op.exactBin, Op.ReadsWidth, not_or]
  exact ⟨False.elim, by decide, False.elim⟩

/-- Soundness of `loadCfgWidthCode` directly from flat memory: loads `w` from `base + 8` into
`rW` in `3` steps inside `[0, L)` whenever `rBase ≠ rW` and `Fits w (base + 8)`. -/
theorem loadCfgWidth_execMem {r' w base L : ℕ} {rBase rW : Fin r'} {x₀ : Cslib.WordRAM.Data r'}
    (hne : rBase ≠ rW) (hfit8 : Fits w (base + 8)) (hb0 : x₀.regs rBase = base)
    (hL : base + 8 < L) (h8 : x₀.mem (base + 8) = w) :
    ExecBounded w L (loadCfgWidthCode rBase rW) x₀ (x₀.set rW w) 3 := by
  have hadd := execBounded_add_base (L := L) hne hb0 hfit8
  have hx₂r : (x₀.set rW (base + 8)).regs rW = base + 8 := Function.update_self _ _ _
  have hld := ExecBounded.load (B := .exact) (w := w) (L := L)
    (d := rW) (a := rW) (x := x₀.set rW (base + 8)) (by omega)
  rw [hx₂r, Cslib.WordRAM.Data.set_mem, h8, Cslib.WordRAM.Data.set_set] at hld
  exact (ExecBounded.const (B := .exact) (L := L) (d := rW) (x := x₀)
    ((Nat.le_add_left 8 base).trans_lt hfit8)).seq (hadd.seq hld)

/-- Soundness of `loadCfgWidthCode` via `decodeStoreOf` whenever `toPack cfgPort = .inl 0` and
decoded slot `2` holds `w`. -/
theorem loadCfgWidth_execStore {ι : Type*} (cfgPort : ι) {toPack : ι → Fin 6 ⊕ Unit}
    {r' w base L : ℕ} {lp : Fin 6 → ℕ} {rBase rW : Fin r'} {x₀ : Cslib.WordRAM.Data r'}
    (hcfg0 : toPack cfgPort = .inl 0) (hne : rBase ≠ rW) (hfit8 : Fits w (base + 8))
    (hb0 : x₀.regs rBase = base)
    (hfr : 3 ≤ (decodeStoreOf toPack lp w base L x₀.mem cfgPort).frontier)
    (hslot : (decodeStoreOf toPack lp w base L x₀.mem cfgPort).mem 2 = w) :
    ExecBounded w L (loadCfgWidthCode rBase rW) x₀ (x₀.set rW w) 3 := by
  dsimp only [decodeStoreOf, packOffset, Cslib.WordRAM.AddressSpace.slice,
    Cslib.WordRAM.AddressSpace.ofMem] at hfr hslot
  rw [hcfg0] at hfr hslot
  change 3 ≤ min (lp 0) (L - (base + 6)) at hfr
  change (if 2 < lp 0 ∧ base + 6 + 2 < L then
    if base + 6 + 2 < L then x₀.mem (base + 6 + 2) else 0 else 0) = w at hslot
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)] at hslot
  exact loadCfgWidth_execMem hne hfit8 hb0 (by omega) hslot

/-! ## Section 3: Generic Seven-Port Packing and Flat Lowering -/

/-- Packing round-trip for `decodeStoreOf`: for any runtime offset `base`, `w`-fitting prefix
`pre : Fin base → ℕ`, trailing memory `rest`, and bounded width-`w` seven-port store `st` whose
frontiers match `lp` on prefix ports and `tailLen` on `pk.tail`, produces a flat memory `mem`
fitting in `w` bits on `[0, L)` that carries `HasPackHeaderAt base lp` and decodes to `st`. -/
theorem exists_pack_decodeStoreOf {ι : Type*} (pk : PackSpec ι) {w base tailLen : ℕ}
    (lp : Fin 6 → ℕ) (st : AddressSpaceStore ι) (pre : Fin base → ℕ) (rest : ℕ → ℕ)
    (hfit : ∀ i : Fin 6, Fits w (lp i))
    (hpre : ∀ j : Fin base, Fits w (pre j))
    (hw : ∀ p : ι, (st p).width = w)
    (hbd : ∀ p : ι, (st p).Bounded)
    (hfr : ∀ p : ι, (st p).frontier =
      match pk.toPack p with | .inl j => lp j | .inr () => tailLen) :
    let L := base + (packOffset lp 6 + tailLen)
    ∃ mem : ℕ → ℕ,
      (∀ a < L, Fits w (mem a)) ∧
      (∀ j : Fin base, mem j.val = pre j) ∧
      (∀ a, L ≤ a → mem a = rest a) ∧
      HasPackHeaderAt base lp (Cslib.WordRAM.AddressSpace.ofMem w L mem) ∧
      decodeStoreOf pk.toPack lp w base L mem = st := by
  intro L
  let banks : Fin 6 → Cslib.WordRAM.AddressSpace := fun i => st (pk.pOf i)
  have hbanks_fr : (fun i => (banks i).frontier) = lp := funext fun i =>
    (hfr (pk.pOf i)).trans (by rw [pk.toPack_pOf i])
  let host := prependBank pre (packBank banks (st pk.tail))
  have htw : (st pk.tail).width = w := hw pk.tail
  have hsf : (st pk.tail).frontier = tailLen := (hfr pk.tail).trans (by rw [pk.toPack_tail])
  have hhost_fr : host.frontier = L := by
    change (packBank banks (st pk.tail)).frontier + base = base + (packOffset lp 6 + tailLen)
    rw [packBank_frontier, hbanks_fr, hsf, Nat.add_comm _ base]
  have hhost_bd : host.Bounded :=
    ((hbd pk.tail).packBank (pre := banks)
      (fun i a ha => Eq.mp (congrArg (Fits · ((banks i).mem a)) ((hw (pk.pOf i)).trans htw.symm))
        ((hbd (pk.pOf i)).1 a ha))
      (fun i => htw ▸ ((congrFun hbanks_fr i).le.trans_lt (hfit i)))
    ).prependBank (fun j => htw ▸ hpre j)
  let mem : ℕ → ℕ := fun a => if a < L then host.mem a else rest a
  have hof : Cslib.WordRAM.AddressSpace.ofMem w L mem = host :=
    Cslib.WordRAM.AddressSpace.ext_of_zero_above
      (fun a (ha : L ≤ a) => ite_eq_right (Nat.not_lt_of_ge ha)) hhost_bd.2
      htw.symm hhost_fr.symm (fun a ha => (ite_eq_left ha).trans (ite_eq_left ha))
  refine ⟨mem,
    fun a ha => Eq.mpr (congrArg (Fits w) (show mem a = host.mem a from ite_eq_left ha))
      (Eq.mp (congrArg (Fits · (host.mem a)) htw) (hhost_bd.mem_fits a)),
    fun j => (ite_eq_left (j.isLt.trans_le (Nat.le_add_right _ _))).trans (prependMem_lt _ _ j),
    fun a ha => ite_eq_right (Nat.not_lt_of_ge ha), ?_, funext fun p => ?_⟩
  · rw [hof]
    refine ⟨(Nat.add_le_add_left (Nat.le_add_right _ _) base).trans_eq hhost_fr.symm, fun i => ?_⟩
    change prependMem pre (packBank banks (st pk.tail)).mem (base + i.val) = lp i
    rw [Nat.add_comm base i.val, prependMem_add]
    exact ((hasPackHeader_packBank banks (st pk.tail)).2 i).trans (congrFun hbanks_fr i)
  · dsimp only [decodeStoreOf]
    cases hp : pk.toPack p with
    | inl j =>
      change (Cslib.WordRAM.AddressSpace.ofMem w L mem).slice
        (base + packOffset lp j.val) (lp j) = st p
      rw [hof, slice_prependBank_add, ← hbanks_fr, pk.eq_pOf hp]
      exact slice_packBank_prefix banks j ((hw (pk.pOf j)).trans htw.symm) (hbd (pk.pOf j)).2
    | inr u =>
      cases u
      change (Cslib.WordRAM.AddressSpace.ofMem w L mem).slice
        (base + packOffset lp 6) (L - (base + packOffset lp 6)) = st p
      rw [hof, slice_prependBank_add, pk.eq_tail hp,
        show L - (base + packOffset lp 6) = (st pk.tail).frontier by omega, ← hbanks_fr]
      exact slice_packBank_tail banks (tail := st pk.tail) (hbd pk.tail).2

private def prefixSigOf {ι : Type*} (pOf : Fin 6 → ι) (σ : AddressSpaceSig ι) :
    AddressSpaceSig (Fin 6) :=
  fun j => σ (pOf j)

private def flatHostSig : AddressSpaceSig Unit := fun () => .readWrite .fixed

private theorem prefixSigOf_le_fixed {ι : Type*} (pOf : Fin 6 → ι) {σ : AddressSpaceSig ι}
    (hfix : ∀ p, σ p ≤ .readWrite .fixed) : ∀ j : Fin 6, prefixSigOf pOf σ j ≤ .readWrite .fixed :=
  fun j => hfix (pOf j)

private theorem sig_le_packed {ι : Type*} (pk : PackSpec ι) {σ : AddressSpaceSig ι}
    (hfix : ∀ p, σ p ≤ .readWrite .fixed) (p : ι) :
    σ p ≤ Sum.elim (prefixSigOf pk.pOf σ) flatHostSig (pk.toPack p) := by
  cases hp : pk.toPack p with
  | inl j =>
    rw [pk.eq_pOf hp]
    exact le_rfl
  | inr u =>
    cases u
    exact hfix p

private theorem flat_entry {ι : Type*} (pk : PackSpec ι) {r_c r_p r' w base L : ℕ}
    (lp : Fin 6 → ℕ) (rg : CoreFlatRegs r_c r_p r') {x₀ : Cslib.WordRAM.Data r'}
    (hx₀ : x₀.Bounded w) (hLen : x₀.regs rg.rLen = L)
    (hhdr : HasPackHeaderAt base lp (AddressSpace.ofMem w L x₀.mem)) :
    let x₁ := packDecodeAt () base lp rg.pack
      ⟨x₀.regs ∘ rg.rm, fun () => AddressSpace.ofMem w L x₀.mem⟩
    let x_p := decodeDataOf pk.toPack lp w base L rg x₀
    x_p.embedPort pk.toPack x₁.addressSpaces = x₁ ∧
      base + packOffset lp 6 ≤ L ∧
      Fits w (base + packOffset lp 6 + AddressSpace.embedPeak pk.toPack x₁.addressSpaces
        (fun p => (x_p.addressSpaces p).frontier) (.inr ())) := by
  intro x₁ x_p
  have h1 : base + packOffset lp 6 ≤ L := hhdr.1
  have hfitL : Fits w L := hLen.symm.le.trans_lt (hx₀.1 rg.rLen)
  refine ⟨AddressSpace.Data.ext rfl <| funext fun j =>
      (Classical.em (j ∈ Set.range pk.toPack)).elim
        (fun ⟨p, hp⟩ => hp ▸ (pk.toPack_injective.extend_apply _ _ p).trans (by
          dsimp only [x_p, decodeDataOf, decodeStoreOf, x₁, packDecodeAt]
          cases pk.toPack p <;> rfl))
        (Function.extend_apply' _ _ j), h1, ?_⟩
  rw [← pk.toPack_tail, embedPeak_apply_self pk.toPack_injective]
  dsimp only [x_p, decodeDataOf, decodeStoreOf, AddressSpace.slice, AddressSpace.ofMem]
  rw [pk.toPack_tail]
  exact (congrArg (base + packOffset lp 6 + ·)
    (Nat.min_self (L - (base + packOffset lp 6)))).le.trans_lt
    ((Nat.add_sub_cancel' h1).le.trans_lt hfitL)

private theorem flat_exit {ι : Type*} (pk : PackSpec ι) {σ : AddressSpaceSig ι}
    {r_c r_p r' w base L : ℕ} (lp : Fin 6 → ℕ) (rg : CoreFlatRegs r_c r_p r')
    {x₀ : Cslib.WordRAM.Data r'} {y₁ : AddressSpace.Data (Fin 6 ⊕ Unit) r_c}
    {y₂ : AddressSpace.Data Unit r_p} (hx₀ : x₀.Bounded w) (h1 : base + packOffset lp 6 ≤ L)
    (hyfr : (y₂.addressSpaces ()).frontier = L)
    (hreg : ∀ c, y₂.regs (rg.pack.regMap c) = y₁.regs c)
    (hout : ∀ r, r ∉ Set.range rg.pack.slot → y₂.regs r = x₀.regs (rg.rm r))
    (hexit : PackExitRelAt () (prefixSigOf pk.pOf σ) base lp
      (fun () => AddressSpace.ofMem w L x₀.mem) y₁.addressSpaces y₂.addressSpaces)
    (hzbd : (embedFlat rg.rm L x₀ y₂).Bounded w) :
    decodeDataOf pk.toPack lp w base L rg (embedFlat rg.rm L x₀ y₂) =
        ⟨y₁.regs, fun p => y₁.addressSpaces (pk.toPack p)⟩ ∧
      FlatFrame pk.toPack σ lp w base L rg x₀ (embedFlat rg.rm L x₀ y₂) := by
  have hybd := hexit.bounded () (AddressSpace.ofMem_bounded (fr := L) fun a _ => hx₀.2 a)
  have hy_eq : AddressSpace.ofMem w L (embedFlat rg.rm L x₀ y₂).mem = y₂.addressSpaces () :=
    AddressSpace.ext_of_zero_above (fun a (ha : L ≤ a) => ite_eq_right (Nat.not_lt_of_ge ha))
      hybd.2 (hexit.width_eq ()).symm hyfr.symm
      (fun a (ha : a < L) => (ite_eq_left ha).trans (ite_eq_left ha))
  refine ⟨AddressSpace.Data.ext
      (funext fun c => (embedFlat_regs_apply rg.rm_inj (rg.pack.regMap c)).trans (hreg c))
      (funext fun p => ?_),
    ⟨hzbd, fun _ ha => ite_eq_right (mt Finset.mem_range.mpr ha), fun a ha => ?_,
      Eq.mpr (congrArg (HasPackHeaderAt base lp) hy_eq) hexit.header,
      fun p hne hro => ?_,
      fun j hj => (Classical.em (j ∈ Set.range rg.rm)).elim
        (fun ⟨i, hi⟩ => hi ▸ (embedFlat_regs_apply rg.rm_inj i).trans
          (hout i fun ⟨s, hs⟩ => hj ⟨s, (congrArg rg.rm hs).trans hi⟩))
        embedFlat_regs_of_notMem⟩⟩
  · dsimp only [decodeDataOf, decodeStoreOf]
    rw [hy_eq]
    cases hp : pk.toPack p with
    | inl j => exact hexit.prefix_eq j
    | inr u =>
      cases u
      exact (congrArg (fun m => (y₂.addressSpaces ()).slice (base + packOffset lp 6)
        (m - (base + packOffset lp 6))) hyfr.symm).trans hexit.tail_eq
  · have haL : a < L := ha.trans_le ((Nat.le_add_right _ _).trans h1)
    exact (ite_eq_left haL).trans ((hexit.below_eq a ha).trans (ite_eq_left haL))
  · have hro' : σ p = .readOnly := by
      cases hsp : σ p with
      | readOnly => rfl
      | readWrite rm =>
        rw [hsp] at hro
        cases rm <;> exact absurd hro (by decide)
    dsimp only [decodeStoreOf]
    rw [hy_eq]
    cases hp : pk.toPack p with
    | inl j =>
      have hpeq : p = pk.pOf j := pk.eq_pOf hp
      have hjro : prefixSigOf pk.pOf σ j = .readOnly := by
        dsimp only [prefixSigOf]
        rwa [← hpeq]
      exact hexit.prefix_preserved j hjro
    | inr u =>
      cases u
      exact absurd hp hne

/-- Lower a fixed-capability seven-port `AddressSpace.Code` program to flat `Cslib.WordRAM.Code`
via `Code.mapPort`, `packWithHeaderAt` (`k = 6`), and `Code.toFlat`. -/
def compileToFlat {ι : Type*} (pk : PackSpec ι) {σ : AddressSpaceSig ι}
    {B : Basis} {r_c r_p r' : ℕ} (hfix : ∀ p, σ p ≤ .readWrite .fixed)
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    (code : Cslib.WordRAM.AddressSpace.Code σ B r_c) : Cslib.WordRAM.Code B r' :=
  (packWithHeaderAt (σ := flatHostSig) () (prefixSigOf pk.pOf σ)
    (prefixSigOf_le_fixed pk.pOf hfix) (prefixSigOf_le_fixed pk.pOf hfix) φ rg.pack rg.rBase0
    (code.mapPort pk.toPack (sig_le_packed pk hfix))).toFlat le_rfl rg.rm rg.rLen rg.rW

/-- `compileToFlat` preserves `¬ReadsWidth`. -/
theorem compileToFlat_not_readsWidth {ι : Type*} (pk : PackSpec ι)
    {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p r' : ℕ} (hfix : ∀ p, σ p ≤ .readWrite .fixed)
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code σ B r_c} (hc : ¬code.ReadsWidth) :
    ¬(compileToFlat pk hfix φ rg code).ReadsWidth :=
  mt (Cslib.WordRAM.AddressSpace.Code.readsWidth_toFlat ..).mp
    (packWithHeaderAt_not_readsWidth () (prefixSigOf pk.pOf σ) _ _ φ rg.pack rg.rBase0
      (mt (Cslib.WordRAM.AddressSpace.Code.readsWidth_mapPort ..).mp hc))

/-- Deterministic flat soundness of `compileToFlat` in at most `26 + 3 * T` steps with
`FlatFrame`. -/
theorem compileToFlat_execBounded {ι : Type*} [DecidableEq ι] (pk : PackSpec ι)
    {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p r' w base L T : ℕ}
    (hfix : ∀ p, σ p ≤ .readWrite .fixed) (lp : Fin 6 → ℕ)
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code σ B r_c} {x₀ : Cslib.WordRAM.Data r'}
    {post : Cslib.WordRAM.AddressSpace.Data ι r_c → (ι → ℕ) → Prop}
    (hx₀ : x₀.Bounded w) (hb0 : x₀.regs (rg.rm rg.rBase0) = base)
    (hLen : x₀.regs rg.rLen = L) (hW : x₀.regs rg.rW = w)
    (hhdr : HasPackHeaderAt base lp (Cslib.WordRAM.AddressSpace.ofMem w L x₀.mem))
    (hcode : CodeExecPeak w code (decodeDataOf pk.toPack lp w base L rg x₀) post T) :
    ∃ (y_p : Cslib.WordRAM.AddressSpace.Data ι r_c) (pko : ι → ℕ) (z : Cslib.WordRAM.Data r'),
      post y_p pko ∧
      ExecBounded w L (compileToFlat pk hfix φ rg code) x₀ z (26 + 3 * T) ∧
      decodeDataOf pk.toPack lp w base L rg z = y_p ∧
      FlatFrame pk.toPack σ lp w base L rg x₀ z := by
  let x₂ : AddressSpace.Data Unit r_p := ⟨x₀.regs ∘ rg.rm, fun () => AddressSpace.ofMem w L x₀.mem⟩
  let x₁ := packDecodeAt () base lp rg.pack x₂
  obtain ⟨hemb, h1, hfit⟩ := flat_entry pk lp rg hx₀ hLen hhdr
  obtain ⟨y_p, pko, hpost, -, hpk_eq, heq⟩ :=
    codeExecPeak_fixed_eq (fun p => AddressSpaceMode.canGrow_canShrink_of_le_fixed (hfix p)) hcode
  have hmap := heq.mapPort pk.toPack pk.toPack_injective (sig_le_packed pk hfix) x₁.addressSpaces
  rw [show (decodeDataOf pk.toPack lp w base L rg x₀).embedPort pk.toPack x₁.addressSpaces = x₁
    from hemb] at hmap
  have hpk := packWithHeaderAt_execPeak (σ := flatHostSig) (x₂ := x₂) () (prefixSigOf pk.pOf σ)
    (prefixSigOf_le_fixed pk.pOf hfix) (prefixSigOf_le_fixed pk.pOf hfix) φ rg.pack
    rg.rBase0_notMem hb0 hhdr hmap (fun _ _ ⟨_, _, ⟨_, hpe₀⟩, _, hpe⟩ => by
      rwa [hpe, hpe₀, funext hpk_eq])
  obtain ⟨y₂, _, ⟨_, _, ⟨_, _, ⟨hy_p, _⟩, hy₁, _⟩, hreg, hout, hexit, _⟩, hpk_eq₂⟩ :=
    hpk.exists_eq_post
  have hyfr : (y₂.addressSpaces ()).frontier = L :=
    hpk_eq₂.frontier_eq (fun _ _ hp => hp.1) rfl rfl
  obtain ⟨_, _, ⟨hy₂, _⟩, hex, _⟩ :=
    AddressSpace.Code.toFlat_execBounded (L := L) (x := x₂) (x₀ := x₀) le_rfl rg.rm_inj
      rg.rLen_notMem rg.rW_notMem rfl (fun _ => rfl) (fun _ ha => (ite_eq_left ha).symm)
      (fun _ _ _ => hLen) (fun _ _ _ => hW) hpk_eq₂
  rw [hy₂] at hex
  obtain ⟨hdec, hfrm⟩ := flat_exit pk lp rg hx₀ h1 hyfr hreg hout hexit (hex.bounded hx₀)
  refine ⟨y_p, pko, embedFlat rg.rm L x₀ y₂, hpost, hex, hdec.trans ?_, hfrm⟩
  rw [hy₁, hy_p]
  exact AddressSpace.Data.ext rfl (funext fun p => pk.toPack_injective.extend_apply _ _ p)

/-- Distributional flat soundness of `compileToFlat` in at most `26 + 3 * T` expected steps,
`RepInv`-coupled along `decodeDataOf` with `FlatFrame`. -/
theorem compileToFlat_execDist {ι : Type*} [DecidableEq ι] (pk : PackSpec ι)
    {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p r' w base L : ℕ}
    (hfix : ∀ p, σ p ≤ .readWrite .fixed) (lp : Fin 6 → ℕ)
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code σ B r_c} {x₀ : Cslib.WordRAM.Data r'}
    {peakBound : ι → ℕ} {T : ℝ≥0∞} {μ : PMF (Cslib.WordRAM.AddressSpace.Data ι r_c)}
    (hx₀ : x₀.Bounded w) (hb0 : x₀.regs (rg.rm rg.rBase0) = base)
    (hLen : x₀.regs rg.rLen = L) (hW : x₀.regs rg.rW = w)
    (hhdr : HasPackHeaderAt base lp (Cslib.WordRAM.AddressSpace.ofMem w L x₀.mem))
    (hcode : CodeExecDist w code (decodeDataOf pk.toPack lp w base L rg x₀) peakBound T μ) :
    ∃ ν : PMF (Cslib.WordRAM.Data r'),
      ExecCodeDistBounded w L (compileToFlat pk hfix φ rg code) x₀ ν (26 + 3 * T) ∧
      RepInv ν μ (decodeDataOf pk.toPack lp w base L rg)
        (FlatFrame pk.toPack σ lp w base L rg x₀) := by
  let x₂ : AddressSpace.Data Unit r_p := ⟨x₀.regs ∘ rg.rm, fun () => AddressSpace.ofMem w L x₀.mem⟩
  let x₁ := packDecodeAt () base lp rg.pack x₂
  obtain ⟨hemb, h1, hfit⟩ := flat_entry pk lp rg hx₀ hLen hhdr
  have htight :=
    (codeExecDist_tighten_fixed (fun p => AddressSpaceMode.canGrow_canShrink_of_le_fixed (hfix p))
      hcode).1
  have hmap :=
    htight.mapPort pk.toPack pk.toPack_injective (sig_le_packed pk hfix) x₁.addressSpaces
  rw [show (decodeDataOf pk.toPack lp w base L rg x₀).embedPort pk.toPack x₁.addressSpaces = x₁
    from hemb] at hmap
  obtain ⟨μ₂, hpk, hrep⟩ := packWithHeaderAt_execDist (σ := flatHostSig) (x₂ := x₂) ()
    (prefixSigOf pk.pOf σ) (prefixSigOf_le_fixed pk.pOf hfix) (prefixSigOf_le_fixed pk.pOf hfix)
    φ rg.pack rg.rBase0_notMem hb0 hhdr hfit hmap
  have hfr₂ := (codeExecDist_tighten_fixed (fun () => ⟨rfl, rfl⟩) hpk).2
  have hflat := AddressSpace.Code.toFlat_execCodeDistBounded (L := L) (x := x₂) (x₀ := x₀)
    le_rfl rg.rm_inj rg.rLen_notMem rg.rW_notMem rfl (fun _ => rfl)
    (fun _ ha => (ite_eq_left ha).symm) (fun _ _ _ => hLen) (fun _ _ _ => hW) hpk
  have hbd := hflat.toExecCodeDist.bounded hx₀
  let proj : AddressSpace.Data (Fin 6 ⊕ Unit) r_c → AddressSpace.Data ι r_c :=
    fun d => ⟨d.regs, fun p => d.addressSpaces (pk.toPack p)⟩
  have hrep' := hrep.map (g₁ := embedFlat rg.rm L x₀) (g₂ := proj)
    (rep := decodeDataOf pk.toPack lp w base L rg) (inv := FlatFrame pk.toPack σ lp w base L rg x₀)
    fun y₂ hy₂ ⟨hout, hexit⟩ => flat_exit pk lp rg hx₀ h1 (hfr₂ y₂ hy₂ ()) (fun _ => rfl)
      hout hexit (hbd _ ((PMF.mem_support_map_iff ..).mpr ⟨y₂, hy₂, rfl⟩))
  have hproj : (μ.map (AddressSpace.Data.embedPort pk.toPack x₁.addressSpaces)).map proj = μ := by
    rw [PMF.map_comp, show proj ∘ AddressSpace.Data.embedPort pk.toPack x₁.addressSpaces =
      id from funext fun _ => AddressSpace.Data.ext rfl
        (funext fun p => pk.toPack_injective.extend_apply _ _ p), PMF.map_id]
  exact ⟨μ₂.map (embedFlat rg.rm L x₀),
    hflat.mono (le_of_eq (congrArg (· + 3 * T) (Nat.cast_ofNat : ((26 : ℕ) : ℝ≥0∞) = 26))),
    ⟨hrep'.map_eq.trans hproj, hrep'.support_inv⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

end
