/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.PackFlat
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize

/-!
# Seven-Port Address-Space Signatures for the Small-Redundancy Layout

This module is **definitions only** (original Word-RAM formalization infrastructure, with no
standalone main theorems beyond trivial injectivity and capability-order interface helpers) for the
seven-port small-redundancy dynamic dictionary layout ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 4.4, PDF pp. 21–23 / printed pp. 20–22). It defines the seven physical ports (`SmallPort`),
their `k = 6` packing specification (`smallPackSpec`), and their three capability signatures
(`initSig`, `opSig`, `querySig`). Callers invoke the generic configuration loaders, decoding,
packing round-trip, and flat-lowering theorems in `Layout.PackFlat` directly with `smallPackSpec`
and `SmallPort.cfg`.

Placing `.scratch` in the tail slot `.inr ()` of `Fin 6 ⊕ Unit` keeps `.cfg`, `.tab`, and `.rehash`
in the six fixed prefix slots, so `Layout.compileToFlat smallPackSpec` preserves:

* `.cfg` under `initSig` (`.tab` writable during initialization),
* `.cfg` and `.tab` under `opSig` (updates and root/global rehashing), and
* `.cfg`, `.tab`, and `.rehash` under `querySig` (queries).

## Main definitions

* `SmallPort`, `SmallPort.toPack`: the seven physical ports and their injective map into
  `Fin 6 ⊕ Unit`.
* `smallPackSpec`: exposed `Layout.PackSpec SmallPort` placing `.cfg`, `.tab`, `.forest`,
  `.valPool`, `.seeds`, and `.rehash` in prefix slots `0` through `5` and `.scratch` in `.inr ()`.
* `initSig`, `opSig`, `querySig`: capability signatures for initialization, updates, and queries.

## Implementation notes

* `Layout.PackFlat` provides the shared register layout (`CoreFlatRegs`,
  `CoreFlatRegs.mkContiguous`), generic width prologue (`loadCfgWidthCode`,
  `loadCfgWidth_not_readsWidth`, `loadCfgWidth_execStore`), configuration loaders
  (`emitCfgWordsAt`, `loadCfgSliceAt`), decoding and framing (`decodeStoreOf`, `decodeDataOf`,
  `FlatFrame`), packing round-trip (`exists_pack_decodeStoreOf`), and flat lowering
  (`compileToFlat`) without importing `Layout.Ports`. Concrete small-regime prefix lengths and
  configuration schemas stay separate in downstream slices (`#5349`).
* Interface and capability-order helpers: `SmallPort.toPack_injective`, `querySig_le_opSig`,
  `opSig_le_initSig`, `initSig_le_fixed`, `opSig_le_fixed`, and `querySig_le_fixed`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.Layout

open Cslib.WordRAM
open Cslib.WordRAM.AddressSpace (CodeExecPeak HasPackHeaderAt packOffset)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

/-! ## Ports and capability signatures -/

/-- The seven physical address-space ports of the small-redundancy dictionary layout. -/
inductive SmallPort where
  /-- Read-only constant-size configuration table (with `w` at slot `2`). -/
  | cfg
  /-- Shared static lookup tables and sampled static-seed slices (writable in `initSig` only). -/
  | tab
  /-- Real-key counter `numReal` and `N_1` fixed-stride root adapter-tree slots. -/
  | forest
  /-- Shared `2 * N_1`-bucket `RootPool` storing `M_v`-bit raw value words. -/
  | valPool
  /-- Trinomial scratch, `clmul` table, hash/bridge seeds, counters, item buffer, and radix sort. -/
  | seeds
  /-- Open-path frames and `rmw` walker stack (placed as the packed tail slice). -/
  | scratch
  /-- Bulk unpack/pack arenas, rebuild scratch, radix sort, and global-rehash overflow stacks. -/
  | rehash
  deriving DecidableEq, Repr

/-- Map the seven `SmallPort`s injectively into `Fin 6 ⊕ Unit`, placing `.scratch` as the tail so
`.cfg`, `.tab`, and `.rehash` all occupy fixed prefix slots. -/
@[expose] def SmallPort.toPack : SmallPort → Fin 6 ⊕ Unit
  | .cfg => .inl 0
  | .tab => .inl 1
  | .forest => .inl 2
  | .valPool => .inl 3
  | .seeds => .inl 4
  | .rehash => .inl 5
  | .scratch => .inr ()

/-- `SmallPort.toPack` is injective. -/
theorem SmallPort.toPack_injective : Function.Injective SmallPort.toPack := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Initialization capability signature: `.cfg` read-only, all other six ports fixed read-write. -/
@[expose] def initSig : AddressSpaceSig SmallPort
  | .cfg => .readOnly
  | _ => .readWrite .fixed

/-- Update and rehash capability signature: `.cfg` and `.tab` read-only, others fixed read-write. -/
@[expose] def opSig : AddressSpaceSig SmallPort
  | .cfg | .tab => .readOnly
  | _ => .readWrite .fixed

/-- Query capability signature: `.cfg`, `.tab`, and `.rehash` read-only, others fixed read-write. -/
@[expose] def querySig : AddressSpaceSig SmallPort
  | .cfg | .tab | .rehash => .readOnly
  | _ => .readWrite .fixed

/-- `querySig` weakens into `opSig`. -/
theorem querySig_le_opSig (p : SmallPort) : querySig p ≤ opSig p := by
  cases p <;> decide

/-- `opSig` weakens into `initSig`. -/
theorem opSig_le_initSig (p : SmallPort) : opSig p ≤ initSig p := by
  cases p <;> decide

/-- Every port of `initSig` is at most `.readWrite .fixed`. -/
theorem initSig_le_fixed (p : SmallPort) : initSig p ≤ .readWrite .fixed := by
  cases p <;> decide

/-- Every port of `opSig` is at most `.readWrite .fixed`. -/
theorem opSig_le_fixed (p : SmallPort) : opSig p ≤ .readWrite .fixed := by
  cases p <;> decide

/-- Every port of `querySig` is at most `.readWrite .fixed`. -/
theorem querySig_le_fixed (p : SmallPort) : querySig p ≤ .readWrite .fixed := by
  cases p <;> decide

/-- Packing specification placing `.cfg`, `.tab`, `.forest`, `.valPool`, `.seeds`, and `.rehash` in
the six fixed prefix slots `0` through `5` and `.scratch` in the tail slot `.inr ()`. -/
@[expose] def smallPackSpec : PackSpec SmallPort where
  pOf := fun
    | ⟨0, _⟩ => .cfg | ⟨1, _⟩ => .tab | ⟨2, _⟩ => .forest
    | ⟨3, _⟩ => .valPool | ⟨4, _⟩ => .seeds | ⟨5, _⟩ => .rehash
  tail := .scratch
  toPack := SmallPort.toPack
  toPack_pOf := fun j => by
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  toPack_tail := rfl
  toPack_injective := SmallPort.toPack_injective

/-! ## Non-vacuity and boundary witnesses -/

/-- Non-vacuity and boundary witness exercising `exists_pack_decodeStoreOf` on `smallPackSpec`,
`loadCfgWidth_execStore` at `w = 4, base = 0`, `.scratch` frontier truncation at `L < 14`, and
signature inclusions (`querySig ≤ opSig ≤ initSig ≤ .readWrite .fixed`). -/
private example :
    let lp : Fin 6 → ℕ := fun | ⟨0, _⟩ => 3 | _ => 1
    let st : AddressSpaceStore SmallPort := fun
      | .cfg => AddressSpace.ofMem 4 3 (fun i => if i = 2 then 4 else 1)
      | _ => AddressSpace.ofMem 4 1 (fun _ => 2)
    let rg := CoreFlatRegs.mkContiguous 1
    (∀ p, querySig p ≤ initSig p ∧ opSig p ≤ .readWrite .fixed ∧
      initSig p ≤ .readWrite .fixed) ∧
    ∃ mem,
      HasPackHeaderAt 0 lp (AddressSpace.ofMem 4 15 mem) ∧
      decodeStoreOf SmallPort.toPack lp 4 0 15 mem = st ∧
      (decodeStoreOf SmallPort.toPack lp 4 0 10 mem .scratch).frontier = 0 ∧
      ExecBounded 4 15 (loadCfgWidthCode (rg.rm rg.rBase0) rg.rW)
        ⟨fun _ => 0, mem⟩ ((⟨fun _ => 0, mem⟩ : Cslib.WordRAM.Data 18).set rg.rW 4) 3 := by
  intro lp st rg
  have hfit : ∀ i : Fin 6, Fits 4 (lp i) := by decide
  have hw : ∀ p : SmallPort, (st p).width = 4 := fun p => by cases p <;> rfl
  have hbd : ∀ p : SmallPort, (st p).Bounded := fun p => by
    cases p with
    | cfg => exact AddressSpace.ofMem_bounded fun a _ => by split_ifs <;> decide
    | tab | forest | valPool | seeds | scratch | rehash =>
      exact AddressSpace.ofMem_bounded fun _ _ => by decide
  have hfr : ∀ p : SmallPort, (st p).frontier =
      match p.toPack with | .inl j => lp j | .inr () => 1 := fun p => by
    cases p <;> rfl
  obtain ⟨mem, -, -, -, hhdr, hdec⟩ :=
    exists_pack_decodeStoreOf smallPackSpec lp st Fin.elim0 (fun _ => 0) hfit (fun j => j.elim0)
      hw hbd hfr
  have hdec' : decodeStoreOf SmallPort.toPack lp 4 0 15 mem = st := hdec
  refine ⟨fun p => ⟨(querySig_le_opSig p).trans (opSig_le_initSig p), opSig_le_fixed p,
    initSig_le_fixed p⟩, mem, hhdr, hdec', ?_, ?_⟩
  · dsimp only [decodeStoreOf, SmallPort.toPack, AddressSpace.slice, AddressSpace.ofMem]
    exact min_eq_right (Nat.zero_le _)
  · have hfr0 : 3 ≤ (st .cfg).frontier := by decide
    have hm2 : (st .cfg).mem 2 = 4 := rfl
    exact loadCfgWidth_execStore SmallPort.cfg (toPack := SmallPort.toPack) rfl
      (fun he => rg.rW_notMem ⟨_, he⟩) (by decide : Fits 4 (0 + 8)) rfl
      (hdec' ▸ hfr0) (hdec' ▸ hm2)

/-- Non-vacuity witness checking `emitCfgWordsAt`, `loadCfgSliceAt_run`, and
`compileToFlat_execBounded` on `smallPackSpec` under `querySig` (preserving `.cfg`, `.tab`,
`.rehash`, and `¬ReadsWidth`). -/
private example :
    let lp : Fin 6 → ℕ := fun | ⟨0, _⟩ => 3 | _ => 1
    let st : AddressSpaceStore SmallPort := fun
      | .cfg => AddressSpace.ofMem 5 3 (fun i => i + 2)
      | _ => AddressSpace.ofMem 5 1 (fun _ => 1)
    let rg := CoreFlatRegs.mkContiguous 1
    let code : AddressSpace.Code querySig .exact 1 := .op (.const 0 7)
    (Store.spec querySig 0).clientResult st (loadCfgSliceAt SmallPort.cfg 2 1) 0 = 3 ∧
    ¬(emitCfgWordsAt (σ := opSig) (r := 1) SmallPort.cfg 1
        (fun _ => 0) (fun _ => 0)).ReadsWidth ∧
    ¬(compileToFlat smallPackSpec querySig_le_fixed exactAdditiveSimExact rg code).ReadsWidth ∧
    ∃ x₀ : Cslib.WordRAM.Data 18, ∃ z : Cslib.WordRAM.Data 18,
      ExecBounded 5 17
        (compileToFlat smallPackSpec querySig_le_fixed exactAdditiveSimExact rg code) x₀ z 29 ∧
      (decodeDataOf SmallPort.toPack lp 5 2 17 rg z).regs 0 = 7 ∧
      decodeStoreOf SmallPort.toPack lp 5 2 17 z.mem .cfg =
        decodeStoreOf SmallPort.toPack lp 5 2 17 x₀.mem .cfg ∧
      decodeStoreOf SmallPort.toPack lp 5 2 17 z.mem .tab =
        decodeStoreOf SmallPort.toPack lp 5 2 17 x₀.mem .tab ∧
      decodeStoreOf SmallPort.toPack lp 5 2 17 z.mem .rehash =
        decodeStoreOf SmallPort.toPack lp 5 2 17 x₀.mem .rehash := by
  intro lp st rg code
  obtain ⟨hr, -, -, -⟩ := loadCfgSliceAt_run (σ := querySig) SmallPort.cfg 2 1 st
  have hnw :
      ¬(compileToFlat smallPackSpec querySig_le_fixed exactAdditiveSimExact rg code).ReadsWidth :=
    compileToFlat_not_readsWidth smallPackSpec querySig_le_fixed exactAdditiveSimExact rg
      (by decide)
  have hfit : ∀ i : Fin 6, Fits 5 (lp i) := by decide
  have hw : ∀ p : SmallPort, (st p).width = 5 := fun p => by cases p <;> rfl
  have hbd : ∀ p : SmallPort, (st p).Bounded := fun p => by
    cases p with
    | cfg =>
      refine AddressSpace.ofMem_bounded fun a ha => ?_
      dsimp only [Fits]
      omega
    | tab | forest | valPool | seeds | scratch | rehash =>
      exact AddressSpace.ofMem_bounded fun _ _ => by decide
  have hfr : ∀ p : SmallPort, (st p).frontier =
      match p.toPack with | .inl j => lp j | .inr () => 1 := fun p => by
    cases p <;> rfl
  obtain ⟨mem, hfitm, -, hge, hhdr, -⟩ :=
    exists_pack_decodeStoreOf (base := 2) (tailLen := 1) smallPackSpec lp st (fun _ => 0)
      (fun _ => 0) hfit (fun _ => by decide) hw hbd hfr
  have hhdr17 : HasPackHeaderAt 2 lp (AddressSpace.ofMem 5 17 mem) := hhdr
  let regs : Fin 18 → ℕ := fun r =>
    if r = rg.rm rg.rBase0 then 2 else if r = rg.rLen then 17 else if r = rg.rW then 5 else 0
  let x₀ : Cslib.WordRAM.Data 18 := ⟨regs, mem⟩
  have hm_fit : ∀ a, Fits 5 (mem a) := fun a =>
    (Nat.lt_or_ge a (2 + (packOffset lp 6 + 1))).elim (hfitm a)
      fun ha => (hge a ha).symm ▸ (by decide : Fits 5 0)
  have hreg_fit : ∀ r, Fits 5 (regs r) := fun r => by
    dsimp only [regs]
    split_ifs <;> decide
  have hx₀ : x₀.Bounded 5 := ⟨hreg_fit, hm_fit⟩
  let x_p := decodeDataOf SmallPort.toPack lp 5 2 17 rg x₀
  have hcode : CodeExecPeak 5 code x_p (fun y _ => y.regs 0 = 7) 1 :=
    (CodeExecPeak.const (B := .exact) (w := 5) (σ := querySig) (d := 0) (v := 7)
      (by decide)).mono
      (fun _ _ ⟨hy, _⟩ => hy ▸ (Function.update_self 0 7 x_p.regs : (x_p.set 0 7).regs 0 = 7))
      le_rfl
  obtain ⟨y_p, -, z, hy0, hex, hdec', hfrm⟩ :=
    compileToFlat_execBounded smallPackSpec querySig_le_fixed lp exactAdditiveSimExact rg hx₀
      (by decide : regs (rg.rm rg.rBase0) = 2) (by decide : regs rg.rLen = 17)
      (by decide : regs rg.rW = 5) hhdr17 hcode
  exact ⟨congrFun hr 0, emitCfgWordsAt_not_readsWidth SmallPort.cfg _ _ _, hnw, x₀, z, hex,
    (congrArg (fun d => d.regs 0) hdec').trans hy0,
    hfrm.ro_eq .cfg (by decide) rfl, hfrm.ro_eq .tab (by decide) rfl,
    hfrm.ro_eq .rehash (by decide) rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Small.Layout

end
