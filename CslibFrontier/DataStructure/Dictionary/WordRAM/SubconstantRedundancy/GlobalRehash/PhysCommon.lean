/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.ScanCommon
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash
import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro.Structured
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import Mathlib.Tactic.Ring

/-!
# Global Rehash: Seven-Port Contracts, Execution Glue, and Shared Framing

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash migration and execution). Defines the shared `4`-word
`GlobalRehashArgs` record, the single-key dictionary-update contract `GlobalRehashDictMode`, the
seven-port `PhysRehashReady` and `PhysRehashFrame` predicates, `CorePort`-to-`PhysPort` lifting,
shared `coreView` framing and level-`1` `liftPrimOne` helpers, and the polynomial expected-time
auxiliary bounds reducing migration and resampling costs to `n ^ 2`.

## Main definitions

* `GlobalRehashArgs`, `encGlobalRehashArgs`: `4`-word runtime argument record
  `(opMode, tag, idx, insVal)` and its faithful `WordEncoding`.
* `GlobalRehashDictMode`: single-key insert/delete dictionary update matching `GlobalSampleCtx`.
* `PhysRehashReady`, `PhysRehashFrame`, `physToCore`, `grRegSlice`: seven-port readiness,
  full seven-port exit frame (including `[coreWords h w, ∞)`), two-port projection, and contiguous
  register-bank slicing.
* `GlobalCoreMeta`: bundled `base = 0` header, static-table, and readiness invariant.
* `RehLvl1Emit`, `RehLvl1Spec`: level-`1` emitter type and relaxed contract extracted from
  `SubtreeRehash.exists_subtreeRehash_core`.

## Main results

* `GlobalRehashDictMode.paddedDom_eq`: the updated dictionary's padded domain equals `c.S'`.
* `grFits_le_three`: small-constant word-fit under `GlobalSampleCtx`.
* `PhysRehashReady.toCore`, `PhysRehashReady.core_wf`,
  `PhysRehashFrame.refl`, `PhysRehashFrame.trans`, `PhysRehashFrame.toReady`,
  `PhysRehashFrame.setReg`, `grNe_regSlice`, `grSet_regs_ne`: readiness, frame,
  and register-bank combinators.
* `liftCoreDist`, `runCoreStorePhys`, `runPhysStore`, `emitCfgWordsPhys_exec`, `exists_rehLvl1`,
  `grEncPrePassArgs_eq`: seven-port execution combinators and level-`1` rehash emitter extraction.
* `GlobalCoreMeta.of_rehash`, `grPrim1_lift`, `grLiftPrimOne_congr`,
  `grActiveAt_one_map_lift`, `grMem_primSetAt_one_iff`,
  `grNodeStoreSem_of_sibling`, `grNodeStoreSem_congr_val`,
  `grMigrate_cost_bounds`: shared framing, level-`1` routing, and `n ^ 2` cost bounds.

## Implementation notes

* `PhysRehashFrame` explicitly preserves all seven `PhysPort`s: `.cfg`, `.rootPref`, `.bridgeSeed`,
  and `.rKeys` verbatim, cell width and frontier on every `PhysPort` (including `.core`,
  `.overflowCnt`, and `.overflowSlots`), non-`tmp` registers, and the `.core` memory tail
  `[coreWords h w, ∞)`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak codeExecPeak_fixed_eq)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_mapPort)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open DfsCoordSpec Layout LeafMinimap Ops
open SubtreeHarvest SubtreePrePass SubtreeRehash SubtreeSpace
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped ENNReal

/-! ## Section 1: Shared Seven-Port Contracts and Execution Glue -/

/-- Four-word runtime argument record for global-rehash migration and full global rehash. -/
structure GlobalRehashArgs where
  /-- Trigger operation mode (`1` = insert, `2` = delete). -/
  opMode : ℕ
  /-- Trigger key tag (`0` = real key, `1` = sentinel key). -/
  tag : ℕ
  /-- Trigger key index (`< U` when `tag = 0`, `< n` when `tag = 1`). -/
  idx : ℕ
  /-- Inserted value (`< V` when `opMode = 1`; unconstrained when `opMode = 2`). -/
  insVal : ℕ
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `GlobalRehashArgs`. -/
word_enc_structure encGlobalRehashArgs : GlobalRehashArgs where
  opMode : wordWords, tag : wordWords, idx : wordWords, insVal : wordWords

instance : WordEncoding GlobalRehashArgs := ⟨4, encGlobalRehashArgs⟩

/-- Contiguous `k`-register sub-slice starting at offset `off` inside a register bank `tmp`. -/
abbrev grRegSlice {r m : ℕ} (tmp : Fin m → Fin r) (off k : ℕ) (hle : off + k ≤ m) :
    Fin k → Fin r :=
  fun j => tmp ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hle⟩

/-- Every register strictly below `off` is disjoint from `grRegSlice tmp off k`. -/
theorem grNe_regSlice {r m off k : ℕ} {tmp : Fin m → Fin r} (htmp : Function.Injective tmp)
    (hle : off + k ≤ m) {a : Fin m} (ha : a.val < off) (j : Fin k) :
    tmp a ≠ grRegSlice tmp off k hle j :=
  fun he => Nat.ne_of_lt (ha.trans_le (Nat.le_add_right off j.val)) (congrArg Fin.val (htmp he))

/-- Writing `tmp b` leaves `tmp a` unchanged whenever `a.val ≠ b.val`. -/
theorem grSet_regs_ne {r m v : ℕ} {tmp : Fin m → Fin r} (htmp : Function.Injective tmp)
    {z : AddressSpace.Data PhysPort r} {a b : Fin m} (hab : a.val ≠ b.val) :
    (z.set (tmp b) v).regs (tmp a) = z.regs (tmp a) := by
  rw [AddressSpace.Data.set_regs,
    Function.update_of_ne (fun he => hab (congrArg Fin.val (htmp he)))]

/-- Project a seven-port `PhysPort` machine state onto the two-port `CorePort` view. -/
abbrev physToCore {r : ℕ} (x : AddressSpace.Data PhysPort r) :
    AddressSpace.Data CorePort r :=
  ⟨x.regs, x.addressSpaces ∘ CorePort.toPhys⟩

section Contracts

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Single-key dictionary-update contract pairing `c : GlobalSampleCtx h` with `insVal` and `d'`. -/
structure GlobalRehashDictMode {h : ValidRegime U V n R p_min q_min p_max q_max}
    (c : GlobalSampleCtx h) (insVal : ℕ) (d' : (canonicalSchedule h).PaddedDict) : Prop where
  /-- In insert mode (`opMode = 1`), `insVal < V` and `d'` inserts `(c.x, insVal)` into `c.d`. -/
  ins_eq : c.opMode = 1 → ∃ hv : insVal < V,
    d' = Function.update c.d c.x
      (some ⟨insVal, hv.trans_eq (canonicalSchedule_valBound h).symm⟩)
  /-- In delete mode (`opMode = 2`), `d'` deletes `c.x` from `c.d` (`insVal` is unconstrained). -/
  del_eq : c.opMode = 2 → d' = Function.update c.d c.x none

/-- Under `GlobalRehashDictMode`, the updated dictionary's padded domain equals `c.S'`. -/
theorem GlobalRehashDictMode.paddedDom_eq {h : ValidRegime U V n R p_min q_min p_max q_max}
    {c : GlobalSampleCtx h} {insVal : ℕ} {d' : (canonicalSchedule h).PaddedDict}
    (hd' : GlobalRehashDictMode c insVal d') :
    (canonicalSchedule h).paddedDom d' = c.S' := by
  rcases c.trigger with ⟨hop, _, hS', _⟩ | ⟨hop, _, hS', _⟩
  · obtain ⟨_, heq⟩ := hd'.ins_eq hop
    rw [heq, (canonicalSchedule h).paddedDom_update_some, hS']
  · rw [hd'.del_eq hop, (canonicalSchedule h).paddedDom_update_none, hS']

/-- Every constant `v ≤ 3` fits in `c.w` bits since `4 ≤ 2 * n ≤ U < 2 ^ c.w`. -/
theorem grFits_le_three {h : ValidRegime U V n R p_min q_min p_max q_max}
    (c : GlobalSampleCtx h) {v : ℕ} (hv : v ≤ 3) : Fits c.w v := by
  have ⟨h2n, hn, hU⟩ : 2 * n ≤ U ∧ 2 ≤ n ∧ U < 2 ^ c.w :=
    ⟨h.two_mul_n_le_univ, h.two_le_n, c.u_fit⟩
  exact show v < 2 ^ c.w by omega

/-- Seven-port `physSig` readiness for global-rehash emitters: `Data.Bounded`, `CfgRep` on `.cfg`,
and cell width `w`, minimum canonical frontier, and `Fits w` frontier on `.core`, `.overflowCnt`,
and `.overflowSlots`. No extra width or frontier assumptions are placed on `.rootPref`,
`.bridgeSeed`, or `.rKeys`. -/
structure PhysRehashReady {r : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (x : AddressSpace.Data PhysPort r) : Prop where
  /-- All registers and all seven physical address spaces are bounded at CPU width `w`. -/
  bounded : x.Bounded w
  /-- Read-only `PhysPort.cfg` holds the `95` canonical `base = 0` configuration words. -/
  cfg : CfgRep h w (x.addressSpaces .cfg)
  /-- `PhysPort.core` has cell width `w`. -/
  core_width : (x.addressSpaces .core).width = w
  /-- `PhysPort.core` covers `[0, coreWords h w)` (equal to `physPortWords h w .core`). -/
  core_fr : coreWords h w ≤ (x.addressSpaces .core).frontier
  /-- `PhysPort.core` frontier fits in a `w`-bit word. -/
  core_fr_fits : Fits w (x.addressSpaces .core).frontier
  /-- `PhysPort.overflowCnt` has cell width `w`. -/
  cnt_width : (x.addressSpaces .overflowCnt).width = w
  /-- `PhysPort.overflowCnt` covers `physPortWords h w .overflowCnt` words. -/
  cnt_fr : physPortWords h w .overflowCnt ≤ (x.addressSpaces .overflowCnt).frontier
  /-- `PhysPort.overflowCnt` frontier fits in a `w`-bit word. -/
  cnt_fr_fits : Fits w (x.addressSpaces .overflowCnt).frontier
  /-- `PhysPort.overflowSlots` has cell width `w`. -/
  slots_width : (x.addressSpaces .overflowSlots).width = w
  /-- `PhysPort.overflowSlots` covers `physPortWords h w .overflowSlots` words. -/
  slots_fr : physPortWords h w .overflowSlots ≤ (x.addressSpaces .overflowSlots).frontier
  /-- `PhysPort.overflowSlots` frontier fits in a `w`-bit word. -/
  slots_fr_fits : Fits w (x.addressSpaces .overflowSlots).frontier

/-- Seven-port `physSig` exit frame preserving `Data.Bounded`, the four untouched ports (`.cfg`,
`.rootPref`, `.bridgeSeed`, `.rKeys`) verbatim, the cell width and frontier of all seven
`PhysPort`s (including `.core`, `.overflowCnt`, and `.overflowSlots`), every register outside `tmp`,
and every `PhysPort.core` word at or above `coreWords h w`. -/
structure PhysRehashFrame {r m : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (tmp : Fin m → Fin r) (x z : AddressSpace.Data PhysPort r) : Prop where
  /-- All registers and all seven physical address spaces remain bounded at CPU width `w`. -/
  bounded : z.Bounded w
  /-- `.cfg`, `.rootPref`, `.bridgeSeed`, and `.rKeys` are preserved verbatim. -/
  other_ports : ∀ q : PhysPort,
    q ≠ .core → q ≠ .overflowCnt → q ≠ .overflowSlots →
    z.addressSpaces q = x.addressSpaces q
  /-- Every one of the seven `PhysPort`s keeps its initial cell width. -/
  width_eq : ∀ q : PhysPort, (z.addressSpaces q).width = (x.addressSpaces q).width
  /-- Every one of the seven `PhysPort`s keeps its initial frontier. -/
  frontier_eq : ∀ q : PhysPort, (z.addressSpaces q).frontier = (x.addressSpaces q).frontier
  /-- Every register outside `Set.range tmp` is unchanged. -/
  regs_eq : ∀ i : Fin r, (∀ j : Fin m, tmp j ≠ i) → z.regs i = x.regs i
  /-- Every `PhysPort.core` memory word in `[coreWords h w, ∞)` is unchanged. -/
  core_tail : ∀ idx : ℕ, coreWords h w ≤ idx →
    (z.addressSpaces .core).mem idx = (x.addressSpaces .core).mem idx

/-- Bundled `base = 0` header, static-table, primary-seed readiness, minimap-table, and Pascal-table
invariants carried across global-rehash migration and resampling. -/
structure GlobalCoreMeta {h : ValidRegime U V n R p_min q_min p_max q_max}
    (c : GlobalSampleCtx h) (seeds : (canonicalSchedule h).SeedAssignment)
    (mem : ℕ → ℕ) : Prop where
  /-- Sentinel counter and `1`-bit pad-cardinality flag in `CoreRegion.hdr`. -/
  hdr_rep :
    let P := canonicalSchedule h
    let rh := coreView h c.w 0 mem .hdr
    rh.readBits 0 (sentCountBitsOf P) = c.st.sentCount ∧
      c.padCard ≤ 1 ∧ rh.readBits (sentCountBitsOf P) 1 = c.padCard
  /-- Shared static tables (including `c.scheme`) in `CoreRegion.tabs`. -/
  tabs_rep : StaticTabsRep (canonicalSchedule h) c.w c.scheme (coreView h c.w 0 mem .tabs)
  /-- Primary-bank seeds, level descriptors, and `clmul` table are ready for `seeds`. -/
  ready : SeedsAndDescReady h c.w 0 seeds mem
  /-- Shared leaf minimap lookup tables are valid. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h c.w 0).mm
    (leafX (canonicalSchedule h)) c.scheme mem
  /-- Persistent Pascal binomial table `chooseTab` is valid. -/
  choose_rep : ChooseTabRep (canonicalTreeLayout h c.w 0).mm (canonicalTreeLayout h c.w 0).mmRep
    (chooseTabOffOf (canonicalSchedule h)) mem

variable {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Project `PhysRehashReady` to `CoreRehashReady` on `physToCore x`. -/
theorem PhysRehashReady.toCore {r w : ℕ} {x : AddressSpace.Data PhysPort r}
    (hx : PhysRehashReady h w x) :
    CoreRehashReady h w (physToCore x) :=
  ⟨⟨hx.bounded.1, fun p => hx.bounded.2 p.toPhys⟩, hx.cfg, hx.core_width, hx.core_fr,
    hx.core_fr_fits⟩

/-- Extract `Memory.WellFormed` on `PhysPort.core` from `PhysRehashReady`. -/
theorem PhysRehashReady.core_wf {r w : ℕ} {x : AddressSpace.Data PhysPort r}
    (hx : PhysRehashReady h w x) :
    Memory.WellFormed w ⟨(x.addressSpaces .core).mem, (x.addressSpaces .core).frontier⟩ :=
  hx.toCore.wf

/-- Reflexive `PhysRehashFrame` on any bounded state. -/
theorem PhysRehashFrame.refl {r m w : ℕ} (tmp : Fin m → Fin r) {x : AddressSpace.Data PhysPort r}
    (hbd : x.Bounded w) : PhysRehashFrame h w tmp x x :=
  ⟨hbd, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Compose a `PhysRehashFrame` with a second frame whose modified registers lie in `tmp`. -/
theorem PhysRehashFrame.trans {r m₁ m₂ w : ℕ} {tmp : Fin m₁ → Fin r} {sub : Fin m₂ → Fin r}
    {x y z : AddressSpace.Data PhysPort r} (h₁ : PhysRehashFrame h w tmp x y)
    (h₂ : PhysRehashFrame h w sub y z)
    (hsub : ∀ j, ∃ k, tmp k = sub j) : PhysRehashFrame h w tmp x z :=
  ⟨h₂.bounded,
    fun q h1 h2 h3 => (h₂.other_ports q h1 h2 h3).trans (h₁.other_ports q h1 h2 h3),
    fun q => (h₂.width_eq q).trans (h₁.width_eq q),
    fun q => (h₂.frontier_eq q).trans (h₁.frontier_eq q),
    fun i hi => (h₂.regs_eq i fun j he =>
      Exists.elim (hsub j) fun k hk => hi k (hk.trans he)).trans (h₁.regs_eq i hi),
    fun idx hidx => (h₂.core_tail idx hidx).trans (h₁.core_tail idx hidx)⟩

/-- Transport `PhysRehashReady` across a `PhysRehashFrame`. -/
theorem PhysRehashFrame.toReady {r m w : ℕ} {tmp : Fin m → Fin r}
    {x z : AddressSpace.Data PhysPort r}
    (hf : PhysRehashFrame h w tmp x z) (hx : PhysRehashReady h w x) : PhysRehashReady h w z :=
  ⟨hf.bounded,
    Eq.mpr (congrArg (CfgRep h w) (hf.other_ports .cfg (by decide) (by decide) (by decide))) hx.cfg,
    (hf.width_eq .core).trans hx.core_width,
    hx.core_fr.trans_eq (hf.frontier_eq .core).symm,
    (hf.frontier_eq .core).trans_lt hx.core_fr_fits,
    (hf.width_eq .overflowCnt).trans hx.cnt_width,
    hx.cnt_fr.trans_eq (hf.frontier_eq .overflowCnt).symm,
    (hf.frontier_eq .overflowCnt).trans_lt hx.cnt_fr_fits,
    (hf.width_eq .overflowSlots).trans hx.slots_width,
    hx.slots_fr.trans_eq (hf.frontier_eq .overflowSlots).symm,
    (hf.frontier_eq .overflowSlots).trans_lt hx.slots_fr_fits⟩

/-- Extend a `PhysRehashFrame` after writing a fitting word `v` into `tmp k`. -/
theorem PhysRehashFrame.setReg {r m w v : ℕ} {tmp : Fin m → Fin r}
    {x z : AddressSpace.Data PhysPort r}
    (hf : PhysRehashFrame h w tmp x z) (k : Fin m) (hv : Fits w v) :
    PhysRehashFrame h w tmp x (z.set (tmp k) v) :=
  ⟨hf.bounded.set hv, hf.other_ports, hf.width_eq, hf.frontier_eq,
    fun i hi => by
      rw [AddressSpace.Data.set_regs, Function.update_of_ne (hi k).symm]
      exact hf.regs_eq i hi,
    hf.core_tail⟩

private theorem pc_notMem_toPhys {q : PhysPort} (h1 : q ≠ .cfg) (h2 : q ≠ .core) :
    q ∉ Set.range CorePort.toPhys := by
  rintro ⟨p, rfl⟩
  cases p with
  | cfg => exact h1 rfl
  | core => exact h2 rfl

private theorem pc_embed_self {r : ℕ} (x : AddressSpace.Data PhysPort r) :
    (physToCore x).embedPort CorePort.toPhys x.addressSpaces = x :=
  Cslib.WordRAM.AddressSpace.Data.ext rfl (funext fun q => by
    cases q with
    | cfg => exact CorePort.toPhys_injective.extend_apply _ _ .cfg
    | core => exact CorePort.toPhys_injective.extend_apply _ _ .core
    | _ => exact Function.extend_apply' _ _ _ (pc_notMem_toPhys (by decide) (by decide)))

private theorem pc_embedPeak_eq {r : ℕ} (x : AddressSpace.Data PhysPort r) {pk : CorePort → ℕ}
    (hpk : ∀ t, pk t = ((physToCore x).addressSpaces t).frontier) (q : PhysPort) :
    Cslib.WordRAM.AddressSpace.embedPeak CorePort.toPhys x.addressSpaces pk q =
      (x.addressSpaces q).frontier := by
  cases q with
  | cfg => exact (Cslib.WordRAM.AddressSpace.embedPeak_apply_self
      CorePort.toPhys_injective _ _ .cfg).trans (hpk .cfg)
  | core => exact (Cslib.WordRAM.AddressSpace.embedPeak_apply_self
      CorePort.toPhys_injective _ _ .core).trans (hpk .core)
  | _ => exact Cslib.WordRAM.AddressSpace.embedPeak_apply_notMem _ _ _
           (pc_notMem_toPhys (by decide) (by decide))

private theorem pc_embed_frame {r m w : ℕ} {tmp : Fin m → Fin r} {x : AddressSpace.Data PhysPort r}
    {zc : AddressSpace.Data CorePort r} (hx : PhysRehashReady h w x)
    (hf : CoreRehashFrame h w tmp (physToCore x) zc) :
    let z := zc.embedPort CorePort.toPhys x.addressSpaces
    PhysRehashFrame h w tmp x z ∧ z.addressSpaces .core = zc.addressSpaces .core ∧
      (∀ q : PhysPort, q ≠ .core → z.addressSpaces q = x.addressSpaces q) := by
  intro z
  have hco : z.addressSpaces .core = zc.addressSpaces .core :=
    CorePort.toPhys_injective.extend_apply zc.addressSpaces x.addressSpaces .core
  have hnc (q : PhysPort) (hq : q ≠ .core) : z.addressSpaces q = x.addressSpaces q := by
    cases q with
    | core => exact absurd rfl hq
    | cfg => exact (CorePort.toPhys_injective.extend_apply _ _ .cfg).trans hf.cfg_eq
    | _ => exact Function.extend_apply' _ _ _ (pc_notMem_toPhys (by decide) (by decide))
  refine ⟨⟨⟨hf.bounded.1, fun q => ?_⟩, fun q h1 _ _ => hnc q h1, fun q => ?_, fun q => ?_,
    hf.regs_eq, fun idx hidx => ?_⟩, hco, hnc⟩
  · by_cases hq : q = .core
    · rw [hq, hco]
      exact hf.bounded.2 .core
    · rw [hnc q hq]
      exact hx.bounded.2 q
  · by_cases hq : q = .core
    · rw [hq, hco]
      exact hf.width_eq.trans hx.core_width.symm
    · rw [hnc q hq]
  · by_cases hq : q = .core
    · rw [hq, hco]
      exact hf.frontier_eq
    · rw [hnc q hq]
  · rw [hco]
    exact hf.tail_eq idx hidx

private theorem pc_liftCorePeak {r m w bound : ℕ} {code : AddressSpace.Code coreSig .exact r}
    {tmp : Fin m → Fin r} {x : AddressSpace.Data PhysPort r} {yc : AddressSpace.Data CorePort r}
    (hx : PhysRehashReady h w x)
    (hex : CodeExecPeak w code (physToCore x)
      (fun z pk => z = yc ∧ ∀ t, pk t = ((physToCore x).addressSpaces t).frontier) bound)
    (hf : CoreRehashFrame h w tmp (physToCore x) yc) :
    ∃ y : AddressSpace.Data PhysPort r,
      CodeExecPeak w (code.mapPort CorePort.toPhys coreSig_le_physSig) x
        (fun z pk => z = y ∧ ∀ q, pk q = (x.addressSpaces q).frontier) bound ∧
      PhysRehashFrame h w tmp x y ∧ y.regs = yc.regs ∧
      y.addressSpaces .core = yc.addressSpaces .core ∧
      ∀ q : PhysPort, q ≠ .core → y.addressSpaces q = x.addressSpaces q := by
  have hmap := hex.mapPort CorePort.toPhys CorePort.toPhys_injective coreSig_le_physSig
    x.addressSpaces
  rw [pc_embed_self x] at hmap
  obtain ⟨hpf, hco, hnc⟩ := pc_embed_frame hx hf
  exact ⟨yc.embedPort CorePort.toPhys x.addressSpaces,
    hmap.mono (fun _ _ ⟨_, _, ⟨hz, hpk⟩, hy, hpe⟩ =>
      ⟨hy.trans (congrArg (fun d : AddressSpace.Data CorePort r =>
          d.embedPort CorePort.toPhys x.addressSpaces) hz),
        fun q => (congrFun hpe q).trans (pc_embedPeak_eq x hpk q)⟩) le_rfl,
    hpf, rfl, hco, hnc⟩

/-- Lift a distributional `coreSig` `CodeExecDist` step onto `physSig`, preserving a `.core`-memory
observable law and leaving all six non-`.core` ports verbatim on every supported outcome. -/
theorem liftCoreDist {r m w : ℕ} {α : Type} {code : AddressSpace.Code coreSig .exact r}
    {tmp : Fin m → Fin r}
    {x : AddressSpace.Data PhysPort r} {T : ℝ≥0∞} {μc : PMF (AddressSpace.Data CorePort r)}
    {P : (Fin r → ℕ) → (ℕ → ℕ) → Prop} (obs : (ℕ → ℕ) → α)
    (hx : PhysRehashReady h w x)
    (hex : CodeExecDist w code (physToCore x)
      (fun t => ((physToCore x).addressSpaces t).frontier) T μc)
    (hsup : ∀ zc ∈ μc.support, CoreRehashFrame h w tmp (physToCore x) zc ∧
      P zc.regs (zc.addressSpaces .core).mem) :
    ∃ μ : PMF (AddressSpace.Data PhysPort r),
      CodeExecDist w (code.mapPort CorePort.toPhys coreSig_le_physSig) x
        (fun q => (x.addressSpaces q).frontier) T μ ∧
      μ.map (fun z => obs (z.addressSpaces .core).mem) =
        μc.map (fun zc => obs (zc.addressSpaces .core).mem) ∧
      ∀ z ∈ μ.support, PhysRehashFrame h w tmp x z ∧
        (∀ q : PhysPort, q ≠ .core → z.addressSpaces q = x.addressSpaces q) ∧
        P z.regs (z.addressSpaces .core).mem := by
  let emb : AddressSpace.Data CorePort r → AddressSpace.Data PhysPort r :=
    Cslib.WordRAM.AddressSpace.Data.embedPort CorePort.toPhys x.addressSpaces
  have hmap := hex.mapPort CorePort.toPhys CorePort.toPhys_injective coreSig_le_physSig
    x.addressSpaces
  rw [pc_embed_self x, funext (pc_embedPeak_eq x
    (pk := fun t => ((physToCore x).addressSpaces t).frontier) (fun _ => rfl))] at hmap
  refine ⟨μc.map emb, hmap, ?_, fun z hz => ?_⟩
  · rw [PMF.map_comp]
    refine congrArg (fun f : AddressSpace.Data CorePort r → α => μc.map f) (funext fun zc => ?_)
    have hco : (emb zc).addressSpaces .core = zc.addressSpaces .core :=
      CorePort.toPhys_injective.extend_apply zc.addressSpaces x.addressSpaces .core
    exact congrArg (fun b : Cslib.WordRAM.AddressSpace => obs b.mem) hco
  · obtain ⟨zc, hzc, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨hf, hP⟩ := hsup zc hzc
    obtain ⟨hpf, hco, hnc⟩ := pc_embed_frame hx hf
    refine ⟨hpf, hnc, ?_⟩
    change P zc.regs ((emb zc).addressSpaces .core).mem
    rwa [hco]

/-- Execute a `work = 0` `coreSig` `Store.Realizes.Spec` step lifted onto `physSig` with step bound
`C * (c + 1)`, exact initial-frontier peaks, and all six non-`.core` ports preserved verbatim. -/
theorem runCoreStorePhys {k l nS C r w c : ℕ} {δ α : Type}
    {p : δ → Store.Prog coreSig α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → AddressSpaceStore CorePort → Prop}
    {emit : ∀ {r' : ℕ}, (Fin k → Fin r') → (Fin (l + nS + 1) → Fin r') →
      AddressSpace.Code coreSig .exact r'}
    {src : Fin k → Fin r} {tmp : Fin (l + nS + 1) → Fin r} {d : δ}
    {x : AddressSpace.Data PhysPort r}
    {F : StoreFootprint CorePort} {Q : α → (ℕ → ℕ) → Prop}
    (hspec : Store.Realizes.Spec coreSig .exact p input output safe (fun _ _ => 0) nS C emit)
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : PhysRehashReady h w x) (hin : x.regs ∘ src = input d)
    (hsafe : safe w d (physToCore x).addressSpaces)
    (hst : Store.StoreTriple w (physToCore x).addressSpaces (p d) c F fun res s' =>
      s' .cfg = (physToCore x).addressSpaces .cfg ∧
      (∀ idx, totalSpaceWords h w ≤ idx → idx < (x.addressSpaces .core).frontier →
        (s' .core).mem idx = (x.addressSpaces .core).mem idx) ∧
      Q res (s' .core).mem) :
    ∃ (res : α) (y : AddressSpace.Data PhysPort r),
      CodeExecPeak w ((emit src tmp).mapPort CorePort.toPhys coreSig_le_physSig) x
        (fun z pk => z = y ∧ ∀ q, pk q = (x.addressSpaces q).frontier) (C * (c + 1)) ∧
      PhysRehashFrame h w tmp x y ∧
      (∀ q : PhysPort, q ≠ .core → y.addressSpaces q = x.addressSpaces q) ∧
      (∀ i : Fin l, y.regs (tmp (Fin.castAdd (nS + 1) i)) = output res i) ∧
      Q res (y.addressSpaces .core).mem := by
  obtain ⟨res, yc, hex, hcf, hout, hcost, _, _, hQ⟩ :=
    runStoreStep hspec htmp hdisj hx.toCore hin hsafe hst
      (fun _ _ hq => hq.1) (fun _ _ ⟨_, htl, _⟩ => htl)
  obtain ⟨y, hp, hpf, hreg, hco, hnc⟩ := pc_liftCorePeak hx hex hcf
  refine ⟨res, y, hp.mono (fun _ _ hz => hz) (Nat.mul_le_mul_left C (Nat.add_le_add_right hcost 1)),
    hpf, hnc, fun i => (congrFun hreg _).trans (hout i), ?_⟩
  rwa [hco]

/-- Execute a `work = 0` `physSig` `Store.Realizes.Spec` step touching only `.core`,
`.overflowCnt`, and `.overflowSlots` with step bound `C * (c + 1)`, exact initial-frontier peaks,
and a full `PhysRehashFrame` (extending the `.core` tail to `[coreWords h w, ∞)` via
`zero_above`). -/
theorem runPhysStore {k l nS C r w c : ℕ} {δ α : Type}
    {p : δ → Store.Prog physSig α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → AddressSpaceStore PhysPort → Prop}
    {emit : ∀ {r' : ℕ}, (Fin k → Fin r') → (Fin (l + nS + 1) → Fin r') →
      AddressSpace.Code physSig .exact r'}
    {src : Fin k → Fin r} {tmp : Fin (l + nS + 1) → Fin r} {d : δ}
    {x : AddressSpace.Data PhysPort r}
    {F : StoreFootprint PhysPort} {Q : α → AddressSpaceStore PhysPort → Prop}
    (hspec : Store.Realizes.Spec physSig .exact p input output safe (fun _ _ => 0) nS C emit)
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : PhysRehashReady h w x) (hin : x.regs ∘ src = input d)
    (hsafe : safe w d x.addressSpaces) (hst : Store.StoreTriple w x.addressSpaces (p d) c F Q)
    (hoth : ∀ res s', Q res s' → ∀ q : PhysPort,
      q ≠ .core → q ≠ .overflowCnt → q ≠ .overflowSlots → s' q = x.addressSpaces q)
    (htl : ∀ res s', Q res s' → ∀ idx, totalSpaceWords h w ≤ idx →
      idx < (x.addressSpaces .core).frontier →
      (s' .core).mem idx = (x.addressSpaces .core).mem idx) :
    ∃ (res : α) (y : AddressSpace.Data PhysPort r),
      CodeExecPeak w (emit src tmp) x
        (fun z pk => z = y ∧ ∀ q, pk q = (x.addressSpaces q).frontier) (C * (c + 1)) ∧
      PhysRehashFrame h w tmp x y ∧
      (∀ i : Fin l, y.regs (tmp (Fin.castAdd (nS + 1) i)) = output res i) ∧
      Q res y.addressSpaces := by
  obtain ⟨hv, hcost, hms, hQ⟩ := Store.storeTriple_iff.mp hst
  obtain ⟨y, hex, hys, hout, hregs⟩ := (hspec src tmp htmp hdisj).2 w d x hx.bounded hin hsafe hv
  obtain ⟨y', _, ⟨⟨hy', -⟩, hbd⟩, hfr, hpk, heq⟩ :=
    codeExecPeak_fixed_eq (fun q => by cases q <;> exact ⟨rfl, rfl⟩) (hex.post_bounded hx.bounded)
  subst y'
  rw [← hys] at hms hQ
  have htw : totalSpaceWords h w ≤ coreWords h w :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have htail (idx : ℕ) (hidx : coreWords h w ≤ idx) :
      (y.addressSpaces .core).mem idx = (x.addressSpaces .core).mem idx :=
    (lt_or_ge idx (x.addressSpaces .core).frontier).elim
      (htl _ _ hQ idx (htw.trans hidx))
      (fun hge => ((hbd.2 .core).zero_above ((hfr .core).trans_le hge)).trans
        ((hx.bounded.2 .core).zero_above hge).symm)
  exact ⟨_, y, heq.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun q => (congrFun hp q).trans (hpk q)⟩)
      (Nat.mul_le_mul_left C (by
        dsimp only
        omega)),
    ⟨hbd, hoth _ _ hQ, hms.width_eq, hfr, hregs, htail⟩, hout, hQ⟩

/-- Load `m` canonical configuration words from `PhysPort.cfg` into `dst` in `2 * m` steps, leaving
all seven physical ports unchanged. -/
theorem emitCfgWordsPhys_exec {r m w : ℕ} (slots : Fin m → ℕ) (dst : Fin m → Fin r)
    {x : AddressSpace.Data PhysPort r} (hx : PhysRehashReady h w x)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hdst : Function.Injective dst) (hlt : ∀ i, slots i < cfgWords) :
    ∃ y : AddressSpace.Data PhysPort r,
      CodeExecPeak w ((emitCfgWords m slots dst).mapPort CorePort.toPhys coreSig_le_physSig) x
        (fun z pk => z = y ∧ ∀ q, pk q = (x.addressSpaces q).frontier) (2 * m) ∧
      PhysRehashFrame h w dst x y ∧ y.addressSpaces = x.addressSpaces ∧
      ∀ i : Fin m, y.regs (dst i) = canonicalCfgWord h w (slots i) := by
  obtain ⟨yc, hs, has, hout⟩ := loadCfg_step (L := coreWords h w) h hU hV slots hlt hdst le_rfl
    hx.toCore.bounded hx.cfg
  have hcf : CoreRehashFrame h w dst (physToCore x) yc :=
    ⟨hs.bounded, hs.cfg_eq, hs.width_eq.trans hx.core_width, hs.fr_eq, hs.regs_eq, hs.tail_eq⟩
  obtain ⟨y, hp, hpf, hrg, hco, hnc⟩ := pc_liftCorePeak hx hs.exec hcf
  refine ⟨y, hp, hpf, funext fun q => ?_, fun i => (congrFun hrg _).trans (hout i)⟩
  by_cases hq : q = .core
  · rw [hq]
    exact hco.trans (congrFun has .core)
  · exact hnc q hq

end Contracts

/-- Emitter type for the `7`-word level-`1` subtree-rehash code with scratch width `nScr`. -/
abbrev RehLvl1Emit (nScr : ℕ) :=
  ∀ {r : ℕ}, (Fin 7 → Fin r) → (Fin (1 + nScr) → Fin r) → AddressSpace.Code coreSig .exact r

/-- Relaxed level-`1` subtree-rehash contract with unamortized expected step bound
`cReh * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2`. -/
@[expose] def RehLvl1Spec (nScr cReh : ℕ) (emit : RehLvl1Emit nScr) : Prop :=
  ∀ {r : ℕ} (src : Fin 7 → Fin r) (tmp : Fin (1 + nScr) → Fin r),
    Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
    ¬(emit src tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w delValExp : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme
        (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
        ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
      {st : (canonicalSchedule h).TreeState} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
      {seeds : (canonicalSchedule h).SeedAssignment}
      {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
      {S_dom S_new : Finset (Fin (canonicalSchedule h).paddedUniv)}
      {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
      {valOf valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
      {a : PrePassArgs} (x : AddressSpace.Data CorePort r),
      CoreRehashReady h w x → x.regs ∘ src = encode a →
      RehashLvl1Ctx h w delValExp scheme st cnts vals seeds u₁ S_dom S_new sl valOf valNew a
        (x.addressSpaces .core).mem →
      let P := canonicalSchedule h
      let len := (seeds.activeAt S_new 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card
      ∃ μ : PMF (AddressSpace.Data CorePort r),
        CodeExecDist w (emit src tmp) x (fun t => (x.addressSpaces t).frontier)
          ((cReh * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2 : ℕ) : ℝ≥0∞) μ ∧
        (P.nLow 1 ≤ len → μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
          subtreeSeedPMF P (canonicalSchedule_concentrationReady h) S_new 1 u₁ seeds) ∧
        ∀ z ∈ μ.support, CoreRehashFrame h w tmp x z ∧
          z.regs (tmp ⟨0, Nat.add_pos_left Nat.one_pos nScr⟩) = delValExp ∧
          RehashLvl1Post h w a.opMode len scheme seeds S_new u₁ valNew cnts vals
            (x.addressSpaces .core).mem (z.addressSpaces .core).mem

/-- Extract a `RehLvl1Spec` emitter from `SubtreeRehash.exists_subtreeRehash_core`. -/
theorem exists_rehLvl1 : ∃ (nScr cReh : ℕ) (emit : RehLvl1Emit nScr),
    RehLvl1Spec nScr cReh emit := by
  obtain ⟨nScr, cPot, cTot, emit, hE⟩ := exists_subtreeRehash_core
  refine ⟨nScr, cPot * cTot, emit, fun src tmp htmp hdisj => ?_⟩
  obtain ⟨hnw, hlvl1, _⟩ := hE src tmp htmp hdisj
  refine ⟨hnw, fun x hx hin ctx => ?_⟩
  obtain ⟨μ, T, hex, hlaw, hsup, hT, _, _⟩ := hlvl1 x hx hin ctx
  exact ⟨μ, hex.mono (hT.trans_eq (congrArg (fun k : ℕ => (k : ℝ≥0∞)) (by ring))), hlaw, hsup⟩

/-- Prove `regs ∘ src = encode a` for `PrePassArgs` from its seven coordinate equalities. -/
theorem grEncPrePassArgs_eq {r : ℕ} {regs : Fin r → ℕ} {src : Fin 7 → Fin r} {a : PrePassArgs}
    (h0 : regs (src 0) = a.lvl0) (h1 : regs (src 1) = a.opMode) (h2 : regs (src 2) = a.keyTag)
    (h3 : regs (src 3) = a.keyA) (h4 : regs (src 4) = a.keyB) (h5 : regs (src 5) = a.subRoot)
    (h6 : regs (src 6) = a.insVal) : regs ∘ src = encode a :=
  funext fun i => match i with
    | ⟨0, _⟩ => h0.trans (encPrePassArgs_coord_0 a).symm
    | ⟨1, _⟩ => h1.trans (encPrePassArgs_coord_1 a).symm
    | ⟨2, _⟩ => h2.trans (encPrePassArgs_coord_2 a).symm
    | ⟨3, _⟩ => h3.trans (encPrePassArgs_coord_3 a).symm
    | ⟨4, _⟩ => h4.trans (encPrePassArgs_coord_4 a).symm
    | ⟨5, _⟩ => h5.trans (encPrePassArgs_coord_5 a).symm
    | ⟨6, _⟩ => h6.trans (encPrePassArgs_coord_6 a).symm

/-! ## Section 2: Shared Framing, Level-`1` Routing, and Cost Bounds -/

section SharedFraming

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Advance `GlobalCoreMeta` across a `RehashLvl1Post` (recovering `ready`, `mm_rep`, and
`choose_rep` from the postcondition, and framing `.hdr` and `.tabs` via `rehashLvl1Fp`). -/
theorem GlobalCoreMeta.of_rehash {h : ValidRegime U V n R p_min q_min p_max q_max}
    {c : GlobalSampleCtx h} {op len : ℕ} {seeds : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {m₀ m₁ : ℕ → ℕ}
    (hm : GlobalCoreMeta c seeds m₀)
    (hp : RehashLvl1Post h c.w op len c.scheme seeds S u₁ valOf cnts vals m₀ m₁) :
    GlobalCoreMeta c (coreSeedsOf h c.w m₁) m₁ := by
  obtain ⟨hhr, htr⟩ := hdr_tabs_of_toBits rfl
    (hp.modifies.toBits_eq (t := .hdr) (Set.notMem_empty _) Set.notMem_empty)
    (hp.modifies.toBits_eq (t := .tabs) (Set.notMem_empty _) Set.notMem_empty)
    hm.hdr_rep hm.tabs_rep
  exact ⟨hhr, htr, hp.ready, hp.mm_rep, hp.choose_rep⟩

/-- `prim1OfPaddedKey` inverts `liftPrimOne` at any level-`1` root. -/
theorem grPrim1_lift {P : TreeSchedule} (g : P.SeedAssignment) (u : Fin (P.numNodes 1))
    (p : P.PrimId 1) : prim1OfPaddedKey P (liftPrimOne g u p) = p :=
  (primCoordAt_one_snd_eq g (Nat.one_le_of_lt P.two_le_depth) _).symm.trans
    (congrArg Prod.snd (primCoordAt_one_liftPrimOne g (Nat.one_le_of_lt P.two_le_depth) u p))

/-- `liftPrimOne` depends only on the level-`0` seed row. -/
theorem grLiftPrimOne_congr {P : TreeSchedule} {s₁ s₂ : P.SeedAssignment}
    (h0 : s₁.seed 0 (Nat.zero_le _) = s₂.seed 0 (Nat.zero_le _))
    (u : Fin (P.numNodes 1)) (p : P.PrimId 1) :
    liftPrimOne s₁ u p = liftPrimOne s₂ u p := by
  have h1d := Nat.one_le_of_lt P.two_le_depth
  have heq : s₁.primCoordAt 1 h1d (liftPrimOne s₂ u p) = (u, p) := by
    rw [s₁.primCoordAt_one,
      TreeSchedule.SeedAssignment.primZeroToOneEquiv_congr _ (congrFun h0 _),
      ← s₂.primCoordAt_one h1d]
    exact primCoordAt_one_liftPrimOne s₂ h1d u p
  exact (congrArg (liftPrimOne s₁ u) (grPrim1_lift s₂ u p).symm).trans
    (liftPrimOne_prim1OfPaddedKey s₁ h1d (congrArg Prod.fst heq))

/-- Every key in `A.map (liftPrimOne s₀ u)` is active at `(1, u)` under any `seeds` sharing `s₀`'s
level-`0` seed row. -/
theorem grActiveAt_one_map_lift {P : TreeSchedule} {s₀ seeds : P.SeedAssignment}
    (h0 : seeds.seed 0 (Nat.zero_le _) = s₀.seed 0 (Nat.zero_le _))
    (h1d : 1 ≤ P.depth) (u : Fin (P.numNodes 1)) (A : Finset (P.PrimId 1)) :
    seeds.activeAt (A.map (liftPrimOne s₀ u)) 1 h1d u = A.map (liftPrimOne s₀ u) := by
  ext y
  rw [mem_activeAt_iff, and_iff_left_iff_imp]
  intro hy
  obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hy
  rw [← grLiftPrimOne_congr h0 u p]
  exact congrArg Prod.fst (primCoordAt_one_liftPrimOne seeds h1d u p)

/-- Membership in a level-`1` `primSetAt` holds iff the lifted padded key belongs to `S`. -/
theorem grMem_primSetAt_one_iff {P : TreeSchedule} (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (h1d : 1 ≤ P.depth) (u : Fin (P.numNodes 1))
    (p : P.PrimId 1) : p ∈ g.primSetAt S 1 h1d u ↔ liftPrimOne g u p ∈ S := by
  simp only [TreeSchedule.SeedAssignment.primSetAt, Finset.mem_image, mem_activeAt_iff,
    primCoordAt_one_snd_eq]
  constructor
  · rintro ⟨y, ⟨hyS, hyu⟩, rfl⟩
    rwa [liftPrimOne_prim1OfPaddedKey g h1d hyu]
  · intro hS
    exact ⟨liftPrimOne g u p,
      ⟨hS, congrArg Prod.fst (primCoordAt_one_liftPrimOne g h1d u p)⟩, grPrim1_lift g u p⟩

/-- Transport `NodeStoreSem` at a node `(j, v)` outside `P.InSubtree 1 u₁` across a seed update
that preserves every seed outside `P.InSubtree 1 u₁`. -/
theorem grNodeStoreSem_of_sibling {P : TreeSchedule} {g₁ g₂ : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {sl : Fin P.paddedUniv → ℕ}
    {valOf : Fin P.paddedUniv → Fin P.valBound} {u₁ : Fin (P.numNodes 1)}
    {j : ℕ} {h1j : 1 ≤ j} {hjd : j ≤ P.depth} {v : Fin (P.numNodes j)}
    {dom : Finset (Fin (2 ^ P.idBits j))}
    {qry : Fin (2 ^ P.idBits j) → Option (Fin (P.quotUniv j) × Fin P.valBound)}
    (hoff : ∀ i (hi : i ≤ P.depth) (w : Fin (P.numNodes i)),
      ¬P.InSubtree 1 u₁ i w → g₂.seed i hi w = g₁.seed i hi w)
    (hout : ¬P.InSubtree 1 u₁ j v)
    (hsem : NodeStoreSem g₁ S sl valOf h1j hjd v dom qry) :
    NodeStoreSem g₂ S sl valOf h1j hjd v dom qry :=
  hsem.congr_ancestors fun i hi =>
    hoff i (hi.trans hjd) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi hout)

/-- Replace `valOf` in `NodeStoreSem` by a map agreeing on `seeds.activeAt S j hjd v`. -/
theorem grNodeStoreSem_congr_val {P : TreeSchedule} {seeds : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {sl : Fin P.paddedUniv → ℕ}
    {v₁ v₂ : Fin P.paddedUniv → Fin P.valBound}
    {j : ℕ} {h1j : 1 ≤ j} {hjd : j ≤ P.depth} {v : Fin (P.numNodes j)}
    {dom : Finset (Fin (2 ^ P.idBits j))}
    {qry : Fin (2 ^ P.idBits j) → Option (Fin (P.quotUniv j) × Fin P.valBound)}
    (hsem : NodeStoreSem seeds S sl v₁ h1j hjd v dom qry)
    (hv : ∀ x ∈ seeds.activeAt S j hjd v, v₁ x = v₂ x) :
    NodeStoreSem seeds S sl v₂ h1j hjd v dom qry :=
  ⟨hsem.dom_eq, fun x hx hsl => by
    rw [← hv x hx]
    exact hsem.query_eq x hx hsl⟩

/-- Polynomial cost bounds reducing every global-rehash migration term to `n ^ 2`. -/
theorem grMigrate_cost_bounds (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let Tbr := 2 ^ bridgeStepBits P
    3 * (Tbr * P.delta 1 * P.numNodes 1 * P.nFloor 1 ^ 2) ≤ n ^ 2 ∧
    Tbr * P.delta 1 * P.numNodes 1 * (189 + scanRootCost P) ≤ n ^ 2 ∧
    189 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap ≤ n ^ 2 ∧
    46 * P.rootSlabSize + 57 ≤ 47 * P.nFloor 1 ^ 2 ∧
    36 * P.rootSlabSize + 19 ≤ 37 * P.nFloor 1 ^ 2 := by
  intro P Tbr
  set L := Nat.log 2 n
  have hL : 2560000 ≤ L := log_n_ge_2560000 h
  have h1d := Nat.one_le_of_lt P.two_le_depth
  have hnf : P.nFloor 1 ≤ 2 * L ^ 18 := (canonical_nFloor_one_bounds h).2.le.trans
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h.log_univ_le_sq_log 9)).trans_eq
      (show 2 * (L ^ 2) ^ 9 = 2 * L ^ 18 by ring))
  have h2d : 2 * P.delta 1 ≤ P.nFloor 1 := canonicalSchedule_two_mul_delta_le_nFloor h h1d
  have hT : Tbr ≤ 2048 * L ^ 6 := (canonical_two_pow_bridgeStepBits_bounds h).2.trans
    ((Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left h.log_univ_le_sq_log 3)).trans_eq
      (show 2048 * (L ^ 2) ^ 3 = 2048 * L ^ 6 by ring))
  have hKs64 : 64 ≤ P.rootSlabSize := canonical_rootSlabSize_ge_64 h
  have hNnf : P.numNodes 1 * P.nFloor 1 ≤ n :=
    (P.numNodes_mul_nFloor_le_cap h1d).trans_eq (canonicalSchedule_cap h)
  have hN1 : P.numNodes 1 ≤ n := canonical_numNodes_le_n h h1d
  have hsc : scanFilteredCost P ≤ 400 * (n * L ^ 7) := scanFilteredCost_le h
  have hTd : Tbr * P.delta 1 ≤ 2048 * L ^ 24 :=
    (Nat.mul_le_mul hT (show P.delta 1 ≤ L ^ 18 by omega)).trans_eq (by ring)
  have hmul (C D : ℕ) (hC : C ≤ 2560000) (hD : D ≤ 49) : n * (C * L ^ D) ≤ n ^ 2 :=
    (Nat.mul_le_mul_left n (const_mul_log_pow_le h hC hD)).trans_eq (sq n).symm
  have h3X : 3 * (Tbr * P.delta 1 * P.numNodes 1 * P.nFloor 1 ^ 2) ≤ n ^ 2 := by
    have h1 : 3 * (Tbr * P.delta 1 * P.numNodes 1 * P.nFloor 1 ^ 2) =
        3 * (Tbr * P.delta 1) * (P.numNodes 1 * P.nFloor 1) * P.nFloor 1 := by ring
    rw [h1]
    exact ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hTd) hNnf) hnf).trans_eq
      (show 3 * (2048 * L ^ 24) * n * (2 * L ^ 18) = n * (12288 * L ^ 42) by ring)).trans
      (hmul 12288 42 (by decide) (by decide))
  have hfind : Tbr * P.delta 1 * P.numNodes 1 * (189 + scanRootCost P) ≤ n ^ 2 := by
    have hN7 : P.numNodes 1 ≤ n * L ^ 7 :=
      hN1.trans (Nat.le_mul_of_pos_right n (Nat.one_le_pow 7 L (by omega)))
    have hsr : scanRootCost P * P.numNodes 1 ≤ scanFilteredCost P := by
      dsimp only [scanFilteredCost]
      omega
    have hsum : P.numNodes 1 * (189 + scanRootCost P) ≤ 589 * (n * L ^ 7) := by
      rw [Nat.mul_add, Nat.mul_comm (P.numNodes 1) 189,
        Nat.mul_comm (P.numNodes 1) (scanRootCost P)]
      omega
    rw [Nat.mul_assoc (Tbr * P.delta 1)]
    exact ((Nat.mul_le_mul hTd hsum).trans_eq
      (show 2048 * L ^ 24 * (589 * (n * L ^ 7)) = n * (1206272 * L ^ 31) by ring)).trans
      (hmul 1206272 31 (by decide) (by decide))
  have hprep : 189 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap ≤ n ^ 2 := by
    have h2 : 189 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap ≤
        2 * scanFilteredCost P := by
      dsimp only [scanFilteredCost]
      omega
    exact (h2.trans ((show 2 * scanFilteredCost P ≤ 800 * (n * L ^ 7) by omega).trans_eq
      (show 800 * (n * L ^ 7) = n * (800 * L ^ 7) by ring))).trans
      (hmul 800 7 (by decide) (by decide))
  have hKs_sq : P.rootSlabSize ≤ P.nFloor 1 ^ 2 :=
    (rootSlabSize_le_nFloor_one h).trans ((Nat.le_mul_self _).trans_eq (sq _).symm)
  exact ⟨h3X, hfind, hprep, by omega, by omega⟩

end SharedFraming

/-- Closed witness verifying `exists_rehLvl1` and width-free `physSig` lifting (tied to
`RehLvl1Spec`), together with `grMigrate_cost_bounds` at the `depth = 2`, `U = 2 ^ w - 1`,
`¬Fits w (U + n)` boundary. -/
private example :
    let s := thresholdLogN 1 2
    let L := 2 ^ (10 * s)
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    let n := 2 ^ L
    (∃ (nScr cReh : ℕ) (emit : RehLvl1Emit nScr),
      RehLvl1Spec nScr cReh emit ∧
      ¬((emit (r := 7 + (1 + nScr)) (Fin.castAdd (1 + nScr)) (Fin.natAdd 7)).mapPort
        CorePort.toPhys coreSig_le_physSig).ReadsWidth) ∧
    ∃ h : ValidRegime U 1 n (2 ^ (L - s)) 1 1 2 1,
      (canonicalSchedule h).depth = 2 ∧ ¬Fits w (U + n) ∧
      3 * (2 ^ bridgeStepBits (canonicalSchedule h) * (canonicalSchedule h).delta 1 *
        (canonicalSchedule h).numNodes 1 * (canonicalSchedule h).nFloor 1 ^ 2) ≤ n ^ 2 := by
  obtain ⟨nScr, cReh, emit, hE⟩ := exists_rehLvl1
  have hnw := (hE (Fin.castAdd (1 + nScr)) (Fin.natAdd 7) (Fin.natAdd_injective (1 + nScr) 7)
    (fun i j he => absurd (congrArg Fin.val he) (show i.val ≠ 7 + j.val by omega))).1
  obtain ⟨h, hd2, _, hnf⟩ := Ops.exists_validRegime_depth_two_overflow (V := 1) le_rfl
  exact ⟨⟨nScr, cReh, emit, hE, mt (readsWidth_mapPort ..).mp hnw⟩,
    h, hd2, hnf, (grMigrate_cost_bounds h).1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
