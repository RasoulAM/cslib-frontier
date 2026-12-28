/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
public import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.RouteZeroProg
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftRand
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready

/-!
# Reusable `coreSig` Execution and Lifting Helpers

Original formalization infrastructure for the subconstant-redundancy dynamic dictionary
([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5): a deterministic execution bundle `CoreStep`
and `Code.ofCode` lifting lemmas on the two-port `coreSig` interface (`CorePort.cfg` read-only,
`CorePort.core` anchored at `base = 0`) over `Basis.exact`.

## Main definitions

* `CoreStep`: deterministic `coreSig` execution bundle preserving boundedness, `CorePort.cfg`,
  `CorePort.core` width and frontier, core words at or above `L`, and registers outside `tmp`.
* `CoreForestGeom`: shared `base = 0` canonical pointer-width, level-`1` root-count, and pre-forest
  `coreWords` fit bounds under `U ≤ 2 ^ w`.
* `loadCfg01Code`: `(2 * k + 2)`-step `coreSig` prologue loading `k` `CorePort.cfg` slots into
  `tmp[0..k)` and setting `tmp[k] = 0` and `tmp[k + 1] = 1`.

## Main results

* `CoreStep.seq`, `CoreStep.mono_bound`, `CoreStep.of_reg`, `CoreStep.setOp`, `CoreStep.toDist`:
  sequential composition, step-bound widening, register-only introduction, single-op append, and
  point-mass `CodeExecDist` embedding for `CoreStep`.
* `nrw_seq`, `slice_inj`: width-blindness and injective scratch-slice helpers.
* `canonical_coreForestGeom`, `encSharedEvalScalars_of_cfg`: canonical `CoreForestGeom` certificate
  and `7`-word `encSharedEvalScalars` matching from `CorePort.cfg` slots
  `2, 3, 37, 38, 39, 40` plus `0` for `scratchBase`.
* `encDescLookupEnv_of_cfg`: `9`-word `Ops.encDescLookupEnv` matching extending
  `encSharedEvalScalars_of_cfg` with `CorePort.cfg` slots `18` and `19`.
* `loadCfg_step`, `loadCfg01_nrw`, `loadCfg01_exec`: `CorePort.cfg` loading and `loadCfg01Code`
  width-blindness and `CoreStep` specifications.
* `spec_nrw_idx`, `runDetIdx`, `liftRandCore`: `Code.ofCode` lifting of `Realizes.SpecBounded` and
  `ExecCodeDistBounded` calls onto `CorePort.core`.
* `exists_lowerCore_dirty_base_two`: lowers a width-blind `coreSig` randomized program onto flat
  memory at `base = 2` over dirty (all-`1`) non-`cfg` ports, prefix, and tail.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak ofMem_bounded)
open Cslib.WordRAM.AddressSpace.Code
  (readsWidth_mapPort readsWidth_ofCode readsWidth_op readsWidth_seq)
open Cslib.WordRAM.AddressSpace.Data
  (embedWordRAM_addressSpaces_ne embedWordRAM_addressSpaces_self embedWordRAM_frontier
    embedWordRAM_width)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray (packedWords)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open scoped ENNReal

/-- Deterministic `coreSig` execution bundle from `x` to `y` in at most `T` steps, keeping
frontiers and peak frontiers fixed, `CorePort.cfg` and `CorePort.core` width unchanged, memory
words at or above `L` untouched, and registers outside `tmp` preserved. -/
structure CoreStep {r m : ℕ} (w L : ℕ) (tmp : Fin m → Fin r)
    (c : AddressSpace.Code coreSig .exact r) (x y : AddressSpace.Data CorePort r)
    (T : ℕ) : Prop where
  /-- Exact-peak deterministic execution from `x` to `y` in at most `T` steps. -/
  exec : CodeExecPeak w c x (fun z pk => z = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier) T
  /-- Post-state satisfies `w`-bit boundedness on registers and both ports. -/
  bounded : y.Bounded w
  /-- Read-only configuration port is unchanged. -/
  cfg_eq : y.addressSpaces .cfg = x.addressSpaces .cfg
  /-- Core port cell width is unchanged. -/
  width_eq : (y.addressSpaces .core).width = (x.addressSpaces .core).width
  /-- Core port frontier is unchanged. -/
  fr_eq : (y.addressSpaces .core).frontier = (x.addressSpaces .core).frontier
  /-- Every core word at or above `L` is unchanged. -/
  tail_eq : ∀ a, L ≤ a → (y.addressSpaces .core).mem a = (x.addressSpaces .core).mem a
  /-- Every register outside `tmp` is unchanged. -/
  regs_eq : ∀ i, (∀ j, tmp j ≠ i) → y.regs i = x.regs i

private theorem CoreStep.all_fr_eq {r m w L T : ℕ} {tmp : Fin m → Fin r}
    {c : AddressSpace.Code coreSig .exact r} {x y : AddressSpace.Data CorePort r}
    (hs : CoreStep w L tmp c x y T) (t : CorePort) :
    (y.addressSpaces t).frontier = (x.addressSpaces t).frontier :=
  match t with
  | .cfg => congrArg AddressSpace.frontier hs.cfg_eq
  | .core => hs.fr_eq

/-- Sequentially compose two `CoreStep` derivations sharing the same scratch slice and tail `L`. -/
theorem CoreStep.seq {r m w L T₁ T₂ : ℕ} {tmp : Fin m → Fin r}
    {c₁ c₂ : AddressSpace.Code coreSig .exact r} {x y z : AddressSpace.Data CorePort r}
    (h₁ : CoreStep w L tmp c₁ x y T₁) (h₂ : CoreStep w L tmp c₂ y z T₂) :
    CoreStep w L tmp (.seq c₁ c₂) x z (T₁ + T₂) where
  exec := (h₁.exec.seq_eq_same (fun t => (h₁.all_fr_eq t).symm.le) h₂.exec).mono
    (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun t => (hp t).trans (h₁.all_fr_eq t)⟩) le_rfl
  bounded := h₂.bounded
  cfg_eq := h₂.cfg_eq.trans h₁.cfg_eq
  width_eq := h₂.width_eq.trans h₁.width_eq
  fr_eq := h₂.fr_eq.trans h₁.fr_eq
  tail_eq a ha := (h₂.tail_eq a ha).trans (h₁.tail_eq a ha)
  regs_eq i hi := (h₂.regs_eq i hi).trans (h₁.regs_eq i hi)

/-- Widen the step-count bound of a `CoreStep` derivation. -/
theorem CoreStep.mono_bound {r m w L T₁ T₂ : ℕ} {tmp : Fin m → Fin r}
    {c : AddressSpace.Code coreSig .exact r} {x y : AddressSpace.Data CorePort r}
    (hs : CoreStep w L tmp c x y T₁) (hT : T₁ ≤ T₂) : CoreStep w L tmp c x y T₂ :=
  { hs with exec := hs.exec.mono_bound hT }

/-- Build a `CoreStep` from a register-only execution leaving both address spaces unchanged. -/
theorem CoreStep.of_reg {r m w L T : ℕ} {tmp : Fin m → Fin r}
    {c : AddressSpace.Code coreSig .exact r} {x y : AddressSpace.Data CorePort r}
    (hx : x.Bounded w)
    (hex : CodeExecPeak w c x (fun z pk => z = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier) T)
    (has : y.addressSpaces = x.addressSpaces)
    (hreg : ∀ i, (∀ j, tmp j ≠ i) → y.regs i = x.regs i) :
    CoreStep w L tmp c x y T := by
  obtain ⟨_, _, ⟨hze, _⟩, hbd⟩ := (hex.post_bounded hx).exists_post
  exact ⟨hex, Eq.mp (congrArg (fun d => d.Bounded w) hze) hbd, congrFun has .cfg,
    congrArg (fun s => (s .core).width) has, congrArg (fun s => (s .core).frontier) has,
    fun a _ => congrArg (fun s => (s .core).mem a) has, hreg⟩

/-- Append a single register-updating operation targeting `tmp k` to a `CoreStep`. -/
theorem CoreStep.setOp {r m w L T v : ℕ} {tmp : Fin m → Fin r}
    {c : AddressSpace.Code coreSig .exact r} {o : AddressSpace.Op coreSig .exact r}
    {x y : AddressSpace.Data CorePort r} (hs : CoreStep w L tmp c x y T) (k : Fin m)
    (h₂ : CodeExecPeak w (.op o) y
      (fun z pk => z = y.set (tmp k) v ∧ ∀ t, pk t = (y.addressSpaces t).frontier) 1) :
    CoreStep w L tmp (.seq c (.op o)) x (y.set (tmp k) v) (T + 1) :=
  hs.seq (CoreStep.of_reg hs.bounded h₂ rfl fun _ hi => Function.update_of_ne (hi k).symm _ _)

/-- Embed a deterministic `CoreStep` as a point-mass `CodeExecDist` under peak bound `pkB`. -/
theorem CoreStep.toDist {r m w L T : ℕ} {tmp : Fin m → Fin r}
    {c : AddressSpace.Code coreSig .exact r} {x y : AddressSpace.Data CorePort r}
    {pkB : CorePort → ℕ} (hs : CoreStep w L tmp c x y T)
    (hpk : ∀ t, (x.addressSpaces t).frontier ≤ pkB t) :
    CodeExecDist w c x pkB (T : ℝ≥0∞) (PMF.pure y) :=
  .of_codeExecPeak (hs.exec.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun t => (hp t).le.trans (hpk t)⟩)
    le_rfl)

/-- Sequential composition of two width-blind `coreSig` programs is width-blind. -/
theorem nrw_seq {r : ℕ} {c₁ c₂ : AddressSpace.Code coreSig .exact r}
    (h₁ : ¬c₁.ReadsWidth) (h₂ : ¬c₂.ReadsWidth) :
    ¬(AddressSpace.Code.seq c₁ c₂).ReadsWidth :=
  mt (readsWidth_seq c₁ c₂).mp (not_or.mpr ⟨h₁, h₂⟩)

/-- A contiguous shifted sub-slice of an injective scratch-register map is injective. -/
theorem slice_inj {r m off k : ℕ} {tmp : Fin m → Fin r} (htmp : Function.Injective tmp)
    (hle : off + k ≤ m) :
    Function.Injective (fun j : Fin k => tmp ⟨off + j.val, by omega⟩) :=
  fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (htmp he)))

/-- Shared `base = 0` canonical geometry and pre-forest `coreWords` fit bounds under
`U ≤ 2 ^ w`. -/
structure CoreForestGeom {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : Prop where
  /-- Canonical pointer width fits in one word. -/
  ptr_le_w : ptrBitsOf (canonicalSchedule h) ≤ w
  /-- Number of level-`1` roots is at most `n`. -/
  n1_le_n : (canonicalSchedule h).numNodes 1 ≤ n
  /-- The `base = 0` canonical layout fits inside `coreWords h w`. -/
  sp_le_cw : 0 + totalSpaceWords h w ≤ coreWords h w
  /-- The pre-forest bitstream prefix fits inside `coreWords h w` words. -/
  fr_fbo : (canonicalTreeLayout h w 0).mm.streamBase +
    packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ coreWords h w
  /-- The pre-forest bit offset fits strictly in one `w`-bit word. -/
  fit_fbo : Fits w (forestBitOffOf (canonicalSchedule h))

/-- Establish `CoreForestGeom` for any valid regime with `U ≤ 2 ^ w`. -/
theorem canonical_coreForestGeom {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    CoreForestGeom h w := by
  have hsp : 0 + totalSpaceWords h w ≤ coreWords h w := by
    dsimp only [coreWords]
    omega
  obtain ⟨_, _, hfbo_lt⟩ := forestBitOff_slack_and_lt h
  exact ⟨(SubtreeSample.canonical_ptrBits_bounds h hU).2,
    Ops.canonical_numNodes_le_n h (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth),
    hsp, canonical_forest_frontier (s := ⟨fun _ => 0, coreWords h w⟩) hsp,
    hfbo_lt.trans_le hU⟩

/-- Match a `7`-word slice loaded from canonical `CorePort.cfg` slots `2, 3, 37, 38, 39, 40`
(with `0` at index `3` for `scratchBase`) against `encSharedEvalScalars` at `base = 0`. -/
theorem encSharedEvalScalars_of_cfg {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (f : Fin 7 → ℕ)
    (h0 : f 0 = canonicalCfgWord h w 2) (h1 : f 1 = canonicalCfgWord h w 3)
    (h2 : f 2 = canonicalCfgWord h w 37) (h3 : f 3 = 0)
    (h4 : f 4 = canonicalCfgWord h w 38) (h5 : f 5 = canonicalCfgWord h w 39)
    (h6 : f 6 = canonicalCfgWord h w 40) :
    ∀ j : Fin 7, f j = encSharedEvalScalars (canonicalTreeLayout h w 0).dfs.sc j :=
  let sc := (canonicalTreeLayout h w 0).dfs.sc
  fun
  | ⟨0, _⟩ => h0.trans (encSharedEvalScalars_coord_0 sc).symm
  | ⟨1, _⟩ => h1.trans (encSharedEvalScalars_coord_1 sc).symm
  | ⟨2, _⟩ => (h2.trans (Nat.zero_add _).symm).trans (encSharedEvalScalars_coord_2 sc).symm
  | ⟨3, _⟩ => h3.trans (encSharedEvalScalars_coord_3 sc).symm
  | ⟨4, _⟩ => h4.trans (encSharedEvalScalars_coord_4 sc).symm
  | ⟨5, _⟩ => h5.trans (encSharedEvalScalars_coord_5 sc).symm
  | ⟨6, _⟩ => h6.trans (encSharedEvalScalars_coord_6 sc).symm

/-- Match a `9`-word register tuple against `Ops.encDescLookupEnv` for the `base = 0` canonical
level-descriptor environment from `CorePort.cfg` slots `2, 3, 37, 38, 39, 40, 18, 19` plus `0` for
`scratchBase`. -/
theorem encDescLookupEnv_of_cfg {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (f : Fin 9 → ℕ)
    (h0 : f 0 = canonicalCfgWord h w 2) (h1 : f 1 = canonicalCfgWord h w 3)
    (h2 : f 2 = canonicalCfgWord h w 37) (h3 : f 3 = 0)
    (h4 : f 4 = canonicalCfgWord h w 38) (h5 : f 5 = canonicalCfgWord h w 39)
    (h6 : f 6 = canonicalCfgWord h w 40) (h7 : f 7 = canonicalCfgWord h w 18)
    (h8 : f 8 = canonicalCfgWord h w 19) :
    ∀ i : Fin 9, f i = Ops.encDescLookupEnv
      ⟨(canonicalTreeLayout h w 0).dfs.sc, (canonicalTreeLayout h w 0).dfs.descBaseOff,
        (canonicalTreeLayout h w 0).dfs.descFieldBits⟩ i :=
  let de : Ops.DescLookupEnv :=
    ⟨(canonicalTreeLayout h w 0).dfs.sc, (canonicalTreeLayout h w 0).dfs.descBaseOff,
      (canonicalTreeLayout h w 0).dfs.descFieldBits⟩
  have hsc := encSharedEvalScalars_of_cfg h (fun j => f (Fin.castAdd 2 j)) h0 h1 h2 h3 h4 h5 h6
  Fin.addCases (m := 7) (n := 2)
    (fun j => (hsc j).trans (Ops.encDescLookupEnv_sc de j).symm)
    (fun
      | ⟨0, _⟩ => h7.trans (Ops.encDescLookupEnv_coord_7 de).symm
      | ⟨1, _⟩ => h8.trans (Ops.encDescLookupEnv_coord_8 de).symm)

/-- Load `k` canonical `CorePort.cfg` slots into `tmp[0..k)` as a `2 * k`-step `CoreStep`. -/
theorem loadCfg_step {U V n R p_min q_min p_max q_max r m k w L : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (slots : Fin k → ℕ) (hslt : ∀ i, slots i < cfgWords)
    {tmp : Fin m → Fin r} (htmp : Function.Injective tmp) (hkm : k ≤ m)
    {x : AddressSpace.Data CorePort r} (hx : x.Bounded w)
    (hcfg : CfgRep h w (x.addressSpaces .cfg)) :
    ∃ y : AddressSpace.Data CorePort r,
      CoreStep w L tmp (emitCfgWords k slots (fun i => tmp ⟨i.val, by omega⟩)) x y (2 * k) ∧
      y.addressSpaces = x.addressSpaces ∧
      ∀ i : Fin k, y.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (slots i) := by
  have hcf : cfgWords < 2 ^ w :=
    (physPrefixLens_le_fullSpaceWords h w ⟨0, by decide⟩).trans_lt (fits_fullSpaceWords h hU hV).2
  obtain ⟨y, hy, hys, hyout, hyfr⟩ := emitCfgWords_exec (w := w) k slots
    (fun i => tmp ⟨i.val, by omega⟩) x (fun _ _ he => Fin.ext (Fin.mk.inj (htmp he)))
    (fun i => (hslt i).trans hcf)
    (fun i => ⟨(hslt i).trans_le hcfg.1,
      (hcfg.2 _ (hslt i)).le.trans_lt (canonicalCfgWord_fits h hU hV _)⟩)
  exact ⟨y, CoreStep.of_reg hx hy hys (fun j hj => hyfr j fun i => hj ⟨i.val, by omega⟩),
    hys, fun i => (hyout i).trans (hcfg.2 _ (hslt i))⟩

/-- Load `k` `CorePort.cfg` slots into `tmp[0..k)` and set `tmp[k] = 0` and `tmp[k + 1] = 1`. -/
def loadCfg01Code {r m : ℕ} (k : ℕ) (slots : Fin k → ℕ)
    (tmp : Fin m → Fin r) (hm : k + 2 ≤ m) : AddressSpace.Code coreSig .exact r :=
  .seq (.seq (emitCfgWords k slots (fun i => tmp ⟨i.val, by omega⟩))
      (.op (.const (tmp ⟨k, by omega⟩) 0)))
    (.op (.const (tmp ⟨k + 1, by omega⟩) 1))

/-- `loadCfg01Code` does not read the machine word width. -/
theorem loadCfg01_nrw {r m k : ℕ} (slots : Fin k → ℕ)
    (tmp : Fin m → Fin r) (hm : k + 2 ≤ m) : ¬(loadCfg01Code k slots tmp hm).ReadsWidth :=
  nrw_seq (nrw_seq (emitCfgWords_not_readsWidth _ _ _)
    (mt (readsWidth_op _).mp id)) (mt (readsWidth_op _).mp id)

/-- Execute `loadCfg01Code` as a `(2 * k + 2)`-step `CoreStep`, leaving `CorePort.core` memory
unchanged and loading `slots` into `tmp[0..k)`, `0` into `tmp[k]`, and `1` into `tmp[k + 1]`. -/
theorem loadCfg01_exec {U V n R p_min q_min p_max q_max r m k w L : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (slots : Fin k → ℕ) (hslt : ∀ i, slots i < cfgWords)
    {tmp : Fin m → Fin r} (htmp : Function.Injective tmp) (hm : k + 2 ≤ m)
    {x : AddressSpace.Data CorePort r} (hx : x.Bounded w)
    (hcfg : CfgRep h w (x.addressSpaces .cfg)) :
    ∃ y, CoreStep w L tmp (loadCfg01Code k slots tmp hm) x y (2 * k + 2) ∧
      (y.addressSpaces .core).mem = (x.addressSpaces .core).mem ∧
      (∀ i : Fin k, y.regs (tmp ⟨i.val, by omega⟩) = canonicalCfgWord h w (slots i)) ∧
      y.regs (tmp ⟨k, by omega⟩) = 0 ∧ y.regs (tmp ⟨k + 1, by omega⟩) = 1 := by
  have ⟨hn2, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  have h1_fit : Fits w 1 := (show 1 < U by omega).trans_le hU
  obtain ⟨y₀, hy₀, hys, hyout⟩ := loadCfg_step (L := L) h hU hV slots hslt htmp (by omega) hx hcfg
  let rk : Fin r := tmp ⟨k, by omega⟩
  let rk1 : Fin r := tmp ⟨k + 1, by omega⟩
  refine ⟨(y₀.set rk 0).set rk1 1,
    (hy₀.setOp ⟨k, by omega⟩ (CodeExecPeak.const (fits_zero w))).setOp ⟨k + 1, by omega⟩
      (CodeExecPeak.const h1_fit),
    congrArg AddressSpace.mem (congrFun hys .core),
    fun i => (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (Nat.lt_succ_of_lt i.isLt).ne))
      _ _).trans ((Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne i.isLt.ne)) _ _).trans
        (hyout i)),
    (Function.update_of_ne (htmp.ne (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k))))
      _ _).trans (show (y₀.set rk 0).regs rk = 0 by
        rw [AddressSpace.Data.set_regs, Function.update_self]),
    by rw [AddressSpace.Data.set_regs, Function.update_self]⟩

/-- Width-blindness of a `Realizes.SpecBounded` callee lifted onto `CorePort.core` with frontier
register `tmp 0`, inputs gathered from `tmp[1..off)`, and scratch starting at `tmp[off]`. -/
theorem spec_nrw_idx {r m off k l nS C : ℕ} {δ α : Type}
    {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop}
    {emit : ∀ {r : ℕ}, Fin r → (Fin k → Fin r) → (Fin (l + nS + 1) → Fin r) →
      Cslib.WordRAM.Code .exact r}
    (hspec : Realizes.SpecBounded .exact p input output safe (fun _ _ => 0) nS C emit)
    {tmp : Fin m → Fin r} (htmp : Function.Injective tmp) (hoff : off + (l + nS + 1) ≤ m)
    (h0 : 0 < off) (idx : Fin k → Fin off) (hpos : ∀ i, 0 < (idx i).val) :
    ¬(AddressSpace.Code.ofCode (σ := coreSig) .core rfl
      (emit (tmp ⟨0, by omega⟩) (fun i => tmp ⟨(idx i).val, by omega⟩)
        (fun j => tmp ⟨off + j.val, by omega⟩))).ReadsWidth :=
  mt (readsWidth_ofCode ..).mp (hspec _ _ _ (slice_inj htmp hoff)
    (fun i j => htmp.ne (Fin.ne_of_val_ne (Nat.ne_of_lt
      ((idx i).isLt.trans_le (Nat.le_add_right off j.val)))))
    (fun j => htmp.ne (Fin.ne_of_val_ne (show off + j.val ≠ 0 by omega)))
    (fun i => htmp.ne (Fin.ne_of_val_ne (Nat.ne_of_gt (hpos i))))).1

/-- Lift a non-allocating `Realizes.SpecBounded .exact` call with frontier register `tmp 0 = L`,
inputs in `tmp[1..off)`, and scratch at `tmp[off..)` into a `CoreStep`, preserving `tmp[0..off)`
and every core word outside `S` or at/above `L`. -/
theorem runDetIdx {r m off w L k l nS C c : ℕ} {δ α : Type}
    {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop}
    {emit : ∀ {r : ℕ}, Fin r → (Fin k → Fin r) → (Fin (l + nS + 1) → Fin r) →
      Cslib.WordRAM.Code .exact r}
    {S : Set ℕ} {Q : α → Memory.State → Prop}
    (hspec : Realizes.SpecBounded .exact p input output safe (fun _ _ => 0) nS C emit)
    {tmp : Fin m → Fin r} (htmp : Function.Injective tmp) (hoff : off + (l + nS + 1) ≤ m)
    (h0 : 0 < off) (idx : Fin k → Fin off) (hpos : ∀ i, 0 < (idx i).val)
    {d : δ} {x : AddressSpace.Data CorePort r}
    (hx : x.Bounded w) (hw : (x.addressSpaces .core).width = w)
    (hL : L ≤ (x.addressSpaces .core).frontier) (hfr_reg : x.regs (tmp ⟨0, by omega⟩) = L)
    (hin : x.regs ∘ (fun i => tmp ⟨(idx i).val, by omega⟩) = input d)
    (hsafe : safe w d (memoryState (tmp ⟨0, by omega⟩) (x.toWordRAMData .core)))
    (hft : Memory.FramedTriple w (memoryState (tmp ⟨0, by omega⟩) (x.toWordRAMData .core))
      (p d) c S Q)
    (hnoalloc : ∀ a s', Q a s' →
      s'.frontier = (memoryState (tmp ⟨0, by omega⟩) (x.toWordRAMData .core)).frontier) :
    ∃ (a : α) (z : AddressSpace.Data CorePort r),
      CoreStep w L tmp (AddressSpace.Code.ofCode .core rfl
        (emit (tmp ⟨0, by omega⟩) (fun i => tmp ⟨(idx i).val, by omega⟩)
          (fun j => tmp ⟨off + j.val, by omega⟩))) x z (C * (c + 1)) ∧
      Q a ⟨(z.addressSpaces .core).mem, L⟩ ∧
      (∀ addr, addr ∉ S → (z.addressSpaces .core).mem addr = (x.addressSpaces .core).mem addr) ∧
      (∀ i : Fin l, z.regs (tmp ⟨off + i.val, by omega⟩) = output a i) ∧
      (∀ i : Fin off, z.regs (tmp ⟨i.val, by omega⟩) = x.regs (tmp ⟨i.val, by omega⟩)) := by
  let fr : Fin r := tmp ⟨0, by omega⟩
  let wt : Fin (l + nS + 1) → Fin r := fun j => tmp ⟨off + j.val, by omega⟩
  have hxf := hx.toWordRAMData hw.le
  have hna := hnoalloc _ _ hft.post
  obtain ⟨_, hrun⟩ := hspec fr (fun i => tmp ⟨(idx i).val, by omega⟩) wt (slice_inj htmp hoff)
    (fun i j => htmp.ne (Fin.ne_of_val_ne (Nat.ne_of_lt
      ((idx i).isLt.trans_le (Nat.le_add_right off j.val)))))
    (fun j => htmp.ne (Fin.ne_of_val_ne (show off + j.val ≠ 0 by omega)))
    (fun i => htmp.ne (Fin.ne_of_val_ne (Nat.ne_of_gt (hpos i))))
  obtain ⟨y, hy, hm, hout, hframe⟩ :=
    hrun w d (x.toWordRAMData .core) hxf hin hsafe hft.validHistory
  have hy_fr : y.regs fr = L := ((congrArg Memory.State.frontier hm).trans hna).trans hfr_reg
  have hmc : memoryCost (p d) (memoryState fr (x.toWordRAMData .core)) ≤ c :=
    (memoryCost_eq_totalCost w (p d) _).le.trans hft.cost_le
  have hpk := (CodeExecPeak.of_execBounded (σ := coreSig) (t := .core) rfl (fun _ => hw.ge)
    (hy_fr.le.trans hL) (fun _ => hx.1) (fun a _ => hxf.2 a) hy).mono_bound
    (Nat.mul_le_mul_left C (Nat.add_le_add_right hmc 1))
  obtain ⟨_, _, ⟨hze, _⟩, hbd⟩ := (hpk.post_bounded hx).exists_post
  obtain ⟨_, _, hex⟩ := hy
  have hzm : ((x.embedWordRAM .core y).addressSpaces .core).mem = y.mem :=
    congrArg AddressSpace.mem (embedWordRAM_addressSpaces_self .core x y)
  have hst_eq : (⟨((x.embedWordRAM .core y).addressSpaces .core).mem, L⟩ : Memory.State) =
      (Memory.spec w).clientState (memoryState fr (x.toWordRAMData .core)) (p d) :=
    ((congrArg (Memory.State.mk · L) hzm).trans
      (congrArg (Memory.State.mk y.mem) hy_fr.symm)).trans hm
  have hkeep (u : Fin r) (hu : ∀ j, wt j ≠ u) : y.regs u = x.regs u :=
    if hif : u = fr then Eq.mpr (congrArg (fun q => y.regs q = x.regs q) hif)
      (hy_fr.trans hfr_reg.symm)
    else hframe u hif hu
  refine ⟨(Memory.spec w).clientResult (memoryState fr (x.toWordRAMData .core)) (p d),
    x.embedWordRAM .core y,
    ⟨hpk, Eq.mp (congrArg (fun d => d.Bounded w) hze) hbd,
      embedWordRAM_addressSpaces_ne (by decide) x y, embedWordRAM_width .core x y .core,
      embedWordRAM_frontier .core x y .core,
      fun a ha => (congrFun hzm a).trans (hex.mem_eq_of_ge (hy_fr.le.trans ha)),
      fun i hi => hkeep i fun j => hi ⟨off + j.val, by omega⟩⟩,
    Eq.mpr (congrArg (Q _) hst_eq) hft.post,
    fun addr ha => ((congrFun hzm addr).trans (congrFun (congrArg Memory.State.mem hm) addr)).trans
      (hft.mem_eq_of_frontier_eq hna addr ha), hout,
    fun i => hkeep _ fun _ => htmp.ne (Fin.ne_of_val_ne
      (Nat.ne_of_gt (i.isLt.trans_le (Nat.le_add_right _ _))))⟩

/-- Sequence a deterministic `CoreStep` prologue with an `ExecCodeDistBounded` call lifted onto
`CorePort.core` (for `L₁ ≤ L` and `L₁` within the core frontier), establishing post-state
boundedness and preserving ports, registers, and `[L, ∞)`. -/
theorem liftRandCore {r m w L₁ L T₁ T₂ : ℕ} {tmp : Fin m → Fin r}
    {c₁ : AddressSpace.Code coreSig .exact r} {c₂ : Cslib.WordRAM.Code .exact r}
    {x x₁ : AddressSpace.Data CorePort r} {μ₀ : PMF (Cslib.WordRAM.Data r)}
    (hw : (x.addressSpaces .core).width = w)
    (hL : L₁ ≤ (x.addressSpaces .core).frontier)
    (hpre : CoreStep w L tmp c₁ x x₁ T₁) (hL₁ : L₁ ≤ L)
    (hex : ExecCodeDistBounded w L₁ c₂ (x₁.toWordRAMData .core) μ₀ (T₂ : ℝ≥0∞))
    (hreg : ∀ y ∈ μ₀.support, ∀ i, (∀ j, tmp j ≠ i) → y.regs i = x₁.regs i) :
    CodeExecDist w (.seq c₁ (AddressSpace.Code.ofCode .core rfl c₂)) x
      (fun t => (x.addressSpaces t).frontier) ((T₁ + T₂ : ℕ) : ℝ≥0∞)
      (μ₀.map (x₁.embedWordRAM .core)) ∧
    ∀ z ∈ (μ₀.map (x₁.embedWordRAM .core)).support,
      z.Bounded w ∧ z.addressSpaces .cfg = x.addressSpaces .cfg ∧
      (z.addressSpaces .core).width = w ∧
      (z.addressSpaces .core).frontier = (x.addressSpaces .core).frontier ∧
      (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
      (∀ a, L ≤ a → (z.addressSpaces .core).mem a = (x.addressSpaces .core).mem a) := by
  have hx₁w := hpre.width_eq.trans hw
  have hx₁f := hpre.bounded.toWordRAMData hx₁w.le
  have hcd₂ := CodeExecDist.of_execCodeDistBounded (σ := coreSig) (t := .core) (ht := rfl)
    (x := x₁) (peakBound := fun t => (x.addressSpaces t).frontier)
    (fun t => (hpre.all_fr_eq t).le) (fun _ => hx₁w.ge) (hL.trans_eq hpre.fr_eq.symm)
    (fun _ => hpre.bounded.1) (fun a _ => hx₁f.2 a) hex
  refine ⟨((hpre.toDist fun _ => le_rfl).seq_pure hcd₂).mono (Nat.cast_add T₁ T₂).symm.le,
    fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact ⟨hcd₂.post_bounded hpre.bounded _ hz,
    (embedWordRAM_addressSpaces_ne (by decide) x₁ y).trans hpre.cfg_eq,
    (embedWordRAM_width .core x₁ y .core).trans hx₁w,
    (embedWordRAM_frontier .core x₁ y .core).trans hpre.fr_eq,
    fun i hi => (hreg y hy i hi).trans (hpre.regs_eq i hi),
    fun a ha => ((congrFun (congrArg AddressSpace.mem
      (embedWordRAM_addressSpaces_self .core x₁ y)) a).trans
        (hex.mem_eq_of_ge y hy a (hL₁.trans ha))).trans (hpre.tail_eq a ha)⟩

/-- Lower a width-blind two-port `coreSig` randomized program onto flat memory at `base = 2` over
dirty (all-`1`) non-`cfg` ports, prefix, and tail via `loadCfgWidthCode`, `Code.mapPort`, and
`compilePhysToFlat_execDist`. -/
theorem exists_lowerCore_dirty_base_two {U V n R p_min q_min p_max q_max w nScr T : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {code : AddressSpace.Code coreSig .exact nScr} (hnw : ¬code.ReadsWidth)
    {Q : PMF (AddressSpace.Data CorePort nScr) → Prop}
    (hrun : ∀ x : AddressSpace.Data CorePort nScr, x.Bounded w → CfgRep h w (x.addressSpaces .cfg) →
      (x.addressSpaces .core).width = w → coreWords h w ≤ (x.addressSpaces .core).frontier →
      Fits w (x.addressSpaces .core).frontier →
      ∃ μ, CodeExecDist w code x (fun t => (x.addressSpaces t).frontier) (T : ℝ≥0∞) μ ∧ Q μ) :
    ∃ (flat : Cslib.WordRAM.Code .exact (nScr + 2 * 6 + 2 + 1 + 2))
      (x₀ : Cslib.WordRAM.Data (nScr + 2 * 6 + 2 + 1 + 2))
      (μ_c : PMF (AddressSpace.Data CorePort nScr))
      (ν : PMF (Cslib.WordRAM.Data (nScr + 2 * 6 + 2 + 1 + 2))),
      let Lf := 2 + fullSpaceWords h w
      let rg := CoreFlatRegs.mkContiguous nScr
      ¬flat.ReadsWidth ∧ ExecCodeDistBounded w Lf flat x₀ ν ((3 : ℕ) + (26 + 3 * (T : ℝ≥0∞))) ∧
      Cslib.Probability.PMF.RepInv ν
        (μ_c.map (AddressSpace.Data.embedPort CorePort.toPhys (decodePhysStore h w 2 Lf x₀.mem)))
        (decodePhysData h w 2 Lf rg) (PhysFlatFrame h w 2 Lf rg (x₀.set rg.rW w)) ∧
      Q μ_c ∧ ∀ z ∈ ν.support, z.Bounded w ∧ z.mem 0 = 1 ∧ z.mem 1 = 1 ∧ z.mem Lf = 1 := by
  let Lf := 2 + fullSpaceWords h w
  let rg := CoreFlatRegs.mkContiguous nScr
  obtain ⟨h5, hfs_fit⟩ := fits_fullSpaceWords (w := w) h hU hV
  have h5' : fullSpaceWords h w < 5 * (n * w) := h5.trans_eq (Nat.mul_assoc 5 n w)
  have h8 : 8 * (n * w) < 2 ^ w := (Nat.mul_assoc 8 n w).symm.le.trans_lt
    (validRegime_eight_mul_n_mul_w_lt_two_pow (w := w) h hU)
  have hLf : Fits w Lf := show 2 + fullSpaceWords h w < 2 ^ w by omega
  have h2 : Fits w 2 := (Nat.le_add_right 2 _).trans_lt hLf
  have h1 : Fits w 1 := (by decide : 1 ≤ 2).trans_lt h2
  let st (p : PhysPort) := AddressSpace.ofMem w (physPortWords h w p)
    (if p = .cfg then canonicalCfgWord h w else fun _ => 1)
  obtain ⟨mem, hmlt, hmpre, hmge, hhdr, hdec⟩ := exists_pack_decodePhysStore (base := 2) h
    (fun _ => 1) (fun _ => 1) st (fun _ => h1)
    (fun i => (physPrefixLens_le_fullSpaceWords h w i).trans_lt hfs_fit) (fun _ => rfl)
    (fun _ => rfl) (fun p => ofMem_bounded fun a _ => by
      cases p <;> first | exact h1 | exact canonicalCfgWord_fits h hU hV a)
  let x₀ : Cslib.WordRAM.Data (nScr + 2 * 6 + 2 + 1 + 2) :=
    ⟨fun j => if j = rg.rm rg.rBase0 then 2 else if j = rg.rLen then Lf else 0, mem⟩
  have hx₀ : x₀.Bounded w := ⟨fun j => by
      dsimp only [x₀]
      split_ifs <;> first | exact h2 | exact hLf | exact fits_zero w,
    fun a => (Nat.lt_or_ge a Lf).elim (hmlt a) fun ha => (hmge a ha).le.trans_lt h1⟩
  have hb0 : x₀.regs (rg.rm rg.rBase0) = 2 := ite_eq_left rfl
  have hLen : x₀.regs rg.rLen = Lf := by
    dsimp only [x₀]
    rw [ite_eq_right (fun he => rg.rLen_notMem ⟨_, he.symm⟩), ite_eq_left rfl]
  let st₀ := decodePhysStore h w 2 Lf mem
  have hcfg : CfgRep h w (st₀ .cfg) :=
    Eq.mpr (congrArg (CfgRep h w) (congrFun hdec .cfg)) ⟨le_rfl, fun _ hi => ite_eq_left hi⟩
  obtain ⟨hpre3, hx₃_bd, hx₃_rm, hx₃_Len, hxc_bd, hfr_ge, hext⟩ := CoreFlatRegs.loadCfgWidth_core h
    rg (fun he => Nat.succ_ne_self (nScr + 2 * 6 + 2 + 1) (Fin.mk.inj he)) hx₀ hb0 hLen hhdr.1 hcfg
  let x_c : AddressSpace.Data CorePort nScr :=
    ⟨(x₀.set rg.rW w).regs ∘ rg.rm ∘ rg.pack.regMap, st₀ ∘ CorePort.toPhys⟩
  obtain ⟨μ_c, hcore, hQ⟩ := hrun x_c hxc_bd hcfg rfl hfr_ge
    ((congrArg AddressSpace.frontier (congrFun hdec .core)).le.trans_lt
      (canonicalCfgWord_fits h hU hV 36))
  have hmap := hcore.mapPort CorePort.toPhys CorePort.toPhys_injective coreSig_le_physSig st₀
  rw [show x_c.embedPort CorePort.toPhys st₀ = decodePhysData h w 2 Lf rg (x₀.set rg.rW w)
    from AddressSpace.Data.ext rfl hext] at hmap
  let sim := RegisterReduce.exactAdditiveSimExact
  obtain ⟨ν, hfl, hrep⟩ := compilePhysToFlat_execDist (base := 2) (L := Lf) h sim rg hx₃_bd
    ((hx₃_rm _).trans hb0) hx₃_Len (Function.update_self _ _ _) hhdr hmap
  exact ⟨.seq (loadCfgWidthCode (rg.rm rg.rBase0) rg.rW)
      (compilePhysToFlat sim rg (code.mapPort CorePort.toPhys coreSig_le_physSig)), x₀, μ_c, ν,
    fun hr => hr.elim (loadCfgWidth_not_readsWidth _ _)
      (compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp hnw)),
    (ExecCodeDistBounded.of_execBounded hpre3).seq_pure hfl, hrep, hQ,
    fun z hz => let hf := hrep.support_inv z hz
      ⟨hf.bounded, (hf.below_eq 0 (by decide : 0 < 2)).trans (hmpre 0),
        (hf.below_eq 1 (by decide : 1 < 2)).trans (hmpre 1),
        (hf.modifies Lf Finset.notMem_range_self).trans (hmge Lf le_rfl)⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

end
