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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck.Insert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Ports
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps.Insert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps.Overwrite
import CslibFrontier.Tactic.RealizeStore
import Mathlib.Tactic.Ring

/-!
# Core Dispatch Wrappers and Primitive Bundle (`Dispatch.Wrappers`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5). Builds the private `68`-word `DispatchEnv` configuration loader, the sentinel-counter
header frame, the eight private two-port `Store.Prog coreSig` operation wrappers (`query`,
`overwrite`, delete and insert path checks, normal `insert` and `delete`, and sentinel-counter read
and write), and their `(q_min, p_max)`-only cost bounds, packaging them as a single
`physSig`-lifted, width-free (`¬ReadsWidth`) primitive bundle `DispatchPrimOps` via
`exists_dispatchPrimOps`.

## Main definitions

* `RepPot`: `base = 0` core-memory postcondition pairing `TreeMemRep` with unchanged
  `rootForestPot`.
* `CheckMemPost`: memory-only path-check postcondition pinning the returned level to `minBadLevel`
  while preserving `TreeMemRep` and `rootForestPot`.
* `DispatchPrimOps`: parameter-free, width-free bundle of the eight deterministic `physSig`
  dispatch primitives sharing a single scratch bank `Fin nPrim` (`3 ≤ nPrim`).

## Main results

* `exists_dispatchPrimOps`: `DispatchPrimOps` is inhabited.

## Implementation notes

* The private `68`-word `DispatchEnv` loader reads slots `0..86` of read-only `CorePort.cfg` via
  `Layout.loadCfgSlice` (`87` store reads) and materializes `c 0 + 1 = U` and `c 1 + 1 = V`, so
  all eight primitives require strict `Fits w U` and `Fits w V` without requiring `Fits w (U + n)`.
  Natively, sentinel-counter read and write need only weak `U ≤ 2 ^ w` (and `canonicalCfgWord_fits`
  takes `U ≤ 2 ^ w` and `V ≤ 2 ^ w`), normal `insert` and the delete path check require strict
  `Fits w U` and only `V ≤ 2 ^ w` (from `TreeMemRep`), and the other four operations require
  strict `Fits w U` and `V < 2 ^ w`.
* `queryRealCost` touches only edges `0`, `1`, and (when `3 ≤ depth`) `2`, so the query primitive
  runs in `764 * cQ * (maxLevelStepCost q_min p_max + 1)` deterministic steps (independent of
  `depth`). All eight primitives are lifted via `GlobalRehash.runCoreStorePhys` and expose
  `PhysRehashFrame`, preserving `[coreWords h w, ∞)` on `.core`, preserving `.cfg`, `.rootPref`,
  `.bridgeSeed`, and `.rKeys` verbatim, and preserving width and frontier on `.overflowCnt` and
  `.overflowSlots`.
* Closes with a closed `private example` at `depth = 2`, `U = 2 ^ w - 1` (`¬Fits w (U + n)`), and
  `V ∈ {1, 2 ^ w - 1}` checking `exists_dispatchPrimOps`, `fullSpaceWords_le_three_mul`, the loader
  precondition `LoadDispatchEnvPre` (from `loadDispatchEnv_triple`), the empty-to-singleton swap,
  and `obsSW_congr_mem` (without instantiating `TreeMemRep` or the `hQ`..`hWS` execution fields;
  end-to-end execution witnesses live in `Dispatch.Ops`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.WordRAM.AddressSpace (CodeExecPeak)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_mapPort)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState (hasBadSeedOn)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray (packedWords)
open Bitstream DeleteOps DfsCoordSpec GlobalRehash Layout LeafMinimapReplace Ops PathCheck
open RootStorage SubtreeRehash SubtreeSpace UpdateOps
open scoped BigOperators

/-! ## Section 1: Public Primitive-Bundle Contracts -/

/-- `base = 0` core-memory postcondition asserting `TreeMemRep` for `st'` and unchanged
`rootForestPot`. -/
@[expose] def RepPot {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (st' : (canonicalSchedule h).TreeState) (m₀ m₁ : ℕ → ℕ) : Prop :=
  TreeMemRep h w 0 scheme st' padCard m₁ ∧
    rootForestPot (canonicalTreeLayout h w 0).fe m₁ =
      rootForestPot (canonicalTreeLayout h w 0).fe m₀

/-- Memory-only path-check postcondition pinning `res` to `minBadLevel` on `S'` and preserving
`TreeMemRep` and `rootForestPot`. -/
structure CheckMemPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (st : (canonicalSchedule h).TreeState)
    (S' : Finset (Fin (canonicalSchedule h).paddedUniv))
    (m₀ : ℕ → ℕ) (res : ℕ) (m₁ : ℕ → ℕ) : Prop where
  /-- Returned level equals `minBadLevel`. -/
  res_eq : res = minBadLevel (canonicalSchedule h) st.seeds S'
  /-- Canonical tree memory representation is preserved. -/
  rep : TreeMemRep h w 0 scheme st padCard m₁
  /-- Root-forest potential is unchanged. -/
  pot_eq : rootForestPot (canonicalTreeLayout h w 0).fe m₁ =
    rootForestPot (canonicalTreeLayout h w 0).fe m₀
  /-- Returned level is at most the all-good sentinel `depth + 1`. -/
  le_sentinel : res ≤ (canonicalSchedule h).depth + 1
  /-- Returns `depth + 1` iff `st.seeds.AllGoodSeeds S'` holds (root cardinality bounds
  `P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0` and every node seed good on `S'`). -/
  eq_sentinel_iff : res = (canonicalSchedule h).depth + 1 ↔ st.seeds.AllGoodSeeds S'
  /-- Any return value below `depth + 1` is the exact minimum failing level on `S'`. -/
  lt_sentinel_spec : res < (canonicalSchedule h).depth + 1 →
    hasBadSeedOn st.seeds S' res ∧ ∀ j < res, ¬ hasBadSeedOn st.seeds S' j

/-- Parameter-free, width-free (`¬ReadsWidth`) bundle of the eight deterministic `physSig`
dispatch primitives sharing a single scratch bank `Fin nPrim` (`3 ≤ nPrim`). Source registers may
alias; each primitive preserves `PhysRehashFrame` and exact initial-frontier peaks. -/
structure DispatchPrimOps where
  /-- Shared scratch-register count (`3 ≤ nPrim`). -/
  nPrim : ℕ
  /-- Query realization factor. -/
  cQ : ℕ
  /-- Overwrite realization factor. -/
  cOW : ℕ
  /-- Delete path-check realization factor. -/
  cCD : ℕ
  /-- Insert path-check realization factor. -/
  cCI : ℕ
  /-- Normal-insert realization factor. -/
  cIns : ℕ
  /-- Normal-delete realization factor. -/
  cDel : ℕ
  /-- Sentinel-counter read realization factor. -/
  cRS : ℕ
  /-- Sentinel-counter write realization factor. -/
  cWS : ℕ
  /-- At least three scratch registers (covering the two-word query output plus scratch). -/
  three_le_nPrim : 3 ≤ nPrim
  /-- Query emitter (`rKey → tmp[0..1]`). -/
  eQ : ∀ {r : ℕ}, Fin r → (Fin nPrim → Fin r) → Cslib.WordRAM.AddressSpace.Code physSig .exact r
  /-- Overwrite emitter (`(rKey, rVal)`). -/
  eOW : ∀ {r : ℕ}, Fin r → Fin r → (Fin nPrim → Fin r) →
    Cslib.WordRAM.AddressSpace.Code physSig .exact r
  /-- Delete path-check emitter (`(rTag, rIdx) → tmp[0]`). -/
  eCD : ∀ {r : ℕ}, Fin r → Fin r → (Fin nPrim → Fin r) →
    Cslib.WordRAM.AddressSpace.Code physSig .exact r
  /-- Insert path-check emitter (`(rTag, rIdx) → tmp[0]`). -/
  eCI : ∀ {r : ℕ}, Fin r → Fin r → (Fin nPrim → Fin r) →
    Cslib.WordRAM.AddressSpace.Code physSig .exact r
  /-- Normal-insert emitter (`(rTag, rIdx, rVal)`). -/
  eIns : ∀ {r : ℕ}, Fin r → Fin r → Fin r → (Fin nPrim → Fin r) →
    Cslib.WordRAM.AddressSpace.Code physSig .exact r
  /-- Normal-delete emitter (`(rTag, rIdx)`). -/
  eDel : ∀ {r : ℕ}, Fin r → Fin r → (Fin nPrim → Fin r) →
    Cslib.WordRAM.AddressSpace.Code physSig .exact r
  /-- Sentinel-counter read emitter (`→ tmp[0]`). -/
  eRS : ∀ {r : ℕ}, (Fin nPrim → Fin r) → Cslib.WordRAM.AddressSpace.Code physSig .exact r
  /-- Sentinel-counter write emitter (`rSc`). -/
  eWS : ∀ {r : ℕ}, Fin r → (Fin nPrim → Fin r) → Cslib.WordRAM.AddressSpace.Code physSig .exact r
  /-- Width independence and deterministic `O_{q_min, p_max}(1)` specification of `eQ`. -/
  hQ : ∀ {r : ℕ} (r0 : Fin r) (tmp : Fin nPrim → Fin r),
    Function.Injective tmp → (∀ j, r0 ≠ tmp j) →
    ¬(eQ r0 tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w padCard : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {st : (canonicalSchedule h).TreeState} {dict : Dictionary.State (canonicalSchedule h).univ}
      {x : Cslib.WordRAM.AddressSpace.Data PhysPort r} (u : Fin (canonicalSchedule h).univ),
      Fits w U → Fits w V → PhysRehashReady h w x →
      TreeMemRep h w 0 scheme st padCard (x.addressSpaces .core).mem →
      st.WellFormed scheme dict → x.regs r0 = u.val →
      ∃ y, CodeExecPeak w (eQ r0 tmp) x
          (fun z p => z = y ∧ ∀ q, p q = (x.addressSpaces q).frontier)
          (764 * cQ * (maxLevelStepCost q_min p_max + 1)) ∧
        PhysRehashFrame h w tmp x y ∧
        y.regs (tmp ⟨0, Nat.lt_of_lt_of_le (by decide) three_le_nPrim⟩) =
          (if (dict u).isSome then 1 else 0) ∧
        y.regs (tmp ⟨1, Nat.lt_of_lt_of_le (by decide) three_le_nPrim⟩) = (dict u).getD 0 ∧
        RepPot h w padCard scheme st (x.addressSpaces .core).mem (y.addressSpaces .core).mem
  /-- Width independence and deterministic specification of `eOW`. -/
  hOW : ∀ {r : ℕ} (r0 r1 : Fin r) (tmp : Fin nPrim → Fin r),
    Function.Injective tmp → (∀ j, r0 ≠ tmp j) → (∀ j, r1 ≠ tmp j) →
    ¬(eOW r0 r1 tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w padCard : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
      {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
      {x : Cslib.WordRAM.AddressSpace.Data PhysPort r}
      (u : Fin (canonicalSchedule h).univ) (vNew : Fin (canonicalSchedule h).valBound),
      Fits w U → Fits w V → PhysRehashReady h w x →
      TreeMemRep h w 0 scheme st padCard (x.addressSpaces .core).mem →
      st.WellFormedPadded scheme d sl → x.regs r0 = u.val → x.regs r1 = vNew.val →
      ∃ y, CodeExecPeak w (eOW r0 r1 tmp) x
          (fun z p => z = y ∧ ∀ q, p q = (x.addressSpaces q).frontier)
          (822 * cOW * (maxLevelStepCost q_min p_max + 1)) ∧
        PhysRehashFrame h w tmp x y ∧
        RepPot h w padCard scheme
          (st.rawOverwrite scheme ((canonicalSchedule h).embedReal u) vNew)
          (x.addressSpaces .core).mem (y.addressSpaces .core).mem
  /-- Width independence and deterministic specification of `eCD`. -/
  hCD : ∀ {r : ℕ} (r0 r1 : Fin r) (tmp : Fin nPrim → Fin r),
    Function.Injective tmp → (∀ j, r0 ≠ tmp j) → (∀ j, r1 ≠ tmp j) →
    ¬(eCD r0 r1 tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w padCard tag idx : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
      {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
      {x : Cslib.WordRAM.AddressSpace.Data PhysPort r} (z : Fin (canonicalSchedule h).paddedUniv),
      Fits w U → Fits w V → PhysRehashReady h w x →
      TreeMemRep h w 0 scheme st padCard (x.addressSpaces .core).mem →
      st.WellFormedPadded scheme d sl → PaddedKeyEnc U n tag idx z →
      z ∈ (canonicalSchedule h).paddedDom d →
      (canonicalSchedule h).nLow 0 ≤ (((canonicalSchedule h).paddedDom d).erase z).card →
      x.regs r0 = tag → x.regs r1 = idx →
      ∃ res y, CodeExecPeak w (eCD r0 r1 tmp) x
          (fun u p => u = y ∧ ∀ q, p q = (x.addressSpaces q).frontier)
          (242 * cCD * (maxLevelStepCost q_min p_max + 1) * ((canonicalSchedule h).depth + 1)) ∧
        PhysRehashFrame h w tmp x y ∧
        y.regs (tmp ⟨0, Nat.lt_of_lt_of_le (by decide) three_le_nPrim⟩) = res ∧
        CheckMemPost h w padCard scheme st (((canonicalSchedule h).paddedDom d).erase z)
          (x.addressSpaces .core).mem res (y.addressSpaces .core).mem
  /-- Width independence and deterministic specification of `eCI`. -/
  hCI : ∀ {r : ℕ} (r0 r1 : Fin r) (tmp : Fin nPrim → Fin r),
    Function.Injective tmp → (∀ j, r0 ≠ tmp j) → (∀ j, r1 ≠ tmp j) →
    ¬(eCI r0 r1 tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w padCard tag idx : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
      {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
      {x : Cslib.WordRAM.AddressSpace.Data PhysPort r} (xk : Fin (canonicalSchedule h).paddedUniv),
      let P := canonicalSchedule h
      let S' := Insert.insert xk (P.paddedDom d)
      let Mq := maxLevelStepCost q_min p_max + 1
      Fits w U → Fits w V → PhysRehashReady h w x →
      TreeMemRep h w 0 scheme st padCard (x.addressSpaces .core).mem →
      st.WellFormedPadded scheme d sl → PaddedKeyEnc U n tag idx xk →
      xk ∉ P.paddedDom d → S'.card ≤ P.nHigh 0 → x.regs r0 = tag → x.regs r1 = idx →
      ∃ res y, CodeExecPeak w (eCI r0 r1 tmp) x
          (fun u p => u = y ∧ ∀ q, p q = (x.addressSpaces q).frontier)
          (310 * cCI * Mq * (P.depth + 1) + 100 * cCI * Mq * rehashSqCost P st.seeds S') ∧
        PhysRehashFrame h w tmp x y ∧
        y.regs (tmp ⟨0, Nat.lt_of_lt_of_le (by decide) three_le_nPrim⟩) = res ∧
        CheckMemPost h w padCard scheme st S'
          (x.addressSpaces .core).mem res (y.addressSpaces .core).mem
  /-- Width independence and amortized deterministic specification of `eIns`. -/
  hIns : ∀ {r : ℕ} (r0 r1 r2 : Fin r) (tmp : Fin nPrim → Fin r),
    Function.Injective tmp → (∀ j, r0 ≠ tmp j) → (∀ j, r1 ≠ tmp j) → (∀ j, r2 ≠ tmp j) →
    ¬(eIns r0 r1 r2 tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w padCard tag idx : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
      {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
      {x : Cslib.WordRAM.AddressSpace.Data PhysPort r}
      (xk : Fin (canonicalSchedule h).paddedUniv) (v : Fin (canonicalSchedule h).valBound),
      Fits w U → Fits w V → PhysRehashReady h w x →
      TreeMemRep h w 0 scheme st padCard (x.addressSpaces .core).mem →
      ∀ (hwfp : st.WellFormedPadded scheme d sl), PaddedKeyEnc U n tag idx xk →
      ∀ (hfresh : xk ∉ (canonicalSchedule h).paddedDom d)
        (hgood : st.seeds.AllGoodSeeds (Insert.insert xk ((canonicalSchedule h).paddedDom d))),
      x.regs r0 = tag → x.regs r1 = idx → x.regs r2 = v.val →
      let P := canonicalSchedule h
      let fe := (canonicalTreeLayout h w 0).fe
      ∃ t y, CodeExecPeak w (eIns r0 r1 r2 tmp) x
          (fun u p => u = y ∧ ∀ q, p q = (x.addressSpaces q).frontier) t ∧
        PhysRehashFrame h w tmp x y ∧
        TreeMemRep h w 0 scheme (st.normalInsertFresh hwfp xk v hfresh hgood) padCard
          (y.addressSpaces .core).mem ∧
        ∀ K, cIns ≤ K → t + K * rootForestPot fe (y.addressSpaces .core).mem ≤
          K * rootForestPot fe (x.addressSpaces .core).mem +
            K * (1848 * (maxLevelStepCost q_min p_max + 1) * (P.depth + 1))
  /-- Width independence and amortized deterministic specification of `eDel`. -/
  hDel : ∀ {r : ℕ} (r0 r1 : Fin r) (tmp : Fin nPrim → Fin r),
    Function.Injective tmp → (∀ j, r0 ≠ tmp j) → (∀ j, r1 ≠ tmp j) →
    ¬(eDel r0 r1 tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w padCard tag idx : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
      {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
      {x : Cslib.WordRAM.AddressSpace.Data PhysPort r} (z : Fin (canonicalSchedule h).paddedUniv),
      Fits w U → Fits w V → PhysRehashReady h w x →
      TreeMemRep h w 0 scheme st padCard (x.addressSpaces .core).mem →
      st.WellFormedPadded scheme d sl → PaddedKeyEnc U n tag idx z →
      z ∈ (canonicalSchedule h).paddedDom d →
      st.seeds.AllGoodSeeds (((canonicalSchedule h).paddedDom d).erase z) →
      x.regs r0 = tag → x.regs r1 = idx →
      let P := canonicalSchedule h
      let fe := (canonicalTreeLayout h w 0).fe
      let lr := DynamicMatching.rounds scheme (st.leaves (st.seeds.nodeAt P.depth le_rfl z)).dom
      ∃ t y, CodeExecPeak w (eDel r0 r1 tmp) x
          (fun u p => u = y ∧ ∀ q, p q = (x.addressSpaces q).frontier) t ∧
        PhysRehashFrame h w tmp x y ∧
        TreeMemRep h w 0 scheme (st.normalDeleteMem scheme z) padCard
          (y.addressSpaces .core).mem ∧
        ∀ K, cDel ≤ K → t + K * rootForestPot fe (y.addressSpaces .core).mem ≤
          K * rootForestPot fe (x.addressSpaces .core).mem +
            K * (710 * (maxLevelStepCost q_min p_max + 1) * (P.depth + 1) + 112 * lr)
  /-- Width independence and deterministic specification of `eRS`. -/
  hRS : ∀ {r : ℕ} (tmp : Fin nPrim → Fin r), Function.Injective tmp →
    ¬(eRS tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w padCard : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {st : (canonicalSchedule h).TreeState} {x : Cslib.WordRAM.AddressSpace.Data PhysPort r},
      Fits w U → Fits w V → PhysRehashReady h w x →
      TreeMemRep h w 0 scheme st padCard (x.addressSpaces .core).mem →
      ∃ y, CodeExecPeak w (eRS tmp) x
          (fun z p => z = y ∧ ∀ q, p q = (x.addressSpaces q).frontier) (90 * cRS) ∧
        PhysRehashFrame h w tmp x y ∧
        y.regs (tmp ⟨0, Nat.lt_of_lt_of_le (by decide) three_le_nPrim⟩) = st.sentCount ∧
        (y.addressSpaces .core).mem = (x.addressSpaces .core).mem
  /-- Width independence and deterministic specification of `eWS`. -/
  hWS : ∀ {r : ℕ} (r0 : Fin r) (tmp : Fin nPrim → Fin r),
    Function.Injective tmp → (∀ j, r0 ≠ tmp j) →
    ¬(eWS r0 tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w padCard sc' : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
      {st : (canonicalSchedule h).TreeState} {x : Cslib.WordRAM.AddressSpace.Data PhysPort r},
      Fits w U → Fits w V → PhysRehashReady h w x →
      TreeMemRep h w 0 scheme st padCard (x.addressSpaces .core).mem →
      sc' ≤ (canonicalSchedule h).cap → x.regs r0 = sc' →
      ∃ y, CodeExecPeak w (eWS r0 tmp) x
          (fun z p => z = y ∧ ∀ q, p q = (x.addressSpaces q).frontier) (92 * cWS) ∧
        PhysRehashFrame h w tmp x y ∧
        RepPot h w padCard scheme { st with sentCount := sc' }
          (x.addressSpaces .core).mem (y.addressSpaces .core).mem

/-! ## Section 2: Shared `68`-Word `DispatchEnv` Loader and `coreSig` Lifting Glue -/

private abbrev DpPCode (r : ℕ) := Cslib.WordRAM.AddressSpace.Code physSig .exact r
private abbrev DpCCode (r : ℕ) := Cslib.WordRAM.AddressSpace.Code coreSig .exact r
private abbrev DpPData (r : ℕ) := Cslib.WordRAM.AddressSpace.Data PhysPort r

private structure DispatchEnv where
  qe : QueryEnv
  mmRep : MinimapReplaceLayout
  branchNLow2 : ℕ
  nLow1 : ℕ
  sentCountBits : ℕ
  deriving DecidableEq

private word_enc_structure encDispatchEnv : DispatchEnv where
  qe : encQueryEnv, mmRep : encMinimapReplaceLayout,
  branchNLow2 : wordWords, nLow1 : wordWords, sentCountBits : wordWords

private instance : WordEncoding DispatchEnv := ⟨68, encDispatchEnv⟩

private structure DpPairArgs where
  a : ℕ
  b : ℕ
  deriving DecidableEq

private word_enc_structure encDpPairArgs : DpPairArgs where
  a : wordWords, b : wordWords

private instance : WordEncoding DpPairArgs := ⟨2, encDpPairArgs⟩

private structure DpTripleArgs where
  tag : ℕ
  idx : ℕ
  val : ℕ
  deriving DecidableEq

private word_enc_structure encDpTripleArgs : DpTripleArgs where
  tag : wordWords, idx : wordWords, val : wordWords

private instance : WordEncoding DpTripleArgs := ⟨3, encDpTripleArgs⟩

private def loadDispatchCfg (_ : Unit) : Store.Prog coreSig (Fin 87 → ℕ) :=
  loadCfgSlice 87 0

private theorem loadDispatchCfg_res (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientResult s (loadDispatchCfg ()) =
      fun i : Fin 87 => (s .cfg).mem (0 + i.val) :=
  (loadCfgSlice_run 87 0 s).1

private theorem realizes_loadDispatchCfg :
    Store.Realizes coreSig .exact loadDispatchCfg encode
      (Function.Embedding.refl (Fin 87 → ℕ)) (fun w _ _ => Fits w 86) (fun _ _ => 0) :=
  realizes_loadCfgSlice 86 0

private abbrev mkDispatchEnv (c : Fin 87 → ℕ) : DispatchEnv :=
  ⟨⟨c 0 + 1, c 64,
      ⟨⟨c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14, c 15⟩,
        ⟨⟨⟨⟨c 2, c 3, c 42, c 24, c 43, c 44, c 45, c 46, c 47⟩,
            c 16, c 48, c 71, c 57, c 58, c 74, c 55, c 17, c 75, c 72, c 73, c 79, c 23⟩,
          ⟨c 2, c 1 + 1, c 53, c 54, c 25⟩,
          ⟨c 3, c 2, c 18, c 19, c 22, c 11⟩⟩,
        ⟨c 37, 0, c 38, c 39, c 40, c 56, c 59, c 60, c 61, c 62, c 63⟩⟩⟩⟩,
    ⟨c 48, c 49, c 50, c 51, c 52⟩, c 85, c 86, c 66⟩

private def loadDispatchEnv (_ : Unit) : Store.Prog coreSig DispatchEnv := do
  let c ← loadDispatchCfg ()
  pure (mkDispatchEnv c)

private def LoadDispatchEnvPre (w : ℕ) (s : AddressSpaceStore CorePort) : Prop :=
  let c : Fin 87 → ℕ := fun i => (s .cfg).mem (0 + i.val)
  Fits w 86 ∧ Fits w (c 0 + 1) ∧ Fits w (c 1 + 1)

private theorem realizes_loadDispatchEnv :
    Store.Realizes coreSig .exact loadDispatchEnv encode encode
      (fun w _ s => LoadDispatchEnvPre w s) (fun _ _ => 0) := by
  realize [realizes_loadDispatchCfg]
  all_goals
    obtain ⟨-, hc0, hc1⟩ := h
    simp only [loadDispatchCfg_res]
    first | exact hc0 | exact hc1

private theorem loadDispatchEnv_run (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientResult s (loadDispatchEnv ()) =
      mkDispatchEnv (fun i : Fin 87 => (s .cfg).mem (0 + i.val)) ∧
    (Store.spec coreSig 0).clientState s (loadDispatchEnv ()) = s ∧
    Store.cost (loadDispatchEnv ()) s = 87 := by
  obtain ⟨hr, hs, hc, _⟩ := loadCfgSlice_run 87 0 s
  let k : (Fin 87 → ℕ) → Store.Prog coreSig DispatchEnv := fun c => pure (mkDispatchEnv c)
  refine ⟨?_, ?_, ?_⟩
  · change (Store.spec coreSig 0).clientResult s (loadCfgSlice 87 0 >>= k) = _
    rw [StateTransitionSpec.clientResult_bind, hr]
    rfl
  · change (Store.spec coreSig 0).clientState s (loadCfgSlice 87 0 >>= k) = s
    rw [StateTransitionSpec.clientState_bind, hs]
    rfl
  · change Store.cost ((loadCfgSlice 87 0).bind k) s = 87
    rw [Store.cost_bind, hc]
    rfl

private abbrev dpCoreState (s : AddressSpaceStore CorePort) : Memory.State :=
  ⟨(s .core).mem, (s .core).frontier⟩

private def withDispatchEnv {α β : Type} (q : α × DispatchEnv → Memory.Prog β)
    (a : α) : Store.Prog coreSig β := do
  let e ← loadDispatchEnv ()
  Store.onPort .core rfl (q (a, e))

private def DispatchOpPre {α β : Type} (q : α × DispatchEnv → Memory.Prog β)
    (safeM : ℕ → α × DispatchEnv → Memory.State → Prop)
    (w : ℕ) (a : α) (s : AddressSpaceStore CorePort) : Prop :=
  let e := mkDispatchEnv (fun i : Fin 87 => (s .cfg).mem (0 + i.val))
  LoadDispatchEnvPre w s ∧
    (s .core).width = w ∧ Fits w (s .core).frontier ∧
    safeM w (a, e) (dpCoreState s) ∧
    ((Memory.spec 0).clientState (dpCoreState s) (q (a, e))).frontier ≤ (s .core).frontier

private theorem realizes_dispatchOp {α β : Type} [WordEncoding α] [WordEncoding β]
    (q : α × DispatchEnv → Memory.Prog β)
    (safeM : ℕ → α × DispatchEnv → Memory.State → Prop)
    (hq : RealizesBounded .exact q encode encode safeM (fun _ _ => 0)) :
    Store.Realizes coreSig .exact (withDispatchEnv q) encode encode
      (DispatchOpPre q safeM) (fun _ _ => 0) :=
  let hP := realizes_loadDispatchEnv.reindex (fun _ : α => ())
    (encode (α := α)) Fin.elim0 (fun _ i => i.elim0)
  let hQ := Store.Realizes.of_realizesBounded (σ := coreSig) CorePort.core rfl hq
  hP.bind₀_of_run hQ
    (fun _ s => mkDispatchEnv (fun i : Fin 87 => (s .cfg).mem (0 + i.val)))
    (fun _ s => s) (fun _ s => (loadDispatchEnv_run s).1)
    (fun _ s =>
      let ⟨_, hs, _⟩ := loadDispatchEnv_run s
      hs)

section LoaderSpecs

variable {U V n R p_min q_min p_max q_max : ℕ}

private def canonicalDispatchEnv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w : ℕ) : DispatchEnv :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  ⟨queryEnvOf tl, tl.mmRep, P.branchFactor 1 * P.nLow 2, P.nLow 1, tl.dl.sentCountBits⟩

private theorem mkDispatchEnv_eq (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w : ℕ} {b : Cslib.WordRAM.AddressSpace} (hcfg : CfgRep h w b) :
    mkDispatchEnv (fun i : Fin 87 => b.mem (0 + i.val)) = canonicalDispatchEnv h w := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have hceq : (fun i : Fin 87 => b.mem (0 + i.val)) =
      fun i : Fin 87 => canonicalCfgWord h w i.val :=
    funext fun i => (congrArg b.mem (Nat.zero_add i.val)).trans
      (hcfg.2 i.val (show i.val < 95 by omega))
  rw [hceq]
  exact congrArg (fun qe => (⟨qe, tl.mmRep, P.branchFactor 1 * P.nLow 2, P.nLow 1,
    tl.dl.sentCountBits⟩ : DispatchEnv)) (SubtreePrePass.queryEnvOfCfg_eq h w)

private theorem loadDispatchEnv_triple {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w : ℕ} {s : AddressSpaceStore CorePort}
    (hcfg : CfgRep h w (s .cfg)) (hU : Fits w U) (hV : Fits w V) :
    LoadDispatchEnvPre w s ∧
    Store.StoreTriple w s (loadDispatchEnv ()) 87 (StoreFootprint.only ∅)
      fun e s' => e = canonicalDispatchEnv h w ∧ s' = s := by
  have hU1 : 1 ≤ U := Nat.one_le_of_lt (h.two_le_n.trans
    ((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ))
  obtain ⟨hf95, hld⟩ := loadCfgSlice_of_cfgRep h hU.le hV.le 87 0 (by decide) hcfg
  have hf86 : Fits w 86 := (by decide : 86 ≤ cfgWords).trans_lt hf95
  have hc0 : Fits w ((s .cfg).mem (0 + (0 : Fin 87).val) + 1) :=
    ((congrArg (· + 1) (hcfg.2 0 (by decide))).trans (Nat.sub_add_cancel hU1)).le.trans_lt hU
  have hc1 : Fits w ((s .cfg).mem (0 + (1 : Fin 87).val) + 1) :=
    ((congrArg (· + 1) (hcfg.2 1 (by decide))).trans (Nat.sub_add_cancel h.val_pos)).le.trans_lt hV
  refine ⟨⟨hf86, hc0, hc1⟩, ?_⟩
  exact Store.StoreTriple.bind (q := fun cv => pure (mkDispatchEnv cv)) hld
    (fun _ _ ⟨hcv, hs'⟩ =>
      Store.StoreTriple.pure ⟨(congrArg mkDispatchEnv hcv).trans (mkDispatchEnv_eq h hcfg), hs'⟩)
    (fun _ => Set.Subset.rfl) Set.Subset.rfl
    (fun _ => Set.Subset.rfl) Set.Subset.rfl (Nat.add_zero 87).le

private structure DispatchCoreCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w padCard : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (st : (canonicalSchedule h).TreeState) (s : AddressSpaceStore CorePort) : Prop where
  cfg : CfgRep h w (s .cfg)
  width_eq : (s .core).width = w
  fitU : Fits w U
  fitV : Fits w V
  fr_le : 0 + totalSpaceWords h w ≤ (s .core).frontier
  wf : Memory.WellFormed w (dpCoreState s)
  rep : TreeMemRep h w 0 scheme st padCard (s .core).mem

private abbrev DpCoreTail (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (s s' : AddressSpaceStore CorePort) : Prop :=
  ∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
    (s' .core).mem idx = (s .core).mem idx

private theorem dpQueryMod_lt (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (idx : ℕ) (hm : idx ∈ queryModSet h w 0) : idx < totalSpaceWords h w :=
  subtreeStepModSet_lt_totalSpaceWords h (Or.imp_right (fun hs => forest_ico_subset_stream h hs) hm)

private def DpStoreSpec {α : Type}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (s : AddressSpaceStore CorePort) (p : Store.Prog coreSig α) (c : ℕ)
    (Q : α → (ℕ → ℕ) → Prop) : Prop :=
  Store.StoreTriple w s p c (StoreFootprint.only {.core}) fun res s' =>
    s' .cfg = s .cfg ∧ DpCoreTail h w s s' ∧ Q res (s' .core).mem

private theorem dispatchOp_storeTriple_of {α β : Type}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {w padCard c : ℕ}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {a : α} {s : AddressSpaceStore CorePort} {S : Set ℕ}
    {Q : β → Memory.State → Prop} {Q' : β → (ℕ → ℕ) → Prop}
    (q : α × DispatchEnv → Memory.Prog β)
    (safeM : ℕ → α × DispatchEnv → Memory.State → Prop)
    (ctx : DispatchCoreCtx h w padCard scheme st s)
    (hpre : safeM w (a, canonicalDispatchEnv h w) (dpCoreState s))
    (hft : Memory.FramedTriple w (dpCoreState s) (q (a, canonicalDispatchEnv h w)) c S Q)
    (hS : ∀ idx ∈ S, idx < totalSpaceWords h w)
    (hQ : ∀ out t, Q out t → t.frontier = (s .core).frontier ∧ Q' out t.mem) :
    DispatchOpPre q safeM w a s ∧
    Store.cost (withDispatchEnv q a) s =
      87 + memoryCost (q (a, canonicalDispatchEnv h w)) (dpCoreState s) ∧
    DpStoreSpec h w s (withDispatchEnv q a) (87 + c) Q' := by
  obtain ⟨hlpre, hld⟩ := loadDispatchEnv_triple ctx.cfg ctx.fitU ctx.fitV
  have henv := mkDispatchEnv_eq h ctx.cfg
  obtain ⟨hfr0, hce_m, hof⟩ := onPort_core_step h ctx.width_eq ctx.wf hS hft
    (fun _ _ hp => (hQ _ _ hp).1)
  let k : DispatchEnv → Store.Prog coreSig β := fun e =>
    Store.onPort (σ := coreSig) CorePort.core rfl (q (a, e))
  have hce : Store.cost (withDispatchEnv q a) s =
      87 + memoryCost (q (a, canonicalDispatchEnv h w)) (dpCoreState s) := by
    obtain ⟨hr_l, hs_l, hc_l⟩ := loadDispatchEnv_run s
    change Store.cost ((loadDispatchEnv ()).bind k) s = _
    rw [Store.cost_bind, hc_l, hr_l, hs_l]
    dsimp only [k]
    rw [henv, hce_m]
  refine ⟨⟨hlpre, ctx.width_eq, ctx.wf.frontier_fits, by rwa [← henv] at hpre,
    by rwa [← henv] at hfr0⟩, hce, ?_⟩
  obtain ⟨hv, hcost, hms, hcfg', -, -, htail, hpost⟩ := Store.storeTriple_iff.mp hof
  rw [show withDispatchEnv q a = loadDispatchEnv () >>= k from rfl]
  exact Store.StoreTriple.bind (σ := coreSig) (F := StoreFootprint.only {CorePort.core})
    (F₂ := StoreFootprint.only {CorePort.core}) (q := k) hld
    (fun e s' ⟨he, hs'⟩ => by
      subst he hs'
      exact Store.storeTriple_iff.mpr ⟨hv, hcost, hms, hcfg', htail, (hQ _ _ hpost).2⟩)
    (fun _ _ hm => (Set.notMem_empty _ (Set.mem_ofPred_eq.mp hm)).elim)
    Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl le_rfl

/-! ## Section 3: Sentinel-Counter Header Framing -/

private theorem sentCount_access_bounds {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w : ℕ} {ms : Memory.State} (hU : U ≤ 2 ^ w)
    (hfr : 0 + totalSpaceWords h w ≤ ms.frontier) :
    0 < w ∧ sentCountBitsOf (canonicalSchedule h) ≤ w ∧ 0 < layoutTotalBits h ∧
    (canonicalTreeLayout h w 0).mm.streamBase + packedWords (layoutTotalBits h) 1 w ≤
      ms.frontier := by
  obtain ⟨hw_pos, _, hptr_w⟩ := basic_widths_of_hU h hU
  have hsc_w : sentCountBitsOf (canonicalSchedule h) ≤ w :=
    (Nat.clog_mono_right 2 (Nat.add_le_add_left (by decide : 1 ≤ 2)
      (canonicalSchedule h).cap)).trans hptr_w
  exact ⟨hw_pos, hsc_w, Nat.succ_pos _, (canonical_streamBase_add_eq h).trans_le hfr⟩

private theorem rootSubtreeLayout_port_ne_hdr (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (k : RootSubtreeSlot (canonicalSchedule h)) :
    ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).span k).port ≠ .hdr := by
  cases k with
  | root f => cases f <;> exact CoreRegion.noConfusion
  | child b sl =>
    dsimp only [rootSubtreeLayoutWith, subtreeLayoutWith]
    rcases sl.resolve ((canonicalSchedule h).childNodeEquiv 1 (u₁, b)) with ⟨j, v, f⟩
    exact nodeSpan_port_ne_shared h j v f (Or.inl rfl)

private theorem treeMemRep_of_sentCount_write {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w padCard sc' : ℕ}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {ms : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : 0 + totalSpaceWords h w ≤ ms.frontier)
    (hrep : TreeMemRep h w 0 scheme st padCard ms.mem)
    (hsc' : sc' ≤ (canonicalSchedule h).cap)
    (hmod : Memory.Modifies
      (Set.Ico (canonicalTreeLayout h w 0).mm.streamBase
        ((canonicalTreeLayout h w 0).mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      ms { mem := writeBitsAt (canonicalTreeLayout h w 0).mm.streamBase 0
            (sentCountBitsOf (canonicalSchedule h)) w ms.mem sc',
           frontier := ms.frontier }) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let mem' := writeBitsAt tl.mm.streamBase 0 (sentCountBitsOf P) w ms.mem sc'
    TreeMemRep h w 0 scheme { st with sentCount := sc' } padCard mem' ∧
    rootForestPot tl.fe mem' = rootForestPot tl.fe ms.mem := by
  intro P tl mem'
  have hw_pos := (sentCount_access_bounds hU hfr).1
  let fr := 0 + totalSpaceWords h w
  let G : StoreFootprint CoreRegion := StoreFootprint.only {CoreRegion.hdr}
  let r := coreView h w 0 ms.mem
  let r' := coreView h w 0 mem'
  have hms : ModifiesStore ⟨G.bits, ∅⟩ r r' :=
    coreModifies_of_stream_bits (fr := fr) (base := 0) (tot := layoutTotalBits h) h G hmod hfr
      fun _ _ hout => by
        have hd := hout .hdr (a := 0) (b := sentCountBitsOf (canonicalSchedule h)) le_rfl
          (Nat.le_succ _) (fun _ _ _ => Set.mem_ofPred_eq.mpr (Set.mem_singleton_self _))
        exact readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega) ms.mem sc'
  have hnot {rg : CoreRegion} (hne : rg ≠ .hdr) (i : ℕ) : i ∉ G.bits rg :=
    fun hm => hne (Set.mem_singleton_iff.mp (Set.mem_ofPred_eq.mp hm))
  have hdisj {rg : CoreRegion} (hne : rg ≠ .hdr) (A : Set ℕ) : Disjoint A (G.bits rg) :=
    Set.disjoint_left.mpr fun i _ => hnot hne i
  have htb (rg : CoreRegion) (hne : rg ≠ .hdr) : (r' rg).toBits = (r rg).toBits :=
    hms.toBits_eq (Set.notMem_empty rg) (hnot hne)
  have hspan (p : BitSpan CoreRegion) (hp : p.port ≠ .hdr) : p.get r' = p.get r :=
    p.get_eq_of_disjoint hms (Set.notMem_empty _) (hdisj hp _)
  refine ⟨(treeMemRep_iff_treeStoreRep (fr := fr) h hU le_rfl scheme _ mem').mpr ?_,
    rootForestPot_congr (fr := fr) h hU le_rfl
      (htb .rootMeta CoreRegion.noConfusion) (htb .rootPoolDir CoreRegion.noConfusion)⟩
  have hsr : TreeStoreRep h w scheme st padCard r :=
    (treeMemRep_iff_treeStoreRep (fr := fr) h hU le_rfl scheme st ms.mem).mp hrep
  have hcl_pw : (r' .clmul).packWords w = (r .clmul).packWords w := funext fun _ => by
    dsimp only [Cslib.WordRAM.AddressSpace.packWords, Cslib.WordRAM.AddressSpace.readBits]
    rw [htb .clmul CoreRegion.noConfusion]
  obtain ⟨hsc_rd, hpc_rd, -⟩ := hdr_top_core_eq (base := 0) (fr := fr) h hU le_rfl mem'
  have hsc_lt : sc' < 2 ^ sentCountBitsOf P :=
    (Nat.lt_succ_of_le hsc').trans_le (Nat.le_pow_clog Nat.one_lt_two (P.cap + 1))
  obtain ⟨cnts, vals, hpool, hov, hfor⟩ := hsr.forest
  change TreeStoreRep h w scheme { st with sentCount := sc' } padCard r'
  refine ⟨hsr.val_le_two_pow, hcl_pw.symm ▸ hsr.clmulRep,
    ⟨hsc_rd.trans (readBitsAt_writeBitsAt_self _ 0 _ w ms.mem hsc_lt), hrep.padCard_eq.1,
      hpc_rd.trans ((readBitsAt_writeBitsAt_of_disjoint hw_pos
        (Or.inl (Nat.zero_add _).le) ms.mem sc').trans hrep.padCard_eq.2)⟩,
    (hdr_tabs_of_toBits (sc₂ := st.sentCount) (h₂ := r .hdr) rfl rfl
      (htb .tabs CoreRegion.noConfusion) hsr.hdrRep hsr.tabsRep).2,
    (hspan (topSeedSpan (canonicalSchedule h)) CoreRegion.noConfusion).symm ▸ hsr.topSeedRep,
    cnts, vals, sharedRootPoolRep_of_coreModifies hms (Set.notMem_empty _) (Set.notMem_empty _)
      (hnot CoreRegion.noConfusion) (hdisj CoreRegion.noConfusion _) hpool, hov, fun u₁ => ?_⟩
  rw [(rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get_eq_of_disjoint hms
    (fun _ => Set.notMem_empty _) (fun k => hdisj (rootSubtreeLayout_port_ne_hdr h u₁ k) _)]
  exact ⟨(hfor u₁).rootNode, fun b =>
    SubtreeRep.congr_state (st := st) (st' := { st with sentCount := sc' })
      (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) ((hfor u₁).children b)⟩

end LoaderSpecs

/-! ## Section 4: Eight Two-Port `Store.Prog coreSig` Wrappers and Cost Bounds -/

private abbrev sentBitAccess (e : DispatchEnv) : BitAccess :=
  { base := e.qe.coordOne.fe.streamBase, bitPos := 0,
    width := e.sentCountBits, wordBits := e.qe.coordOne.fe.w }

private abbrev queryStep (p : ℕ × DispatchEnv) : Memory.Prog QueryResult :=
  queryRealGenProg ⟨p.2.qe, p.1⟩
private abbrev queryStepPre (w : ℕ) (p : ℕ × DispatchEnv) (ms : Memory.State) : Prop :=
  QueryRealPre w ⟨p.2.qe, p.1⟩ ms
private def queryCore : ℕ → Store.Prog coreSig QueryResult := withDispatchEnv queryStep
private def QueryCorePre := DispatchOpPre queryStep queryStepPre
private theorem realizes_queryCore :
    Store.Realizes (k := 1) (l := 2) coreSig .exact queryCore encode encode QueryCorePre
      (fun _ _ => 0) :=
  realizes_dispatchOp queryStep queryStepPre <| by
    realize [realizesBounded_queryRealGen]
    exact h

private abbrev overwriteStep (p : DpPairArgs × DispatchEnv) : Memory.Prog Unit :=
  overwriteRealGenProg ⟨p.2.qe, p.1.a, p.1.b⟩
private abbrev overwriteStepPre (w : ℕ) (p : DpPairArgs × DispatchEnv) (ms : Memory.State) : Prop :=
  OverwriteRealPre w ⟨p.2.qe, p.1.a, p.1.b⟩ ms
private def overwriteCore : DpPairArgs → Store.Prog coreSig Unit := withDispatchEnv overwriteStep
private def OverwriteCorePre := DispatchOpPre overwriteStep overwriteStepPre
private theorem realizes_overwriteCore :
    Store.Realizes (k := 2) (l := 0) coreSig .exact overwriteCore encode encode OverwriteCorePre
      (fun _ _ => 0) :=
  realizes_dispatchOp overwriteStep overwriteStepPre <| by
    realize [realizesBounded_overwriteRealGen]
    exact h

private abbrev checkDelStep (p : DpPairArgs × DispatchEnv) : Memory.Prog ℕ :=
  checkDeletePathGoodGenProg ⟨⟨p.2.qe, p.2.branchNLow2, p.2.nLow1⟩, p.1.a, p.1.b⟩
private abbrev checkDelStepPre (w : ℕ) (p : DpPairArgs × DispatchEnv) (ms : Memory.State) : Prop :=
  CheckDeletePathGoodPre w ⟨⟨p.2.qe, p.2.branchNLow2, p.2.nLow1⟩, p.1.a, p.1.b⟩ ms
private def checkDelCore : DpPairArgs → Store.Prog coreSig ℕ := withDispatchEnv checkDelStep
private def CheckDelCorePre := DispatchOpPre checkDelStep checkDelStepPre
private theorem realizes_checkDelCore :
    Store.Realizes (k := 2) (l := 1) coreSig .exact checkDelCore encode encode CheckDelCorePre
      (fun _ _ => 0) :=
  realizes_dispatchOp checkDelStep checkDelStepPre <| by
    realize [realizesBounded_checkDeletePathGoodGen]
    exact h

private abbrev checkInsStep (p : DpPairArgs × DispatchEnv) : Memory.Prog ℕ :=
  checkInsertPathGoodGenProg ⟨p.2.qe, p.1.a, p.1.b⟩
private abbrev checkInsStepPre (w : ℕ) (p : DpPairArgs × DispatchEnv) (ms : Memory.State) : Prop :=
  CheckInsertPathGoodPre w ⟨p.2.qe, p.1.a, p.1.b⟩ ms
private def checkInsCore : DpPairArgs → Store.Prog coreSig ℕ := withDispatchEnv checkInsStep
private def CheckInsCorePre := DispatchOpPre checkInsStep checkInsStepPre
private theorem realizes_checkInsCore :
    Store.Realizes (k := 2) (l := 1) coreSig .exact checkInsCore encode encode CheckInsCorePre
      (fun _ _ => 0) :=
  realizes_dispatchOp checkInsStep checkInsStepPre <| by
    realize [realizesBounded_checkInsertPathGoodGen]
    exact h

private abbrev insertStep (p : DpTripleArgs × DispatchEnv) : Memory.Prog Unit :=
  insertNormalGenProg ⟨p.2.qe, p.1.tag, p.1.idx, p.1.val⟩
private abbrev insertStepPre (w : ℕ) (p : DpTripleArgs × DispatchEnv) (ms : Memory.State) : Prop :=
  InsertNormalPre w ⟨p.2.qe, p.1.tag, p.1.idx, p.1.val⟩ ms
private def insertCore : DpTripleArgs → Store.Prog coreSig Unit := withDispatchEnv insertStep
private def InsertCorePre := DispatchOpPre insertStep insertStepPre
private theorem realizes_insertCore :
    Store.Realizes (k := 3) (l := 0) coreSig .exact insertCore encode encode InsertCorePre
      (fun _ _ => 0) :=
  realizes_dispatchOp insertStep insertStepPre <| by
    realize [realizesBounded_insertNormalGen]
    exact h

private abbrev deleteStep (p : DpPairArgs × DispatchEnv) : Memory.Prog Unit :=
  deleteNormalMemGenProg ⟨p.2.qe, p.2.mmRep, p.1.a, p.1.b⟩
private abbrev deleteStepPre (w : ℕ) (p : DpPairArgs × DispatchEnv) (ms : Memory.State) : Prop :=
  DeleteNormalMemPre w ⟨p.2.qe, p.2.mmRep, p.1.a, p.1.b⟩ ms
private def deleteCore : DpPairArgs → Store.Prog coreSig Unit := withDispatchEnv deleteStep
private def DeleteCorePre := DispatchOpPre deleteStep deleteStepPre
private theorem realizes_deleteCore :
    Store.Realizes (k := 2) (l := 0) coreSig .exact deleteCore encode encode DeleteCorePre
      (fun _ _ => 0) :=
  realizes_dispatchOp deleteStep deleteStepPre <| by
    realize [realizesBounded_deleteNormalMemGen]
    exact h

private abbrev readSentStep (p : Unit × DispatchEnv) : Memory.Prog ℕ :=
  readBitsAtGenProg (sentBitAccess p.2)
private abbrev readSentStepPre (w : ℕ) (p : Unit × DispatchEnv) (ms : Memory.State) : Prop :=
  BitAccessPre w (sentBitAccess p.2) ms
private def readSentCore : Unit → Store.Prog coreSig ℕ := withDispatchEnv readSentStep
private def ReadSentCorePre := DispatchOpPre readSentStep readSentStepPre
private theorem realizes_readSentCore :
    Store.Realizes (k := 0) (l := 1) coreSig .exact readSentCore encode encode ReadSentCorePre
      (fun _ _ => 0) :=
  realizes_dispatchOp readSentStep readSentStepPre <| by
    realize [realizesBounded_readBitsAtGen]
    exact h

private abbrev writeSentStep (p : ℕ × DispatchEnv) : Memory.Prog Unit :=
  writeBitsAtGenProg (sentBitAccess p.2, p.1)
private abbrev writeSentStepPre (w : ℕ) (p : ℕ × DispatchEnv) (ms : Memory.State) : Prop :=
  BitAccessPre w (sentBitAccess p.2) ms
private def writeSentCore : ℕ → Store.Prog coreSig Unit := withDispatchEnv writeSentStep
private def WriteSentCorePre := DispatchOpPre writeSentStep writeSentStepPre
private theorem realizes_writeSentCore :
    Store.Realizes (k := 1) (l := 0) coreSig .exact writeSentCore encode encode WriteSentCorePre
      (fun _ _ => 0) :=
  realizes_dispatchOp writeSentStep writeSentStepPre <| by
    realize [realizesBounded_writeBitsAtGen]
    exact h

private theorem dpScale_amort {C K sc p₀ p₁ A B : ℕ}
    (hCK : C ≤ K) (ham : sc + p₁ ≤ p₀ + A) (hAB : A + 1 ≤ B) :
    C * (sc + 1) + K * p₁ ≤ K * p₀ + K * B := by
  have h1 : C * (sc + 1) ≤ K * (sc + 1) := Nat.mul_le_mul_right _ hCK
  have h2 : K * (sc + 1 + p₁) ≤ K * (p₀ + B) := Nat.mul_le_mul_left K (by omega)
  rw [Nat.mul_add K (sc + 1) p₁, Nat.mul_add K p₀ B] at h2
  omega

private theorem dpAdd_loader {sc mc p₀ p₁ c : ℕ}
    (hce : sc = 87 + mc) (ham : mc + p₁ ≤ p₀ + c) : sc + p₁ ≤ p₀ + (87 + c) := by
  omega

section WrapperSpecs

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem dpEdge_le (h : ValidRegime U V n R p_min q_min p_max q_max) {j : ℕ}
    (hj : j < (canonicalSchedule h).depth) :
    routerRoundCostBound (canonicalSchedule h) j (canonicalSchedule h).cap +
      idCompressorCostBound (canonicalSchedule h) (j + 1) (canonicalSchedule h).cap ≤
      maxLevelStepCost q_min p_max :=
  (edgeCost_le_maxEdgeCost (canonicalSchedule h) hj).trans (maxEdgeCost_le_maxLevelStepCost h)

private theorem dpEdge0_le (h : ValidRegime U V n R p_min q_min p_max q_max) :
    routerRoundCostBound (canonicalSchedule h) 0 (canonicalSchedule h).cap +
      idCompressorCostBound (canonicalSchedule h) 1 (canonicalSchedule h).cap ≤
      maxLevelStepCost q_min p_max :=
  dpEdge_le h (j := 0) (Nat.lt_of_lt_of_le Nat.zero_lt_two (canonicalSchedule h).two_le_depth)

private theorem dpEdgeSum_le (h : ValidRegime U V n R p_min q_min p_max q_max)
    {c : ℕ} (hc : 1 ≤ c) (f : ℕ → ℕ)
    (hf : ∀ k, f k ≤ c + (routerRoundCostBound (canonicalSchedule h) (k + 1)
      (canonicalSchedule h).cap + idCompressorCostBound (canonicalSchedule h) (k + 2)
      (canonicalSchedule h).cap)) :
    ∑ k ∈ Finset.range ((canonicalSchedule h).depth - 1), f k ≤
      ((canonicalSchedule h).depth - 1) * (c * (maxLevelStepCost q_min p_max + 1)) := by
  set P := canonicalSchedule h
  set M := maxLevelStepCost q_min p_max
  refine (Finset.sum_le_card_nsmul _ _ (c * (M + 1)) fun k hk => ?_).trans_eq
    (by rw [Finset.card_range, smul_eq_mul])
  have hk' := Finset.mem_range.mp hk
  have he : routerRoundCostBound P (k + 1) P.cap + idCompressorCostBound P (k + 2) P.cap ≤ M :=
    dpEdge_le h (j := k + 1) (show k + 1 < P.depth by omega)
  have hM : M ≤ c * M := Nat.le_mul_of_pos_left M hc
  have hfk : f k ≤ c + (routerRoundCostBound P (k + 1) P.cap +
      idCompressorCostBound P (k + 2) P.cap) := hf k
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem dpCost_query_ow (h : ValidRegime U V n R p_min q_min p_max q_max) :
    87 + queryRealCost (canonicalSchedule h) + 1 ≤ 764 * (maxLevelStepCost q_min p_max + 1) ∧
    87 + overwriteRealCost (canonicalSchedule h) + 1 ≤
      822 * (maxLevelStepCost q_min p_max + 1) := by
  set P := canonicalSchedule h
  set M := maxLevelStepCost q_min p_max
  have hd2 := P.two_le_depth
  have he0 : routerRoundCostBound P 0 P.cap + idCompressorCostBound P 1 P.cap ≤ M := dpEdge0_le h
  have he1 : routerRoundCostBound P 1 P.cap + idCompressorCostBound P 2 P.cap ≤ M :=
    dpEdge_le h (j := 1) (show 1 < P.depth by omega)
  dsimp only [queryRealCost, overwriteRealCost]
  constructor <;> split_ifs with h3
  · have he2 : routerRoundCostBound P 2 P.cap + idCompressorCostBound P 3 P.cap ≤ M :=
      dpEdge_le h (j := 2) (show 2 < P.depth by omega)
    omega
  · omega
  · have he2 : routerRoundCostBound P 2 P.cap + idCompressorCostBound P 3 P.cap ≤ M :=
      dpEdge_le h (j := 2) (show 2 < P.depth by omega)
    omega
  · omega

private theorem dpCost_checkDel (h : ValidRegime U V n R p_min q_min p_max q_max) :
    87 + checkDeletePathGoodCost (canonicalSchedule h) + 1 ≤
      242 * (maxLevelStepCost q_min p_max + 1) * ((canonicalSchedule h).depth + 1) := by
  have he0 := dpEdge0_le h
  have hsum := dpEdgeSum_le h (c := 242) (by decide)
    (fun k => 242 + (routerRoundCostBound (canonicalSchedule h) (k + 1) (canonicalSchedule h).cap +
      idCompressorCostBound (canonicalSchedule h) (k + 2) (canonicalSchedule h).cap))
    (fun _ => le_rfl)
  let P := canonicalSchedule h
  let M := maxLevelStepCost q_min p_max
  have hmul : (P.depth - 1) * (242 * (M + 1)) + 242 * (M + 1) ≤
      242 * (M + 1) * (P.depth + 1) := by
    rw [Nat.mul_comm (P.depth - 1), ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  dsimp only [P, M] at hsum hmul
  dsimp only [checkDeletePathGoodCost]
  omega

private theorem dpMaxEdge_mul (h : ValidRegime U V n R p_min q_min p_max q_max)
    (k c : ℕ) (hc : 1 ≤ c) :
    k * (maxEdgeCost (canonicalSchedule h) + c) ≤
      k * (c * (maxLevelStepCost q_min p_max + 1)) := by
  have hme := maxEdgeCost_le_maxLevelStepCost h
  have hM := Nat.le_mul_of_pos_left (maxLevelStepCost q_min p_max) hc
  refine Nat.mul_le_mul_left k ?_
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem dpCost_checkIns (h : ValidRegime U V n R p_min q_min p_max q_max)
    (g : (canonicalSchedule h).SeedAssignment)
    (S' : Finset (Fin (canonicalSchedule h).paddedUniv)) :
    let P := canonicalSchedule h
    87 + checkInsertPathGoodCost P (minBadLevel P g S') + 1 ≤
      310 * (maxLevelStepCost q_min p_max + 1) * (P.depth + 1) +
        100 * (maxLevelStepCost q_min p_max + 1) * rehashSqCost P g S' := by
  intro P
  set M := maxLevelStepCost q_min p_max
  have h1 : P.depth * (maxEdgeCost P + 310) ≤ P.depth * (310 * (M + 1)) :=
    dpMaxEdge_mul h P.depth 310 (by decide)
  have h2 : P.depth * (310 * (M + 1)) + 310 * (M + 1) = 310 * (M + 1) * (P.depth + 1) := by ring
  dsimp only [checkInsertPathGoodCost, rehashSqCost]
  split_ifs with hr hle
  · have h3 : P.nFloor (minBadLevel P g S') * (maxEdgeCost P + 100) ≤
        100 * (M + 1) * P.nFloor (minBadLevel P g S') ^ 2 :=
      ((dpMaxEdge_mul h _ 100 (by decide)).trans
        (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _))).trans_eq (Nat.mul_comm _ _)
    omega
  · exact absurd hr.2 hle
  all_goals omega

private theorem dpCost_insert (h : ValidRegime U V n R p_min q_min p_max q_max) :
    87 + insertNormalCost (canonicalSchedule h) 5100 + 1 ≤
      1848 * (maxLevelStepCost q_min p_max + 1) * ((canonicalSchedule h).depth + 1) := by
  have he0 := dpEdge0_le h
  have hsum := dpEdgeSum_le h (c := 258) (by decide)
    (fun k => 96 + (routerRoundCostBound (canonicalSchedule h) (k + 1) (canonicalSchedule h).cap +
      idCompressorCostBound (canonicalSchedule h) (k + 2) (canonicalSchedule h).cap) + 162)
    (fun _ => by omega)
  let P := canonicalSchedule h
  let M := maxLevelStepCost q_min p_max
  have hd2 := P.two_le_depth
  have h2 : 3 * (1590 * (M + 1)) ≤ (P.depth + 1) * (1590 * (M + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (P.depth + 1) * (258 * (M + 1)) + (P.depth + 1) * (1590 * (M + 1)) =
      1848 * (M + 1) * (P.depth + 1) := by ring
  have h4 : (P.depth - 1) * (258 * (M + 1)) + 2 * (258 * (M + 1)) =
      (P.depth + 1) * (258 * (M + 1)) := by
    rw [← Nat.add_mul, show P.depth - 1 + 2 = P.depth + 1 by omega]
  dsimp only [P, M] at hsum h2 h3 h4
  dsimp only [insertNormalCost]
  omega

private theorem dpCost_delete (h : ValidRegime U V n R p_min q_min p_max q_max) (lr : ℕ) :
    let P := canonicalSchedule h
    87 + (P.depth * (maxEdgeCost P + 104) + deleteFromCost P P.depth 1044 lr) + 1 ≤
      710 * (maxLevelStepCost q_min p_max + 1) * (P.depth + 1) + 112 * lr := by
  intro P
  set M := maxLevelStepCost q_min p_max
  have hd2 := P.two_le_depth
  have h1 : P.depth * (maxEdgeCost P + 104) ≤ P.depth * (104 * (M + 1)) :=
    dpMaxEdge_mul h P.depth 104 (by decide)
  have h2 : (P.depth - 1) * (maxEdgeCost P + 606) ≤ (P.depth - 1) * (606 * (M + 1)) :=
    dpMaxEdge_mul h (P.depth - 1) 606 (by decide)
  have h3 : P.depth * (104 * (M + 1)) + 104 * (M + 1) +
      ((P.depth - 1) * (606 * (M + 1)) + 2 * (606 * (M + 1))) =
      710 * (M + 1) * (P.depth + 1) := by
    rw [← Nat.add_mul (P.depth - 1) 2, show P.depth - 1 + 2 = P.depth + 1 by omega]
    ring
  dsimp only [deleteFromCost]
  rw [ite_eq_left rfl]
  omega

variable {w padCard : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
variable {scheme : DynamicMatching.Scheme
  (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
variable {st : (canonicalSchedule h).TreeState} {s : AddressSpaceStore CorePort}

open Classical in
private theorem dpCheckPost_of {res : ℕ}
    {S' : Finset (Fin (canonicalSchedule h).paddedUniv)} {ms ms' : Memory.State}
    (hp : PathCheckPost h w 0 padCard scheme st S' ms res ms') :
    ms'.frontier = ms.frontier ∧ CheckMemPost h w padCard scheme st S' ms.mem res ms'.mem := by
  have hres : res = minBadLevel (canonicalSchedule h) st.seeds S' := by
    dsimp only [minBadLevel]
    rcases lt_or_eq_of_le hp.le_sentinel with hlt | heq
    · obtain ⟨hbad, hmin⟩ := hp.lt_sentinel_spec hlt
      have hex : ∃ ℓ, hasBadSeedOn st.seeds S' ℓ := ⟨res, hbad⟩
      rw [dite_eq_left hex]
      exact ((Nat.find_eq_iff hex).mpr ⟨hbad, hmin⟩).symm
    · have hall := hp.eq_sentinel_iff.mp heq
      rw [dite_eq_right (fun ⟨ℓ, hℓ, u, hb⟩ => hb (hall.2 ℓ hℓ u)), heq]
  exact ⟨hp.state_post.frontier_eq, hres, hp.state_post.rep, hp.state_post.pot_eq,
    hp.le_sentinel, hp.eq_sentinel_iff, hp.lt_sentinel_spec⟩

private def DpAmortPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (st' : (canonicalSchedule h).TreeState) (cost bound : ℕ) (m₀ : ℕ → ℕ)
    (_ : Unit) (m₁ : ℕ → ℕ) : Prop :=
  TreeMemRep h w 0 scheme st' padCard m₁ ∧
    cost + rootForestPot (canonicalTreeLayout h w 0).fe m₁ ≤
      rootForestPot (canonicalTreeLayout h w 0).fe m₀ + bound

private theorem queryCore_storeTriple {dict : Dictionary.State (canonicalSchedule h).univ}
    (ctx : DispatchCoreCtx h w padCard scheme st s)
    (hwfd : st.WellFormed scheme dict) (u : Fin (canonicalSchedule h).univ) :
    QueryCorePre w u.val s ∧
    DpStoreSpec h w s (queryCore u.val) (87 + queryRealCost (canonicalSchedule h))
      (fun res m => res = queryResultOf (dict u) ∧
        RepPot h w padCard scheme st (s .core).mem m) :=
  let ⟨hpre, hft⟩ := queryReal_spec (s := dpCoreState s)
    ctx.fitU ctx.fitV ctx.fr_le ctx.wf ctx.rep hwfd u
  let ⟨hsp, _, hst⟩ := dispatchOp_storeTriple_of (a := u.val)
    (Q' := fun res m => res = queryResultOf (dict u) ∧
      RepPot h w padCard scheme st (s .core).mem m)
    queryStep queryStepPre ctx hpre hft (dpQueryMod_lt h w)
    fun _ _ hp => ⟨hp.frontier_eq, hp.result_eq, hp.rep, hp.pot_eq⟩
  ⟨hsp, hst⟩

private theorem overwriteCore_storeTriple {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    (ctx : DispatchCoreCtx h w padCard scheme st s)
    (hwfp : st.WellFormedPadded scheme d storeLvl)
    (u : Fin (canonicalSchedule h).univ) (vNew : Fin (canonicalSchedule h).valBound) :
    OverwriteCorePre w ⟨u.val, vNew.val⟩ s ∧
    DpStoreSpec h w s (overwriteCore ⟨u.val, vNew.val⟩)
      (87 + overwriteRealCost (canonicalSchedule h))
      (fun _ => RepPot h w padCard scheme
        (st.rawOverwrite scheme ((canonicalSchedule h).embedReal u) vNew) (s .core).mem) :=
  let ⟨hpre, hft⟩ := overwriteReal_spec (s := dpCoreState s)
    ctx.fitU ctx.fitV ctx.fr_le ctx.wf ctx.rep hwfp u vNew
  let ⟨hsp, _, hst⟩ := dispatchOp_storeTriple_of (a := DpPairArgs.mk u.val vNew.val)
    (Q' := fun _ => RepPot h w padCard scheme
      (st.rawOverwrite scheme ((canonicalSchedule h).embedReal u) vNew) (s .core).mem)
    overwriteStep overwriteStepPre ctx hpre hft (fun _ => subtreeStepModSet_lt_totalSpaceWords h)
    fun _ _ hp => ⟨hp.frontier_eq, hp.rep, hp.pot_eq⟩
  ⟨hsp, hst⟩

private theorem checkDelCore_storeTriple {tag idx : ℕ} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    (ctx : DispatchCoreCtx h w padCard scheme st s)
    (hwfp : st.WellFormedPadded scheme d storeLvl) (z : Fin (canonicalSchedule h).paddedUniv)
    (hz_key : PaddedKeyEnc U n tag idx z) (hz_mem : z ∈ (canonicalSchedule h).paddedDom d)
    (hlo0 : (canonicalSchedule h).nLow 0 ≤ (((canonicalSchedule h).paddedDom d).erase z).card) :
    CheckDelCorePre w ⟨tag, idx⟩ s ∧
    DpStoreSpec h w s (checkDelCore ⟨tag, idx⟩)
      (87 + checkDeletePathGoodCost (canonicalSchedule h))
      (CheckMemPost h w padCard scheme st (((canonicalSchedule h).paddedDom d).erase z)
        (s .core).mem) :=
  let ⟨hpre, hft⟩ := checkDeletePathGood_spec (s := dpCoreState s)
    ctx.fitU ctx.fr_le ctx.wf ctx.rep hwfp z hz_key hz_mem hlo0
  let ⟨hsp, _, hst⟩ := dispatchOp_storeTriple_of (a := DpPairArgs.mk tag idx)
    (Q' := CheckMemPost h w padCard scheme st (((canonicalSchedule h).paddedDom d).erase z)
      (s .core).mem)
    checkDelStep checkDelStepPre ctx hpre hft
    (fun _ hm => subtreeStepModSet_lt_totalSpaceWords h (Or.inl hm))
    fun _ _ hp => dpCheckPost_of hp.toPathCheckPost
  ⟨hsp, hst⟩

private theorem checkInsCore_storeTriple {tag idx : ℕ} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    (ctx : DispatchCoreCtx h w padCard scheme st s)
    (hwfp : st.WellFormedPadded scheme d storeLvl) (x : Fin (canonicalSchedule h).paddedUniv)
    (hx_key : PaddedKeyEnc U n tag idx x) (hfresh : x ∉ (canonicalSchedule h).paddedDom d)
    (hhi0 : (Insert.insert x ((canonicalSchedule h).paddedDom d)).card ≤
      (canonicalSchedule h).nHigh 0) :
    let P := canonicalSchedule h
    let S' := Insert.insert x (P.paddedDom d)
    CheckInsCorePre w ⟨tag, idx⟩ s ∧
    DpStoreSpec h w s (checkInsCore ⟨tag, idx⟩)
      (87 + checkInsertPathGoodCost P (minBadLevel P st.seeds S'))
      (CheckMemPost h w padCard scheme st S' (s .core).mem) := by
  intro P S'
  obtain ⟨hpre, hft⟩ := checkInsertPathGood_spec (s := dpCoreState s)
    ctx.fitU ctx.fitV ctx.fr_le ctx.wf ctx.rep hwfp x hx_key hfresh hhi0
  obtain ⟨-, -, -, hpost₀⟩ := framedTriple_iff_realization.mp hft
  have hft' := hft.mono
    (le_of_eq (congrArg (checkInsertPathGoodCost P) (dpCheckPost_of hpost₀).2.res_eq))
    fun _ _ hp => hp
  obtain ⟨hsp, _, hst⟩ := dispatchOp_storeTriple_of (a := DpPairArgs.mk tag idx)
    (Q' := CheckMemPost h w padCard scheme st S' (s .core).mem)
    checkInsStep checkInsStepPre ctx hpre hft' (dpQueryMod_lt h w) fun _ _ hp => dpCheckPost_of hp
  exact ⟨hsp, hst⟩

private theorem insertCore_storeTriple {tag idx : ℕ} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    (ctx : DispatchCoreCtx h w padCard scheme st s)
    (hwfp : st.WellFormedPadded scheme d storeLvl) (x : Fin (canonicalSchedule h).paddedUniv)
    (hx_key : PaddedKeyEnc U n tag idx x) (v : Fin (canonicalSchedule h).valBound)
    (hfresh : x ∉ (canonicalSchedule h).paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x ((canonicalSchedule h).paddedDom d))) :
    let P := canonicalSchedule h
    let a : DpTripleArgs := ⟨tag, idx, v.val⟩
    InsertCorePre w a s ∧
    DpStoreSpec h w s (insertCore a) (Store.cost (insertCore a) s)
      (DpAmortPost h w padCard scheme (st.normalInsertFresh hwfp x v hfresh hgood')
        (Store.cost (insertCore a) s) (87 + insertNormalCost P 5100) (s .core).mem) := by
  intro P a
  obtain ⟨hpre, hft⟩ := insertNormal_spec (s := dpCoreState s)
    ctx.fitU ctx.fr_le ctx.wf ctx.rep hwfp x hx_key v hfresh hgood'
  obtain ⟨hsp, hce, hst⟩ := dispatchOp_storeTriple_of (a := a)
    (Q' := DpAmortPost h w padCard scheme (st.normalInsertFresh hwfp x v hfresh hgood')
      (memoryCost (insertStep (a, canonicalDispatchEnv h w)) (dpCoreState s))
      (insertNormalCost P 5100) (s .core).mem)
    insertStep insertStepPre ctx hpre hft (fun _ => subtreeStepModSet_lt_totalSpaceWords h)
    fun _ _ hp => ⟨hp.frontier_eq, hp.rep, hp.amort_cost⟩
  obtain ⟨hv, -, hms, hcfg', htl, hrep', ham⟩ := Store.storeTriple_iff.mp hst
  exact ⟨hsp, Store.storeTriple_iff.mpr ⟨hv, le_rfl, hms, hcfg', htl, hrep',
    dpAdd_loader hce ham⟩⟩

private theorem deleteCore_storeTriple {tag idx : ℕ} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    (ctx : DispatchCoreCtx h w padCard scheme st s)
    (hwfp : st.WellFormedPadded scheme d storeLvl) (z : Fin (canonicalSchedule h).paddedUniv)
    (hz_key : PaddedKeyEnc U n tag idx z) (hz_mem : z ∈ (canonicalSchedule h).paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (((canonicalSchedule h).paddedDom d).erase z)) :
    let P := canonicalSchedule h
    let lr := DynamicMatching.rounds scheme (st.leaves (st.seeds.nodeAt P.depth le_rfl z)).dom
    let a : DpPairArgs := ⟨tag, idx⟩
    DeleteCorePre w a s ∧
    DpStoreSpec h w s (deleteCore a) (Store.cost (deleteCore a) s)
      (DpAmortPost h w padCard scheme (st.normalDeleteMem scheme z)
        (Store.cost (deleteCore a) s)
        (87 + (P.depth * (maxEdgeCost P + 104) + deleteFromCost P P.depth 1044 lr))
        (s .core).mem) := by
  intro P lr a
  obtain ⟨hpre, hft⟩ := deleteNormalMem_spec (s := dpCoreState s)
    ctx.fitU ctx.fitV ctx.fr_le ctx.wf ctx.rep hwfp z hz_key hz_mem hgood'
  obtain ⟨hsp, hce, hst⟩ := dispatchOp_storeTriple_of (a := a)
    (Q' := DpAmortPost h w padCard scheme (st.normalDeleteMem scheme z)
      (memoryCost (deleteStep (a, canonicalDispatchEnv h w)) (dpCoreState s))
      (P.depth * (maxEdgeCost P + 104) + deleteFromCost P P.depth 1044 lr) (s .core).mem)
    deleteStep deleteStepPre ctx hpre hft (fun _ => subtreeStepModSet_lt_totalSpaceWords h)
    fun _ _ ⟨hfr, _, hrep', ham⟩ => ⟨hfr, hrep', ham⟩
  obtain ⟨hv, -, hms, hcfg', htl, hrep', ham⟩ := Store.storeTriple_iff.mp hst
  exact ⟨hsp, Store.storeTriple_iff.mpr ⟨hv, le_rfl, hms, hcfg', htl, hrep',
    dpAdd_loader hce ham⟩⟩

private theorem readSentCore_storeTriple (ctx : DispatchCoreCtx h w padCard scheme st s) :
    ReadSentCorePre w () s ∧
    DpStoreSpec h w s (readSentCore ()) 89
      (fun res m => res = st.sentCount ∧ m = (s .core).mem) := by
  obtain ⟨hw_pos, hsc_w, htb_pos, hfr_sb⟩ :=
    sentCount_access_bounds (ms := dpCoreState s) ctx.fitU.le ctx.fr_le
  have hft := readBitsAtGenProg_framedTriple
    (a := sentBitAccess (canonicalDispatchEnv h w)) (s := dpCoreState s) rfl hw_pos htb_pos hfr_sb
  obtain ⟨hsp, _, hst⟩ := dispatchOp_storeTriple_of (a := ())
    (Q' := fun res m => res = st.sentCount ∧ m = (s .core).mem)
    readSentStep readSentStepPre ctx
    ⟨layoutTotalBits h, rfl, hw_pos, hsc_w, htb_pos, hfr_sb⟩ hft
    (fun _ hm => (Set.notMem_empty _ hm).elim)
    fun _ _ ⟨hr, ht⟩ =>
      ⟨congrArg Memory.State.frontier ht, hr.trans ctx.rep.sentCount_eq,
        congrArg Memory.State.mem ht⟩
  exact ⟨hsp, hst⟩

private theorem writeSentCore_storeTriple (ctx : DispatchCoreCtx h w padCard scheme st s)
    (sc' : ℕ) (hsc' : sc' ≤ (canonicalSchedule h).cap) :
    WriteSentCorePre w sc' s ∧
    DpStoreSpec h w s (writeSentCore sc') 91
      (fun _ => RepPot h w padCard scheme { st with sentCount := sc' } (s .core).mem) := by
  obtain ⟨hw_pos, hsc_w, htb_pos, hfr_sb⟩ :=
    sentCount_access_bounds (ms := dpCoreState s) ctx.fitU.le ctx.fr_le
  have hwft := writeBitsAtGenProg_framedTriple (a := sentBitAccess (canonicalDispatchEnv h w))
    (val := sc') (s := dpCoreState s) rfl hsc_w htb_pos ctx.wf hfr_sb
  obtain ⟨-, -, hmod, hst_eq⟩ := Memory.framedTriple_iff.mp hwft
  obtain ⟨hrep', hpot'⟩ := treeMemRep_of_sentCount_write (ms := dpCoreState s)
    ctx.fitU.le ctx.fr_le ctx.rep hsc' (hst_eq ▸ hmod)
  obtain ⟨hsp, _, hst⟩ := dispatchOp_storeTriple_of (a := sc')
    (Q' := fun _ => RepPot h w padCard scheme { st with sentCount := sc' } (s .core).mem)
    writeSentStep writeSentStepPre ctx ⟨layoutTotalBits h, rfl, hw_pos, hsc_w, htb_pos, hfr_sb⟩
    hwft (fun _ hm => subtreeStepModSet_lt_totalSpaceWords h (Or.inr hm))
    fun _ _ ht => ht.symm ▸ ⟨rfl, hrep', hpot'⟩
  exact ⟨hsp, hst⟩

end WrapperSpecs

/-! ## Section 5: Packaging `DispatchPrimOps` -/

private abbrev dpLift {k l nS m r : ℕ}
    (emit : ∀ {r' : ℕ}, (Fin k → Fin r') → (Fin (l + nS + 1) → Fin r') → DpCCode r')
    (hle : 0 + (l + nS + 1) ≤ m) (src : Fin k → Fin r) (tmp : Fin m → Fin r) : DpPCode r :=
  (emit src (grRegSlice tmp 0 (l + nS + 1) hle)).mapPort CorePort.toPhys coreSig_le_physSig

private theorem dpLift_nrw {k l nS m C r : ℕ} {δ α : Type}
    {p : δ → Store.Prog coreSig α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → AddressSpaceStore CorePort → Prop}
    {emit : ∀ {r' : ℕ}, (Fin k → Fin r') → (Fin (l + nS + 1) → Fin r') → DpCCode r'}
    (hspec : Store.Realizes.Spec coreSig .exact p input output safe (fun _ _ => 0) nS C emit)
    (hle : 0 + (l + nS + 1) ≤ m) {src : Fin k → Fin r} {tmp : Fin m → Fin r}
    (htmp : Function.Injective tmp) (hd : ∀ i j, src i ≠ tmp j) :
    ¬(dpLift emit hle src tmp).ReadsWidth :=
  mt (readsWidth_mapPort ..).mp (hspec _ _ (Layout.slice_inj htmp hle) (fun i _ => hd i _)).1

private theorem dpLift_run {U V n R p_min q_min p_max q_max k l nS m C r w c b : ℕ} {δ α : Type}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {p : δ → Store.Prog coreSig α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → AddressSpaceStore CorePort → Prop}
    {emit : ∀ {r' : ℕ}, (Fin k → Fin r') → (Fin (l + nS + 1) → Fin r') → DpCCode r'}
    {src : Fin k → Fin r} {tmp : Fin m → Fin r} {d : δ} {x : DpPData r}
    {Q : α → (ℕ → ℕ) → Prop}
    (hspec : Store.Realizes.Spec coreSig .exact p input output safe (fun _ _ => 0) nS C emit)
    (hle : 0 + (l + nS + 1) ≤ m) (htmp : Function.Injective tmp) (hd : ∀ i j, src i ≠ tmp j)
    (hx : PhysRehashReady h w x) (hin : x.regs ∘ src = input d)
    (hpair : safe w d (physToCore x).addressSpaces ∧
      DpStoreSpec h w (physToCore x).addressSpaces (p d) c Q)
    (hb : C * (c + 1) ≤ b) :
    ∃ (res : α) (y : DpPData r),
      CodeExecPeak w (dpLift emit hle src tmp) x
        (fun z pk => z = y ∧ ∀ q, pk q = (x.addressSpaces q).frontier) b ∧
      PhysRehashFrame h w tmp x y ∧
      (∀ i : Fin l, y.regs (tmp ⟨i.val, by omega⟩) = output res i) ∧
      Q res (y.addressSpaces .core).mem := by
  obtain ⟨res, y, hex, hf, _, hout, hQ⟩ := runCoreStorePhys (Q := Q) hspec
    (Layout.slice_inj htmp hle) (fun i _ => hd i _) hx hin hpair.1 hpair.2
  refine ⟨res, y, hex.mono (fun _ _ hz => hz) hb,
    (PhysRehashFrame.refl tmp hx.bounded).trans hf (fun _ => ⟨_, rfl⟩),
    fun i => ?_, hQ⟩
  exact (congrArg (fun j => y.regs (tmp j)) (Fin.ext (Nat.zero_add i.val).symm)).trans (hout i)

private theorem dpCtx {U V n R p_min q_min p_max q_max r w padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {x : DpPData r}
    (hU : Fits w U) (hV : Fits w V) (hx : PhysRehashReady h w x)
    (hrep : TreeMemRep h w 0 scheme st padCard (x.addressSpaces .core).mem) :
    DispatchCoreCtx h w padCard scheme st (physToCore x).addressSpaces :=
  ⟨hx.cfg, hx.core_width, hU, hV, hx.toCore.space_le, hx.core_wf, hrep⟩

private theorem dpD1 {r m : ℕ} {r0 : Fin r} {tmp : Fin m → Fin r} (h0 : ∀ j, r0 ≠ tmp j)
    (i : Fin 1) (j : Fin m) : (![r0] : Fin 1 → Fin r) i ≠ tmp j :=
  match i with | ⟨0, _⟩ => h0 j

private theorem dpD2 {r m : ℕ} {r0 r1 : Fin r} {tmp : Fin m → Fin r}
    (h0 : ∀ j, r0 ≠ tmp j) (h1 : ∀ j, r1 ≠ tmp j) (i : Fin 2) (j : Fin m) :
    (![r0, r1] : Fin 2 → Fin r) i ≠ tmp j :=
  match i with | ⟨0, _⟩ => h0 j | ⟨1, _⟩ => h1 j

private theorem dpD3 {r m : ℕ} {r0 r1 r2 : Fin r} {tmp : Fin m → Fin r}
    (h0 : ∀ j, r0 ≠ tmp j) (h1 : ∀ j, r1 ≠ tmp j) (h2 : ∀ j, r2 ≠ tmp j)
    (i : Fin 3) (j : Fin m) : (![r0, r1, r2] : Fin 3 → Fin r) i ≠ tmp j :=
  match i with | ⟨0, _⟩ => h0 j | ⟨1, _⟩ => h1 j | ⟨2, _⟩ => h2 j

private theorem dpE1 {r v : ℕ} {regs : Fin r → ℕ} {r0 : Fin r} (h0 : regs r0 = v) :
    regs ∘ ![r0] = encode v :=
  funext fun i => match i with | ⟨0, _⟩ => h0

private theorem dpE2 {r a b : ℕ} {regs : Fin r → ℕ} {r0 r1 : Fin r}
    (h0 : regs r0 = a) (h1 : regs r1 = b) : regs ∘ ![r0, r1] = encode (⟨a, b⟩ : DpPairArgs) :=
  funext fun i => match i with
    | ⟨0, _⟩ => h0.trans (encDpPairArgs_coord_0 ⟨a, b⟩).symm
    | ⟨1, _⟩ => h1.trans (encDpPairArgs_coord_1 ⟨a, b⟩).symm

private theorem dpE3 {r t i v : ℕ} {regs : Fin r → ℕ} {r0 r1 r2 : Fin r}
    (h0 : regs r0 = t) (h1 : regs r1 = i) (h2 : regs r2 = v) :
    regs ∘ ![r0, r1, r2] = encode (⟨t, i, v⟩ : DpTripleArgs) :=
  funext fun j => match j with
    | ⟨0, _⟩ => h0.trans (encDpTripleArgs_coord_0 ⟨t, i, v⟩).symm
    | ⟨1, _⟩ => h1.trans (encDpTripleArgs_coord_1 ⟨t, i, v⟩).symm
    | ⟨2, _⟩ => h2.trans (encDpTripleArgs_coord_2 ⟨t, i, v⟩).symm

private theorem dpQueryOut_eq {res : QueryResult} {ans : Option ℕ}
    (hres : res = queryResultOf ans) :
    encode res 0 = (if ans.isSome then 1 else 0) ∧ encode res 1 = ans.getD 0 := by
  subst hres
  refine ⟨(encQueryResult_coord_0 _).trans ?_, (encQueryResult_coord_1 _).trans ?_⟩ <;>
    cases ans <;> rfl

/-- The eight-primitive parameter-free, width-free `physSig` bundle `DispatchPrimOps` is
inhabited. -/
theorem exists_dispatchPrimOps : Nonempty DispatchPrimOps := by
  obtain ⟨nQ, cQ, eQ, hQ⟩ := realizes_queryCore
  obtain ⟨nOW, cOW, eOW, hOW⟩ := realizes_overwriteCore
  obtain ⟨nCD, cCD, eCD, hCD⟩ := realizes_checkDelCore
  obtain ⟨nCI, cCI, eCI, hCI⟩ := realizes_checkInsCore
  obtain ⟨nIns, cIns, eIns, hIns⟩ := realizes_insertCore
  obtain ⟨nDel, cDel, eDel, hDel⟩ := realizes_deleteCore
  obtain ⟨nRS, cRS, eRS, hRS⟩ := realizes_readSentCore
  obtain ⟨nWS, cWS, eWS, hWS⟩ := realizes_writeSentCore
  let nP := max (2 + nQ + 1) (max (0 + nOW + 1) (max (1 + nCD + 1) (max (1 + nCI + 1)
    (max (0 + nIns + 1) (max (0 + nDel + 1) (max (1 + nRS + 1) (0 + nWS + 1)))))))
  refine ⟨⟨nP, cQ, cOW, cCD, cCI, cIns, cDel, cRS, cWS, by omega,
    fun r0 => dpLift eQ (by omega) ![r0], fun r0 r1 => dpLift eOW (by omega) ![r0, r1],
    fun r0 r1 => dpLift eCD (by omega) ![r0, r1], fun r0 r1 => dpLift eCI (by omega) ![r0, r1],
    fun r0 r1 r2 => dpLift eIns (by omega) ![r0, r1, r2],
    fun r0 r1 => dpLift eDel (by omega) ![r0, r1],
    fun tmp => dpLift eRS (by omega) Fin.elim0 tmp, fun r0 => dpLift eWS (by omega) ![r0],
    fun _ _ ht d0 => ⟨dpLift_nrw hQ (by omega) ht (dpD1 d0), fun u hU hV hx hr hw hr0 => ?_⟩,
    fun _ _ _ ht d0 d1 => ⟨dpLift_nrw hOW (by omega) ht (dpD2 d0 d1),
      fun u v hU hV hx hr hw hr0 hr1 => ?_⟩,
    fun _ _ _ ht d0 d1 => ⟨dpLift_nrw hCD (by omega) ht (dpD2 d0 d1),
      fun z hU hV hx hr hw hk hm hlo hr0 hr1 => ?_⟩,
    fun _ _ _ ht d0 d1 => ⟨dpLift_nrw hCI (by omega) ht (dpD2 d0 d1),
      fun xk hU hV hx hr hw hk hfr hhi hr0 hr1 => ?_⟩,
    fun _ _ _ _ ht d0 d1 d2 => ⟨dpLift_nrw hIns (by omega) ht (dpD3 d0 d1 d2),
      fun xk v hU hV hx hr hw hk hfr hg hr0 hr1 hr2 => ?_⟩,
    fun _ _ _ ht d0 d1 => ⟨dpLift_nrw hDel (by omega) ht (dpD2 d0 d1),
      fun z hU hV hx hr hw hk hm hg hr0 hr1 => ?_⟩,
    fun _ ht => ⟨dpLift_nrw hRS (by omega) ht (fun i => i.elim0), fun hU hV hx hr => ?_⟩,
    fun _ _ ht d0 => ⟨dpLift_nrw hWS (by omega) ht (dpD1 d0), fun hU hV hx hr hsc hr0 => ?_⟩⟩⟩
  · obtain ⟨_, y, he, hf, ho, hres, hrp⟩ := dpLift_run hQ (by omega) ht (dpD1 d0) hx (dpE1 hr0)
      (queryCore_storeTriple (dpCtx hU hV hx hr) hw u)
      (Nat.mul_le_mul_left cQ (dpCost_query_ow _).1)
    exact ⟨y, he.mono (fun _ _ hz => hz) (le_of_eq (by ring)), hf,
      (ho 0).trans (dpQueryOut_eq hres).1, (ho 1).trans (dpQueryOut_eq hres).2, hrp⟩
  · obtain ⟨_, y, he, hf, _, hrp⟩ := dpLift_run hOW (by omega) ht (dpD2 d0 d1) hx (dpE2 hr0 hr1)
      (overwriteCore_storeTriple (dpCtx hU hV hx hr) hw u v)
      (Nat.mul_le_mul_left cOW (dpCost_query_ow _).2)
    exact ⟨y, he.mono (fun _ _ hz => hz) (le_of_eq (by ring)), hf, hrp⟩
  · obtain ⟨res, y, he, hf, ho, hcp⟩ := dpLift_run hCD (by omega) ht (dpD2 d0 d1) hx (dpE2 hr0 hr1)
      (checkDelCore_storeTriple (dpCtx hU hV hx hr) hw z hk hm hlo)
      (Nat.mul_le_mul_left cCD (dpCost_checkDel _))
    exact ⟨res, y, he.mono (fun _ _ hz => hz) (le_of_eq (by ring)), hf, ho 0, hcp⟩
  · obtain ⟨res, y, he, hf, ho, hcp⟩ := dpLift_run hCI (by omega) ht (dpD2 d0 d1) hx (dpE2 hr0 hr1)
      (checkInsCore_storeTriple (dpCtx hU hV hx hr) hw xk hk hfr hhi)
      (Nat.mul_le_mul_left cCI (dpCost_checkIns _ _ _))
    exact ⟨res, y, he.mono (fun _ _ hz => hz) (le_of_eq (by ring)), hf, ho 0, hcp⟩
  · obtain ⟨_, y, he, hf, _, hr', ham⟩ := dpLift_run hIns (by omega) ht (dpD3 d0 d1 d2) hx
      (dpE3 hr0 hr1 hr2) (insertCore_storeTriple (dpCtx hU hV hx hr) hw xk hk v hfr hg) le_rfl
    exact ⟨_, y, he, hf, hr', fun _ hK => dpScale_amort hK ham (dpCost_insert _)⟩
  · obtain ⟨_, y, he, hf, _, hr', ham⟩ := dpLift_run hDel (by omega) ht (dpD2 d0 d1) hx
      (dpE2 hr0 hr1) (deleteCore_storeTriple (dpCtx hU hV hx hr) hw z hk hm hg) le_rfl
    exact ⟨_, y, he, hf, hr', fun _ hK => dpScale_amort hK ham (dpCost_delete _ _)⟩
  · obtain ⟨_, y, he, hf, ho, hres, hmem⟩ := dpLift_run (src := Fin.elim0) hRS (by omega) ht
      (fun i => i.elim0) hx (funext fun i => i.elim0)
      (readSentCore_storeTriple (dpCtx hU hV hx hr)) (Nat.mul_comm cRS 90).le
    exact ⟨y, he, hf, (ho 0).trans hres, hmem⟩
  · obtain ⟨_, y, he, hf, _, hrp⟩ := dpLift_run hWS (by omega) ht (dpD1 d0) hx (dpE1 hr0)
      (writeSentCore_storeTriple (dpCtx hU hV hx hr) _ hsc) (Nat.mul_comm cWS 92).le
    exact ⟨y, he, hf, hrp⟩

/-! ## Section 6: Closed Boundary Witness -/

/-- Closed non-vacuity witness at `depth = 2`, `U = 2 ^ w - 1` (`¬Fits w (U + n)`), and
`V ∈ {1, 2 ^ w - 1}` (without unfolding `thresholdLogN`), checking `exists_dispatchPrimOps`,
`fullSpaceWords_le_three_mul`, the loader precondition `LoadDispatchEnvPre` (via
`loadDispatchEnv_triple`), the empty-to-singleton sentinel-padding swap, and `obsSW_congr_mem`
(without instantiating `TreeMemRep` or `hQ`..`hWS`; end-to-end execution witnesses live in
`Dispatch.Ops`). -/
private example :
    let s₀ := thresholdLogN 1 2
    let L := 2 ^ (10 * s₀)
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    let n := 2 ^ L
    Nonempty DispatchPrimOps ∧
    ∀ V, V = 1 ∨ V = 2 ^ w - 1 →
      ∃ (h : ValidRegime U V n (2 ^ (L - s₀)) 1 1 2 1) (st : AddressSpaceStore CorePort)
        (z x : Fin (canonicalSchedule h).paddedUniv),
        (canonicalSchedule h).depth = 2 ∧ Fits w U ∧ ¬Fits w (U + n) ∧
        fullSpaceWords h w ≤ 3 * n + 133 ∧
        LoadDispatchEnvPre w st ∧
        canonPaddedSet h (Dictionary.empty U) =
          (canonicalSchedule h).paddedDom (canonicalSchedule h).initPaddedDict ∧
        (canonPaddedSet h (Dictionary.empty U)).card = (canonicalSchedule h).cap ∧
        z ∈ canonPaddedSet h (Dictionary.empty U) ∧
        x ∉ (canonPaddedSet h (Dictionary.empty U)).erase z ∧
        obsSW h w 2 (⟨fun _ => 1, fun _ => 0⟩ : Data 1) =
          obsSW h w 2 (⟨fun _ => 0, fun _ => 0⟩ : Data 1) := by
  intro s₀ L w U n
  refine ⟨exists_dispatchPrimOps, fun V hVm => ?_⟩
  have h2 : 2 ≤ 2 ^ w := Nat.le_self_pow (Nat.succ_ne_zero (2 * L)) 2
  have hVbd : 1 ≤ V ∧ V < 2 ^ w := by rcases hVm with rfl | rfl <;> omega
  obtain ⟨h, hd2, hU, hnf⟩ := Ops.exists_validRegime_depth_two_overflow hVbd.1
  let st : AddressSpaceStore CorePort := fun
    | .cfg => Cslib.WordRAM.AddressSpace.ofMem w cfgWords (canonicalCfgWord h w)
    | .core => Cslib.WordRAM.AddressSpace.ofMem w 0 (fun _ => 0)
  have hcfg : CfgRep h w (st .cfg) := ⟨le_rfl, fun _ hi => ite_eq_left hi⟩
  have hempty_le : (Dictionary.dom (Dictionary.empty U)).card ≤ n := by
    rw [Dictionary.card_dom_empty]
    exact Nat.zero_le n
  let u₀ : Fin U := ⟨0, by omega⟩
  have hval : Dynamic.valid V n (Dictionary.empty U) (.insert u₀ 0) :=
    ⟨Or.inl (by
      rw [Dictionary.card_dom_empty]
      exact Nat.two_pow_pos L), hVbd.1⟩
  let P := canonicalSchedule h
  let sc := P.cap - (Dictionary.dom (castDict h (Dictionary.empty U))).card
  have hsw : opSwapKeys h (Dictionary.empty U) (.insert u₀ 0) =
      some (P.sentinelKey ⟨sc - 1,
          (Nat.sub_le_sub_right (Nat.sub_le P.cap _) 1).trans_lt
            (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_cap) Nat.one_pos)⟩,
        P.embedReal ⟨0, u₀.isLt.trans_eq (canonicalSchedule_univ h).symm⟩) :=
    ite_eq_right Bool.false_ne_true
  obtain ⟨hz, hx, -⟩ := opSwapKeys_some_spec h hempty_le hval hsw
  exact ⟨h, st, _, _, hd2, hU, hnf, fullSpaceWords_le_three_mul h hU.le hVbd.2.le,
    (loadDispatchEnv_triple hcfg hU hVbd.2).1, canonPaddedSet_empty h,
    card_canonPaddedSet h hempty_le, hz, hx, obsSW_congr_mem h w 2 rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

end
