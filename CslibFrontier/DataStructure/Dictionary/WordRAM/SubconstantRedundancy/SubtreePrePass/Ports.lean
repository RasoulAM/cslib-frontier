/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Exec
import CslibFrontier.Tactic.RealizeStore

/-!
# Seven-Word Multi-Port Subtree Pre-Pass (`SubtreePrePass.Ports`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Replaces the `77`-word `PrePassInput` of `subtreePrePassGenProg` with
the `7`-word `PrePassArgs` by loading slots `0..92` of read-only `CorePort.cfg` via
`Layout.loadCfgSlice` (`93` store reads, using `62` of the `95` `canonicalCfgWord` slots plus `0`
for `scratchBase`, `c 0 + 1 = U`, `c 1 + 1 = V`, and `c 37 = 0 + scratchWords = clmulBase`) and
running `subtreePrePassGenProg` on `CorePort.core` at `base = 0` via `Store.onPort`.

## Main definitions

* `SubtreePrePass.queryEnvOfCfg`: reducible assembly of the `60`-word `Ops.QueryEnv` from a
  configuration-word table exposing slots `0..79`.
* `SubtreePrePass.subtreePrePass`: non-exposed two-port `Store.Prog coreSig PrePassOut` loading
  `cfg[0..92]` and invoking `subtreePrePassGenProg` on `CorePort.core`.
* `SubtreePrePass.PrePassStorePre`: non-exposed safety domain for `subtreePrePass`, discharged by
  `subtreePrePass_lvl1_storeTriple` and `subtreePrePass_ge2_storeTriple`.

## Main results

* `queryEnvOfCfg_eq`: `queryEnvOfCfg (canonicalCfgWord h w)` equals
  `queryEnvOf (canonicalTreeLayout h w 0)`.
* `realizes_subtreePrePass`: uniform `Store.Realizes coreSig .exact` (`work = 0`) certificate for
  `subtreePrePass`.
* `subtreePrePass_lvl1_storeTriple`: level-`1` `Store.StoreTriple` (`93 + prePassLvl1Cost`,
  arbitrary `cnts`, preserving `.cfg` and `[totalSpaceWords h w, (s .core).frontier)`).
* `subtreePrePass_ge2_storeTriple`: level-`ℓ₀ ≥ 2` `Store.StoreTriple` (`93 + prePassGe2Cost`),
  exposing both the exact `Store.cost = 93 + memoryCost ...` identity and the `s_pre`-free
  amortized `Store.cost` bound via `prePassCounts` read from `(s' .core).mem`.

## Implementation notes

* Both `StoreTriple`s require strict `Fits w U` (to materialize `c 0 + 1 = U` in word `0` of
  `PrePassEnv`) and strict `V < 2 ^ w` (from the context, including `V = 1`), without requiring
  `Fits w (U + n)`.
* Closes with (1) an unconditional `private example` at `L = thresholdLogN 1 2`, `w = 2 * L + 1`,
  `U = 2 ^ w - 1` (`U + n ≥ 2 ^ w`), and `V ∈ {1, 2 ^ w - 1}` checking `CfgRep`,
  `loadCfgSlice_triple 93 0`, `mkPrePassInput` equality, and `realizes_subtreePrePass`; and (2) a
  conditional `private example` (not a closed non-vacuity witness) invoking both `StoreTriple`s.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (packOffset)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Layout LeafSpillover Ops RootStorage

private def loadPrePassCfg (_ : Unit) : Store.Prog coreSig (Fin 93 → ℕ) :=
  loadCfgSlice 93 0

private theorem loadPrePassCfg_res (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientResult s (loadPrePassCfg ()) =
      fun i : Fin 93 => (s .cfg).mem (0 + i.val) :=
  (loadCfgSlice_run 93 0 s).1

private theorem loadPrePassCfg_state (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientState s (loadPrePassCfg ()) = s :=
  let ⟨_, hs, _, _⟩ := loadCfgSlice_run 93 0 s
  hs

private theorem realizes_loadPrePassCfg :
    Store.Realizes coreSig .exact loadPrePassCfg WordEncoding.encode
      (Function.Embedding.refl (Fin 93 → ℕ)) (fun w _ _ => Fits w 92) (fun _ _ => 0) :=
  realizes_loadCfgSlice 92 0

/-- Assemble the `60`-word `Ops.QueryEnv` from a configuration-word table `c` exposing slots
`0..79` (`53` distinct slots, with `c 0 + 1 = U`, `c 1 + 1 = V`, `0` for `scratchBase`, and `c 37`
for `clmulBase`). -/
abbrev queryEnvOfCfg (c : ℕ → ℕ) : QueryEnv :=
  ⟨c 0 + 1, c 64,
    ⟨⟨c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14, c 15⟩,
      ⟨⟨⟨⟨c 2, c 3, c 42, c 24, c 43, c 44, c 45, c 46, c 47⟩,
          c 16, c 48, c 71, c 57, c 58, c 74, c 55, c 17, c 75, c 72, c 73, c 79, c 23⟩,
        ⟨c 2, c 1 + 1, c 53, c 54, c 25⟩,
        ⟨c 3, c 2, c 18, c 19, c 22, c 11⟩⟩,
      ⟨c 37, 0, c 38, c 39, c 40, c 56, c 59, c 60, c 61, c 62, c 63⟩⟩⟩⟩

private abbrev mkPrePassInput (c : Fin 93 → ℕ) (a : PrePassArgs) : PrePassInput :=
  ⟨⟨⟨c 0 + 1, c 64,
      ⟨⟨c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14, c 15⟩,
        ⟨⟨⟨⟨c 2, c 3, c 42, c 24, c 43, c 44, c 45, c 46, c 47⟩,
            c 16, c 48, c 71, c 57, c 58, c 74, c 55, c 17, c 75, c 72, c 73, c 79, c 23⟩,
          ⟨c 2, c 1 + 1, c 53, c 54, c 25⟩,
          ⟨c 3, c 2, c 18, c 19, c 22, c 11⟩⟩,
        ⟨c 37, 0, c 38, c 39, c 40, c 56, c 59, c 60, c 61, c 62, c 63⟩⟩⟩⟩,
    ⟨c 48, c 49, c 50, c 51, c 52⟩, c 20, c 21, c 31, c 80, c 92⟩, a⟩

/-- Two-port unified subtree pre-pass: load slots `0..92` from read-only `CorePort.cfg`, then run
`subtreePrePassGenProg` on `CorePort.core` (`base = 0`) via `Store.onPort`. -/
def subtreePrePass (a : PrePassArgs) : Store.Prog coreSig PrePassOut := do
  let c ← loadPrePassCfg ()
  Store.onPort .core rfl (subtreePrePassGenProg (mkPrePassInput c a))

private def PrePassStorePreBody (w : ℕ) (a : PrePassArgs)
    (s : AddressSpaceStore CorePort) : Prop :=
  let c : Fin 93 → ℕ := fun i => (s .cfg).mem (0 + i.val)
  let inp := mkPrePassInput c a
  Fits w 92 ∧ Fits w (c 0 + 1) ∧ Fits w (c 1 + 1) ∧
    (s .core).width = w ∧ Fits w (s .core).frontier ∧
    PrePassPre w inp ⟨(s .core).mem, (s .core).frontier⟩ ∧
    ((Memory.spec 0).clientState ⟨(s .core).mem, (s .core).frontier⟩
      (subtreePrePassGenProg inp)).frontier ≤ (s .core).frontier

/-- Non-exposed safety domain for `subtreePrePass`, discharged by `subtreePrePass_lvl1_storeTriple`
and `subtreePrePass_ge2_storeTriple`. -/
def PrePassStorePre (w : ℕ) (a : PrePassArgs) (s : AddressSpaceStore CorePort) : Prop :=
  PrePassStorePreBody w a s

/-- Uniform parameter-free `Store.Realizes coreSig .exact` (`work = 0`) certificate for
`subtreePrePass`. -/
theorem realizes_subtreePrePass :
    Store.Realizes coreSig .exact subtreePrePass WordEncoding.encode WordEncoding.encode
      PrePassStorePre (fun _ _ => 0) := by
  realize [realizes_loadPrePassCfg, realizesBounded_subtreePrePass]
  all_goals
    obtain ⟨-, hc0, hc1, hw, hff, hpre, hfr⟩ := h
    simp only [loadPrePassCfg_res, loadPrePassCfg_state]
    first | exact hw | exact hff | exact hpre | exact hfr | exact hc0 | exact hc1

section Specs
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Evaluating `queryEnvOfCfg` on `canonicalCfgWord h w` recovers
`queryEnvOf (canonicalTreeLayout h w 0)`. -/
theorem queryEnvOfCfg_eq (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    queryEnvOfCfg (canonicalCfgWord h w) = queryEnvOf (canonicalTreeLayout h w 0) := by
  let tl := canonicalTreeLayout h w 0
  have hU1 : 1 ≤ U := Nat.one_le_of_lt (h.two_le_n.trans
    ((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ))
  have hUeq : U - 1 + 1 = tl.dl.univ :=
    (Nat.sub_add_cancel hU1).trans (canonicalSchedule_univ h).symm
  have hVeq : V - 1 + 1 = tl.sp.valBound :=
    (Nat.sub_add_cancel h.val_pos).trans (canonicalSchedule_valBound h).symm
  have hcleq : tl.wl.scratchWords = tl.dfs.sc.clmulBase := (Nat.zero_add _).symm
  have hsp : (⟨tl.fe.w, V - 1 + 1, tl.sp.muLo, tl.sp.muHi, tl.sp.memBits⟩ : LeafSpillParams) =
      tl.sp := by
    rw [hVeq]
    rfl
  have hdx : (⟨tl.wl.scratchWords, 0, tl.dfs.sc.bTri, tl.dfs.sc.dtChars, tl.dfs.sc.dtRep,
      tl.dfs.idBits3, tl.dfs.dfsScratchOff, tl.dfs.dfsTabOff, tl.dfs.tagBits, tl.dfs.dfsEntryBits,
      tl.dfs.leafChooseUn⟩ : DfsExtra) = dfsExtraOf tl := by
    rw [hcleq]
    rfl
  change (⟨U - 1 + 1, tl.dl.branchBits0, ⟨tl.fe, ⟨⟨tl.leafStageEnv,
      ⟨tl.fe.w, V - 1 + 1, tl.sp.muLo, tl.sp.muHi, tl.sp.memBits⟩, innerParamsOf tl⟩,
      ⟨tl.wl.scratchWords, 0, tl.dfs.sc.bTri, tl.dfs.sc.dtChars, tl.dfs.sc.dtRep,
        tl.dfs.idBits3, tl.dfs.dfsScratchOff, tl.dfs.dfsTabOff, tl.dfs.tagBits,
        tl.dfs.dfsEntryBits, tl.dfs.leafChooseUn⟩⟩⟩⟩ : QueryEnv) = queryEnvOf tl
  rw [hUeq, hsp, hdx]
  rfl

private theorem mkPrePassInput_eq (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w : ℕ} {b : Cslib.WordRAM.AddressSpace} (hcfg : CfgRep h w b) (a : PrePassArgs) :
    mkPrePassInput (fun i : Fin 93 => b.mem (0 + i.val)) a =
      ⟨PrePassEnv.ofLayout (canonicalTreeLayout h w 0) (chooseTabOffOf (canonicalSchedule h)),
        a⟩ := by
  let tl := canonicalTreeLayout h w 0
  have hceq : (fun i : Fin 93 => b.mem (0 + i.val)) =
      fun i : Fin 93 => canonicalCfgWord h w (0 + i.val) :=
    funext fun i => hcfg.2 (0 + i.val) (show 0 + i.val < 95 by omega)
  rw [hceq]
  exact congrArg (fun qe => (⟨⟨qe, tl.mmRep, tl.wl.workRootOverflowSlotsOff, tl.wl.workMaxItems,
    tl.wl.workSubtreeItemsOff, tl.wl.workPathOff, chooseTabOffOf (canonicalSchedule h)⟩,
    a⟩ : PrePassInput)) (queryEnvOfCfg_eq h w)

private theorem subtreePrePass_storeTriple_of {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w c : ℕ} {a : PrePassArgs} {s : AddressSpaceStore CorePort}
    {Q : PrePassOut → Memory.State → Prop}
    (hcfg : CfgRep h w (s .cfg)) (hw : (s .core).width = w) (hU : Fits w U) (hV : V < 2 ^ w)
    (hwf : Memory.WellFormed w ⟨(s .core).mem, (s .core).frontier⟩) :
    let inp : PrePassInput :=
      ⟨PrePassEnv.ofLayout (canonicalTreeLayout h w 0) (chooseTabOffOf (canonicalSchedule h)), a⟩
    PrePassPre w inp ⟨(s .core).mem, (s .core).frontier⟩ →
    Memory.FramedTriple w ⟨(s .core).mem, (s .core).frontier⟩ (subtreePrePassGenProg inp) c
      (SubtreeSample.subtreeStepModSet h w 0) Q →
    (∀ out t, Q out t → t.frontier = (s .core).frontier) →
    PrePassStorePre w a s ∧
    Store.cost (subtreePrePass a) s =
      93 + memoryCost (subtreePrePassGenProg inp) ⟨(s .core).mem, (s .core).frontier⟩ ∧
    Store.StoreTriple w s (subtreePrePass a) (93 + c) (StoreFootprint.only {.core}) fun out s' =>
      s' .cfg = s .cfg ∧
      (∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
        (s' .core).mem idx = (s .core).mem idx) ∧
      Q out ⟨(s' .core).mem, (s' .core).frontier⟩ := by
  intro inp hpre hft hQfr
  have hU1 : 1 ≤ U := Nat.one_le_of_lt (h.two_le_n.trans
    ((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ))
  have hinp : mkPrePassInput (fun i : Fin 93 => (s .cfg).mem (0 + i.val)) a = inp :=
    mkPrePassInput_eq h hcfg a
  obtain ⟨hf95, hld⟩ := loadCfgSlice_of_cfgRep h (Nat.le_of_lt hU) hV.le 93 0 (by decide) hcfg
  have hf92 : Fits w 92 := (by decide : 92 ≤ cfgWords).trans_lt hf95
  have hc0 : Fits w ((s .cfg).mem (0 + (0 : Fin 93).val) + 1) :=
    ((congrArg (· + 1) (hcfg.2 0 (by decide))).trans (Nat.sub_add_cancel hU1)).le.trans_lt hU
  have hc1 : Fits w ((s .cfg).mem (0 + (1 : Fin 93).val) + 1) :=
    ((congrArg (· + 1) (hcfg.2 1 (by decide))).trans (Nat.sub_add_cancel h.val_pos)).le.trans_lt hV
  obtain ⟨hfr0, hce_m, hof⟩ := onPort_core_step h hw hwf
    (fun _ => subtreeStepModSet_lt_totalSpaceWords h) hft hQfr
  let q : (Fin 93 → ℕ) → Store.Prog coreSig PrePassOut := fun cv =>
    Store.onPort (σ := coreSig) CorePort.core rfl (subtreePrePassGenProg (mkPrePassInput cv a))
  have hce : Store.cost (subtreePrePass a) s =
      93 + memoryCost (subtreePrePassGenProg inp) ⟨(s .core).mem, (s .core).frontier⟩ := by
    obtain ⟨hr_l, hs_l, hc_l, _⟩ := loadCfgSlice_run 93 0 s
    change Store.cost ((loadCfgSlice 93 0).bind q) s = _
    rw [Store.cost_bind, hc_l, hr_l, hs_l]
    dsimp only [q]
    rw [hinp, hce_m]
  refine ⟨⟨hf92, hc0, hc1, hw,
      hwf.frontier_fits, by rwa [← hinp] at hpre, by rwa [← hinp] at hfr0⟩, hce, ?_⟩
  rw [← hinp] at hof
  obtain ⟨hv, hcost, hms, hcfg', -, -, htail, hpost⟩ := Store.storeTriple_iff.mp hof
  rw [show subtreePrePass a = loadCfgSlice 93 0 >>= q from rfl]
  refine Store.StoreTriple.bind (σ := coreSig) (F := StoreFootprint.only {CorePort.core})
    (F₂ := StoreFootprint.only {CorePort.core}) (q := q) hld ?_
    (fun _ _ hm => by simp only [StoreFootprint.only, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false] at hm)
    Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl le_rfl
  rintro cv s' ⟨rfl, rfl⟩
  exact Store.storeTriple_iff.mpr ⟨hv, hcost, hms, hcfg', htail, hpost⟩

/-- Level-`1` `Store.StoreTriple` for `subtreePrePass` at `base = 0` (arbitrary `cnts`, no root-pool
push, preserving `CorePort.cfg` and `[totalSpaceWords h w, (s .core).frontier)`). -/
theorem subtreePrePass_lvl1_storeTriple {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w tc delValExp : ℕ}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {cnts row : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {seeds : (canonicalSchedule h).SeedAssignment} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {S_dom S_new : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {a : PrePassArgs} {s : AddressSpaceStore CorePort}
    (hcfg : CfgRep h w (s .cfg)) (hw : (s .core).width = w) (hU : Fits w U)
    (ctx : PrePassLvl1Ctx h w 0 tc delValExp scheme st cnts row vals seeds u₁ S_dom S_new sl
      valOf valNew a ⟨(s .core).mem, (s .core).frontier⟩) :
    PrePassStorePre w a s ∧
    Store.StoreTriple w s (subtreePrePass a)
      (93 + prePassLvl1Cost (canonicalSchedule h) a.opMode tc)
      (StoreFootprint.only {.core}) fun out s' =>
        s' .cfg = s .cfg ∧
        (∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
          (s' .core).mem idx = (s .core).mem idx) ∧
        PrePassLvl1Post h w 0 tc delValExp cnts vals seeds u₁ S_new valNew a
          ⟨(s .core).mem, (s .core).frontier⟩ out ⟨(s' .core).mem, (s' .core).frontier⟩ := by
  obtain ⟨hpre, hft⟩ := subtreePrePass_lvl1_spec ctx
  obtain ⟨hsp, _, hst⟩ := subtreePrePass_storeTriple_of hcfg hw hU ctx.v_lt ctx.wf hpre hft
    fun _ _ hp => hp.frontier_eq
  exact ⟨hsp, hst⟩

/-- Level-`ℓ₀ ≥ 2` `Store.StoreTriple` for `subtreePrePass` at `base = 0`, preserving
`CorePort.cfg` and `[totalSpaceWords h w, (s .core).frontier)`, and exposing both the exact
`Store.cost = 93 + memoryCost ...` identity and the `s_pre`-free amortized `Store.cost` bound via
`prePassCounts` read from `(s' .core).mem`. -/
theorem subtreePrePass_ge2_storeTriple {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w padCard ℓ₀ : ℕ} {h2₀ : 2 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {d : (canonicalSchedule h).PaddedDict}
    {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {S_pre S_new : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {valNew : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {a : PrePassArgs} {s : AddressSpaceStore CorePort}
    (hcfg : CfgRep h w (s .cfg)) (hw : (s .core).width = w) (hU : Fits w U)
    (ctx : PrePassGe2Ctx h w 0 padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew a
      ⟨(s .core).mem, (s .core).frontier⟩) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    let inp : PrePassInput := ⟨PrePassEnv.ofLayout tl (chooseTabOffOf P), a⟩
    PrePassStorePre w a s ∧
    Store.cost (subtreePrePass a) s =
      93 + memoryCost (subtreePrePassGenProg inp) ⟨(s .core).mem, (s .core).frontier⟩ ∧
    Store.StoreTriple w s (subtreePrePass a)
      (93 + prePassGe2Cost P ℓ₀ a.opMode (36 * P.rootSlabSize + 852) (46 * P.rootSlabSize + 46))
      (StoreFootprint.only {.core}) fun out s' =>
        s' .cfg = s .cfg ∧
        (∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
          (s' .core).mem idx = (s .core).mem idx) ∧
        Store.cost (subtreePrePass a) s +
          prePassForestPot tl.fe (prePassCounts tl.fe a.opMode u₁.val (s' .core).mem)
            (s' .core).mem ≤
          rootForestPot tl.fe (s .core).mem + (93 + prePassGe2Cost P ℓ₀ a.opMode 1044 200) ∧
        PrePassGe2Post h w 0 padCard ℓ₀ h2₀ hℓ₀ scheme st d storeLvl u₀ S_pre S_new valNew a
          ⟨(s .core).mem, (s .core).frontier⟩ out ⟨(s' .core).mem, (s' .core).frontier⟩ := by
  intro P tl u₁ inp
  obtain ⟨hpre, hft⟩ := subtreePrePass_ge2_spec ctx
  obtain ⟨hsp, hce, hst⟩ := subtreePrePass_storeTriple_of hcfg hw hU ctx.v_lt ctx.wf hpre hft
    fun _ _ hp => hp.frontier_eq
  obtain ⟨hv, hcost, hms, hcfg', htail, hpost⟩ := Store.storeTriple_iff.mp hst
  refine ⟨hsp, hce, Store.storeTriple_iff.mpr ⟨hv, hcost, hms, hcfg', htail, ?_, hpost⟩⟩
  have ham := hpost.amortized
  dsimp only [P, tl, u₁] at ham hce ⊢
  omega

end Specs

private example :
    let L := thresholdLogN 1 2
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    let n := 2 ^ L
    Fits w U ∧ 2 ^ w ≤ U + n ∧
    Store.Realizes coreSig .exact subtreePrePass WordEncoding.encode WordEncoding.encode
      PrePassStorePre (fun _ _ => 0) ∧
    ∀ V, V = 1 ∨ V = 2 ^ w - 1 → ∃ (h : ValidRegime U V n n 1 1 2 1)
      (s : AddressSpaceStore CorePort),
      CfgRep h w (s .cfg) ∧
      Store.StoreTriple w s (loadCfgSlice 93 0) 93 (StoreFootprint.only ∅)
        (fun c s' => c = (fun i : Fin 93 => (s .cfg).mem (0 + i.val)) ∧ s' = s) ∧
      ∀ a, mkPrePassInput (fun i : Fin 93 => (s .cfg).mem (0 + i.val)) a =
        ⟨PrePassEnv.ofLayout (canonicalTreeLayout h w 0) (chooseTabOffOf (canonicalSchedule h)),
          a⟩ := by
  intro L w U n
  have h4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 2
  have hw_pos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hn_pos : 1 ≤ n := Nat.two_pow_pos L
  have hU_lo : n ^ (1 + 1) ≤ U ^ 1 := by
    rw [pow_one, show n ^ (1 + 1) = 2 ^ (2 * L) from (Nat.pow_mul' 2 2 L).symm]
    have hlt : 2 ^ (2 * L) < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
    omega
  have hU_up : U ^ 1 ≤ n ^ (1 + 2) := by
    rw [pow_one, show n ^ (1 + 2) = 2 ^ (L * 3) from (Nat.pow_mul 2 L 3).symm]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  refine ⟨Nat.sub_lt hw_pos Nat.zero_lt_one, by omega, realizes_subtreePrePass, fun V hVm => ?_⟩
  have hVbd : 1 ≤ V ∧ V < 2 ^ w := by
    have h2 : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
    rcases hVm with rfl | rfl <;> omega
  have hreg : ValidRegime U V n n 1 1 2 1 := by
    refine ⟨le_rfl, le_rfl, le_rfl, hVbd.1, (thresholdN_eq 1 2).le, hU_lo, hU_up, hn_pos,
      le_rfl, ?_⟩
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans_eq
      (congrArg (n ^ 10 * ·) (Nat.log_pow Nat.one_lt_two L).symm)
  let s : AddressSpaceStore CorePort := fun
    | .cfg => Cslib.WordRAM.AddressSpace.ofMem w cfgWords (canonicalCfgWord hreg w)
    | .core => Cslib.WordRAM.AddressSpace.ofMem w 0 (fun _ => 0)
  have hcfg : CfgRep hreg w (s .cfg) := ⟨le_rfl, fun _ hi => ite_eq_left hi⟩
  exact ⟨hreg, s, hcfg, loadCfgSlice_triple (w := w) 93 0 s (by decide : 0 + 93 ≤ cfgWords)
      fun i hi =>
        (hcfg.2 (0 + i) (show 0 + i < 95 by omega)).le.trans_lt
          (canonicalCfgWord_fits hreg (Nat.sub_le _ _) hVbd.2.le (0 + i)),
    mkPrePassInput_eq hreg hcfg⟩

/-- Conditional `StoreTriple` witness (not a closed non-vacuity witness: contexts are assumed). -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      let w := 2 * L + 1
      let P := canonicalSchedule h
      Fits w (2 ^ (2 * L)) ∧
      (∀ (s : AddressSpaceStore CorePort), CfgRep h w (s .cfg) → (s .core).width = w →
        (∀ (tc dv : ℕ) scheme st cnts row vals seeds u₁ S_dom S_new sl valOf valNew a,
          PrePassLvl1Ctx h w 0 tc dv scheme st cnts row vals seeds u₁ S_dom S_new sl valOf valNew
            a ⟨(s .core).mem, (s .core).frontier⟩ → PrePassStorePre w a s) ∧
        (∀ (pc : ℕ) scheme st d sl u₀ S_pre S_new valNew a,
          PrePassGe2Ctx h w 0 pc 2 le_rfl P.two_le_depth scheme st d sl u₀ S_pre S_new valNew a
            ⟨(s .core).mem, (s .core).frontier⟩ → PrePassStorePre w a s)) := by
  obtain ⟨L, h, _⟩ := Ops.exists_validRegime_three_le_depth
  have hU : Fits (2 * L + 1) (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  exact ⟨L, h, hU, fun _ hcfg hw =>
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctx => (subtreePrePass_lvl1_storeTriple hcfg hw hU ctx).1,
      fun _ _ _ _ _ _ _ _ _ _ ctx => (subtreePrePass_ge2_storeTriple hcfg hw hU ctx).1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
