/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Rebuild
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash.Base
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.Ports
import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro.Structured
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Ring

/-!
# Shared Subtree-Rehash Contracts and Tail Combinator (`SubtreeRehash.Tail`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Defines the shared `coreSig` readiness and frame contracts, the shared
level-`1` postcondition `RehashLvl1Post`, the single-stage deterministic `Store.Realizes.Spec`
runner `runStoreStep`, the `sample`-then-`rebuild` tail combinator (`emitTail`, `runDetThenTail`)
with `K`-universal expected-cost-plus-potential telescoping via `CodeExecDist.seq_potential`, and
the shared level-`1` rebuild continuation `lvl1_tail_cont` (reused across `opMode = 0`
initialization and `opMode ∈ {1, 2, 3}` subtree rehashing).

## Main definitions

* `SubtreeRehash.coreSeedsOf`: primary-bank (`useAlt = 0`) seed assignment extracted from
  `CorePort.core` memory at `base = 0`.
* `SubtreeRehash.CoreRehashReady`, `SubtreeRehash.CoreRehashFrame`: shared `coreSig` machine-state
  entry readiness (including `Fits w (x.addressSpaces .core).frontier`) and per-outcome frame
  (preserving `[coreWords h w, ∞)`, not `[totalSpaceWords h w, coreWords h w)`), with projection
  helpers `CoreRehashReady.wf`, `CoreRehashReady.space_le`, `CoreRehashFrame.toReady`, and
  `CoreRehashFrame.fr_eq`.
* `SubtreeRehash.RehashLvl1Post`: shared `op ∈ {0, 1, 2, 3}` memory-only level-`1` postcondition.
* `SubtreeRehash.SampEmit`, `SubtreeRehash.RebEmit`, `SubtreeRehash.SampSpec`,
  `SubtreeRehash.RebSpec`, `SubtreeRehash.emitTail`, `SubtreeRehash.RebCont`,
  `SubtreeRehash.Lvl1TailPost`: shared `sample`-then-`rebuild` tail emitter (with width-freedom
  lemma `emitTail_nrw`) and continuation contracts.

## Main results

* `SubtreeRehash.CoreRehashReady.wf`, `SubtreeRehash.CoreRehashReady.space_le`,
  `SubtreeRehash.CoreRehashFrame.toReady`, `SubtreeRehash.CoreRehashFrame.fr_eq`: shared readiness
  and frame projection and transport lemmas.
* `SubtreeRehash.CoreRehashFrame.trans`: composes two `CoreRehashFrame`s when the second step's
  scratch registers lie in the first's.
* `SubtreeRehash.emitTail_nrw`, `SubtreeRehash.runStoreStep`, `SubtreeRehash.runDetThenTail`,
  `SubtreeRehash.lvl1_tail_cont`: shared tail width-freedom, `coreSig` execution,
  potential-telescoping, and level-`1` rebuild-continuation lemmas.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

open Cslib.Probability.PMF
  (map_congr_on_support tsum_mul_eq_const_of_support tsum_pure_mul)
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak codeExecPeak_fixed_eq)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Bitstream DfsCoordSpec Layout LeafMinimap RootPool RootStorage
open SubtreeHarvest SubtreePrePass SubtreeRebuild SubtreeSample SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open scoped ENNReal

/-! ## Section 1: Shared Contracts -/

section Contracts

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Primary-bank (`useAlt = 0`) seed assignment extracted from `CorePort.core` memory at
`base = 0`. -/
noncomputable abbrev coreSeedsOf (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : (canonicalSchedule h).SeedAssignment :=
  extractAllSeeds (canonicalSchedule h) 0
    (canonicalTreeLayout h w 0).mm.streamBase (canonicalSchedule h).cap w mem

/-- Shared `coreSig` machine-state readiness for subtree-rehash emitters, including
`Fits w (x.addressSpaces .core).frontier` (not implied by `Data.Bounded`). -/
structure CoreRehashReady {r : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (x : Cslib.WordRAM.AddressSpace.Data CorePort r) : Prop where
  bounded : x.Bounded w
  cfg : CfgRep h w (x.addressSpaces .cfg)
  width_eq : (x.addressSpaces .core).width = w
  frontier_le : coreWords h w ≤ (x.addressSpaces .core).frontier
  frontier_fits : Fits w (x.addressSpaces .core).frontier

/-- Shared per-outcome `coreSig` machine-state frame preserving `Data.Bounded`, `CorePort.cfg`,
`CorePort.core` width and frontier, all registers outside `tmp`, and all `CorePort.core` words at
or above `coreWords h w` (sampling may overwrite `[totalSpaceWords h w, coreWords h w)`). -/
structure CoreRehashFrame {r m : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (tmp : Fin m → Fin r) (x z : Cslib.WordRAM.AddressSpace.Data CorePort r) : Prop where
  bounded : z.Bounded w
  cfg_eq : z.addressSpaces .cfg = x.addressSpaces .cfg
  width_eq : (z.addressSpaces .core).width = w
  frontier_eq : (z.addressSpaces .core).frontier = (x.addressSpaces .core).frontier
  regs_eq : ∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i
  tail_eq : ∀ idx, coreWords h w ≤ idx →
    (z.addressSpaces .core).mem idx = (x.addressSpaces .core).mem idx

/-- Shared memory-only level-`1` postcondition across `op ∈ {0, 1, 2, 3}`, anchoring
`RebuildLvl1State` to `coreSeedsOf h w mem₁`. -/
structure RehashLvl1Post (h : ValidRegime U V n R p_min q_min p_max q_max) (w op len : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem₀ mem₁ : ℕ → ℕ) : Prop where
  modifies : ModifiesStore (rehashLvl1Fp h op u₁)
    (coreView h w 0 mem₀) (coreView h w 0 mem₁)
  ready : SeedsAndDescReady h w 0 (coreSeedsOf h w mem₁) mem₁
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w 0).mm
    (leafX (canonicalSchedule h)) scheme mem₁
  choose_rep : ChooseTabRep (canonicalTreeLayout h w 0).mm (canonicalTreeLayout h w 0).mmRep
    (chooseTabOffOf (canonicalSchedule h)) mem₁
  seed_off : ∀ (j : ℕ) (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    ¬ (canonicalSchedule h).InSubtree 1 u₁ j v →
    (coreSeedsOf h w mem₁).seed j hj v = seeds.seed j hj v
  seed_good : ∀ (j : ℕ) (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)),
    (canonicalSchedule h).InSubtree 1 u₁ j v →
    (canonicalSchedule h).IsGoodNodeSeed j ((coreSeedsOf h w mem₁).seed j hj v)
      ((coreSeedsOf h w mem₁).primSetAt S j hj v)
  c1_add :
    let P := canonicalSchedule h
    (len - P.branchFactor 1 * P.nLow 2) + P.branchFactor 1 * P.nLow 2 = len
  count_eq : readRootCount (canonicalTreeLayout h w 0).fe mem₁ u₁.val =
    len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2
  insCount_eq : readRootInsCount (canonicalTreeLayout h w 0).fe mem₁ u₁.val =
    len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2
  count_oth : ∀ u < (canonicalSchedule h).numNodes 1, u ≠ u₁.val →
    readRootCount (canonicalTreeLayout h w 0).fe mem₁ u =
      readRootCount (canonicalTreeLayout h w 0).fe mem₀ u
  insCount_oth : ∀ u < (canonicalSchedule h).numNodes 1, u ≠ u₁.val →
    readRootInsCount (canonicalTreeLayout h w 0).fe mem₁ u =
      readRootInsCount (canonicalTreeLayout h w 0).fe mem₀ u
  state : RebuildLvl1State h w
    (len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2)
    u₁ scheme (coreSeedsOf h w mem₁) S valOf cnts vals mem₁

end Contracts

/-! ## Section 2: Shared `coreSig` Execution and `sample`-then-`rebuild` Tail -/

/-- Emitter type produced by `exists_sampleSubtreeSeeds_core` for scratch width `nSamp`. -/
abbrev SampEmit (nSamp : ℕ) :=
  ∀ {r : ℕ}, (Fin 4 → Fin r) → (Fin nSamp → Fin r) →
    Cslib.WordRAM.AddressSpace.Code coreSig .exact r

/-- Emitter type produced by `realizes_subtreeRebuild` for scratch width `nReb`. -/
abbrev RebEmit (nReb : ℕ) :=
  ∀ {r : ℕ}, (Fin 7 → Fin r) → (Fin (0 + nReb + 1) → Fin r) →
    Cslib.WordRAM.AddressSpace.Code coreSig .exact r

/-- Specification body of `exists_sampleSubtreeSeeds_core` for `(nSamp, cSamp, emit)`. -/
@[expose] def SampSpec (nSamp cSamp : ℕ) (emit : SampEmit nSamp) : Prop :=
  ∀ {r : ℕ} (src : Fin 4 → Fin r) (tmp : Fin nSamp → Fin r),
    Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
    ¬(emit src tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max : ℕ}
      {h : ValidRegime U V n R p_min q_min p_max q_max}
      (c : SubtreeLoopCtx h) (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
      let P := canonicalSchedule h
      x.Bounded c.w → CfgRep h c.w (x.addressSpaces .cfg) →
      (x.addressSpaces .core).width = c.w →
      coreWords h c.w ≤ (x.addressSpaces .core).frontier →
      x.regs ∘ src = WordEncoding.encode
        (⟨c.lvl0, c.u₀.val, c.len, c.useAlt⟩ : SampleSubtreeArgs) →
      SampleSubtreeCorePre c (x.addressSpaces .core).mem →
      ∃ μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r),
        CodeExecDist c.w (emit src tmp) x (fun t => (x.addressSpaces t).frontier)
          ((41 + cSamp * ∑ j ∈ Finset.Icc c.lvl0 P.depth,
            subtreeCount P c.lvl0 j * subtreeNodeCost P j : ℕ) : ℝ≥0∞) μ ∧
        ((c.lvl0 = 1 → P.nLow 1 ≤ c.len) → ∀ g : P.SeedAssignment,
          (μ.map fun z => c.seeds (z.addressSpaces .core).mem) g =
            subtreeSeedDensity P (canonicalSchedule_concentrationReady h)
              c.S c.lvl0 c.u₀ (c.seeds (x.addressSpaces .core).mem) g) ∧
        ∀ z ∈ μ.support,
          z.Bounded c.w ∧ z.addressSpaces .cfg = x.addressSpaces .cfg ∧
          (z.addressSpaces .core).width = c.w ∧
          (z.addressSpaces .core).frontier = (x.addressSpaces .core).frontier ∧
          (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
          SampleSubtreeMemPost c (x.addressSpaces .core).mem (z.addressSpaces .core).mem

/-- `Store.Realizes.Spec` abbreviation for `subtreeRebuild` with `(nReb, cReb, emit)`. -/
abbrev RebSpec (nReb cReb : ℕ) (emit : RebEmit nReb) : Prop :=
  Store.Realizes.Spec coreSig .exact subtreeRebuild
    WordEncoding.encode WordEncoding.encode RebuildStorePre (fun _ _ => 0) nReb cReb emit

/-- Non-exposed shared `sample`-then-`rebuild` tail code reusing one scratch bank `wk` of width
`max nSamp (nReb + 1)`. -/
def emitTail {nSamp nReb r : ℕ} (emitSamp : SampEmit nSamp) (emitReb : RebEmit nReb)
    (sSrc : Fin 4 → Fin r) (rSrc : Fin 7 → Fin r)
    (wk : Fin (max nSamp (nReb + 1)) → Fin r) :
    Cslib.WordRAM.AddressSpace.Code coreSig .exact r :=
  .seq (emitSamp sSrc (fun j => wk ⟨j.val, j.isLt.trans_le (le_max_left _ _)⟩))
    (emitReb rSrc (fun j => wk ⟨j.val, by omega⟩))

/-- `emitTail` does not read the CPU word width when `wk` is injective and disjoint from both
source-register maps (which may each alias internally). -/
theorem emitTail_nrw {nSamp cSamp nReb cReb r : ℕ}
    {emitSamp : SampEmit nSamp} {emitReb : RebEmit nReb}
    (hSamp : SampSpec nSamp cSamp emitSamp) (hReb : RebSpec nReb cReb emitReb)
    {sSrc : Fin 4 → Fin r} {rSrc : Fin 7 → Fin r} {wk : Fin (max nSamp (nReb + 1)) → Fin r}
    (hwk : Function.Injective wk) (hs : ∀ i j, sSrc i ≠ wk j) (hr : ∀ i j, rSrc i ≠ wk j) :
    ¬(emitTail emitSamp emitReb sSrc rSrc wk).ReadsWidth :=
  let wkR : Fin (0 + nReb + 1) → Fin r := fun j => wk ⟨j.val, by omega⟩
  nrw_seq
    (hSamp sSrc (fun j => wk ⟨j.val, j.isLt.trans_le (le_max_left _ _)⟩)
      (fun _ _ he => Fin.ext (Fin.mk.inj (hwk he))) (fun i _ => hs i _)).1
    (hReb rSrc wkR
      (fun _ _ he => Fin.ext (Fin.mk.inj (hwk he))) (fun i _ => hr i _)).1

section ExecGlue

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Extract `Memory.WellFormed` on `CorePort.core` from `CoreRehashReady`. -/
theorem CoreRehashReady.wf {r w : ℕ} {x : Cslib.WordRAM.AddressSpace.Data CorePort r}
    (hx : CoreRehashReady h w x) :
    Memory.WellFormed w ⟨(x.addressSpaces .core).mem, (x.addressSpaces .core).frontier⟩ :=
  ⟨hx.frontier_fits, fun a =>
    Eq.mp (congrArg (Fits · _) hx.width_eq) ((hx.bounded.2 .core).mem_fits a)⟩

/-- `CoreRehashReady` supplies `0 + totalSpaceWords h w ≤ (x.addressSpaces .core).frontier`. -/
theorem CoreRehashReady.space_le {r w : ℕ} {x : Cslib.WordRAM.AddressSpace.Data CorePort r}
    (hx : CoreRehashReady h w x) :
    0 + totalSpaceWords h w ≤ (x.addressSpaces .core).frontier := by
  have hle := hx.frontier_le
  dsimp only [coreWords] at hle
  omega

/-- Transport `CoreRehashReady` across a `CoreRehashFrame`. -/
theorem CoreRehashFrame.toReady {r m w : ℕ} {tmp : Fin m → Fin r}
    {x z : Cslib.WordRAM.AddressSpace.Data CorePort r}
    (hf : CoreRehashFrame h w tmp x z) (hx : CoreRehashReady h w x) : CoreRehashReady h w z :=
  ⟨hf.bounded, hf.cfg_eq.symm ▸ hx.cfg, hf.width_eq, hx.frontier_le.trans_eq hf.frontier_eq.symm,
    hf.frontier_eq.symm ▸ hx.frontier_fits⟩

/-- `CoreRehashFrame` keeps the frontier of both `CorePort`s unchanged. -/
theorem CoreRehashFrame.fr_eq {r m w : ℕ} {tmp : Fin m → Fin r}
    {x z : Cslib.WordRAM.AddressSpace.Data CorePort r}
    (hf : CoreRehashFrame h w tmp x z) (t : CorePort) :
    (z.addressSpaces t).frontier = (x.addressSpaces t).frontier :=
  match t with
  | .cfg => congrArg Cslib.WordRAM.AddressSpace.frontier hf.cfg_eq
  | .core => hf.frontier_eq

/-- Compose two `CoreRehashFrame`s when the second step's scratch registers lie in the first's. -/
theorem CoreRehashFrame.trans {r m₁ m₂ w : ℕ} {tmp : Fin m₁ → Fin r}
    {sub : Fin m₂ → Fin r} {x y z : Cslib.WordRAM.AddressSpace.Data CorePort r}
    (h₁ : CoreRehashFrame h w tmp x y) (h₂ : CoreRehashFrame h w sub y z)
    (hsub : ∀ j, ∃ k, tmp k = sub j) : CoreRehashFrame h w tmp x z :=
  ⟨h₂.bounded, h₂.cfg_eq.trans h₁.cfg_eq, h₂.width_eq, h₂.frontier_eq.trans h₁.frontier_eq,
    fun i hi => (h₂.regs_eq i fun j he =>
      Exists.elim (hsub j) fun k hk => hi k (hk.trans he)).trans (h₁.regs_eq i hi),
    fun idx hidx => (h₂.tail_eq idx hidx).trans (h₁.tail_eq idx hidx)⟩

private theorem tail_eq_of_bounded {r w : ℕ}
    {x y : Cslib.WordRAM.AddressSpace.Data CorePort r}
    (hx : x.Bounded w) (hy : y.Bounded w)
    (hfr : (y.addressSpaces .core).frontier = (x.addressSpaces .core).frontier)
    (htl : ∀ idx, totalSpaceWords h w ≤ idx → idx < (x.addressSpaces .core).frontier →
      (y.addressSpaces .core).mem idx = (x.addressSpaces .core).mem idx) :
    ∀ idx, coreWords h w ≤ idx →
      (y.addressSpaces .core).mem idx = (x.addressSpaces .core).mem idx :=
  fun idx hidx => by
    have htw : totalSpaceWords h w ≤ coreWords h w := by
      dsimp only [coreWords]
      omega
    by_cases hlt : idx < (x.addressSpaces .core).frontier
    · exact htl idx (htw.trans hidx) hlt
    · exact ((hy.2 .core).zero_above (hfr.trans_le (Nat.le_of_not_lt hlt))).trans
        ((hx.2 .core).zero_above (Nat.le_of_not_lt hlt)).symm

/-- Execute one deterministic `work = 0` `Store.Realizes.Spec` stage on `coreSig` with exact
initial-frontier peaks (via `codeExecPeak_fixed_eq`) and a `CoreRehashFrame`. -/
theorem runStoreStep {k l nS C r w c : ℕ} {δ α : Type}
    {p : δ → Store.Prog coreSig α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → AddressSpaceStore CorePort → Prop}
    {emit : ∀ {r' : ℕ}, (Fin k → Fin r') → (Fin (l + nS + 1) → Fin r') →
      Cslib.WordRAM.AddressSpace.Code coreSig .exact r'}
    {src : Fin k → Fin r} {tmp : Fin (l + nS + 1) → Fin r} {d : δ}
    {x : Cslib.WordRAM.AddressSpace.Data CorePort r}
    {F : StoreFootprint CorePort} {Q : α → AddressSpaceStore CorePort → Prop}
    (hspec : Store.Realizes.Spec coreSig .exact p input output safe (fun _ _ => 0) nS C emit)
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : CoreRehashReady h w x) (hin : x.regs ∘ src = input d)
    (hsafe : safe w d x.addressSpaces) (hst : Store.StoreTriple w x.addressSpaces (p d) c F Q)
    (hcfg : ∀ res s', Q res s' → s' .cfg = x.addressSpaces .cfg)
    (htl : ∀ res s', Q res s' → ∀ idx, totalSpaceWords h w ≤ idx →
      idx < (x.addressSpaces .core).frontier →
      (s' .core).mem idx = (x.addressSpaces .core).mem idx) :
    ∃ (res : α) (y : Cslib.WordRAM.AddressSpace.Data CorePort r),
      CodeExecPeak w (emit src tmp) x
        (fun z pk => z = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier)
        (C * (Store.cost (p d) x.addressSpaces + 1)) ∧
      CoreRehashFrame h w tmp x y ∧
      (∀ i : Fin l, y.regs (tmp (Fin.castAdd (nS + 1) i)) = output res i) ∧
      Store.cost (p d) x.addressSpaces ≤ c ∧ Q res y.addressSpaces := by
  obtain ⟨hv, hcost, hms, hQ⟩ := Store.storeTriple_iff.mp hst
  obtain ⟨y, hex, hys, hout, hregs⟩ := (hspec src tmp htmp hdisj).2 w d x hx.bounded hin hsafe hv
  dsimp only at hex
  rw [Nat.add_zero] at hex
  obtain ⟨y', _, ⟨⟨hy', -⟩, hbd⟩, hfr, hpk, heq⟩ :=
    codeExecPeak_fixed_eq (fun t => by cases t <;> exact ⟨rfl, rfl⟩) (hex.post_bounded hx.bounded)
  subst y'
  rw [← hys] at hms hQ
  exact ⟨_, y, heq.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun t => (congrFun hp t).trans (hpk t)⟩) le_rfl,
    ⟨hbd, hcfg _ _ hQ, (hms.width_eq .core).trans hx.width_eq, hfr .core, hregs,
      tail_eq_of_bounded hx.bounded hbd (hfr .core) (htl _ _ hQ)⟩, hout, hcost, hQ⟩

/-- Per-sample `subtreeRebuild` continuation obligation consumed by `runDetThenTail`. -/
@[expose] def RebCont {r : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (rebA : RebuildArgs) (y : Cslib.WordRAM.AddressSpace.Data CorePort r)
    (Ppost : Cslib.WordRAM.AddressSpace.Data CorePort r →
      Cslib.WordRAM.AddressSpace.Data CorePort r → ℕ → Prop) : Prop :=
  ∃ (cWc : ℕ) (Q : Unit → AddressSpaceStore CorePort → Prop),
    RebuildStorePre w rebA y.addressSpaces ∧
    Store.StoreTriple w y.addressSpaces (subtreeRebuild rebA) cWc (StoreFootprint.only {.core}) Q ∧
    (∀ u s', Q u s' → s' .cfg = y.addressSpaces .cfg) ∧
    (∀ u s', Q u s' → ∀ idx, totalSpaceWords h w ≤ idx → idx < (y.addressSpaces .core).frontier →
      (s' .core).mem idx = (y.addressSpaces .core).mem idx) ∧
    (∀ z : Cslib.WordRAM.AddressSpace.Data CorePort r, CoreRehashReady h w z →
      Store.cost (subtreeRebuild rebA) y.addressSpaces ≤ cWc → Q () z.addressSpaces →
      coreSeedsOf h w (z.addressSpaces .core).mem = coreSeedsOf h w (y.addressSpaces .core).mem ∧
      Ppost y z (Store.cost (subtreeRebuild rebA) y.addressSpaces))

private theorem runTail_step {nSamp nReb cReb r w : ℕ} {emitReb : RebEmit nReb}
    {rSrc : Fin 7 → Fin r} {wk : Fin (max nSamp (nReb + 1)) → Fin r} {rebA : RebuildArgs}
    {x y : Cslib.WordRAM.AddressSpace.Data CorePort r}
    {Ppost : Cslib.WordRAM.AddressSpace.Data CorePort r →
      Cslib.WordRAM.AddressSpace.Data CorePort r → ℕ → Prop}
    (hReb : RebSpec nReb cReb emitReb) (hwk : Function.Injective wk)
    (hrDisj : ∀ i j, rSrc i ≠ wk j) (hx : CoreRehashReady h w x)
    (hfy : CoreRehashFrame h w wk x y) (hrIn : x.regs ∘ rSrc = WordEncoding.encode rebA)
    (hc : RebCont h w rebA y Ppost) :
    let wkR : Fin (0 + nReb + 1) → Fin r := fun j => wk ⟨j.val, by omega⟩
    ∃ z : Cslib.WordRAM.AddressSpace.Data CorePort r,
      CodeExecDist w (emitReb rSrc wkR) y (fun t => (x.addressSpaces t).frontier)
        ((cReb * (Store.cost (subtreeRebuild rebA) y.addressSpaces + 1) : ℕ) : ℝ≥0∞)
        (PMF.pure z) ∧
      CoreRehashFrame h w wk x z ∧
      coreSeedsOf h w (z.addressSpaces .core).mem = coreSeedsOf h w (y.addressSpaces .core).mem ∧
      Ppost y z (Store.cost (subtreeRebuild rebA) y.addressSpaces) := by
  intro wkR
  have hrIn_y : y.regs ∘ rSrc = WordEncoding.encode rebA :=
    Eq.trans (funext fun i => hfy.regs_eq (rSrc i) fun j => (hrDisj i j).symm) hrIn
  obtain ⟨_, _, hsafe, hst, hcf, htl, hok⟩ := hc
  obtain ⟨⟨⟩, z, hpk, hfz, -, hcost, hQ⟩ := runStoreStep (k := 7) (l := 0) (tmp := wkR) hReb
    (fun _ _ he => Fin.ext (Fin.mk.inj (hwk he))) (fun i _ => hrDisj i _)
    (hfy.toReady hx) hrIn_y hsafe hst hcf htl
  have hfz' := hfy.trans hfz (fun j : Fin (0 + nReb + 1) => ⟨⟨j.val, by omega⟩, rfl⟩)
  obtain ⟨hsd, hpp⟩ := hok z (hfz'.toReady hx) hcost hQ
  exact ⟨z, .of_codeExecPeak (hpk.mono (fun _ _ ⟨hz, hp⟩ =>
    ⟨hz, fun t => ((hp t).trans (hfy.fr_eq t)).le⟩) le_rfl), hfz', hsd, hpp⟩

private theorem runTail_pot {r w cReb t₀ tSamp φ₀ b₀ A B K : ℕ}
    {c₁ c₂ : Cslib.WordRAM.AddressSpace.Code coreSig .exact r}
    {x : Cslib.WordRAM.AddressSpace.Data CorePort r} {pk : CorePort → ℕ}
    {μ_s : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r)}
    {step : Cslib.WordRAM.AddressSpace.Data CorePort r →
      Cslib.WordRAM.AddressSpace.Data CorePort r}
    {mc Φ₁ Φ₂ : Cslib.WordRAM.AddressSpace.Data CorePort r → ℕ}
    (hK1 : 1 ≤ K) (hKR : cReb ≤ K)
    (h₀ : t₀ + K * Φ₁ x ≤ K * φ₀ + K * b₀) (hB : b₀ + (tSamp + A + 1) ≤ B)
    (h₁ : CodeExecDist w c₁ x pk (tSamp : ℝ≥0∞) μ_s)
    (h₂ : ∀ y ∈ μ_s.support, CodeExecDist w c₂ y pk
      ((cReb * (mc y + 1) : ℕ) : ℝ≥0∞) ((PMF.pure ∘ step) y))
    (hrel : ∀ y ∈ μ_s.support, Φ₁ y = Φ₁ x ∧ mc y + Φ₂ (step y) ≤ Φ₁ y + A) :
    ((t₀ : ℕ) : ℝ≥0∞) + ((tSamp : ℝ≥0∞) + ∑' y, μ_s y * ((cReb * (mc y + 1) : ℕ) : ℝ≥0∞)) +
        ∑' z, (μ_s.bind (PMF.pure ∘ step)) z * ((K * Φ₂ z : ℕ) : ℝ≥0∞) ≤
      ((K * φ₀ + K * B : ℕ) : ℝ≥0∞) := by
  have hconst : ∀ y ∈ μ_s.support, ((K * Φ₁ y : ℕ) : ℝ≥0∞) = ((K * Φ₁ x : ℕ) : ℝ≥0∞) :=
    fun y hy => by rw [(hrel y hy).1]
  have hp₁ : (tSamp : ℝ≥0∞) + ∑' y, μ_s y * ((K * Φ₁ y : ℕ) : ℝ≥0∞) ≤
      ((K * Φ₁ x + K * tSamp : ℕ) : ℝ≥0∞) := by
    rw [tsum_mul_eq_const_of_support μ_s hconst, ← Nat.cast_add tSamp]
    have ht : tSamp ≤ K * tSamp := Nat.le_mul_of_pos_left tSamp hK1
    exact Nat.cast_le.mpr (by omega)
  have hp₂ : ∀ y ∈ μ_s.support,
      ((cReb * (mc y + 1) : ℕ) : ℝ≥0∞) +
          ∑' z, (PMF.pure ∘ step) y z * ((K * Φ₂ z : ℕ) : ℝ≥0∞) ≤
        ((K * Φ₁ y : ℕ) : ℝ≥0∞) + ((K * (A + 1) : ℕ) : ℝ≥0∞) := fun y hy => by
    dsimp only [Function.comp_apply]
    rw [tsum_pure_mul, ← Nat.cast_add (cReb * (mc y + 1)), ← Nat.cast_add (K * Φ₁ y)]
    refine Nat.cast_le.mpr ?_
    calc cReb * (mc y + 1) + K * Φ₂ (step y)
        ≤ K * (mc y + 1) + K * Φ₂ (step y) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hKR) _
      _ = K * (mc y + Φ₂ (step y) + 1) := by ring
      _ ≤ K * (Φ₁ y + A + 1) := Nat.mul_le_mul_left K (Nat.add_le_add_right (hrel y hy).2 1)
      _ = K * Φ₁ y + K * (A + 1) := by ring
  have hseq := (CodeExecDist.seq_potential
    (Φ₁ := fun y => ((K * Φ₁ y : ℕ) : ℝ≥0∞))
    (Φ₂ := fun z => ((K * Φ₂ z : ℕ) : ℝ≥0∞)) h₁ h₂ hp₁ hp₂).2
  rw [add_assoc (t₀ : ℝ≥0∞)]
  refine (add_le_add le_rfl hseq).trans ?_
  rw [← Nat.cast_add (K * Φ₁ x + K * tSamp), ← Nat.cast_add t₀]
  have hmul : K * (b₀ + (tSamp + A + 1)) ≤ K * B := Nat.mul_le_mul_left K hB
  have hring : K * (b₀ + (tSamp + A + 1)) = K * b₀ + K * tSamp + K * (A + 1) := by ring
  exact Nat.cast_le.mpr (by omega)

/-- Compose a deterministic `t₀`-step `coreSig` prefix `c₀` with `emitTail`, returning one
`K`-independent expected-time bound `T`, the guarded `subtreeSeedPMF` law, the combined
`CoreRehashFrame` (plus register preservation outside `wk` from `x`), and `K`-universal
expected-potential telescoping across any potential pair `(Φ₁, Φ₂)` invariant under sampling. -/
theorem runDetThenTail {nSamp cSamp nReb cReb r m t₀ : ℕ}
    {emitSamp : SampEmit nSamp} {emitReb : RebEmit nReb}
    {c₀ : Cslib.WordRAM.AddressSpace.Code coreSig .exact r}
    {tmp : Fin m → Fin r} {sSrc : Fin 4 → Fin r} {rSrc : Fin 7 → Fin r}
    {wk : Fin (max nSamp (nReb + 1)) → Fin r}
    (hSamp : SampSpec nSamp cSamp emitSamp) (hReb : RebSpec nReb cReb emitReb)
    (hwk : Function.Injective wk) (hsDisj : ∀ i j, sSrc i ≠ wk j) (hrDisj : ∀ i j, rSrc i ≠ wk j)
    (hsub : ∀ j, ∃ k, tmp k = wk j)
    (c : SubtreeLoopCtx h) (rebA : RebuildArgs)
    (x₀ x : Cslib.WordRAM.AddressSpace.Data CorePort r)
    (seeds₀ : (canonicalSchedule h).SeedAssignment) (halt : c.useAlt = 0)
    (hx₀ : CoreRehashReady h c.w x₀)
    (hdist₀ : CodeExecDist c.w c₀ x₀ (fun t => (x₀.addressSpaces t).frontier)
      ((t₀ : ℕ) : ℝ≥0∞) (PMF.pure x))
    (hf₀ : CoreRehashFrame h c.w tmp x₀ x)
    (hseeds₀ : coreSeedsOf h c.w (x.addressSpaces .core).mem = seeds₀)
    (hsIn : x.regs ∘ sSrc = WordEncoding.encode
      (⟨c.lvl0, c.u₀.val, c.len, c.useAlt⟩ : SampleSubtreeArgs))
    (hrIn : x.regs ∘ rSrc = WordEncoding.encode rebA)
    (hpre : SampleSubtreeCorePre c (x.addressSpaces .core).mem)
    {Ppost : Cslib.WordRAM.AddressSpace.Data CorePort r →
      Cslib.WordRAM.AddressSpace.Data CorePort r → ℕ → Prop}
    (hcont : ∀ y : Cslib.WordRAM.AddressSpace.Data CorePort r, CoreRehashReady h c.w y →
      SampleSubtreeMemPost c (x.addressSpaces .core).mem (y.addressSpaces .core).mem →
      RebCont h c.w rebA y Ppost) :
    let P := canonicalSchedule h
    let tSamp := 41 + cSamp * ∑ j ∈ Finset.Icc c.lvl0 P.depth,
      subtreeCount P c.lvl0 j * subtreeNodeCost P j
    ∃ (μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r)) (T : ℝ≥0∞),
      CodeExecDist c.w (.seq c₀ (emitTail emitSamp emitReb sSrc rSrc wk)) x₀
        (fun t => (x₀.addressSpaces t).frontier) T μ ∧
      ((c.lvl0 = 1 → P.nLow 1 ≤ c.len) →
        μ.map (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
          subtreeSeedPMF P (canonicalSchedule_concentrationReady h) c.S c.lvl0 c.u₀ seeds₀) ∧
      (∀ z ∈ μ.support, CoreRehashFrame h c.w tmp x₀ z ∧
        (∀ i, (∀ j, wk j ≠ i) → z.regs i = x.regs i) ∧ ∃ y mc, Ppost y z mc) ∧
      (∀ (Φ₁ Φ₂ : Cslib.WordRAM.AddressSpace.Data CorePort r → ℕ) (φ₀ b₀ A B K : ℕ),
        1 ≤ K → cReb ≤ K → t₀ + K * Φ₁ x ≤ K * φ₀ + K * b₀ → b₀ + (tSamp + A + 1) ≤ B →
        (∀ y z mc, Ppost y z mc → Φ₁ y = Φ₁ x ∧ mc + Φ₂ z ≤ Φ₁ y + A) →
        T + ∑' z, μ z * ((K * Φ₂ z : ℕ) : ℝ≥0∞) ≤ ((K * φ₀ + K * B : ℕ) : ℝ≥0∞)) := by
  intro P tSamp
  have hx := hf₀.toReady hx₀
  have hcs (mem : ℕ → ℕ) : c.seeds mem = coreSeedsOf h c.w mem := by
    dsimp only [SubtreeLoopCtx.seeds, coreSeedsOf]
    rw [hpre.base_eq, halt]
  let wkS : Fin nSamp → Fin r := fun j => wk ⟨j.val, j.isLt.trans_le (le_max_left _ _)⟩
  let wkR : Fin (0 + nReb + 1) → Fin r := fun j => wk ⟨j.val, by omega⟩
  obtain ⟨μ_s, hdist_s, hlaw_s, hsup_s⟩ := (hSamp sSrc wkS
    (fun _ _ he => Fin.ext (Fin.mk.inj (hwk he))) (fun i _ => hsDisj i _)).2
    c x hx.bounded hx.cfg hx.width_eq hx.frontier_le hsIn hpre
  let mc (y : Cslib.WordRAM.AddressSpace.Data CorePort r) : ℕ :=
    Store.cost (subtreeRebuild rebA) y.addressSpaces
  let Ok (y z : Cslib.WordRAM.AddressSpace.Data CorePort r) : Prop :=
    CodeExecDist c.w (emitReb rSrc wkR) y (fun t => (x.addressSpaces t).frontier)
      ((cReb * (mc y + 1) : ℕ) : ℝ≥0∞) (PMF.pure z) ∧
    CoreRehashFrame h c.w wk x z ∧
    coreSeedsOf h c.w (z.addressSpaces .core).mem = coreSeedsOf h c.w (y.addressSpaces .core).mem ∧
    Ppost y z (mc y)
  have hstep_ex : ∀ y ∈ μ_s.support, ∃ z, Ok y z := fun y hy => by
    obtain ⟨hbd, hcfg, hw, hfr, hregs, hmp⟩ := hsup_s y hy
    have hfy : CoreRehashFrame h c.w wk x y :=
      ⟨hbd, hcfg, hw, hfr, fun i hi => hregs i fun _ => hi _, hmp.tail_eq⟩
    exact runTail_step hReb hwk hrDisj hx hfy hrIn (hcont y (hfy.toReady hx) hmp)
  classical
  let step := fun y => if hy : y ∈ μ_s.support then Classical.choose (hstep_ex y hy) else y
  have hstep (y) (hy : y ∈ μ_s.support) : Ok y (step y) := by
    dsimp only [step]
    rw [dite_eq_left hy]
    exact Classical.choose_spec (hstep_ex y hy)
  have h2 : ∀ y ∈ μ_s.support, CodeExecDist c.w (emitReb rSrc wkR) y
      (fun t => (x.addressSpaces t).frontier)
      ((cReb * (mc y + 1) : ℕ) : ℝ≥0∞) ((PMF.pure ∘ step) y) := fun y hy => (hstep y hy).1
  refine ⟨μ_s.bind (PMF.pure ∘ step), _,
    hdist₀.seq_pure ((hdist_s.seq h2).mono_peak fun t => (hf₀.fr_eq t).le),
    fun hG => ?_, fun z hz => ?_, fun Φ₁ Φ₂ φ₀ b₀ A B K hK1 hKR h0 hB hrel => ?_⟩
  · have hmap : (μ_s.bind (PMF.pure ∘ step)).map
        (fun z => coreSeedsOf h c.w (z.addressSpaces .core).mem) =
        μ_s.map (fun y => c.seeds (y.addressSpaces .core).mem) := by
      rw [PMF.bind_pure_comp, PMF.map_comp]
      refine map_congr_on_support μ_s _ _ fun y hy => ?_
      obtain ⟨-, -, hsd, -⟩ := hstep y hy
      exact hsd.trans (hcs _).symm
    ext g
    rw [hmap, hlaw_s hG g, hcs, hseeds₀, subtreeSeedPMF_apply]
  · obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff ..).mp hz
    have hzeq : z = step y := (PMF.mem_support_pure_iff _ _).mp hzy
    subst hzeq
    obtain ⟨-, hft, -, hpp⟩ := hstep y hy
    exact ⟨hf₀.trans hft hsub, hft.regs_eq, y, mc y, hpp⟩
  · refine runTail_pot (mc := mc) (Φ₁ := Φ₁) (Φ₂ := Φ₂) (A := A)
      hK1 hKR h0 hB hdist_s h2 fun y hy => ?_
    obtain ⟨-, -, -, hpp⟩ := hstep y hy
    exact hrel y (step y) (mc y) hpp

/-! ## Section 3: Shared Level-`1` Rebuild Continuation -/

/-- Preserve `SeedsAndDescReady` across `rebuildFp` using `rebuildFp_port_empty` on `.clmul`,
`.tabs`, and `.seeds`. -/
private theorem rebuild_ready_after {w ℓ₀ u₁ op : ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {g : (canonicalSchedule h).SeedAssignment}
    {m m' : ℕ → ℕ} (hU : U ≤ 2 ^ w) (hfit : ∀ a, Fits w (m a)) (hfit' : ∀ a, Fits w (m' a))
    (hmod : ModifiesStore (rebuildFp h ℓ₀ u₀ u₁ op) (coreView h w 0 m) (coreView h w 0 m'))
    (hr : SeedsAndDescReady h w 0 g m) : SeedsAndDescReady h w 0 g m' :=
  rebuild_ready_of_mod (s := ⟨m, 0⟩) (s' := ⟨m', 0⟩) h hU
    ⟨Nat.two_pow_pos w, hfit⟩ ⟨Nat.two_pow_pos w, hfit'⟩ hmod (Set.notMem_empty _)
    (fun i hm => Set.notMem_empty i (Eq.mp (congrArg (i ∈ ·)
      (rebuildFp_port_empty h u₀ (rg := .clmul) (by decide))) hm))
    (fun i hm => Set.notMem_empty i (Eq.mp (congrArg (i ∈ ·)
      (rebuildFp_port_empty h u₀ (rg := .tabs) (by decide))) hm))
    (fun i hm => Set.notMem_empty i (Eq.mp (congrArg (i ∈ ·)
      (rebuildFp_port_empty h u₀ (rg := .seeds) (by decide))) hm)) hr

/-- Per-outcome level-`1` postcondition and cost/potential relations produced by `lvl1_tail_cont`
across `op ∈ {0, 1, 2, 3}`. -/
structure Lvl1TailPost (h : ValidRegime U V n R p_min q_min p_max q_max) (w op len : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem₀ mem₂ memY memZ : ℕ → ℕ) (mc : ℕ) : Prop where
  post : RehashLvl1Post h w op len scheme seeds S u₁ valOf cnts vals mem₀ memZ
  wc : mc ≤ rebuildLvl1Cost (canonicalSchedule h) len op
  pool_eq : rootPoolPot (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts memY =
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts mem₂
  pool_am : mc + 100 * rootPoolPot (rootPoolEnv (canonicalTreeLayout h w 0).fe)
      (Function.update cnts u₁.val (len - (canonicalSchedule h).branchFactor 1 *
        (canonicalSchedule h).nLow 2)) memZ ≤
    100 * rootPoolPot (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts memY +
      rebuildLvl1PoolAmortCost (canonicalSchedule h) len op
  forest_eq : rootForestPot (canonicalTreeLayout h w 0).fe memY =
    rootForestPot (canonicalTreeLayout h w 0).fe mem₂
  forest_am : (∀ u < 2 * (canonicalSchedule h).numNodes 1,
      cnts u = rootCountsOf (canonicalTreeLayout h w 0).fe mem₂ u) →
    mc + rootForestPot (canonicalTreeLayout h w 0).fe memZ ≤
      rootForestPot (canonicalTreeLayout h w 0).fe memY +
        rebuildLvl1ForestAmortCost (canonicalSchedule h) len op

/-- Build the `RebCont` for a level-`1` `subtreeRebuild` (`op ∈ {0, 1, 2, 3}`), chaining
`rehashLvl1Fp` framing, static tables, `SeedsAndDescReady`, and sibling root headers from `mem₀`
through post-prefix `mem₂` and post-sample `y` to the post-rebuild state. -/
theorem lvl1_tail_cont {r w len fresh op : ℕ}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₂ : ℕ → ℕ}
    {y : Cslib.WordRAM.AddressSpace.Data CorePort r}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv} {oldCode : Fin len → ℕ}
    (hU : U ≤ 2 ^ w) (hV : Fits w V) (hop : op ≤ 3)
    (hy : CoreRehashReady h w y)
    (hmod₀ : ModifiesStore (rehashLvl1Fp h op u₁) (coreView h w 0 mem₀) (coreView h w 0 mem₂))
    (hmm₀ : MinimapTablesRep (canonicalTreeLayout h w 0).mm
      (leafX (canonicalSchedule h)) scheme mem₀)
    (hch₀ : ChooseTabRep (canonicalTreeLayout h w 0).mm (canonicalTreeLayout h w 0).mmRep
      (chooseTabOffOf (canonicalSchedule h)) mem₀)
    (hpool₂ : SharedRootPoolRep h w cnts vals
      (coreView h w 0 mem₂ .rootPoolDir) ((rootPoolValSpan h).get (coreView h w 0 mem₂)))
    (hhi : (seeds.activeAt S 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card ≤
      (canonicalSchedule h).nHigh 1)
    (hrc₂ : (op = 0 ∨ op = 1) →
      readRootCount (canonicalTreeLayout h w 0).fe mem₂ u₁.val = cnts u₁.val)
    (hcnt_e : let c1 := len - (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2
      (op = 0 → cnts u₁.val = 0) ∧ (op = 1 → cnts u₁.val + 1 = c1) ∧
      (op = 2 → cnts u₁.val = c1 + 1) ∧ (op = 3 → cnts u₁.val = c1))
    (hcap : (op = 0 ∨ op = 1) →
      (∑ u ∈ Finset.range (2 * (canonicalSchedule h).numNodes 1), cnts u) +
        rebuildStage1Add (canonicalSchedule h) 1 len op ≤ (canonicalSchedule h).rootValPoolCap)
    (hrdy_y : SeedsAndDescReady h w 0 (coreSeedsOf h w (y.addressSpaces .core).mem)
      (y.addressSpaces .core).mem)
    (hbf : SubtreeBitFrame h w 0 1 u₁ 0 mem₂ (y.addressSpaces .core).mem)
    (hoff : ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree 1 u₁ j v →
      (coreSeedsOf h w (y.addressSpaces .core).mem).seed j hj v = seeds.seed j hj v)
    (hgood : ∀ j (hj : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (canonicalSchedule h).InSubtree 1 u₁ j v →
      (canonicalSchedule h).IsGoodNodeSeed j
        ((coreSeedsOf h w (y.addressSpaces .core).mem).seed j hj v)
        ((coreSeedsOf h w (y.addressSpaces .core).mem).primSetAt S j hj v))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = (coreSeedsOf h w (y.addressSpaces .core).mem).activeAt S 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁)
    (hxk_mono : Monotone fun k =>
      ((coreSeedsOf h w (y.addressSpaces .core).mem).nodeAt (canonicalSchedule h).depth le_rfl
        (xk k)).val)
    (hbuf : ∀ k : Fin len,
      let P := canonicalSchedule h
      let g := coreSeedsOf h w (y.addressSpaces .core).mem
      let t := readItemTuple (canonicalItemBuf h w 0) (y.addressSpaces .core).mem k.val
      t.f0 = (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)).val ∧
      t.f2 = (g.quotAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)).val ∧
      t.f3 = (g.nodeAt P.depth le_rfl (xk k)).val ∧
      t.f4 = oldCode k ∧ t.f5 = (valOf (xk k)).val >>> valLowBitsOf h)
    (hzero : op = 0 → ∀ k : Fin len, (valOf (xk k)).val % 2 ^ valLowBitsOf h = 0)
    (hold : op ≠ 0 →
      fresh < 2 ^ valLowBitsOf h ∧ Function.Injective oldCode ∧
      ∀ k : Fin len,
        (oldCode k = 0 ∨ CanonicalActiveCode (canonicalSchedule h)
          ((canonicalSchedule h).idBits 1 / 4) 1 (cnts u₁.val) 0 (oldCode k)) ∧
        (if oldCode k = 0 then fresh
          else readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
            (decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 1 u₁.val u₁.val)
              (y.addressSpaces .core).mem (oldCode k))
            (valLowBitsOf h) w (y.addressSpaces .core).mem) =
          (valOf (xk k)).val % 2 ^ valLowBitsOf h) :
    RebCont h w ⟨1, u₁.val, u₁.val, len, 0, fresh, op⟩ y
      (fun y' z mc => Lvl1TailPost h w op len scheme seeds S u₁ valOf cnts vals mem₀ mem₂
        (y'.addressSpaces .core).mem (z.addressSpaces .core).mem mc) := by
  have hmod_s := subtreeBitFrame_to_coreModifies le_rfl hbf
  have hmod_y := hmod₀.trans (hmod_s.mono (sampleFp_subset_rehashLvl1Fp op u₁) Set.Subset.rfl)
  obtain ⟨hrc_s, hhdr_s, hpp_s, hrf_s⟩ :=
    rootMeta_and_pot_of_coreModifies hU hmod_s rfl rfl
  obtain ⟨hload, hrinj⟩ := subtreeLoadReady_of_seed_good
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ (fun _ => hhi)
    (fun _ h1 hi => absurd (h1.trans_lt hi) (Nat.lt_irrefl 1)) hoff hgood
  have hctx : RebuildLvl1Ctx h w scheme (coreSeedsOf h w (y.addressSpaces .core).mem) S u₁
      ⟨1, u₁.val, u₁.val, len, 0, fresh, op⟩ xk oldCode valOf cnts vals y.addressSpaces :=
    ⟨hU, hV, hy.cfg, hy.width_eq, (Nat.zero_add _).symm.trans_le hy.space_le, hy.wf,
      rfl, rfl, rfl, hop, hrdy_y,
      rebuild_mm_of_mod h hmod_y (fun _ => Set.notMem_empty _) hmm₀,
      rebuild_choose_of_mod h hU hmod_y (fun _ => Set.notMem_empty _) hch₀,
      hload, hrinj le_rfl, hxk_inj, hxk_img, hxk_mono, hbuf,
      sharedRootPoolRep_of_coreModifies hmod_s (Set.notMem_empty _) (Set.notMem_empty _)
        (fun _ => Set.notMem_empty _) (Set.disjoint_left.mpr fun _ _ => Set.notMem_empty _) hpool₂,
      hcnt_e, fun h01 => ⟨(hhdr_s u₁.val u₁.isLt).1.trans (hrc₂ h01), hcap h01⟩, hzero, hold⟩
  obtain ⟨hsafe, hst⟩ := subtreeRebuild_lvl1_storeTriple hctx
  refine ⟨_, _, hsafe, hst, fun _ _ hp => hp.cfg_eq, fun _ _ hp => hp.tail_eq,
    fun z hz hwc hp => ?_⟩
  have hsd_z := rebuild_ready_after hU hy.wf.mem_fits hz.wf.mem_fits hp.modifies hrdy_y
  have hhdr₀ (u : ℕ) (hu : u < (canonicalSchedule h).numNodes 1) (hne : u ≠ u₁.val) :
      readRootCount (canonicalTreeLayout h w 0).fe mem₂ u =
        readRootCount (canonicalTreeLayout h w 0).fe mem₀ u ∧
      readRootInsCount (canonicalTreeLayout h w 0).fe mem₂ u =
        readRootInsCount (canonicalTreeLayout h w 0).fe mem₀ u :=
    rebuild_rootHdr_of_mod h hU hmod₀ hu fun _ hi hiF =>
      let ⟨f, hf, hbf⟩ := Set.mem_ofPred_eq.mp hiF
      Set.disjoint_left.mp (rootSpanWith_disjoint h (Or.inl rfl) hu u₁.isLt (f₁ := .hdr) (f₂ := f)
        (fun he => hne (congrArg Prod.fst he)) hf.symm) hi hbf
  have hg_eq : coreSeedsOf h w (z.addressSpaces .core).mem =
      coreSeedsOf h w (y.addressSpaces .core).mem := hsd_z.seeds_eq
  have hmod_z := hmod_y.trans
    (hp.modifies.mono (rebuildFp_subset_rehashLvl1Fp op u₁) Set.Subset.rfl)
  refine ⟨hg_eq, ⟨⟨hmod_z, ⟨hsd_z.clmulRep, hsd_z.descRep, rfl⟩,
    rebuild_mm_of_mod h hmod_z (fun _ => Set.notMem_empty _) hmm₀,
    rebuild_choose_of_mod h hU hmod_z (fun _ => Set.notMem_empty _) hch₀,
    fun j hj v hn => by
      rw [hg_eq]
      exact hoff j hj v hn,
    fun j hj v hin => by
      rw [hg_eq]
      exact hgood j hj v hin,
    hp.c1_add, hp.count_eq, hp.insCount_eq,
    fun u hu hne => (hp.count_oth u hu hne).trans ((hhdr_s u hu).1.trans (hhdr₀ u hu hne).1),
    fun u hu hne => (hp.insCount_oth u hu hne).trans ((hhdr_s u hu).2.trans (hhdr₀ u hu hne).2),
    by
      rw [hg_eq]
      exact hp.state⟩, hwc, hpp_s cnts, hp.pool_amort, hrf_s, fun hce => ?_⟩⟩
  have hfa := hp.forest_amort fun u hu => (hce u hu).trans (congrFun hrc_s u).symm
  exact (Nat.le_add_right _ _).trans hfa

end ExecGlue

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

end
