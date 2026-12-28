/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash.Tail
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import Mathlib.Tactic.Ring

/-!
# Level-`1` Subtree Initialization (`SubtreeRehash.Init`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Re-exports `SubtreeRehash.Tail` (and transitively `SubtreeRehash.Base`)
and defines the `2`-word `opMode = 0` argument record, entry context `InitRootSubtreeCtx`, and
parameter-free, width-free (`¬ReadsWidth`) level-`1` initialization emitter
`exists_initRootSubtree_core` (`opMode = 0`, skipping the pre-pass and Pass 2) atop `emitTail`,
`runDetThenTail`, and `lvl1_tail_cont`.

## Main definitions

* `SubtreeRehash.InitRootSubtreeArgs`, `SubtreeRehash.encInitRootSubtreeArgs`: `2`-word runtime
  argument record `(rootU1, len)` and its faithful register encoding.
* `SubtreeRehash.InitRootSubtreeCtx`: level-`1` `opMode = 0` memory-only entry context.

## Main results

* `SubtreeRehash.exists_initRootSubtree_core`: parameter-free, width-free `coreSig` emitter for
  level-`1` `opMode = 0` subtree initialization under weak `U ≤ 2 ^ w` and strict `Fits w V`
  (source registers in `src` may alias), with amortized expected bound
  `K * (cTot * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1)` for every `K ≥ cPot`.

## Implementation notes

* **Configuration slots**: `exists_initRootSubtree_core` consumes `57` of the `95`
  `canonicalCfgWord` slots (omitting slot `0`, so weak `U ≤ 2 ^ w` suffices; `loadCfgSlice 92 1`
  physically reads the `92` slots `1..92`, and sampling reads `20` slots).
* **Witness (`§3`)**: a `private example` at `L = thresholdLogN 1 2` (without unfolding
  `thresholdLogN`) checks closed `ValidRegime` at weak `U = 2 ^ (2 * L)`, `w = 2 * L`, `V = 2`
  with `Fits w 2`, `Fits w (coreWords h w)`, `CfgRep`, `rehashLvl1Fp_subset_rootSubtreeWriteFp`,
  and `CoreFlatRegs.mkContiguous` + `compilePhysToFlat_not_readsWidth` on
  `exists_initRootSubtree_core`, paired with a conditional `InitRootSubtreeCtx` clause (not a
  closed inhabitant of `InitRootSubtreeCtx`) tying the compiled code to `RehashLvl1Post`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_mapPort readsWidth_op)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open TreeSchedule.SeedAssignment (activeAt_congr_ancestors)
open Bitstream DfsCoordSpec Layout LeafMinimap LeafSort RootPool RootStorage
open SubtreeHarvest SubtreePrePass SubtreeRebuild SubtreeSample SubtreeSpace
open scoped ENNReal

/-! ## Section 1: `opMode = 0` Arguments and Entry Context -/

/-- Two-word runtime argument record for `exists_initRootSubtree_core` (`ℓ₀ = 1`, `opMode = 0`). -/
structure InitRootSubtreeArgs where
  /-- Level-`1` root node index `u₁ < P.numNodes 1`. -/
  rootU1 : ℕ
  /-- Number of staged level-`1` primitive item records in `canonicalItemBuf`. -/
  len : ℕ
  deriving DecidableEq

/-- Faithful `2`-word register encoding of `InitRootSubtreeArgs`. -/
word_enc_structure encInitRootSubtreeArgs : InitRootSubtreeArgs where
  rootU1 : wordWords, len : wordWords

instance : WordEncoding InitRootSubtreeArgs := ⟨2, encInitRootSubtreeArgs⟩

section Contracts

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Memory-only entry context for `exists_initRootSubtree_core` (`ℓ₀ = 1`, `opMode = 0`, weak
`U ≤ 2 ^ w`, strict `Fits w V`, arbitrary `cnts` on `[0, 2 * P.numNodes 1)`). Because Pass 2 is
skipped at `opMode = 0`, each staged tuple's `f4` slot is unconstrained, and `zero_low` requires
the low `valLowBitsOf h` bits of each staged value to be `0`. -/
structure InitRootSubtreeCtx (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (a : InitRootSubtreeArgs)
    (origKey : Fin a.len → Fin (canonicalSchedule h).paddedUniv)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  u_le : U ≤ 2 ^ w
  v_lt : Fits w V
  root_eq : a.rootU1 = u₁.val
  len_bounds :
    (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤ a.len ∧
      a.len ≤ (canonicalSchedule h).nHigh 1
  ready : SeedsAndDescReady h w 0 seeds mem
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w 0).mm
    (leafX (canonicalSchedule h)) scheme mem
  choose_rep : ChooseTabRep (canonicalTreeLayout h w 0).mm (canonicalTreeLayout h w 0).mmRep
    (chooseTabOffOf (canonicalSchedule h)) mem
  pool_rep : SharedRootPoolRep h w cnts vals
    (coreView h w 0 mem .rootPoolDir) ((rootPoolValSpan h).get (coreView h w 0 mem))
  cnt_zero : cnts u₁.val = 0
  root_count_zero : readRootCount (canonicalTreeLayout h w 0).fe mem u₁.val = 0
  pool_cap :
    let P := canonicalSchedule h
    (∑ u ∈ Finset.range (2 * P.numNodes 1), cnts u) +
      (a.len - P.branchFactor 1 * P.nLow 2) ≤ P.rootValPoolCap
  origKey_inj : Function.Injective origKey
  origKey_img : Finset.univ.image origKey =
    seeds.activeAt S 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
  tup_eq : ∀ k : Fin a.len,
    let t := readItemTuple (canonicalItemBuf h w 0) mem k.val
    PrimTupAt seeds (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) t (origKey k)
      (t.f4, (valOf (origKey k)).val >>> valLowBitsOf h)
  zero_low : ∀ k : Fin a.len, (valOf (origKey k)).val % 2 ^ valLowBitsOf h = 0

end Contracts

/-! ## Section 2: Level-`1` Initialization Emitter (`opMode = 0`) -/

private def initSampSrc {nTail r : ℕ} (src : Fin 2 → Fin r)
    (tmp : Fin (2 + nTail) → Fin r) (i : Fin 4) : Fin r :=
  match i.val with
  | 0 => tmp ⟨1, by omega⟩
  | 1 => src 0
  | 2 => src 1
  | _ + 3 => tmp ⟨0, by omega⟩

private def initRebSrc {nTail r : ℕ} (src : Fin 2 → Fin r)
    (tmp : Fin (2 + nTail) → Fin r) (i : Fin 7) : Fin r :=
  match i.val with
  | 0 => tmp ⟨1, by omega⟩
  | 1 => src 0
  | 2 => src 0
  | 3 => src 1
  | _ + 4 => tmp ⟨0, by omega⟩

private def initPrologue {nTail r : ℕ} (tmp : Fin (2 + nTail) → Fin r) :
    Cslib.WordRAM.AddressSpace.Code coreSig .exact r :=
  .seq (.op (.const (tmp ⟨0, by omega⟩) 0)) (.op (.const (tmp ⟨1, by omega⟩) 1))

private theorem init_tail_disj {nTail r : ℕ} {src : Fin 2 → Fin r}
    {tmp : Fin (2 + nTail) → Fin r} (htmp : Function.Injective tmp)
    (hdisj : ∀ i j, src i ≠ tmp j) :
    let wk : Fin nTail → Fin r := fun j => tmp ⟨2 + j.val, by omega⟩
    Function.Injective wk ∧ (∀ i j, initSampSrc src tmp i ≠ wk j) ∧
      (∀ i j, initRebSrc src tmp i ≠ wk j) := by
  have htne {p q : Fin (2 + nTail)} (hne : p.val ≠ q.val) : tmp p ≠ tmp q :=
    fun he => hne (congrArg Fin.val (htmp he))
  refine ⟨slice_inj (off := 2) (k := nTail) htmp le_rfl,
    fun i j => ?_, fun i j => ?_⟩
  · rcases i with ⟨_ | _ | _ | _, _⟩ <;> dsimp only [initSampSrc]
    · exact htne (show 1 ≠ 2 + j.val by omega)
    · exact hdisj 0 _
    · exact hdisj 1 _
    · exact htne (show 0 ≠ 2 + j.val by omega)
  · rcases i with ⟨_ | _ | _ | _ | _, _⟩ <;> dsimp only [initRebSrc]
    · exact htne (show 1 ≠ 2 + j.val by omega)
    · exact hdisj 0 _
    · exact hdisj 0 _
    · exact hdisj 1 _
    · exact htne (show 0 ≠ 2 + j.val by omega)

section InitHelpers

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem runInitPrologue {nTail r w : ℕ} {src : Fin 2 → Fin r}
    {tmp : Fin (2 + nTail) → Fin r} {a : InitRootSubtreeArgs}
    {x : Cslib.WordRAM.AddressSpace.Data CorePort r}
    (htmp : Function.Injective tmp) (hdisj : ∀ i j, src i ≠ tmp j)
    (hx : CoreRehashReady h w x) (hf1 : Fits w 1)
    (hin : x.regs ∘ src = WordEncoding.encode a) :
    ∃ x₂ : Cslib.WordRAM.AddressSpace.Data CorePort r,
      CodeExecDist w (initPrologue tmp) x (fun t => (x.addressSpaces t).frontier)
        ((2 : ℕ) : ℝ≥0∞) (PMF.pure x₂) ∧
      CoreRehashFrame h w tmp x x₂ ∧ x₂.addressSpaces = x.addressSpaces ∧
      x₂.regs ∘ initSampSrc src tmp =
        WordEncoding.encode (⟨1, a.rootU1, a.len, 0⟩ : SampleSubtreeArgs) ∧
      x₂.regs ∘ initRebSrc src tmp =
        WordEncoding.encode (⟨1, a.rootU1, a.rootU1, a.len, 0, 0, 0⟩ : RebuildArgs) := by
  let i0 : Fin (2 + nTail) := ⟨0, by omega⟩
  let i1 : Fin (2 + nTail) := ⟨1, by omega⟩
  have h01 : tmp i0 ≠ tmp i1 := fun he => Nat.zero_ne_one (congrArg Fin.val (htmp he))
  let x₂ := (x.set (tmp i0) 0).set (tmp i1) 1
  have hpk := (CodeExecPeak.const (σ := coreSig) (B := .exact) (x := x) (d := tmp i0)
    (fits_zero w)).seq_eq_same (fun _ => le_rfl) (CodeExecPeak.const (d := tmp i1) hf1)
  have hkeep (i : Fin r) (hi : ∀ j, tmp j ≠ i) : x₂.regs i = x.regs i :=
    Eq.trans (Function.update_of_ne (hi i1).symm 1 _) (Function.update_of_ne (hi i0).symm 0 x.regs)
  have ht0 : x₂.regs (tmp i0) = 0 :=
    Eq.trans (Function.update_of_ne h01 1 _) (Function.update_self (tmp i0) 0 x.regs)
  have ht1 : x₂.regs (tmp i1) = 1 := Function.update_self _ _ _
  have hs0 : x₂.regs (src 0) = a.rootU1 :=
    (hkeep (src 0) fun j => (hdisj 0 j).symm).trans
      ((congrFun hin 0).trans (encInitRootSubtreeArgs_coord_0 a))
  have hs1 : x₂.regs (src 1) = a.len :=
    (hkeep (src 1) fun j => (hdisj 1 j).symm).trans
      ((congrFun hin 1).trans (encInitRootSubtreeArgs_coord_1 a))
  refine ⟨x₂, .of_codeExecPeak (hpk.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun t => (hp t).le⟩) le_rfl),
    ⟨(hx.bounded.set (fits_zero w)).set hf1, rfl, hx.width_eq, rfl, hkeep, fun _ _ => rfl⟩, rfl,
    ?_, ?_⟩
  · let sa : SampleSubtreeArgs := ⟨1, a.rootU1, a.len, 0⟩
    change x₂.regs ∘ initSampSrc src tmp = encSampleSubtreeArgs sa
    exact funext fun i : Fin 4 => match i with
      | ⟨0, _⟩ => ht1.trans (encSampleSubtreeArgs_coord_0 sa).symm
      | ⟨1, _⟩ => hs0.trans (encSampleSubtreeArgs_coord_1 sa).symm
      | ⟨2, _⟩ => hs1.trans (encSampleSubtreeArgs_coord_2 sa).symm
      | ⟨3, _⟩ => ht0.trans (encSampleSubtreeArgs_coord_3 sa).symm
      | ⟨m + 4, hi⟩ => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 4 m))
  · let ra : RebuildArgs := ⟨1, a.rootU1, a.rootU1, a.len, 0, 0, 0⟩
    change x₂.regs ∘ initRebSrc src tmp = encRebuildArgs ra
    exact funext fun i : Fin 7 => match i with
      | ⟨0, _⟩ => ht1.trans (encRebuildArgs_coord_0 ra).symm
      | ⟨1, _⟩ => hs0.trans (encRebuildArgs_coord_1 ra).symm
      | ⟨2, _⟩ => hs0.trans (encRebuildArgs_coord_2 ra).symm
      | ⟨3, _⟩ => hs1.trans (encRebuildArgs_coord_3 ra).symm
      | ⟨4, _⟩ => ht0.trans (encRebuildArgs_coord_4 ra).symm
      | ⟨5, _⟩ => ht0.trans (encRebuildArgs_coord_5 ra).symm
      | ⟨6, _⟩ => ht0.trans (encRebuildArgs_coord_6 ra).symm
      | ⟨m + 7, hi⟩ => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 7 m))

private abbrev initLoopCtx (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (S : Finset (Fin (canonicalSchedule h).paddedUniv)) (a : InitRootSubtreeArgs)
    (origKey : Fin a.len → Fin (canonicalSchedule h).paddedUniv)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (mem : ℕ → ℕ) : SubtreeLoopCtx h :=
  { w := w, base := 0, lvl0 := 1, len := a.len, useAlt := 0, u₀ := u₁, S := S
    origKey := origKey
    origTags := fun k => ((readItemTuple (canonicalItemBuf h w 0) mem k.val).f4,
      (valOf (origKey k)).val >>> valLowBitsOf h)
    modSet := Set.univ }

private theorem init_sample_and_cont {r w : ℕ}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {a : InitRootSubtreeArgs}
    {origKey : Fin a.len → Fin (canonicalSchedule h).paddedUniv}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ}
    (ctx : InitRootSubtreeCtx h w scheme seeds S u₁ a origKey valOf cnts vals m₀) :
    let c := initLoopCtx h w u₁ S a origKey valOf m₀
    SampleSubtreeCorePre c m₀ ∧
    ∀ y : Cslib.WordRAM.AddressSpace.Data CorePort r, CoreRehashReady h w y →
      SampleSubtreeMemPost c m₀ (y.addressSpaces .core).mem →
      RebCont h w ⟨1, u₁.val, u₁.val, a.len, 0, 0, 0⟩ y
        (fun y' z mc => Lvl1TailPost h w 0 a.len scheme seeds S u₁ valOf cnts vals m₀ m₀
          (y'.addressSpaces .core).mem (z.addressSpaces .core).mem mc) := by
  intro c
  have h1d : 1 ≤ (canonicalSchedule h).depth := Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
  refine ⟨⟨rfl, ctx.u_le, Nat.le_of_lt ctx.v_lt, le_rfl, h1d, fun _ => ctx.len_bounds,
    ctx.origKey_inj, ctx.ready.clmulRep, ctx.ready.descRep, Set.subset_univ _,
    fun _ h1 hi => absurd (h1.trans_lt hi) (Nat.lt_irrefl 1), ?_, fun k => ?_⟩,
    fun y hy hmp => ?_⟩
  · dsimp only [SubtreeLoopCtx.seeds, c, initLoopCtx]
    rw [ctx.ready.seeds_eq]
    exact ctx.origKey_img
  · dsimp only [SubtreeLoopCtx.seeds, c, initLoopCtx, Equiv.refl_apply]
    rw [ctx.ready.seeds_eq]
    exact ctx.tup_eq k
  · have hhi : (seeds.activeAt S 1 h1d u₁).card ≤ (canonicalSchedule h).nHigh 1 := by
      rw [← ctx.origKey_img, Finset.card_image_of_injective _ ctx.origKey_inj, Finset.card_fin]
      exact ctx.len_bounds.2
    obtain ⟨σ, hmo, hbf⟩ := hmp.buf
    have hoff := fun j hj v hn => (hmp.seed_off j hj v hn).trans
      (congrArg (fun sa => sa.seed j hj v) ctx.ready.seeds_eq)
    refine lvl1_tail_cont (xk := origKey ∘ (σ : Fin a.len → Fin a.len))
      (oldCode := fun k => (readItemTuple (canonicalItemBuf h w 0) m₀ (σ k).val).f4)
      ctx.u_le ctx.v_lt (by decide) hy
      (ModifiesStore.refl _ _)
      ctx.mm_rep ctx.choose_rep ctx.pool_rep hhi
      (fun _ => ctx.root_count_zero.trans ctx.cnt_zero.symm)
      ⟨fun _ => ctx.cnt_zero, fun h1 => by omega, fun h2 => by omega, fun h3 => by omega⟩
      (fun _ => by
        simp only [rebuildStage1Add, ↓reduceIte]
        exact ctx.pool_cap)
      ⟨hmp.clmul, hmp.desc, rfl⟩ hmp.bit_frame hoff hmp.seed_good
      (ctx.origKey_inj.comp σ.injective) ?_ hmo
      (fun k => let ht := hbf k
        ⟨ht.f0_eq, ht.f2_eq, ht.f3_eq, congrArg Prod.fst ht.tags_eq,
          congrArg Prod.snd ht.tags_eq⟩)
      (fun _ k => ctx.zero_low (σ k)) (fun h0 => (h0 rfl).elim)
    rw [Finset.image_comp, Finset.image_univ_equiv σ, ctx.origKey_img]
    exact (activeAt_congr_ancestors (s₁ := coreSeedsOf h w (y.addressSpaces .core).mem)
      (s₂ := seeds) S h1d u₁
      fun i hi => hoff i (hi.le.trans h1d) _ fun ⟨h0i, _⟩ => Nat.not_le_of_lt hi h0i).symm

private theorem init_cost_le {cSamp A : ℕ}
    (hA : A ≤ 8335 * (maxLevelStepCost q_min p_max + 1) * (canonicalSchedule h).depth *
      (canonicalSchedule h).nFloor 1) :
    let P := canonicalSchedule h
    2 + ((41 + cSamp * ∑ j ∈ Finset.Icc 1 P.depth,
        subtreeCount P 1 j * subtreeNodeCost P j) + A + 1) ≤
      (8379 + 3 * cSamp) * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1 := by
  intro P
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let unit := (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1
  have hu1 : 1 ≤ unit := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) h1d) (P.nFloor_pos 1 h1d)
  have hcs : cSamp * (∑ j ∈ Finset.Icc 1 P.depth, subtreeCount P 1 j * subtreeNodeCost P j) ≤
      3 * cSamp * unit :=
    (Nat.mul_le_mul_left cSamp (sampleSubtreeCost_le h le_rfl)).trans_eq (by
      dsimp only [unit]
      ring)
  have hA' : A ≤ 8335 * unit := hA.trans_eq (by
    dsimp only [unit]
    ring)
  have hrhs : (8379 + 3 * cSamp) * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1 =
      8379 * unit + 3 * cSamp * unit := by
    dsimp only [unit]
    ring
  omega

end InitHelpers

/-- Parameter-free, width-free (`¬ReadsWidth`) two-port `coreSig` emitter for level-`1`
initialization (`opMode = 0`), skipping the pre-pass and Pass 2. Consumes `57` of the `95`
`canonicalCfgWord` slots (omitting slot `0`, so weak `U ≤ 2 ^ w` suffices; `loadCfgSlice 92 1`
physically reads `92` slots `1..92`, and sampling reads `20`). Source registers in `src` may alias.
Produces one `K`-independent expected-time bound `T` with `K`-universal amortized expected bounds
against `100 * rootPoolPot` and (when `cnts` matches `rootCountsOf` on `[0, 2 * P.numNodes 1)`)
`rootForestPot`. -/
theorem exists_initRootSubtree_core :
    ∃ (nScr cPot cTot : ℕ)
      (emit : ∀ {r : ℕ}, (Fin 2 → Fin r) → (Fin nScr → Fin r) →
        Cslib.WordRAM.AddressSpace.Code coreSig .exact r),
      ∀ {r : ℕ} (src : Fin 2 → Fin r) (tmp : Fin nScr → Fin r),
        Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
        ¬(emit src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max w : ℕ}
          {h : ValidRegime U V n R p_min q_min p_max q_max}
          {scheme : DynamicMatching.Scheme
            (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
            ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
          {seeds : (canonicalSchedule h).SeedAssignment}
          {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
          {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {a : InitRootSubtreeArgs}
          {origKey : Fin a.len → Fin (canonicalSchedule h).paddedUniv}
          {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
          {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
          (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
          CoreRehashReady h w x →
          x.regs ∘ src = WordEncoding.encode a →
          InitRootSubtreeCtx h w scheme seeds S u₁ a origKey valOf cnts vals
            (x.addressSpaces .core).mem →
          let P := canonicalSchedule h
          let fe := (canonicalTreeLayout h w 0).fe
          let pe := rootPoolEnv fe
          let c1 := a.len - P.branchFactor 1 * P.nLow 2
          let B := cTot * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1
          ∃ (μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r)) (T : ℝ≥0∞),
            CodeExecDist w (emit src tmp) x (fun t => (x.addressSpaces t).frontier) T μ ∧
            (P.nLow 1 ≤ a.len → μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
              subtreeSeedPMF P (canonicalSchedule_concentrationReady h) S 1 u₁ seeds) ∧
            (∀ z ∈ μ.support, CoreRehashFrame h w tmp x z ∧
              RehashLvl1Post h w 0 a.len scheme seeds S u₁ valOf cnts vals
                (x.addressSpaces .core).mem (z.addressSpaces .core).mem) ∧
            (∀ K, cPot ≤ K → T + ∑' z, μ z *
                ((K * (100 * rootPoolPot pe (Function.update cnts u₁.val c1)
                  (z.addressSpaces .core).mem) : ℕ) : ℝ≥0∞) ≤
              ((K * (100 * rootPoolPot pe cnts (x.addressSpaces .core).mem) + K * B : ℕ) :
                ℝ≥0∞)) ∧
            ((∀ u < 2 * P.numNodes 1, cnts u = rootCountsOf fe (x.addressSpaces .core).mem u) →
              ∀ K, cPot ≤ K → T + ∑' z, μ z *
                  ((K * rootForestPot fe (z.addressSpaces .core).mem : ℕ) : ℝ≥0∞) ≤
                ((K * rootForestPot fe (x.addressSpaces .core).mem + K * B : ℕ) : ℝ≥0∞)) := by
  obtain ⟨nSamp, cSamp, emitSamp, hSamp₀⟩ := exists_sampleSubtreeSeeds_core
  obtain ⟨nReb, cReb, emitReb, hReb₀⟩ := realizes_subtreeRebuild
  have hSamp : SampSpec nSamp cSamp emitSamp := hSamp₀
  have hReb : RebSpec nReb cReb emitReb := hReb₀
  refine ⟨2 + max nSamp (nReb + 1), max 1 cReb, 8379 + 3 * cSamp, fun src tmp =>
    .seq (initPrologue tmp) (emitTail emitSamp emitReb (initSampSrc src tmp) (initRebSrc src tmp)
      (fun j => tmp ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩)), fun {r} src tmp htmp hdisj => ?_⟩
  obtain ⟨hwk, hsD, hrD⟩ := init_tail_disj htmp hdisj
  refine ⟨nrw_seq (nrw_seq (mt (readsWidth_op _).mp id) (mt (readsWidth_op _).mp id))
    (emitTail_nrw hSamp hReb hwk hsD hrD), ?_⟩
  intro U V n R p_min q_min p_max q_max w h scheme seeds S u₁ a origKey valOf cnts vals
    x hx hin ctx P fe pe c1 B
  obtain ⟨x₂, hdp, hfp, has, hsIn, hrIn⟩ :=
    runInitPrologue htmp hdisj hx (Nat.lt_of_le_of_lt h.val_pos ctx.v_lt) hin
  rw [ctx.root_eq] at hsIn hrIn
  have hmem : (x₂.addressSpaces .core).mem = (x.addressSpaces .core).mem := by rw [has]
  let c := initLoopCtx h w u₁ S a origKey valOf (x.addressSpaces .core).mem
  obtain ⟨hspre, hcont⟩ := init_sample_and_cont (r := r) ctx
  have hsd₂ : coreSeedsOf h w (x₂.addressSpaces .core).mem = seeds :=
    (congrArg (coreSeedsOf h w) hmem).trans ctx.ready.seeds_eq
  obtain ⟨μ, T, hdist, hlaw, hsup, hpot⟩ := runDetThenTail
    (t₀ := 2) (c₀ := initPrologue tmp) (tmp := tmp)
    hSamp hReb hwk hsD hrD (fun j => ⟨⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩, rfl⟩)
    c ⟨1, u₁.val, u₁.val, a.len, 0, 0, 0⟩ x x₂ seeds rfl hx hdp hfp hsd₂ hsIn hrIn
    (Eq.mpr (congrArg (SampleSubtreeCorePre c) hmem) hspre)
    (Ppost := fun (y' z : Cslib.WordRAM.AddressSpace.Data CorePort r) (mc : ℕ) =>
      Lvl1TailPost h w 0 a.len scheme seeds S u₁ valOf cnts vals
        (x.addressSpaces .core).mem (x.addressSpaces .core).mem
        (y'.addressSpaces .core).mem (z.addressSpaces .core).mem mc)
    (fun y hy hmp => by
      rw [hmem] at hmp
      exact hcont y hy hmp)
  obtain ⟨hcr_p, hcr_f⟩ := rebuildLvl1InitCost_le h
    (ctx.len_bounds.2.trans (P.nHigh_le_two_mul_nFloor (Nat.one_le_of_lt P.two_le_depth)))
  have h0 (φ : (ℕ → ℕ) → ℕ) (K : ℕ) (hK1 : 1 ≤ K) :
      2 + K * φ (x₂.addressSpaces .core).mem ≤ K * φ (x.addressSpaces .core).mem + K * 2 := by
    rw [hmem, Nat.add_comm 2]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left 2 hK1) _
  have hpp₂ := congrArg (rootPoolPot pe cnts) hmem.symm
  have hrf₂ := congrArg (rootForestPot fe) hmem.symm
  refine ⟨μ, T, hdist, fun hG => hlaw fun _ => hG,
    fun z hz => let ⟨hf, _, _, _, ht⟩ := hsup z hz
      ⟨hf, ht.post⟩,
    fun K hK => hpot (fun q => 100 * rootPoolPot pe cnts (q.addressSpaces .core).mem)
      (fun q => 100 * rootPoolPot pe (Function.update cnts u₁.val c1) (q.addressSpaces .core).mem)
      (100 * rootPoolPot pe cnts (x.addressSpaces .core).mem)
      2 (rebuildLvl1PoolAmortCost P a.len 0) B K
      ((le_max_left 1 cReb).trans hK) ((le_max_right 1 cReb).trans hK)
      (h0 (fun m : ℕ → ℕ => 100 * rootPoolPot pe cnts m) K ((le_max_left 1 cReb).trans hK))
      (init_cost_le (cSamp := cSamp) hcr_p)
      (fun _ _ _ ht => ⟨congrArg (fun v : ℕ => 100 * v) (ht.pool_eq.trans hpp₂), ht.pool_am⟩),
    fun hce K hK => hpot (fun q => rootForestPot fe (q.addressSpaces .core).mem)
      (fun q => rootForestPot fe (q.addressSpaces .core).mem)
      (rootForestPot fe (x.addressSpaces .core).mem)
      2 (rebuildLvl1ForestAmortCost P a.len 0) B K
      ((le_max_left 1 cReb).trans hK) ((le_max_right 1 cReb).trans hK)
      (h0 (rootForestPot fe) K ((le_max_left 1 cReb).trans hK))
      (init_cost_le (cSamp := cSamp) hcr_f)
      (fun _ _ _ ht => ⟨ht.forest_eq.trans hrf₂, ht.forest_am hce⟩)⟩

/-! ## Section 3: Witness -/

/-- Witness at `L = thresholdLogN 1 2` (without unfolding `thresholdLogN`) checking the closed weak
`U = 2 ^ (2 * L)`, `w = 2 * L`, `V = 2` boundary (`Fits w 2`, `Fits w (coreWords h w)`, `CfgRep`,
and `rehashLvl1Fp_subset_rootSubtreeWriteFp`) together with `CoreFlatRegs.mkContiguous` and
`compilePhysToFlat_not_readsWidth` on `exists_initRootSubtree_core`, paired with a conditional
`InitRootSubtreeCtx` clause (not a closed inhabitant of `InitRootSubtreeCtx`) tying the compiled
code to `RehashLvl1Post`. -/
private example :
    let L := thresholdLogN 1 2
    let n := 2 ^ L
    let w := 2 * L
    ∃ h : ValidRegime (2 ^ w) 2 n n 1 1 2 1,
      let u₁ : Fin ((canonicalSchedule h).numNodes 1) := ⟨0, (canonicalSchedule h).numNodes_pos 1⟩
      Fits w 2 ∧ Fits w (coreWords h w) ∧
      CfgRep h w (Cslib.WordRAM.AddressSpace.ofMem w cfgWords (canonicalCfgWord h w)) ∧
      (∀ op rg, (rehashLvl1Fp h op u₁).bits rg ⊆ (rootSubtreeWriteFp h u₁).bits rg) ∧
      ∃ (n₀ : ℕ) (code : Cslib.WordRAM.AddressSpace.Code coreSig .exact (2 + n₀)),
        ¬(compilePhysToFlat exactAdditiveSimExact (CoreFlatRegs.mkContiguous (2 + n₀))
          (code.mapPort CorePort.toPhys coreSig_le_physSig)).ReadsWidth ∧
        ∀ scheme seeds S (a : InitRootSubtreeArgs) origKey valOf cnts vals
          (x : Cslib.WordRAM.AddressSpace.Data CorePort (2 + n₀)),
          CoreRehashReady h w x →
          x.regs ∘ Fin.castAdd n₀ = WordEncoding.encode a →
          InitRootSubtreeCtx h w scheme seeds S u₁ a origKey valOf cnts vals
            (x.addressSpaces .core).mem →
          ∃ μ T, CodeExecDist w code x (fun t => (x.addressSpaces t).frontier) T μ ∧
            ∀ z ∈ μ.support, RehashLvl1Post h w 0 a.len scheme seeds S u₁ valOf cnts vals
              (x.addressSpaces .core).mem (z.addressSpaces .core).mem := by
  intro L n w
  obtain ⟨n₀, _, _, emit₀, h₀⟩ := exists_initRootSubtree_core
  obtain ⟨hnw₀, hrun₀⟩ := h₀ (Fin.castAdd n₀) (Fin.natAdd 2)
    (fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
    (fun i j he => absurd (congrArg Fin.val he) (show i.val ≠ 2 + j.val by omega))
  have h4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 2
  have h2lt : Fits w 2 :=
    show 2 < 2 ^ w from Nat.pow_lt_pow_right Nat.one_lt_two (show 1 < w by omega)
  have hreg : ValidRegime (2 ^ w) 2 n n 1 1 2 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, (thresholdN_eq 1 2).le,
      by
        dsimp only [n, w]
        rewrite [pow_one, ← Nat.pow_mul, Nat.mul_comm L (1 + 1)]
        exact le_rfl,
      by
        dsimp only [n]
        rw [pow_one, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right Nat.two_pos (by omega),
      Nat.two_pow_pos L, le_rfl,
      by
        dsimp only [n]
        rw [Nat.log_pow Nat.one_lt_two]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  refine ⟨hreg, h2lt, (physPrefixLens_le_fullSpaceWords hreg w ⟨1, by decide⟩).trans_lt
      (fits_fullSpaceWords (w := w) hreg le_rfl (Nat.le_of_lt h2lt)).2,
    ⟨le_rfl, fun _ hi => ite_eq_left hi⟩,
    fun op rg => rehashLvl1Fp_subset_rootSubtreeWriteFp op _ rg,
    n₀, emit₀ (Fin.castAdd n₀) (Fin.natAdd 2),
    compilePhysToFlat_not_readsWidth _ _ (mt (readsWidth_mapPort ..).mp hnw₀),
    fun _ _ _ _ _ _ _ _ x hx hin ctx => ?_⟩
  obtain ⟨μ, T, hd, -, hs, -, -⟩ := hrun₀ x hx hin ctx
  exact ⟨μ, T, hd, fun z hz => (hs z hz).2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

end
