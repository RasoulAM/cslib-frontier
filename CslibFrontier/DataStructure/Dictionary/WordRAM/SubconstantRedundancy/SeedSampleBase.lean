/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.RejectionLoop
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Good-Seed Density and Bitstream Bucket-Count Loops for Node-Seed Sampling

Intermediate Word-RAM realization building block toward `#5349` ([LiLiangYuZhou2024],
Section 5.5, Algorithm 4, `arXiv:2310.20536v1`, PDF p. 34 / printed p. 33). Provides:

1. **Good-seed density and uniform seed-sampling law**: defines `goodNodeSeeds`, proves
   `card_le_two_mul_card_goodNodeSeeds`, `goodNodeSeeds_nonempty_of_half`, and
   `uniform_goodNodeSeeds_ge_half`, transfers `BitstreamSample.sampleBitsLoop_law` through any
   bit-string equivalence (`sampleBits_equiv_law`) and to `extractNodeSeed` (`sampleNodeSeed_law`),
   and proves single-bit extractor congruence lemmas (`readBitsAt_congr_single_bits`,
   `extractRouterSeed_congr_bits`, `extractNodeSeed_congr_bits`).
2. **Bitstream bucket-count array subroutines**: defines the `5`-word `BucketCntEnv`
   (`WordEncoding` via `word_enc_structure`), `BucketCntValid`, the `7`-word `BucketRangeEnv`
   (`word_enc_structure`), and parameter-free (`¬ReadsWidth`) `zeroBucketLoopProg`
   (`O(numBuckets)`) and `checkBucketRangeLoopProg` (`O(numBuckets)`) with
   `RealizesBounded .exact` certificates and execution/framing specifications.

3. **Shared rejection-sampler lifting (`sampleBits_rejectionLoop`, `seedSample_rejectionLoop`)**:
   factors the extractor- and checker-generic `sampleBitsLoop` + deterministic checker +
   `rejectionLoopCode` lifting and its `IsGoodNodeSeed` specialization used by top-level
   (`SeedSampleTop`), non-root (`SeedSample`), and global-rehash seed samplers.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase.goodNodeSeeds`:
  `Finset` of good node seeds for level `ℓ` and primitive-ID set `S`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase.BucketCntEnv`,
  `encBucketCntEnv`, `BucketCntValid`, `BucketRangeEnv`, `encBucketRangeEnv`: `5`-word
  bucket-count array descriptor, safety predicate, and `7`-word range-check environment.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase.zeroBucketLoopProg`,
  `ZeroBucketLoopPre`, `checkBucketRangeLoopProg`, `CheckBucketLoopPre`: bitstream bucket zeroing
  and load-range checking loops.

## Main results

* `goodNodeSeeds_nonempty_of_half`, `card_le_two_mul_card_goodNodeSeeds`,
  `uniform_goodNodeSeeds_ge_half`, `sampleBits_equiv_law`, `sampleNodeSeed_law`:
  good-seed half-density, nonemptiness, uniform-mass lower bound, equivalence-based uniform
  bitstream extraction law, and exact uniform `NodeSeed` law.
* `readBitsAt_congr_single_bits`, `extractRouterSeed_congr_bits`, `extractNodeSeed_congr_bits`:
  bit-level extractor congruences.
* `realizesBounded_zeroBucketLoop`, `zeroBucketLoop_spec`,
  `realizesBounded_checkBucketRangeLoop`, `checkBucketRangeLoop_spec`: `RealizesBounded .exact`
  and framed execution specs for the bucket loops.
* `realizesRandBounded_sampleBits_then_check`, `sampleBits_rejectionLoop`,
  `seedSample_rejectionLoop`: generic `RealizesRandBounded .exact` trial composition, polymorphic
  frontier-bounded `Code .exact` `rejectionLoopCode` lifting for `sampleBitsLoop` + deterministic
  `Finset`-membership checkers, and its `IsGoodNodeSeed` specialization.
* `routerTrinomialStep_le_idComp`: child-router trinomial step bound at `1 ≤ ℓ < P.depth`.
* `BucketCntValid.of_frontier`: frontier-monotonicity of `BucketCntValid`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.Probability Finset
open scoped ENNReal

/-! ## Section 1: Good-Seed Density, Uniform `NodeSeed` Law, and Bit Congruence -/

open scoped Classical in
/-- The `Finset` of node hash seeds `g : P.NodeSeed ℓ` satisfying `P.IsGoodNodeSeed ℓ g S`. -/
@[expose] noncomputable def goodNodeSeeds (P : TreeSchedule) (ℓ : ℕ)
    (S : Finset (P.PrimId ℓ)) : Finset (P.NodeSeed ℓ) :=
  Finset.univ.filter fun g => P.IsGoodNodeSeed ℓ g S

/-- Any primitive-ID set whose good seeds form at least half of `P.NodeSeed ℓ` has a nonempty
good-seed set. -/
theorem goodNodeSeeds_nonempty_of_half {P : TreeSchedule} {ℓ : ℕ} {S : Finset (P.PrimId ℓ)}
    (h : Fintype.card (P.NodeSeed ℓ) ≤ 2 * #(goodNodeSeeds P ℓ S)) :
    (goodNodeSeeds P ℓ S).Nonempty := by
  have hpos : 0 < Fintype.card (P.NodeSeed ℓ) := Fintype.card_pos
  exact Finset.card_pos.mp (by omega)

/-- Under `P.ConcentrationReady`, at least half of all `P.NodeSeed ℓ` seeds are good for any
primitive-ID set `S` with `P.nLow ℓ ≤ #S ≤ P.nHigh ℓ`. -/
theorem card_le_two_mul_card_goodNodeSeeds {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) {S : Finset (P.PrimId ℓ)}
    (hlo : P.nLow ℓ ≤ #S) (hhi : #S ≤ P.nHigh ℓ) :
    Fintype.card (P.NodeSeed ℓ) ≤ 2 * #(goodNodeSeeds P ℓ S) := by
  have hge := P.card_isGoodNodeSeed_ge hcr hℓ S hlo hhi
  have hn6 := hcr.six_le_nFloor ℓ hℓ
  have hsq : 36 ≤ (P.nFloor ℓ) ^ 2 := by
    calc 36 = 6 ^ 2 := by decide
      _ ≤ (P.nFloor ℓ) ^ 2 := Nat.pow_le_pow_left hn6 2
  have hhalf : (P.nFloor ℓ) ^ 2 ≤ 2 * ((P.nFloor ℓ) ^ 2 - 3) := by omega
  have hmul : (P.nFloor ℓ) ^ 2 * Fintype.card (P.NodeSeed ℓ) ≤
      (P.nFloor ℓ) ^ 2 * (2 * #(goodNodeSeeds P ℓ S)) := by
    calc (P.nFloor ℓ) ^ 2 * Fintype.card (P.NodeSeed ℓ)
        ≤ 2 * ((P.nFloor ℓ) ^ 2 - 3) * Fintype.card (P.NodeSeed ℓ) :=
          Nat.mul_le_mul_right _ hhalf
      _ = 2 * (((P.nFloor ℓ) ^ 2 - 3) * Fintype.card (P.NodeSeed ℓ)) := by ring
      _ ≤ 2 * ((P.nFloor ℓ) ^ 2 * #(goodNodeSeeds P ℓ S)) := Nat.mul_le_mul_left 2 hge
      _ = (P.nFloor ℓ) ^ 2 * (2 * #(goodNodeSeeds P ℓ S)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Uniform `PMF.uniformOfFintype (P.NodeSeed ℓ)` puts mass at least `1 / 2` on good seeds whenever
at least half of `P.NodeSeed ℓ` is good. -/
theorem uniform_goodNodeSeeds_ge_half {P : TreeSchedule} {ℓ : ℕ} {S : Finset (P.PrimId ℓ)}
    (hle : Fintype.card (P.NodeSeed ℓ) ≤ 2 * #(goodNodeSeeds P ℓ S)) :
    (1 : ℝ≥0∞) / 2 ≤
      (PMF.uniformOfFintype (P.NodeSeed ℓ)).toOuterMeasure
        (goodNodeSeeds P ℓ S : Set (P.NodeSeed ℓ)) := by
  classical
  have hcard_pos : 0 < Fintype.card (P.NodeSeed ℓ) := Fintype.card_pos
  have hmeas :
      (PMF.uniformOfFintype (P.NodeSeed ℓ)).toOuterMeasure
        (goodNodeSeeds P ℓ S : Set (P.NodeSeed ℓ)) =
      (#(goodNodeSeeds P ℓ S) : ℝ≥0∞) * (Fintype.card (P.NodeSeed ℓ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_uniformOfFintype]
    exact congrArg (fun t : Finset (P.NodeSeed ℓ) => (#t : ℝ≥0∞) * _)
      (Finset.ext fun g => by simp only [mem_filter, mem_univ, Finset.mem_coe, true_and])
  rw [hmeas, ← div_eq_mul_inv]
  have hne0 : (Fintype.card (P.NodeSeed ℓ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hneT : (Fintype.card (P.NodeSeed ℓ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hneT),
    one_div, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  calc (Fintype.card (P.NodeSeed ℓ) : ℝ≥0∞)
      ≤ ((2 * #(goodNodeSeeds P ℓ S) : ℕ) : ℝ≥0∞) := by exact_mod_cast hle
    _ = 2 * (#(goodNodeSeeds P ℓ S) : ℝ≥0∞) := by
        push_cast
        ring

/-- Sampling `bits` bits via `sampleBitsLoop` induces `PMF.uniformOfFintype α` for any extractor
that factors through `extractBits` via an equivalence `e : (Fin bits → Fin 2) ≃ α`. -/
theorem sampleBits_equiv_law {α : Type*} [Fintype α] [Nonempty α] {w bits off : ℕ}
    {env : SampleBitEnv} {s₀ : Memory.State} {extract : (ℕ → ℕ) → α}
    (e : (Fin bits → Fin 2) ≃ α) (hw_eq : env.w = w) (hw_pos : 0 < w)
    (hoc_eq : env.oneConst = 1)
    (hex : ∀ mem, extract mem = e (extractBits env.streamBase off bits w mem)) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env bits off) s₀).map
      fun p => extract p.2.mem) = PMF.uniformOfFintype α := by
  subst hw_eq
  have hcomp : (fun p : ℕ × Memory.State => extract p.2.mem) =
      e ∘ fun p : ℕ × Memory.State => extractBits env.streamBase off bits env.w p.2.mem :=
    funext fun p => hex p.2.mem
  rw [hcomp, ← PMF.map_comp]
  exact (congrArg (PMF.map e)
    (sampleBitsLoop_law (w := env.w) hw_pos hoc_eq bits off s₀)).trans
    (PMF.uniformOfFintype_map_equiv e)

/-- Sampling `P.nodeHashSeedBits ℓ` bits via `sampleBitsLoop` induces the exact uniform distribution
`PMF.uniformOfFintype (P.NodeSeed ℓ)` under `extractNodeSeed`. -/
theorem sampleNodeSeed_law (P : TreeSchedule) {ℓ n_clmul w nodeBitOff : ℕ}
    {env : SampleBitEnv} {s₀ : Memory.State}
    (hw_eq : env.w = w) (hoc_eq : env.oneConst = 1)
    (hcl_id : ℓ ≠ 0 →
      effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w)
    (hcl_rt : ℓ < P.depth → ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w) :
    (((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env (P.nodeHashSeedBits ℓ) nodeBitOff) s₀).map
      fun (_, s') => extractNodeSeed P ℓ env.streamBase nodeBitOff n_clmul w s'.mem) =
      PMF.uniformOfFintype (P.NodeSeed ℓ) := by
  have hw_pos : 0 < w := by
    rcases eq_or_ne ℓ 0 with rfl | h0
    · have h0d : 0 < P.depth := Nat.lt_of_lt_of_le (by decide) P.two_le_depth
      by_cases hdt : P.usesDoubleTabRouter 0
      · have h1 : 1 ≤ FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
            (P.routerRightUniv 0) := by
          rw [FeistelPerm.childRouterCharBits_eq]
          exact le_max_left 1 _
        exact Nat.one_pos.trans_le (h1.trans (hb_dt h0d hdt).1)
      · exact (effChunkBits_pos _ _).trans_le (hcl_rt h0d hdt)
    · exact (effChunkBits_pos _ _).trans_le (hcl_id h0)
  exact sampleBits_equiv_law (extract := extractNodeSeed P ℓ env.streamBase nodeBitOff n_clmul w)
    (nodeSeedBitsEquiv P ℓ) hw_eq hw_pos hoc_eq
    fun mem => extractNodeSeed_eq_equiv P hcl_id hcl_rt hb_dt mem

/-- Bit-level congruence: if `mem'` and `mem` agree on every single bit inside `[off, off + width)`,
then `readBitsAt streamBase off width w mem' = readBitsAt streamBase off width w mem`. -/
theorem readBitsAt_congr_single_bits {streamBase off width w : ℕ} {mem mem' : ℕ → ℕ}
    (hkw : width ≤ w)
    (hbit : ∀ j < width,
      readBitsAt streamBase (off + j) 1 w mem' = readBitsAt streamBase (off + j) 1 w mem) :
    readBitsAt streamBase off width w mem' = readBitsAt streamBase off width w mem := by
  rw [readBitsAt_eq_packLimbs_one hkw mem', readBitsAt_eq_packLimbs_one hkw mem]
  exact packLimbs_congr hbit

/-- Bitstream extractor congruence for `extractRouterSeed`. -/
theorem extractRouterSeed_congr_bits (P : TreeSchedule)
    {ℓ streamBase seedBitOff n_clmul w : ℕ} {mem mem' : ℕ → ℕ}
    (hcl : ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (hbit : ∀ pos, seedBitOff ≤ pos → pos < seedBitOff + P.routerSeedBits ℓ →
      readBitsAt streamBase pos 1 w mem' = readBitsAt streamBase pos 1 w mem) :
    extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem' =
      extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem := by
  rw [extractRouterSeed_eq_equiv P hcl hb_dt mem',
    extractRouterSeed_eq_equiv P hcl hb_dt mem]
  congr 1
  funext j
  exact Fin.ext (hbit (seedBitOff + j.val) (Nat.le_add_right _ _) (by omega))

/-- Bitstream extractor congruence for `extractNodeSeed`. -/
theorem extractNodeSeed_congr_bits (P : TreeSchedule)
    {ℓ streamBase nodeBitOff n_clmul w : ℕ} {mem mem' : ℕ → ℕ}
    (hcl_id : ℓ ≠ 0 →
      effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w)
    (hcl_rt : ℓ < P.depth → ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (hbit : ∀ pos, nodeBitOff ≤ pos → pos < nodeBitOff + P.nodeHashSeedBits ℓ →
      readBitsAt streamBase pos 1 w mem' = readBitsAt streamBase pos 1 w mem) :
    extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem' =
      extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem := by
  rw [extractNodeSeed_eq_equiv P hcl_id hcl_rt hb_dt mem',
    extractNodeSeed_eq_equiv P hcl_id hcl_rt hb_dt mem]
  congr 1
  funext j
  exact Fin.ext (hbit (nodeBitOff + j.val) (Nat.le_add_right _ _) (by omega))

/-! ## Section 2: Shared Bitstream Bucket-Count Array Subroutines -/

/-- Environment describing a contiguous `numBuckets`-entry bucket-count array of `cntBits`-bit
entries starting at `(streamBase, cntBitOff)`. -/
structure BucketCntEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the bucket-count array in `streamBase`. -/
  cntBitOff : ℕ
  /-- Bit width per counter entry (`1 ≤ cntBits ≤ w`). -/
  cntBits : ℕ
  /-- Number of contiguous buckets. -/
  numBuckets : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `BucketCntEnv`. -/
word_enc_structure encBucketCntEnv : BucketCntEnv where
  w : wordWords,
  streamBase : wordWords,
  cntBitOff : wordWords,
  cntBits : wordWords,
  numBuckets : wordWords

instance : WordEncoding BucketCntEnv := ⟨5, encBucketCntEnv⟩

/-- Well-formedness of a `BucketCntEnv` inside bitstream `[0, totalBits)`. -/
@[expose] def BucketCntValid (w totalBits : ℕ) (e : BucketCntEnv) (s : Memory.State) : Prop :=
  e.w = w ∧ 1 ≤ e.cntBits ∧ e.cntBits ≤ w ∧ Fits w totalBits ∧
  e.cntBitOff + e.numBuckets * e.cntBits ≤ totalBits ∧
  e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Monotonicity of `BucketCntValid` in `s.frontier`. -/
theorem BucketCntValid.of_frontier {w totalBits : ℕ} {e : BucketCntEnv}
    {s t : Memory.State} (hv : BucketCntValid w totalBits e s) (hfr : s.frontier ≤ t.frontier) :
    BucketCntValid w totalBits e t :=
  ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.trans hfr⟩

/-- Per-bucket bit-offset, frontier, and word-width bounds derived from `BucketCntValid` for
`b < e.numBuckets`. -/
theorem BucketCntValid.step_bounds {w totalBits b : ℕ} {e : BucketCntEnv}
    {s : Memory.State} (hv : BucketCntValid w totalBits e s) (hb_lt : b < e.numBuckets) :
    e.w = w ∧ 0 < w ∧ e.cntBits ≤ w ∧
    e.cntBitOff + b * e.cntBits < totalBits ∧
    e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
    Fits w (e.cntBitOff + b * e.cntBits) ∧ Fits w (b + 1) := by
  obtain ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr⟩ := hv
  have hbd' : e.cntBitOff + b * e.cntBits + e.cntBits ≤ totalBits := by stride_omega
  have hb1_le : b + 1 ≤ e.numBuckets * e.cntBits := by stride_omega
  exact ⟨rfl, by omega, hcbw, by omega, hfr, by wram_omega, by wram_omega⟩

private def zeroBucketStepProg : BucketCntEnv × ℕ → Memory.Prog ℕ
  | (e, b) => do
    writeBitsAtGenProg (⟨e.streamBase, e.cntBitOff + b * e.cntBits, e.cntBits, e.w⟩, 0)
    pure (b + 1)

private def ZeroBucketStepPre (w : ℕ) : BucketCntEnv × ℕ → Memory.State → Prop
  | (e, b), s => ∃ totalBits, BucketCntValid w totalBits e s ∧ b < e.numBuckets

private theorem realizesBounded_zeroBucketStep :
    RealizesBounded .exact zeroBucketStepProg
      (WordEncoding.encode (α := BucketCntEnv × ℕ))
      (WordEncoding.encode (α := ℕ))
      ZeroBucketStepPre (fun _ _ => 0) := by
  have hw0 := realizesBounded_writeBitsAtGen
  realize
  all_goals (
    rcases d with ⟨e, b⟩
    obtain ⟨totalBits, hv, hb_lt⟩ := h
    obtain ⟨rfl, hw, hcbw, hpos_lt, hfr, hfit_pos, hfit_b⟩ := hv.step_bounds hb_lt
    first
      | exact hfit_pos
      | exact hfit_b
      | exact ⟨totalBits, rfl, hw, hcbw, hpos_lt, hfr⟩)

/-- Safety domain for `zeroBucketLoopProg`. -/
@[expose] def ZeroBucketLoopPre (w : ℕ) :
    (BucketCntEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, b), fuel), s =>
    ∃ totalBits, BucketCntValid w totalBits e s ∧ b + fuel ≤ e.numBuckets

/-- Zero `cnt[b .. b + fuel - 1]` inside `e.streamBase` at `e.cntBitOff`. -/
def zeroBucketLoopProg : (BucketCntEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, b), fuel) => iterate zeroBucketStepProg e fuel b

private theorem zeroBucketLoop_iter_spec {w totalBits b fuel : ℕ} {e : BucketCntEnv}
    {s₀ : Memory.State} (hv : BucketCntValid w totalBits e s₀) (hwf₀ : Memory.WellFormed w s₀)
    (hb_le : b + fuel ≤ e.numBuckets) :
    let prog := zeroBucketLoopProg ((e, b), fuel)
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    iterationSafe zeroBucketStepProg ZeroBucketStepPre w e fuel b s₀ ∧
    Memory.FramedTriple w s₀ prog (4 * fuel) S fun _ s' =>
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ j, b ≤ j → j < b + fuel →
        readBitsAt e.streamBase (e.cntBitOff + j * e.cntBits) e.cntBits w s'.mem = 0) ∧
      (∀ off width,
        (off + width ≤ e.cntBitOff ∨ e.cntBitOff + e.numBuckets * e.cntBits ≤ off) →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  obtain ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr⟩ := hv
  have hw : 0 < e.w := by omega
  let inv (k cur : ℕ) (s : Memory.State) : Prop :=
    cur = b + k ∧ s.frontier = s₀.frontier ∧ Memory.WellFormed e.w s ∧
    (∀ j, b ≤ j → j < b + k →
      readBitsAt e.streamBase (e.cntBitOff + j * e.cntBits) e.cntBits e.w s.mem = 0) ∧
    (∀ off width,
      (off + width ≤ e.cntBitOff ∨ e.cntBitOff + e.numBuckets * e.cntBits ≤ off) →
      readBitsAt e.streamBase off width e.w s.mem =
        readBitsAt e.streamBase off width e.w s₀.mem)
  refine Memory.FramedTriple.iterate inv
    ⟨rfl, rfl, hwf₀, fun _ h1 h2 => absurd h1 (not_le_of_gt h2), fun _ _ _ => rfl⟩
    (fun k hk cur s ⟨hcur, hsfr, hswf, hzero, hbits⟩ _ => by
      subst cur
      have hm' : (b + k) * e.cntBits + e.cntBits ≤ e.numBuckets * e.cntBits := by stride_omega
      have hpos_lt : e.cntBitOff + (b + k) * e.cntBits < totalBits := by omega
      have hft := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
        (endBit := totalBits) (bitPos := e.cntBitOff + (b + k) * e.cntBits)
        (width := e.cntBits) (val := 0) hcbw hpos_lt hswf (hsfr.symm ▸ hfr)
      refine ⟨⟨totalBits, ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hsfr.symm ▸ hfr⟩, by omega⟩, ?_⟩
      unfold zeroBucketStepProg
      framed_triple
      refine ⟨by omega, hsfr, hswf.writeBitsAt hcbw 0, fun j hbj hj => ?_,
        fun off width hob => ?_⟩
      · rw [← Nat.add_assoc] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by stride_omega))]
          exact hzero j hbj hlt
        · exact readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)
      · rw [readBitsAt_writeBitsAt_of_disjoint hw
          (hob.elim (fun h1 => Or.inr (by omega)) (fun h2 => Or.inl (by omega)))]
        exact hbits off width hob)
    fun _ _ ⟨_, hsfr, hswf, hzero, hbits⟩ _ => ⟨hsfr, hswf, hzero, hbits⟩

/-- Parameter-free frontier-bounded `RealizesBounded .exact` certificate for
`zeroBucketLoopProg`. -/
theorem realizesBounded_zeroBucketLoop :
    RealizesBounded .exact zeroBucketLoopProg
      (WordEncoding.encode (α := (BucketCntEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      ZeroBucketLoopPre (fun _ _ => 0) :=
  (RealizesBounded.iterate₀ (WordEncoding.encode (α := BucketCntEnv))
    (WordEncoding.encode (α := ℕ)) realizesBounded_zeroBucketStep fun _ _ => by
      dsimp only [zeroBucketStepProg]
      prog_cost [memoryCost_writeBitsAtGenProg]).consequence
    (fun _ ⟨⟨_, _⟩, _⟩ _ _ hwf ⟨_, hv, hbl⟩ => (zeroBucketLoop_iter_spec hv hwf hbl).1)
    fun _ _ => le_rfl

/-- Specification for `zeroBucketLoopProg ((e, 0), e.numBuckets)`. -/
theorem zeroBucketLoop_spec {w totalBits : ℕ} {e : BucketCntEnv} {s₀ : Memory.State}
    (hv : BucketCntValid w totalBits e s₀) (hwf₀ : Memory.WellFormed w s₀) :
    let prog := zeroBucketLoopProg ((e, 0), e.numBuckets)
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    ZeroBucketLoopPre w ((e, 0), e.numBuckets) s₀ ∧
    Memory.FramedTriple w s₀ prog (4 * e.numBuckets) S fun _ s' =>
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ b < e.numBuckets,
        readBitsAt e.streamBase (e.cntBitOff + b * e.cntBits) e.cntBits w s'.mem = 0) ∧
      (∀ off width,
        (off + width ≤ e.cntBitOff ∨ e.cntBitOff + e.numBuckets * e.cntBits ≤ off) →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  obtain ⟨_, hft⟩ := zeroBucketLoop_iter_spec hv hwf₀ (Nat.zero_add _).le
  exact ⟨⟨totalBits, hv, (Nat.zero_add _).le⟩, hft.mono le_rfl fun _ _ ⟨hfr, hwf, hz, hb⟩ =>
    ⟨hfr, hwf, fun b hb_lt => hz b (Nat.zero_le _) ((Nat.zero_add _).symm ▸ hb_lt), hb⟩⟩

/-- Environment describing a bucket-count array together with inclusive target range `[lo, hi]`. -/
structure BucketRangeEnv where
  /-- Underlying bucket-count array descriptor. -/
  cnt : BucketCntEnv
  /-- Inclusive lower count bound. -/
  lo : ℕ
  /-- Inclusive upper count bound. -/
  hi : ℕ
  deriving DecidableEq

/-- Faithful `7`-word register encoding of `BucketRangeEnv`. -/
word_enc_structure encBucketRangeEnv : BucketRangeEnv where
  cnt : encBucketCntEnv,
  lo : wordWords,
  hi : wordWords

instance : WordEncoding BucketRangeEnv := ⟨7, encBucketRangeEnv⟩

private def checkBucketStepProg : BucketRangeEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (r, (b, ok)) => do
    let v ← readBitsAtGenProg
      ⟨r.cnt.streamBase, r.cnt.cntBitOff + b * r.cnt.cntBits, r.cnt.cntBits, r.cnt.w⟩
    if r.lo ≤ v ∧ v ≤ r.hi then pure (b + 1, ok) else pure (b + 1, 0)

private def CheckBucketStepPre (w : ℕ) : BucketRangeEnv × (ℕ × ℕ) → Memory.State → Prop
  | (r, (b, _)), s => ∃ totalBits, BucketCntValid w totalBits r.cnt s ∧ b < r.cnt.numBuckets

private theorem realizesBounded_checkBucketStep :
    RealizesBounded .exact checkBucketStepProg
      (WordEncoding.encode (α := BucketRangeEnv × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      CheckBucketStepPre (fun _ _ => 0) := by
  have hr := realizesBounded_readBitsAtGen
  realize
  all_goals (
    rcases d with ⟨r, ⟨b, ok⟩⟩
    obtain ⟨totalBits, hv, hb_lt⟩ := h
    obtain ⟨rfl, hw, hcbw, hpos_lt, hfr, hfit_pos, hfit_b⟩ := hv.step_bounds hb_lt
    first
      | exact hfit_pos
      | exact hfit_b
      | exact ⟨totalBits, rfl, hw, hcbw, hpos_lt, hfr⟩)

/-- Safety domain for `checkBucketRangeLoopProg`. -/
@[expose] def CheckBucketLoopPre (w : ℕ) :
    (BucketRangeEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((r, (b, _)), fuel), s =>
    ∃ totalBits, BucketCntValid w totalBits r.cnt s ∧ b + fuel ≤ r.cnt.numBuckets

/-- Check `∀ b < r.cnt.numBuckets, r.lo ≤ cnt[b] ≤ r.hi`, returning `1` iff all buckets are in
range. -/
def checkBucketRangeLoopProg : (BucketRangeEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((r, st), fuel) => iterate checkBucketStepProg r fuel st

private theorem checkBucketRangeLoop_iter_spec {w totalBits b ok fuel : ℕ}
    {r : BucketRangeEnv} {s₀ : Memory.State} (hv : BucketCntValid w totalBits r.cnt s₀)
    (hb_le : b + fuel ≤ r.cnt.numBuckets) :
    let prog := checkBucketRangeLoopProg ((r, (b, ok)), fuel)
    iterationSafe checkBucketStepProg CheckBucketStepPre w r fuel (b, ok) s₀ ∧
    Memory.FramedTriple w s₀ prog (2 * fuel) ∅ fun res t =>
      t = s₀ ∧
      ((ok = 0 ∨ ok = 1) → res.2 = 0 ∨ res.2 = 1) ∧
      (ok = 1 → (res.2 = 1 ↔ ∀ j, b ≤ j → j < b + fuel →
        let c := readBitsAt r.cnt.streamBase (r.cnt.cntBitOff + j * r.cnt.cntBits)
          r.cnt.cntBits w s₀.mem
        r.lo ≤ c ∧ c ≤ r.hi)) := by
  obtain ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr⟩ := hv
  have hw : 0 < r.cnt.w := by omega
  let inv (k : ℕ) (st : ℕ × ℕ) (s : Memory.State) : Prop :=
    s = s₀ ∧ st.1 = b + k ∧ ((ok = 0 ∨ ok = 1) → st.2 = 0 ∨ st.2 = 1) ∧
    (ok = 1 → (st.2 = 1 ↔ ∀ j, b ≤ j → j < b + k →
      let c := readBitsAt r.cnt.streamBase (r.cnt.cntBitOff + j * r.cnt.cntBits)
        r.cnt.cntBits r.cnt.w s₀.mem
      r.lo ≤ c ∧ c ≤ r.hi))
  refine Memory.FramedTriple.iterate inv
    ⟨rfl, rfl, fun h => h, fun h => ⟨fun _ _ h1 h2 => absurd h1 (not_le_of_gt h2), fun _ => h⟩⟩
    (fun k hk ⟨cur, curOk⟩ s ⟨hs_eq, hcur, hok01, hiff⟩ _ => by
      subst s
      dsimp only at hcur hok01 hiff
      subst cur
      have hbd' : r.cnt.cntBitOff + (b + k) * r.cnt.cntBits + r.cnt.cntBits ≤ totalBits := by
        stride_omega
      have hft := readBitsAtGenProg_framedTriple (s := s₀)
        (a := ⟨r.cnt.streamBase, r.cnt.cntBitOff + (b + k) * r.cnt.cntBits,
          r.cnt.cntBits, r.cnt.w⟩)
        rfl hw (by omega : r.cnt.cntBitOff + (b + k) * r.cnt.cntBits < totalBits) hfr
      refine ⟨⟨totalBits, ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr⟩, by omega⟩, ?_⟩
      unfold checkBucketStepProg
      framed_triple
      · next hrg =>
          refine ⟨rfl, by omega, hok01, fun h1 => ?_⟩
          rw [hiff h1]
          exact ⟨fun h j hbj hj => by
            rw [← Nat.add_assoc] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact h j hbj hlt
            · exact hrg,
            fun h j hbj hj => h j hbj (Nat.lt_succ_of_lt hj)⟩
      · next hrg =>
          refine ⟨rfl, by omega, fun _ => Or.inl rfl, fun _ =>
            ⟨fun h0 => absurd h0 (by omega), fun h =>
              absurd (h (b + k) (Nat.le_add_right _ _) (Nat.lt_succ_self _)) hrg⟩⟩)
    fun _ _ ⟨hs_eq, _, h01, hiff⟩ _ => ⟨hs_eq, h01, hiff⟩

/-- Parameter-free frontier-bounded `RealizesBounded .exact` certificate for
`checkBucketRangeLoopProg`. -/
theorem realizesBounded_checkBucketRangeLoop :
    RealizesBounded .exact checkBucketRangeLoopProg
      (WordEncoding.encode (α := (BucketRangeEnv × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      CheckBucketLoopPre (fun _ _ => 0) :=
  (RealizesBounded.iterate₀ (WordEncoding.encode (α := BucketRangeEnv))
    (WordEncoding.encode (α := ℕ × ℕ)) realizesBounded_checkBucketStep fun ⟨r, _⟩ s => by
      dsimp only [checkBucketStepProg]
      prog_cost [memoryCost_readBitsAtGenProg]).consequence
    (fun _ ⟨⟨_, _⟩, _⟩ _ _ _ ⟨_, hv, hbl⟩ => (checkBucketRangeLoop_iter_spec hv hbl).1)
    fun _ _ => le_rfl

/-- Specification for `checkBucketRangeLoopProg ((r, (0, 1)), r.cnt.numBuckets)`. -/
theorem checkBucketRangeLoop_spec {w totalBits : ℕ} {r : BucketRangeEnv} {s₀ : Memory.State}
    (hv : BucketCntValid w totalBits r.cnt s₀) :
    let prog := checkBucketRangeLoopProg ((r, (0, 1)), r.cnt.numBuckets)
    CheckBucketLoopPre w ((r, (0, 1)), r.cnt.numBuckets) s₀ ∧
    Memory.FramedTriple w s₀ prog (2 * r.cnt.numBuckets) ∅ fun res t =>
      t = s₀ ∧
      (res.2 = 0 ∨ res.2 = 1) ∧
      (res.2 = 1 ↔ ∀ b < r.cnt.numBuckets,
        let c := readBitsAt r.cnt.streamBase (r.cnt.cntBitOff + b * r.cnt.cntBits)
          r.cnt.cntBits w s₀.mem
        r.lo ≤ c ∧ c ≤ r.hi) := by
  obtain ⟨_, hft⟩ := checkBucketRangeLoop_iter_spec hv (Nat.zero_add _).le
  refine ⟨⟨totalBits, hv, (Nat.zero_add _).le⟩, hft.mono le_rfl fun _ _ ⟨ht, h01, hiff⟩ =>
    ⟨ht, h01 (Or.inr rfl), ?_⟩⟩
  simpa only [Nat.zero_add] using
    (hiff rfl).trans ⟨fun h b hb => h b (Nat.zero_le _) hb, fun h b _ hb => h b hb⟩

private example : ∃ (e : BucketCntEnv) (s₀ s₁ : Memory.State),
    s₁ = (Memory.spec 0).clientState s₀ (zeroBucketLoopProg ((e, 0), e.numBuckets)) ∧
    BucketCntValid 16 16 e s₀ ∧
    ZeroBucketLoopPre 16 ((e, 0), e.numBuckets) s₀ ∧
    CheckBucketLoopPre 16 ((⟨e, 0, 0⟩, (0, 1)), e.numBuckets) s₁ ∧
    ((Memory.spec 0).clientResult s₁
      (checkBucketRangeLoopProg ((⟨e, 0, 0⟩, (0, 1)), e.numBuckets))).2 = 1 ∧
    ((Memory.spec 0).clientResult s₁
      (checkBucketRangeLoopProg ((⟨e, 1, 1⟩, (0, 1)), e.numBuckets))).2 = 0 := by
  let e : BucketCntEnv := ⟨16, 0, 0, 4, 2⟩
  let s₀ : Memory.State := ⟨fun _ => 1, 8⟩
  have hwf₀ : Memory.WellFormed 16 s₀ := ⟨by decide, fun _ => by
    dsimp only [s₀]
    decide⟩
  have hv₀ : BucketCntValid 16 16 e s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨hz_pre, hft_z⟩ := zeroBucketLoop_spec hv₀ hwf₀
  obtain ⟨_, s₁, _, hs₁_eq, _, _, hz_fr, _, hz_zero, _⟩ := hft_z.exists_eq
  have hv₁ : BucketCntValid 16 16 e s₁ :=
    ⟨rfl, by decide, by decide, by decide, by decide, hz_fr.symm ▸ (by decide)⟩
  obtain ⟨hc_pre, hft_c⟩ := checkBucketRangeLoop_spec (r := ⟨e, 0, 0⟩) hv₁
  obtain ⟨r0, _, hr0, _, _, _, _, _, hc_iff⟩ := hft_c.exists_eq
  obtain ⟨_, hft_m⟩ := checkBucketRangeLoop_spec (r := ⟨e, 1, 1⟩) hv₁
  obtain ⟨r1, _, hr1, _, _, _, _, _, hc_miss⟩ := hft_m.exists_eq
  refine ⟨e, s₀, s₁, hs₁_eq.symm, hv₀, hz_pre, hc_pre, hr0 ▸ hc_iff.mpr fun b hb => ?_, ?_⟩
  · rw [hz_zero b hb]
    exact ⟨le_rfl, le_rfl⟩
  · rw [hr1]
    by_contra hne
    have h0 := (hc_miss.mp (by omega)) 0 (by decide)
    rw [hz_zero 0 (by decide)] at h0
    dsimp only at h0
    omega

/-! ## Section 3: Shared Rejection-Sampler Trial Lifting -/

private theorem trinomialStepAux_mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    trinomialStepAux B₁ ≤ trinomialStepAux B₂ := by
  by_cases h1 : B₁ ≤ 2
  · rw [trinomialStepAux, ite_eq_left h1]
    exact Nat.zero_le _
  · by_contra hgt
    obtain ⟨_, hlt₁⟩ := two_mul_three_pow_pred_lt_of_two_lt (not_le.mp h1)
    have hle := Nat.le_sub_one_of_lt (not_le.mp hgt)
    have hbd := (le_two_mul_three_pow_trinomialStepAux B₂).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hle))
    omega

/-- For every positive non-leaf level `1 ≤ ℓ < P.depth`, the child-router trinomial field
exponent is at most the level ID-compressor trinomial field exponent. -/
theorem routerTrinomialStep_le_idComp (P : TreeSchedule) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hlt : ℓ < P.depth) :
    trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ) ≤
      trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ) := by
  have hs_pos : 1 ≤ P.branchBits ℓ := P.branchBits_pos ℓ hlt
  have hs_le : P.branchBits ℓ ≤ P.idBits ℓ := by
    have := P.idBits_step_le ℓ h1 hlt
    omega
  have hu_le : max (P.routerRightUniv ℓ) 2 ≤ 2 ^ P.idBits ℓ := by
    dsimp only [TreeSchedule.routerRightUniv]
    rw [ite_eq_right (Nat.ne_of_gt h1)]
    exact max_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      (Nat.le_self_pow (by omega) 2)
  have htarget : trinomialTargetBits (P.routerRightUniv ℓ) (P.branchBits ℓ) ≤
      trinomialTargetBits (P.idCompRightUniv ℓ) (P.idBits ℓ) := by
    dsimp only [trinomialTargetBits]
    exact (max_le ((Nat.clog_le_iff_le_pow (by decide)).mpr hu_le) (by omega)).trans
      ((le_max_left _ 1).trans (le_max_right _ _))
  exact trinomialStepAux_mono htarget

private theorem seedSample_run_eq {CEnv : Type} (checkProg : CEnv → Memory.Prog ℕ)
    {w seedBitOff seedBits : ℕ} (env : CEnv) (sb : SampleBitEnv) (sz : Memory.State) :
    ((Memory.spec w).toRandomized.withCoins.run
      (do
        let _ ← sampleBitsLoopGenProg ((sb, seedBitOff), seedBits)
        OracleComp.liftRight (checkProg env)) sz) =
    ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoop sb seedBits seedBitOff) sz).map fun (_, s₁) =>
        ((Memory.spec 0).clientResult s₁ (checkProg env),
         (Memory.spec 0).clientState s₁ (checkProg env)) := by
  rw [RandomizedSpec.run_bind, sampleBitsLoopGenProg_apply]
  congr 1
  funext ⟨_, _⟩
  dsimp only
  rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized]
  unfold Cslib.DataStructure.eval
  rw [clientResult_width, clientState_width]
  rfl

private theorem seedSample_hstep {α : Type*} [Fintype α] [Nonempty α]
    {D CEnv : Type} [WordEncoding D]
    {trialProg : D → ProbOracleComp Memory.Op.Result ℕ}
    {TrialPre : ℕ → D → Memory.State → Prop}
    {checkProg : CEnv → Memory.Prog ℕ}
    {CheckPre : ℕ → CEnv → Memory.State → Prop}
    {n C r w totalBits streamBase seedBitOff seedBits budget : ℕ}
    (emitT : Fin r → (Fin (WordEncoding.width D) → Fin r) →
      (Fin (1 + n + 1) → Fin r) → Code .exact r)
    (frontier oneReg : Fin r) (src : Fin (WordEncoding.width D) → Fin r)
    (tmp : Fin (1 + n + 1) → Fin r)
    (hso : ∀ i, src i ≠ oneReg)
    (hdisj : ∀ i j', src i ≠ tmp j') (hof : oneReg ≠ frontier) (hto : ∀ j', tmp j' ≠ oneReg)
    (d : D) (env : CEnv) (x z : Data r) (hzb : z.Bounded w)
    (hin : x.regs ∘ src = WordEncoding.encode d)
    (htrial_eq : trialProg d = do
      let _ ← sampleBitsLoopGenProg
        (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff), seedBits)
      OracleComp.liftRight (checkProg env))
    (htrial_pre : ∀ s, SampleBitsLoopPre w
        (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff), seedBits) s →
      (∀ a s₁, (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
          (sampleBitsLoopGenProg
            (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff),
              seedBits)) s).support →
        CheckPre w env s₁ ∧ memoryCost (checkProg env) s₁ ≤ budget) →
      TrialPre w d s)
    (htrial_law : ∀ x' : Data r, x'.Bounded w → x'.regs ∘ src = WordEncoding.encode d →
      TrialPre w d (memoryState frontier x') →
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid (memoryState frontier x')
        (trialProg d) →
      ExecRandLaw w (emitT frontier src tmp) x'
        (fun y => ∀ i, i ≠ frontier → (∀ j', tmp j' ≠ i) → y.regs i = x'.regs i)
        (C * (seedBits * 7 + budget + 1 + 1)) seedBits
        (fun y => (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)), memoryState frontier y))
        (((Memory.spec w).toRandomized.withCoins.run (trialProg d)
          (memoryState frontier x')).map fun (a, s') => (WordEncoding.encode a, s')) ∧
      ∃ m, ExecRandBounded w
        (pathMax (trialProg d) (fun _ s' => s'.frontier) (memoryState frontier x'))
        (emitT frontier src tmp) x' m)
    (hseed_bd : seedBitOff + seedBits ≤ totalBits)
    (hfit_tb : Fits w (seedBitOff + seedBits))
    (hfr_st : streamBase + packedWords totalBits 1 w ≤ x.regs frontier)
    (extract : (ℕ → ℕ) → α) (E : Finset α)
    (hsamp_law : (((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop { streamBase := streamBase, w := w, oneConst := 1 } seedBits seedBitOff)
        (memoryState frontier z)).map fun p => extract p.2.mem) =
      PMF.uniformOfFintype α)
    (MemInv : Memory.State → Prop) (hfrz : z.regs frontier = x.regs frontier)
    (hregz : ∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) → z.regs i = x.regs i)
    (hz_one : z.regs oneReg = 1)
    (hstep_sup : ∀ a s₁, (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoopGenProg
          (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff), seedBits))
        (memoryState frontier z)).support →
      CheckPre w env s₁ ∧
      (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ (checkProg env)) ∧
      memoryCost (checkProg env) s₁ ≤ budget ∧
      (let s₂ := (Memory.spec 0).clientState s₁ (checkProg env)
       let res := (Memory.spec 0).clientResult s₁ (checkProg env)
       s₂.frontier = x.regs frontier ∧
       MemInv s₂ ∧ (res = 0 ∨ res = 1) ∧
       (res = 1 ↔ extract s₂.mem ∈ E) ∧
       extract s₂.mem = extract s₁.mem)) :
    let flagReg : Fin r := tmp (Fin.castAdd (n + 1) 0)
    let obs : Data r → α := fun y => extract y.mem
    let Inv : Data r → Prop := fun z' =>
      z'.regs frontier = x.regs frontier ∧
      (∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) → z'.regs i = x.regs i) ∧
      MemInv (memoryState frontier z')
    ∃ ν : PMF (Data r),
      ExecCodeDistBounded w (x.regs frontier) (emitT frontier src tmp) z ν
        ((C * (seedBits * 7 + budget + 1 + 1) : ℕ) : ℝ≥0∞) ∧
      ν.map obs = PMF.uniformOfFintype α ∧
      (∀ y ∈ ν.support, y.Bounded w ∧ y.regs oneReg = 1 ∧
        (y.regs flagReg = 0 ∨ y.regs flagReg = 1) ∧
        (y.regs flagReg = 1 ↔ obs y ∈ E) ∧
        (y.regs flagReg = 0 → Inv y) ∧
        (y.regs flagReg = 1 → Inv y ∧ obs y ∈ E)) := by
  intro flagReg obs Inv
  let sb : SampleBitEnv := { streamBase := streamBase, w := w, oneConst := 1 }
  set sz := memoryState frontier z
  have hfr_sz : streamBase + packedWords totalBits 1 w ≤ sz.frontier := hfr_st.trans_eq hfrz.symm
  have hsb_sup := sampleBitsLoop_support (w := w) (env := sb) rfl seedBits
    seedBitOff sz (wellFormed_memoryState hzb) hseed_bd hfr_sz
  obtain ⟨hlaw_z, _, hb_z⟩ := htrial_law z hzb
    (funext fun i => (if hi : src i = frontier then
        (congrArg z.regs hi).trans (hfrz.trans (congrArg x.regs hi.symm))
      else hregz (src i) hi (hso i) fun j' h => (hdisj i j') h.symm).trans (congrFun hin i))
    (htrial_pre sz ⟨totalBits, rfl, hseed_bd, hfit_tb, hfr_sz⟩
      fun a s₁ hs => ⟨(hstep_sup a s₁ hs).1, (hstep_sup a s₁ hs).2.2.1⟩)
    (htrial_eq ▸ StateTransitionSpec.DemonicValid.bind (sampleBitsLoopGenProg_apply .. ▸ hsb_sup.1)
      fun a s₁ _ hrun₁ => by
        rw [RandomizedSpec.demonicValid_liftRight_iff,
          StateTransitionSpec.toRandomized_demonicValid_iff,
          (Memory.spec w).demonicValid_iff_validHistory_runClient]
        exact (hstep_sup a s₁
          ((Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁)).2.1)
  have hL : pathMax (trialProg d) (fun _ s' => s'.frontier) sz ≤ x.regs frontier :=
    (pathMax_le_iff (w := w)).mpr fun _ s' hs' => by
      rw [htrial_eq, seedSample_run_eq, PMF.mem_support_map_iff] at hs'
      obtain ⟨⟨a₁, s₁⟩, hsup₁, hpeq⟩ := hs'
      obtain ⟨_, _, _, hs2_fr, _⟩ := hstep_sup a₁ s₁ (by rwa [sampleBitsLoopGenProg_apply])
      exact (congrArg (fun p => p.2.frontier) hpeq).symm.le.trans_eq hs2_fr
  obtain ⟨ν, hex, hsupp, hmap⟩ :=
    execCodeDistBounded_of_execRandLaw hzb hlaw_z (hb_z.mono_bound hL)
  rw [htrial_eq, seedSample_run_eq, PMF.map_comp] at hmap
  have hobs := congrArg (PMF.map fun p : (Fin 1 → ℕ) × Memory.State => extract p.2.mem) hmap
  rw [PMF.map_comp, PMF.map_comp] at hobs
  refine ⟨ν, hex, (hobs.trans (Cslib.Probability.PMF.map_congr_on_support _ _
    (fun p : ℕ × Memory.State => extract p.2.mem) fun ⟨a, s₁⟩ hs₁ => by
      obtain ⟨_, _, _, _, _, _, _, heq⟩ := hstep_sup a s₁ (by rwa [sampleBitsLoopGenProg_apply])
      exact heq)).trans hsamp_law, fun y hy => ?_⟩
  obtain ⟨hfr_y, hy_b⟩ := hsupp y hy
  have h0 : (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)), memoryState frontier y) ∈
      (ν.map fun y : Data r => (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)),
        memoryState frontier y)).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
  rw [hmap] at h0
  obtain ⟨⟨a₁, s₁⟩, hsup₁, hpeq⟩ := (PMF.mem_support_map_iff _ _ _).mp h0
  have hres_eq : y.regs flagReg = (Memory.spec 0).clientResult s₁ (checkProg env) :=
    (congrFun (congrArg Prod.fst hpeq) 0).symm
  have hmem_eq : memoryState frontier y = (Memory.spec 0).clientState s₁ (checkProg env) :=
    (congrArg Prod.snd hpeq).symm
  obtain ⟨_, _, _, hs2_fr, hs2_inv, hs2_01, hs2_iff, _⟩ :=
    hstep_sup a₁ s₁ (by rwa [sampleBitsLoopGenProg_apply])
  have hInv_y : Inv y := ⟨(congrArg Memory.State.frontier hmem_eq).trans hs2_fr,
    fun i hif hio htmp' => (hfr_y i hif htmp').trans (hregz i hif hio htmp'), hmem_eq ▸ hs2_inv⟩
  have hy_iff : y.regs flagReg = 1 ↔ obs y ∈ E := by
    dsimp only [obs]
    rwa [hres_eq, show y.mem = _ from congrArg Memory.State.mem hmem_eq]
  exact ⟨hy_b, (hfr_y oneReg hof hto).trans hz_one, hres_eq ▸ hs2_01, hy_iff, fun _ => hInv_y,
    fun hy1 => ⟨hInv_y, hy_iff.mp hy1⟩⟩

/-- Compose `realizesRandBounded_sampleBitsLoopGen` with any zero-work deterministic
`RealizesBounded .exact` checker over a `(k + 3 + 1 + 1)`-word trial input record encoded as
`(env, sb, seedBitOff, seedBits)`. -/
theorem realizesRandBounded_sampleBits_then_check {D CEnv : Type} {k : ℕ}
    (encD : D ↪ (Fin (k + 3 + 1 + 1) → ℕ)) (encEnv : CEnv ↪ (Fin k → ℕ))
    (getEnv : D → CEnv) (getSb : D → SampleBitEnv) (getOff getBits : D → ℕ)
    (henc : ∀ d, encD d =
      appendWords (appendWords (appendWords encEnv encSampleBitEnv) wordWords) wordWords
        (((getEnv d, getSb d), getOff d), getBits d))
    {checkProg : CEnv → Memory.Prog ℕ} {CheckPre : ℕ → CEnv → Memory.State → Prop}
    (budget : CEnv → ℕ)
    (hcheck : RealizesBounded .exact checkProg encEnv (WordEncoding.encode (α := ℕ))
      CheckPre (fun _ _ => 0)) :
    RealizesRandBounded .exact
      (fun d => do
        let _ ← sampleBitsLoopGenProg ((getSb d, getOff d), getBits d)
        OracleComp.liftRight (checkProg (getEnv d)))
      encD (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        SampleBitsLoopPre w ((getSb d, getOff d), getBits d) s ∧
        ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
            (sampleBitsLoopGenProg ((getSb d, getOff d), getBits d)) s).support →
          CheckPre w (getEnv d) s' ∧ memoryCost (checkProg (getEnv d)) s' ≤ budget (getEnv d))
      (fun d _ => getBits d * 7 + budget (getEnv d) + 1)
      (fun d _ => getBits d) := by
  let ixSb : Fin (3 + 1 + 1) → Fin (k + 3 + 1 + 1) :=
    Fin.append
      (Fin.append (fun j : Fin 3 => Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd k j)))
        (fun j : Fin 1 => Fin.castAdd 1 (Fin.natAdd (k + 3) j)))
      (fun j : Fin 1 => Fin.natAdd (k + 3 + 1) j)
  have hs := realizesRandBounded_sampleBitsLoopGen.reindex
    (fun d => ((getSb d, getOff d), getBits d)) encD ixSb fun d => by
      change ∀ i : Fin (3 + 1 + 1),
        appendWords (appendWords encSampleBitEnv wordWords) wordWords
          ((getSb d, getOff d), getBits d) i = encD d (ixSb i)
      refine Fin.addCases (Fin.addCases (fun j => ?sb) (fun j => ?off)) (fun j => ?bits)
      case sb => simp only [ixSb, henc, Fin.append_left, appendWords_castAdd, appendWords_natAdd]
      case off => simp only [ixSb, henc, Fin.append_left, Fin.append_right, appendWords_castAdd,
        appendWords_natAdd]
      case bits => simp only [ixSb, henc, Fin.append_right, appendWords_natAdd]
  have hc := (hcheck.reindex (fun p : D × ℕ => getEnv p.1)
    (appendWords encD wordWords)
    (fun j : Fin k => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 3 j))))
    fun ⟨d, a⟩ j => by
      simp only [appendWords_castAdd, henc]).toRandBounded
  exact (hs.bind hc (fun d _ => budget (getEnv d)) (fun _ _ => 0)).consequence
    fun _ _ _ _ _ ⟨hs_pre, hq⟩ =>
      ⟨⟨hs_pre, fun a s' hm => ⟨(hq a s' hm).1, (hq a s' hm).2, le_rfl⟩⟩, le_rfl, le_rfl⟩

/-- Polymorphic frontier-bounded `Code .exact` `rejectionLoopCode` wrapper for `sampleBitsLoop`
followed by a deterministic membership checker for `E : Finset α`, given a uniform extraction law
and uniform mass at least `1 / 2` on `E` (nonemptiness of `E` is derived internally). -/
theorem sampleBits_rejectionLoop {α : Type*} [Fintype α] [Nonempty α]
    {D CEnv : Type} [WordEncoding D]
    {trialProg : D → ProbOracleComp Memory.Op.Result ℕ}
    {TrialPre : ℕ → D → Memory.State → Prop}
    {checkProg : CEnv → Memory.Prog ℕ}
    {CheckPre : ℕ → CEnv → Memory.State → Prop}
    {n C r w totalBits streamBase seedBitOff seedBits budget : ℕ}
    (emitT : Fin r → (Fin (WordEncoding.width D) → Fin r) →
      (Fin (1 + n + 1) → Fin r) → Code .exact r)
    (frontier oneReg : Fin r) (src : Fin (WordEncoding.width D) → Fin r)
    (tmp : Fin (1 + n + 1) → Fin r)
    (hdisj : ∀ i j', src i ≠ tmp j') (htf : tmp (Fin.castAdd (n + 1) 0) ≠ frontier)
    (hof : oneReg ≠ frontier) (hso : ∀ i, src i ≠ oneReg)
    (hto : ∀ j', tmp j' ≠ oneReg)
    (d : D) (env : CEnv) (x : Data r) (hx_b : x.Bounded w)
    (hin : x.regs ∘ src = WordEncoding.encode d)
    (htrial_eq : trialProg d = do
      let _ ← sampleBitsLoopGenProg
        (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff), seedBits)
      OracleComp.liftRight (checkProg env))
    (htrial_pre : ∀ s, SampleBitsLoopPre w
        (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff), seedBits) s →
      (∀ a s₁, (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
          (sampleBitsLoopGenProg
            (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff),
              seedBits)) s).support →
        CheckPre w env s₁ ∧ memoryCost (checkProg env) s₁ ≤ budget) →
      TrialPre w d s)
    (htrial_law : ∀ x' : Data r, x'.Bounded w → x'.regs ∘ src = WordEncoding.encode d →
      TrialPre w d (memoryState frontier x') →
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid (memoryState frontier x')
        (trialProg d) →
      ExecRandLaw w (emitT frontier src tmp) x'
        (fun y => ∀ i, i ≠ frontier → (∀ j', tmp j' ≠ i) → y.regs i = x'.regs i)
        (C * (seedBits * 7 + budget + 1 + 1)) seedBits
        (fun y => (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)), memoryState frontier y))
        (((Memory.spec w).toRandomized.withCoins.run (trialProg d)
          (memoryState frontier x')).map fun (a, s') => (WordEncoding.encode a, s')) ∧
      ∃ m, ExecRandBounded w
        (pathMax (trialProg d) (fun _ s' => s'.frontier) (memoryState frontier x'))
        (emitT frontier src tmp) x' m)
    (hseed_bd : seedBitOff + seedBits ≤ totalBits)
    (hfit_tb : Fits w (seedBitOff + seedBits))
    (hfr_st : streamBase + packedWords totalBits 1 w ≤ x.regs frontier)
    (extract : (ℕ → ℕ) → α) (E : Finset α)
    (hsamp_law : ∀ s₀ : Memory.State,
      (((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop { streamBase := streamBase, w := w, oneConst := 1 } seedBits seedBitOff)
        s₀).map fun p => extract p.2.mem) = PMF.uniformOfFintype α)
    (hp_half : (1 : ℝ≥0∞) / 2 ≤ (PMF.uniformOfFintype α).toOuterMeasure (E : Set α))
    (MemInv : Memory.State → Prop) (hmem_init : MemInv (memoryState frontier x))
    (hstep_sup : ∀ s₀ : Memory.State, Memory.WellFormed w s₀ → MemInv s₀ →
      s₀.frontier = x.regs frontier →
      ∀ a s₁, (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
          (sampleBitsLoopGenProg
            (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff), seedBits))
          s₀).support →
        CheckPre w env s₁ ∧
        (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ (checkProg env)) ∧
        memoryCost (checkProg env) s₁ ≤ budget ∧
        (let s₂ := (Memory.spec 0).clientState s₁ (checkProg env)
         let res := (Memory.spec 0).clientResult s₁ (checkProg env)
         s₂.frontier = x.regs frontier ∧
         MemInv s₂ ∧ (res = 0 ∨ res = 1) ∧
         (res = 1 ↔ extract s₂.mem ∈ E) ∧
         extract s₂.mem = extract s₁.mem)) :
    ∃ hE : E.Nonempty,
    ∃ μ : PMF (Data r),
      ExecCodeDistBounded w (x.regs frontier) (rejectionLoopCode (tmp (Fin.castAdd (n + 1) 0))
        oneReg (emitT frontier src tmp)) x μ
        ((2 * (C * (seedBits * 7 + budget + 1 + 1)) + 8 : ℕ) : ℝ≥0∞) ∧
      μ.map (fun y => extract y.mem) = PMF.uniformOfFinset E hE ∧
      ∀ y ∈ μ.support,
        y.Bounded w ∧
        y.regs frontier = x.regs frontier ∧
        (∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) → y.regs i = x.regs i) ∧
        MemInv (memoryState frontier y) ∧
        extract y.mem ∈ E := by
  have hE : E.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty,
      MeasureTheory.measure_empty] at hp_half
    exact not_lt_of_ge hp_half (by norm_num)
  have hset : (E : Set α) = {a | a ∈ E} :=
    Set.ext fun _ => by simp only [Finset.mem_coe, Set.mem_ofPred_eq]
  let flagReg : Fin r := tmp (Fin.castAdd (n + 1) 0)
  let Inv : Data r → Prop := fun z' =>
    z'.regs frontier = x.regs frontier ∧
    (∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) → z'.regs i = x.regs i) ∧
    MemInv (memoryState frontier z')
  have hreg_init {i : Fin r} (hio : i ≠ oneReg) (hif : i ≠ flagReg) :
      ((x.set flagReg 0).set oneReg 1).regs i = x.regs i := by
    rw [Data.set_regs, Function.update_of_ne hio, Data.set_regs, Function.update_of_ne hif]
  have hinit_I : Inv ((x.set flagReg 0).set oneReg 1) :=
    ⟨hreg_init hof.symm htf.symm,
      fun _ _ hio htmp' => hreg_init hio fun he => htmp' (Fin.castAdd (n + 1) 0) he.symm,
      (Memory.State.ext rfl (hreg_init hof.symm htf.symm) :
        memoryState frontier ((x.set flagReg 0).set oneReg 1) = memoryState frontier x) ▸ hmem_init⟩
  have hw_pos : 0 < w := pos_of_packedWords_le (wellFormed_memoryState hx_b) hfr_st
  obtain ⟨μ, hex_loop, hlaw_loop, hsup_loop⟩ := execCodeDistBounded_rejectionLoop (hto _) hw_pos hE
    (fun z hzb ⟨hfrz, hregz, hmz⟩ _ hz_one =>
      seedSample_hstep emitT frontier oneReg src tmp hso hdisj hof hto d env x z hzb hin
        htrial_eq htrial_pre htrial_law hseed_bd hfit_tb hfr_st extract E
        (hsamp_law (memoryState frontier z)) MemInv hfrz hregz hz_one
        (hstep_sup (memoryState frontier z) (wellFormed_memoryState hzb) hmz hfrz))
    (by rwa [← hset]) hx_b hinit_I
  refine ⟨hE, μ, hex_loop, hlaw_loop, fun y hy => ?_⟩
  obtain ⟨⟨⟨hfr_y, hreg_y, hmem_y⟩, hy_good⟩, hyb, _, _⟩ := hsup_loop y hy
  exact ⟨hyb, hfr_y, hreg_y, hmem_y, hy_good⟩

/-- Generic frontier-bounded `Code .exact` `rejectionLoopCode` wrapper for `sampleBitsLoop`
followed by a deterministic `IsGoodNodeSeed` checker at any tree level `ℓ`, given that at least
half of `P.NodeSeed ℓ` lies in `goodNodeSeeds P ℓ S_prim`. -/
theorem seedSample_rejectionLoop {P : TreeSchedule} {ℓ : ℕ} {D CEnv : Type} [WordEncoding D]
    {trialProg : D → ProbOracleComp Memory.Op.Result ℕ}
    {TrialPre : ℕ → D → Memory.State → Prop}
    {checkProg : CEnv → Memory.Prog ℕ}
    {CheckPre : ℕ → CEnv → Memory.State → Prop}
    {n C r w totalBits streamBase seedBitOff n_clmul budget : ℕ}
    (emitT : Fin r → (Fin (WordEncoding.width D) → Fin r) →
      (Fin (1 + n + 1) → Fin r) → Code .exact r)
    (frontier oneReg : Fin r) (src : Fin (WordEncoding.width D) → Fin r)
    (tmp : Fin (1 + n + 1) → Fin r)
    (hdisj : ∀ i j', src i ≠ tmp j') (htf : tmp (Fin.castAdd (n + 1) 0) ≠ frontier)
    (hof : oneReg ≠ frontier) (hso : ∀ i, src i ≠ oneReg)
    (hto : ∀ j', tmp j' ≠ oneReg)
    (d : D) (env : CEnv) (x : Data r) (hx_b : x.Bounded w)
    (hin : x.regs ∘ src = WordEncoding.encode d)
    (htrial_eq : trialProg d = do
      let _ ← sampleBitsLoopGenProg
        (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff), P.nodeHashSeedBits ℓ)
      OracleComp.liftRight (checkProg env))
    (htrial_pre : ∀ s, SampleBitsLoopPre w
        (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff),
          P.nodeHashSeedBits ℓ) s →
      (∀ a s₁, (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
          (sampleBitsLoopGenProg
            (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff),
              P.nodeHashSeedBits ℓ)) s).support →
        CheckPre w env s₁ ∧ memoryCost (checkProg env) s₁ ≤ budget) →
      TrialPre w d s)
    (htrial_law : ∀ x' : Data r, x'.Bounded w → x'.regs ∘ src = WordEncoding.encode d →
      TrialPre w d (memoryState frontier x') →
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid (memoryState frontier x')
        (trialProg d) →
      ExecRandLaw w (emitT frontier src tmp) x'
        (fun y => ∀ i, i ≠ frontier → (∀ j', tmp j' ≠ i) → y.regs i = x'.regs i)
        (C * (P.nodeHashSeedBits ℓ * 7 + budget + 1 + 1)) (P.nodeHashSeedBits ℓ)
        (fun y => (fun i : Fin 1 => y.regs (tmp (Fin.castAdd (n + 1) i)), memoryState frontier y))
        (((Memory.spec w).toRandomized.withCoins.run (trialProg d)
          (memoryState frontier x')).map fun (a, s') => (WordEncoding.encode a, s')) ∧
      ∃ m, ExecRandBounded w
        (pathMax (trialProg d) (fun _ s' => s'.frontier) (memoryState frontier x'))
        (emitT frontier src tmp) x' m)
    (hseed_bd : seedBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (hfit_tb : Fits w (seedBitOff + P.nodeHashSeedBits ℓ))
    (hfr_st : streamBase + packedWords totalBits 1 w ≤ x.regs frontier)
    (hcl_id : ℓ ≠ 0 → effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ)
      (P.idBits ℓ)) ≤ w)
    (hcl_rt : ℓ = 0 → ¬P.usesDoubleTabRouter 0 →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv 0) (P.branchBits 0)) ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ → P.branchBits ℓ ≤ w)
    (S_prim : Finset (P.PrimId ℓ))
    (hcard_half : Fintype.card (P.NodeSeed ℓ) ≤ 2 * #(goodNodeSeeds P ℓ S_prim))
    (MemInv : Memory.State → Prop) (hmem_init : MemInv (memoryState frontier x))
    (hstep_sup : ∀ s₀ : Memory.State, Memory.WellFormed w s₀ → MemInv s₀ →
      s₀.frontier = x.regs frontier →
      ∀ a s₁, (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
          (sampleBitsLoopGenProg
            (({ streamBase := streamBase, w := w, oneConst := 1 }, seedBitOff),
              P.nodeHashSeedBits ℓ)) s₀).support →
        CheckPre w env s₁ ∧
        (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ (checkProg env)) ∧
        memoryCost (checkProg env) s₁ ≤ budget ∧
        (let s₂ := (Memory.spec 0).clientState s₁ (checkProg env)
         let res := (Memory.spec 0).clientResult s₁ (checkProg env)
         s₂.frontier = x.regs frontier ∧
         MemInv s₂ ∧ (res = 0 ∨ res = 1) ∧
         (res = 1 ↔ P.IsGoodNodeSeed ℓ
           (extractNodeSeed P ℓ streamBase seedBitOff n_clmul w s₂.mem) S_prim) ∧
         extractNodeSeed P ℓ streamBase seedBitOff n_clmul w s₂.mem =
           extractNodeSeed P ℓ streamBase seedBitOff n_clmul w s₁.mem)) :
    ∃ hE : (goodNodeSeeds P ℓ S_prim).Nonempty,
    ∃ μ : PMF (Data r),
      ExecCodeDistBounded w (x.regs frontier) (rejectionLoopCode (tmp (Fin.castAdd (n + 1) 0))
        oneReg (emitT frontier src tmp)) x μ
        ((2 * (C * (P.nodeHashSeedBits ℓ * 7 + budget + 1 + 1)) + 8 : ℕ) : ℝ≥0∞) ∧
      μ.map (fun y => extractNodeSeed P ℓ streamBase seedBitOff n_clmul w y.mem) =
        PMF.uniformOfFinset (goodNodeSeeds P ℓ S_prim) hE ∧
      ∀ y ∈ μ.support,
        y.Bounded w ∧
        y.regs frontier = x.regs frontier ∧
        (∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) → y.regs i = x.regs i) ∧
        MemInv (memoryState frontier y) ∧
        P.IsGoodNodeSeed ℓ (extractNodeSeed P ℓ streamBase seedBitOff n_clmul w y.mem) S_prim := by
  classical
  have hcl_rt' : ℓ < P.depth → ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w := by
    intro hlt hnt
    rcases eq_or_ne ℓ 0 with rfl | h0
    · exact hcl_rt rfl hnt
    · dsimp only [effChunkBits, effLimbExp]
      have hstep := routerTrinomialStep_le_idComp P (Nat.pos_of_ne_zero h0) hlt
      exact (Nat.pow_le_pow_right (by decide)
        (Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans hstep⟩)).trans
        (hcl_id h0)
  have hb_dt' : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w := by
    intro hlt hdt
    obtain ⟨_, hcd1, hcd_le, _⟩ := DfsCoordSpec.routerSeedBits_dt_bounds P hdt
    have hrt_le : P.routerSeedBits ℓ ≤ P.nodeHashSeedBits ℓ := by
      rcases ℓ with _ | j
      · exact le_rfl
      · rw [nodeHashSeedBits_succ_lt_eq P hlt]
        exact Nat.le_add_left _ _
    have hcb_lt : FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) < w :=
      (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
        ((Nat.le_mul_of_pos_left (2 ^ _) hcd1).trans_lt
          (hfit_tb.of_le (hcd_le.trans (hrt_le.trans (Nat.le_add_left _ _)))))
    exact ⟨hcb_lt.le, hb_dt hlt hdt⟩
  obtain ⟨hE, μ, hex_loop, hlaw_loop, hsup_loop⟩ := sampleBits_rejectionLoop
    emitT frontier oneReg src tmp hdisj htf hof hso hto d env x hx_b hin
    htrial_eq htrial_pre htrial_law hseed_bd hfit_tb hfr_st
    (extractNodeSeed P ℓ streamBase seedBitOff n_clmul w) (goodNodeSeeds P ℓ S_prim)
    (fun _ => sampleNodeSeed_law P rfl rfl hcl_id hcl_rt' hb_dt')
    (uniform_goodNodeSeeds_ge_half hcard_half) MemInv hmem_init
    fun s₀ hwf₀ hm₀ hfr₀ a s₁ hs₁ => by
      obtain ⟨hpre, hvh, hcost, hs2_fr, hs2_inv, hs2_01, hs2_iff, hs2_eq⟩ :=
        hstep_sup s₀ hwf₀ hm₀ hfr₀ a s₁ hs₁
      refine ⟨hpre, hvh, hcost, hs2_fr, hs2_inv, hs2_01, ?_, hs2_eq⟩
      rw [goodNodeSeeds, Finset.mem_filter]
      exact hs2_iff.trans (and_iff_right (Finset.mem_univ _)).symm
  refine ⟨hE, μ, hex_loop, hlaw_loop, fun y hy => ?_⟩
  obtain ⟨hyb, hfr_y, hreg_y, hmem_y, hy_mem⟩ := hsup_loop y hy
  exact ⟨hyb, hfr_y, hreg_y, hmem_y, (Finset.mem_filter.mp hy_mem).2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
end
