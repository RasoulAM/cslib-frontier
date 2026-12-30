/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.TailedSpace
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.BlockDiv
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Random-swap seed, layout, encoding, and access plans

This module defines the seed, tape-length layout, bit-index involution, bijection between
`TailedSpace.State` and `SplitTape.State`, and eight-case masked read-modify-write planner for the
random-swap transformation of Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic
Dictionary with Subconstant Wasted Bits per Key* ([LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and
Appendix A, Algorithm 5]; [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17
and 38–40 / printed pp. 15–16 and 37–39).

## Formalization choices and deviations from Algorithm 5

* **Zero-based indexing and power-of-two thresholds:** Words, bits, and swap slots are zero-based
  (`slot i : Fin L_i`, avoiding the 1-based `(s_k + 1) mod L_k` wrap-around at `0`). Scales run
  over `0 ≤ i ≤ K` with `L_i = 2 ^ i + (thresh i).val ∈ [2 ^ i, 2 ^ (i + 1))`, and `scaleIdx`
  selects `k = if L_i < L then i else i - 1` at `i = min (Nat.log 2 L) K`.
* **Few-word threshold and `SmallTail`:** The threshold `L_r` ranges over
  `[wCell / 64, wCell / 32]` (instead of `[w / 20, w / 11)`), paired with `SmallTail` (instead of
  Definition 4.2's word-dominant interval). Here `192 ≤ wCell` guarantees `L_r ≥ 3` (hence `L ≥ 4`
  and `s_k ≠ s_k'` in the short-tail case `L > L_r` when `L ≤ 2 ^ K`), while `512 ≤ wCell`
  further ensures `L ≥ 9`, `L_k ≥ 4`, and `15 * L_r < wCell - 1`.
* **Atomic masked `rmwWord` for tail writes:** A single atomic masked `rmwWord` (weight `1`) lets a
  tail write (`idx = L`) preserve the upper `wCell - T` bits of `slot1` or `slot2` in one
  `SplitOp`, rather than using a separate read plus write as in [LiLiangYuZhou2024, Section 3.2].
* **Scope:** This module is purely combinatorial (no real numbers, probability mass functions, or
  Word-RAM instruction counts). Remaining open parts—resize operations, the `O(log² N)` seed-bit
  bound, Lemma 4.3(a)–(b) expected bounds, and Word-RAM instruction-count realization—are tracked in
  #5349.

## Main definitions

* `RmwPlan`, `RmwPlan.opCount`: single-access execution plan covering all eight swap cases (at most
  one masked word-tape access plus a contiguous slice `[bOff, bOff + bLen)` of extra bits).
* `RandomSwap.Seed`, `RandomSwap.Seed.equivSigma`, `RandomSwap.Seed.lrVal`,
  `RandomSwap.Seed.levelBound`, `RandomSwap.Seed.scaleIdx`, `RandomSwap.Seed.slot1`,
  `RandomSwap.Seed.slot2`: finite, nonempty random-swap seed and derived scale/slot selectors.
* `RandomSwap.isShort`, `RandomSwap.wordLen`, `RandomSwap.bitLen`, `RandomSwap.ValidLen`,
  `RandomSwap.ResizeStep`: short-tail predicate, seed-determined tape lengths, and admissible
  length/resize predicates.
* `RandomSwap.swapWord`, `RandomSwap.swapIdx`, `RandomSwap.encode`, `RandomSwap.decode`,
  `RandomSwap.Inv`: bit-index involution, encoding, total decoding, and refinement invariant.
* `RandomSwap.rmwPlan`, `RandomSwap.rmwCount`, `RandomSwap.execRmwPlan`,
  `RandomSwap.planHits`: eight-case access planner, weighted access count, split-tape client,
  and targeted flat-bit predicate.

## Main results

* `RandomSwap.Seed.lrVal_bounds`, `RandomSwap.Seed.levelBound_bounds`,
  `RandomSwap.Seed.scaleIdx_lt`, `RandomSwap.Seed.levelBound_scaleIdx_lt`,
  `RandomSwap.Seed.le_levelBound_scaleIdx_succ`, `RandomSwap.Seed.lt_four_mul_levelBound_scaleIdx`,
  `RandomSwap.Seed.four_le_levelBound_scaleIdx`, `RandomSwap.Seed.scaleIdx_ne_succ_iff`,
  `RandomSwap.Seed.slot1_lt_pred`, `RandomSwap.Seed.slot2_lt_pred`,
  `RandomSwap.Seed.slot1_ne_slot2`: threshold bounds, bracketing, crossing characterization, and
  slot distinctness.
* `RandomSwap.mul_wordLen_add_bitLen`, `RandomSwap.bitLen_lt`, `RandomSwap.bitLen_le_mul`,
  `RandomSwap.nine_le_div_of_isShort`, `RandomSwap.slots_lt_wordLen`,
  `RandomSwap.isShort_wrap_of_tail_pred`, `RandomSwap.ResizeStep.symm`,
  `RandomSwap.ResizeStep.div_diff_le_one`, `RandomSwap.wordLen_diff_le_one`: exact bit
  conservation, extra-bit and slot bounds, tail-wrap transition, and unit step bounds.
* `RandomSwap.swapIdx_involutive`, `RandomSwap.swapIdx_lt`, `RandomSwap.decode_encode`,
  `RandomSwap.encode_decode`, `RandomSwap.inv_encode`, `RandomSwap.word_encode_not_short`,
  `RandomSwap.extraBit_encode_not_short`, `RandomSwap.word_encode_short`,
  `RandomSwap.extraBit_encode_short`: involution, bijection round-trips, and cell-level layout.
* `RandomSwap.rmwPlan_bounds`, `RandomSwap.rmwCount_le_indicator`, `RandomSwap.execRmwPlan_cost`,
  `RandomSwap.execRmwPlan_flat`, `RandomSwap.execRmwPlan_spec`: access-plan bounds, indicator
  bound, cost, flat-bit semantics, and correctness.

## Implementation notes

* `RandomSwap.decode_bitLen`, `RandomSwap.encode_totalBits`: thin interface lemmas (`rfl` or
  direct unfolding to `mul_wordLen_add_bitLen`).
* `RandomSwap.wordLen_short`, `RandomSwap.wordLen_not_short`, `RandomSwap.flatBit_encode`,
  `RandomSwap.testBit_encode_word`, `RandomSwap.step_rmwWord_totalBits`: thin encoding and
  `rmwWord` length helpers shared with the random-swap resize and refinement modules.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct

open Cslib.WordRAM (Fits)

/-- Execution plan for one `TailedOp.rmw` translated onto a `SplitTape`: optionally one masked
word-tape access at `wIdx` restricted to `wMask`, plus `bLen` consecutive bit-tape accesses starting
at `bOff` supplying the low `bLen` bits of the logical slot. -/
structure RmwPlan where
  /-- Whether the plan issues a word-tape access. -/
  hasWord : Bool
  /-- Word-tape index accessed when `hasWord = true`. -/
  wIdx : ℕ
  /-- Bitmask selecting the logical-slot bits stored in word `wIdx`. -/
  wMask : ℕ
  /-- Starting bit-tape index for the low `bLen` bits of the logical slot. -/
  bOff : ℕ
  /-- Number of low bits of the logical slot stored consecutively on the bit tape. -/
  bLen : ℕ
  deriving DecidableEq, Repr

/-- Number of weighted `SplitOp` accesses issued by `pl`. -/
@[expose] def RmwPlan.opCount (pl : RmwPlan) : ℕ :=
  pl.hasWord.toNat + pl.bLen

namespace RandomSwap

/-! ## Seed, scale indices, and swap slots -/

/-- Random seed for Algorithm 5 of [LiLiangYuZhou2024, Appendix A] at cell width `wCell` and
maximum scale `K`. Nonempty and finite for every `wCell` and `K`. -/
structure Seed (wCell K : ℕ) where
  /-- Offset selecting `L_r = wCell / 64 + lr.val` in `[wCell / 64, wCell / 32]`. -/
  lr : Fin (wCell / 32 - wCell / 64 + 1)
  /-- Short-tail cutoff in `[0, wCell - 2]` (clamped to `Fin 1` when `wCell ≤ 1`). -/
  a : Fin (max (wCell - 1) 1)
  /-- Per-scale offset selecting `L_i = 2 ^ i + (thresh i).val` in `[2 ^ i, 2 ^ (i + 1))`. -/
  thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val)
  /-- Per-scale zero-based swap slot `s_i` in `Fin L_i`. -/
  slot : (i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)

namespace Seed

/-- Equivalence unpacking `Seed wCell K` into a product and dependent sigma pair. -/
@[expose] def equivSigma (wCell K : ℕ) :
    Seed wCell K ≃
      Fin (wCell / 32 - wCell / 64 + 1) ×
        Fin (max (wCell - 1) 1) ×
        (Σ thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val),
          (i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)) where
  toFun sd := (sd.lr, sd.a, ⟨sd.thresh, sd.slot⟩)
  invFun := fun ⟨lr, a, ⟨thresh, slot⟩⟩ => ⟨lr, a, thresh, slot⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl

instance instDecidableEq (wCell K : ℕ) : DecidableEq (Seed wCell K) :=
  (equivSigma wCell K).decidableEq

instance instFintype (wCell K : ℕ) : Fintype (Seed wCell K) :=
  Fintype.ofEquiv _ (equivSigma wCell K).symm

instance instInhabited (wCell K : ℕ) : Inhabited (Seed wCell K) :=
  ⟨⟨⟨0, Nat.succ_pos _⟩,
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩,
    fun i => ⟨0, Nat.two_pow_pos i.val⟩,
    fun i => ⟨0, Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (Nat.le_add_right _ _)⟩⟩⟩

/-- Few-word threshold `L_r = wCell / 64 + sd.lr.val`. -/
@[expose] def lrVal {wCell K : ℕ} (sd : Seed wCell K) : ℕ :=
  wCell / 64 + sd.lr.val

/-- Scale threshold `L_i = 2 ^ i + (sd.thresh i).val`. -/
@[expose] def levelBound {wCell K : ℕ} (sd : Seed wCell K) (i : Fin (K + 1)) : ℕ :=
  2 ^ i.val + (sd.thresh i).val

/-- Active scale index `k` for complete-word count `L`: with `i = min (Nat.log 2 L) K`, returns `i`
when `L_i < L` and `i - 1` otherwise. -/
@[expose] def scaleIdx {wCell K : ℕ} (sd : Seed wCell K) (L : ℕ) : Fin (K + 1) :=
  let i : Fin (K + 1) := ⟨min (Nat.log 2 L) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  if sd.levelBound i < L then i
  else ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Primary zero-based swap slot `s_k` for complete-word count `L`. -/
@[expose] def slot1 {wCell K : ℕ} (sd : Seed wCell K) (L : ℕ) : ℕ :=
  (sd.slot (sd.scaleIdx L)).val

/-- Secondary zero-based swap slot `s_k' = (s_k + 1) % L_k` for complete-word count `L`. -/
@[expose] def slot2 {wCell K : ℕ} (sd : Seed wCell K) (L : ℕ) : ℕ :=
  (sd.slot1 L + 1) % sd.levelBound (sd.scaleIdx L)

/-- `sd.lrVal` lies in `[wCell / 64, wCell / 32]`. -/
theorem lrVal_bounds {wCell K : ℕ} (sd : Seed wCell K) :
    wCell / 64 ≤ sd.lrVal ∧ sd.lrVal ≤ wCell / 32 := by
  have h := sd.lr.isLt
  dsimp only [lrVal]
  omega

/-- Each scale threshold `L_i` lies in `[2 ^ i, 2 ^ (i + 1))`. -/
theorem levelBound_bounds {wCell K : ℕ} (sd : Seed wCell K) (i : Fin (K + 1)) :
    2 ^ i.val ≤ sd.levelBound i ∧ sd.levelBound i < 2 ^ (i.val + 1) := by
  have h := (sd.thresh i).isLt
  dsimp only [levelBound]
  rw [Nat.pow_succ]
  omega

private def scaleCand (K L : ℕ) : Fin (K + 1) :=
  ⟨min (Nat.log 2 L) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem scaleCand_val {K L : ℕ} (hhi : L ≤ 2 ^ K) :
    (scaleCand K L).val = Nat.log 2 L :=
  Nat.min_eq_left ((Nat.log_mono_right hhi).trans_eq (Nat.log_pow Nat.one_lt_two K))

private theorem scaleIdx_eq_of_lt {wCell K L : ℕ} (sd : Seed wCell K)
    (hlt : sd.levelBound (scaleCand K L) < L) :
    sd.scaleIdx L = scaleCand K L :=
  ite_eq_left hlt

private theorem scaleIdx_eq_of_not_lt {wCell K L : ℕ} (sd : Seed wCell K)
    (hlt : ¬ sd.levelBound (scaleCand K L) < L) :
    sd.scaleIdx L = ⟨(scaleCand K L).val - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (scaleCand K L).isLt⟩ :=
  ite_eq_right hlt

/-- For `2 ≤ L ≤ 2 ^ K`, the active scale index satisfies `k < K`. -/
theorem scaleIdx_lt {wCell K L : ℕ} (sd : Seed wCell K)
    (hlo : 2 ≤ L) (hhi : L ≤ 2 ^ K) : (sd.scaleIdx L).val < K := by
  by_cases hlt : sd.levelBound (scaleCand K L) < L
  · rw [scaleIdx_eq_of_lt sd hlt]
    by_contra hge
    have hmin := scaleCand_val hhi
    have heq : (scaleCand K L).val = K := by omega
    have hpow := (sd.levelBound_bounds (scaleCand K L)).1
    have hp2 : 2 ^ (scaleCand K L).val = 2 ^ K := congrArg (2 ^ ·) heq
    omega
  · rw [scaleIdx_eq_of_not_lt sd hlt]
    dsimp only
    have h1 : 1 ≤ Nat.log 2 L :=
      (Nat.log_pow Nat.one_lt_two 1).symm.le.trans (Nat.log_mono_right hlo)
    have hmin := scaleCand_val hhi
    have hle : (scaleCand K L).val ≤ K := Nat.min_le_right _ _
    omega

/-- For `2 ≤ L`, `L_k < L`. -/
theorem levelBound_scaleIdx_lt {wCell K L : ℕ} (sd : Seed wCell K)
    (hlo : 2 ≤ L) : sd.levelBound (sd.scaleIdx L) < L := by
  by_cases hlt : sd.levelBound (scaleCand K L) < L
  · rw [scaleIdx_eq_of_lt sd hlt]
    exact hlt
  · rw [scaleIdx_eq_of_not_lt sd hlt]
    have h0 : 1 ≤ (scaleCand K L).val := by
      by_contra hlt0
      have hz : (scaleCand K L).val = 0 := by omega
      have hb := (sd.levelBound_bounds (scaleCand K L)).2
      rw [hz] at hb
      omega
    have hup := (sd.levelBound_bounds
      ⟨(scaleCand K L).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (scaleCand K L).isLt⟩).2
    dsimp only at hup
    have hpow2 : 2 ^ ((scaleCand K L).val - 1 + 1) = 2 ^ (scaleCand K L).val :=
      congrArg (2 ^ ·) (Nat.sub_add_cancel h0)
    rw [hpow2] at hup
    have hle : (scaleCand K L).val ≤ Nat.log 2 L := Nat.min_le_left _ _
    have hpow : 2 ^ (scaleCand K L).val ≤ 2 ^ Nat.log 2 L :=
      Nat.pow_le_pow_right Nat.two_pos hle
    have hlog : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
    omega

/-- For `2 ≤ L ≤ 2 ^ K`, `L ≤ L_{k + 1}`. -/
theorem le_levelBound_scaleIdx_succ {wCell K L : ℕ} (sd : Seed wCell K)
    (hlo : 2 ≤ L) (hhi : L ≤ 2 ^ K) :
    L ≤ sd.levelBound ⟨(sd.scaleIdx L).val + 1,
      Nat.add_lt_add_right (sd.scaleIdx_lt hlo hhi) 1⟩ := by
  by_cases hlt : sd.levelBound (scaleCand K L) < L
  · have hval : (sd.scaleIdx L).val = Nat.log 2 L := by
      rw [scaleIdx_eq_of_lt sd hlt, scaleCand_val hhi]
    have hdn := (sd.levelBound_bounds ⟨(sd.scaleIdx L).val + 1,
      Nat.add_lt_add_right (sd.scaleIdx_lt hlo hhi) 1⟩).1
    dsimp only at hdn
    have h2 : 2 ^ (Nat.log 2 L + 1) ≤ 2 ^ ((sd.scaleIdx L).val + 1) := by rw [hval]
    have hpow : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
    omega
  · have hidx : (⟨(sd.scaleIdx L).val + 1,
        Nat.add_lt_add_right (sd.scaleIdx_lt hlo hhi) 1⟩ : Fin (K + 1)) = scaleCand K L := by
      apply Fin.ext
      dsimp only
      rw [scaleIdx_eq_of_not_lt sd hlt]
      dsimp only
      have h1 : 1 ≤ (scaleCand K L).val := by
        rw [scaleCand_val hhi]
        exact (Nat.log_pow Nat.one_lt_two 1).symm.le.trans (Nat.log_mono_right hlo)
      omega
    rw [hidx]
    omega

/-- For `L ≤ 2 ^ K`, `L < 4 * L_k`. -/
theorem lt_four_mul_levelBound_scaleIdx {wCell K L : ℕ} (sd : Seed wCell K)
    (hhi : L ≤ 2 ^ K) : L < 4 * sd.levelBound (sd.scaleIdx L) := by
  have hdn := (sd.levelBound_bounds (sd.scaleIdx L)).1
  have hpos : 1 ≤ 2 ^ (sd.scaleIdx L).val := Nat.one_le_two_pow
  by_cases hlo : 2 ≤ L
  · have hle := sd.le_levelBound_scaleIdx_succ hlo hhi
    have hup := (sd.levelBound_bounds
      ⟨(sd.scaleIdx L).val + 1, Nat.add_lt_add_right (sd.scaleIdx_lt hlo hhi) 1⟩).2
    dsimp only at hup
    rw [Nat.pow_succ, Nat.pow_succ] at hup
    omega
  · omega

/-- For `8 ≤ L ≤ 2 ^ K`, `4 ≤ L_k`. -/
theorem four_le_levelBound_scaleIdx {wCell K L : ℕ} (sd : Seed wCell K)
    (hlo : 8 ≤ L) (hhi : L ≤ 2 ^ K) : 4 ≤ sd.levelBound (sd.scaleIdx L) := by
  have hmin := scaleCand_val hhi
  have h3 : 3 ≤ Nat.log 2 L :=
    (Nat.log_pow Nat.one_lt_two 3).symm.le.trans (Nat.log_mono_right hlo)
  have hval : 2 ≤ (sd.scaleIdx L).val := by
    by_cases hlt : sd.levelBound (scaleCand K L) < L
    · rw [scaleIdx_eq_of_lt sd hlt]
      omega
    · rw [scaleIdx_eq_of_not_lt sd hlt]
      dsimp only
      omega
  have hpow : 2 ^ 2 ≤ 2 ^ (sd.scaleIdx L).val := Nat.pow_le_pow_right Nat.two_pos hval
  have hdn := (sd.levelBound_bounds (sd.scaleIdx L)).1
  omega

private theorem scaleIdx_succ_of_cand_eq {wCell K L : ℕ} (sd : Seed wCell K)
    (heq : scaleCand K (L + 1) = scaleCand K L) :
    sd.scaleIdx (L + 1) = if sd.levelBound (scaleCand K L) < L + 1 then scaleCand K L
      else ⟨(scaleCand K L).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (scaleCand K L).isLt⟩ := by
  have hsc : sd.scaleIdx (L + 1) = if sd.levelBound (scaleCand K (L + 1)) < L + 1 then
      scaleCand K (L + 1)
    else ⟨(scaleCand K (L + 1)).val - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (scaleCand K (L + 1)).isLt⟩ := rfl
  rw [hsc, heq]

private theorem scaleIdx_succ_eq {wCell K : ℕ} (sd : Seed wCell K) (L : ℕ) :
    sd.scaleIdx (L + 1) = if sd.levelBound (scaleCand K L) < L + 1 then scaleCand K L
      else ⟨(scaleCand K L).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (scaleCand K L).isLt⟩ := by
  by_cases hpow : L + 1 < 2 ^ (Nat.log 2 L + 1)
  · have hlt_log : Nat.log 2 (L + 1) < Nat.log 2 L + 1 :=
      (Nat.log_lt_iff_lt_pow Nat.one_lt_two (Nat.succ_ne_zero L)).mpr hpow
    have hle_log : Nat.log 2 L ≤ Nat.log 2 (L + 1) := Nat.log_mono_right (Nat.le_succ L)
    exact scaleIdx_succ_of_cand_eq sd (Fin.ext (by
      dsimp only [scaleCand]
      omega))
  · have hlt_self : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
    have heq_pow : L + 1 = 2 ^ (Nat.log 2 L + 1) := by omega
    have heq_log : Nat.log 2 (L + 1) = Nat.log 2 L + 1 := by
      rw [heq_pow, Nat.log_pow Nat.one_lt_two]
    by_cases hK : Nat.log 2 L + 1 ≤ K
    · have hp : L + 1 ≤ 2 ^ K := heq_pow.symm ▸ Nat.pow_le_pow_right Nat.two_pos hK
      have hmin₀ := scaleCand_val (Nat.le_trans (Nat.le_succ L) hp)
      have hmin₁ := scaleCand_val hp
      have hdn₁ : L + 1 ≤ sd.levelBound (scaleCand K (L + 1)) := by
        have hb := (sd.levelBound_bounds (scaleCand K (L + 1))).1
        rw [hmin₁, heq_log, ← heq_pow] at hb
        exact hb
      have hup₀ : sd.levelBound (scaleCand K L) < L + 1 := by
        have hb := (sd.levelBound_bounds (scaleCand K L)).2
        rw [hmin₀, ← heq_pow] at hb
        exact hb
      rw [scaleIdx_eq_of_not_lt sd (by omega), ite_eq_left hup₀]
      apply Fin.ext
      dsimp only
      omega
    · exact scaleIdx_succ_of_cand_eq sd (Fin.ext (by
        dsimp only [scaleCand]
        rw [heq_log]
        omega))

/-- Stepping from `L` to `L + 1` for `2 ≤ L` changes `scaleIdx` iff `L_{min (log₂ L) K} = L` (which
equals `L_{log₂ L}` when `L ≤ 2 ^ K`). -/
theorem scaleIdx_ne_succ_iff {wCell K L : ℕ} (sd : Seed wCell K) (hlo : 2 ≤ L) :
    sd.scaleIdx L ≠ sd.scaleIdx (L + 1) ↔
      sd.levelBound ⟨min (Nat.log 2 L) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = L := by
  rw [scaleIdx_succ_eq sd L]
  change _ ↔ sd.levelBound (scaleCand K L) = L
  by_cases hlt : sd.levelBound (scaleCand K L) < L
  · rw [scaleIdx_eq_of_lt sd hlt, ite_eq_left (by omega : sd.levelBound (scaleCand K L) < L + 1)]
    exact ⟨fun h => absurd rfl h, fun h => by omega⟩
  · rw [scaleIdx_eq_of_not_lt sd hlt]
    have h1 : 1 ≤ (scaleCand K L).val := by
      by_contra hlt0
      have hz : (scaleCand K L).val = 0 := by omega
      have hb := (sd.levelBound_bounds (scaleCand K L)).2
      rw [hz] at hb
      omega
    by_cases hlt1 : sd.levelBound (scaleCand K L) < L + 1
    · rw [ite_eq_left hlt1]
      refine ⟨fun _ => by omega, fun _ heq => ?_⟩
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · rw [ite_eq_right hlt1]
      exact ⟨fun h => absurd rfl h, fun h => by omega⟩

/-- For `2 ≤ L`, the primary swap slot is strictly below `L - 1`. -/
theorem slot1_lt_pred {wCell K L : ℕ} (sd : Seed wCell K) (hlo : 2 ≤ L) :
    sd.slot1 L < L - 1 := by
  have hs : sd.slot1 L < sd.levelBound (sd.scaleIdx L) := (sd.slot (sd.scaleIdx L)).isLt
  have hk := sd.levelBound_scaleIdx_lt hlo
  omega

/-- For `2 ≤ L`, the secondary swap slot is strictly below `L - 1`. -/
theorem slot2_lt_pred {wCell K L : ℕ} (sd : Seed wCell K) (hlo : 2 ≤ L) :
    sd.slot2 L < L - 1 := by
  have hpos : 0 < sd.levelBound (sd.scaleIdx L) :=
    Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (sd.levelBound_bounds _).1
  have hs : sd.slot2 L < sd.levelBound (sd.scaleIdx L) := Nat.mod_lt _ hpos
  have hk := sd.levelBound_scaleIdx_lt hlo
  omega

/-- For `4 ≤ L ≤ 2 ^ K`, the two swap slots are distinct (`s_k ≠ (s_k + 1) % L_k`). -/
theorem slot1_ne_slot2 {wCell K L : ℕ} (sd : Seed wCell K)
    (hlo : 4 ≤ L) (hhi : L ≤ 2 ^ K) : sd.slot1 L ≠ sd.slot2 L := by
  have h4 := sd.lt_four_mul_levelBound_scaleIdx hhi
  have hs : sd.slot1 L < sd.levelBound (sd.scaleIdx L) := (sd.slot (sd.scaleIdx L)).isLt
  dsimp only [slot2]
  by_cases hlast : sd.slot1 L + 1 < sd.levelBound (sd.scaleIdx L)
  · rw [Nat.mod_eq_of_lt hlast]
    omega
  · have heq : sd.slot1 L + 1 = sd.levelBound (sd.scaleIdx L) := by omega
    rw [heq, Nat.mod_self]
    omega

end Seed

/-! ## Tape-length layout and admissibility predicates -/

/-- Whether an `M`-bit tape is in the short-tail case (`L > L_r` and `T ≤ a`). -/
@[expose] def isShort (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M : ℕ) : Bool :=
  decide (sd.lrVal < M / wCell ∧ M % wCell ≤ sd.a.val)

/-- Word-tape length `L_word` determined by `M` and `sd`. -/
@[expose] def wordLen (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M : ℕ) : ℕ :=
  if isShort wCell sd M then M / wCell - 1 else M / wCell

/-- Bit-tape length `L_bit` determined by `M` and `sd`. -/
@[expose] def bitLen (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M : ℕ) : ℕ :=
  if isShort wCell sd M then wCell + M % wCell else M % wCell

/-- Admissible bit length for random-swap encoding: `2 ≤ M / wCell ≤ 2 ^ K` and `SmallTail`. -/
@[expose] def ValidLen (wCell K M : ℕ) : Prop :=
  2 ≤ M / wCell ∧ M / wCell ≤ 2 ^ K ∧ SmallTail wCell M

/-- Single-step resize relation between `M` and `M'`: adding or removing `1` or `wCell` bits. -/
@[expose] def ResizeStep (wCell M M' : ℕ) : Prop :=
  M' = M + 1 ∨ M = M' + 1 ∨ M' = M + wCell ∨ M = M' + wCell

/-- Exact bit conservation `wCell * L_word + L_bit = M` in all three cases (Lemma 4.3 preamble; the
seed-size bound of part (c) is not proved here). -/
theorem mul_wordLen_add_bitLen (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M : ℕ) :
    wCell * wordLen wCell sd M + bitLen wCell sd M = M := by
  have hdm := Nat.div_add_mod M wCell
  dsimp only [wordLen, bitLen]
  by_cases hsh : isShort wCell sd M = true
  · have h : sd.lrVal < M / wCell ∧ M % wCell ≤ sd.a.val := of_decide_eq_true hsh
    have hpos : 1 ≤ M / wCell := by omega
    have hmul : wCell * (M / wCell - 1) + wCell = wCell * (M / wCell) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    simp only [ite_eq_left hsh]
    omega
  · simp only [ite_eq_right hsh]
    exact hdm

/-- For `1 ≤ wCell`, the bit-tape length is strictly below `2 * wCell`. -/
theorem bitLen_lt {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K) (M : ℕ) :
    bitLen wCell sd M < 2 * wCell := by
  have ht := Nat.mod_lt M hw
  dsimp only [bitLen]
  split_ifs <;> omega

/-- Under `SmallTail`, the bit-tape length is at most `128 * (M / wCell)`. -/
theorem bitLen_le_mul {wCell K M : ℕ} (sd : Seed wCell K)
    (hst : SmallTail wCell M) : bitLen wCell sd M ≤ 128 * (M / wCell) := by
  by_cases hw : 1 ≤ wCell
  · have ht := Nat.mod_lt M hw
    have hlr := (sd.lrVal_bounds).1
    dsimp only [bitLen]
    by_cases hsh : isShort wCell sd M = true
    · have h : sd.lrVal < M / wCell ∧ M % wCell ≤ sd.a.val := of_decide_eq_true hsh
      rw [ite_eq_left hsh]
      omega
    · rw [ite_eq_right hsh]
      by_cases hfew : M / wCell ≤ wCell / 32
      · have := hst hfew
        omega
      · omega
  · have h0 : wCell = 0 := by omega
    subst h0
    have hmod : M % 0 ≤ 15 * (M / 0) := hst (by rw [Nat.div_zero])
    rw [Nat.mod_zero] at hmod
    have hM0 : M = 0 := by omega
    subst hM0
    dsimp only [bitLen]
    rw [Nat.div_zero, Nat.mod_zero, Nat.mul_zero]
    split_ifs <;> exact Nat.zero_le _

/-- In the short-tail case at `512 ≤ wCell`, there are at least `9` complete words. -/
theorem nine_le_div_of_isShort {wCell K M : ℕ} (hw : 512 ≤ wCell) (sd : Seed wCell K)
    (hsh : isShort wCell sd M = true) : 9 ≤ M / wCell := by
  have h : sd.lrVal < M / wCell ∧ M % wCell ≤ sd.a.val := of_decide_eq_true hsh
  have hlr := (sd.lrVal_bounds).1
  omega

/-- For `2 ≤ M / wCell`, both swap slots are strictly below `wordLen wCell sd M`. -/
theorem slots_lt_wordLen {wCell K M : ℕ} (sd : Seed wCell K) (hlo : 2 ≤ M / wCell) :
    sd.slot1 (M / wCell) < wordLen wCell sd M ∧
      sd.slot2 (M / wCell) < wordLen wCell sd M := by
  have h1 := sd.slot1_lt_pred hlo
  have h2 := sd.slot2_lt_pred hlo
  dsimp only [wordLen]
  split_ifs <;> omega

/-- Under `SmallTail` and `2 ≤ wCell`, a tail of length `wCell - 1` is not in the short-tail case
(`isShort = false`) and appending one bit enters the short-tail case. -/
theorem isShort_wrap_of_tail_pred {wCell K M : ℕ} (hw : 2 ≤ wCell) (sd : Seed wCell K)
    (hst : SmallTail wCell M) (ht : M % wCell = wCell - 1) :
    isShort wCell sd M = false ∧ isShort wCell sd (M + 1) = true := by
  have ha : sd.a.val < wCell - 1 := sd.a.isLt.trans_eq (Nat.max_eq_left (by omega))
  obtain ⟨hdiv, hmod⟩ := Cslib.ForMathlib.Nat.div_mod_add_one_of_eq (by omega) ht
  have hlr : sd.lrVal < M / wCell + 1 := by
    by_contra hle
    have hlt : M / wCell < sd.lrVal := by omega
    have hlr_le : sd.lrVal ≤ wCell / 32 := sd.lrVal_bounds.2
    have htail := hst (by omega)
    omega
  refine ⟨?_, ?_⟩
  · dsimp only [isShort]
    exact decide_eq_false (by omega)
  · dsimp only [isShort]
    rw [hdiv, hmod]
    exact decide_eq_true ⟨hlr, Nat.zero_le _⟩

/-- `ResizeStep` is symmetric. -/
theorem ResizeStep.symm {wCell M M' : ℕ} (h : ResizeStep wCell M M') :
    ResizeStep wCell M' M := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem div_succ_le {wCell M : ℕ} (hw : 1 ≤ wCell) :
    M / wCell ≤ (M + 1) / wCell ∧ (M + 1) / wCell ≤ M / wCell + 1 := by
  refine ⟨Nat.div_le_div_right (Nat.le_succ M), ?_⟩
  have hle : M + 1 ≤ M + wCell := by omega
  exact (Nat.div_le_div_right hle).trans_eq (Nat.add_div_right M hw)

/-- A single resize step changes `M / wCell` by at most `1`. -/
theorem ResizeStep.div_diff_le_one {wCell M M' : ℕ} (h : ResizeStep wCell M M') :
    M / wCell ≤ M' / wCell + 1 ∧ M' / wCell ≤ M / wCell + 1 := by
  by_cases hw : 1 ≤ wCell
  · rcases h with rfl | rfl | rfl | rfl
    · have ⟨h1, h2⟩ := div_succ_le (M := M) hw
      exact ⟨by omega, h2⟩
    · have ⟨h1, h2⟩ := div_succ_le (M := M') hw
      exact ⟨h2, by omega⟩
    · rw [Nat.add_div_right M hw]
      exact ⟨by omega, le_rfl⟩
    · rw [Nat.add_div_right M' hw]
      exact ⟨le_rfl, by omega⟩
  · have h0 : wCell = 0 := by omega
    subst h0
    simp only [Nat.div_zero]
    exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _⟩

private theorem wordLen_succ_diff_le_one {wCell K M : ℕ} (sd : Seed wCell K) :
    wordLen wCell sd M ≤ wordLen wCell sd (M + 1) + 1 ∧
      wordLen wCell sd (M + 1) ≤ wordLen wCell sd M + 1 := by
  by_cases hw2 : 2 ≤ wCell
  · have hdm : wCell * (M / wCell) + M % wCell = M := Nat.div_add_mod M wCell
    have hm : M % wCell < wCell := Nat.mod_lt M (by omega)
    by_cases hwrap : M % wCell + 1 < wCell
    · have hdiv : (M + 1) / wCell = M / wCell := by
        have heq : M + 1 = M % wCell + 1 + wCell * (M / wCell) := by omega
        rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hwrap, Nat.zero_add]
      dsimp only [wordLen]
      rw [hdiv]
      generalize M / wCell = q
      split_ifs <;> omega
    · have hmod : M % wCell = wCell - 1 := by omega
      have hdiv := (Cslib.ForMathlib.Nat.div_mod_add_one_of_eq (by omega) hmod).1
      have ha : sd.a.val < wCell - 1 := sd.a.isLt.trans_eq (Nat.max_eq_left (by omega))
      have hsh : isShort wCell sd M = false := decide_eq_false (by omega)
      dsimp only [wordLen]
      rw [hsh, hdiv, ite_eq_right Bool.false_ne_true]
      generalize M / wCell = q
      split_ifs <;> omega
  · have hw01 : wCell = 0 ∨ wCell = 1 := by omega
    rcases hw01 with rfl | rfl
    · dsimp only [wordLen]
      simp only [Nat.div_zero]
      split_ifs <;> omega
    · dsimp only [wordLen]
      simp only [Nat.div_one, isShort, Nat.mod_one, Nat.zero_le, and_true]
      by_cases h0 : sd.lrVal < M
      · rw [ite_eq_left (decide_eq_true h0),
          ite_eq_left (decide_eq_true (by omega : sd.lrVal < M + 1))]
        omega
      · rw [ite_eq_right (decide_eq_false h0 ▸ Bool.false_ne_true)]
        by_cases h1 : sd.lrVal < M + 1
        · rw [ite_eq_left (decide_eq_true h1)]
          omega
        · rw [ite_eq_right (decide_eq_false h1 ▸ Bool.false_ne_true)]
          omega

private theorem wordLen_add_wCell_diff_le_one {wCell K M : ℕ} (sd : Seed wCell K) :
    wordLen wCell sd M ≤ wordLen wCell sd (M + wCell) + 1 ∧
      wordLen wCell sd (M + wCell) ≤ wordLen wCell sd M + 1 := by
  by_cases hw : 1 ≤ wCell
  · have hdiv : (M + wCell) / wCell = M / wCell + 1 := Nat.add_div_right M hw
    have hmod : (M + wCell) % wCell = M % wCell := Nat.add_mod_right M wCell
    dsimp only [wordLen]
    rw [hdiv]
    by_cases hsh : isShort wCell sd M = true
    · have h : sd.lrVal < M / wCell ∧ M % wCell ≤ sd.a.val := of_decide_eq_true hsh
      have hsh' : isShort wCell sd (M + wCell) = true := by
        dsimp only [isShort]
        rw [hdiv, hmod]
        exact decide_eq_true ⟨by omega, h.2⟩
      rw [ite_eq_left hsh, ite_eq_left hsh']
      generalize M / wCell = q
      omega
    · rw [ite_eq_right hsh]
      generalize M / wCell = q
      split_ifs <;> omega
  · have h0 : wCell = 0 := by omega
    subst h0
    rw [Nat.add_zero]
    exact ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- A single resize step changes `wordLen` by at most `1`. -/
theorem wordLen_diff_le_one {wCell K M M' : ℕ} (sd : Seed wCell K)
    (h : ResizeStep wCell M M') :
    wordLen wCell sd M ≤ wordLen wCell sd M' + 1 ∧
      wordLen wCell sd M' ≤ wordLen wCell sd M + 1 := by
  rcases h with rfl | rfl | rfl | rfl
  · exact wordLen_succ_diff_le_one sd
  · exact (wordLen_succ_diff_le_one sd).symm
  · exact wordLen_add_wCell_diff_le_one sd
  · exact (wordLen_add_wCell_diff_le_one sd).symm

/-! ## Bit-index involution, encoding, decoding, and invariant -/

/-- Word-index permutation of Algorithm 5 for slot `i` and intra-word bit offset `r`. -/
@[expose] def swapWord (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M i r : ℕ) : ℕ :=
  let L := M / wCell
  let T := M % wCell
  let s1 := sd.slot1 L
  if isShort wCell sd M then
    let s2 := sd.slot2 L
    if i = s1 then L - 1
    else if i = L - 1 then s1
    else if i = s2 ∧ r < T then L
    else if i = L ∧ r < T then s2
    else i
  else
    if i = s1 ∧ r < T then L
    else if i = L ∧ r < T then s1
    else i

/-- Flat bit-index involution of Algorithm 5, preserving `q % wCell`. -/
@[expose] def swapIdx (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M q : ℕ) : ℕ :=
  swapWord wCell sd M (q / wCell) (q % wCell) * wCell + q % wCell

/-- Encode a tailed space into a split tape of the exact same total bit length. -/
@[expose] def encode (wCell : ℕ) (hw : 1 ≤ wCell) {K : ℕ} (sd : Seed wCell K)
    (s : TailedSpace.State) : SplitTape.State wCell :=
  SplitTape.State.ofFlatBits wCell (wordLen wCell sd s.bitLen) (bitLen wCell sd s.bitLen)
    (bitLen_lt hw sd s.bitLen) (fun q => s.bit (swapIdx wCell sd s.bitLen q))

/-- Total abstraction function decoding any split-tape state back to a tailed space of length
`e.totalBits`. -/
@[expose] def decode (wCell : ℕ) {K : ℕ} (sd : Seed wCell K)
    (e : SplitTape.State wCell) : TailedSpace.State :=
  TailedSpace.State.ofBits e.totalBits (fun q => e.flatBit (swapIdx wCell sd e.totalBits q))

/-- Refinement invariant: `e.totalBits` satisfies `ValidLen` and both tape lengths match the
seed-determined layout of `e.totalBits`. -/
@[expose] def Inv (wCell K : ℕ) (sd : Seed wCell K) (e : SplitTape.State wCell) : Prop :=
  ValidLen wCell K e.totalBits ∧
    e.wordLen = wordLen wCell sd e.totalBits ∧
    e.bitLen = bitLen wCell sd e.totalBits

private theorem slot_le_zero_of_le_one {wCell K : ℕ} (sd : Seed wCell K) (L : ℕ)
    (hL : L ≤ 1) : sd.slot1 L = 0 ∧ sd.slot2 L = 0 := by
  have hlog : Nat.log 2 L = 0 := by
    rcases (by omega : L = 0 ∨ L = 1) with rfl | rfl
    · exact Nat.log_zero_right 2
    · exact Nat.log_one_right 2
  have hv : (sd.scaleIdx L).val = 0 := by
    dsimp only [Seed.scaleIdx]
    simp only [hlog, Nat.zero_min]
    split_ifs <;> rfl
  have hb := sd.levelBound_bounds (sd.scaleIdx L)
  rw [hv] at hb
  have hl1 : sd.levelBound (sd.scaleIdx L) = 1 := by omega
  have hs1 : sd.slot1 L = 0 := by
    have hlt := (sd.slot (sd.scaleIdx L)).isLt
    change sd.slot1 L < sd.levelBound (sd.scaleIdx L) at hlt
    omega
  have hs2 : sd.slot2 L = 0 := by
    dsimp only [Seed.slot2]
    rw [hs1, hl1]
  exact ⟨hs1, hs2⟩

private theorem swapWord_involutive {wCell K M : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hhi : M / wCell ≤ 2 ^ K) (i r : ℕ) :
    swapWord wCell sd M (swapWord wCell sd M i r) r = i := by
  by_cases hlo : 2 ≤ M / wCell
  · have hs1 : sd.slot1 (M / wCell) < M / wCell - 1 := sd.slot1_lt_pred hlo
    by_cases hsh : isShort wCell sd M = true
    · have hlr := sd.lrVal_bounds.1
      have h4 : 4 ≤ M / wCell := by
        have : sd.lrVal < M / wCell := (of_decide_eq_true hsh).1
        omega
      have hs2 : sd.slot2 (M / wCell) < M / wCell - 1 := sd.slot2_lt_pred hlo
      have hne : sd.slot1 (M / wCell) ≠ sd.slot2 (M / wCell) := sd.slot1_ne_slot2 h4 hhi
      dsimp only [swapWord]
      rw [ite_eq_left hsh]
      split_ifs <;> omega
    · dsimp only [swapWord]
      rw [ite_eq_right hsh]
      split_ifs <;> omega
  · have hlr := sd.lrVal_bounds.1
    have hsh : isShort wCell sd M = false := by
      dsimp only [isShort]
      exact decide_eq_false (by omega)
    have hs10 : sd.slot1 (M / wCell) = 0 := (slot_le_zero_of_le_one sd (M / wCell) (by omega)).1
    simp only [swapWord, hsh, Bool.false_eq_true, ↓reduceIte, hs10]
    split_ifs <;> omega

/-- `swapIdx` is an involution on `ℕ`. -/
theorem swapIdx_involutive {wCell K M : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hhi : M / wCell ≤ 2 ^ K) (q : ℕ) :
    swapIdx wCell sd M (swapIdx wCell sd M q) = q := by
  have hw0 : 0 < wCell := by omega
  have hr : q % wCell < wCell := Nat.mod_lt q hw0
  dsimp only [swapIdx]
  rw [Nat.mul_add_div_of_lt _ hr, Nat.mul_add_mod_of_lt hr,
    swapWord_involutive hw sd hhi, Nat.mul_comm, Nat.div_add_mod]

/-- `swapIdx` maps `[0, M)` into `[0, M)`. -/
theorem swapIdx_lt {wCell K M q : ℕ} (sd : Seed wCell K) (hq : q < M) :
    swapIdx wCell sd M q < M := by
  by_cases hw : 1 ≤ wCell
  · have hdm : wCell * (M / wCell) + M % wCell = M := Nat.div_add_mod M wCell
    have hr : q % wCell < wCell := Nat.mod_lt q hw
    have hqdm : wCell * (q / wCell) + q % wCell = q := Nat.div_add_mod q wCell
    have hqdiv : q / wCell < M / wCell ∨ (q / wCell = M / wCell ∧ q % wCell < M % wCell) := by
      by_cases hlt : q / wCell < M / wCell
      · exact Or.inl hlt
      · have hle : M / wCell ≤ q / wCell := Nat.le_of_not_lt hlt
        have heq : q / wCell = M / wCell := by
          by_contra hne
          have hgt : M / wCell + 1 ≤ q / wCell := by omega
          have hm := Nat.mul_le_mul_left wCell hgt
          rw [Nat.mul_add, Nat.mul_one] at hm
          have hmod := Nat.mod_lt M hw
          omega
        rw [heq] at hqdm
        exact Or.inr ⟨heq, by omega⟩
    have hsw : swapWord wCell sd M (q / wCell) (q % wCell) < M / wCell ∨
        (swapWord wCell sd M (q / wCell) (q % wCell) = M / wCell ∧ q % wCell < M % wCell) := by
      by_cases hlo : 2 ≤ M / wCell
      · have hs1 := sd.slot1_lt_pred hlo
        have hs2 := sd.slot2_lt_pred hlo
        dsimp only [swapWord]
        split_ifs <;> rcases hqdiv with h | ⟨h1, h2⟩ <;> omega
      · obtain ⟨hs1, hs2⟩ := slot_le_zero_of_le_one sd (M / wCell) (by omega)
        have hnz : M / wCell = 0 → isShort wCell sd M = false := fun h0 => by
          dsimp only [isShort]
          rw [h0]
          exact decide_eq_false (by omega)
        by_cases h0 : M / wCell = 0
        · rw [h0] at hs1 hs2 hqdiv
          simp only [swapWord, h0, hnz h0, Bool.false_eq_true, ↓reduceIte, hs1]
          split_ifs <;> rcases hqdiv with h | ⟨h1, h2⟩ <;> omega
        · have h1 : M / wCell = 1 :=
            Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlo)) (Nat.pos_of_ne_zero h0)
          rw [h1] at hs1 hs2 hqdiv
          simp only [swapWord, h1, hs1, hs2]
          split_ifs <;> rcases hqdiv with h | ⟨h1', h2⟩ <;> omega
    dsimp only [swapIdx]
    rcases hsw with hlt | ⟨heq, hrem⟩
    · have hm : (swapWord wCell sd M (q / wCell) (q % wCell) + 1) * wCell ≤ (M / wCell) * wCell :=
        Nat.mul_le_mul_right wCell hlt
      rw [Nat.add_one_mul, Nat.mul_comm (M / wCell) wCell] at hm
      omega
    · rw [heq, Nat.mul_comm (M / wCell) wCell]
      omega
  · have h0 : wCell = 0 := by omega
    subst h0
    dsimp only [swapIdx]
    rw [Nat.mul_zero, Nat.zero_add, Nat.mod_zero]
    exact hq

/-- Decoding preserves total bit length `wCell * e.wordLen + e.bitLen`. -/
@[simp] theorem decode_bitLen (wCell : ℕ) {K : ℕ} (sd : Seed wCell K)
    (e : SplitTape.State wCell) : (decode wCell sd e).bitLen = e.totalBits :=
  rfl

/-- Encoding preserves total bit length. -/
theorem encode_totalBits (wCell : ℕ) (hw : 1 ≤ wCell) {K : ℕ} (sd : Seed wCell K)
    (s : TailedSpace.State) : (encode wCell hw sd s).totalBits = s.bitLen :=
  mul_wordLen_add_bitLen wCell sd s.bitLen

/-- Flattened bit view of `encode` below `s.bitLen`. -/
theorem flatBit_encode {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) {q : ℕ} (hq : q < s.bitLen) :
    (encode wCell hw sd s).flatBit q = s.bit (swapIdx wCell sd s.bitLen q) := by
  dsimp only [encode]
  rw [SplitTape.State.flatBit_ofFlatBits, mul_wordLen_add_bitLen, ite_eq_left hq]

private theorem mul_add_lt_of_word {wCell lw lb i r : ℕ} (hi : i < lw) (hr : r < wCell) :
    i * wCell + r < wCell * lw + lb := by
  have hm := Nat.mul_le_mul_right wCell hi
  rw [Nat.add_one_mul, Nat.mul_comm lw wCell] at hm
  omega

/-- Decoding after encoding recovers `s`. -/
theorem decode_encode {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hhi : s.bitLen / wCell ≤ 2 ^ K) :
    decode wCell sd (encode wCell (by omega) sd s) = s := by
  refine TailedSpace.State.ext_bits (by rw [decode_bitLen, encode_totalBits]) fun q hq => ?_
  have hq' : q < s.bitLen := by
    rw [decode_bitLen, encode_totalBits] at hq
    exact hq
  dsimp only [decode]
  rw [TailedSpace.State.bit_ofBits, encode_totalBits, ite_eq_left hq',
    flatBit_encode (by omega) sd s (swapIdx_lt sd hq'), swapIdx_involutive hw sd hhi]

/-- Encoding after decoding recovers any split-tape state whose word-tape length matches the
seed-determined layout (the bit-tape length follows from `mul_wordLen_add_bitLen`). -/
theorem encode_decode {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (e : SplitTape.State wCell) (hhi : e.totalBits / wCell ≤ 2 ^ K)
    (hlw : e.wordLen = wordLen wCell sd e.totalBits) :
    encode wCell (by omega) sd (decode wCell sd e) = e := by
  have hlb : e.bitLen = bitLen wCell sd e.totalBits := by
    have hmul := mul_wordLen_add_bitLen wCell sd e.totalBits
    have htot : e.totalBits = wCell * e.wordLen + e.bitLen := rfl
    rw [← hlw] at hmul
    omega
  refine SplitTape.State.ext_flatBits hlw.symm hlb.symm fun q hq => ?_
  have hq' : q < e.totalBits := by
    rw [encode_totalBits, decode_bitLen] at hq
    exact hq
  rw [flatBit_encode (by omega) sd (decode wCell sd e) hq', decode_bitLen]
  dsimp only [decode]
  rw [TailedSpace.State.bit_ofBits, ite_eq_left (swapIdx_lt sd hq'),
    swapIdx_involutive hw sd hhi]

/-- Encoding any tailed space of admissible length satisfies `Inv`. -/
theorem inv_encode {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hv : ValidLen wCell K s.bitLen) :
    Inv wCell K sd (encode wCell hw sd s) := by
  have ht := encode_totalBits wCell hw sd s
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]
    exact hv
  · rw [ht]
    rfl
  · rw [ht]
    rfl

/-- Bit `r < wCell` of word `i < wordLen wCell sd s.bitLen` in `encode` equals
`s.bit (swapWord wCell sd s.bitLen i r * wCell + r)`. -/
theorem testBit_encode_word {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) {i r : ℕ} (hi : i < wordLen wCell sd s.bitLen) (hr : r < wCell) :
    ((encode wCell hw sd s).word i).testBit r =
      s.bit (swapWord wCell sd s.bitLen i r * wCell + r) := by
  have hq : i * wCell + r < s.bitLen := by
    rw [← mul_wordLen_add_bitLen wCell sd s.bitLen]
    exact mul_add_lt_of_word hi hr
  rw [← (encode wCell hw sd s).flatBit_word hi hr, flatBit_encode hw sd s hq]
  dsimp only [swapIdx]
  rw [Nat.mul_add_div_of_lt _ hr, Nat.mul_add_mod_of_lt hr]

/-- `wordLen` outside the short-tail case. -/
theorem wordLen_not_short {wCell K M : ℕ} (sd : Seed wCell K)
    (hsh : isShort wCell sd M = false) :
    wordLen wCell sd M = M / wCell := by
  dsimp only [wordLen]
  rw [ite_eq_right (hsh.symm ▸ Bool.false_ne_true)]

/-- `wordLen` in the short-tail case. -/
theorem wordLen_short {wCell K M : ℕ} (sd : Seed wCell K)
    (hsh : isShort wCell sd M = true) :
    wordLen wCell sd M = M / wCell - 1 := by
  dsimp only [wordLen]
  rw [ite_eq_left hsh]

private theorem testBit_readSlot_lt_pow {s : TailedSpace.State} {wCell i j : ℕ}
    (hj : wCell ≤ j) : (s.readSlot wCell i).testBit j = false :=
  Nat.testBit_lt_two_pow ((s.readSlot_fits wCell i).trans_le (Nat.pow_le_pow_right Nat.two_pos hj))

private theorem testBit_maskUpdate_ge {wCell T x y r : ℕ} (hx : Fits wCell x)
    (hT : T ≤ wCell) (hr : wCell ≤ r) :
    (maskUpdate x (2 ^ T - 1) y).testBit r = false := by
  have hmask : 2 ^ T - 1 < 2 ^ wCell :=
    (Nat.sub_lt (Nat.two_pow_pos T) Nat.one_pos).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hT)
  have hpow : 2 ^ wCell ≤ 2 ^ r := Nat.pow_le_pow_right Nat.two_pos hr
  exact Nat.testBit_lt_two_pow ((maskUpdate_lt_two_pow y hx hmask).trans_le hpow)

private theorem word_encode_testBit_ge {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) {i r : ℕ} (hr : wCell ≤ r) :
    ((encode wCell hw sd s).word i).testBit r = false :=
  Nat.testBit_lt_two_pow (((encode wCell hw sd s).word_fits i).trans_le
    (Nat.pow_le_pow_right Nat.two_pos hr))

private theorem extraBit_encode_eq {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) {p : ℕ} (hp : wCell * wordLen wCell sd s.bitLen + p < s.bitLen) :
    (encode wCell hw sd s).extraBit p =
      s.bit (swapIdx wCell sd s.bitLen (wCell * wordLen wCell sd s.bitLen + p)) := by
  rw [← (encode wCell hw sd s).flatBit_extra p]
  exact flatBit_encode hw sd s hp

/-- Word-tape contents of `encode` in the few-word and long-tail cases. -/
theorem word_encode_not_short {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hsh : isShort wCell sd s.bitLen = false)
    {i : ℕ} (hi : i < s.bitLen / wCell) :
    (encode wCell hw sd s).word i =
      if i = sd.slot1 (s.bitLen / wCell) then
        maskUpdate (s.readSlot wCell i) (2 ^ (s.bitLen % wCell) - 1)
          (s.readSlot wCell (s.bitLen / wCell))
      else
        s.readSlot wCell i := by
  have hwl := wordLen_not_short sd hsh
  refine Nat.eq_of_testBit_eq fun r => ?_
  by_cases hr : r < wCell
  · rw [testBit_encode_word hw sd s (hwl ▸ hi) hr]
    dsimp only [swapWord]
    rw [ite_eq_right (hsh.symm ▸ Bool.false_ne_true)]
    by_cases his1 : i = sd.slot1 (s.bitLen / wCell)
    · rw [ite_eq_left his1, testBit_maskUpdate, Nat.testBit_two_pow_sub_one]
      by_cases hrT : r < s.bitLen % wCell
      · rw [ite_eq_left ⟨his1, hrT⟩, decide_eq_true hrT, ite_eq_left (rfl : true = true),
          TailedSpace.State.testBit_readSlot, slotWidth_of_eq hw, ite_eq_left hrT]
      · rw [ite_eq_right (fun h => hrT h.2), ite_eq_right (fun h => hrT h.2),
          decide_eq_false hrT, ite_eq_right Bool.false_ne_true,
          TailedSpace.State.testBit_readSlot, slotWidth_of_lt hi, ite_eq_left hr]
    · rw [ite_eq_right his1, ite_eq_right (fun h => his1 h.1),
        ite_eq_right (fun h => (Nat.ne_of_lt hi) h.1),
        TailedSpace.State.testBit_readSlot, slotWidth_of_lt hi, ite_eq_left hr]
  · rw [word_encode_testBit_ge hw sd s (Nat.le_of_not_lt hr)]
    split_ifs
    · exact (testBit_maskUpdate_ge (s.readSlot_fits wCell i) (Nat.mod_lt _ hw).le
        (Nat.le_of_not_lt hr)).symm
    · exact (testBit_readSlot_lt_pow (Nat.le_of_not_lt hr)).symm

/-- Bit-tape contents of `encode` in the few-word and long-tail cases. -/
theorem extraBit_encode_not_short {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hsh : isShort wCell sd s.bitLen = false)
    {p : ℕ} (hp : p < s.bitLen % wCell) :
    (encode wCell hw sd s).extraBit p =
      (s.readSlot wCell (sd.slot1 (s.bitLen / wCell))).testBit p := by
  have hwl := wordLen_not_short sd hsh
  have hpw : p < wCell := hp.trans (Nat.mod_lt _ hw)
  have hq : wCell * (s.bitLen / wCell) + p < s.bitLen := by
    have hdm := Nat.div_add_mod s.bitLen wCell
    omega
  rw [extraBit_encode_eq hw sd s (hwl.symm ▸ hq), hwl]
  dsimp only [swapIdx, swapWord]
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hpw, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hpw, ite_eq_right (hsh.symm ▸ Bool.false_ne_true)]
  by_cases h0 : s.bitLen / wCell = 0
  · have hs1 := (slot_le_zero_of_le_one sd 0 (Nat.zero_le _)).1
    rw [h0, hs1, ite_eq_left ⟨rfl, hp⟩, TailedSpace.State.testBit_readSlot, ← h0,
      slotWidth_of_eq hw, ite_eq_left hp]
  · have hs1L : sd.slot1 (s.bitLen / wCell) < s.bitLen / wCell := by
      by_cases h2 : 2 ≤ s.bitLen / wCell
      · have := sd.slot1_lt_pred h2
        omega
      · have := (slot_le_zero_of_le_one sd (s.bitLen / wCell) (by omega)).1
        omega
    rw [ite_eq_right (fun h => by omega), ite_eq_left ⟨rfl, hp⟩,
      TailedSpace.State.testBit_readSlot, slotWidth_of_lt hs1L, ite_eq_left hpw]

/-- Word-tape contents of `encode` in the short-tail case. -/
theorem word_encode_short {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hsh : isShort wCell sd s.bitLen = true)
    {i : ℕ} (hi : i < s.bitLen / wCell - 1) :
    (encode wCell hw sd s).word i =
      if i = sd.slot1 (s.bitLen / wCell) then
        s.readSlot wCell (s.bitLen / wCell - 1)
      else if i = sd.slot2 (s.bitLen / wCell) then
        maskUpdate (s.readSlot wCell i) (2 ^ (s.bitLen % wCell) - 1)
          (s.readSlot wCell (s.bitLen / wCell))
      else
        s.readSlot wCell i := by
  have hwl := wordLen_short sd hsh
  refine Nat.eq_of_testBit_eq fun r => ?_
  by_cases hr : r < wCell
  · rw [testBit_encode_word hw sd s (hwl ▸ hi) hr]
    dsimp only [swapWord]
    rw [ite_eq_left hsh]
    by_cases his1 : i = sd.slot1 (s.bitLen / wCell)
    · rw [ite_eq_left his1, ite_eq_left his1, TailedSpace.State.testBit_readSlot,
        slotWidth_of_lt (by omega : s.bitLen / wCell - 1 < s.bitLen / wCell), ite_eq_left hr]
    · rw [ite_eq_right his1, ite_eq_right his1, ite_eq_right (by omega : i ≠ s.bitLen / wCell - 1)]
      by_cases his2 : i = sd.slot2 (s.bitLen / wCell)
      · rw [ite_eq_left his2, testBit_maskUpdate, Nat.testBit_two_pow_sub_one]
        by_cases hrT : r < s.bitLen % wCell
        · rw [ite_eq_left ⟨his2, hrT⟩, decide_eq_true hrT, ite_eq_left (rfl : true = true),
            TailedSpace.State.testBit_readSlot, slotWidth_of_eq hw, ite_eq_left hrT]
        · rw [ite_eq_right (fun h => hrT h.2), ite_eq_right (fun h => by omega),
            decide_eq_false hrT, ite_eq_right Bool.false_ne_true,
            TailedSpace.State.testBit_readSlot, slotWidth_of_lt (by omega : i < s.bitLen / wCell),
            ite_eq_left hr]
      · rw [ite_eq_right his2, ite_eq_right (fun h => his2 h.1), ite_eq_right (fun h => by omega),
          TailedSpace.State.testBit_readSlot, slotWidth_of_lt (by omega : i < s.bitLen / wCell),
          ite_eq_left hr]
  · rw [word_encode_testBit_ge hw sd s (Nat.le_of_not_lt hr)]
    split_ifs
    · exact (testBit_readSlot_lt_pow (Nat.le_of_not_lt hr)).symm
    · exact (testBit_maskUpdate_ge (s.readSlot_fits wCell i) (Nat.mod_lt _ hw).le
        (Nat.le_of_not_lt hr)).symm
    · exact (testBit_readSlot_lt_pow (Nat.le_of_not_lt hr)).symm

/-- Bit-tape contents of `encode` in the short-tail case. -/
theorem extraBit_encode_short {wCell K : ℕ} (hw : 1 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hsh : isShort wCell sd s.bitLen = true)
    {p : ℕ} (hp : p < wCell + s.bitLen % wCell) :
    (encode wCell hw sd s).extraBit p =
      if p < wCell then
        (s.readSlot wCell (sd.slot1 (s.bitLen / wCell))).testBit p
      else
        (s.readSlot wCell (sd.slot2 (s.bitLen / wCell))).testBit (p - wCell) := by
  have hwl := wordLen_short sd hsh
  have hpos : 1 ≤ s.bitLen / wCell := by
    have : sd.lrVal < s.bitLen / wCell := (of_decide_eq_true hsh).1
    omega
  have hmul : wCell * (s.bitLen / wCell - 1) + wCell = wCell * (s.bitLen / wCell) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  have hq : wCell * (s.bitLen / wCell - 1) + p < s.bitLen := by
    have hdm := Nat.div_add_mod s.bitLen wCell
    omega
  rw [extraBit_encode_eq hw sd s (hwl.symm ▸ hq), hwl]
  have hsl : sd.slot1 (s.bitLen / wCell) < s.bitLen / wCell ∧
      sd.slot2 (s.bitLen / wCell) < s.bitLen / wCell := by
    by_cases h2 : 2 ≤ s.bitLen / wCell
    · have hs1 := sd.slot1_lt_pred h2
      have hs2 := sd.slot2_lt_pred h2
      exact ⟨Nat.lt_of_lt_of_le hs1 (Nat.sub_le _ _), Nat.lt_of_lt_of_le hs2 (Nat.sub_le _ _)⟩
    · obtain ⟨hs1, hs2⟩ := slot_le_zero_of_le_one sd (s.bitLen / wCell) (by omega)
      omega
  dsimp only [swapIdx, swapWord]
  rw [ite_eq_left hsh]
  by_cases hpw : p < wCell
  · rw [ite_eq_left hpw, Nat.mul_add_div hw, Nat.div_eq_of_lt hpw, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hpw]
    have hsw : (if s.bitLen / wCell - 1 = sd.slot1 (s.bitLen / wCell) then s.bitLen / wCell - 1
        else if s.bitLen / wCell - 1 = s.bitLen / wCell - 1 then sd.slot1 (s.bitLen / wCell)
        else if s.bitLen / wCell - 1 = sd.slot2 (s.bitLen / wCell) ∧ p < s.bitLen % wCell then
          s.bitLen / wCell
        else if s.bitLen / wCell - 1 = s.bitLen / wCell ∧ p < s.bitLen % wCell then
          sd.slot2 (s.bitLen / wCell)
        else s.bitLen / wCell - 1) = sd.slot1 (s.bitLen / wCell) := by
      by_cases h1 : s.bitLen / wCell - 1 = sd.slot1 (s.bitLen / wCell)
      · rw [ite_eq_left h1, h1]
      · rw [ite_eq_right h1, ite_eq_left rfl]
    rw [hsw, TailedSpace.State.testBit_readSlot, slotWidth_of_lt hsl.1, ite_eq_left hpw]
  · have hsub : p - wCell < s.bitLen % wCell := by omega
    have hsubw : p - wCell < wCell := hsub.trans (Nat.mod_lt _ hw)
    have hqe : wCell * (s.bitLen / wCell - 1) + p = wCell * (s.bitLen / wCell) + (p - wCell) := by
      omega
    rw [ite_eq_right hpw, hqe, Nat.mul_add_div hw, Nat.div_eq_of_lt hsubw, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hsubw, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun h => by omega), ite_eq_left ⟨rfl, hsub⟩,
      TailedSpace.State.testBit_readSlot, slotWidth_of_lt hsl.2, ite_eq_left hsubw]

/-! ## Eight-case read-modify-write plan and client -/

/-- Compute the eight-case `RmwPlan` for accessing logical slot `idx` of an `M`-bit tape. -/
@[expose] def rmwPlan (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M idx : ℕ) : RmwPlan :=
  let L := M / wCell
  let T := M % wCell
  let s1 := sd.slot1 L
  let full := 2 ^ wCell - 1
  let lo := 2 ^ T - 1
  let hi := full ^^^ lo
  if isShort wCell sd M then
    let s2 := sd.slot2 L
    if idx = s1 then ⟨false, 0, 0, 0, wCell⟩
    else if idx = L - 1 then ⟨true, s1, full, 0, 0⟩
    else if idx = s2 then ⟨true, s2, hi, wCell, T⟩
    else if idx = L then ⟨true, s2, lo, 0, 0⟩
    else ⟨true, idx, full, 0, 0⟩
  else
    if idx = s1 then ⟨true, s1, hi, 0, T⟩
    else if idx = L then ⟨true, s1, lo, 0, 0⟩
    else ⟨true, idx, full, 0, 0⟩

/-- Exact number of weighted `SplitOp` accesses issued when accessing slot `idx` at length `M`. -/
@[expose] def rmwCount (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M idx : ℕ) : ℕ :=
  (rmwPlan wCell sd M idx).opCount

/-- Execute an `RmwPlan` for masked read-modify-write `(m, v)` on a `SplitTape`. -/
@[expose] def execRmwPlan (pl : RmwPlan) (m v : ℕ) : SplitTape.Prog ℕ := do
  let wPart ←
    if pl.hasWord then do
      let old ← SplitTape.call (.rmwWord pl.wIdx (m &&& pl.wMask) v)
      pure (old &&& pl.wMask)
    else
      pure 0
  let bPart ← SplitTape.rmwBits pl.bOff pl.bLen m v
  pure (wPart ||| bPart)

private theorem fits_full_xor_lo {wCell T : ℕ} (hT : T < wCell) :
    Fits wCell ((2 ^ wCell - 1) ^^^ (2 ^ T - 1)) := by
  have h1 : 2 ^ wCell - 1 < 2 ^ wCell := Nat.sub_lt (Nat.two_pow_pos wCell) Nat.one_pos
  have h2 : 2 ^ T - 1 < 2 ^ wCell :=
    (Nat.sub_lt (Nat.two_pow_pos T) Nat.one_pos).trans_le (Nat.pow_le_pow_right Nat.two_pos hT.le)
  exact Nat.xor_lt_two_pow h1 h2

private theorem rmwPlan_bounds_aux {wCell K M idx : ℕ} (sd : Seed wCell K)
    (hlo : 1 ≤ M / wCell) (hsh : isShort wCell sd M = true → 2 ≤ M / wCell)
    (hidx : idx ≤ M / wCell) :
    let pl := rmwPlan wCell sd M idx
    (pl.hasWord = true → pl.wIdx < wordLen wCell sd M) ∧
      Fits wCell pl.wMask ∧
      pl.bOff + pl.bLen ≤ bitLen wCell sd M ∧
      pl.bLen ≤ wCell ∧
      pl.bOff % wCell = 0 := by
  have hw0 : 0 < wCell := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.div_zero] at hlo
    omega
  have hT : M % wCell < wCell := Nat.mod_lt M hw0
  have hfull : Fits wCell (2 ^ wCell - 1) := Nat.sub_lt (Nat.two_pow_pos wCell) Nat.one_pos
  have hloMask : Fits wCell (2 ^ (M % wCell) - 1) :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hT.le)
  have hhiMask : Fits wCell ((2 ^ wCell - 1) ^^^ (2 ^ (M % wCell) - 1)) := fits_full_xor_lo hT
  have hs1 : sd.slot1 (M / wCell) < M / wCell := by
    by_cases h2 : 2 ≤ M / wCell
    · have := sd.slot1_lt_pred h2
      omega
    · have := (slot_le_zero_of_le_one sd (M / wCell) (by omega)).1
      omega
  by_cases hshort : isShort wCell sd M = true
  · have h2 := hsh hshort
    have hs1' := sd.slot1_lt_pred h2
    have hs2 := sd.slot2_lt_pred h2
    simp only [rmwPlan, wordLen, bitLen, hshort, ↓reduceIte]
    split_ifs
    all_goals dsimp only
    · exact ⟨False.elim, Cslib.WordRAM.fits_zero wCell, by omega, le_rfl, Nat.zero_mod _⟩
    · exact ⟨fun _ => hs1', hfull, Nat.zero_le _, Nat.zero_le _, Nat.zero_mod _⟩
    · exact ⟨fun _ => hs2, hhiMask, by omega, hT.le, Nat.mod_self _⟩
    · exact ⟨fun _ => hs2, hloMask, Nat.zero_le _, Nat.zero_le _, Nat.zero_mod _⟩
    · exact ⟨fun _ => by omega, hfull, Nat.zero_le _, Nat.zero_le _, Nat.zero_mod _⟩
  · simp only [rmwPlan, wordLen, bitLen, Bool.eq_false_iff.mpr hshort, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs
    all_goals dsimp only
    · exact ⟨fun _ => by omega, hhiMask, by omega, hT.le, Nat.zero_mod _⟩
    · exact ⟨fun _ => by omega, hloMask, Nat.zero_le _, Nat.zero_le _, Nat.zero_mod _⟩
    · exact ⟨fun _ => by omega, hfull, Nat.zero_le _, Nat.zero_le _, Nat.zero_mod _⟩

/-- Every in-bounds `rmwPlan` stays within the word tape, bit tape, and `wCell`-bit mask width. -/
theorem rmwPlan_bounds {wCell K M idx : ℕ} (sd : Seed wCell K)
    (hlo : 2 ≤ M / wCell) (hidx : idx ≤ M / wCell) :
    let pl := rmwPlan wCell sd M idx
    (pl.hasWord = true → pl.wIdx < wordLen wCell sd M) ∧
      Fits wCell pl.wMask ∧
      pl.bOff + pl.bLen ≤ bitLen wCell sd M ∧
      pl.bLen ≤ wCell := by
  obtain ⟨h1, h2, h3, h4, _⟩ := rmwPlan_bounds_aux sd (by omega) (fun _ => hlo) hidx
  exact ⟨h1, h2, h3, h4⟩

/-- Pointwise indicator upper bound on `rmwCount` in terms of hitting `slot1` or `slot2`. -/
theorem rmwCount_le_indicator (wCell : ℕ) {K : ℕ} (sd : Seed wCell K) (M idx : ℕ) :
    rmwCount wCell sd M idx ≤
      1 + if isShort wCell sd M then
        (if idx = sd.slot1 (M / wCell) then wCell else 0) +
          (if idx = sd.slot2 (M / wCell) then M % wCell else 0)
      else
        if idx = sd.slot1 (M / wCell) then M % wCell else 0 := by
  dsimp only [rmwCount, rmwPlan, RmwPlan.opCount]
  split_ifs <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

/-- Stepping `rmwWord` preserves `totalBits`. -/
theorem step_rmwWord_totalBits {wCell : ℕ} (e : SplitTape.State wCell) (i m v : ℕ) :
    (SplitTape.step wCell e (.rmwWord i m v)).1.totalBits = e.totalBits := by
  dsimp only [SplitTape.step, SplitTape.State.ofTapes, SplitTape.State.totalBits,
    SplitTape.State.wordLen, SplitTape.State.bitLen, Cslib.WordRAM.AddressSpace.write?]
  split_ifs <;> rfl

private theorem rmwBits_bind_peakBits {wCell : ℕ} (s : SplitTape.State wCell) (off n m v : ℕ)
    (f : ℕ → ℕ) :
    SplitTape.peakBits wCell (SplitTape.rmwBits off n m v >>= fun bPart => pure (f bPart)) s =
      s.totalBits := by
  obtain ⟨_, _, _, hpk⟩ := SplitTape.rmwBits_cost s off n m v
  have hlens := SplitTape.rmwBits_lens s off n m v
  rw [SplitTape.peakBits_bind, hpk]
  change max s.totalBits ((SplitTape.spec wCell).clientState s
    (SplitTape.rmwBits off n m v)).totalBits = s.totalBits
  dsimp only [SplitTape.State.totalBits]
  rw [hlens.1, hlens.2]
  exact Nat.max_self _

/-- Exact cost, zero resize count, call length, and unchanged peak bits of `execRmwPlan`. -/
theorem execRmwPlan_cost {wCell : ℕ} (e : SplitTape.State wCell) (pl : RmwPlan) (m v : ℕ) :
    let p := execRmwPlan pl m v
    let hist := (SplitTape.spec wCell).clientHistory e p
    (SplitTape.spec wCell).totalCost (fun _ => SplitOp.opWeight) e hist = pl.opCount ∧
      (SplitTape.spec wCell).totalCost (fun _ => SplitOp.resizeWeight) e hist = 0 ∧
      hist.length = pl.opCount ∧
      SplitTape.peakBits wCell p e = e.totalBits := by
  dsimp only [execRmwPlan, RmwPlan.opCount]
  by_cases hhw : pl.hasWord = true
  · simp only [hhw, ↓reduceIte, Bool.toNat_true, client_simps, List.nil_append, List.append_nil]
    set s₁ := (SplitTape.step wCell e (.rmwWord pl.wIdx (m &&& pl.wMask) v)).1
    have hcs₁ : (SplitTape.spec wCell).clientState e
        (SplitTape.call (.rmwWord pl.wIdx (m &&& pl.wMask) v)) = s₁ := rfl
    have hcr₁ : (SplitTape.spec wCell).clientResult e
        (SplitTape.call (.rmwWord pl.wIdx (m &&& pl.wMask) v)) = e.word pl.wIdx := rfl
    have htot : s₁.totalBits = e.totalBits := step_rmwWord_totalBits e _ _ _
    obtain ⟨ho, hr, hl, _⟩ := SplitTape.rmwBits_cost s₁ pl.bOff pl.bLen m v
    have hpk2 := rmwBits_bind_peakBits s₁ pl.bOff pl.bLen m v
      ((e.word pl.wIdx &&& pl.wMask) ||| ·)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcs₁, ho]
      rfl
    · rw [hcs₁, hr]
      rfl
    · rw [List.length_append, hcs₁, hl]
      rfl
    · rw [SplitTape.peakBits_bind, SplitTape.peakBits_call, hcs₁, hcr₁, SplitTape.peakBits_bind]
      simp only [client_simps]
      change max (max e.totalBits s₁.totalBits) (max s₁.totalBits _) = e.totalBits
      rw [hpk2, htot, Nat.max_self, Nat.max_self]
  · have hhwf : pl.hasWord = false := Bool.eq_false_iff.mpr hhw
    simp only [hhwf, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.zero_add,
      client_simps, List.nil_append, List.append_nil]
    obtain ⟨ho, hr, hl, _⟩ := SplitTape.rmwBits_cost e pl.bOff pl.bLen m v
    have hpk2 := rmwBits_bind_peakBits e pl.bOff pl.bLen m v (0 ||| ·)
    refine ⟨ho, hr, hl, ?_⟩
    rw [SplitTape.peakBits_bind]
    change max e.totalBits (SplitTape.peakBits wCell
      (SplitTape.rmwBits pl.bOff pl.bLen m v >>= fun bPart => pure (0 ||| bPart)) e) =
      e.totalBits
    rw [hpk2, Nat.max_self]

/-- Flat-bit positions targeted by an `RmwPlan` on a `SplitTape` with `lw` words of width
`wCell`. -/
@[expose] def planHits (wCell lw : ℕ) (pl : RmwPlan) (q : ℕ) : Bool :=
  (pl.hasWord && decide (q / wCell = pl.wIdx) && pl.wMask.testBit (q % wCell)) ||
    decide (wCell * lw + pl.bOff ≤ q ∧ q < wCell * lw + pl.bOff + pl.bLen)

private theorem testBit_hi_mask (wCell T j : ℕ) (hTw : T ≤ wCell) :
    ((2 ^ wCell - 1) ^^^ (2 ^ T - 1)).testBit j = decide (T ≤ j ∧ j < wCell) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hjw : j < wCell
  · by_cases hjT : j < T
    · rw [decide_eq_true hjw, decide_eq_true hjT, Bool.xor_self, decide_eq_false (by omega)]
    · rw [decide_eq_true hjw, decide_eq_false hjT, Bool.xor_false,
        decide_eq_true ⟨Nat.le_of_not_lt hjT, hjw⟩]
  · rw [decide_eq_false hjw, decide_eq_false (by omega), Bool.xor_self,
      decide_eq_false (by omega)]

private theorem mul_add_mem_iff {wCell lw off len q : ℕ} (hw : 0 < wCell)
    (hoff : off % wCell = 0) (hlen : len ≤ wCell) :
    wCell * lw + off ≤ q ∧ q < wCell * lw + off + len ↔
      q / wCell = lw + off / wCell ∧ q % wCell < len := by
  have hdm := Nat.div_add_mod q wCell
  have hodm := Nat.div_add_mod off wCell
  rw [hoff, Nat.add_zero] at hodm
  have hbase : wCell * lw + off = (lw + off / wCell) * wCell := by
    rw [Nat.add_mul, Nat.mul_comm lw wCell, Nat.mul_comm (off / wCell) wCell, hodm]
  rw [hbase]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hq, hr⟩ => ?_⟩
  · have hge : lw + off / wCell ≤ q / wCell := (Nat.le_div_iff_mul_le hw).mpr h1
    have hlt : q / wCell < lw + off / wCell + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by
      rw [Nat.add_one_mul]
      omega)
    have heq : q / wCell = lw + off / wCell := by omega
    rw [heq, Nat.mul_comm wCell (lw + off / wCell)] at hdm
    exact ⟨heq, by omega⟩
  · rw [← hdm, hq, Nat.mul_comm wCell _]
    omega

private theorem mod_eq_sub_of_mem {wCell lw off d q : ℕ} (hoff : off % wCell = 0)
    (hd : d < wCell) (hq : q = wCell * lw + off + d) : q % wCell = d := by
  rw [hq, Nat.add_mod, Nat.mul_add_mod, hoff, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd]

private theorem execRmwPlan_split {wCell : ℕ} (e : SplitTape.State wCell) (pl : RmwPlan)
    (m v : ℕ) (hwB : pl.hasWord = true → pl.wIdx < e.wordLen) (hm : Fits wCell pl.wMask)
    (hbB : pl.bOff + pl.bLen ≤ e.bitLen) (hv : Fits wCell v) :
    let s₁ := if pl.hasWord then
      (SplitTape.step wCell e (.rmwWord pl.wIdx (m &&& pl.wMask) v)).1 else e
    (SplitTape.spec wCell).ValidHistory e
        ((SplitTape.spec wCell).clientHistory e (execRmwPlan pl m v)) ∧
      (SplitTape.spec wCell).clientState e (execRmwPlan pl m v) =
        (SplitTape.spec wCell).clientState s₁ (SplitTape.rmwBits pl.bOff pl.bLen m v) ∧
      (SplitTape.spec wCell).clientResult e (execRmwPlan pl m v) =
        (if pl.hasWord then e.word pl.wIdx &&& pl.wMask else 0) |||
          (SplitTape.spec wCell).clientResult s₁ (SplitTape.rmwBits pl.bOff pl.bLen m v) ∧
      s₁.wordLen = e.wordLen ∧ s₁.bitLen = e.bitLen ∧ (∀ p, s₁.extraBit p = e.extraBit p) ∧
      ∀ i < e.wordLen, s₁.word i = if pl.hasWord = true ∧ i = pl.wIdx then
        maskUpdate (e.word i) (m &&& pl.wMask) v else e.word i := by
  by_cases hhw : pl.hasWord = true
  · have hw := SplitTape.step_rmwWord_words e (m &&& pl.wMask) v (hwB hhw)
    have hwl : (SplitTape.step wCell e (.rmwWord pl.wIdx (m &&& pl.wMask) v)).1.wordLen =
        e.wordLen := by
      rw [SplitTape.State.wordLen, hw]
    have hv_op : (SplitTape.spec wCell).valid e (.rmwWord pl.wIdx (m &&& pl.wMask) v) :=
      ⟨hwB hhw, Nat.and_lt_two_pow m hm, hv⟩
    have hv_bits := SplitTape.rmwBits_valid
      (SplitTape.step wCell e (.rmwWord pl.wIdx (m &&& pl.wMask) v)).1 pl.bOff pl.bLen m v hbB
    simp only [execRmwPlan, hhw, ↓reduceIte, client_simps]
    refine ⟨⟨⟨hv_op, trivial⟩, trivial, hv_bits, trivial⟩, rfl, rfl, hwl, rfl, fun _ => rfl,
      fun i _ => ?_⟩
    simp only [SplitTape.State.word, hw, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.and_lt_two_pow m hm)]
    split_ifs with heq
    · rw [heq.2, Function.update_self]
    · exact Function.update_of_ne (fun h => heq ⟨trivial, h⟩) _ _
  · have hhf := Bool.eq_false_iff.mpr hhw
    simp only [execRmwPlan, hhf, Bool.false_eq_true, ↓reduceIte, client_simps]
    exact ⟨⟨trivial, SplitTape.rmwBits_valid e pl.bOff pl.bLen m v hbB, trivial⟩,
      trivial, trivial, trivial, trivial, fun _ => trivial,
      fun i _ => (ite_eq_right fun h => h.1.elim).symm⟩

/-- Executing `execRmwPlan` on any bounded split-tape state preserves `wordLen`/`bitLen`,
maintains valid history, returns the masked word bits OR'd with the extra bits, and updates
exactly the `planHits` flat-bit positions masked by `m`. -/
theorem execRmwPlan_flat {wCell : ℕ} (e : SplitTape.State wCell)
    (pl : RmwPlan) (m v : ℕ) (hwB : pl.hasWord = true → pl.wIdx < e.wordLen)
    (hm : Fits wCell pl.wMask) (hbB : pl.bOff + pl.bLen ≤ e.bitLen) (hbo : pl.bOff % wCell = 0)
    (hbl : pl.bLen ≤ wCell) (hv : Fits wCell v) :
    let p := execRmwPlan pl m v
    let e' := (SplitTape.spec wCell).clientState e p
    (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
      e'.wordLen = e.wordLen ∧ e'.bitLen = e.bitLen ∧
      (SplitTape.spec wCell).clientResult e p =
        (if pl.hasWord then e.word pl.wIdx &&& pl.wMask else 0) |||
          Nat.ofBits (fun j : Fin pl.bLen => e.extraBit (pl.bOff + j.val)) ∧
      (∀ q, e'.flatBit q =
        if planHits wCell e.wordLen pl q && m.testBit (q % wCell) then
          v.testBit (q % wCell) else e.flatBit q) := by
  have hw0 : 0 < wCell := by
    have := e.bitLen_lt
    omega
  set s₁ := if pl.hasWord then
    (SplitTape.step wCell e (.rmwWord pl.wIdx (m &&& pl.wMask) v)).1 else e
  obtain ⟨hvh, hst, hrs, hwl₁, hbl₁, hx₁, hs₁w⟩ := execRmwPlan_split e pl m v hwB hm hbB hv
  obtain ⟨hw₂, hbl₂, hx₂⟩ := SplitTape.rmwBits_state s₁ pl.bOff pl.bLen m v (hbl₁ ▸ hbB)
  have hwl₂ : ((SplitTape.spec wCell).clientState s₁
      (SplitTape.rmwBits pl.bOff pl.bLen m v)).wordLen = e.wordLen := by
    rw [SplitTape.State.wordLen, hw₂, ← SplitTape.State.wordLen, hwl₁]
  refine ⟨hvh, hst ▸ hwl₂, hst ▸ hbl₂.trans hbl₁, ?_, fun q => ?_⟩
  · rw [hrs, SplitTape.rmwBits_result]
    simp only [hx₁]
  · rw [hst]
    by_cases hqw : q < wCell * e.wordLen
    · have hi : q / wCell < e.wordLen :=
        (Nat.div_lt_iff_lt_mul hw0).mpr (Nat.mul_comm wCell _ ▸ hqw)
      have hr : q % wCell < wCell := Nat.mod_lt q hw0
      have hdm : q / wCell * wCell + q % wCell = q := by rw [Nat.mul_comm, Nat.div_add_mod]
      rw [← hdm, SplitTape.State.flatBit_word _ (hwl₂ ▸ hi) hr, SplitTape.State.word, hw₂,
        ← SplitTape.State.word, hs₁w _ hi, apply_ite (fun x : ℕ => x.testBit (q % wCell)),
        testBit_maskUpdate, Nat.testBit_and, ← e.flatBit_word hi hr, hdm]
      simp only [planHits, decide_eq_false (by omega : ¬ (wCell * e.wordLen + pl.bOff ≤ q ∧
        q < wCell * e.wordLen + pl.bOff + pl.bLen)), Bool.or_false]
      by_cases h1 : pl.hasWord = true ∧ q / wCell = pl.wIdx
      · cases hm1 : pl.wMask.testBit (q % wCell) <;> cases hm2 : m.testBit (q % wCell) <;>
          simp only [h1.1, h1.2, decide_true, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, true_and, ↓reduceIte]
      · rw [ite_eq_right h1]
        rcases not_and_or.mp h1 with h | h
        · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · simp only [decide_eq_false h, Bool.and_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]
    · have hno : (pl.hasWord && decide (q / wCell = pl.wIdx) && pl.wMask.testBit (q % wCell)) =
          false := by
        by_cases hhw : pl.hasWord = true
        · have := (Nat.le_div_iff_mul_le hw0).mpr (Nat.mul_comm wCell _ ▸ Nat.le_of_not_lt hqw)
          have := hwB hhw
          simp only [hhw, Bool.true_and, decide_eq_false (by omega : q / wCell ≠ pl.wIdx),
            Bool.false_and]
        · simp only [Bool.eq_false_iff.mpr hhw, Bool.false_and]
      rw [SplitTape.State.flatBit, hwl₂, ite_eq_right hqw, hx₂]
      dsimp only [SplitTape.State.flatBit]
      rw [ite_eq_right hqw, hx₁]
      simp only [planHits, hno, Bool.false_or]
      by_cases hmem : wCell * e.wordLen + pl.bOff ≤ q ∧ q < wCell * e.wordLen + pl.bOff + pl.bLen
      · rw [← mod_eq_sub_of_mem (lw := e.wordLen) (d := q - wCell * e.wordLen - pl.bOff)
          (q := q) hbo (by omega) (by omega), decide_eq_true hmem, Bool.true_and]
        simp only [show pl.bOff ≤ q - wCell * e.wordLen from by omega,
          show q - wCell * e.wordLen < pl.bOff + pl.bLen from by omega, true_and]
      · rw [decide_eq_false hmem, Bool.false_and, ite_eq_right (by decide : false ≠ true),
          ite_eq_right (fun h => hmem ⟨by omega, by omega⟩)]

private theorem rmwPlan_hits_iff {wCell K M idx q : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (hlo : 1 ≤ M / wCell) (hhi : M / wCell ≤ 2 ^ K) (hidx : idx ≤ M / wCell) (hq : q < M) :
    planHits wCell (wordLen wCell sd M) (rmwPlan wCell sd M idx) q = true ↔
      swapWord wCell sd M (q / wCell) (q % wCell) = idx := by
  have hw0 : 0 < wCell := by omega
  have hT : M % wCell < wCell := Nat.mod_lt M hw0
  have hr : q % wCell < wCell := Nat.mod_lt q hw0
  have hdm := Nat.div_add_mod M wCell
  have hqdm := Nat.div_add_mod q wCell
  have hiL : q / wCell ≤ M / wCell := Nat.div_le_div_right hq.le
  have hqdiv : q / wCell < M / wCell ∨ (q / wCell = M / wCell ∧ q % wCell < M % wCell) := by
    by_cases hlt : q / wCell < M / wCell
    · exact Or.inl hlt
    · have heq : q / wCell = M / wCell := by omega
      rw [heq] at hqdm
      exact Or.inr ⟨heq, by omega⟩
  by_cases hsh : isShort wCell sd M = true
  · have hlr := sd.lrVal_bounds.1
    have h4 : 4 ≤ M / wCell := by
      have : sd.lrVal < M / wCell := (of_decide_eq_true hsh).1
      omega
    have hs1 := sd.slot1_lt_pred (L := M / wCell) (by omega)
    have hs2 := sd.slot2_lt_pred (L := M / wCell) (by omega)
    have hne := sd.slot1_ne_slot2 h4 hhi
    dsimp only [planHits, rmwPlan, wordLen, swapWord]
    rw [ite_eq_left hsh, ite_eq_left hsh, ite_eq_left hsh]
    split_ifs
    all_goals dsimp only
    all_goals
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.false_and, Bool.false_or, Bool.true_and,
        Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Nat.zero_div, Nat.div_self hw0,
        testBit_hi_mask wCell (M % wCell) (q % wCell) hT.le,
        mul_add_mem_iff hw0 (Nat.zero_mod wCell) le_rfl,
        mul_add_mem_iff hw0 (Nat.mod_self wCell) hT.le,
        mul_add_mem_iff hw0 (Nat.zero_mod wCell) (Nat.zero_le wCell)]
    all_goals omega
  · have hs1 : sd.slot1 (M / wCell) < M / wCell := by
      by_cases h2 : 2 ≤ M / wCell
      · have := sd.slot1_lt_pred h2
        omega
      · have := (slot_le_zero_of_le_one sd (M / wCell) (by omega)).1
        omega
    dsimp only [planHits, rmwPlan, wordLen, swapWord]
    rw [ite_eq_right hsh, ite_eq_right hsh, ite_eq_right hsh]
    split_ifs
    all_goals dsimp only
    all_goals
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.true_and,
        Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Nat.zero_div,
        testBit_hi_mask wCell (M % wCell) (q % wCell) hT.le,
        mul_add_mem_iff hw0 (Nat.zero_mod wCell) hT.le,
        mul_add_mem_iff hw0 (Nat.zero_mod wCell) (Nat.zero_le wCell)]
    all_goals omega

private theorem execRmwPlan_result {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hlo : 1 ≤ s.bitLen / wCell) (hhi : s.bitLen / wCell ≤ 2 ^ K)
    {idx : ℕ} (hidx : idx ≤ s.bitLen / wCell)
    (hwB : (rmwPlan wCell sd s.bitLen idx).hasWord = true →
      (rmwPlan wCell sd s.bitLen idx).wIdx < (encode wCell (by omega) sd s).wordLen)
    (hm : Fits wCell (rmwPlan wCell sd s.bitLen idx).wMask)
    (hbo : (rmwPlan wCell sd s.bitLen idx).bOff % wCell = 0)
    (hbl : (rmwPlan wCell sd s.bitLen idx).bLen ≤ wCell)
    (hbB : (rmwPlan wCell sd s.bitLen idx).bOff + (rmwPlan wCell sd s.bitLen idx).bLen ≤
      (encode wCell (by omega) sd s).bitLen) :
    let e := encode wCell (by omega) sd s
    let pl := rmwPlan wCell sd s.bitLen idx
    (if pl.hasWord then e.word pl.wIdx &&& pl.wMask else 0) |||
        Nat.ofBits (fun j : Fin pl.bLen => e.extraBit (pl.bOff + j.val)) =
      s.readSlot wCell idx := by
  set e := encode wCell (by omega) sd s
  set pl := rmwPlan wCell sd s.bitLen idx
  have hw0 : 0 < wCell := by omega
  refine Nat.eq_of_testBit_eq fun r => ?_
  rw [Nat.testBit_or, TailedSpace.State.testBit_readSlot]
  by_cases hr : r < wCell
  · have hread {k} (hk : k < s.bitLen) (hh : planHits wCell (wordLen wCell sd s.bitLen) pl k = true)
        (hrk : k % wCell = r) : e.flatBit k = s.bit (idx * wCell + r) :=
      (flatBit_encode hw0 sd s hk).trans (congrArg s.bit
        (congrArg₂ (· * wCell + ·) ((rmwPlan_hits_iff hw sd hlo hhi hidx hk).mp hh) hrk))
    have h1 : (if pl.hasWord then e.word pl.wIdx &&& pl.wMask else 0).testBit r =
        ((pl.hasWord && pl.wMask.testBit r) && s.bit (idx * wCell + r)) := by
      cases hhw : pl.hasWord <;> cases hmr : pl.wMask.testBit r
      all_goals simp only [hmr, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and,
        Nat.zero_testBit, Nat.testBit_and, Bool.and_false, Bool.and_true]
      rw [← e.flatBit_word (hwB hhw) hr]
      exact hread (mul_wordLen_add_bitLen wCell sd s.bitLen ▸ mul_add_lt_of_word (hwB hhw) hr)
        (by simp only [planHits, hhw, Nat.mul_add_div_of_lt _ hr, decide_true,
          Nat.mul_add_mod_of_lt hr, hmr, Bool.and_true, Bool.true_or])
        (Nat.mul_add_mod_of_lt hr)
    have h2 : (Nat.ofBits (fun j : Fin pl.bLen => e.extraBit (pl.bOff + j.val))).testBit r =
        (decide (r < pl.bLen) && s.bit (idx * wCell + r)) := by
      by_cases hrb : r < pl.bLen
      · have hwm := mul_wordLen_add_bitLen wCell sd s.bitLen
        have hbb : pl.bOff + pl.bLen ≤ bitLen wCell sd s.bitLen := hbB
        rw [Nat.testBit_ofBits_lt _ _ hrb, decide_eq_true hrb, Bool.true_and, ← e.flatBit_extra,
          show e.wordLen = wordLen wCell sd s.bitLen from rfl]
        refine hread (by omega) ?_ (mod_eq_sub_of_mem hbo hr (Nat.add_assoc _ _ _).symm)
        simp only [planHits, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨by omega, by omega⟩
      · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_lt hrb), decide_eq_false hrb, Bool.false_and]
    rw [h1, h2]
    cases hb : s.bit (idx * wCell + r)
    · simp only [Bool.and_false, Bool.or_false, ite_self]
    · by_cases hrw : r < slotWidth wCell s.bitLen idx
      · have hq : swapIdx wCell sd s.bitLen (idx * wCell + r) < s.bitLen :=
          swapIdx_lt sd (Nat.add_lt_of_lt_sub' (hrw.trans_le (Nat.min_le_right _ _)))
        have hhit := (rmwPlan_hits_iff hw sd hlo hhi hidx hq).mpr (by
          simp only [swapIdx, Nat.mul_add_div_of_lt _ hr, Nat.mul_add_mod_of_lt hr]
          exact swapWord_involutive hw sd hhi idx r)
        simp only [planHits, swapIdx, Nat.mul_add_div_of_lt _ hr, Nat.mul_add_mod_of_lt hr,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hhit
        simp only [hrw, ↓reduceIte, Bool.and_true]
        rcases hhit with ⟨⟨hhw, _⟩, hmr⟩ | hmem
        · rw [hhw, hmr, Bool.true_and, Bool.true_or]
        · rw [decide_eq_true ((Nat.mul_add_mod_of_lt (a := swapWord wCell sd s.bitLen idx r) hr) ▸
            ((mul_add_mem_iff hw0 hbo hbl).mp hmem).2), Bool.or_true]
      · have hsw : slotWidth wCell s.bitLen idx = min wCell (s.bitLen - idx * wCell) := rfl
        exact Bool.noConfusion (hb.symm.trans (s.bit_eq_false_of_ge (by omega)))
  · cases hhw : pl.hasWord <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and,
      Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hr))),
      Bool.and_false, Nat.zero_testBit, Nat.testBit_ofBits_ge _ _ (hbl.trans (Nat.le_of_not_lt hr)),
      Bool.false_or, ite_eq_right (Nat.not_lt.mpr ((slotWidth_le wCell s.bitLen idx).trans
        (Nat.le_of_not_lt hr)))]

/-- Executing `rmwPlan` on `encode` realizes `TailedSpace.State.rmwSlot` and returns the prior
slot value. -/
theorem execRmwPlan_spec {wCell K : ℕ} (hw : 192 ≤ wCell) (sd : Seed wCell K)
    (s : TailedSpace.State) (hlo : 1 ≤ s.bitLen / wCell) (hhi : s.bitLen / wCell ≤ 2 ^ K)
    {idx m v : ℕ} (hidx : idx ≤ s.bitLen / wCell) (hv : Fits wCell v) :
    let e := encode wCell (by omega) sd s
    let p := execRmwPlan (rmwPlan wCell sd s.bitLen idx) m v
    (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
      (SplitTape.spec wCell).clientResult e p = s.readSlot wCell idx ∧
      (SplitTape.spec wCell).clientState e p =
        encode wCell (by omega) sd (s.rmwSlot wCell idx m v) := by
  set e := encode wCell (by omega) sd s
  set pl := rmwPlan wCell sd s.bitLen idx
  have hw0 : 0 < wCell := by omega
  obtain ⟨hwBound, hmask, hbBound, hblen, hboff⟩ := rmwPlan_bounds_aux sd hlo (fun hsh => by
    have hlr := sd.lrVal_bounds.1
    have hlt := (of_decide_eq_true hsh).1
    omega) hidx
  obtain ⟨hval, hwl, hbl, hres, hflat⟩ :=
    execRmwPlan_flat e pl m v hwBound hmask hbBound hboff hblen hv
  refine ⟨hval, hres.trans (execRmwPlan_result hw sd s hlo hhi hidx hwBound hmask hboff hblen
    hbBound), SplitTape.State.ext_flatBits hwl hbl fun q hq => ?_⟩
  have hq' : q < s.bitLen := encode_totalBits wCell (by omega) sd s ▸ Nat.lt_of_lt_of_eq hq
    (by rw [SplitTape.State.totalBits, SplitTape.State.totalBits, hwl, hbl])
  rw [hflat q, show e.wordLen = wordLen wCell sd s.bitLen from rfl,
    flatBit_encode hw0 sd s hq', flatBit_encode hw0 sd (s.rmwSlot wCell idx m v) hq',
    TailedSpace.State.bit_rmwSlot, show (s.rmwSlot wCell idx m v).bitLen = s.bitLen from rfl]
  by_cases hh : planHits wCell (wordLen wCell sd s.bitLen) pl q = true
  · have hp : swapIdx wCell sd s.bitLen q = idx * wCell + q % wCell :=
      congrArg (· * wCell + q % wCell) ((rmwPlan_hits_iff hw sd hlo hhi hidx hq').mp hh)
    have hlt : idx * wCell + q % wCell < s.bitLen := hp ▸ swapIdx_lt sd hq'
    have hr := Nat.mod_lt q hw0
    have hmin : slotWidth wCell s.bitLen idx = min wCell (s.bitLen - idx * wCell) := rfl
    simp only [hh, Bool.true_and, hp, Nat.add_sub_cancel_left, Nat.le_add_right, true_and,
      show idx * wCell + q % wCell < idx * wCell + slotWidth wCell s.bitLen idx from by omega]
  · rw [Bool.eq_false_iff.mpr hh, Bool.false_and, ite_eq_right Bool.false_ne_true,
      ite_eq_right fun ⟨h1, h2, _⟩ => by
        have := slotWidth_le wCell s.bitLen idx
        have hd := congrArg (· / wCell) (show swapIdx wCell sd s.bitLen q =
          idx * wCell + (swapIdx wCell sd s.bitLen q - idx * wCell) by omega)
        rw [Nat.mul_add_div_of_lt idx (by omega : swapIdx wCell sd s.bitLen q - idx * wCell <
          wCell), swapIdx, Nat.mul_add_div_of_lt _ (Nat.mod_lt q hw0)] at hd
        exact hh ((rmwPlan_hits_iff hw sd hlo hhi hidx hq').mpr hd)]

/-! ## Boundary witnesses -/

/-- Witness covering `ValidLen`, `Inv`, all three tail regimes (`few-word`, `short-tail`,
`long-tail`), wrap-around `slot2 = 0`, and `¬ValidLen 512 0 0`. -/
private example :
    let sd : Seed 512 5 :=
      ⟨⟨0, by decide⟩, ⟨10, by decide⟩, fun i => ⟨0, Nat.two_pow_pos i.val⟩,
        fun i => ⟨2 ^ i.val - 1, lt_of_lt_of_le
          (Nat.sub_lt (Nat.two_pow_pos i.val) Nat.one_pos) (Nat.le_add_right _ _)⟩⟩
    ValidLen 512 5 2068 ∧ isShort 512 sd 2068 = false ∧
      Inv 512 5 sd (encode 512 (by omega) sd (TailedSpace.State.empty.resize 2068)) ∧
      ValidLen 512 5 4613 ∧ isShort 512 sd 4613 = true ∧
      Inv 512 5 sd (encode 512 (by omega) sd (TailedSpace.State.empty.resize 4613)) ∧
      ValidLen 512 5 4619 ∧ isShort 512 sd 4619 = false ∧
      Inv 512 5 sd (encode 512 (by omega) sd (TailedSpace.State.empty.resize 4619)) ∧
      sd.slot1 9 = sd.levelBound (sd.scaleIdx 9) - 1 ∧ sd.slot2 9 = 0 ∧
      ¬ValidLen 512 0 0 := by
  let sd : Seed 512 5 :=
    ⟨⟨0, by decide⟩, ⟨10, by decide⟩, fun i => ⟨0, Nat.two_pow_pos i.val⟩,
      fun i => ⟨2 ^ i.val - 1, lt_of_lt_of_le
        (Nat.sub_lt (Nat.two_pow_pos i.val) Nat.one_pos) (Nat.le_add_right _ _)⟩⟩
  have hv₁ : ValidLen 512 5 2068 := ⟨by decide, by decide, fun _ => by decide⟩
  have hv₂ : ValidLen 512 5 4613 := ⟨by decide, by decide, fun _ => by decide⟩
  have hv₃ : ValidLen 512 5 4619 := ⟨by decide, by decide, fun _ => by decide⟩
  refine ⟨hv₁, rfl, inv_encode (by omega) sd _ hv₁, hv₂, rfl, inv_encode (by omega) sd _ hv₂,
    hv₃, rfl, inv_encode (by omega) sd _ hv₃, rfl, rfl, fun h => absurd h.1 (by decide)⟩

end RandomSwap

end Cslib.DataStructure.Succinct

end
