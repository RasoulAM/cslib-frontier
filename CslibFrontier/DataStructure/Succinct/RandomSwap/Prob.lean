/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.RandomSwap
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-swap seed distribution and expected operation bounds

This module defines the sequential seed distribution `RandomSwap.seedPMF` for Algorithm 5 of
Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou, *Dynamic Dictionary with Subconstant
Wasted Bits per Key* ([LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39), and proves the seed-cardinality bound and the expected `SplitOp` bounds for
accesses and single-step resizes.

Crucially, `seedPMF` draws `lr`, `a`, and `thresh` uniformly first and then draws each `slot i`
uniformly from `Fin L_i` given `thresh`. For `1 ≤ K` it is *not* equal to
`PMF.uniformOfFintype (Seed wCell K)`, which would bias `thresh` in proportion to `∏ i, L_i` (at
`K = 0`, `L_0 = 1` is deterministic and the two distributions coincide).

## Scope note

The bounds `expect_rmw_le` and `expect_resize_le` measure expected weighted `SplitOp` counts
(`rmwCount` and `resizeOps`, counting accesses and allocations/releases with weight-zero length
queries) over `seedPMF`, building on atomic `rmwWord`, `[wCell / 64, wCell / 32]` / `SmallTail`,
and the interleaved read-before-release ordering used across all resize branches in
`CslibFrontier/DataStructure/Succinct/RandomSwap.lean`. Because `expect_rmw_le` and
`expect_resize_le` hold without `192 ≤ wCell` (and `expect_rmw_le` holds for every
`idx : ℕ` and `M / wCell ≤ 2 ^ K`), those unneeded hypotheses are omitted. Deterministic
correctness of `RandomSwap.refinement` requires `192 ≤ wCell` and `idx ≤ M / wCell`. Word-RAM
counts and randomized seed-sampling programs are separate (#5349).

## Main definitions

* `RandomSwap.seedPMF`: sequential sampling distribution of `RandomSwap.Seed wCell K`.

## Main results

* `RandomSwap.seedPMF_apply`: exact pointwise probability mass of `seedPMF`.
* `RandomSwap.card_seed_le`: `Fintype.card (Seed wCell K) ≤ wCell ^ 2 * 2 ^ ((K + 1) ^ 2)` for
  `1 ≤ wCell` (yielding Lemma 4.3(c)'s `O(log^2 N)`-bit seed when `K = O(log N)` and
  `log wCell = O(log^2 N)`).
* `RandomSwap.expect_rmw_le`: expected `rmwCount` is at most
  `1 + min 1024 (16 * wCell / (M / wCell))` (Lemma 4.3(a)).
* `RandomSwap.expect_resize_le`: expected `resizeOps` for any single-step resize under `SmallTail`
  is at most `3000` (Lemma 4.3(b)).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.RandomSwap

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_pi_map_eval)
open scoped BigOperators ENNReal

/-- Sequential seed distribution of Algorithm 5 ([LiLiangYuZhou2024, Appendix A]): draw `lr`, `a`,
and `thresh` independently and uniformly, then draw `slot` uniformly from the dependent product
`(i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)` (equivalently, each `slot i` independently
and uniformly from `Fin L_i`). Distinct from `uniformOfFintype (Seed wCell K)` whenever
`1 ≤ K`. -/
@[expose] noncomputable def seedPMF (wCell K : ℕ) : PMF (Seed wCell K) :=
  letI : Nonempty (Fin (max (wCell - 1) 1)) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩⟩
  letI : Nonempty ((i : Fin (K + 1)) → Fin (2 ^ i.val)) :=
    ⟨fun i => ⟨0, Nat.two_pow_pos i.val⟩⟩
  do
    let lr ← uniformOfFintype (Fin (wCell / 32 - wCell / 64 + 1))
    let a ← uniformOfFintype (Fin (max (wCell - 1) 1))
    let thresh ← uniformOfFintype ((i : Fin (K + 1)) → Fin (2 ^ i.val))
    let slot ←
      letI : Nonempty ((i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)) :=
        ⟨fun i => ⟨0, Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (Nat.le_add_right _ _)⟩⟩
      uniformOfFintype ((i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val))
    pure ⟨lr, a, thresh, slot⟩

private instance instNeZeroMaxPred (wCell : ℕ) : NeZero (max (wCell - 1) 1) :=
  ⟨by omega⟩

private instance instNeZeroTwoPow (a : ℕ) : NeZero (2 ^ a) :=
  ⟨(Nat.two_pow_pos a).ne'⟩

private instance instNeZeroTwoPowAdd (a b : ℕ) : NeZero (2 ^ a + b) :=
  ⟨by
    have := Nat.two_pow_pos a
    omega⟩

private theorem seedPMF_eq_mul (wCell K : ℕ) (sd : Seed wCell K) :
    seedPMF wCell K sd =
      (uniformOfFintype (Fin (wCell / 32 - wCell / 64 + 1)) sd.lr) *
        (uniformOfFintype (Fin (max (wCell - 1) 1)) sd.a) *
        (uniformOfFintype ((i : Fin (K + 1)) → Fin (2 ^ i.val)) sd.thresh) *
        (uniformOfFintype ((i : Fin (K + 1)) → Fin (2 ^ i.val + (sd.thresh i).val))
          sd.slot) := by
  rcases sd with ⟨lr₀, a₀, thresh₀, slot₀⟩
  simp only [seedPMF, Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure]
  rw [PMF.bind_apply, tsum_eq_single lr₀]
  · rw [PMF.bind_apply, tsum_eq_single a₀]
    · rw [PMF.bind_apply, tsum_eq_single thresh₀]
      · rw [PMF.bind_apply, tsum_eq_single slot₀]
        · simp only [PMF.pure_apply, ↓reduceIte, mul_one, mul_assoc]
        · intro slot hs
          have hne : (⟨lr₀, a₀, thresh₀, slot₀⟩ : Seed wCell K) ≠ ⟨lr₀, a₀, thresh₀, slot⟩ := by
            intro he
            exact hs (funext fun i =>
              Fin.ext (congrArg (fun s : Seed wCell K => (s.slot i).val) he).symm)
          rw [PMF.pure_apply, ite_eq_right hne, mul_zero]
      · intro thresh ht
        rw [PMF.bind_apply, mul_eq_zero]
        exact Or.inr ((tsum_congr fun slot => by
          rw [PMF.pure_apply_of_ne _ _ (fun he => ht (congrArg Seed.thresh he).symm),
            mul_zero]).trans tsum_zero)
    · intro a ha
      rw [PMF.bind_apply, mul_eq_zero]
      exact Or.inr ((tsum_congr fun thresh => by
        rw [PMF.bind_apply, mul_eq_zero]
        exact Or.inr ((tsum_congr fun slot => by
          rw [PMF.pure_apply_of_ne _ _ (fun he => ha (congrArg Seed.a he).symm),
            mul_zero]).trans tsum_zero)).trans tsum_zero)
  · intro lr hlr
    rw [PMF.bind_apply, mul_eq_zero]
    exact Or.inr ((tsum_congr fun a => by
      rw [PMF.bind_apply, mul_eq_zero]
      exact Or.inr ((tsum_congr fun thresh => by
        rw [PMF.bind_apply, mul_eq_zero]
        exact Or.inr ((tsum_congr fun slot => by
          rw [PMF.pure_apply_of_ne _ _ (fun he => hlr (congrArg Seed.lr he).symm),
            mul_zero]).trans tsum_zero)).trans tsum_zero)).trans tsum_zero)

/-- Exact pointwise probability mass of `seedPMF wCell K`. -/
theorem seedPMF_apply (wCell K : ℕ) (sd : Seed wCell K) :
    seedPMF wCell K sd =
      ((wCell / 32 - wCell / 64 + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ((max (wCell - 1) 1 : ℕ) : ℝ≥0∞)⁻¹ *
        (∏ i : Fin (K + 1),
          ((2 ^ i.val : ℕ) : ℝ≥0∞)⁻¹ * ((sd.levelBound i : ℕ) : ℝ≥0∞)⁻¹) := by
  rw [seedPMF_eq_mul, Cslib.Probability.PMF.uniformOfFintype_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  have h1 : ∀ i : Fin (K + 1), ((2 ^ i.val : ℕ) : ℝ≥0∞) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos i.val))
  have h2 : ∀ i : Fin (K + 1), ((sd.levelBound i : ℕ) : ℝ≥0∞) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
      (Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (sd.levelBound_bounds i).1))
  rw [ENNReal.prod_inv_distrib (fun i _ _ _ _ => Or.inl (h1 i)),
    show (∏ i : Fin (K + 1), ((2 ^ i.val + (sd.thresh i).val : ℕ) : ℝ≥0∞)) =
      ∏ i : Fin (K + 1), ((sd.levelBound i : ℕ) : ℝ≥0∞) from rfl,
    ENNReal.prod_inv_distrib (fun i _ _ _ _ => Or.inl (h2 i)),
    mul_assoc, ← Finset.prod_mul_distrib]

private theorem prod_two_pow_odd (K : ℕ) :
    (∏ i : Fin (K + 1), 2 ^ (2 * i.val + 1)) = 2 ^ ((K + 1) ^ 2) := by
  induction K with
  | zero =>
    rw [show (0 + 1 : ℕ) = 1 from rfl, Fin.prod_univ_one]
    simp only [Fin.val_zero, mul_zero, zero_add, pow_one, one_pow]
  | succ K ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← pow_add, show (K + 1) ^ 2 + (2 * (K + 1) + 1) = (K + 1 + 1) ^ 2 by ring]

/-- Seed-space cardinality bound corresponding to `O(K ^ 2 + log wCell)` bits
([LiLiangYuZhou2024, Lemma 4.3(c)]). -/
theorem card_seed_le {wCell : ℕ} (hw : 1 ≤ wCell) (K : ℕ) :
    Fintype.card (Seed wCell K) ≤ wCell ^ 2 * 2 ^ ((K + 1) ^ 2) := by
  rw [Fintype.card_congr (Seed.equivSigma wCell K), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin, Fintype.card_fin]
  have h1 : wCell / 32 - wCell / 64 + 1 ≤ wCell := by omega
  have h2 : max (wCell - 1) 1 ≤ wCell := by omega
  have hsum : (∑ thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val),
      Fintype.card ((i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val))) ≤
      2 ^ ((K + 1) ^ 2) := by
    have hpt : ∀ thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val),
        Fintype.card ((i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)) ≤
          ∏ i : Fin (K + 1), 2 ^ (i.val + 1) := by
      intro thresh
      rw [Fintype.card_pi]
      refine Finset.prod_le_prod fun i _ => ?_
      rw [Fintype.card_fin, Nat.pow_succ]
      have hi := (thresh i).isLt
      omega
    calc (∑ thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val),
          Fintype.card ((i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)))
        ≤ ∑ _thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val), ∏ i : Fin (K + 1), 2 ^ (i.val + 1) :=
          Finset.sum_le_sum fun thresh _ => hpt thresh
      _ = (∏ i : Fin (K + 1), 2 ^ i.val) * (∏ i : Fin (K + 1), 2 ^ (i.val + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]
          simp only [Fintype.card_fin]
      _ = ∏ i : Fin (K + 1), 2 ^ (2 * i.val + 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add, show i.val + (i.val + 1) = 2 * i.val + 1 by omega]
      _ = 2 ^ ((K + 1) ^ 2) := prod_two_pow_odd K
  calc (wCell / 32 - wCell / 64 + 1) * (max (wCell - 1) 1 *
        ∑ thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val),
          Fintype.card ((i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)))
      ≤ wCell * (wCell * 2 ^ ((K + 1) ^ 2)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h2 hsum)
    _ = wCell ^ 2 * 2 ^ ((K + 1) ^ 2) := by ring

/-! ## Expectation helpers -/

private theorem sum_seedPMF_mul (wCell K : ℕ) (f : Seed wCell K → ℝ) :
    (∑ sd : Seed wCell K, (seedPMF wCell K sd).toReal * f sd) =
      ∑ lr : Fin (wCell / 32 - wCell / 64 + 1),
        (uniformOfFintype (Fin (wCell / 32 - wCell / 64 + 1)) lr).toReal *
          ∑ a : Fin (max (wCell - 1) 1),
            (uniformOfFintype (Fin (max (wCell - 1) 1)) a).toReal *
              ∑ thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val),
                (uniformOfFintype ((i : Fin (K + 1)) → Fin (2 ^ i.val)) thresh).toReal *
                  ∑ slot : (i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val),
                    (uniformOfFintype
                      ((i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)) slot).toReal *
                      f ⟨lr, a, thresh, slot⟩ := by
  rw [Fintype.sum_equiv (Seed.equivSigma wCell K)
    (fun sd => (seedPMF wCell K sd).toReal * f sd)
    (fun p => (seedPMF wCell K ((Seed.equivSigma wCell K).symm p)).toReal *
      f ((Seed.equivSigma wCell K).symm p)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun lr _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun thresh _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun slot _ => ?_
  dsimp only [Seed.equivSigma, Equiv.coe_fn_symm_mk]
  rw [seedPMF_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  ring

private theorem sum_uniform_pi_eval_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : ι → Type*} [∀ i, Fintype (π i)] [∀ i, Nonempty (π i)]
    (j : ι) (g : π j → ℝ) :
    (∑ f : ∀ i, π i, (uniformOfFintype (∀ i, π i) f).toReal * g (f j)) =
      ∑ x : π j, (uniformOfFintype (π j) x).toReal * g x := by
  rw [← Cslib.Probability.PMF.sum_map_mul (uniformOfFintype (∀ i, π i)) (fun f => f j) g,
    uniformOfFintype_pi_map_eval j]

private theorem sum_uniform_fin_unique_le {n : ℕ} [NeZero n] (p : Fin n → Prop)
    [DecidablePred p] (huniq : ∀ x y : Fin n, p x → p y → x = y) :
    (∑ x : Fin n, (uniformOfFintype (Fin n) x).toReal *
      (if p x then (1 : ℝ) else 0)) ≤ 1 / (n : ℝ) := by
  by_cases hex : ∃ x : Fin n, p x
  · obtain ⟨x₀, hx₀⟩ := hex
    rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ x₀)]
    · rw [ite_eq_left hx₀, mul_one, Cslib.Probability.PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin, one_div]
    · intro b _ hb
      rw [ite_eq_right (fun hpb => hb (huniq b x₀ hpb hx₀)), mul_zero]
  · have hz : ∀ x : Fin n, (if p x then (1 : ℝ) else 0) = 0 :=
      fun x => ite_eq_right (fun hx => hex ⟨x, hx⟩)
    simp only [hz, mul_zero, Finset.sum_const_zero]
    positivity

private theorem sum_uniform_fin_eq_le {n : ℕ} [NeZero n] (t : ℕ) :
    (∑ x : Fin n, (uniformOfFintype (Fin n) x).toReal *
      (if x.val = t then (1 : ℝ) else 0)) ≤ 1 / (n : ℝ) :=
  sum_uniform_fin_unique_le (fun x => x.val = t) fun _ _ hx hy =>
    Fin.ext (hx.trans hy.symm)

private theorem sum_uniform_fin_succ_mod_eq_le {n : ℕ} [NeZero n] (t : ℕ) :
    (∑ x : Fin n, (uniformOfFintype (Fin n) x).toReal *
      (if (x.val + 1) % n = t then (1 : ℝ) else 0)) ≤ 1 / (n : ℝ) := by
  refine sum_uniform_fin_unique_le (fun x => (x.val + 1) % n = t) fun x y hx hy => ?_
  have hxlt := x.isLt
  have hylt := y.isLt
  by_cases hx1 : x.val + 1 < n <;> by_cases hy1 : y.val + 1 < n
  · rw [Nat.mod_eq_of_lt hx1] at hx
    rw [Nat.mod_eq_of_lt hy1] at hy
    exact Fin.ext (by omega)
  · have hxe : x.val + 1 = t := (Nat.mod_eq_of_lt hx1).symm.trans hx
    have hye : (y.val + 1) = n := by omega
    rw [hye, Nat.mod_self] at hy
    omega
  · have hye : y.val + 1 = t := (Nat.mod_eq_of_lt hy1).symm.trans hy
    have hxe : x.val + 1 = n := by omega
    rw [hxe, Nat.mod_self] at hx
    omega
  · exact Fin.ext (by omega)

/-! ## Expected access count (Lemma 4.3(a)) -/

private theorem cast_ite_nat (b : Prop) [Decidable b] (c : ℕ) :
    ((if b then c else 0 : ℕ) : ℝ) = (c : ℝ) * (if b then (1 : ℝ) else 0) := by
  split_ifs <;> simp only [Nat.cast_zero, mul_zero, mul_one]

private theorem expect_rmw_given_prefix_aux {wCell K M : ℕ} (hhi : M / wCell ≤ 2 ^ K)
    (hlo : 2 ≤ M / wCell) (sd₀ : Seed wCell K) {c : ℕ} (hc1 : c ≤ 2 * wCell)
    (hc2 : c ≤ 1024 * sd₀.levelBound (sd₀.scaleIdx (M / wCell))) :
    (c : ℝ) * (1 / ((sd₀.levelBound (sd₀.scaleIdx (M / wCell)) : ℕ) : ℝ)) ≤
      min 1024 (16 * (wCell : ℝ) / ((M / wCell : ℕ) : ℝ)) := by
  let L := M / wCell
  let Lk := sd₀.levelBound (sd₀.scaleIdx L)
  have hLk_pos : 0 < Lk :=
    Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (sd₀.levelBound_bounds (sd₀.scaleIdx L)).1
  have h4Lk : L < 4 * Lk := sd₀.lt_four_mul_levelBound_scaleIdx hhi
  have hLkR : (0 : ℝ) < (Lk : ℝ) := Nat.cast_pos.mpr hLk_pos
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_min ?_ ?_
  · rw [mul_one_div, div_le_iff₀ hLkR]
    dsimp only [L, Lk]
    exact_mod_cast (by omega : c ≤ 1024 * sd₀.levelBound (sd₀.scaleIdx (M / wCell)))
  · rw [mul_one_div, div_le_div_iff₀ hLkR hLR]
    exact_mod_cast (calc c * L ≤ (2 * wCell) * (4 * Lk) := Nat.mul_le_mul hc1 (by omega)
      _ = 8 * wCell * Lk := by ring
      _ ≤ 16 * wCell * Lk := Nat.mul_le_mul_right Lk (by omega))

private theorem rmwCount_le_real {wCell K : ℕ} (lr : Fin (wCell / 32 - wCell / 64 + 1))
    (a : Fin (max (wCell - 1) 1)) (thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val))
    (M idx : ℕ) (slot : (i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)) :
    let sd₀ : Seed wCell K := ⟨lr, a, thresh, fun i =>
      ⟨0, Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (Nat.le_add_right _ _)⟩⟩
    let k := sd₀.scaleIdx (M / wCell)
    let Lk := sd₀.levelBound k
    (rmwCount wCell ⟨lr, a, thresh, slot⟩ M idx : ℝ) ≤
      if isShort wCell sd₀ M then
        1 + (wCell : ℝ) * (if (slot k).val = idx then (1 : ℝ) else 0) +
          ((M % wCell : ℕ) : ℝ) * (if ((slot k).val + 1) % Lk = idx then (1 : ℝ) else 0)
      else
        1 + ((M % wCell : ℕ) : ℝ) * (if (slot k).val = idx then (1 : ℝ) else 0) := by
  intro sd₀ k Lk
  have hle := Nat.cast_le (α := ℝ).mpr (rmwCount_le_indicator wCell ⟨lr, a, thresh, slot⟩ M idx)
  change _ ≤ ((1 + if isShort wCell sd₀ M = true then _ else _ : ℕ) : ℝ) at hle
  have h1 : ∀ x y : ℕ, (x = y) ↔ (y = x) := fun _ _ => eq_comm
  by_cases hsh : isShort wCell sd₀ M = true
  · rw [ite_eq_left hsh, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      cast_ite_nat, cast_ite_nat] at hle
    simp only [h1 idx] at hle
    rw [ite_eq_left hsh]
    rw [← add_assoc] at hle
    exact hle
  · rw [ite_eq_right hsh, Nat.cast_add, Nat.cast_one, cast_ite_nat] at hle
    simp only [h1 idx] at hle
    rw [ite_eq_right hsh]
    exact hle

private theorem expect_rmw_slot_sum_le {wCell K M : ℕ}
    (hlo : 2 ≤ M / wCell) (hhi : M / wCell ≤ 2 ^ K)
    (idx : ℕ) (lr : Fin (wCell / 32 - wCell / 64 + 1)) (a : Fin (max (wCell - 1) 1))
    (thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val)) (c₁ c₂ : ℕ)
    (hc1 : c₁ + c₂ ≤ 2 * wCell)
    (hc2 : c₁ + c₂ ≤ 1024 *
      (⟨lr, a, thresh, fun i =>
        ⟨0, Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (Nat.le_add_right _ _)⟩⟩ :
        Seed wCell K).levelBound
        ((⟨lr, a, thresh, fun i =>
          ⟨0, Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (Nat.le_add_right _ _)⟩⟩ :
          Seed wCell K).scaleIdx (M / wCell)))
    (hpt : ∀ slot : (i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val),
      let sd₀ : Seed wCell K := ⟨lr, a, thresh, fun i =>
        ⟨0, Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (Nat.le_add_right _ _)⟩⟩
      let k := sd₀.scaleIdx (M / wCell)
      let Lk := sd₀.levelBound k
      (rmwCount wCell ⟨lr, a, thresh, slot⟩ M idx : ℝ) ≤
        1 + (c₁ : ℝ) * (if (slot k).val = idx then (1 : ℝ) else 0) +
          (c₂ : ℝ) * (if ((slot k).val + 1) % Lk = idx then (1 : ℝ) else 0)) :
    (∑ slot : (i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val),
      (uniformOfFintype ((i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)) slot).toReal *
        (rmwCount wCell ⟨lr, a, thresh, slot⟩ M idx : ℝ)) ≤
      1 + min 1024 (16 * (wCell : ℝ) / ((M / wCell : ℕ) : ℝ)) := by
  let sd₀ : Seed wCell K := ⟨lr, a, thresh, fun i =>
    ⟨0, Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (Nat.le_add_right _ _)⟩⟩
  let k := sd₀.scaleIdx (M / wCell)
  let Lk := sd₀.levelBound k
  have hLk_pos : 0 < Lk := Nat.lt_of_lt_of_le (Nat.two_pow_pos k.val) (sd₀.levelBound_bounds k).1
  have : NeZero Lk := ⟨hLk_pos.ne'⟩
  refine (Finset.sum_le_sum fun slot _ =>
    mul_le_mul_of_nonneg_left (hpt slot) ENNReal.toReal_nonneg).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal_mul_const,
    mul_left_comm _ (c₁ : ℝ), mul_left_comm _ (c₂ : ℝ), ← Finset.mul_sum]
  rw [sum_uniform_pi_eval_mul (π := fun i => Fin (2 ^ i.val + (thresh i).val)) k
      (fun x => if x.val = idx then (1 : ℝ) else 0),
    sum_uniform_pi_eval_mul (π := fun i => Fin (2 ^ i.val + (thresh i).val)) k
      (fun x => if (x.val + 1) % Lk = idx then (1 : ℝ) else 0)]
  have hstep1 :=
    mul_le_mul_of_nonneg_left (sum_uniform_fin_eq_le (n := Lk) idx) (Nat.cast_nonneg c₁)
  have hstep2 :=
    mul_le_mul_of_nonneg_left (sum_uniform_fin_succ_mod_eq_le (n := Lk) idx) (Nat.cast_nonneg c₂)
  have hcomb := expect_rmw_given_prefix_aux hhi hlo sd₀ hc1 hc2
  rw [Nat.cast_add, add_mul] at hcomb
  exact (add_le_add (add_le_add_right hstep1 1) hstep2).trans (by
    rw [add_assoc]
    exact add_le_add_right hcomb 1)

private theorem expect_rmw_given_prefix_le {wCell K M : ℕ}
    (hlo : 2 ≤ M / wCell) (hhi : M / wCell ≤ 2 ^ K) (hst : SmallTail wCell M)
    (idx : ℕ) (lr : Fin (wCell / 32 - wCell / 64 + 1)) (a : Fin (max (wCell - 1) 1))
    (thresh : (i : Fin (K + 1)) → Fin (2 ^ i.val)) :
    (∑ slot : (i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val),
      (uniformOfFintype ((i : Fin (K + 1)) → Fin (2 ^ i.val + (thresh i).val)) slot).toReal *
        (rmwCount wCell ⟨lr, a, thresh, slot⟩ M idx : ℝ)) ≤
      1 + min 1024 (16 * (wCell : ℝ) / ((M / wCell : ℕ) : ℝ)) := by
  let sd₀ : Seed wCell K := ⟨lr, a, thresh, fun i =>
    ⟨0, Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (Nat.le_add_right _ _)⟩⟩
  let L := M / wCell
  let T := M % wCell
  let Lk := sd₀.levelBound (sd₀.scaleIdx L)
  have hw0 : 0 < wCell := Nat.pos_of_ne_zero fun hwz => by
    have h0 : M / wCell = 0 := hwz ▸ Nat.div_zero M
    omega
  have hT : T < wCell := Nat.mod_lt M hw0
  have h4Lk : L < 4 * Lk := sd₀.lt_four_mul_levelBound_scaleIdx hhi
  by_cases hsh : isShort wCell sd₀ M = true
  · have hlr : sd₀.lrVal < L := (of_decide_eq_true hsh).1
    have hlr_lo := (sd₀.lrVal_bounds).1
    exact expect_rmw_slot_sum_le hlo hhi idx lr a thresh wCell T (by omega)
      (by
        change wCell + T ≤ 1024 * Lk
        dsimp only [L, T, Lk] at hlr hlr_lo h4Lk hT ⊢
        omega)
      fun slot => (rmwCount_le_real lr a thresh M idx slot).trans_eq (ite_eq_left hsh)
  · have hT_bound : T ≤ 1024 * Lk := by
      dsimp only [L, T, Lk] at h4Lk hT ⊢
      by_cases hfew : L ≤ wCell / 32
      · have := hst hfew
        omega
      · omega
    exact expect_rmw_slot_sum_le hlo hhi idx lr a thresh T 0 (by omega)
      (by simpa only [Nat.add_zero] using hT_bound)
      fun slot => by
        have h := (rmwCount_le_real lr a thresh M idx slot).trans_eq (ite_eq_right hsh)
        simpa only [Nat.cast_zero, zero_mul, add_zero] using h

private theorem rmwCount_le_of_div_lt_two {wCell K M : ℕ} (sd : Seed wCell K)
    (hst : SmallTail wCell M) (hlt : M / wCell < 2) (idx : ℕ) :
    (rmwCount wCell sd M idx : ℝ) ≤
      1 + min 1024 (16 * (wCell : ℝ) / ((M / wCell : ℕ) : ℝ)) := by
  have hmin : 0 ≤ min (1024 : ℝ) (16 * (wCell : ℝ) / ((M / wCell : ℕ) : ℝ)) :=
    le_min (by norm_num) (by positivity)
  have hind := rmwCount_le_indicator wCell sd M idx
  by_cases h0 : M / wCell = 0
  · have hm0 : M % wCell = 0 := by
      have := hst (by omega : M / wCell ≤ wCell / 32)
      omega
    have hsh : isShort wCell sd M = false := by
      dsimp only [isShort]
      exact decide_eq_false (by omega)
    rw [hsh, hm0] at hind
    simp only [Bool.false_eq_true, ↓reduceIte, ite_self, Nat.add_zero] at hind
    have h1r : (rmwCount wCell sd M idx : ℝ) ≤ 1 := by exact_mod_cast hind
    linarith
  · have h1 : M / wCell = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.pos_of_ne_zero h0)
    have hw1 : 1 ≤ wCell := Nat.pos_of_ne_zero fun hwz => by
      rw [hwz, Nat.div_zero] at h1
      omega
    have hmod : M % wCell < wCell := Nat.mod_lt M hw1
    have hpt : (rmwCount wCell sd M idx : ℝ) ≤ 1 + min 1024 (16 * (wCell : ℝ)) := by
      by_cases hw64 : 64 ≤ wCell
      · have hlr := sd.lrVal_bounds.1
        have hsh : isShort wCell sd M = false := by
          dsimp only [isShort]
          exact decide_eq_false (by omega)
        have htail := hst (by omega : M / wCell ≤ wCell / 32)
        rw [h1, Nat.mul_one] at htail
        rw [hsh] at hind
        simp only [Bool.false_eq_true, ↓reduceIte] at hind
        have h16 : rmwCount wCell sd M idx ≤ 1 + 15 := by
          split_ifs at hind <;> omega
        have h16r : (rmwCount wCell sd M idx : ℝ) ≤ 1 + 15 := by exact_mod_cast h16
        have hw64r : (64 : ℝ) ≤ wCell := by exact_mod_cast hw64
        have hmin15 : (15 : ℝ) ≤ min 1024 (16 * (wCell : ℝ)) := le_min (by norm_num) (by linarith)
        linarith
      · have h2w : rmwCount wCell sd M idx ≤ 1 + 2 * wCell := by
          split_ifs at hind <;> omega
        have h2wr : (rmwCount wCell sd M idx : ℝ) ≤ 1 + 2 * (wCell : ℝ) := by exact_mod_cast h2w
        have hw64r : (wCell : ℝ) ≤ 63 := by exact_mod_cast (by omega : wCell ≤ 63)
        have hmin2w : 2 * (wCell : ℝ) ≤ min 1024 (16 * (wCell : ℝ)) :=
          le_min (by linarith) (by linarith)
        linarith
    rw [h1, Nat.cast_one, div_one]
    exact hpt

/-- Expected weighted `SplitOp` access count of one `TailedOp.rmw` under `seedPMF`
([LiLiangYuZhou2024, Lemma 4.3(a)]): at most `1 + min 1024 (16 * wCell / (M / wCell))`. -/
theorem expect_rmw_le {wCell K M : ℕ}
    (hhi : M / wCell ≤ 2 ^ K) (hst : SmallTail wCell M) (idx : ℕ) :
    (∑ sd : Seed wCell K,
      (seedPMF wCell K sd).toReal * (rmwCount wCell sd M idx : ℝ)) ≤
      1 + min 1024 (16 * (wCell : ℝ) / ((M / wCell : ℕ) : ℝ)) := by
  by_cases hlo : 2 ≤ M / wCell
  · rw [sum_seedPMF_mul wCell K (fun sd => (rmwCount wCell sd M idx : ℝ))]
    refine Cslib.Probability.PMF.sum_mul_le _ _ _ fun lr => ?_
    refine Cslib.Probability.PMF.sum_mul_le _ _ _ fun a => ?_
    refine Cslib.Probability.PMF.sum_mul_le _ _ _ fun thresh => ?_
    exact expect_rmw_given_prefix_le hlo hhi hst idx lr a thresh
  · have hsum : (∑ sd : Seed wCell K,
        (seedPMF wCell K sd).toReal * (rmwCount wCell sd M idx : ℝ)) ≤
        ∑ sd : Seed wCell K, (seedPMF wCell K sd).toReal *
          (1 + min 1024 (16 * (wCell : ℝ) / ((M / wCell : ℕ) : ℝ))) :=
      Finset.sum_le_sum fun sd _ => mul_le_mul_of_nonneg_left
        (rmwCount_le_of_div_lt_two sd hst (by omega) idx) ENNReal.toReal_nonneg
    rw [Cslib.Probability.PMF.sum_toReal_mul_const] at hsum
    exact hsum

/-! ## Expected resize count (Lemma 4.3(b)) -/

private theorem prob_lrVal_eq_le {wCell : ℕ} (hw : 1 ≤ wCell) (K t : ℕ) :
    (∑ sd : Seed wCell K,
      (seedPMF wCell K sd).toReal * (if sd.lrVal = t then (1 : ℝ) else 0)) ≤
      64 / (wCell : ℝ) := by
  rw [sum_seedPMF_mul]
  have hpt : ∀ lr a thresh slot,
      (if (⟨lr, a, thresh, slot⟩ : Seed wCell K).lrVal = t then (1 : ℝ) else 0) =
        if wCell / 64 + lr.val = t then 1 else 0 := fun _ _ _ _ => rfl
  simp only [hpt, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hn : 0 < wCell / 32 - wCell / 64 + 1 := Nat.succ_pos _
  have hle := sum_uniform_fin_unique_le (n := wCell / 32 - wCell / 64 + 1)
    (fun x => wCell / 64 + x.val = t) fun _ _ hx hy => Fin.ext (by omega)
  refine hle.trans ?_
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hw)]
  exact_mod_cast (by omega : 1 * wCell ≤ 64 * (wCell / 32 - wCell / 64 + 1))

private theorem prob_a_eq_le {wCell : ℕ} (hw : 1 ≤ wCell) (K t : ℕ) :
    (∑ sd : Seed wCell K,
      (seedPMF wCell K sd).toReal * (if sd.a.val = t then (1 : ℝ) else 0)) ≤
      2 / (wCell : ℝ) := by
  rw [sum_seedPMF_mul]
  have hpt : ∀ lr a thresh slot,
      (if (⟨lr, a, thresh, slot⟩ : Seed wCell K).a.val = t then (1 : ℝ) else 0) =
        if a.val = t then 1 else 0 := fun _ _ _ _ => rfl
  simp only [hpt, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hn : 0 < max (wCell - 1) 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  have : NeZero (max (wCell - 1) 1) := ⟨hn.ne'⟩
  have hle := sum_uniform_fin_eq_le (n := max (wCell - 1) 1) t
  refine hle.trans ?_
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hw)]
  exact_mod_cast (by omega : 1 * wCell ≤ 2 * max (wCell - 1) 1)

private theorem prob_levelBound_eq_le (wCell K : ℕ) (i : Fin (K + 1)) (t : ℕ) :
    (∑ sd : Seed wCell K,
      (seedPMF wCell K sd).toReal * (if sd.levelBound i = t then (1 : ℝ) else 0)) ≤
      1 / ((2 ^ i.val : ℕ) : ℝ) := by
  rw [sum_seedPMF_mul]
  have hpt : ∀ lr a thresh slot,
      (if (⟨lr, a, thresh, slot⟩ : Seed wCell K).levelBound i = t then (1 : ℝ) else 0) =
        if 2 ^ i.val + (thresh i).val = t then 1 else 0 := fun _ _ _ _ => rfl
  simp only [hpt, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [sum_uniform_pi_eval_mul (π := fun j => Fin (2 ^ j.val)) i
    (fun x => if 2 ^ i.val + x.val = t then (1 : ℝ) else 0)]
  have : NeZero (2 ^ i.val) := ⟨(Nat.two_pow_pos i.val).ne'⟩
  exact sum_uniform_fin_unique_le (n := 2 ^ i.val) (fun x => 2 ^ i.val + x.val = t)
    fun _ _ hx hy => Fin.ext (by omega)

private theorem resizeOps_le_indicators {wCell K M M' : ℕ}
    (sd : Seed wCell K) (hst : SmallTail wCell M) (hst' : SmallTail wCell M')
    (hstep : ResizeStep wCell M M') (hlo : 2 ≤ min (M / wCell) (M' / wCell)) :
    let lmin := min (M / wCell) (M' / wCell)
    let tmin := min (M % wCell) (M' % wCell)
    let i : Fin (K + 1) := ⟨min (Nat.log 2 lmin) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    (resizeOps wCell sd M M' : ℝ) ≤
      7 +
        4 * (wCell : ℝ) * (if sd.lrVal = lmin then (1 : ℝ) else 0) +
        4 * (wCell : ℝ) * (if sd.a.val = tmin then (1 : ℝ) else 0) +
        512 * ((2 ^ i.val : ℕ) : ℝ) * (if sd.levelBound i = lmin then (1 : ℝ) else 0) := by
  intro lmin tmin i
  have h1_nonneg : 0 ≤ 4 * (wCell : ℝ) * (if sd.lrVal = lmin then (1 : ℝ) else 0) := by
    positivity
  have h2_nonneg : 0 ≤ 4 * (wCell : ℝ) * (if sd.a.val = tmin then (1 : ℝ) else 0) := by
    positivity
  have h3_nonneg : 0 ≤ 512 * ((2 ^ i.val : ℕ) : ℝ) *
      (if sd.levelBound i = lmin then (1 : ℝ) else 0) := by
    positivity
  by_cases hf : isFastResize wCell sd M M' = true
  · have hfast : (resizeOps wCell sd M M' : ℝ) ≤ 4 :=
      Nat.cast_le.mpr (resizeOps_le_of_fast sd hf)
    linarith
  · have hff : isFastResize wCell sd M M' = false := Bool.eq_false_iff.mpr hf
    have hw : 1 ≤ wCell := Nat.pos_of_ne_zero fun hwz => by
      have h0 : M / wCell = 0 := hwz ▸ Nat.div_zero M
      omega
    have hstep_le := resizeOps_le_of_step sd hstep
    have hb1 := bitLen_lt hw sd M
    have hb2 := bitLen_lt hw sd M'
    have hm1 := bitLen_le_mul sd hst
    have hm2 := bitLen_le_mul sd hst'
    have hbound_w : resizeOps wCell sd M M' ≤ 7 + 4 * wCell := by omega
    obtain ⟨hd1, hd2⟩ := hstep.div_diff_le_one
    have hbound_l : resizeOps wCell sd M M' ≤ 7 + 256 * (lmin + 1) := by omega
    rcases not_isFastResize_cases sd hstep hff with ⟨hne, hsc⟩ | ⟨_, hlr⟩ | ⟨_, ha⟩
    · have hne_succ : sd.scaleIdx lmin ≠ sd.scaleIdx (lmin + 1) := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hm' : M' / wCell = lmin + 1 := by omega
          rw [show M / wCell = lmin by omega, hm'] at hsc
          exact hsc
        · have hm : M / wCell = lmin + 1 := by omega
          rw [show M' / wCell = lmin by omega, hm] at hsc
          exact hsc.symm
      have heq_lvl := (sd.scaleIdx_ne_succ_iff hlo).mp hne_succ
      change sd.levelBound i = lmin at heq_lvl
      have hlt_pow := (sd.levelBound_bounds i).2
      rw [heq_lvl, Nat.pow_succ] at hlt_pow
      have hbound_pow : resizeOps wCell sd M M' ≤ 7 + 512 * 2 ^ i.val := by omega
      have hR : (resizeOps wCell sd M M' : ℝ) ≤ 7 + 512 * ((2 ^ i.val : ℕ) : ℝ) := by
        exact_mod_cast hbound_pow
      rw [ite_eq_left heq_lvl, mul_one]
      linarith
    · rw [ite_eq_left hlr, mul_one]
      have hR : (resizeOps wCell sd M M' : ℝ) ≤ 7 + 4 * (wCell : ℝ) := by exact_mod_cast hbound_w
      linarith
    · rw [ite_eq_left ha, mul_one]
      have hR : (resizeOps wCell sd M M' : ℝ) ≤ 7 + 4 * (wCell : ℝ) := by exact_mod_cast hbound_w
      linarith

/-- Expected weighted `SplitOp` count (accesses plus allocations/releases) of a single-step
resize under `seedPMF` ([LiLiangYuZhou2024, Lemma 4.3(b)]): at most `3000`. -/
theorem expect_resize_le {wCell K M M' : ℕ}
    (hst : SmallTail wCell M) (hst' : SmallTail wCell M')
    (hstep : ResizeStep wCell M M') :
    (∑ sd : Seed wCell K,
      (seedPMF wCell K sd).toReal * (resizeOps wCell sd M M' : ℝ)) ≤ 3000 := by
  let lmin := min (M / wCell) (M' / wCell)
  let tmin := min (M % wCell) (M' % wCell)
  let i : Fin (K + 1) := ⟨min (Nat.log 2 lmin) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  by_cases hlo : 2 ≤ lmin
  · refine (Finset.sum_le_sum fun sd _ => mul_le_mul_of_nonneg_left
        (resizeOps_le_indicators sd hst hst' hstep hlo) ENNReal.toReal_nonneg).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal_mul_const,
      mul_left_comm _ (4 * (wCell : ℝ)),
      mul_left_comm _ (512 * ((2 ^ min (Nat.log 2 (min (M / wCell) (M' / wCell))) K : ℕ) : ℝ)),
      ← Finset.mul_sum]
    have hw : 1 ≤ wCell := Nat.pos_of_ne_zero fun hwz => by
      have h0 : M / wCell = 0 := hwz ▸ Nat.div_zero M
      omega
    have hw_ne : (wCell : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : ((2 ^ i.val : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.two_pow_pos i.val)).ne'
    have hp1 := mul_le_mul_of_nonneg_left (prob_lrVal_eq_le hw K lmin)
      (by positivity : 0 ≤ 4 * (wCell : ℝ))
    have hp2 := mul_le_mul_of_nonneg_left (prob_a_eq_le hw K tmin)
      (by positivity : 0 ≤ 4 * (wCell : ℝ))
    have hp3 := mul_le_mul_of_nonneg_left (prob_levelBound_eq_le wCell K i lmin)
      (by positivity : 0 ≤ 512 * ((2 ^ i.val : ℕ) : ℝ))
    rw [show 4 * (wCell : ℝ) * (64 / (wCell : ℝ)) = 256 by
      rw [mul_assoc, mul_div_cancel₀ _ hw_ne]
      ring] at hp1
    rw [show 4 * (wCell : ℝ) * (2 / (wCell : ℝ)) = 8 by
      rw [mul_assoc, mul_div_cancel₀ _ hw_ne]
      ring] at hp2
    rw [show 512 * ((2 ^ i.val : ℕ) : ℝ) * (1 / ((2 ^ i.val : ℕ) : ℝ)) = 512 by
      rw [mul_assoc, mul_one_div, div_self hpow_ne, mul_one]] at hp3
    dsimp only [i, lmin, tmin] at hp1 hp2 hp3
    linarith
  · obtain ⟨hd1, hd2⟩ := hstep.div_diff_le_one
    have hpt : ∀ sd : Seed wCell K, (resizeOps wCell sd M M' : ℝ) ≤ 3000 := fun sd => by
      have hm1 := bitLen_le_mul sd hst
      have hm2 := bitLen_le_mul sd hst'
      have hst_le := resizeOps_le_of_step sd hstep
      exact_mod_cast (by omega : resizeOps wCell sd M M' ≤ 3000)
    exact (Finset.sum_le_sum fun sd _ =>
      mul_le_mul_of_nonneg_left (hpt sd) ENNReal.toReal_nonneg).trans
      (by rw [Cslib.Probability.PMF.sum_toReal_mul_const])

/-! ## Boundary witnesses -/

/-- Non-uniformity and concrete-parameter witness: `seedPMF wCell K` differs from
`PMF.uniformOfFintype (Seed wCell K)` whenever `1 ≤ K` (verified at `wCell = 1, K = 1`), and
`card_seed_le`, `expect_rmw_le`, and `expect_resize_le` apply at concrete admissible parameters
(`wCell = 64, K = 3, M = 128, M' = 129`, plus `M = 0`). -/
private example :
    seedPMF 1 1 ≠ uniformOfFintype (Seed 1 1) ∧
      Fintype.card (Seed 64 3) ≤ 64 ^ 2 * 2 ^ ((3 + 1) ^ 2) ∧
      (∑ sd : Seed 64 3, (seedPMF 64 3 sd).toReal * (rmwCount 64 sd 128 0 : ℝ)) ≤
        1 + min 1024 (16 * (64 : ℝ) / ((128 / 64 : ℕ) : ℝ)) ∧
      (∑ sd : Seed 64 3, (seedPMF 64 3 sd).toReal * (rmwCount 64 sd 0 0 : ℝ)) ≤
        1 + min 1024 (16 * (64 : ℝ) / ((0 / 64 : ℕ) : ℝ)) ∧
      (∑ sd : Seed 64 3, (seedPMF 64 3 sd).toReal * (resizeOps 64 sd 128 129 : ℝ)) ≤ 3000 := by
  have hne : seedPMF 1 1 ≠ uniformOfFintype (Seed 1 1) := by
    let sd0 : Seed 1 1 := default
    let sd1 : Seed 1 1 :=
      { sd0 with
        thresh := fun i => ⟨if i.val = 1 then 1 else 0, by fin_cases i <;> decide⟩
        slot := fun i => ⟨0, Nat.lt_of_lt_of_le (Nat.two_pow_pos i.val) (Nat.le_add_right _ _)⟩ }
    intro heq
    have h1 := congrArg (fun p : PMF (Seed 1 1) => p sd0) heq
    have h2 := congrArg (fun p : PMF (Seed 1 1) => p sd1) heq
    rw [seedPMF_apply, Cslib.Probability.PMF.uniformOfFintype_apply] at h1 h2
    have heq_p := congrArg ENNReal.toReal (h1.trans h2.symm)
    rw [Fin.prod_univ_two, Fin.prod_univ_two] at heq_p
    have hlb0 : (sd0.levelBound 0 : ℕ) = 1 := rfl
    have hlb0' : (sd1.levelBound 0 : ℕ) = 1 := rfl
    have hlb1 : (sd0.levelBound 1 : ℕ) = 2 := rfl
    have hlb1' : (sd1.levelBound 1 : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, hlb0, hlb0', hlb1, hlb1', pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_one] at heq_p
    norm_num at heq_p
  exact ⟨hne, card_seed_le (by decide) 3,
    expect_rmw_le (by decide) (fun _ => by decide) 0,
    expect_rmw_le (by decide) (fun _ => by decide) 0,
    expect_resize_le (fun _ => by decide) (fun _ => by decide) (Or.inl rfl)⟩

end Cslib.DataStructure.Succinct.RandomSwap

end
