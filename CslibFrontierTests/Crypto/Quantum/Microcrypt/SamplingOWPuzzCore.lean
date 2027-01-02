/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.ClosedForm

/-!
# Tests for Oracle-Preserving Sampling-to-Distributional One-Way Puzzle Reduction

Strict `module` client tests exercising `CslibFrontier.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore`
with concrete zero-hypothesis non-vacuity witnesses:

1. Chain-rule and small-conditional avoidance checks (`prod_condBitDist_eq`,
   `prod_condBitDist_toReal_eq`, `small_conditional_avoidance`) on a concrete non-uniform `2`-bit
   biased distribution (`Pr[00] = Pr[01] = 3 / 8`, `Pr[10] = Pr[11] = 1 / 8`).
2. Non-degenerate infinite XOR-masked family `xorBiasedFamily n` (`n ≥ 1`) witnessing
   `AntiConcentrates (xorBiasedFamily n) (3 / 2) (1 / 2)` and
   `HasHiding (xorBiasedFamily n) (xorHide n) 0`, with both an exact inverter (`TV = 0`,
   invoking `sum_coord_dist_eq_mul_prefixInverterTVError`) and an imperfect uniform inverter
   (`TV > 0` at `n = 2`).
3. Concrete zero-hypothesis instantiations of `telescopingSampleCount_le`,
   `telescopingSampleCount_le_polySchedule`, `telescoping_mult_approx_of_distInverter`,
   `telescoping_mult_approx_of_distInverter_le`, `zeroProbApproximator_joint_success_ge`,
   `zeroProbApproximator_instance_fraction_ge`, and `zeroProbApproximator_of_distInverter_le` at
   `n = 2`, `ε = 1 / 4`, `δ = 1 / 4`, `α = 3 / 2`, `c = 1 / 2`.
4. Infinite-family asymptotic instantiations (`zeroProbApproximator_infOften_of_not_distOWPuzz`,
   `isPrefixDistOWPuzz_of_zeroProbApproximator_fail`,
   `isPrefixDistOWPuzz_io_of_zeroProbApproximator_fail_io`) on `xorBiasedEnsemble` using the
   explicit natural-coefficient polynomial schedule `xorPolySchedule` (`0 < xorPolySchedule lam`),
   including both positive and negative quantifier-order separation witnesses on inverse-polynomial
   error inverters `mixUnifInverter k`.
-/

public section

namespace CslibFrontierTests.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore

open Finset Cslib Cslib.Probability Cslib.Crypto.Quantum.Microcrypt
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Concrete Non-Uniform XOR-Masked Biased Product Family -/

/-- A biased coin assigning probability `3 / 4` to `false` and `1 / 4` to `true`. -/
noncomputable def biasedCoin34 : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (3 / 4)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private theorem biasedCoin34_false_toReal : (biasedCoin34 false).toReal = 3 / 4 := by
  change (ENNReal.ofReal (3 / 4)).toReal = 3 / 4
  exact ENNReal.toReal_ofReal (by norm_num)

private theorem biasedCoin34_true_toReal : (biasedCoin34 true).toReal = 1 / 4 := by
  change (ENNReal.ofReal (1 / 4)).toReal = 1 / 4
  exact ENNReal.toReal_ofReal (by norm_num)

/-- Non-uniform `n`-bit distribution (`n ≥ 1`): bit `0` is `biasedCoin34` (`3/4` vs `1/4`), and
all remaining bits are independent uniform coins. -/
noncomputable def baseDist (n : ℕ) : PMF (BitString n) :=
  PMF.pi fun i : Fin n => if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool

private theorem baseDist_apply_toReal {n : ℕ} (hn : 0 < n) (x : BitString n) :
    (baseDist n x).toReal =
      (if x ⟨0, hn⟩ then (1 / 2 : ℝ) else (3 / 2 : ℝ)) / (2 ^ n : ℝ) := by
  rw [baseDist, PMF.pi_apply, ENNReal.toReal_prod]
  have hsplit :
      (∏ i : Fin n,
          ((if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool) (x i)).toReal) =
        (biasedCoin34 (x ⟨0, hn⟩)).toReal *
          ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, (PMF.uniformOfFintype Bool (x i)).toReal := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    simp only [hne, ↓reduceIte]
  rw [hsplit]
  have hrest :
      (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (PMF.uniformOfFintype Bool (x i)).toReal) =
        ((2 : ℝ)⁻¹) ^ (n - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        (PMF.uniformOfFintype Bool (x i)).toReal = (2 : ℝ)⁻¹ := fun i _ => by
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hrest]
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel, pow_succ']
  cases hx : x ⟨0, hn⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, biasedCoin34_false_toReal, h2pow, inv_pow]
    field_simp
    norm_num
  · simp only [↓reduceIte, biasedCoin34_true_toReal, h2pow, inv_pow]
    field_simp
    norm_num

private def xorMask {n : ℕ} (s y : BitString n) : BitString n :=
  fun i => xor (y i) (s i)

private theorem xorMask_involutive {n : ℕ} (s : BitString n) :
    Function.Involutive (xorMask s) := fun y => by
  funext i
  change xor (xor (y i) (s i)) (s i) = y i
  cases y i <;> cases s i <;> rfl

/-- Infinite XOR-masked biased sampling family `F_n` on `n`-bit strings (`n ≥ 1`). -/
noncomputable def xorBiasedFamily (n : ℕ) : SamplingFamily (BitString n) n where
  prior := PMF.uniformOfFintype (BitString n)
  sample s := (baseDist n).map (xorMask s)

/-- Hiding map `Hide(s, x) := s ⊕ x`. -/
def xorHide (n : ℕ) (s x : BitString n) : BitString n :=
  fun i => xor (s i) (x i)

private theorem xorBiasedFamily_sample_apply {n : ℕ} (s y : BitString n) :
    (xorBiasedFamily n).sample s y = baseDist n (xorMask s y) := by
  rw [xorBiasedFamily, PMF.map_apply, tsum_eq_single (xorMask s y)]
  · rw [xorMask_involutive s y, ite_eq_left rfl]
  · intro z hz
    have hne : y ≠ xorMask s z := fun h => by
      apply hz
      have := congrArg (xorMask s) h
      rw [xorMask_involutive s z] at this
      exact this.symm
    simp only [hne, ↓reduceIte]

private theorem xorHide_involutive (n : ℕ) (s x : BitString n) :
    xorHide n (xorHide n s x) x = s := by
  funext i
  change xor (xor (s i) (x i)) (x i) = s i
  cases s i <;> cases x i <;> rfl

theorem xorBiasedFamily_hasHiding (n : ℕ) :
    HasHiding (xorBiasedFamily n) (xorHide n) 0 where
  prob_eq s x := by
    rw [xorBiasedFamily_sample_apply, xorBiasedFamily_sample_apply]
    congr 1
    funext i
    change xor (x i) (xor (s i) (x i)) = xor false (s i)
    cases x i <;> cases s i <;> rfl
  dist_le := by
    let e : BitString n × BitString n ≃ BitString n × BitString n :=
      { toFun := fun p => (xorHide n p.1 p.2, p.2)
        invFun := fun p => (xorHide n p.1 p.2, p.2)
        left_inv := fun ⟨s, x⟩ => Prod.ext (xorHide_involutive n s x) rfl
        right_inv := fun ⟨s, x⟩ => Prod.ext (xorHide_involutive n s x) rfl }
    have hpair : ∀ f : BitString n × BitString n → BitString n × BitString n,
        ((xorBiasedFamily n).prior.bind fun s =>
            (PMF.uniformOfFintype (BitString n)).map fun x => f (s, x)) =
          (PMF.uniformOfFintype (BitString n × BitString n)).map f := fun f => by
      rw [← PMF.uniformOfFintype_prod, xorBiasedFamily]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have h1 :
        ((xorBiasedFamily n).prior.bind fun s =>
            (PMF.uniformOfFintype (BitString n)).map fun x => (xorHide n s x, x)) =
          (PMF.uniformOfFintype (BitString n × BitString n)).map e := hpair e
    have h2 :
        ((xorBiasedFamily n).prior.bind fun s =>
            (PMF.uniformOfFintype (BitString n)).map fun x => (s, x)) =
          (PMF.uniformOfFintype (BitString n × BitString n)).map id := hpair id
    rw [h1, h2, PMF.map_id, PMF.uniformOfFintype_map_equiv e, dist_self]

private theorem card_bitString_fst_false {n : ℕ} (hn : 0 < n) :
    2 * (Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = false).card = 2 ^ n := by
  let flip : BitString n → BitString n := fun s i => if i = ⟨0, hn⟩ then !s i else s i
  have hbij :
      (Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = false).card =
        (Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = true).card :=
    Finset.card_bij (fun s _ => flip s)
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip, ↓reduceIte] at hs ⊢
        rw [hs]
        rfl)
      (fun s₁ _ s₂ _ h => by
        funext i
        have hi := congrFun h i
        by_cases h0 : i = ⟨0, hn⟩
        · subst h0
          simp only [flip, ↓reduceIte, Bool.not_inj_iff] at hi
          exact hi
        · simp only [flip, h0, ↓reduceIte] at hi
          exact hi)
      (fun t ht => by
        refine ⟨flip t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip, ↓reduceIte] at ht ⊢
          rw [ht]
          rfl
        · funext i
          by_cases h0 : i = ⟨0, hn⟩
          · subst h0
            simp only [flip, ↓reduceIte, Bool.not_not]
          · simp only [flip, h0, ↓reduceIte])
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
    (p := fun s => s ⟨0, hn⟩ = false)
  have hnot : (Finset.univ.filter fun s : BitString n => ¬ s ⟨0, hn⟩ = false) =
      Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = true := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false]
  rw [hnot, ← hbij, Finset.card_univ, Cslib.BitString.card] at htot
  omega

theorem xorBiasedFamily_antiConcentrates {n : ℕ} (hn : 0 < n) :
    AntiConcentrates (xorBiasedFamily n) (3 / 2) (1 / 2) := by
  rw [AntiConcentrates, PMF.toOuterMeasure_apply_toReal]
  have hchar : ∀ s : BitString n,
      ((3 / 2 : ℝ) / (2 ^ n : ℝ) ≤ ((xorBiasedFamily n).sample s (zeroBits n)).toReal) ↔
        s ⟨0, hn⟩ = false := by
    intro s
    have hzero : xorMask s (zeroBits n) = s := by
      funext i
      change xor false (s i) = s i
      cases s i <;> rfl
    rw [xorBiasedFamily_sample_apply, hzero, baseDist_apply_toReal hn]
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    cases hs : s ⟨0, hn⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
    · simp only [↓reduceIte, Bool.true_eq_false, iff_false, not_le]
      exact div_lt_div_of_pos_right (by norm_num) h2pos
  have hsum :
      (∑ s : BitString n,
          if s ∈ {θ | (3 / 2 : ℝ) / (2 ^ n : ℝ) ≤
              ((xorBiasedFamily n).sample θ (zeroBits n)).toReal}
          then ((xorBiasedFamily n).prior s).toReal else 0) =
        ((Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = false).card : ℝ) / (2 ^ n : ℝ) := by
    have hterm : ∀ s : BitString n,
        (if s ∈ {θ | (3 / 2 : ℝ) / (2 ^ n : ℝ) ≤
            ((xorBiasedFamily n).sample θ (zeroBits n)).toReal}
          then ((xorBiasedFamily n).prior s).toReal else 0) =
        if s ⟨0, hn⟩ = false then ((2 ^ n : ℝ))⁻¹ else 0 := fun s => by
      simp only [Set.mem_ofPred_eq, hchar s]
      simp only [xorBiasedFamily, PMF.uniformOfFintype_apply, Cslib.BitString.card,
        ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum]
  have hcardR : (2 : ℝ) * ((Finset.univ.filter fun s : BitString n => s ⟨0, hn⟩ = false).card : ℝ) =
      (2 ^ n : ℝ) := by exact_mod_cast card_bitString_fst_false hn
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [le_div_iff₀ h2pos]
  linarith

/-! ### 2. Zero-Hypothesis Chain-Rule, Small-Conditional, and Inverter Witnesses -/

/-- Concrete `n = 2` witness exercising `prod_condBitDist_eq`, `prod_condBitDist_toReal_eq`, and
`small_conditional_avoidance` on `baseDist 2`. -/
theorem witness_chainRule_and_smallConditional_n2 (x : BitString 2) :
    (∏ i : Fin 2, condBitDist (baseDist 2) i (bitPrefix i.isLt.le x) (x i)) = baseDist 2 x ∧
      (∏ i : Fin 2, (condBitDist (baseDist 2) i (bitPrefix i.isLt.le x) (x i)).toReal) =
        (baseDist 2 x).toReal ∧
      ((baseDist 2).toOuterMeasure
        {y | ∃ i : Fin 2, (condBitDist (baseDist 2) i (bitPrefix i.isLt.le y) (y i)).toReal <
          (1 / 4 : ℝ) / 2}).toReal ≤ 1 / 4 :=
  ⟨prod_condBitDist_eq (baseDist 2) x,
   prod_condBitDist_toReal_eq (baseDist 2) x,
   small_conditional_avoidance (by omega) (baseDist 2) (by norm_num) (by norm_num)⟩

/-- Exact conditional inverter achieving zero expected conditional TV error. -/
noncomputable def exactInverter {Θ : Type*} {n : ℕ} (F : SamplingFamily Θ n) :
    KeyedPrefixPuzzle Θ n → PMF Bool :=
  fun p => condBitDist (F.sample p.key) p.idx p.pref

private theorem prefixInverterTVError_exactInverter {Θ : Type*} [Fintype Θ] {n : ℕ}
    (F : SamplingFamily Θ n) (hn : 0 < n) :
    prefixInverterTVError F hn (exactInverter F) = 0 := by
  have hsum := sum_coord_dist_eq_mul_prefixInverterTVError F hn (exactInverter F)
  have hz :
      (∑ θ : Θ, (F.prior θ).toReal *
        ∑ x : BitString n, (F.sample θ x).toReal *
          ∑ i : Fin n,
            dist (condBitDist (F.sample θ) i (bitPrefix i.isLt.le x))
              (exactInverter F ⟨θ, i, bitPrefix i.isLt.le x⟩)) = 0 := by
    refine Finset.sum_eq_zero fun θ _ => ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro x _
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    exact dist_self _
  rw [hz] at hsum
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact (mul_eq_zero.mp hsum.symm).resolve_left hn0

private theorem xorBiasedFamily2_condBitDist_zero :
    condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) 0
      (bitPrefix (0 : Fin 2).isLt.le (zeroBits 2)) = biasedCoin34 := by
  ext b
  have hfst : (prefixBitJoint ((xorBiasedFamily 2).sample (zeroBits 2)) 0).map Prod.fst =
      prefixDist ((xorBiasedFamily 2).sample (zeroBits 2)) (Nat.zero_le 2) := by
    rw [prefixBitJoint, prefixDist, PMF.map_comp]
    rfl
  have hzero1 : prefixDist ((xorBiasedFamily 2).sample (zeroBits 2)) (Nat.zero_le 2)
      (bitPrefix (0 : Fin 2).isLt.le (zeroBits 2)) = 1 := by
    rw [prefixDist, PMF.map_apply, ← ((xorBiasedFamily 2).sample (zeroBits 2)).tsum_coe]
    refine tsum_congr fun x => ?_
    have hEq : bitPrefix (0 : Fin 2).isLt.le (zeroBits 2) = bitPrefix (Nat.zero_le 2) x :=
      funext fun i => Fin.elim0 i
    rw [hEq]
    simp only [↓reduceIte]
  have hsup : bitPrefix (0 : Fin 2).isLt.le (zeroBits 2) ∈
      ((prefixBitJoint ((xorBiasedFamily 2).sample (zeroBits 2)) 0).map Prod.fst).support := by
    rw [PMF.mem_support_iff, hfst, hzero1]
    exact one_ne_zero
  rw [condBitDist, PMF.conditionalSnd_apply _ _ hsup, hfst, hzero1, div_one,
    prefixBitJoint, PMF.map_apply, tsum_fintype]
  have hmarg : (baseDist 2).map (fun x : BitString 2 => x 0) = biasedCoin34 := by
    simpa only [baseDist, Fin.val_zero, ↓reduceIte] using
      PMF.pi_map_eval (fun i : Fin 2 =>
        if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool) 0
  have hmb := congrArg (fun p : PMF Bool => p b) hmarg
  rw [PMF.map_apply, tsum_fintype] at hmb
  rw [← hmb]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsub : bitPrefix (0 : Fin 2).isLt.le (zeroBits 2) = bitPrefix (0 : Fin 2).isLt.le x :=
    funext fun j => Fin.elim0 j
  have hmask : xorMask (zeroBits 2) x = x := by
    funext j
    change xor (x j) false = x j
    cases x j <;> rfl
  rw [xorBiasedFamily_sample_apply, hmask]
  by_cases hb : b = x 0
  · simp only [hsub, hb, ↓reduceIte]
  · simp only [Prod.mk.injEq, hsub, hb, and_false, ↓reduceIte]

/-- Concrete witness confirming that the uniform inverter has strictly positive
`prefixInverterTVError > 0` on `xorBiasedFamily 2`. -/
theorem witness_imperfect_inverter_positive_tv :
    0 < prefixInverterTVError (xorBiasedFamily 2) (by omega)
      (fun _ => PMF.uniformOfFintype Bool) := by
  have hdist_coin : dist biasedCoin34 (PMF.uniformOfFintype Bool) = 1 / 4 := by
    rw [PMF.dist_bool, biasedCoin34_true_toReal]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  have hsum := sum_coord_dist_eq_mul_prefixInverterTVError (xorBiasedFamily 2) (by omega)
    (fun _ => PMF.uniformOfFintype Bool)
  have hterm_pos : 0 < ((xorBiasedFamily 2).prior (zeroBits 2)).toReal *
      (((xorBiasedFamily 2).sample (zeroBits 2) (zeroBits 2)).toReal *
        dist (condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) 0
          (bitPrefix (0 : Fin 2).isLt.le (zeroBits 2))) (PMF.uniformOfFintype Bool)) := by
    rw [xorBiasedFamily2_condBitDist_zero, hdist_coin]
    have h1 : 0 < ((xorBiasedFamily 2).prior (zeroBits 2)).toReal := by
      simp only [xorBiasedFamily, PMF.uniformOfFintype_apply, Cslib.BitString.card,
        ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat]
      norm_num
    have h2 : 0 < ((xorBiasedFamily 2).sample (zeroBits 2) (zeroBits 2)).toReal := by
      have hm : xorMask (zeroBits 2) (zeroBits 2) = zeroBits 2 := by
        funext i
        rfl
      rw [xorBiasedFamily_sample_apply, hm, baseDist_apply_toReal (by omega)]
      norm_num [zeroBits]
    positivity
  have hge : ((xorBiasedFamily 2).prior (zeroBits 2)).toReal *
      (((xorBiasedFamily 2).sample (zeroBits 2) (zeroBits 2)).toReal *
        dist (condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) 0
          (bitPrefix (0 : Fin 2).isLt.le (zeroBits 2))) (PMF.uniformOfFintype Bool)) ≤
      (2 : ℝ) * prefixInverterTVError (xorBiasedFamily 2) (by omega)
        (fun _ => PMF.uniformOfFintype Bool) := by
    have h2 : (2 : ℝ) * prefixInverterTVError (xorBiasedFamily 2) (by omega)
        (fun _ => PMF.uniformOfFintype Bool) =
        ∑ θ : BitString 2, ((xorBiasedFamily 2).prior θ).toReal *
          ∑ x : BitString 2, ((xorBiasedFamily 2).sample θ x).toReal *
            ∑ i : Fin 2, dist (condBitDist ((xorBiasedFamily 2).sample θ) i (bitPrefix i.isLt.le x))
              (PMF.uniformOfFintype Bool) := by
      simpa only [Nat.cast_ofNat] using hsum.symm
    rw [h2]
    refine le_trans ?_ (Finset.single_le_sum (f := fun θ => ((xorBiasedFamily 2).prior θ).toReal *
      ∑ x : BitString 2, ((xorBiasedFamily 2).sample θ x).toReal *
        ∑ i : Fin 2, dist (condBitDist ((xorBiasedFamily 2).sample θ) i (bitPrefix i.isLt.le x))
          (PMF.uniformOfFintype Bool))
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)))
      (Finset.mem_univ (zeroBits 2)))
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun x => ((xorBiasedFamily 2).sample (zeroBits 2) x).toReal *
        ∑ i : Fin 2, dist (condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) i
          (bitPrefix i.isLt.le x)) (PMF.uniformOfFintype Bool))
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg))
      (Finset.mem_univ (zeroBits 2)))
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact Finset.single_le_sum
      (f := fun i : Fin 2 => dist (condBitDist ((xorBiasedFamily 2).sample (zeroBits 2)) i
        (bitPrefix i.isLt.le (zeroBits 2))) (PMF.uniformOfFintype Bool))
      (fun _ _ => dist_nonneg) (Finset.mem_univ (0 : Fin 2))
  linarith

/-! ### 3. Concrete Zero-Hypothesis Reduction Step Witnesses (`n = 2`) -/

/-- Concrete zero-hypothesis instantiation of `telescopingSampleCount_le`,
`telescoping_mult_approx_of_distInverter`, `telescoping_mult_approx_of_distInverter_le`,
`zeroProbApproximator_joint_success_ge`, `zeroProbApproximator_instance_fraction_ge`, and
`zeroProbApproximator_of_distInverter_le` on `xorBiasedFamily 2`. -/
theorem witness_telescoping_and_zeroProbApproximator_n2 :
    (telescopingSampleCount 2 (1 / 4) (1 / 4) : ℝ) ≤
        1 + 64 * (2 : ℝ) ^ 5 / ((1 / 4 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 3) ∧
      (((xorBiasedFamily 2).prior.bind fun θ => ((xorBiasedFamily 2).sample θ).bind fun x =>
          (telescopingEstimator (exactInverter (xorBiasedFamily 2))
            (telescopingSampleCount 2 (1 / 4) (1 / 4)) θ x).map fun est =>
              (θ, x, est)).toOuterMeasure
        {t | let (θ, x, est) := t;
          ¬ IsMultApprox (1 / 4) ((xorBiasedFamily 2).sample θ x).toReal est}).toReal ≤
          3 * (1 / 4 : ℝ) ∧
      ApproximatesZeroProbAt (xorBiasedFamily 2)
        (zeroProbApproximator (xorHide 2) (exactInverter (xorBiasedFamily 2))
          (telescopingSampleCount 2 (1 / 4) (min (1 / 2) ((3 / 2) * (1 / 2) / 54))))
        (1 / 4) (1 / 3) (1 / 3) := by
  have htv0 : prefixInverterTVError (xorBiasedFamily 2) (by omega)
      (exactInverter (xorBiasedFamily 2)) = 0 :=
    prefixInverterTVError_exactInverter (xorBiasedFamily 2) (by omega)
  have h4 := telescopingSampleCount_le (n := 2) (by omega) (ε := 1 / 4) (δ := 1 / 4)
    (by norm_num) (by norm_num)
  have hm_pos : 0 < telescopingSampleCount 2 (1 / 4) (1 / 4) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have h5_gen := telescoping_mult_approx_of_distInverter
    (m := telescopingSampleCount 2 (1 / 4) (1 / 4)) (by omega) hm_pos (xorBiasedFamily 2)
    (exactInverter (xorBiasedFamily 2)) (ε := 1 / 4) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := telescoping_mult_approx_of_distInverter_le (by omega) (xorBiasedFamily 2)
    (exactInverter (xorBiasedFamily 2)) (ε := 1 / 4) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [htv0]; positivity)
  have hjoint := zeroProbApproximator_joint_success_ge
    (m := telescopingSampleCount 2 (1 / 4) (1 / 4)) (by omega) hm_pos (xorBiasedFamily 2)
    (xorHide 2) (exactInverter (xorBiasedFamily 2)) (α := 3 / 2) (c := 1 / 2) (δ_hide := 0)
    (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (xorBiasedFamily_antiConcentrates (by omega)) (xorBiasedFamily_hasHiding 2)
  have hfrac := zeroProbApproximator_instance_fraction_ge
    (m := telescopingSampleCount 2 (1 / 4) (1 / 4)) (by omega) hm_pos (xorBiasedFamily 2)
    (xorHide 2) (exactInverter (xorBiasedFamily 2)) (α := 3 / 2) (c := 1 / 2) (δ_hide := 0)
    (ε := 1 / 4) (δ := 1 / 4) (β := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (xorBiasedFamily_antiConcentrates (by omega)) (xorBiasedFamily_hasHiding 2)
  have h6 := zeroProbApproximator_of_distInverter_le (by omega) (xorBiasedFamily 2)
    (xorHide 2) (exactInverter (xorBiasedFamily 2)) (α := 3 / 2) (c := 1 / 2) (δ_hide := 0)
    (ε := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (xorBiasedFamily_antiConcentrates (by omega)) (xorBiasedFamily_hasHiding 2) (by norm_num)
    le_rfl (by
      rw [htv0]
      positivity)
  have h6' : ApproximatesZeroProbAt (xorBiasedFamily 2)
      (zeroProbApproximator (xorHide 2) (exactInverter (xorBiasedFamily 2))
        (telescopingSampleCount 2 (1 / 4) (min (1 / 2) ((3 / 2) * (1 / 2) / 54))))
      (1 / 4) (1 / 3) (1 / 3) := by
    simpa only [show 2 * (1 / 2 : ℝ) / 3 = 1 / 3 by norm_num] using h6
  exact ⟨h4, h5.trans (by linarith [h5_gen, hjoint, hfrac] : _ ≤ _), h6'⟩

/-! ### 4. Infinite-Family Asymptotic Ensemble Non-Vacuity Witnesses -/

/-- Infinite asymptotic sampling ensemble with `outLen lam = lam + 1` and XOR-masked biased
distributions `xorBiasedFamily (lam + 1)`. -/
@[expose] noncomputable def xorBiasedEnsemble : SamplingEnsemble where
  Key lam := BitString (lam + 1)
  fintypeKey _ := inferInstance
  outLen lam := lam + 1
  outLen_pos lam := Nat.succ_pos lam
  family lam := xorBiasedFamily (lam + 1)

/-- Explicit strictly positive polynomial query schedule for `xorBiasedEnsemble` at
`α = 3 / 2`, `c = 1 / 2`, `ε = 1 / 4`, `d_n = 1`: `1 + 382205952 * (lam + 1) ^ 5`. -/
abbrev xorPolySchedule (lam : ℕ) : ℕ :=
  telescopingPolySchedule 382205952 1 lam

/-- `xorPolySchedule` dominates `telescopingSampleCount` on `xorBiasedEnsemble` for all `lam`. -/
theorem xorPolySchedule_ge (lam : ℕ) :
    telescopingSampleCount (xorBiasedEnsemble.outLen lam) (1 / 4)
        (min (1 / 2) ((3 / 2) * (1 / 2) / 54)) ≤ xorPolySchedule lam :=
  telescopingSampleCount_le_polySchedule (xorBiasedEnsemble.outLen_pos lam)
    (by simp only [xorBiasedEnsemble, pow_one, le_refl]) (by norm_num) (by norm_num)
    (by norm_num)

/-- Concrete infinite-ensemble witness exercising `zeroProbApproximator_infOften_of_not_distOWPuzz`,
`isPrefixDistOWPuzz_of_zeroProbApproximator_fail`, and
`isPrefixDistOWPuzz_io_of_zeroProbApproximator_fail_io` on `xorBiasedEnsemble` with the explicit
strictly positive polynomial schedule `xorPolySchedule` and explicit TV-error exponent `4`. -/
theorem witness_asymptotic_ensemble :
    (∀ lam, 0 < xorPolySchedule lam) ∧
    (∀ N : ℕ, ∃ lam, N ≤ lam ∧
      ApproximatesZeroProbAt (xorBiasedEnsemble.family lam)
        (zeroProbApproximator (xorHide (lam + 1))
          (exactInverter (xorBiasedEnsemble.family lam)) (xorPolySchedule lam))
        (1 / 4) (1 / 3) (2 * (1 / 2) / 3)) ∧
    (∀ (A : ∀ lam, KeyedPrefixPuzzle (xorBiasedEnsemble.Key lam)
        (xorBiasedEnsemble.outLen lam) → PMF Bool),
      (∃ N : ℕ, ∀ lam, N ≤ lam →
        ¬ ApproximatesZeroProbAt (xorBiasedEnsemble.family lam)
            (zeroProbApproximator (xorHide (lam + 1)) (A lam) (xorPolySchedule lam))
            (1 / 4) (1 / 3) (2 * (1 / 2) / 3)) →
      IsPrefixDistOWPuzzAgainst xorBiasedEnsemble 4 A) ∧
    (∀ (A : ∀ lam, KeyedPrefixPuzzle (xorBiasedEnsemble.Key lam)
        (xorBiasedEnsemble.outLen lam) → PMF Bool),
      (∀ N : ℕ, ∃ lam, N ≤ lam ∧
        ¬ ApproximatesZeroProbAt (xorBiasedEnsemble.family lam)
            (zeroProbApproximator (xorHide (lam + 1)) (A lam) (xorPolySchedule lam))
            (1 / 4) (1 / 3) (2 * (1 / 2) / 3)) →
      ∀ N : ℕ, ∃ lam, N ≤ lam ∧
        1 / ((lam + 1 : ℝ) ^ 4) <
          prefixInverterTVError (xorBiasedEnsemble.family lam)
            (xorBiasedEnsemble.outLen_pos lam) (A lam)) := by
  have hout : ∀ lam, xorBiasedEnsemble.outLen lam ≤ (lam + 1) ^ 1 := fun lam => by
    simp only [xorBiasedEnsemble, pow_one, le_refl]
  have hac : ∀ lam, AntiConcentrates (xorBiasedEnsemble.family lam) (3 / 2) (1 / 2) :=
    fun lam => xorBiasedFamily_antiConcentrates (Nat.succ_pos lam)
  have hhide : ∀ lam, HasHiding (xorBiasedEnsemble.family lam) (xorHide (lam + 1)) 0 :=
    fun lam => xorBiasedFamily_hasHiding (lam + 1)
  have hδ : ∀ lam, 0 ≤ lam → (0 : ℝ) ≤ (1 / 2 : ℝ) / 18 := fun _ _ => by norm_num
  have h1 := zeroProbApproximator_infOften_of_not_distOWPuzz
    xorBiasedEnsemble (fun lam => xorHide (lam + 1)) (fun _ => 0)
    (d_n := 1) (N_hide := 0) (α := 3 / 2) (c := 1 / 2) (ε := 1 / 4)
    hout (by norm_num) (by norm_num) (by norm_num) (by norm_num) hac hhide hδ
    xorPolySchedule xorPolySchedule_ge
  have hnot_ow : ¬ IsPrefixDistOWPuzzAgainst xorBiasedEnsemble 4
      (fun lam => exactInverter (xorBiasedEnsemble.family lam)) := by
    rintro ⟨N, hN⟩
    have hlt := hN N le_rfl
    rw [prefixInverterTVError_exactInverter] at hlt
    have hpos : (0 : ℝ) < 1 / ((N + 1 : ℝ) ^ 4) := by positivity
    linarith
  have h2 := isPrefixDistOWPuzz_of_zeroProbApproximator_fail
    xorBiasedEnsemble (fun lam => xorHide (lam + 1)) (fun _ => 0)
    (d_n := 1) (N_hide := 0) (α := 3 / 2) (c := 1 / 2) (ε := 1 / 4)
    hout (by norm_num) (by norm_num) (by norm_num) (by norm_num) hac hhide hδ
    xorPolySchedule xorPolySchedule_ge
  have h3 := isPrefixDistOWPuzz_io_of_zeroProbApproximator_fail_io
    xorBiasedEnsemble (fun lam => xorHide (lam + 1)) (fun _ => 0)
    (d_n := 1) (N_hide := 0) (α := 3 / 2) (c := 1 / 2) (ε := 1 / 4)
    hout (by norm_num) (by norm_num) (by norm_num) (by norm_num) hac hhide hδ
    xorPolySchedule xorPolySchedule_ge
  exact ⟨fun _ => Nat.add_pos_left Nat.zero_lt_one _,
    h1 (fun lam => exactInverter (xorBiasedEnsemble.family lam)) hnot_ow, h2, h3⟩

/-! ### 5. Quantifier-Order Separation and Inverse-Polynomial Inverter Witnesses -/

private noncomputable def mixCoin (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal w else ENNReal.ofReal (1 - w)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hw0 (sub_nonneg.mpr hw1)]
    norm_num

private theorem dist_mixCoin_uniform (p : PMF Bool) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    dist p ((mixCoin w hw0 hw1).bind fun b => if b then PMF.uniformOfFintype Bool else p) =
      w * dist p (PMF.uniformOfFintype Bool) := by
  rw [PMF.dist_bool, PMF.dist_bool, PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, mixCoin, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal (sub_nonneg.mpr hw1),
    PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  rw [show (p true).toReal - (w * 2⁻¹ + (1 - w) * (p true).toReal) =
      w * ((p true).toReal - 2⁻¹) by ring, abs_mul, abs_of_nonneg hw0]

private noncomputable def xorBitDist {n : ℕ} (s : BitString n) (i : Fin n) : PMF Bool :=
  (if i.val = 0 then biasedCoin34 else PMF.uniformOfFintype Bool).map fun b => xor b (s i)

private theorem xorBiasedFamily_sample_eq_pi {n : ℕ} (s : BitString n) :
    (xorBiasedFamily n).sample s = PMF.pi (xorBitDist s) := by
  ext y
  rw [xorBiasedFamily_sample_apply, baseDist, PMF.pi_apply, PMF.pi_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [xorBitDist, PMF.map_apply, tsum_eq_single (xor (y i) (s i))]
  · cases hy : y i <;> cases hs : s i <;> simp [xorMask, hy, hs]
  · intro b hb
    have hne : y i ≠ xor b (s i) := by cases hy : y i <;> cases b <;> cases hs : s i <;> simp_all
    simp only [hne, ↓reduceIte]

private theorem prefixBitJoint_pi_cross {n : ℕ} (f : Fin n → PMF Bool) (i : Fin n)
    (pref : BitString i.val) (b b' : Bool) :
    prefixBitJoint (PMF.pi f) i (pref, b') * f i b =
      prefixBitJoint (PMF.pi f) i (pref, b) * f i b' := by
  by_cases hbb : b' = b
  · rw [hbb]
  · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb'
    let swap : BitString n → BitString n := fun x => Function.update x i (!x i)
    have hinv : Function.Involutive swap := fun x => by
      funext j
      by_cases hj : j = i <;> simp [swap, hj]
    have hpref : ∀ x, bitPrefix i.isLt.le (swap x) = bitPrefix i.isLt.le x := fun x => by
      funext j
      have hne : Fin.castLE i.isLt.le j ≠ i := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)
      simp [bitPrefix, swap, hne]
    simp only [prefixBitJoint, PMF.map_apply, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_equiv (hinv.toPerm swap) (fun _ => by simp) fun x _ => ?_
    have hsw : swap x i = !x i := Function.update_self i (!x i) x
    have hupd : PMF.pi f (swap x) * f i (x i) = PMF.pi f x * f i (!x i) := by
      rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        show ∏ j ∈ Finset.univ.erase i, f j (swap x j) = ∏ j ∈ Finset.univ.erase i, f j (x j) from
          Finset.prod_congr rfl fun j hj => by simp [swap, (Finset.mem_erase.mp hj).1], hsw]
      ring
    simp only [Function.Involutive.coe_toPerm, hpref, hsw, Prod.mk.injEq]
    by_cases h : pref = bitPrefix i.isLt.le x ∧ b = !x i
    · simp only [h.1, h.2, Bool.not_not, and_self, ↓reduceIte]
      exact hupd.symm
    · have h1 : ¬ (pref = bitPrefix i.isLt.le x ∧ (!b) = x i) := fun ⟨hp, hx⟩ =>
        h ⟨hp, by rw [← hx, Bool.not_not]⟩
      simp only [h, h1, ↓reduceIte, zero_mul]

private theorem condBitDist_pi_of_pos {n : ℕ} (f : Fin n → PMF Bool) (hf : ∀ i b, f i b ≠ 0)
    (i : Fin n) (pref : BitString i.val) :
    condBitDist (PMF.pi f) i pref = f i := by
  let S : Bool → ℝ≥0∞ := fun b => prefixBitJoint (PMF.pi f) i (pref, b)
  have hmarg_eq : ((prefixBitJoint (PMF.pi f) i).map Prod.fst) pref = S true + S false := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single pref
      (fun u _ hu => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hu]) (by simp),
      Fintype.sum_bool]
    simp [S]
  have hmarg_ne0 : ((prefixBitJoint (PMF.pi f) i).map Prod.fst) pref ≠ 0 := by
    let x₀ : BitString n := fun j => if h : j.val < i.val then pref ⟨j.val, h⟩ else false
    have hpx : bitPrefix i.isLt.le x₀ = pref :=
      funext fun j => by simp only [bitPrefix, x₀, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
    have hpos : S (x₀ i) ≠ 0 := fun hz => by
      have hzero : ∀ y : BitString n,
          pref = bitPrefix i.isLt.le y → x₀ i = y i → ∏ j, f j (y j) = 0 := by
        simpa [S, prefixBitJoint, PMF.map_apply, tsum_fintype] using hz
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => hf j (x₀ j)) (hzero x₀ hpx.symm rfl)
    rw [hmarg_eq]
    cases hx' : x₀ i <;> simp_all
  have hfi_sum : f i true + f i false = 1 := by
    simpa [tsum_fintype, Fintype.sum_bool] using (f i).tsum_coe
  ext b
  rw [condBitDist, PMF.conditionalSnd_apply _ _ ((PMF.mem_support_iff _ _).mpr hmarg_ne0), hmarg_eq]
  change S b / (S true + S false) = f i b
  have hsum : (S true + S false) * f i b = S b := by
    rw [add_mul, prefixBitJoint_pi_cross f i pref b true, prefixBitJoint_pi_cross f i pref b false,
      ← mul_add, hfi_sum, mul_one]
  rw [← hsum, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (hmarg_eq ▸ hmarg_ne0) (hmarg_eq ▸ PMF.apply_ne_top _ _), one_mul]

private theorem dist_xorBitDist_uniform {n : ℕ} (s : BitString n) (i : Fin n) :
    dist (xorBitDist s i) (PMF.uniformOfFintype Bool) = if i.val = 0 then 1 / 4 else 0 := by
  rw [PMF.dist_bool, xorBitDist, PMF.map_apply, tsum_eq_single (!s i)]
  · have hxor : xor (!s i) (s i) = true := by cases s i <;> rfl
    simp only [hxor, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    by_cases hi : i.val = 0 <;> cases hsi : s i <;>
      simp only [hi, ↓reduceIte, Bool.not_false, Bool.not_true, biasedCoin34_true_toReal,
        biasedCoin34_false_toReal, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat] <;>
      norm_num
  · intro b hb
    have hne : true ≠ xor b (s i) := by cases b <;> cases hsi : s i <;> simp_all
    simp only [hne, ↓reduceIte]

/-- Inverse-polynomial-error prefix inverter family `A_k` on `xorBiasedEnsemble`: mixes
`exactInverter` with weight `1 - (lam + 1)^(-k)` and `PMF.uniformOfFintype Bool` with weight
`(lam + 1)^(-k)`, achieving exact TV error `1 / (4 * (lam + 1)^(k + 1))`. -/
noncomputable def mixUnifInverter (k lam : ℕ)
    (p : KeyedPrefixPuzzle (xorBiasedEnsemble.Key lam) (xorBiasedEnsemble.outLen lam)) :
    PMF Bool :=
  have hw0 : 0 ≤ (1 : ℝ) / ((lam + 1 : ℝ) ^ k) := by positivity
  have hw1 : (1 : ℝ) / ((lam + 1 : ℝ) ^ k) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) lam])
  (mixCoin (1 / ((lam + 1 : ℝ) ^ k)) hw0 hw1).bind fun b =>
    if b then PMF.uniformOfFintype Bool else exactInverter (xorBiasedEnsemble.family lam) p

private theorem prefixInverterTVError_mixUnifInverter (k lam : ℕ) :
    prefixInverterTVError (xorBiasedEnsemble.family lam) (xorBiasedEnsemble.outLen_pos lam)
        (mixUnifInverter k lam) = 1 / (4 * (lam + 1 : ℝ) ^ (k + 1)) := by
  have hsum := sum_coord_dist_eq_mul_prefixInverterTVError (xorBiasedEnsemble.family lam)
    (xorBiasedEnsemble.outLen_pos lam) (mixUnifInverter k lam)
  have hpos_bit : ∀ (s : BitString (lam + 1)) (i : Fin (lam + 1)) (b : Bool),
      xorBitDist s i b ≠ 0 := fun s i b => by
    rw [xorBitDist, PMF.map_apply, tsum_eq_single (xor b (s i))]
    · have hxor : xor (xor b (s i)) (s i) = b := by cases b <;> cases s i <;> rfl
      simp only [hxor, ↓reduceIte]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        cases xor b (s i) <;> simp [biasedCoin34, PMF.ofFintype_apply]
      · simp [hi, PMF.uniformOfFintype_apply]
    · intro c hc
      have hne : b ≠ xor c (s i) := by cases b <;> cases c <;> cases hsi : s i <;> simp_all
      simp only [hne, ↓reduceIte]
  have hcoord : ∀ (θ : xorBiasedEnsemble.Key lam) (x : BitString (xorBiasedEnsemble.outLen lam)),
      (∑ i : Fin (xorBiasedEnsemble.outLen lam),
        dist (condBitDist ((xorBiasedEnsemble.family lam).sample θ) i (bitPrefix i.isLt.le x))
          (mixUnifInverter k lam ⟨θ, i, bitPrefix i.isLt.le x⟩)) =
      1 / (4 * (lam + 1 : ℝ) ^ k) := fun s x => by
    have hterm : ∀ i : Fin (xorBiasedEnsemble.outLen lam),
        dist (condBitDist ((xorBiasedEnsemble.family lam).sample s) i (bitPrefix i.isLt.le x))
          (mixUnifInverter k lam ⟨s, i, bitPrefix i.isLt.le x⟩) =
        if i.val = 0 then 1 / (4 * (lam + 1 : ℝ) ^ k) else 0 := fun i => by
      dsimp only [mixUnifInverter, exactInverter, xorBiasedEnsemble]
      rw [dist_mixCoin_uniform, xorBiasedFamily_sample_eq_pi s,
        condBitDist_pi_of_pos (xorBitDist s) (hpos_bit s) i _, dist_xorBitDist_uniform s i]
      split_ifs <;> ring
    simp_rw [hterm]
    let i0 : Fin (xorBiasedEnsemble.outLen lam) := ⟨0, xorBiasedEnsemble.outLen_pos lam⟩
    rw [Finset.sum_eq_single i0
      (fun i _ hi => ite_eq_right (by simpa [i0] using Fin.val_ne_of_ne hi)) (by simp)]
    simp only [i0, ↓reduceIte]
  simp_rw [hcoord, ← Finset.sum_mul, PMF.sum_toReal, one_mul] at hsum
  rw [← Finset.sum_mul, PMF.sum_toReal, one_mul] at hsum
  have hLpos : (lam + 1 : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hLpos
  rw [show (lam + 1 : ℝ) * prefixInverterTVError (xorBiasedEnsemble.family lam)
      (xorBiasedEnsemble.outLen_pos lam) (mixUnifInverter k lam) = 1 / (4 * (lam + 1 : ℝ) ^ k) by
        simpa only [xorBiasedEnsemble, Nat.cast_add, Nat.cast_one] using hsum.symm, pow_succ]
  field_simp [hLpos]

/-- Positive and negative quantifier-order witnesses on `xorBiasedEnsemble`:
1. For every `d`, `mixUnifInverter d` fails `IsPrefixDistOWPuzzAgainst xorBiasedEnsemble d`
   (negative witness) while satisfying `IsPrefixDistOWPuzzAgainst xorBiasedEnsemble (d + 3)`
   (separating exponent `d` from `d + 3` and witnessing why `d` must be quantified before `A`).
2. Applying `zeroProbApproximator_infOften_of_not_distOWPuzz` to the strictly positive
   inverse-polynomial-error inverter `mixUnifInverter 4` yields an infinitely-often `D_θ(0^n)`
   approximator under the explicit polynomial schedule `xorPolySchedule`. -/
theorem witness_quantifier_separation_and_poly_inverter :
    (∀ d : ℕ, ¬ IsPrefixDistOWPuzzAgainst xorBiasedEnsemble d (mixUnifInverter d)) ∧
    (∀ d : ℕ, IsPrefixDistOWPuzzAgainst xorBiasedEnsemble (d + 3) (mixUnifInverter d)) ∧
    (∀ N : ℕ, ∃ lam, N ≤ lam ∧
      ApproximatesZeroProbAt (xorBiasedEnsemble.family lam)
        (zeroProbApproximator (xorHide (lam + 1)) (mixUnifInverter 4 lam) (xorPolySchedule lam))
        (1 / 4) (1 / 3) (2 * (1 / 2) / 3)) := by
  have hneg : ∀ d : ℕ, ¬ IsPrefixDistOWPuzzAgainst xorBiasedEnsemble d (mixUnifInverter d) := by
    intro d ⟨N, hN⟩
    have hlt := hN N le_rfl
    rw [prefixInverterTVError_mixUnifInverter] at hlt
    have hle : 1 / (4 * (N + 1 : ℝ) ^ (d + 1)) ≤ 1 / ((N + 1 : ℝ) ^ d) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [pow_succ]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ N + 1) d, Nat.cast_nonneg (α := ℝ) N]
    linarith
  have hpos : ∀ d : ℕ, IsPrefixDistOWPuzzAgainst xorBiasedEnsemble (d + 3) (mixUnifInverter d) := by
    intro d
    refine ⟨2, fun lam hlam => ?_⟩
    rw [prefixInverterTVError_mixUnifInverter]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have h3 : (3 : ℝ) ≤ (lam + 1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ lam + 1)
    have h9 : (9 : ℝ) ≤ (lam + 1 : ℝ) ^ 2 := by nlinarith
    have hpow : (lam + 1 : ℝ) ^ (d + 3) = (lam + 1 : ℝ) ^ (d + 1) * (lam + 1 : ℝ) ^ 2 := by
      rw [← pow_add]
    rw [hpow]
    nlinarith [pow_pos (by positivity : (0 : ℝ) < lam + 1) (d + 1)]
  have hout : ∀ lam, xorBiasedEnsemble.outLen lam ≤ (lam + 1) ^ 1 := fun lam => by
    simp only [xorBiasedEnsemble, pow_one, le_refl]
  have hac : ∀ lam, AntiConcentrates (xorBiasedEnsemble.family lam) (3 / 2) (1 / 2) :=
    fun lam => xorBiasedFamily_antiConcentrates (Nat.succ_pos lam)
  have hhide : ∀ lam, HasHiding (xorBiasedEnsemble.family lam) (xorHide (lam + 1)) 0 :=
    fun lam => xorBiasedFamily_hasHiding (lam + 1)
  have hδ : ∀ lam, 0 ≤ lam → (0 : ℝ) ≤ (1 / 2 : ℝ) / 18 := fun _ _ => by norm_num
  have hinf := zeroProbApproximator_infOften_of_not_distOWPuzz
    xorBiasedEnsemble (fun lam => xorHide (lam + 1)) (fun _ => 0)
    (d_n := 1) (N_hide := 0) (α := 3 / 2) (c := 1 / 2) (ε := 1 / 4)
    hout (by norm_num) (by norm_num) (by norm_num) (by norm_num) hac hhide hδ
    xorPolySchedule xorPolySchedule_ge
  exact ⟨hneg, hpos, hinf (mixUnifInverter 4) (hneg 4)⟩

end CslibFrontierTests.Crypto.Quantum.Microcrypt.SamplingOWPuzzCore
