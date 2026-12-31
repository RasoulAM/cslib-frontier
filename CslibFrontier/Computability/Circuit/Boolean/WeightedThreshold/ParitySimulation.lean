/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.BooleanAnalysis.StandardExpansions
public import CslibFrontier.Foundations.Data.BitString.Sign.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Threshold-of-parities vs threshold-of-thresholds circuits

Simulates depth-two threshold-of-parities circuits by depth-two weighted threshold circuits
(`WeightedThreshold.depthTwo`) and separates the two models using the complete quadratic function
`CQ_n` [O'Donnell, Exercise 5.12][ODonnell2014]:

1. **Symmetric functions as sums of LTFs (Exercise 5.12(a))**: every symmetric Boolean function
   `f : BooleanFunction n` equals a constant plus the unweighted sum of at most `n` (in particular
   at most `2 * n`) linear threshold functions (`exists_eq_add_sum_signVal_isPTF_of_isSymmetric`),
   by telescoping along the Hamming weight jumps of `f`.
2. **Simulating threshold-of-parities by threshold-of-thresholds (Exercise 5.12(b))**: every
   Boolean function represented as `signRound p` (or `IsPTFOn T`) for a polynomial `p` supported on
   at most `#T` parity characters is computed by a depth-two weighted threshold circuit
   (`WeightedThreshold.depthTwo`) with at most `n * #T` (in particular `≤ 2 * n * #T`) bottom
   threshold gates (`exists_depthTwo_of_signRound`, `exists_depthTwo_of_isPTFOn`).
3. **Small threshold-of-thresholds circuit for `CQ_n` (Exercise 5.12(c))**: since
   `completeQuadratic n` is symmetric, it is computed by a `WeightedThreshold.depthTwo` circuit
   with at most `n` (in particular `≤ 2 * n`) bottom threshold gates
   (`exists_depthTwo_completeQuadratic`).
4. **Exponential threshold-of-parities lower bound for `CQ_{2m}` (Exercise 5.12(d))**: since
   every Fourier coefficient of `CQ_{2m}` has magnitude `2 ^ (-m)`, any threshold-of-parities
   representation of `CQ_{2m}` over a family `T` of characters requires `#T ≥ 2 ^ m`
   (`two_pow_le_card_of_nonneg_mul_completeQuadratic`,
   `two_pow_le_card_of_isPTFOn_completeQuadratic`,
   `two_pow_le_card_of_signRound_completeQuadratic`).

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.exists_eq_add_sum_signVal_isPTF_of_isSymmetric`:
  Exercise 5.12(a).
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_depthTwo_of_signRound`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_depthTwo_of_isPTFOn`: Exercise 5.12(b).
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_depthTwo_of_isSymmetric`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_depthTwo_completeQuadratic`: Exercise 5.12(c).
* `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_card_of_nonneg_mul_completeQuadratic`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_card_of_isPTFOn_completeQuadratic`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_le_card_of_signRound_completeQuadratic`:
  Exercise 5.12(d).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §5.6, Exercise 5.12, p. 135.
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Cslib.BitString
open scoped BigOperators

private def jumpSet (g : ℕ → Bool) (m : ℕ) : Finset (Fin m) :=
  univ.filter fun k : Fin m => g (k.val + 1) ≠ g k.val

private abbrev stepOp (g : ℕ → Bool) (m : ℕ) (k : Fin m) : Op :=
  ⟨m, fun _ => if g (k.val + 1) then 1 else -1,
    if g (k.val + 1) then (k.val + 1 : ℝ) else -(k.val : ℝ)⟩

private def stepBias (g : ℕ → Bool) {m : ℕ} (k : Fin m) : ℝ :=
  if g (k.val + 1) then -1 else 1

private theorem interpretation_stepOp (g : ℕ → Bool) (m : ℕ) (k : Fin m) (x : BitString m) :
    interpretation (stepOp g m k) x =
      if g (k.val + 1) then threshold m (k.val + 1) x else !threshold m (k.val + 1) x := by
  unfold stepOp
  cases hg : g (k.val + 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, interpretation, threshold_apply]
    have hsum : (∑ a : Fin m, (-1 : ℝ) * ((x a).toNat : ℝ)) = -(weight x : ℝ) := by
      rw [weight_eq_sum_toNat, Nat.cast_sum, ← Finset.sum_neg_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [hsum, Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      neg_le_neg_iff, Nat.cast_le]
    omega
  · simp only [↓reduceIte, interpretation, threshold_apply]
    have hsum : (∑ a : Fin m, (1 : ℝ) * ((x a).toNat : ℝ)) = (weight x : ℝ) := by
      rw [weight_eq_sum_toNat, Nat.cast_sum]
      exact sum_congr rfl fun a _ => one_mul _
    rw [hsum, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      show ((k.val : ℝ) + 1) = ((k.val + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.cast_le]

private theorem isPTF_one_stepOp (g : ℕ → Bool) (m : ℕ) (k : Fin m) :
    IsPTF 1 (fun x : BitString m => interpretation (stepOp g m k) x) := by
  have h : (fun x : BitString m => interpretation (stepOp g m k) x) =
      if g (k.val + 1) then threshold m (k.val + 1) else fun x => !threshold m (k.val + 1) x :=
    funext fun x => by
      rw [interpretation_stepOp]
      cases g (k.val + 1) <;> rfl
  rw [h]
  split_ifs
  · exact isPTF_one_threshold m (k.val + 1)
  · exact (isPTF_one_threshold m (k.val + 1)).not

private theorem signVal_comp_weight_eq_add_sum_stepOp (g : ℕ → Bool) (m : ℕ) (x : BitString m) :
    signVal (g (weight x)) =
      (signVal (g 0) + ∑ k ∈ jumpSet g m, stepBias g k) +
        ∑ k ∈ jumpSet g m, signVal (interpretation (stepOp g m k) x) := by
  have hterm (k : Fin m) (hk : k ∈ jumpSet g m) :
      stepBias g k + signVal (interpretation (stepOp g m k) x) =
        if k.val + 1 ≤ weight x then signVal (g (k.val + 1)) - signVal (g k.val) else 0 := by
    have hne : g (k.val + 1) ≠ g k.val := (mem_filter.mp hk).2
    rw [stepBias, interpretation_stepOp, threshold_apply]
    cases h1 : g (k.val + 1) <;> cases h0 : g k.val <;> rw [h1, h0] at hne
    · exact (hne rfl).elim
    · by_cases hw : k.val + 1 ≤ weight x <;> simp [hw, signVal]
    · by_cases hw : k.val + 1 ≤ weight x
      · simp [hw, signVal]; norm_num
      · simp [hw, signVal]
    · exact (hne rfl).elim
  rw [add_assoc, ← sum_add_distrib, sum_congr rfl hterm,
    sum_subset (subset_univ (jumpSet g m)) (fun k _ hk => by
      have heq : g (k.val + 1) = g k.val :=
        of_not_not fun hne => hk (mem_filter.mpr ⟨mem_univ _, hne⟩)
      simp [heq]),
    Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      if k + 1 ≤ weight x then signVal (g (k + 1)) - signVal (g k) else 0)]
  have hwle : weight x ≤ m := by simpa using weight_le_length x
  rw [← sum_subset (range_mono hwle) (fun k _ hk => by
      rw [mem_range] at hk
      exact ite_eq_right (by omega)),
    sum_congr rfl (fun k hk => ite_eq_left (Nat.succ_le_of_lt (mem_range.mp hk))),
    sum_range_sub (fun k => signVal (g k))]
  ring

/-- **Symmetric Boolean functions as sums of LTFs** [O'Donnell, Exercise 5.12(a)][ODonnell2014]:
every symmetric function `f : BooleanFunction n` equals a constant plus the unweighted sum of at
most `n` (in particular at most `2 * n`) linear threshold functions. -/
theorem exists_eq_add_sum_signVal_isPTF_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) :
    ∃ (c : ℝ) (m : ℕ) (h : Fin m → BooleanFunction n),
      m ≤ n ∧ (∀ j, IsPTF 1 (h j)) ∧ ∀ x, signVal (f x) = c + ∑ j, signVal (h j x) := by
  obtain ⟨g, hg⟩ := hf.exists_eq_comp_weight
  let J := jumpSet g n
  let e := J.equivFin
  refine ⟨signVal (g 0) + ∑ k ∈ J, stepBias g k, #J,
    fun j x => interpretation (stepOp g n (e.symm j).val) x, ?_, fun j => isPTF_one_stepOp g n _,
    fun x => ?_⟩
  · exact (card_le_univ J).trans_eq (Fintype.card_fin n)
  · rw [← hg x, signVal_comp_weight_eq_add_sum_stepOp g n x]
    congr 1
    rw [← Finset.sum_coe_sort J]
    exact (Fintype.sum_equiv e.symm
      (fun j : Fin #J => signVal (interpretation (stepOp g n (e.symm j).val) x))
      (fun k : J => signVal (interpretation (stepOp g n k.val) x))
      fun _ => rfl).symm

private theorem signVal_comp_weight_eq_sub_two_mul_stepOp (g : ℕ → Bool) (m : ℕ)
    (x : BitString m) :
    signVal (g (weight x)) =
      (signVal (g 0) + ∑ k ∈ jumpSet g m, (stepBias g k + 1)) -
        ∑ k ∈ jumpSet g m, (2 : ℝ) * (interpretation (stepOp g m k) x).toNat := by
  rw [signVal_comp_weight_eq_add_sum_stepOp g m x]
  have hterm (k : Fin m) :
      stepBias g k + signVal (interpretation (stepOp g m k) x) =
        (stepBias g k + 1) - (2 : ℝ) * (interpretation (stepOp g m k) x).toNat := by
    generalize interpretation (stepOp g m k) x = b
    cases b
    · simp [signVal]
    · simp [signVal]
      ring
  rw [add_assoc, ← sum_add_distrib, sum_congr rfl fun k _ => hterm k, sum_sub_distrib]
  ring

/-- Every symmetric Boolean function `f : BooleanFunction n` is computed by a depth-two weighted
threshold circuit (`WeightedThreshold.depthTwo`) with at most `n` (in particular `≤ 2 * n`) bottom
threshold gates. -/
theorem exists_depthTwo_of_isSymmetric {n : ℕ} {f : BooleanFunction n} (hf : f.IsSymmetric) :
    ∃ (top : Op) (bottom : Fin top.arity → Op) (args : ∀ j, Fin (bottom j).arity → Fin n),
      top.arity ≤ n ∧
      (∀ x, (depthTwo top bottom args).eval interpretation x 0 = f x) := by
  obtain ⟨g, hg⟩ := hf.exists_eq_comp_weight
  let J := jumpSet g n
  let e := J.equivFin
  let c : ℝ := signVal (g 0) + ∑ k ∈ J, (stepBias g k + 1)
  refine ⟨⟨#J, fun _ => 2, c⟩, fun j => stepOp g n (e.symm j).val, fun _ a => a,
    (card_le_univ J).trans_eq (Fintype.card_fin n), fun x => ?_⟩
  rw [eval_depthTwo]
  have hsum : (∑ j : Fin #J, (2 : ℝ) * (interpretation (stepOp g n (e.symm j).val) x).toNat) =
      c - signVal (f x) := by
    have hval := signVal_comp_weight_eq_sub_two_mul_stepOp g n x
    rw [hg x] at hval
    have heq : (∑ j : Fin #J, (2 : ℝ) * (interpretation (stepOp g n (e.symm j).val) x).toNat) =
        ∑ k ∈ J, (2 : ℝ) * (interpretation (stepOp g n k) x).toNat := by
      rw [← Finset.sum_coe_sort J]
      exact Fintype.sum_equiv e.symm
        (fun j : Fin #J => (2 : ℝ) * (interpretation (stepOp g n (e.symm j).val) x).toNat)
        (fun k : J => (2 : ℝ) * (interpretation (stepOp g n k.val) x).toNat)
        fun _ => rfl
    linarith
  change decide (c ≤ _) = f x
  rw [hsum]
  cases f x <;> simp [signVal]

/-- **Threshold-of-thresholds upper bound for `CQ_n`** [O'Donnell, Exercise 5.12(c)][ODonnell2014]:
the complete quadratic function `CQ_n` is symmetric and hence computable by a depth-two weighted
threshold circuit (`WeightedThreshold.depthTwo`) with at most `n` (in particular `≤ 2 * n`) bottom
threshold gates. -/
theorem exists_depthTwo_completeQuadratic (n : ℕ) :
    ∃ (top : Op) (bottom : Fin top.arity → Op) (args : ∀ j, Fin (bottom j).arity → Fin n),
      top.arity ≤ n ∧
      (∀ x, (depthTwo top bottom args).eval interpretation x 0 = completeQuadratic n x) :=
  exists_depthTwo_of_isSymmetric fun x y hxy => by
    simp only [completeQuadratic_apply]
    have h : #{i : Fin n | x i = true} = #{i : Fin n | y i = true} := hxy
    rw [h]

private def parityWeight (w : ℕ) : Bool := decide (Odd w)

private theorem chi_eq_signVal_parityWeight {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    chi ℝ S x =
      signVal (parityWeight (weight (fun i : Fin #S => x (S.equivFin.symm i).val))) := by
  rw [chi_eq_signVal_parityOn, parityOn]
  have hcard : #{i ∈ S | x i = true} =
      weight (fun i : Fin #S => x (S.equivFin.symm i).val) := by
    rw [weight]
    refine Finset.card_bij (fun i hi => S.equivFin ⟨i, (mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      exact (mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact congrArg Subtype.val (S.equivFin.injective h)
    · intro j hj
      exact ⟨(S.equivFin.symm j).val,
        mem_filter.mpr ⟨(S.equivFin.symm j).property, (mem_filter.mp hj).2⟩, by simp⟩
  simp [hcard, parityWeight, Nat.odd_iff]

/-- **Simulating threshold-of-parities by threshold-of-thresholds**
[O'Donnell, Exercise 5.12(b)][ODonnell2014]: if `f : BooleanFunction n` is represented as
`signRound p` for a real polynomial `p` supported on a family `T` of characters (a size-`#T`
threshold-of-parities circuit), then `f` is computed by a depth-two weighted threshold circuit
(`WeightedThreshold.depthTwo`) with at most `n * #T` (in particular `≤ 2 * n * #T`) bottom
threshold gates. -/
theorem exists_depthTwo_of_signRound {n : ℕ} {T : Finset (Finset (Fin n))}
    {f : BooleanFunction n} {p : BitString n → ℝ}
    (hpT : ∀ S ∉ T, fourierCoeff p S = 0) (hp : ∀ x, signRound p x = f x) :
    ∃ (top : Op) (bottom : Fin top.arity → Op) (args : ∀ j, Fin (bottom j).arity → Fin n),
      top.arity ≤ n * #T ∧
      (∀ x, (depthTwo top bottom args).eval interpretation x 0 = f x) := by
  classical
  let negPts : Finset (BitString n) := univ.filter fun x => p x < 0
  by_cases hne : negPts.Nonempty
  · let ε : ℝ := (negPts.image fun x => -p x).min' (hne.image (fun x => -p x))
    have hε_pos : 0 < ε := by
      obtain ⟨x, hx, hxe⟩ := mem_image.mp (min'_mem _ (hne.image (fun x => -p x)))
      linarith [(mem_filter.mp hx).2]
    have hε_iff (x : BitString n) : p x < 0 ↔ ε ≤ -p x :=
      ⟨fun h => min'_le _ _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩),
        fun h => by linarith⟩
    let idx := T.sigma fun S => jumpSet parityWeight #S
    let e := idx.equivFin
    let cOf (S : Finset (Fin n)) : ℝ :=
      signVal (parityWeight 0) + ∑ k ∈ jumpSet parityWeight #S, (stepBias parityWeight k + 1)
    let C : ℝ := ∑ S ∈ T, fourierCoeff p S * cOf S
    let top : Op := ⟨#idx, fun j => 2 * fourierCoeff p (e.symm j).val.1, ε + C⟩
    let bottom (j : Fin #idx) : Op := stepOp parityWeight #(e.symm j).val.1 (e.symm j).val.2
    let args (j : Fin #idx) (a : Fin (bottom j).arity) : Fin n :=
      ((e.symm j).val.1.equivFin.symm a).val
    refine ⟨top, bottom, args, ?_, fun x => ?_⟩
    · calc #idx = ∑ S ∈ T, #(jumpSet parityWeight #S) := card_sigma _ _
        _ ≤ ∑ S ∈ T, n := sum_le_sum fun S _ =>
            (card_le_univ _).trans <| (Fintype.card_fin #S).le.trans <|
              (card_le_univ S).trans_eq (Fintype.card_fin n)
        _ = n * #T := by rw [sum_const, smul_eq_mul, mul_comm]
    · have hp_eq : -p x = -C + ∑ j : Fin #idx, top.weight j *
          (interpretation (bottom j) fun a => x (args j a)).toNat := by
        have hexp : p x = ∑ S ∈ T, fourierCoeff p S * chi ℝ S x := by
          rw [← sum_fourierCoeff_mul_chi p x]
          exact (sum_subset (subset_univ T) fun S _ hS => by rw [hpT S hS, zero_mul]).symm
        let F : (S : Finset (Fin n)) × Fin #S → ℝ := fun q =>
          2 * fourierCoeff p q.1 * (interpretation (stepOp parityWeight #q.1 q.2)
            (fun i : Fin #q.1 => x (q.1.equivFin.symm i).val)).toNat
        have hsum_idx : (∑ j : Fin #idx, top.weight j *
              (interpretation (bottom j) fun a => x (args j a)).toNat) =
            ∑ S ∈ T, fourierCoeff p S * ∑ k ∈ jumpSet parityWeight #S,
              (2 : ℝ) * (interpretation (stepOp parityWeight #S k)
                (fun i : Fin #S => x (S.equivFin.symm i).val)).toNat := by
          have h1 : (∑ j : Fin #idx, top.weight j *
              (interpretation (bottom j) fun a => x (args j a)).toNat) = ∑ q : idx, F q.val :=
            Fintype.sum_equiv e.symm _ (fun q => F q.val) fun _ => rfl
          rw [h1, Finset.sum_coe_sort idx F, sum_sigma]
          refine sum_congr rfl fun S _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by dsimp only [F]; ring
        rw [hsum_idx, hexp]
        simp_rw [chi_eq_signVal_parityWeight, signVal_comp_weight_eq_sub_two_mul_stepOp, mul_sub,
          sum_sub_distrib]
        ring
      rw [eval_depthTwo, ← hp x, signRound_apply]
      change decide (ε + C ≤ _) = decide (p x < 0)
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hε_iff]
      constructor <;> intro h <;> linarith
  · refine ⟨⟨0, Fin.elim0, 1⟩, Fin.elim0, fun j => j.elim0, Nat.zero_le _, fun x => ?_⟩
    have hge : ¬ p x < 0 := fun hlt => hne ⟨x, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
    rw [eval_depthTwo, ← hp x, signRound_apply, decide_eq_false hge]
    simp [interpretation]

/-- Corollary of `exists_depthTwo_of_signRound` for `IsPTFOn` [O'Donnell, Exercise 5.12(b)]
[ODonnell2014]: every polynomial threshold function over `T` is computed by a depth-two weighted
threshold circuit with at most `n * #T` (in particular `≤ 2 * n * #T`) bottom threshold gates. -/
theorem exists_depthTwo_of_isPTFOn {n : ℕ} {T : Finset (Finset (Fin n))} {f : BooleanFunction n}
    (hf : IsPTFOn T f) :
    ∃ (top : Op) (bottom : Fin top.arity → Op) (args : ∀ j, Fin (bottom j).arity → Fin n),
      top.arity ≤ n * #T ∧
      (∀ x, (depthTwo top bottom args).eval interpretation x 0 = f x) := by
  obtain ⟨p, hpT, hp⟩ := hf
  refine exists_depthTwo_of_signRound hpT fun x => ?_
  rw [signRound_apply]
  have h := hp x
  cases hfx : f x <;> rw [hfx] at h
  · simp only [signVal_false, one_mul] at h
    exact decide_eq_false h.not_gt
  · simp only [signVal_true, neg_one_mul, Left.neg_pos_iff] at h
    exact decide_eq_true h

/-- **Exponential threshold-of-parities lower bound for `CQ_{2m}`**
[O'Donnell, Exercise 5.12(d)][ODonnell2014]: any nonzero polynomial `p` supported on a family `T`
of characters whose sign agrees weakly with `CQ_{2m}` (`0 ≤ signVal (CQ_{2m} x) * p x`) requires
`2 ^ m ≤ #T`. -/
theorem two_pow_le_card_of_nonneg_mul_completeQuadratic (m : ℕ)
    {T : Finset (Finset (Fin (2 * m)))} {p : BitString (2 * m) → ℝ}
    (hpT : ∀ S ∉ T, fourierCoeff p S = 0) (hp₀ : p ≠ 0)
    (hp : ∀ x, 0 ≤ signVal (completeQuadratic (2 * m) x) * p x) :
    2 ^ m ≤ #T := by
  have h1 := one_le_sum_abs_fourierCoeff_of_nonneg_mul hpT hp₀ hp
  have hsum : (∑ S ∈ T, |fourierCoeff (fun x => signVal (completeQuadratic (2 * m) x)) S|) =
      (#T : ℝ) / 2 ^ m := by
    rw [sum_congr rfl fun S _ => abs_fourierCoeff_signVal_completeQuadratic_even m S,
      sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsum, one_le_div (by positivity : (0 : ℝ) < 2 ^ m)] at h1
  exact_mod_cast h1

/-- `IsPTFOn` specialization of `two_pow_le_card_of_nonneg_mul_completeQuadratic`
[O'Donnell, Exercise 5.12(d)][ODonnell2014]: every polynomial threshold representation of `CQ_{2m}`
over `T` satisfies `2 ^ m ≤ #T`. -/
theorem two_pow_le_card_of_isPTFOn_completeQuadratic (m : ℕ)
    {T : Finset (Finset (Fin (2 * m)))} (hf : IsPTFOn T (completeQuadratic (2 * m))) :
    2 ^ m ≤ #T := by
  obtain ⟨p, hpT, hp⟩ := hf
  exact two_pow_le_card_of_nonneg_mul_completeQuadratic m hpT
    (fun h0 => by simpa [h0] using hp (fun _ => false)) fun x => (hp x).le

/-- `signRound` specialization of `two_pow_le_card_of_nonneg_mul_completeQuadratic`
[O'Donnell, Exercise 5.12(d)][ODonnell2014]: for `1 ≤ m`, any polynomial `p` supported on `T` with
`signRound p = CQ_{2m}` satisfies `2 ^ m ≤ #T`. (The hypothesis `1 ≤ m` is necessary because at
`m = 0`, `CQ_0 = const false = signRound 0` with `T = ∅`.) -/
theorem two_pow_le_card_of_signRound_completeQuadratic {m : ℕ} (hm : 1 ≤ m)
    {T : Finset (Finset (Fin (2 * m)))} {p : BitString (2 * m) → ℝ}
    (hpT : ∀ S ∉ T, fourierCoeff p S = 0)
    (hp : ∀ x, signRound p x = completeQuadratic (2 * m) x) :
    2 ^ m ≤ #T := by
  have hp₀ : p ≠ 0 := by
    intro h0
    let x₀ : BitString (2 * m) := fun i => decide (i.val < 2)
    have hw : #{i : Fin (2 * m) | x₀ i = true} = 2 := by
      have hset : (univ.filter fun i : Fin (2 * m) => x₀ i = true) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, x₀, decide_eq_true_eq, mem_insert,
          mem_singleton, Fin.ext_iff]
        omega
      rw [hset, card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    have htrue : completeQuadratic (2 * m) x₀ = true := by
      rw [completeQuadratic_apply, hw]
      decide
    have hfalse : signRound p x₀ = false := by
      simp [h0, signRound_apply]
    exact Bool.false_ne_true (hfalse.symm.trans ((hp x₀).trans htrue))
  refine two_pow_le_card_of_nonneg_mul_completeQuadratic m hpT hp₀ fun x => ?_
  rw [← hp x, signRound_apply]
  by_cases hlt : p x < 0
  · simp only [hlt, decide_true, signVal_true, neg_one_mul]
    linarith
  · simp only [hlt, decide_false, signVal_false, one_mul]
    linarith

end Cslib.Circuits.Boolean.WeightedThreshold
