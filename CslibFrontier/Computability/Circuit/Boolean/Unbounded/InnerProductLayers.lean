/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Alternating
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.BooleanAnalysis.CharacterProjection
import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Depth-3 AC⁰ circuits versus threshold-of-parities circuits

Formalizes [O'Donnell, Exercise 5.14][ODonnell2014]: there exists a Boolean function on `n` bits
computable by a polynomial-size depth-3 alternating circuit (`Alternating n 3`, O'Donnell §4.5)
that requires any threshold-of-parities representation to have size at least `n ^ log₂ n`.

Following O'Donnell's hint, we pad the `m`-pair inner product modulo `2` (`paddedInnerProduct m n`)
onto the first `2m` coordinates of `BitString n`:

* **Depth-3 upper bound** (`Alternating.exists_paddedInnerProduct`): partitioning `m = a * b` pairs
  into `a` blocks of `b` pairs, Layer 1 (AND) tests every assignment to each `2b`-bit block
  (`a * 2 ^ (2 * b)` gates, width `≤ 2 * b`), Layer 2 (OR) rules out each even-parity block-output
  vector `w ∈ {0, 1} ^ a` (`≤ 2 ^ a` gates), and Layer 3 (AND) combines all Layer 2 gates, giving
  interior size at most `a * 2 ^ (2 * b) + 2 ^ a`.
* **Threshold-of-parities lower bound** (`two_pow_le_card_of_nonneg_mul_paddedInnerProduct`):
  every Fourier coefficient of `signVal ∘ paddedInnerProduct m n` has magnitude at most `2 ^ (-m)`
  (`abs_fourierCoeff_paddedInnerProduct_le`), so Theorem 5.10
  (`BitString.one_le_sum_abs_fourierCoeff_of_nonneg_mul`) forces any parity family `T` supporting a
  nonzero PTF representation (including `BitString.IsPTFOn T`) to satisfy `2 ^ m ≤ #T`.
* **Separation** (`Alternating.exists_depth_three_ptf_size_lower_bound`): choosing
  `a = b = Nat.clog 2 n` (`m = (Nat.clog 2 n) ^ 2`) for `128 ≤ n` yields `m + m ≤ n`, a depth-3
  alternating circuit of size at most `n ^ 3`, and a threshold-of-parities size lower bound of at
  least `n ^ Real.logb 2 n` (in fact `n ^ Nat.clog 2 n`).

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.paddedInnerProduct`: inner product modulo `2` on the first
  `m + m` coordinates of `BitString n`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.Alternating.exists_paddedInnerProduct`: depth-3 alternating
  circuit of size at most `a * 2 ^ (2 * b) + 2 ^ a` and width at most `2 * b` for
  `paddedInnerProduct (a * b) n`.
* `Cslib.Circuits.Boolean.Unbounded.abs_fourierCoeff_paddedInnerProduct_le`: Fourier `L∞` bound
  `2 ^ (-m)` for `paddedInnerProduct m n`.
* `Cslib.Circuits.Boolean.Unbounded.two_pow_le_card_of_nonneg_mul_paddedInnerProduct`,
  `Cslib.Circuits.Boolean.Unbounded.two_pow_le_card_of_isPTFOn_paddedInnerProduct`:
  threshold-of-parities size lower bound `2 ^ m ≤ #T`.
* `Cslib.Circuits.Boolean.Unbounded.Alternating.exists_depth_three_ptf_size_lower_bound`:
  Exercise 5.14 separation for every `n ≥ 128`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §5.6, Exercise 5.14, p. 135.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators

/-- Inner product modulo `2` on the first `m + m` coordinates of an `n`-bit string, ignoring the
remaining `n - (m + m)` coordinates. -/
@[expose] def paddedInnerProduct (m n : ℕ) (hm : m + m ≤ n) (x : BitString n) : Bool :=
  (fun i : Fin m => x ⟨i.val, by omega⟩) ⬝ᵥ (fun i : Fin m => x ⟨m + i.val, by omega⟩)

/-! ### Depth-3 alternating circuit for `paddedInnerProduct` -/

private def leftPos {a b n : ℕ} (h : a * b + a * b ≤ n) (j : Fin a) (t : Fin b) : Fin n :=
  ⟨(finProdFinEquiv (j, t)).val, by omega⟩

private def rightPos {a b n : ℕ} (h : a * b + a * b ≤ n) (j : Fin a) (t : Fin b) : Fin n :=
  ⟨a * b + (finProdFinEquiv (j, t)).val, by omega⟩

private theorem paddedInnerProduct_eq_parity_blocks {a b n : ℕ} (h : a * b + a * b ≤ n)
    (x : BitString n) :
    paddedInnerProduct (a * b) n h x =
      parity a fun j => (fun t => x (leftPos h j t)) ⬝ᵥ (fun t => x (rightPos h j t)) := by
  rw [paddedInnerProduct, dotProduct, parity, parityOn_eq_sum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rfl

private theorem blockLiterals_nodup {a b n : ℕ} (h : a * b + a * b ≤ n) (j : Fin a)
    (u v : BitString b) :
    (((List.finRange b).map (fun t => (leftPos h j t, u t)) ++
      (List.finRange b).map (fun t => (rightPos h j t, v t))).map Prod.fst).Nodup := by
  simp only [List.map_append, List.map_map, Function.comp_def]
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange b).map fun t₁ t₂ ht => ?_,
    (List.nodup_finRange b).map fun t₁ t₂ ht => ?_, ?_⟩
  · have hval := congrArg Fin.val ht
    dsimp [leftPos] at hval
    exact congrArg Prod.snd (finProdFinEquiv.injective (Fin.ext hval))
  · have hval := congrArg Fin.val ht
    dsimp [rightPos] at hval
    have h1 : finProdFinEquiv (j, t₁) = finProdFinEquiv (j, t₂) := Fin.ext (by omega)
    exact congrArg Prod.snd (finProdFinEquiv.injective h1)
  · intro i hi₁ i' hi₂ hEq
    simp only [List.mem_map, List.mem_finRange, true_and] at hi₁ hi₂
    obtain ⟨t₁, rfl⟩ := hi₁
    obtain ⟨t₂, rfl⟩ := hi₂
    have hval := congrArg Fin.val hEq
    dsimp [leftPos, rightPos] at hval
    omega

private theorem eval_blockLiterals {a b n : ℕ} (h : a * b + a * b ≤ n) (j : Fin a)
    (u v : BitString b) (x : BitString n) :
    Layers.combine true (Literal.eval x)
        ((List.finRange b).map (fun t => (leftPos h j t, u t)) ++
          (List.finRange b).map (fun t => (rightPos h j t, v t))) = true ↔
      (fun t => x (leftPos h j t)) = u ∧ (fun t => x (rightPos h j t)) = v := by
  simp only [Layers.combine, ↓reduceIte, List.all_append, Bool.and_eq_true, List.all_eq_true,
    List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    Literal.eval, beq_iff_eq, funext_iff]

/-- **Depth-3 alternating circuit for block-decomposed padded inner product**
[O'Donnell, Exercise 5.14][ODonnell2014]: `paddedInnerProduct (a * b) n` is computed by a depth-3
alternating circuit (`AND ∘ OR ∘ AND`) of interior size at most `a * 2 ^ (2 * b) + 2 ^ a` and
bottom width at most `2 * b`. -/
theorem Alternating.exists_paddedInnerProduct {a b n : ℕ} (h : a * b + a * b ≤ n) :
    ∃ C : Alternating n 3, (∀ x, C.eval x = paddedInnerProduct (a * b) n h x) ∧
      C.size ≤ a * 2 ^ (2 * b) + 2 ^ a ∧ C.width ≤ 2 * b := by
  classical
  let J₁ := Fin a × BitString b × BitString b
  let e₁ := Fintype.equivFin J₁
  let src₁ (q : J₁) : List (Literal (Fin n)) :=
    (List.finRange b).map (fun t => (leftPos h q.fst t, q.snd.fst t)) ++
      (List.finRange b).map (fun t => (rightPos h q.fst t, q.snd.snd t))
  let L₁ : Layers n 1 true (Fintype.card J₁) :=
    Layers.bottom true (src₁ ∘ e₁.symm) fun i => blockLiterals_nodup h _ _ _
  let J₂ := {w : BitString a // parity a w = false}
  let e₂ := Fintype.equivFin J₂
  let src₂ (w : J₂) : List (Fin (Fintype.card J₁)) :=
    ((univ.filter fun q : J₁ => (q.snd.fst ⬝ᵥ q.snd.snd) ≠ w.val q.fst).image e₁).toList
  let L₂ : Layers n 2 false (Fintype.card J₂) :=
    L₁.step (src₂ ∘ e₂.symm) fun _ => nodup_toList _
  let C : Alternating n 3 :=
    ⟨by decide, true, L₂.step (fun _ => List.finRange _) fun _ => List.nodup_finRange _⟩
  refine ⟨C, fun x => ?_, ?_, ?_⟩
  · have hL₁ (q : J₁) : L₁.eval x (e₁ q) = true ↔
        (fun t => x (leftPos h q.fst t)) = q.snd.fst ∧
          (fun t => x (rightPos h q.fst t)) = q.snd.snd := by
      simpa only [L₁, Layers.eval, Function.comp_apply, Equiv.symm_apply_apply] using
        eval_blockLiterals h q.fst q.snd.fst q.snd.snd x
    let g : BitString a := fun j =>
      (fun t => x (leftPos h j t)) ⬝ᵥ (fun t => x (rightPos h j t))
    have hL₂ (w : J₂) : L₂.eval x (e₂ w) = true ↔ g ≠ w.val := by
      simp only [L₂, Layers.eval, Layers.combine, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Function.comp_apply, Equiv.symm_apply_apply, List.any_eq_true, src₂, mem_toList,
        mem_image, mem_filter, mem_univ, true_and, exists_exists_and_eq_and, hL₁]
      constructor
      · rintro ⟨⟨j, u, v⟩, hne, hu, hv⟩ hg
        dsimp at hne hu hv
        subst hu hv
        exact hne (congrFun hg j)
      · intro hne
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
        exact ⟨⟨j, fun t => x (leftPos h j t), fun t => x (rightPos h j t)⟩, hj, rfl, rfl⟩
    rw [paddedInnerProduct_eq_parity_blocks, Bool.eq_iff_iff]
    change Layers.combine true (L₂.eval x) (List.finRange _) = true ↔ parity a g = true
    simp only [Layers.combine, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies]
    rw [← e₂.forall_congr_right]
    simp only [hL₂]
    refine ⟨fun hall => ?_, fun hp w hgw => Bool.false_ne_true (by rwa [hgw, w.property] at hp)⟩
    cases hp : parity a g
    · exact (hall ⟨g, hp⟩ rfl).elim
    · rfl
  · have hJ₁ : Fintype.card J₁ = a * 2 ^ (2 * b) := by
      simp only [J₁, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
        prod_const, card_univ, two_mul, pow_add]
    have hJ₂ : Fintype.card J₂ ≤ 2 ^ a := (Fintype.card_subtype_le _).trans (by simp)
    change L₁.gates + Fintype.card J₂ + 1 - 1 ≤ a * 2 ^ (2 * b) + 2 ^ a
    rw [Nat.add_sub_cancel]
    exact Nat.add_le_add hJ₁.le hJ₂
  · change Finset.univ.sup (fun i => (src₁ (e₁.symm i)).length) ≤ 2 * b
    exact Finset.sup_le fun i _ => by simp [src₁, two_mul]

/-! ### Fourier `L∞` bound and threshold-of-parities lower bound -/

/-- **Fourier `L∞` bound for padded inner product**: every Fourier coefficient of
`signVal ∘ paddedInnerProduct m n` has magnitude at most `2 ^ (-m)`. -/
theorem abs_fourierCoeff_paddedInnerProduct_le {m n : ℕ} (hm : m + m ≤ n) (S : Finset (Fin n)) :
    |fourierCoeff (fun x => signVal (paddedInnerProduct m n hm x)) S| ≤ 1 / (2 : ℝ) ^ m := by
  let e : Fin (m + m) ⊕ Fin (n - (m + m)) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let T : Finset (Fin (m + m) ⊕ Fin (n - (m + m))) := S.map e.symm.toEmbedding
  let S₁ : Finset (Fin (m + m)) := T.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset (Fin (n - (m + m))) := T.preimage Sum.inr Sum.inr_injective.injOn
  have hcomp : fourierCoeff (fun x => signVal (paddedInnerProduct m n hm x)) S =
      fourierCoeff (fun z : Fin (m + m) ⊕ Fin (n - (m + m)) → Bool =>
        signVal (paddedInnerProduct m n hm (z ∘ e.symm))) T := by
    have h := fourierCoeff_comp_arrowCongr e
      (fun x => signVal (paddedInnerProduct m n hm x)) T
    have hT : T.map e.toEmbedding = S := by ext k; simp [T]
    rw [hT] at h
    simpa only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_def] using h.symm
  have hpad : ∀ (z : BitString (m + m)) (w : BitString (n - (m + m))),
      paddedInnerProduct m n hm (Sum.elim z w ∘ e.symm) = fstBits z ⬝ᵥ sndBits z := by
    intro z w
    simp only [paddedInnerProduct, dotProduct]
    refine sum_congr rfl fun i _ => ?_
    have h1 : e.symm ⟨i.val, by omega⟩ = Sum.inl ⟨i.val, by omega⟩ :=
      e.symm_apply_eq.mpr (by simp [e, finSumFinEquiv_apply_left])
    have h2 : e.symm ⟨m + i.val, by omega⟩ = Sum.inl ⟨m + i.val, by omega⟩ :=
      e.symm_apply_eq.mpr (by simp [e, finSumFinEquiv_apply_left])
    simp only [Function.comp_apply, h1, h2, Sum.elim_inl]
    rfl
  have hfc : fourierCoeff (fun x => signVal (paddedInnerProduct m n hm x)) S =
      fourierCoeff (fun z : BitString (m + m) => signVal (fstBits z ⬝ᵥ sndBits z)) S₁ *
        (𝔼 w : BitString (n - (m + m)), chi ℝ S₂ w) := by
    rw [hcomp, fourierCoeff,
      ← Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow _ _ Bool).symm
        (fun p => signVal (paddedInnerProduct m n hm (Sum.elim p.1 p.2 ∘ e.symm)) *
          chi ℝ T (Sum.elim p.1 p.2))
        (fun z => signVal (paddedInnerProduct m n hm (z ∘ e.symm)) * chi ℝ T z)
        (fun _ => rfl),
      Fintype.expect_prod_type]
    simp only [hpad, chi_sum_elim, ← mul_assoc, ← expect_mul, ← mul_expect]
    rfl
  rw [hfc, abs_mul, abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits, expect_chi]
  by_cases hS₂ : S₂ = ∅
  · simp [hS₂]
  · simp only [hS₂, ↓reduceIte, abs_zero, mul_zero]
    positivity

/-- **Threshold-of-parities size lower bound for padded inner product**
[O'Donnell, Exercise 5.14][ODonnell2014]: any parity family `T` supporting a nonzero real function
`p` agreeing in sign with `paddedInnerProduct m n` (`0 ≤ signVal (f x) * p x` everywhere) has size
at least `2 ^ m`. -/
theorem two_pow_le_card_of_nonneg_mul_paddedInnerProduct {m n : ℕ} (hm : m + m ≤ n)
    {T : Finset (Finset (Fin n))} {p : BitString n → ℝ}
    (hpT : ∀ S ∉ T, fourierCoeff p S = 0) (hp₀ : p ≠ 0)
    (hp : ∀ x, 0 ≤ signVal (paddedInnerProduct m n hm x) * p x) :
    2 ^ m ≤ #T := by
  have h1 := one_le_sum_abs_fourierCoeff_of_nonneg_mul hpT hp₀ hp
  have h2 : ∑ S ∈ T, |fourierCoeff (fun x => signVal (paddedInnerProduct m n hm x)) S| ≤
      (#T : ℝ) * (1 / (2 : ℝ) ^ m) := by
    calc _ ≤ ∑ _S ∈ T, (1 / (2 : ℝ) ^ m) :=
          sum_le_sum fun S _ => abs_fourierCoeff_paddedInnerProduct_le hm S
      _ = (#T : ℝ) * (1 / (2 : ℝ) ^ m) := by rw [sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hreal : (2 : ℝ) ^ m ≤ (#T : ℝ) := by
    have := h1.trans h2
    rw [mul_one_div, le_div_iff₀ hpos, one_mul] at this
    exact this
  exact_mod_cast hreal

/-- Strict `IsPTFOn` specialization of `two_pow_le_card_of_nonneg_mul_paddedInnerProduct`. -/
theorem two_pow_le_card_of_isPTFOn_paddedInnerProduct {m n : ℕ} (hm : m + m ≤ n)
    {T : Finset (Finset (Fin n))} (hf : IsPTFOn T (paddedInnerProduct m n hm)) :
    2 ^ m ≤ #T := by
  obtain ⟨p, hpT, hp⟩ := hf
  refine two_pow_le_card_of_nonneg_mul_paddedInnerProduct hm hpT ?_ fun x => (hp x).le
  rintro rfl
  simpa using hp (fun _ => false)

/-! ### Main separation (Exercise 5.14) -/

private theorem two_mul_sq_le_two_pow_sub_one (k : ℕ) (hk : 8 ≤ k) :
    2 * k ^ 2 ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 2 * (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [Nat.add_sub_cancel]
    omega

private theorem two_mul_clog_sq_le {n : ℕ} (hn : 128 ≤ n) :
    2 * (Nat.clog 2 n) ^ 2 ≤ n := by
  set k := Nat.clog 2 n
  by_cases hk8 : 8 ≤ k
  · have hlt : 2 ^ (k - 1) < n := Nat.pow_pred_clog_lt_self 2 (by omega)
    exact (two_mul_sq_le_two_pow_sub_one k hk8).trans hlt.le
  · have hk7 : k ≤ 7 := by omega
    nlinarith

/-- **Depth-3 AC⁰ versus threshold-of-parities separation**
[O'Donnell, Exercise 5.14][ODonnell2014]: for every `n ≥ 128`, there exists a Boolean function on
`n` bits computable by a depth-3 alternating circuit (`Alternating n 3`) of size at most `n ^ 3`,
yet every threshold-of-parities representation (`p ≠ 0` supported on parity family `T` with
`0 ≤ signVal (f x) * p x` everywhere) has size at least `n ^ log₂ n`. -/
theorem Alternating.exists_depth_three_ptf_size_lower_bound {n : ℕ} (hn : 128 ≤ n) :
    ∃ f : BitString n → Bool,
      (∃ C : Alternating n 3, (∀ x, C.eval x = f x) ∧ C.size ≤ n ^ 3) ∧
      (∀ (T : Finset (Finset (Fin n))) (p : BitString n → ℝ),
        (∀ S ∉ T, fourierCoeff p S = 0) → p ≠ 0 →
        (∀ x, 0 ≤ signVal (f x) * p x) →
        (n : ℝ) ^ Real.logb 2 (n : ℝ) ≤ (#T : ℝ)) := by
  set k := Nat.clog 2 n
  have h2m : k * k + k * k ≤ n := by
    have := two_mul_clog_sq_le hn
    nlinarith
  refine ⟨paddedInnerProduct (k * k) n h2m, ?_, ?_⟩
  · obtain ⟨C, heval, hsize, _⟩ := Alternating.exists_paddedInnerProduct (a := k) (b := k) h2m
    refine ⟨C, heval, hsize.trans ?_⟩
    have hk_pos : 1 ≤ k := by
      have : 0 < k := Nat.clog_pos (by decide) (by omega)
      omega
    have hpow : 2 ^ k ≤ 2 * n := by
      have hlt : 2 ^ (k - 1) < n := Nat.pow_pred_clog_lt_self 2 (by omega)
      have hsplit : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
    have h4k : 4 * k + 2 ≤ n := by
      by_cases hk3 : 3 ≤ k
      · nlinarith [two_mul_clog_sq_le hn]
      · omega
    have hsq : 2 ^ (2 * k) ≤ 4 * n ^ 2 := by
      calc 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [pow_mul']
        _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hpow 2
        _ = 4 * n ^ 2 := by ring
    calc k * 2 ^ (2 * k) + 2 ^ k
        ≤ k * (4 * n ^ 2) + 2 * n := Nat.add_le_add (Nat.mul_le_mul_left k hsq) hpow
      _ ≤ (4 * k + 2) * n ^ 2 := by nlinarith
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ h4k
      _ = n ^ 3 := by ring
  · intro T p hpT hp₀ hp
    have hcard : 2 ^ (k * k) ≤ #T :=
      two_pow_le_card_of_nonneg_mul_paddedInnerProduct h2m hpT hp₀ hp
    have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
    have hn_pow_le : n ^ k ≤ 2 ^ (k * k) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hn_le k
    have hlog_le : Real.logb 2 (n : ℝ) ≤ (k : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast hn_le
    calc (n : ℝ) ^ Real.logb 2 (n : ℝ)
        ≤ (n : ℝ) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hlog_le
      _ = ((n ^ k : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
      _ ≤ (#T : ℝ) := by exact_mod_cast hn_pow_le.trans hcard

end Cslib.Circuits.Boolean.Unbounded
