/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, additions to `Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous`)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Weighted total-degree and support-cardinality bounds for multivariate polynomials

Structural upper bounds on `MvPolynomial.weightedTotalDegree` for constants, variables, sums,
finite sums, products, and comparison with `MvPolynomial.totalDegree`, all holding over any
commutative semiring without nontriviality assumptions. This module also bounds the support
cardinality of a multivariate polynomial of bounded total degree whose variables lie in a finite
set `S`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_add_le`:
  weighted total degree bound for a sum of two polynomials.
* `Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_sum_le`:
  weighted total degree bound for a finite sum of polynomials.
* `Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_mul_le`:
  weighted total degree bound for a product of two polynomials.
* `Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_C`:
  every constant polynomial has weighted total degree `0`.
* `Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_X_le`:
  a formal variable `X v` has weighted total degree at most any bound above `w v`.
* `Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_le_totalDegree_mul`:
  uniform weight bound `p.weightedTotalDegree w ≤ p.totalDegree * b`.
* `Cslib.ForMathlib.MvPolynomial.card_support_le_of_vars_subset`:
  a polynomial of total degree at most `d` with variables in `S` has at most `(S.card + 1) ^ d`
  monomials in its support.
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The sum of two polynomials of weighted total degree at most `bound` has weighted total degree
at most `bound`. -/
theorem weightedTotalDegree_add_le (w : σ → ℕ) {bound : ℕ} {p q : MvPolynomial σ R}
    (hp : p.weightedTotalDegree w ≤ bound) (hq : q.weightedTotalDegree w ≤ bound) :
    (p + q).weightedTotalDegree w ≤ bound := by
  classical
  refine Finset.sup_le fun d hd => ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact (MvPolynomial.le_weightedTotalDegree w h).trans hp
  · exact (MvPolynomial.le_weightedTotalDegree w h).trans hq

/-- A finite sum of polynomials of weighted total degree at most `bound` has weighted total degree
at most `bound`. -/
theorem weightedTotalDegree_sum_le {ι : Type*} (w : σ → ℕ) {bound : ℕ}
    {s : Finset ι} {f : ι → MvPolynomial σ R}
    (hf : ∀ i ∈ s, (f i).weightedTotalDegree w ≤ bound) :
    (∑ i ∈ s, f i).weightedTotalDegree w ≤ bound := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.weightedTotalDegree_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedTotalDegree_add_le w (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The product of polynomials of weighted total degrees at most `b₁` and `b₂` has weighted total
degree at most `b₁ + b₂`. -/
theorem weightedTotalDegree_mul_le (w : σ → ℕ) {b₁ b₂ : ℕ} {p q : MvPolynomial σ R}
    (hp : p.weightedTotalDegree w ≤ b₁) (hq : q.weightedTotalDegree w ≤ b₂) :
    (p * q).weightedTotalDegree w ≤ b₁ + b₂ := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨⟨d₁, d₂⟩, hmem, rfl⟩ := Finset.mem_image.mp (MvPolynomial.support_mul p q hd)
  rcases Finset.mem_product.mp hmem with ⟨hd₁, hd₂⟩
  dsimp only [Function.uncurry]
  rw [map_add]
  exact Nat.add_le_add ((MvPolynomial.le_weightedTotalDegree w hd₁).trans hp)
    ((MvPolynomial.le_weightedTotalDegree w hd₂).trans hq)

/-- Every constant polynomial has weighted total degree `0`, without requiring `Nontrivial R`. -/
@[simp, scoped grind =] theorem weightedTotalDegree_C (w : σ → ℕ) (c : R) :
    (C c : MvPolynomial σ R).weightedTotalDegree w = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd => ?_)
  have hd0 : d = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst hd0
  simp

/-- A formal variable `X v` has weighted total degree at most `bound` whenever `w v ≤ bound`,
without requiring `Nontrivial R`. -/
theorem weightedTotalDegree_X_le (w : σ → ℕ) (v : σ) {bound : ℕ} (hv : w v ≤ bound) :
    (X v : MvPolynomial σ R).weightedTotalDegree w ≤ bound := by
  refine Finset.sup_le fun d hd => ?_
  have hd0 : d = Finsupp.single v 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst hd0
  simpa [Finsupp.weight_single] using hv

/-- If every variable has weight at most `b`, then `p.weightedTotalDegree w ≤ p.totalDegree * b`. -/
theorem weightedTotalDegree_le_totalDegree_mul (w : σ → ℕ) {b : ℕ} (hw : ∀ v, w v ≤ b)
    (p : MvPolynomial σ R) : p.weightedTotalDegree w ≤ p.totalDegree * b := by
  refine Finset.sup_le fun d hd => ?_
  calc
    Finsupp.weight w d = ∑ v ∈ d.support, d v * w v := by
      simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ v ∈ d.support, d v * b :=
      Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hw v)
    _ = (d.sum fun _ e => e) * b := by rw [← Finset.sum_mul, Finsupp.sum]
    _ ≤ p.totalDegree * b := Nat.mul_le_mul_right b (MvPolynomial.le_totalDegree hd)

private theorem sum_option_single_of_list {S : Finset σ} :
    ∀ (L : List S) (k : ℕ), L.length ≤ k →
      (∑ t : Fin k, match (if h : t.val < L.length then some L[t.val] else none) with
        | none => (0 : σ →₀ ℕ) | some i => Finsupp.single i.val 1) =
        (L.map fun i => Finsupp.single i.val 1).sum
  | [], _, _ => by simp
  | a :: tl, 0, hk => absurd hk (by simp)
  | a :: tl, k' + 1, hk => by
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    simp only [Fin.val_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_cons_zero, Fin.val_succ, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
    exact congrArg (Finsupp.single a.val 1 + ·)
      (sum_option_single_of_list tl k' (by simpa using hk))

/-- Every polynomial of total degree at most `d` depending only on variables in `S` has at most
`(S.card + 1) ^ d` nonzero monomials in its support. -/
theorem card_support_le_of_vars_subset {d : ℕ}
    {f : MvPolynomial σ R} {S : Finset σ}
    (hdeg : f.totalDegree ≤ d) (hvars : MvPolynomial.vars f ⊆ S) :
    f.support.card ≤ (S.card + 1) ^ d := by
  classical
  let g : (Fin d → Option S) → (σ →₀ ℕ) := fun w =>
    ∑ t : Fin d, match w t with | none => 0 | some i => Finsupp.single i.val 1
  have hsurj : ∀ μ ∈ f.support, ∃ w : Fin d → Option S, g w = μ := fun μ hμ => by
    have hsum : μ.sum (fun _ k => k) ≤ d := (MvPolynomial.le_totalDegree hμ).trans hdeg
    have hsupp : ∀ i ∈ μ.support, i ∈ S := fun i hi =>
      hvars ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨μ, hμ, hi⟩)
    let lst : List S := μ.support.attach.toList.flatMap fun ⟨i, hi⟩ =>
      List.replicate (μ i) ⟨i, hsupp i hi⟩
    have hlen : lst.length = μ.sum (fun _ k => k) := by
      simp only [lst, List.length_flatMap, List.length_replicate, Finsupp.sum]
      rw [Finset.sum_map_toList, Finset.sum_attach (s := μ.support) (f := fun i => μ i)]
    refine ⟨fun t => if h : t.val < lst.length then some lst[t.val] else none, ?_⟩
    dsimp only [g]
    rw [sum_option_single_of_list lst d (by omega)]
    ext i
    have hlistSum : ∀ (L : List (σ →₀ ℕ)), (L.sum) i = (L.map (· i)).sum := fun L => by
      induction L with
      | nil => simp
      | cons x xs ihL => simp [ihL]
    have hflatSum : ∀ (L : List {x // x ∈ μ.support}),
        ((L.flatMap fun a => List.replicate (μ a.val) (if a.val = i then 1 else 0)).sum) =
          (L.map fun a => μ a.val * if a.val = i then 1 else 0).sum := fun L => by
      induction L with
      | nil => simp
      | cons a tl ihL => simp [List.sum_append, ihL]
    rw [hlistSum]
    simp only [lst, List.map_flatMap, List.map_replicate, Finsupp.single_apply, eq_comm (a := i)]
    rw [hflatSum, Finset.sum_map_toList,
      Finset.sum_attach (s := μ.support) (f := fun j => μ j * if j = i then 1 else 0)]
    by_cases hi : i ∈ μ.support
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd hi h)]
      simp
    · rw [Finset.sum_eq_zero fun j hj => by
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]]
      exact (Finsupp.notMem_support_iff.mp hi).symm
  have hsub : f.support ⊆ Finset.univ.image g := fun μ hμ =>
    let ⟨w, hw⟩ := hsurj μ hμ
    Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩
  calc
    f.support.card ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → Option S)).card := Finset.card_image_le
    _ = (S.card + 1) ^ d := by simp [Fintype.card_pi, Fintype.card_option]

end Cslib.ForMathlib.MvPolynomial
