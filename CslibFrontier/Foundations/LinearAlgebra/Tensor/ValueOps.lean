/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: the value of a tensor)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Value
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ValueProduct
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power

/-!
# Operations on lower bounds for the value

Further closure properties of the witnessed lower bounds `Cslib.Tensor.LeLogValue` on the value
`V_ρ` of [Le Gall][LeGall2014], arXiv:1401.7714v1, §2.2, Definition 2.1, used by the laser method
([Coppersmith and Winograd][CoppersmithWinograd1990], §8, p. 264, which defines the value;
[Le Gall][LeGall2014], arXiv:1401.7714v1, §4.1):

* `Cslib.Tensor.leLogValue_unit`: `V_ρ(⟨e⟩) ≥ e` for the unit tensor;
* `Cslib.Tensor.LeLogValue.tprodPi`: `V_ρ(⊗_t T_t) ≥ ∏_t V_ρ(T_t)` for a finite product;
* `Cslib.Tensor.LeLogValue.of_tpow` and `Cslib.Tensor.LeLogValue.of_cycSym`:
  `V_ρ(T^{⊗ n}) ≥ 2^v → V_ρ(T) ≥ 2^{v/n}` and `V_ρ(cycSym T) ≥ 2^v → V_ρ(T) ≥ 2^{v/3}`, both from
  a private bound for restrictions `cycSym S ≤ (cycSym T)^{⊗ k}`;
* `Cslib.Tensor.LeLogValue.of_forall_sub`: the bounds form a closed set.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  §2.2
* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990]
-/

public section

namespace Cslib.Tensor

open Matrix

variable {K : Type*} [CommRing K] {X Y Z X' Y' Z' : Type*}

/-- The bounds are closed: a bound `v - η` for every `η > 0` gives the bound `v`. -/
theorem LeLogValue.of_forall_sub [Fintype X] [Fintype Y] [Fintype Z] {ρ v : ℝ}
    {T : Tensor K X Y Z} (h : ∀ η > 0, LeLogValue ρ T (v - η)) : LeLogValue ρ T v := by
  intro ε hε
  obtain ⟨N, e, m, k, hN, he, hm, hT, hval⟩ := h (ε / 2) (by positivity) (ε / 2) (by positivity)
  exact ⟨N, e, m, k, hN, he, hm, hT, le_trans (by ring_nf; rfl) hval⟩

/-- The cyclic symmetrization of the unit tensor `⟨e⟩` restricts `⟨e³⟩ ⊗ ⟨1, 1, 1⟩`. -/
private theorem isRestriction_unit_cube (e : ℕ) :
    IsRestriction (tprod (unit (e * (e * e))) (mm 1 1 1) : Tensor K _ _ _)
      (tpow 1 (cycSym (unit e))) := by
  classical
  let d : Fin (e * (e * e)) → Fin e × Fin e × Fin e := fun k =>
    ((finProdFinEquiv.symm k).1, finProdFinEquiv.symm (finProdFinEquiv.symm k).2)
  have hd : Function.Injective d := by
    intro k k' hk
    simp only [d, Prod.mk.injEq] at hk
    apply finProdFinEquiv.symm.injective
    exact Prod.ext hk.1 (finProdFinEquiv.symm.injective hk.2)
  refine ⟨incl fun p : Fin (e * (e * e)) × (Fin 1 × Fin 1) => fun _ : Fin 1 => d p.1,
    incl fun p : Fin (e * (e * e)) × (Fin 1 × Fin 1) => fun _ : Fin 1 => d p.1,
    (incl fun p : Fin (e * (e * e)) × (Fin 1 × Fin 1) => fun _ : Fin 1 => d p.1)ᵀ, ?_⟩
  rw [restrict_incl]
  funext ⟨k, a⟩ ⟨k', b⟩ ⟨k'', c⟩
  simp only [tpow_apply, cycSym, tprod_apply, cycRot_apply, unit_apply, mm_apply,
    Finset.univ_unique, Finset.prod_singleton]
  have ha : ∀ u v : Fin 1, u = v := fun u v => Subsingleton.elim u v
  simp only [ha a.1 c.1, ha a.2 b.1, ha b.2 c.2, and_self, ite_true, mul_one]
  have key : (k = k' ∧ k' = k'') ↔ (d k = d k' ∧ d k' = d k'') :=
    ⟨fun h => by rw [h.1, h.2]; exact ⟨rfl, rfl⟩, fun h => ⟨hd h.1, hd h.2⟩⟩
  rw [if_congr key rfl rfl]
  generalize d k = p, d k' = q, d k'' = r
  obtain ⟨x₁, x₂, x₃⟩ := p
  obtain ⟨y₁, y₂, y₃⟩ := q
  obtain ⟨z₁, z₂, z₃⟩ := r
  simp only [Prod.mk.injEq, ite_zero_mul_ite_zero, mul_one]
  exact if_congr (by grind) rfl rfl

/-- **The unit tensor `⟨e⟩` has value at least `e`**: `log₂ e ≤ log₂ V_ρ(⟨e⟩)`, witnessed at
`N = 1` by `e³` copies of `⟨1, 1, 1⟩`. -/
theorem leLogValue_unit {e : ℕ} (he : 0 < e) (ρ : ℝ) :
    LeLogValue ρ (unit e : Tensor K _ _ _) (Real.logb 2 e) := by
  intro ε hε
  refine ⟨1, e * (e * e), 1, 0, one_pos, by positivity, one_pos,
    IsDegen.of_isRestriction (isRestriction_unit_cube e), ?_⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  push_cast
  rw [Real.logb_mul he'.ne' (by positivity), Real.logb_mul he'.ne' he'.ne']
  simp only [Real.logb_one, mul_zero, add_zero]
  nlinarith

/-- The first factor times the product of the others is a restriction of the product over
`Fin (n + 1)`. -/
private theorem isRestriction_tprodPi_succ [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ}
    (T : Fin (n + 1) → Tensor K X Y Z) :
    IsRestriction (tprod (T 0) (tprodPi fun i : Fin n => T i.succ)) (tprodPi T) := by
  classical
  refine ⟨incl fun x => Fin.cons x.1 x.2, incl fun y => Fin.cons y.1 y.2,
    (incl fun z => Fin.cons z.1 z.2)ᵀ, ?_⟩
  rw [restrict_incl]
  funext x y z
  simp only [tprodPi_apply, tprod_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- **Supermultiplicativity of the value over a finite product**: bounds `v t` on
`log₂ V_ρ(T_t)` give the bound `∑_t v t` on `log₂ V_ρ(⊗_t T_t)`. -/
theorem LeLogValue.tprodPi [Fintype X] [Fintype Y] [Fintype Z] {ρ : ℝ} :
    ∀ {n : ℕ} {T : Fin n → Tensor K X Y Z} {v : Fin n → ℝ},
      (∀ t, LeLogValue ρ (T t) (v t)) → LeLogValue ρ (Tensor.tprodPi T) (∑ t, v t)
  | 0, T, v, _ => by
    classical
    have h := leLogValue_unit (K := K) one_pos ρ
    simp only [Nat.cast_one, Real.logb_one] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine h.of_isRestriction ⟨incl fun _ => isEmptyElim, incl fun _ => isEmptyElim,
      (incl fun _ => isEmptyElim)ᵀ, ?_⟩
    rw [restrict_incl]
    funext x y z
    simp [Subsingleton.elim x y, Subsingleton.elim y z]
  | n + 1, T, v, h => by
    rw [Fin.sum_univ_succ]
    exact ((h 0).tprod (LeLogValue.tprodPi fun i => h i.succ)).of_isRestriction
      (isRestriction_tprodPi_succ T)

/-- **Transfer of bounds along powers of cyclic symmetrizations**: if `cycSym S` is a restriction
of `(cycSym T)^{⊗ k}` with `k ≥ 1`, a bound `v` on `log₂ V_ρ(S)` gives the bound `v / k` on
`log₂ V_ρ(T)`. -/
private theorem LeLogValue.of_isRestriction_cycSym_tpow [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z'] {ρ v : ℝ} {S : Tensor K X' Y' Z'}
    {T : Tensor K X Y Z} {k : ℕ} (hk : 0 < k) (hST : IsRestriction (cycSym S) (tpow k (cycSym T)))
    (h : LeLogValue ρ S v) : LeLogValue ρ T (v / k) := by
  intro ε hε
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨N, e, m, d, hN, he, hm, hT, hval⟩ := h (ε * k) (by positivity)
  obtain ⟨e₁, e₂, e₃, hpow⟩ := exists_reindex_tpow_mul N k (cycSym T)
  refine ⟨N * k, e, m, d, by positivity, he, hm, ?_, ?_⟩
  · refine hT.trans_isRestriction ((hST.tpow N).trans ?_)
    rw [hpow]
    exact isRestriction_reindex _ _ _ _
  · push_cast
    have : 3 * (N * k : ℝ) * (v / k - ε) = 3 * N * (v - ε * k) := by field_simp
    linarith

/-- The cyclic symmetrization of a tensor power is a restriction of the power of the cyclic
symmetrization. -/
private theorem isRestriction_cycSym_tpow [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ)
    (T : Tensor K X Y Z) : IsRestriction (cycSym (tpow n T)) (tpow n (cycSym T)) := by
  classical
  refine ⟨incl fun (x : (Fin n → X) × (Fin n → Y) × (Fin n → Z)) t => (x.1 t, x.2.1 t, x.2.2 t),
    incl fun (y : (Fin n → Y) × (Fin n → Z) × (Fin n → X)) t => (y.1 t, y.2.1 t, y.2.2 t),
    (incl fun (z : (Fin n → Z) × (Fin n → X) × (Fin n → Y)) t => (z.1 t, z.2.1 t, z.2.2 t))ᵀ, ?_⟩
  rw [restrict_incl]
  funext x y z
  simp only [cycSym, tprod_apply, cycRot_apply, tpow_apply, ← Finset.prod_mul_distrib]

/-- **A bound on a power is `n` times a bound on the tensor**: a bound `v` on
`log₂ V_ρ(T^{⊗ n})`, `n ≥ 1`, gives the bound `v / n` on `log₂ V_ρ(T)`. -/
theorem LeLogValue.of_tpow [Fintype X] [Fintype Y] [Fintype Z] {ρ v : ℝ} {T : Tensor K X Y Z}
    {n : ℕ} (hn : 0 < n) (h : LeLogValue ρ (tpow n T) v) : LeLogValue ρ T (v / n) :=
  h.of_isRestriction_cycSym_tpow hn (isRestriction_cycSym_tpow n T)

/-- The cyclic symmetrization of `cycSym T` is a restriction of `(cycSym T)^{⊗ 3}`: its three
factors are `cycSym T` and its two rotations, and each rotation is `cycSym T` with its factors
permuted. -/
private theorem isRestriction_cycSym_cycSym [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor K X Y Z) : IsRestriction (cycSym (cycSym T)) (tpow 3 (cycSym T)) := by
  classical
  refine ⟨incl fun (x : (X × Y × Z) × (Y × Z × X) × (Z × X × Y)) =>
      ![x.1, (x.2.1.2.2, x.2.1.1, x.2.1.2.1), (x.2.2.2.1, x.2.2.2.2, x.2.2.1)],
    incl fun (y : (Y × Z × X) × (Z × X × Y) × (X × Y × Z)) =>
      ![y.1, (y.2.1.2.2, y.2.1.1, y.2.1.2.1), (y.2.2.2.1, y.2.2.2.2, y.2.2.1)],
    (incl fun (z : (Z × X × Y) × (X × Y × Z) × (Y × Z × X)) =>
      ![z.1, (z.2.1.2.2, z.2.1.1, z.2.1.2.1), (z.2.2.2.1, z.2.2.2.2, z.2.2.1)])ᵀ, ?_⟩
  rw [restrict_incl]
  funext x y z
  simp only [cycSym, tprod_apply, cycRot_apply, tpow_apply, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- **A bound on the cyclic symmetrization is three times a bound on the tensor**: a bound `v` on
`log₂ V_ρ(T ⊗ T^C ⊗ T^{C²})` gives the bound `v / 3` on `log₂ V_ρ(T)`. -/
theorem LeLogValue.of_cycSym [Fintype X] [Fintype Y] [Fintype Z] {ρ v : ℝ} {T : Tensor K X Y Z}
    (h : LeLogValue ρ (cycSym T) v) : LeLogValue ρ T (v / 3) := by
  have := h.of_isRestriction_cycSym_tpow (by norm_num) (isRestriction_cycSym_cycSym T)
  simpa using this

end Cslib.Tensor
