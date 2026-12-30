/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-!
# Elementary Dickson-form decomposition of the complete quadratic function

Without appealing to Dickson's classification theorem, proves by elementary two-step induction on
`n` that the complete quadratic function `CQ_n : (Fin n → ZMod 2) → ZMod 2`,
`x ↦ ∑ i, ∑ j, if i < j then x i * x j else 0`, can be written in Dickson normal form (6.8) with
rank `k = ⌊n / 2⌋` [O'Donnell, Exercise 6.20][ODonnell2014]:
`CQ_n(x) = ℓ₀(x) + ∑ r : Fin (n / 2), ℓ r x * ℓ' r x`,
where `ℓ₀` is a linear (in particular affine) form and `ℓ_0, ℓ'_0, …, ℓ_{k-1}, ℓ'_{k-1}` are
`2 * ⌊n / 2⌋` linearly independent linear functionals over `𝔽₂`.

The inductive step writes `S(x) = ∑ r : Fin n, x r.succ.succ` and observes over `𝔽₂` (where
`S(x)^2 = S(x)`) that
`CQ_{n + 2}(x) = (x 0 + S(x)) * (x 1 + S(x)) + S(x) + CQ_n(fun r => x r.succ.succ)`.
Evaluating a linear combination at `Fin.cons 1 (Fin.cons 0 0)`, `Fin.cons 0 (Fin.cons 1 0)`, and
`Fin.cons 0 (Fin.cons 0 y)` preserves linear independence directly.

## Main results

* `Cslib.BitString.exists_linearIndependent_dickson_sum_lt_mul`: Exercise 6.20, elementary
  Dickson-form representation of `∑_{i < j} x_i x_j` over `ZMod 2` with rank `n / 2`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.6, Exercise 6.20, p. 166
  (and equation (6.8), p. 165).
-/

assert_not_exists Real

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

private theorem sum_lt_mul_add_two (n : ℕ) (x : Fin (n + 2) → ZMod 2) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), if i < j then x i * x j else 0) =
      (x 0 + ∑ r : Fin n, x r.succ.succ) * (x 1 + ∑ r : Fin n, x r.succ.succ) +
        (∑ r : Fin n, x r.succ.succ) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then x i.succ.succ * x j.succ.succ else 0 := by
  set S : ZMod 2 := ∑ r : Fin n, x r.succ.succ
  have h01 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
  have h0 : (∑ j : Fin (n + 2), if (0 : Fin (n + 2)) < j then x 0 * x j else 0) =
      x 0 * x 1 + x 0 * S := by
    simp only [Fin.sum_univ_succ, lt_irrefl, ↓reduceIte, zero_add, Fin.succ_pos, h01, mul_sum, S]
  have h1 : (∑ j : Fin (n + 2), if (1 : Fin (n + 2)) < j then x 1 * x j else 0) = x 1 * S := by
    simp only [Fin.sum_univ_succ, not_lt_of_ge (Fin.zero_le _), ↓reduceIte, zero_add, h01,
      lt_irrefl, mul_sum, S]
    exact sum_congr rfl fun r _ => ite_eq_left (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos r))
  have htail (i : Fin n) :
      (∑ j : Fin (n + 2), if i.succ.succ < j then x i.succ.succ * x j else 0) =
        ∑ j : Fin n, if i < j then x i.succ.succ * x j.succ.succ else 0 := by
    simp only [Fin.sum_univ_succ, not_lt_of_ge (Fin.zero_le _), ↓reduceIte, zero_add,
      Fin.succ_lt_succ_iff]
  have hS : S * S + S = 0 := (by decide : ∀ a : ZMod 2, a * a + a = 0) S
  rw [Fin.sum_univ_succ, h0, Fin.sum_univ_succ, h01, h1, sum_congr rfl fun i _ => htail i]
  have halg : (x 0 + S) * (x 1 + S) + S = x 0 * x 1 + x 0 * S + x 1 * S + (S * S + S) := by ring
  rw [halg, hS, add_zero]
  ring

/-- **Elementary Dickson-form decomposition of the complete quadratic function**
[O'Donnell, Exercise 6.20][ODonnell2014]: for every `n : ℕ`, the complete quadratic polynomial
`x ↦ ∑_{i < j} x_i x_j` on `Fin n → ZMod 2` equals `ℓ₀ x + ∑ r : Fin (n / 2), ℓ r x * ℓ' r x`
for a linear (hence affine) functional `ℓ₀` and `2 * (n / 2)` linearly independent linear
functionals `ℓ, ℓ'`, proved directly by induction on `n` without appealing to Dickson's theorem. -/
theorem exists_linearIndependent_dickson_sum_lt_mul (n : ℕ) :
    ∃ (ℓ₀ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
      (ℓ ℓ' : Fin (n / 2) → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      LinearIndependent (ZMod 2) (Sum.elim ℓ ℓ') ∧
      ∀ x : Fin n → ZMod 2,
        (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j else 0) =
          ℓ₀ x + ∑ r : Fin (n / 2), ℓ r x * ℓ' r x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have : IsEmpty (Fin (0 / 2) ⊕ Fin (0 / 2)) := inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0))
    exact ⟨0, Fin.elim0, Fin.elim0, linearIndependent_empty_type, fun _ => by simp⟩
  | one =>
    have : IsEmpty (Fin (1 / 2) ⊕ Fin (1 / 2)) := inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0))
    exact ⟨0, Fin.elim0, Fin.elim0, linearIndependent_empty_type, fun _ => by simp⟩
  | more n ih _ =>
    obtain ⟨ℓ₀p, ℓp, ℓ'p, hindp, heqp⟩ := ih
    let tail : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      LinearMap.pi fun r => LinearMap.proj r.succ.succ
    let SMap : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      ∑ r : Fin n, LinearMap.proj r.succ.succ
    let e : Fin ((n + 2) / 2) ≃ Fin (n / 2 + 1) := finCongr (by omega)
    let ℓ : Fin ((n + 2) / 2) → (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun r =>
      Fin.cases (LinearMap.proj 0 + SMap) (fun r' => (ℓp r').comp tail) (e r)
    let ℓ' : Fin ((n + 2) / 2) → (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun r =>
      Fin.cases (LinearMap.proj 1 + SMap) (fun r' => (ℓ'p r').comp tail) (e r)
    refine ⟨ℓ₀p.comp tail + SMap, ℓ, ℓ', ?_, fun x => ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have heval (v : Fin (n + 2) → ZMod 2) :
          g (Sum.inl (e.symm 0)) * (v 0 + SMap v) + g (Sum.inr (e.symm 0)) * (v 1 + SMap v) +
            (∑ r : Fin (n / 2), g (Sum.inl (e.symm r.succ)) * ℓp r (tail v) +
             ∑ r : Fin (n / 2), g (Sum.inr (e.symm r.succ)) * ℓ'p r (tail v)) = 0 := by
        have hv := congrArg (fun φ => φ v) hg
        simp only [LinearMap.zero_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hv
        rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fin.sum_univ_succ,
          ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fin.sum_univ_succ] at hv
        rw [← hv]
        simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          ℓ, ℓ', Equiv.apply_symm_apply, Fin.cases_zero, Fin.cases_succ, LinearMap.proj_apply,
          LinearMap.comp_apply]
        ring
      have htail_cons (a b : ZMod 2) (y : Fin n → ZMod 2) :
          tail (Fin.cons a (Fin.cons b y)) = y :=
        funext fun _ => rfl
      have hpair (a b : ZMod 2) :
          g (Sum.inl (e.symm 0)) * a + g (Sum.inr (e.symm 0)) * b = 0 := by
        have hS : SMap (Fin.cons a (Fin.cons b 0)) = 0 := by simp [SMap]
        simpa [htail_cons, hS] using heval (Fin.cons a (Fin.cons b 0))
      have h0 : g (Sum.inl (e.symm 0)) = 0 := by simpa using hpair 1 0
      have h1 : g (Sum.inr (e.symm 0)) = 0 := by simpa using hpair 0 1
      have hrest : ∀ u : Fin (n / 2) ⊕ Fin (n / 2),
          Sum.elim (fun r => g (Sum.inl (e.symm r.succ)))
            (fun r => g (Sum.inr (e.symm r.succ))) u = 0 := by
        refine (Fintype.linearIndependent_iff.mp hindp) _ (LinearMap.ext fun y => ?_)
        simp only [LinearMap.zero_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        simpa only [h0, h1, htail_cons, zero_mul, zero_add] using heval (Fin.cons 0 (Fin.cons 0 y))
      intro u
      cases u with
      | inl r =>
        rw [← e.symm_apply_apply r]
        exact Fin.cases (motive := fun k => g (Sum.inl (e.symm k)) = 0)
          h0 (fun r' => hrest (Sum.inl r')) (e r)
      | inr r =>
        rw [← e.symm_apply_apply r]
        exact Fin.cases (motive := fun k => g (Sum.inr (e.symm k)) = 0)
          h1 (fun r' => hrest (Sum.inr r')) (e r)
    · rw [sum_lt_mul_add_two, heqp (fun r => x r.succ.succ), LinearMap.add_apply,
        LinearMap.comp_apply,
        ← Fintype.sum_equiv e.symm (fun r => ℓ (e.symm r) x * ℓ' (e.symm r) x)
          (fun r => ℓ r x * ℓ' r x) (fun _ => rfl),
        Fin.sum_univ_succ]
      simp only [ℓ, ℓ', Equiv.apply_symm_apply, Fin.cases_zero, Fin.cases_succ,
        LinearMap.add_apply, LinearMap.proj_apply, LinearMap.comp_apply, SMap,
        LinearMap.sum_apply]
      have ht : tail x = fun r => x r.succ.succ := rfl
      rw [ht]
      ring

end Cslib.BitString
