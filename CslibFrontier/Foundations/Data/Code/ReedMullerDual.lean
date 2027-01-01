/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductOrthogonal

/-!
# Duals of Reed–Muller codes over finite fields

Complementing each exponent inside the reduced exponent box pairs the
monomials of degree above the prescribed cutoff with the monomials of the
dual code. The character-free orthogonality argument sums powers over the
field in each variable.

* [R. M. Roth, *Introduction to Coding Theory*, Notes to Chapter 5, pp. 177–178][Roth2006]
-/

public section

namespace Cslib.Code

open Finset MvPolynomial
open Cslib.BitString (orthogonal mem_orthogonal finrank_orthogonal_add_finrank)

universe u

variable {F : Type u} [Field F] [Fintype F]

private theorem sum_eval_eq_zero_of_totalDegree_lt {m : ℕ}
    (p : MvPolynomial (Fin m) F) (hp : p.totalDegree < m * (Fintype.card F - 1)) :
    ∑ x : Fin m → F, eval x p = 0 := by
  classical
  have hMono (s : Fin m →₀ ℕ) (hs : s ∈ p.support) :
      ∑ x : Fin m → F, eval x (monomial s (p.coeff s)) = 0 := by
    have hd := (le_totalDegree hs).trans_lt hp
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin m)), s i < Fintype.card F - 1 := by
      by_contra! h
      have hh := sum_le_sum (fun i hi => h i hi)
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hh
      omega
    simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← mul_sum]
    rw [← Fintype.prod_sum (fun i (a : F) => a ^ s i)]
    rw [prod_eq_zero (mem_univ i) (FiniteField.sum_pow_lt_card_sub_one F _ hi), mul_zero]
  conv_lhs => arg 2; intro x; rw [p.as_sum, map_sum]
  rw [sum_comm]
  exact sum_eq_zero hMono

private theorem reedMuller_le_orthogonal {m d e : ℕ}
    (h : d + e < m * (Fintype.card F - 1)) : reedMuller F m e ≤ orthogonal (reedMuller F m d) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_reedMuller.mp hx
  refine mem_orthogonal.mpr fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := mem_reedMuller.mp hy
  simpa only [map_mul, dotProduct] using sum_eval_eq_zero_of_totalDegree_lt (q * p)
    ((totalDegree_mul q p).trans_lt ((Nat.add_le_add hq hp).trans_lt h))


omit [Fintype F] in
/-- The one-variable Reed–Muller code is the full-field Reed–Solomon evaluation
code, with coordinate `x : Fin 1 → F` corresponding to the locator `x 0`
[Roth2006], Notes to Chapter 5, p. 178. -/
theorem reedMuller_one_eq_reedSolomon (d : ℕ) :
    reedMuller F 1 d = reedSolomon (fun x : Fin 1 → F => x 0) (d + 1) := by
  let e := MvPolynomial.uniqueAlgEquiv F (Fin 1)
  have hEval (p : MvPolynomial (Fin 1) F) (x : Fin 1 → F) :
      (e p).eval (x 0) = eval x p := by
    simpa only [e, Polynomial.eval₂_id, MvPolynomial.eval₂_id,
      show (default : Fin 1) = 0 from Subsingleton.elim _ _] using
      (eval₂_uniqueAlgEquiv (f := p) (φ := RingHom.id F) (a := x))
  have hSum (a : Fin 1 →₀ ℕ) : a.sum (fun _ n => n) = a 0 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
  have hDeg (p : MvPolynomial (Fin 1) F) : (e p).degree < (d + 1 : ℕ) ↔ p.totalDegree ≤ d := by
    rw [Polynomial.degree_lt_iff_coeff_zero, totalDegree, Finset.sup_le_iff]
    constructor
    · intro h a ha
      rw [hSum]
      by_contra! hlt
      have hz := h (a 0) (by omega)
      rw [show (e p).coeff (a 0) = p.coeff a by
        change (MvPolynomial.uniqueAlgEquiv F (Fin 1) p).coeff (a 0) = p.coeff a
        rw [coeff_uniqueAlgEquiv]
        congr 2
        exact (Finsupp.unique_single a).symm] at hz
      exact (mem_support_iff.mp ha) hz
    · intro h n hn
      change (MvPolynomial.uniqueAlgEquiv F (Fin 1) p).coeff n = 0
      rw [coeff_uniqueAlgEquiv]
      by_contra hne
      have hb := h _ (mem_support_iff.mpr hne)
      rw [hSum, show (0 : Fin 1) = default from Subsingleton.elim _ _,
        Finsupp.single_eq_same] at hb
      omega
  ext x
  rw [mem_reedMuller, mem_reedSolomon]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨e p, (hDeg p).mpr hp, funext (hEval p)⟩
  · rintro ⟨p, hp, rfl⟩
    have h := (hDeg (e.symm p)).mp (by rwa [AlgEquiv.apply_symm_apply])
    exact ⟨e.symm p, h, funext fun j => by
      rw [← hEval, AlgEquiv.apply_symm_apply]⟩

private noncomputable def reducedReedMuller (F : Type u) [Field F] [Fintype F] (m d : ℕ) :=
  (restrictDegree (Fin m) F (Fintype.card F - 1) ⊓ restrictTotalDegree (Fin m) F d).map
    (evalₗ F (Fin m))

private theorem reducedReedMuller_le (m d : ℕ) : reducedReedMuller F m d ≤ reedMuller F m d :=
  Submodule.map_mono inf_le_right

private theorem card_bounded_exponents_le_finrank (F : Type u) [Field F] [Fintype F]
    (m d : ℕ) :
    Fintype.card {a : Fin m → Fin (Fintype.card F) // ∑ i, (a i).val ≤ d} ≤
      Module.finrank F (reducedReedMuller F m d) := by
  classical
  let A := {a : Fin m → Fin (Fintype.card F) // ∑ i, (a i).val ≤ d}
  let s (a : A) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (a.val i).val
  have hs (a : A) (i : Fin m) : s a i = (a.val i).val := rfl
  have hinj : Function.Injective s := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun (congrArg DFunLike.coe hab) i)
  let P (a : A) : MvPolynomial (Fin m) F := monomial (s a) 1
  have hP : LinearIndependent F P := by
    have h := (basisMonomials (Fin m) F).linearIndependent.comp s hinj
    rwa [coe_basisMonomials] at h
  have hdeg (a : A) : (P a).totalDegree ≤ d := by
    change (monomial (s a) (1 : F)).totalDegree ≤ d
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa only [hs] using a.property
  let reduced (a : A) : restrictDegree (Fin m) F (Fintype.card F - 1) :=
    ⟨P a, by
      rw [mem_restrictDegree]
      intro v hv i
      have hv' : v = s a := by
        exact mem_singleton.mp (support_monomial_subset hv)
      rw [hv', hs]
      exact Nat.le_pred_of_lt (a.val i).isLt⟩
  let C := reducedReedMuller F m d
  let words (a : A) : C := ⟨fun x => eval x (P a), Submodule.mem_map.mpr
    ⟨P a, ⟨(reduced a).property, (mem_restrictTotalDegree _ _ _).mpr (hdeg a)⟩, rfl⟩⟩
  have hind : LinearIndependent F reduced :=
    hP.of_comp (restrictDegree (Fin m) F (Fintype.card F - 1)).subtype
  let ev := (evalₗ F (Fin m)).comp (restrictDegree (Fin m) F (Fintype.card F - 1)).subtype
  have hker : ev.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    let lift : Fin m ≃ ULift.{u} (Fin m) := Equiv.ulift.symm
    apply rename_injective lift lift.injective
    rw [Submodule.coe_zero, map_zero]
    apply eq_zero_of_eval_eq_zero
    · intro x
      rw [eval_rename]
      exact congrFun hp (x ∘ lift)
    · rw [mem_restrictDegree_iff_sup]
      intro i
      obtain ⟨j, rfl⟩ := lift.surjective i
      rw [← degreeOf_def, degreeOf_rename_of_injective lift.injective, degreeOf_def]
      exact (mem_restrictDegree_iff_sup _ _ _).mp p.property j
  have hword : LinearIndependent F (fun a => C.subtype (words a)) := hind.map' ev hker
  exact (hword.of_comp C.subtype).fintype_card_le_finrank

private theorem card_bounded_exponents_add (F : Type u) [Fintype F] (m d : ℕ)
    (hd : d < m * (Fintype.card F - 1)) :
    Fintype.card {a : Fin m → Fin (Fintype.card F) // ∑ i, (a i).val ≤ d} +
      Fintype.card {a : Fin m → Fin (Fintype.card F) //
        ∑ i, (a i).val ≤ m * (Fintype.card F - 1) - d - 1} = Fintype.card (Fin m → F) := by
  classical
  let q := Fintype.card F
  let e := m * (q - 1) - d - 1
  let A := Fin m → Fin q
  let small (r : ℕ) (a : A) := ∑ i, (a i).val ≤ r
  have hd' : d < m * (q - 1) := hd
  let rev : A ≃ A := Equiv.piCongrRight fun _ => Fin.revPerm
  have hrev (a : A) : ¬ small d a ↔ small e (rev a) := by
    have hSum : (∑ i, (rev a i).val) + ∑ i, (a i).val = m * (q - 1) := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, (q - 1) := sum_congr rfl fun i _ => by
          change (Fin.rev (a i)).val + (a i).val = q - 1
          rw [Fin.val_rev]
          have h := (a i).isLt
          omega
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    dsimp only [small, e]
    omega
  have hCompl := Fintype.card_congr (Equiv.subtypeEquiv rev hrev)
  rw [Fintype.card_subtype_compl] at hCompl
  have hCard : Fintype.card A = Fintype.card (Fin m → F) := by
    dsimp [A]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  have hle := Fintype.card_le_of_injective
    (Subtype.val : {a : A // small d a} → A) Subtype.val_injective
  change Fintype.card {a : A // small d a} + Fintype.card {a : A // small e a} = _
  omega

/-- From degree `m * (q - 1)` on, the bound on the total degree follows from the bounds on the
single degrees. -/
private theorem restrictDegree_le_of_le {m d : ℕ} (hd : m * (Fintype.card F - 1) ≤ d) :
    restrictDegree (Fin m) F (Fintype.card F - 1) ≤ restrictTotalDegree (Fin m) F d := by
  intro p hp
  refine (mem_restrictTotalDegree _ _ _).mpr ?_
  rw [totalDegree]
  refine Finset.sup_le fun a ha => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    _ ≤ ∑ _i : Fin m, (Fintype.card F - 1) :=
      sum_le_sum fun i _ => (mem_restrictDegree _ _ _).mp hp a ha i
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega

/-- For Reed–Muller evaluation one can restrict each variable's degree to
less than the field size, as in [Roth2006], Notes to Chapter 5, pp. 177–178. -/
theorem reedMuller_eq_eval_restrictDegree_inf (m d : ℕ) :
    reedMuller F m d =
      (restrictDegree (Fin m) F (Fintype.card F - 1) ⊓ restrictTotalDegree (Fin m) F d).map
        (evalₗ F (Fin m)) := by
  classical
  change reedMuller F m d = reducedReedMuller F m d
  by_cases hd : d < m * (Fintype.card F - 1)
  · let e := m * (Fintype.card F - 1) - d - 1
    have he : d + e < m * (Fintype.card F - 1) := by dsimp only [e]; omega
    have h₁ := card_bounded_exponents_le_finrank F m d
    have h₂ := (card_bounded_exponents_le_finrank F m e).trans
      ((Submodule.finrank_mono (reducedReedMuller_le m e)).trans
        (Submodule.finrank_mono (reedMuller_le_orthogonal he)))
    have hCard :
        Fintype.card {a : Fin m → Fin (Fintype.card F) // ∑ i, (a i).val ≤ d} +
          Fintype.card {a : Fin m → Fin (Fintype.card F) // ∑ i, (a i).val ≤ e} =
            Fintype.card (Fin m → F) := card_bounded_exponents_add F m d hd
    have hSum := finrank_orthogonal_add_finrank (reedMuller F m d)
    exact (Submodule.eq_of_le_of_finrank_le (reducedReedMuller_le m d) (by omega)).symm
  · refine le_antisymm ?_ (reducedReedMuller_le m d)
    rw [reducedReedMuller, inf_eq_left.mpr (restrictDegree_le_of_le (not_lt.mp hd)),
      map_restrict_dom_evalₗ]
    exact le_top

/-- The q-ary Reed–Muller code of degree `d` has dual the code of degree
`m(q-1)-d-1` when `d < m(q-1)` [Roth2006], Notes to Chapter 5. -/
theorem orthogonal_reedMuller {m d : ℕ} (hd : d < m * (Fintype.card F - 1)) :
    orthogonal (reedMuller F m d) = reedMuller F m (m * (Fintype.card F - 1) - d - 1) := by
  classical
  let e := m * (Fintype.card F - 1) - d - 1
  have he : d + e < m * (Fintype.card F - 1) := by dsimp only [e]; omega
  refine (Submodule.eq_of_le_of_finrank_le (reedMuller_le_orthogonal he) ?_).symm
  have h₁ := (card_bounded_exponents_le_finrank F m d).trans
    (Submodule.finrank_mono (reducedReedMuller_le m d))
  have h₂ := (card_bounded_exponents_le_finrank F m e).trans
    (Submodule.finrank_mono (reducedReedMuller_le m e))
  have hCard :
      Fintype.card {a : Fin m → Fin (Fintype.card F) // ∑ i, (a i).val ≤ d} +
        Fintype.card {a : Fin m → Fin (Fintype.card F) // ∑ i, (a i).val ≤ e} =
          Fintype.card (Fin m → F) := card_bounded_exponents_add F m d hd
  have hSum := finrank_orthogonal_add_finrank (reedMuller F m d)
  omega

/-- From degree `m * (q - 1)` on, the Reed–Muller code is the whole space. -/
theorem reedMuller_eq_top {m d : ℕ} (hd : m * (Fintype.card F - 1) ≤ d) :
    reedMuller F m d = ⊤ := by
  rw [reedMuller_eq_eval_restrictDegree_inf, inf_eq_left.mpr (restrictDegree_le_of_le hd),
    map_restrict_dom_evalₗ]

/-- The dimension of a Reed–Muller code is the number of exponent vectors with entries below the
field size and sum at most `d` ([Roth2006], Problem 2.19(2), pp. 41–42, for the
binary field). -/
theorem finrank_reedMuller (m d : ℕ) :
    Module.finrank F (reedMuller F m d) =
      Fintype.card {a : Fin m → Fin (Fintype.card F) // ∑ i, (a i).val ≤ d} := by
  classical
  have h (d : ℕ) := (card_bounded_exponents_le_finrank F m d).trans
    (Submodule.finrank_mono (reducedReedMuller_le m d))
  refine le_antisymm ?_ (h d)
  by_cases hd : d < m * (Fintype.card F - 1)
  · have h2 := h (m * (Fintype.card F - 1) - d - 1)
    have h3 := card_bounded_exponents_add F m d hd
    have h4 := finrank_orthogonal_add_finrank (reedMuller F m d)
    rw [orthogonal_reedMuller hd] at h4
    omega
  · rw [Fintype.card_of_subtype univ fun a => ?_]
    · simpa using Submodule.finrank_le (reedMuller F m d)
    · simp only [mem_univ, true_iff]
      refine (sum_le_sum fun i _ => Nat.le_pred_of_lt (a i).isLt).trans ?_
      simpa using not_lt.mp hd

end Cslib.Code
