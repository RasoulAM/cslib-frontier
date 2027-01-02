/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Contraction
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.Basic
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Determinant
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.FinCases

/-!
# Logarithmic Kähler Differentials and Multiplicative Change of Variables

This module develops logarithmic Kähler differentials `dlog u = u⁻¹ • du` on the unit group
`Aˣ` of any commutative `R`-algebra `A`, their field-level counterpart `dlogField`, and exterior
wedge products `dlogWedgeUnits` and `dlogWedge`.

We prove the additive homomorphism laws of `dlog`, functoriality along algebra homomorphisms,
wedge scaling `dlogWedge F K f = (∏ i, f i)⁻¹ • wedgeD F K f`, the general integer-matrix
multiplicative change-of-variables determinant identity
`dlogWedge F K (fun j => ∏ i, f i ^ M i j) = (M.det : K) • dlogWedge F K f` (and its `GL_d(ℤ)`
invariance corollary), and the characteristic-zero logarithmic algebraic-independence criterion
`AlgebraicIndependent F f ↔ dlogWedge F K f ≠ 0`.

## Main definitions

* `Cslib.ForMathlib.KaehlerForms.dlog`: the logarithmic differential `u ↦ u⁻¹ • D R A u` on `Aˣ`.
* `Cslib.ForMathlib.KaehlerForms.dlogAddHom`: bundled additive homomorphism
  `Additive Aˣ →+ Ω[A⁄R]`.
* `Cslib.ForMathlib.KaehlerForms.dlogWedgeUnits`: exterior wedge product
  `dlog u₀ ∧ ⋯ ∧ dlog u_{d-1}` for a tuple of units `u : Fin d → Aˣ`.
* `Cslib.ForMathlib.KaehlerForms.dlogField`: field-level logarithmic differential
  `x ↦ x⁻¹ • D F K x` (totalized to `0` at `x = 0`).
* `Cslib.ForMathlib.KaehlerForms.dlogWedge`: field-level logarithmic `d`-form
  `dlogField F K (f 0) ∧ ⋯ ∧ dlogField F K (f (d - 1))`.

## Main results

* `Cslib.ForMathlib.KaehlerForms.dlog_mul`, `dlog_one`, `dlog_inv`, `dlog_div`, `dlog_pow`,
  `dlog_zpow`, `dlog_prod`, `dlog_algebraMap`: group-homomorphism and constant-vanishing laws
  for `dlog`.
* `Cslib.ForMathlib.KaehlerForms.dlogWedgeUnits_eq_smul_wedgeD` and
  `Cslib.ForMathlib.KaehlerForms.dlogWedge_eq_smul_wedgeD`: scaling relation between logarithmic
  wedges and `DiffForm.wedgeD`.
* `Cslib.ForMathlib.KaehlerForms.dlogWedgeUnits_matrix_zpow` and
  `Cslib.ForMathlib.KaehlerForms.dlogWedge_matrix_zpow`: multiplicative change-of-variables
  determinant identity for arbitrary integer matrices `M : Matrix (Fin d) (Fin d) ℤ`.
* `Cslib.ForMathlib.KaehlerForms.dlogWedgeUnits_gl_ne_zero_iff` and
  `Cslib.ForMathlib.KaehlerForms.dlogWedge_gl_ne_zero_iff`: `GL_d(ℤ)` invariance of
  nonvanishing over arbitrary commutative rings and fields.
* `Cslib.ForMathlib.KaehlerForms.algebraicIndependent_iff_dlogWedge_ne_zero`: characteristic-zero
  logarithmic criterion `AlgebraicIndependent F f ↔ dlogWedge F K f ≠ 0`.
* `Cslib.ForMathlib.KaehlerForms.algebraicIndependent_matrix_zpow_iff_of_gl`: unconditional
  invariance of algebraic independence under `GL_d(ℤ)` monomial transformations over any field
  extension (arbitrary characteristic).

## References

* [The Stacks project authors, *The Stacks project*, Section 50.15 (Tag 0FMU)][StacksProject]
* [P. Deligne, *Equations Différentielles à Points Singuliers Réguliers*, LNM 163][Deligne1970]
* [Z. Guo, *Deterministic Depth-4 Polynomial Identity Testing I: Logarithmic Differentials and
  Residues*, ECCC TR26-377 (unrefereed motivating preprint)][Guo2026DepthFourPIT]
* Direct in-repo exterior-power imports by Abdulrahman Diaa:
  `CslibFrontier/Foundations/LinearAlgebra/ExteriorPower/Contraction.lean`
  (`wedgeLeft`, `wedgeLeft_apply_ιMulti`, `wedge_ιMulti`) and
  `CslibFrontier/Foundations/LinearAlgebra/ExteriorPower/Determinant.lean`
  (`ιMulti_linearCombination_eq_det_smul`).
-/

public section

noncomputable section

open scoped BigOperators

namespace Cslib.ForMathlib.KaehlerForms

/-! ### Ring-level logarithmic differentials on units -/

section RingUnits

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The logarithmic Kähler differential `dlog u = u⁻¹ • du` of a unit `u : Aˣ`. -/
def dlog (u : Aˣ) : Ω[A⁄R] :=
  ((u⁻¹ : Aˣ) : A) • KaehlerDifferential.D R A (u : A)

/-- Definitional formula `dlog R A u = u⁻¹ • D R A u`. -/
theorem dlog_eq (u : Aˣ) :
    dlog R A u = ((u⁻¹ : Aˣ) : A) • KaehlerDifferential.D R A (u : A) := by
  rw [dlog]

/-- `dlog R A 1 = 0`. -/
@[simp, scoped grind =]
theorem dlog_one : dlog R A 1 = 0 := by
  simp [dlog]

/-- Multiplicative-to-additive law `dlog (u * v) = dlog u + dlog v`. -/
@[simp, scoped grind =]
theorem dlog_mul (u v : Aˣ) : dlog R A (u * v) = dlog R A u + dlog R A v := by
  simp only [dlog, Units.val_mul, mul_inv, Derivation.leibniz, smul_add, smul_smul]
  have h1 : ((u⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A) * (u : A) = ((v⁻¹ : Aˣ) : A) := by
    rw [mul_right_comm, Units.inv_mul, one_mul]
  have h2 : ((u⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A) * (v : A) = ((u⁻¹ : Aˣ) : A) := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  rw [h1, h2, add_comm]

/-- `dlog` bundled as an additive homomorphism `Additive Aˣ →+ Ω[A⁄R]`. -/
def dlogAddHom : Additive Aˣ →+ Ω[A⁄R] where
  toFun u := dlog R A (Additive.toMul u)
  map_zero' := dlog_one R A
  map_add' u v := dlog_mul R A (Additive.toMul u) (Additive.toMul v)

/-- Evaluation of `dlogAddHom` on `Additive.ofMul u`. -/
@[simp, scoped grind =]
theorem dlogAddHom_ofMul (u : Aˣ) : dlogAddHom R A (Additive.ofMul u) = dlog R A u := by
  rw [dlogAddHom]
  rfl

/-- `dlog (u⁻¹) = -dlog u`. -/
@[simp, scoped grind =]
theorem dlog_inv (u : Aˣ) : dlog R A u⁻¹ = -dlog R A u := by
  rw [← dlogAddHom_ofMul, ← dlogAddHom_ofMul]
  exact map_neg (dlogAddHom R A) (Additive.ofMul u)

/-- `dlog (u / v) = dlog u - dlog v`. -/
@[simp, scoped grind =]
theorem dlog_div (u v : Aˣ) : dlog R A (u / v) = dlog R A u - dlog R A v := by
  rw [div_eq_mul_inv, dlog_mul, dlog_inv, sub_eq_add_neg]

/-- `dlog (u ^ n) = n • dlog u` for every `n : ℕ`. -/
@[simp, scoped grind =]
theorem dlog_pow (u : Aˣ) (n : ℕ) : dlog R A (u ^ n) = n • dlog R A u := by
  rw [← dlogAddHom_ofMul, ← dlogAddHom_ofMul]
  exact map_nsmul (dlogAddHom R A) n (Additive.ofMul u)

/-- `dlog (u ^ k) = k • dlog u` for every `k : ℤ`. -/
@[simp, scoped grind =]
theorem dlog_zpow (u : Aˣ) (k : ℤ) : dlog R A (u ^ k) = k • dlog R A u := by
  rw [← dlogAddHom_ofMul, ← dlogAddHom_ofMul]
  exact map_zsmul (dlogAddHom R A) k (Additive.ofMul u)

/-- `dlog` turns finite products of units into finite sums. -/
@[simp]
theorem dlog_prod {ι : Type*} (s : Finset ι) (f : ι → Aˣ) :
    dlog R A (∏ i ∈ s, f i) = ∑ i ∈ s, dlog R A (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, dlog_mul, ih, Finset.sum_insert ha]

/-- `dlog` vanishes on units lifted from the base ring `R`. -/
@[simp, scoped grind =]
theorem dlog_algebraMap (u : Rˣ) :
    dlog R A (Units.map (algebraMap R A : R →* A) u) = 0 := by
  simp [dlog, Derivation.map_algebraMap]

variable {R A}

/-- Functoriality of `dlog` along any `R`-algebra homomorphism `φ : A →ₐ[R] B`. -/
@[simp, scoped grind =]
theorem kaehlerMapAlgHom_dlog {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (u : Aˣ) :
    kaehlerMapAlgHom φ (dlog R A u) = dlog R B (Units.map φ.toMonoidHom u) := by
  unfold dlog
  rw [map_smulₛₗ, kaehlerMapAlgHom_D]
  rfl

/-- Functoriality of `dlog` along a scalar tower `R → A → B`. -/
@[simp, scoped grind =]
theorem kaehlerMap_dlog {B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] (u : Aˣ) :
    KaehlerDifferential.map R R A B (dlog R A u) =
      dlog R B (Units.map (algebraMap A B : A →* B) u) := by
  rw [← kaehlerMapAlgHom_toAlgHom, kaehlerMapAlgHom_dlog]
  rfl

end RingUnits

/-! ### Logarithmic differential `d`-forms on unit tuples and integer-matrix action -/

section RingWedge

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Exterior wedge product `dlog u₀ ∧ ⋯ ∧ dlog u_{d-1}` of a tuple of units `u : Fin d → Aˣ`. -/
def dlogWedgeUnits {d : ℕ} (u : Fin d → Aˣ) : DiffForm R A d :=
  exteriorPower.ιMulti A d (fun i => dlog R A (u i))

/-- Definitional formula `dlogWedgeUnits R A u = ιMulti A d (fun i => dlog R A (u i))`. -/
theorem dlogWedgeUnits_eq_ιMulti {d : ℕ} (u : Fin d → Aˣ) :
    dlogWedgeUnits R A u = exteriorPower.ιMulti A d (fun i => dlog R A (u i)) := by
  rw [dlogWedgeUnits]

/-- Evaluating `exteriorPower.zeroEquiv` on the empty `dlogWedgeUnits` gives `1`. -/
@[simp, scoped grind =]
theorem zeroEquiv_dlogWedgeUnits (u : Fin 0 → Aˣ) :
    exteriorPower.zeroEquiv A Ω[A⁄R] (dlogWedgeUnits R A u) = 1 :=
  exteriorPower.zeroEquiv_ιMulti _

/-- Evaluating `exteriorPower.oneEquiv` on a `1`-form `dlogWedgeUnits u` gives
`dlog R A (u 0)`. -/
@[simp, scoped grind =]
theorem oneEquiv_dlogWedgeUnits (u : Fin 1 → Aˣ) :
    exteriorPower.oneEquiv A Ω[A⁄R] (dlogWedgeUnits R A u) = dlog R A (u 0) :=
  exteriorPower.oneEquiv_ιMulti _

/-- Left wedging `dlog R A v` onto `dlogWedgeUnits R A u` gives
`dlogWedgeUnits R A (Fin.cons v u)`. -/
@[simp, scoped grind =]
theorem wedgeLeft_dlog_dlogWedgeUnits {d : ℕ} (v : Aˣ) (u : Fin d → Aˣ) :
    Cslib.ForMathlib.ExteriorPower.wedgeLeft A Ω[A⁄R] d (dlog R A v) (dlogWedgeUnits R A u) =
      dlogWedgeUnits R A (Fin.cons v u) := by
  rw [dlogWedgeUnits_eq_ιMulti, dlogWedgeUnits_eq_ιMulti,
    Cslib.ForMathlib.ExteriorPower.wedgeLeft_apply_ιMulti]
  exact congrArg (exteriorPower.ιMulti A (d + 1))
    (funext fun i => Fin.cases rfl (fun _ => rfl) i)

/-- Wedging two unit logarithmic wedges appends their tuples via `Fin.append`. -/
@[scoped grind =]
theorem wedge_dlogWedgeUnits {k l : ℕ} (u : Fin k → Aˣ) (v : Fin l → Aˣ) :
    exteriorPower.wedge A Ω[A⁄R] k l (dlogWedgeUnits R A u) (dlogWedgeUnits R A v) =
      dlogWedgeUnits R A (Fin.append u v) := by
  rw [dlogWedgeUnits_eq_ιMulti, dlogWedgeUnits_eq_ιMulti, dlogWedgeUnits_eq_ιMulti,
    Cslib.ForMathlib.ExteriorPower.wedge_ιMulti]
  exact congrArg (exteriorPower.ιMulti A (k + l))
    (funext fun i => Fin.addCases (fun _ => by simp) (fun _ => by simp) i)

/-- Wedge scaling: `dlogWedgeUnits R A u = (∏ i, (u i)⁻¹) • wedgeD R A (fun i => (u i : A))`. -/
theorem dlogWedgeUnits_eq_smul_wedgeD {d : ℕ} (u : Fin d → Aˣ) :
    dlogWedgeUnits R A u =
      (∏ i : Fin d, ((u i)⁻¹ : Aˣ).val) • DiffForm.wedgeD R A (fun i => (u i : A)) := by
  rw [dlogWedgeUnits, DiffForm.wedgeD_eq_ιMulti]
  simp_rw [dlog_eq]
  exact (exteriorPower.ιMulti A d).map_smul_univ
    (fun i => ((u i)⁻¹ : Aˣ).val) (fun i => KaehlerDifferential.D R A (u i : A))

/-- Permuting a unit tuple multiplies `dlogWedgeUnits` by the permutation sign. -/
theorem dlogWedgeUnits_comp_perm {d : ℕ} (u : Fin d → Aˣ) (σ : Equiv.Perm (Fin d)) :
    dlogWedgeUnits R A (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : A) • dlogWedgeUnits R A u := by
  unfold dlogWedgeUnits
  have h := (exteriorPower.ιMulti A d).map_perm (fun i => dlog R A (u i)) σ
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul A (Equiv.Perm.sign σ : ℤ)] at h
  exact h

/-- **Integer-matrix change-of-variables determinant identity** on units: for any
`M : Matrix (Fin d) (Fin d) ℤ`, replacing `u` by `fun j => ∏ i, u i ^ M i j` scales
`dlogWedgeUnits R A u` by `(M.det : A)`. -/
theorem dlogWedgeUnits_matrix_zpow {d : ℕ} (u : Fin d → Aˣ) (M : Matrix (Fin d) (Fin d) ℤ) :
    dlogWedgeUnits R A (fun j => ∏ i : Fin d, (u i) ^ M i j) =
      (M.det : A) • dlogWedgeUnits R A u := by
  unfold dlogWedgeUnits
  have hfun : (fun j : Fin d => dlog R A (∏ i : Fin d, (u i) ^ M i j)) =
      fun j : Fin d => ∑ i : Fin d, (M.map (Int.castRingHom A)) i j • dlog R A (u i) := by
    ext j
    rw [dlog_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dlog_zpow, Matrix.map_apply, eq_intCast, ← Int.cast_smul_eq_zsmul A (M i j)]
  rw [hfun,
    Cslib.ForMathlib.ExteriorPower.ιMulti_linearCombination_eq_det_smul (fun i => dlog R A (u i))
      (M.map (Int.castRingHom A))]
  have hdet : (M.map (Int.castRingHom A)).det = (M.det : A) := by
    change ((Int.castRingHom A).mapMatrix M).det = _
    rw [← RingHom.map_det]
    rfl
  rw [hdet]

/-- `GL_d(ℤ)` invariance of nonvanishing of `dlogWedgeUnits` over any commutative ring `A`. -/
theorem dlogWedgeUnits_gl_ne_zero_iff {d : ℕ} (u : Fin d → Aˣ)
    (M : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    dlogWedgeUnits R A (fun j => ∏ i : Fin d, (u i) ^ (M : Matrix (Fin d) (Fin d) ℤ) i j) ≠ 0 ↔
      dlogWedgeUnits R A u ≠ 0 := by
  rw [dlogWedgeUnits_matrix_zpow]
  have hunit : IsUnit (((M : Matrix (Fin d) (Fin d) ℤ).det : ℤ) : A) := by
    have hdet : IsUnit (M : Matrix (Fin d) (Fin d) ℤ).det :=
      Units.isUnit (Matrix.GeneralLinearGroup.det M)
    exact hdet.map (Int.castRingHom A)
  constructor
  · intro hne h0
    exact hne (by rw [h0, smul_zero])
  · intro hne h0
    apply hne
    have h1 := congrArg (fun ω => ((hunit.unit⁻¹ : Aˣ) : A) • ω) h0
    rw [smul_smul, smul_zero] at h1
    simpa [hunit.val_inv_mul] using h1

variable {R A}

/-- Functoriality of `dlogWedgeUnits` along any `R`-algebra homomorphism `φ : A →ₐ[R] B`. -/
@[simp, scoped grind =]
theorem map_dlogWedgeUnits {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) {d : ℕ}
    (u : Fin d → Aˣ) :
    DiffForm.map φ d (dlogWedgeUnits R A u) =
      dlogWedgeUnits R B (fun i => Units.map φ.toMonoidHom (u i)) := by
  unfold dlogWedgeUnits
  rw [DiffForm.map_ιMulti]
  congr 1
  ext i
  exact kaehlerMapAlgHom_dlog φ (u i)

/-- Functoriality of `dlogWedgeUnits` along a scalar tower `R → A → B`. -/
@[simp, scoped grind =]
theorem mapLinear_dlogWedgeUnits {B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] {d : ℕ} (u : Fin d → Aˣ) :
    DiffForm.mapLinear R A B d (dlogWedgeUnits R A u) =
      dlogWedgeUnits R B (fun i => Units.map (algebraMap A B : A →* B) (u i)) := by
  rw [DiffForm.mapLinear_eq_map, map_dlogWedgeUnits]
  rfl

end RingWedge

/-! ### Field-level logarithmic differentials and `dlogWedge` -/

section FieldDlog

variable (F K : Type*) [CommRing F] [Field K] [Algebra F K]

/-- Field-level logarithmic differential `x ↦ x⁻¹ • D F K x` (totalized to `0` at `x = 0`). -/
def dlogField (x : K) : Ω[K⁄F] :=
  x⁻¹ • KaehlerDifferential.D F K x

/-- Definitional formula `dlogField F K x = x⁻¹ • D F K x`. -/
theorem dlogField_eq (x : K) : dlogField F K x = x⁻¹ • KaehlerDifferential.D F K x := by
  rw [dlogField]

/-- On a unit `u : Kˣ`, `dlogField` agrees with `dlog`. -/
@[simp, scoped grind =]
theorem dlogField_units (u : Kˣ) : dlogField F K (u : K) = dlog F K u := by
  rw [dlogField, dlog, Units.val_inv_eq_inv_val]

/-- For nonzero `x : K`, `dlogField F K x = dlog F K (Units.mk0 x hx)`. -/
theorem dlogField_eq_dlog_mk0 {x : K} (hx : x ≠ 0) :
    dlogField F K x = dlog F K (Units.mk0 x hx) := by
  rw [← dlogField_units, Units.val_mk0]

/-- `dlogField F K 0 = 0` (junk-value boundary). -/
@[simp, scoped grind =]
theorem dlogField_zero : dlogField F K 0 = 0 := by
  simp [dlogField]

/-- `dlogField F K 1 = 0`. -/
@[simp, scoped grind =]
theorem dlogField_one : dlogField F K 1 = 0 := by
  simp [dlogField]

/-- `dlogField` vanishes on the base ring `F`. -/
@[simp, scoped grind =]
theorem dlogField_algebraMap (c : F) : dlogField F K (algebraMap F K c) = 0 := by
  simp [dlogField, Derivation.map_algebraMap]

/-- Multiplicative-to-additive law for nonzero field elements:
`dlogField (x * y) = dlogField x + dlogField y`. -/
theorem dlogField_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlogField F K (x * y) = dlogField F K x + dlogField F K y := by
  have hmul : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy :=
    Units.ext rfl
  rw [dlogField_eq_dlog_mk0 F K (mul_ne_zero hx hy), hmul, dlog_mul]
  rfl

/-- `dlogField (x⁻¹) = -dlogField x` unconditionally (including at `x = 0`). -/
@[simp, scoped grind =]
theorem dlogField_inv (x : K) : dlogField F K x⁻¹ = -dlogField F K x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hinv : Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ := Units.ext rfl
    rw [dlogField_eq_dlog_mk0 F K (inv_ne_zero hx), hinv, dlog_inv]
    rfl

/-- Quotient rule for nonzero field elements: `dlogField (x / y) = dlogField x - dlogField y`. -/
theorem dlogField_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlogField F K (x / y) = dlogField F K x - dlogField F K y := by
  rw [div_eq_mul_inv, dlogField_mul F K hx (inv_ne_zero hy), dlogField_inv, sub_eq_add_neg]

/-- `dlogField (x ^ n) = n • dlogField x` unconditionally for `n : ℕ`. -/
@[simp, scoped grind =]
theorem dlogField_pow (x : K) (n : ℕ) : dlogField F K (x ^ n) = n • dlogField F K x := by
  by_cases hx : x = 0
  · subst hx
    cases n <;> simp
  · have hpow : Units.mk0 (x ^ n) (pow_ne_zero n hx) = (Units.mk0 x hx) ^ n := Units.ext rfl
    rw [dlogField_eq_dlog_mk0 F K (pow_ne_zero n hx), hpow, dlog_pow]
    rfl

/-- `dlogField (x ^ k) = k • dlogField x` unconditionally for `k : ℤ`. -/
@[simp, scoped grind =]
theorem dlogField_zpow (x : K) (k : ℤ) : dlogField F K (x ^ k) = k • dlogField F K x := by
  by_cases hx : x = 0
  · subst hx
    by_cases hk : k = 0
    · subst hk
      simp
    · simp [zero_zpow k hk]
  · have hzpow : Units.mk0 (x ^ k) (zpow_ne_zero k hx) = (Units.mk0 x hx) ^ k :=
      Units.ext (by simp [Units.val_zpow_eq_zpow_val])
    rw [dlogField_eq_dlog_mk0 F K (zpow_ne_zero k hx), hzpow, dlog_zpow]
    rfl

/-- `dlogField` turns finite products of nonzero elements into finite sums. -/
theorem dlogField_prod {ι : Type*} {s : Finset ι} {f : ι → K} (hf : ∀ i ∈ s, f i ≠ 0) :
    dlogField F K (∏ i ∈ s, f i) = ∑ i ∈ s, dlogField F K (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, dlogField_mul F K ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0,
      Finset.sum_insert ha]

variable {F K}

/-- Functoriality of `dlogField` along any `F`-algebra homomorphism `φ : K →ₐ[F] L`. -/
@[simp, scoped grind =]
theorem kaehlerMapAlgHom_dlogField {L : Type*} [Field L] [Algebra F L] (φ : K →ₐ[F] L) (x : K) :
    kaehlerMapAlgHom φ (dlogField F K x) = dlogField F L (φ x) := by
  unfold dlogField
  rw [map_smulₛₗ, kaehlerMapAlgHom_D, AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass, map_inv₀]

/-- Functoriality of `dlogField` along a scalar tower `F → K → L`. -/
@[simp, scoped grind =]
theorem kaehlerMap_dlogField {L : Type*} [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (x : K) :
    KaehlerDifferential.map F F K L (dlogField F K x) = dlogField F L (algebraMap K L x) := by
  rw [← kaehlerMapAlgHom_toAlgHom, kaehlerMapAlgHom_dlogField]
  rfl

variable (F K)

/-- Exterior logarithmic `d`-form `dlogField F K (f 0) ∧ ⋯ ∧ dlogField F K (f (d - 1))`. -/
def dlogWedge {d : ℕ} (f : Fin d → K) : DiffForm F K d :=
  exteriorPower.ιMulti K d (fun i => dlogField F K (f i))

/-- Definitional formula `dlogWedge F K f = ιMulti K d (fun i => dlogField F K (f i))`. -/
theorem dlogWedge_eq_ιMulti {d : ℕ} (f : Fin d → K) :
    dlogWedge F K f = exteriorPower.ιMulti K d (fun i => dlogField F K (f i)) := by
  rw [dlogWedge]

/-- Wedge scaling: `dlogWedge F K f = (∏ i, f i)⁻¹ • DiffForm.wedgeD F K f` unconditionally
(both sides vanish whenever some `f i = 0`). -/
theorem dlogWedge_eq_smul_wedgeD {d : ℕ} (f : Fin d → K) :
    dlogWedge F K f = (∏ i : Fin d, f i)⁻¹ • DiffForm.wedgeD F K f := by
  rw [dlogWedge, DiffForm.wedgeD_eq_ιMulti]
  simp_rw [dlogField_eq]
  rw [(exteriorPower.ιMulti K d).map_smul_univ
    (fun i => (f i)⁻¹) (fun i => KaehlerDifferential.D F K (f i)), Finset.prod_inv_distrib]

/-- Compatibility between `dlogWedge` and `dlogWedgeUnits`. -/
theorem dlogWedge_units {d : ℕ} (u : Fin d → Kˣ) :
    dlogWedge F K (fun i => (u i : K)) = dlogWedgeUnits F K u := by
  rw [dlogWedge, dlogWedgeUnits]
  simp_rw [dlogField_units]

/-- If some entry `f i = 0`, then `dlogWedge F K f = 0`. -/
theorem dlogWedge_eq_zero_of_exists_zero {d : ℕ} {f : Fin d → K} {i : Fin d} (hi : f i = 0) :
    dlogWedge F K f = 0 := by
  rw [dlogWedge_eq_smul_wedgeD, Finset.prod_eq_zero (Finset.mem_univ i) hi, inv_zero, zero_smul]

/-- Evaluating `exteriorPower.zeroEquiv` on the empty `dlogWedge` gives `1`. -/
@[simp, scoped grind =]
theorem zeroEquiv_dlogWedge (f : Fin 0 → K) :
    exteriorPower.zeroEquiv K Ω[K⁄F] (dlogWedge F K f) = 1 :=
  exteriorPower.zeroEquiv_ιMulti _

/-- Evaluating `exteriorPower.oneEquiv` on a `1`-form `dlogWedge f` gives `dlogField F K (f 0)`. -/
@[simp, scoped grind =]
theorem oneEquiv_dlogWedge (f : Fin 1 → K) :
    exteriorPower.oneEquiv K Ω[K⁄F] (dlogWedge F K f) = dlogField F K (f 0) :=
  exteriorPower.oneEquiv_ιMulti _

/-- Left wedging `dlogField F K x` onto `dlogWedge F K f` gives `dlogWedge F K (Fin.cons x f)`. -/
@[simp, scoped grind =]
theorem wedgeLeft_dlogField_dlogWedge {d : ℕ} (x : K) (f : Fin d → K) :
    Cslib.ForMathlib.ExteriorPower.wedgeLeft K Ω[K⁄F] d (dlogField F K x) (dlogWedge F K f) =
      dlogWedge F K (Fin.cons x f) := by
  unfold dlogWedge
  rw [Cslib.ForMathlib.ExteriorPower.wedgeLeft_apply_ιMulti]
  congr 1
  ext i
  cases i using Fin.cases <;> simp

/-- Wedging two logarithmic wedges appends their tuples via `Fin.append`. -/
@[scoped grind =]
theorem wedge_dlogWedge {k l : ℕ} (f : Fin k → K) (g : Fin l → K) :
    exteriorPower.wedge K Ω[K⁄F] k l (dlogWedge F K f) (dlogWedge F K g) =
      dlogWedge F K (Fin.append f g) := by
  unfold dlogWedge
  rw [Cslib.ForMathlib.ExteriorPower.wedge_ιMulti]
  congr 1
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

/-- Permuting `f` multiplies `dlogWedge F K f` by the permutation sign. -/
theorem dlogWedge_comp_perm {d : ℕ} (f : Fin d → K) (σ : Equiv.Perm (Fin d)) :
    dlogWedge F K (f ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : K) • dlogWedge F K f := by
  unfold dlogWedge
  have h := (exteriorPower.ιMulti K d).map_perm (fun i => dlogField F K (f i)) σ
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K (Equiv.Perm.sign σ : ℤ)] at h
  exact h

variable {F K}

/-- Functoriality of `dlogWedge` along any `F`-algebra homomorphism `φ : K →ₐ[F] L`. -/
@[simp, scoped grind =]
theorem map_dlogWedge {L : Type*} [Field L] [Algebra F L] (φ : K →ₐ[F] L) {d : ℕ}
    (f : Fin d → K) :
    DiffForm.map φ d (dlogWedge F K f) = dlogWedge F L (φ ∘ f) := by
  unfold dlogWedge
  rw [DiffForm.map_ιMulti]
  congr 1
  ext i
  exact kaehlerMapAlgHom_dlogField φ (f i)

/-- Functoriality of `dlogWedge` along a scalar tower `F → K → L`. -/
@[simp, scoped grind =]
theorem mapLinear_dlogWedge {L : Type*} [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {d : ℕ} (f : Fin d → K) :
    DiffForm.mapLinear F K L d (dlogWedge F K f) = dlogWedge F L (algebraMap K L ∘ f) := by
  rw [DiffForm.mapLinear_eq_map, map_dlogWedge]
  rfl

variable (F K)

/-- **Multiplicative change-of-variables determinant identity** over fields: for any
`f : Fin d → K` and integer matrix `M : Matrix (Fin d) (Fin d) ℤ`,
`dlogWedge F K (fun j => ∏ i, f i ^ M i j) = (M.det : K) • dlogWedge F K f`. -/
theorem dlogWedge_matrix_zpow {d : ℕ} (f : Fin d → K) (M : Matrix (Fin d) (Fin d) ℤ) :
    dlogWedge F K (fun j => ∏ i : Fin d, (f i) ^ M i j) =
      (M.det : K) • dlogWedge F K f := by
  by_cases h : ∃ j i, f i = 0 ∧ M i j ≠ 0
  · rcases h with ⟨j, i, hi, hM⟩
    have hj : (∏ k : Fin d, (f k) ^ M k j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ hM])
    rw [dlogWedge_eq_zero_of_exists_zero F K hj, dlogWedge_eq_zero_of_exists_zero F K hi,
      smul_zero]
  · push Not at h
    have hne : ∀ j i, (f i) ^ M i j ≠ 0 := fun j i => by
      by_cases hfi : f i = 0
      · rw [hfi, h j i hfi, zpow_zero]
        exact one_ne_zero
      · exact zpow_ne_zero _ hfi
    rw [dlogWedge_eq_ιMulti, dlogWedge_eq_ιMulti]
    have hfun : (fun j => dlogField F K (∏ i : Fin d, (f i) ^ M i j)) =
        fun j => ∑ i : Fin d, ((Int.castRingHom K).mapMatrix M) i j • dlogField F K (f i) := by
      ext j
      rw [dlogField_prod F K fun i _ => hne j i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dlogField_zpow, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast,
        ← Int.cast_smul_eq_zsmul K (M i j)]
    rw [hfun, Cslib.ForMathlib.ExteriorPower.ιMulti_linearCombination_eq_det_smul,
      ← RingHom.map_det, eq_intCast]

/-- `GL_d(ℤ)` invariance of nonvanishing of `dlogWedge` over any field `K` (arbitrary
characteristic and arbitrary tuple `f : Fin d → K`). -/
theorem dlogWedge_gl_ne_zero_iff {d : ℕ} (f : Fin d → K)
    (M : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    dlogWedge F K (fun j => ∏ i : Fin d, (f i) ^ (M : Matrix (Fin d) (Fin d) ℤ) i j) ≠ 0 ↔
      dlogWedge F K f ≠ 0 := by
  rw [dlogWedge_matrix_zpow]
  have hunit : IsUnit (((M : Matrix (Fin d) (Fin d) ℤ).det : ℤ) : K) :=
    (Units.isUnit (Matrix.GeneralLinearGroup.det M)).map (Int.castRingHom K)
  exact ⟨fun h h0 => h (by rw [h0, smul_zero]), fun h => smul_ne_zero hunit.ne_zero h⟩

end FieldDlog

/-! ### Algebraic independence under `GL_d(ℤ)` monomial transformations -/

section FieldMonomialGL

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private theorem prod_zpow_gl_inv {d : ℕ} (f : Fin d → K) (hf : ∀ i, f i ≠ 0)
    (M : Matrix.GeneralLinearGroup (Fin d) ℤ) (k : Fin d) :
    ∏ j : Fin d, (∏ i : Fin d, (f i) ^ (M : Matrix (Fin d) (Fin d) ℤ) i j) ^
        (↑M⁻¹ : Matrix (Fin d) (Fin d) ℤ) j k = f k := by
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  trans ∏ i : Fin d,
      (f i) ^ ((M : Matrix (Fin d) (Fin d) ℤ) * (↑M⁻¹ : Matrix (Fin d) (Fin d) ℤ)) i k
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (hf i), ih]
  · rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Finset.prod_eq_single k]
    · simp
    · intro i _ hik
      simp [Matrix.one_apply_ne hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk

private theorem algebraicIndependent_matrix_zpow_of_gl {d : ℕ} {f : Fin d → K}
    (hf : AlgebraicIndependent F f) (M : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    AlgebraicIndependent F
      (fun j => ∏ i : Fin d, (f i) ^ (M : Matrix (Fin d) (Fin d) ℤ) i j) := by
  let g : Fin d → K := fun j => ∏ i : Fin d, (f i) ^ (M : Matrix (Fin d) (Fin d) ℤ) i j
  let L : IntermediateField F K := IntermediateField.adjoin F (Set.range g)
  have hf_mem : ∀ k : Fin d, f k ∈ L := fun k => by
    rw [← prod_zpow_gl_inv f hf.ne_zero M k]
    exact prod_mem fun j _ =>
      zpow_mem (IntermediateField.subset_adjoin F (Set.range g) (Set.mem_range_self j)) _
  let f' : Fin d → L := fun i => ⟨f i, hf_mem i⟩
  let g' : Fin d → L := fun j =>
    ⟨g j, IntermediateField.subset_adjoin F (Set.range g) (Set.mem_range_self j)⟩
  have hf' : AlgebraicIndependent F f' := AlgebraicIndependent.of_comp L.val hf
  have hmap : Subalgebra.map L.val (Algebra.adjoin F (Set.range g')) =
      Algebra.adjoin F (Set.range g) := by
    rw [Algebra.map_adjoin, ← Set.range_comp]
    rfl
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range g')) L := ⟨fun x => by
    obtain ⟨r, hr, s, hs, hdiv⟩ := IntermediateField.mem_adjoin_iff_div.mp x.property
    rw [← hmap, Subalgebra.mem_map] at hr hs
    obtain ⟨r', hr', rfl⟩ := hr
    obtain ⟨s', hs', rfl⟩ := hs
    by_cases hs0 : s' = 0
    · have hx0 : x = 0 := Subtype.ext (by simp [hdiv, hs0])
      rw [hx0]
      exact isAlgebraic_zero (R := Algebra.adjoin F (Set.range g')) (A := L)
    · refine ⟨Polynomial.C ⟨s', hs'⟩ * Polynomial.X - Polynomial.C ⟨r', hr'⟩, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun p => p.coeff 1) h0
        simp [Subtype.ext_iff, hs0] at h1
      · simp only [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C,
          Polynomial.aeval_X, Subalgebra.algebraMap_eq]
        apply Subtype.ext
        have hs0' : (s' : K) ≠ 0 := fun h => hs0 (Subtype.ext h)
        change (s' : K) * (x : K) - (r' : K) = 0
        rw [hdiv]
        change (s' : K) * ((r' : K) / (s' : K)) - (r' : K) = 0
        rw [mul_div_cancel₀ _ hs0', sub_self]⟩
  have hg' : IsTranscendenceBasis F g' :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (alg := halg) F g'
      hf'.lift_cardinalMk_le_trdeg
  have hcomp : L.val ∘ g' = g := rfl
  change AlgebraicIndependent F g
  rw [← hcomp]
  exact hg'.1.map' L.val.injective

/-- Over any field extension `K / F` (arbitrary characteristic), unimodular `GL_d(ℤ)` monomial
transformations preserve algebraic independence of arbitrary tuples `f : Fin d → K`. -/
theorem algebraicIndependent_matrix_zpow_iff_of_gl {d : ℕ} (f : Fin d → K)
    (M : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    AlgebraicIndependent F
        (fun j => ∏ i : Fin d, (f i) ^ (M : Matrix (Fin d) (Fin d) ℤ) i j) ↔
      AlgebraicIndependent F f := by
  refine ⟨fun hg => ?_, fun hf => algebraicIndependent_matrix_zpow_of_gl hf M⟩
  have hf0 : ∀ i : Fin d, f i ≠ 0 := by
    intro i hfi
    have hdiag :
        ((M : Matrix (Fin d) (Fin d) ℤ) * (↑M⁻¹ : Matrix (Fin d) (Fin d) ℤ)) i i = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    have hex : ∃ j : Fin d, (M : Matrix (Fin d) (Fin d) ℤ) i j ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Matrix.mul_apply] at hdiag
      simp [hall] at hdiag
    rcases hex with ⟨j, hM⟩
    have hj : (∏ k : Fin d, (f k) ^ (M : Matrix (Fin d) (Fin d) ℤ) k j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hfi, zero_zpow _ hM])
    exact hg.ne_zero j hj
  have hrec : f = fun k => ∏ j : Fin d,
      (∏ i : Fin d, (f i) ^ (M : Matrix (Fin d) (Fin d) ℤ) i j) ^
        (↑M⁻¹ : Matrix (Fin d) (Fin d) ℤ) j k :=
    funext fun k => (prod_zpow_gl_inv f hf0 M k).symm
  rw [hrec]
  exact algebraicIndependent_matrix_zpow_of_gl hg M⁻¹

end FieldMonomialGL

/-! ### Characteristic-zero logarithmic criterion for algebraic independence -/

section FieldDlogCharZero

variable {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]

/-- **Characteristic-zero logarithmic algebraic-independence criterion:** over any field extension
`K / F` with `CharZero F`, a finite tuple `f : Fin d → K` is algebraically independent over `F`
if and only if `dlogWedge F K f ≠ 0`. -/
theorem algebraicIndependent_iff_dlogWedge_ne_zero {d : ℕ} (f : Fin d → K) :
    AlgebraicIndependent F f ↔ dlogWedge F K f ≠ 0 := by
  rw [DiffForm.algebraicIndependent_iff_wedgeD_ne_zero, dlogWedge_eq_smul_wedgeD]
  constructor
  · intro hne
    have hf0 : ∀ i : Fin d, f i ≠ 0 := fun i hi =>
      hne (DiffForm.wedgeD_eq_zero_of_algebraMap F K (r := 0) (by simpa using hi))
    have hprod : (∏ i : Fin d, f i)⁻¹ ≠ 0 :=
      inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hf0 i)
    exact smul_ne_zero hprod hne
  · intro hne h0
    exact hne (by rw [h0, smul_zero])

end FieldDlogCharZero

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

/-- Non-vacuity witness in `ℚ(X₀, X₁)`: `dlog X₀ ∧ dlog X₁ ≠ 0`, unimodular shear
`(X₀, X₀ * X₁)` preserves the logarithmic form, and singular exponent matrix `!![1, 2; 1, 2]`
annihilates it. -/
private example :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let x : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)
    dlogWedge ℚ K ![x, y] ≠ 0 ∧
      dlogWedge ℚ K ![x, x * y] = dlogWedge ℚ K ![x, y] ∧
      dlogWedge ℚ K ![x * y, x ^ 2 * y ^ 2] = 0 := by
  intro K x y
  have hx : x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  have hy : y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 1)
  have hxy_ne : dlogWedge ℚ K ![x, y] ≠ 0 := by
    rw [dlogWedge_eq_smul_wedgeD]
    have hprod : (∏ i : Fin 2, (![x, y] : Fin 2 → K) i)⁻¹ ≠ 0 := by
      simp [Fin.prod_univ_two, hx, hy]
    refine smul_ne_zero hprod ?_
    have hcomp : (![x, y] : Fin 2 → K) =
        algebraMap (MvPolynomial (Fin 2) ℚ) K ∘ ![MvPolynomial.X 0, MvPolynomial.X 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hcomp, DiffForm.wedgeD_fractionRing_ne_zero_iff_exists_jacobian_minor_ne_zero]
    refine ⟨Function.Embedding.refl _, ?_⟩
    have hmat : (Cslib.ForMathlib.MvPolynomial.jacobianMatrix
        (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)).submatrix
        id (Function.Embedding.refl _) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Cslib.ForMathlib.MvPolynomial.jacobianMatrix, MvPolynomial.pderiv_X]
    rw [hmat, Matrix.det_one]
    exact one_ne_zero
  have hshear : dlogWedge ℚ K ![x, x * y] = dlogWedge ℚ K ![x, y] := by
    have hM := dlogWedge_matrix_zpow ℚ K ![x, y] (!![(1 : ℤ), 1; 0, 1])
    have hdet : (!![(1 : ℤ), 1; 0, 1]).det = 1 := by norm_num [Matrix.det_fin_two]
    have harg : (fun j : Fin 2 => ∏ i : Fin 2, (![x, y] : Fin 2 → K) i ^
        (!![(1 : ℤ), 1; 0, 1]) i j) = ![x, x * y] := by
      ext j
      fin_cases j <;> simp [Fin.prod_univ_two]
    rw [harg, hdet, Int.cast_one, one_smul] at hM
    exact hM
  have hsing : dlogWedge ℚ K ![x * y, x ^ 2 * y ^ 2] = 0 := by
    have hM := dlogWedge_matrix_zpow ℚ K ![x, y] (!![(1 : ℤ), 2; 1, 2])
    have hdet : (!![(1 : ℤ), 2; 1, 2]).det = 0 := by norm_num [Matrix.det_fin_two]
    have harg : (fun j : Fin 2 => ∏ i : Fin 2, (![x, y] : Fin 2 → K) i ^
        (!![(1 : ℤ), 2; 1, 2]) i j) = ![x * y, x ^ 2 * y ^ 2] := by
      ext j
      fin_cases j <;> simp [Fin.prod_univ_two]
    rw [harg, hdet, Int.cast_zero, zero_smul] at hM
    exact hM
  exact ⟨hxy_ne, hshear, hsing⟩

/-- Boundary witness: `dlogField_mul` genuinely requires both factors to be nonzero because
`dlogField ℚ (FractionRing (MvPolynomial (Fin 1) ℚ)) (0 * x) = 0 ≠ dlogField 0 + dlogField x`. -/
private example :
    let K := FractionRing (MvPolynomial (Fin 1) ℚ)
    let x : K := algebraMap (MvPolynomial (Fin 1) ℚ) K (MvPolynomial.X 0)
    dlogField ℚ K (0 * x) ≠ dlogField ℚ K 0 + dlogField ℚ K x := by
  intro K x h
  rw [zero_mul, dlogField_zero, zero_add] at h
  have hx0 : dlogWedge ℚ K ![x] = 0 := by
    apply (exteriorPower.oneEquiv K Ω[K⁄ℚ]).injective
    simp [h.symm]
  have hind : AlgebraicIndependent ℚ (![x] : Fin 1 → K) := by
    rw [algebraicIndependent_iff_dlogWedge_ne_zero]
    have hx : x ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
    have hne : DiffForm.wedgeD ℚ K ![x] ≠ 0 := by
      have hcomp : (![x] : Fin 1 → K) =
          algebraMap (MvPolynomial (Fin 1) ℚ) K ∘ ![MvPolynomial.X 0] := by
        ext i
        fin_cases i
        rfl
      rw [hcomp, DiffForm.wedgeD_fractionRing_ne_zero_iff_exists_jacobian_minor_ne_zero]
      exact ⟨Function.Embedding.refl _, by
        simp [Cslib.ForMathlib.MvPolynomial.jacobianMatrix, MvPolynomial.pderiv_X]⟩
    rw [dlogWedge_eq_smul_wedgeD]
    exact smul_ne_zero (by simp [hx]) hne
  exact (algebraicIndependent_iff_dlogWedge_ne_zero ![x]).mp hind hx0

/-- Positive-characteristic witness: `algebraicIndependent_matrix_zpow_iff_of_gl` applies over
any characteristic-`2` field `F` (where `[CharZero F]` does not hold). -/
private example {F : Type*} [Field F] [CharP F 2] :
    let K := FractionRing (MvPolynomial (Fin 2) F)
    let x : K := algebraMap (MvPolynomial (Fin 2) F) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) F) K (MvPolynomial.X 1)
    AlgebraicIndependent F ![x, x * y] := by
  intro K x y
  let M : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
    ⟨!![(1 : ℤ), 1; 0, 1], !![(1 : ℤ), -1; 0, 1], by
      ext i j
      fin_cases i <;> fin_cases j <;> simp, by
      ext i j
      fin_cases i <;> fin_cases j <;> simp⟩
  have harg : (fun j : Fin 2 => ∏ i : Fin 2, (![x, y] : Fin 2 → K) i ^
      (M : Matrix (Fin 2) (Fin 2) ℤ) i j) = ![x, x * y] := by
    ext j
    fin_cases j <;> simp [M, Fin.prod_univ_two]
  rw [← harg, algebraicIndependent_matrix_zpow_iff_of_gl]
  have hcomp : (![x, y] : Fin 2 → K) =
      algebraMap (MvPolynomial (Fin 2) F) K ∘ (MvPolynomial.X : Fin 2 → _) := by
    ext i
    fin_cases i <;> rfl
  rw [hcomp]
  exact (MvPolynomial.algebraicIndependent_X (Fin 2) F).map'
    (f := IsScalarTower.toAlgHom F (MvPolynomial (Fin 2) F) K)
    (IsFractionRing.injective _ _)

end Witnesses

end Cslib.ForMathlib.KaehlerForms
