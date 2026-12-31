/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Contraction
public import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Jacobian
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial

import CslibFrontier.Foundations.Data.MvPolynomial.Derivation
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivConst
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exterior Kähler Differential Forms, Localization, and the Jacobian Bridge

This module builds the exterior algebra of Kähler differential `d`-forms
`DiffForm R A d := ⋀[A]^d Ω[A⁄R]` over arbitrary commutative algebras `A / R`,
together with functorial pushforwards, base-change and localization isomorphisms
[StacksProject, Tag 00RT], the multivariate polynomial basis and exact bridge to
Jacobian minors [StacksProject, Tag 00RX], and the characteristic-zero
transcendence-basis and algebraic-independence characterizations of Kähler
differentials over arbitrary field extensions [StacksProject, Tags 031U, 0320-0322].

## Main definitions

* `Cslib.ForMathlib.KaehlerForms.DiffForm`: the `A`-module `⋀[A]^d Ω[A⁄R]` of Kähler
  differential `d`-forms of an `R`-algebra `A`.
* `Cslib.ForMathlib.KaehlerForms.DiffForm.wedgeD`: pure `d`-form
  `df₀ ∧ ⋯ ∧ df_{d-1}` associated to a tuple `f : Fin d → A`.
* `Cslib.ForMathlib.KaehlerForms.kaehlerMapAlgHom`: semilinear pushforward of Kähler
  `1`-forms along an arbitrary `R`-algebra homomorphism `φ : A →ₐ[R] B`.
* `Cslib.ForMathlib.KaehlerForms.DiffForm.map`: functorial semilinear pushforward of
  `d`-forms along `φ : A →ₐ[R] B`.
* `Cslib.ForMathlib.KaehlerForms.DiffForm.mapBaseChange` and
  `Cslib.ForMathlib.KaehlerForms.DiffForm.mapLinear`: base-change and `A`-linear
  pushforwards along a scalar tower `R → A → B`.
* `Cslib.ForMathlib.KaehlerForms.DiffForm.baseChangeEquivOfFormallyEtale` and
  `Cslib.ForMathlib.KaehlerForms.DiffForm.localizationEquiv`: base-change isomorphism
  `B ⊗[A] DiffForm R A d ≃ₗ[B] DiffForm R B d` for formally étale and localized algebras.
* `Cslib.ForMathlib.KaehlerForms.DiffForm.mvPolynomialBasis` and
  `Cslib.ForMathlib.KaehlerForms.DiffForm.mvPolynomialFractionBasis`: canonical bases
  `dX_{i₁} ∧ ⋯ ∧ dX_{i_d}` for polynomial rings and their total fraction rings.
* `Cslib.ForMathlib.KaehlerForms.kaehlerBasisOfIsTranscendenceBasis` and
  `Cslib.ForMathlib.KaehlerForms.diffFormBasisOfIsTranscendenceBasis`: bases of
  `Ω[K⁄F]` and `DiffForm F K d` induced by a transcendence basis in characteristic zero.

## Main results

* `Cslib.ForMathlib.KaehlerForms.DiffForm.isLocalizedModule_mapLinear`: localization
  compatibility `S⁻¹ Ω^d_{A/R} ≃ Ω^d_{S⁻¹A/R}` [StacksProject, Tag 00RT].
* `Cslib.ForMathlib.KaehlerForms.DiffForm.mapLinear_injective_of_isBaseChange_of_free`:
  injectivity of base-change pushforward for free Kähler modules along injective ring maps.
* `Cslib.ForMathlib.KaehlerForms.DiffForm.mvPolynomialBasis_repr_wedgeD_eq_jacobianMinor`:
  exact identification of the basis coordinates of `wedgeD R (MvPolynomial (Fin n) R) f`
  with the `d × d` minors of `Cslib.ForMathlib.MvPolynomial.jacobianMatrix f`.
* `Cslib.ForMathlib.KaehlerForms.DiffForm.wedgeD_ne_zero_iff_exists_jacobian_minor_ne_zero`
  and `DiffForm.wedgeD_fractionRing_ne_zero_iff_exists_jacobian_minor_ne_zero`:
  nonvanishing of `df₀ ∧ ⋯ ∧ df_{d-1}` is equivalent to existence of a nonzero `d × d`
  Jacobian minor.
* `Cslib.ForMathlib.KaehlerForms.algebraicIndependent_iff_linearIndependent_D`: over any
  characteristic-zero field extension `K / F`, `f : ι → K` is algebraically independent
  over `F` if and only if `fun i => KaehlerDifferential.D F K (f i)` is `K`-linearly
  independent.
* `Cslib.ForMathlib.KaehlerForms.isTranscendenceBasis_iff_linearIndependent_and_span_D`:
  over any characteristic-zero field extension `K / F`, `f : ι → K` is a transcendence
  basis if and only if `fun i => KaehlerDifferential.D F K (f i)` spans and is linearly
  independent in `Ω[K⁄F]`.
* `Cslib.ForMathlib.KaehlerForms.DiffForm.algebraicIndependent_iff_wedgeD_ne_zero`:
  for any characteristic-zero field extension `K / F` and `f : Fin d → K`,
  `AlgebraicIndependent F f ↔ DiffForm.wedgeD F K f ≠ 0`.

## References

* [The Stacks project authors, *The Stacks project*, Tag 00RT (Lemma 10.131.8),
  Tag 00RX (Lemma 10.131.14), Tags 031U and 0320-0322 (Section 10.158)][StacksProject]
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*,
  Corollary 16.17][Eisenbud1995]
* [R. Hartshorne, *Algebraic Geometry*, Proposition II.8.2A and Theorem II.8.6A][Hartshorne1977]
* Direct in-repo exterior-power imports by Abdulrahman Diaa:
  `CslibFrontier/Foundations/LinearAlgebra/ExteriorPower/Contraction.lean`
  (`wedgeLeft`, `wedgeLeft_apply_ιMulti`, `wedge_ιMulti`) and
  `CslibFrontier/Foundations/LinearAlgebra/ExteriorPower/Determinant.lean`
  (`exteriorPowerEquiv`, `linearIndependent_iff_ιMulti_ne_zero`, `semilinearMap_ext`).
* Direct in-repo polynomial partial-derivative imports by Aviv Bar Natan
  (`CslibFrontier/Foundations/Data/MvPolynomial/PDerivConst.lean`,
  `MvPolynomial.eq_C_of_pderiv_eq_zero`) and lean-canny contributors, Erik Demaine
  (`CslibFrontier/Foundations/Data/MvPolynomial/PDerivDegree.lean`,
  `MvPolynomial.totalDegree_pderiv_lt`).
* Direct in-repo derivation and Jacobian imports by Samuel Schlesinger:
  `CslibFrontier/Foundations/Data/MvPolynomial/Derivation.lean` (`derivation_aeval_eq_sum`) and
  `CslibFrontier/Foundations/RingTheory/AlgebraicIndependent/Jacobian.lean` (`jacobianMatrix`).
-/

public section

noncomputable section

open scoped TensorProduct BigOperators

namespace Cslib.ForMathlib.KaehlerForms

/-! ### Differential `d`-forms and wedge products -/

/-- The `A`-module `⋀[A]^d Ω[A⁄R]` of Kähler differential `d`-forms of an `R`-algebra `A`. -/
abbrev DiffForm (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (d : ℕ) : Type _ :=
  ⋀[A]^d Ω[A⁄R]

namespace DiffForm

section Basic

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The pure differential `d`-form `df₀ ∧ ⋯ ∧ df_{d-1}` associated to `f : Fin d → A`. -/
def wedgeD {d : ℕ} (f : Fin d → A) : DiffForm R A d :=
  exteriorPower.ιMulti A d (fun i => KaehlerDifferential.D R A (f i))

/-- Definitional formula `wedgeD R A f = ιMulti A d (fun i => D R A (f i))`. -/
theorem wedgeD_eq_ιMulti {d : ℕ} (f : Fin d → A) :
    wedgeD R A f = exteriorPower.ιMulti A d (fun i => KaehlerDifferential.D R A (f i)) := by
  rw [wedgeD]

/-- Wedging two pure exact forms `wedgeD f` and `wedgeD g` gives `wedgeD (Fin.append f g)`. -/
@[scoped grind =]
theorem wedge_wedgeD {k l : ℕ} (f : Fin k → A) (g : Fin l → A) :
    exteriorPower.wedge A Ω[A⁄R] k l (wedgeD R A f) (wedgeD R A g) =
      wedgeD R A (Fin.append f g) := by
  unfold wedgeD
  rw [Cslib.ForMathlib.ExteriorPower.wedge_ιMulti]
  congr 1
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

/-- Left wedging `df₀` onto `wedgeD f` yields `wedgeD (Fin.cons f₀ f)`. -/
@[simp, scoped grind =]
theorem wedgeLeft_apply_wedgeD {k : ℕ} (a : A) (f : Fin k → A) :
    Cslib.ForMathlib.ExteriorPower.wedgeLeft A Ω[A⁄R] k (KaehlerDifferential.D R A a)
        (wedgeD R A f) =
      wedgeD R A (Fin.cons a f) := by
  unfold wedgeD
  rw [Cslib.ForMathlib.ExteriorPower.wedgeLeft_apply_ιMulti]
  congr 1
  ext i
  cases i using Fin.cases <;> simp

/-- Evaluating `exteriorPower.zeroEquiv` on the empty `wedgeD` gives `1`. -/
@[simp, scoped grind =]
theorem zeroEquiv_wedgeD (f : Fin 0 → A) :
    exteriorPower.zeroEquiv A Ω[A⁄R] (wedgeD R A f) = 1 :=
  exteriorPower.zeroEquiv_ιMulti _

/-- Evaluating `exteriorPower.oneEquiv` on a `1`-form `wedgeD f` gives `D (f 0)`. -/
@[simp, scoped grind =]
theorem oneEquiv_wedgeD (f : Fin 1 → A) :
    exteriorPower.oneEquiv A Ω[A⁄R] (wedgeD R A f) = KaehlerDifferential.D R A (f 0) :=
  exteriorPower.oneEquiv_ιMulti _

/-- Permuting the arguments of `wedgeD` multiplies it by the permutation sign. -/
theorem wedgeD_comp_perm {d : ℕ} (f : Fin d → A) (σ : Equiv.Perm (Fin d)) :
    wedgeD R A (f ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : A) • wedgeD R A f := by
  unfold wedgeD
  have h := (exteriorPower.ιMulti A d).map_perm (fun i => KaehlerDifferential.D R A (f i)) σ
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul A (Equiv.Perm.sign σ : ℤ)] at h
  exact h

/-- If two entries of `f` coincide at distinct indices, then `wedgeD R A f = 0`. -/
theorem wedgeD_eq_zero_of_eq {d : ℕ} {f : Fin d → A} {i j : Fin d}
    (h : f i = f j) (hij : i ≠ j) : wedgeD R A f = 0 :=
  (exteriorPower.ιMulti A d).map_eq_zero_of_eq _ (by rw [h]) hij

/-- If any entry of `f` lies in the image of `algebraMap R A`, then `wedgeD R A f = 0`. -/
theorem wedgeD_eq_zero_of_algebraMap {d : ℕ} {f : Fin d → A} {i : Fin d} {r : R}
    (h : f i = algebraMap R A r) : wedgeD R A f = 0 := by
  unfold wedgeD
  have hi : KaehlerDifferential.D R A (f i) = 0 := by rw [h, Derivation.map_algebraMap]
  exact (exteriorPower.ιMulti A d).map_coord_zero i hi

end Basic

end DiffForm

/-! ### Functorial pushforwards along algebra homomorphisms and scalar towers -/

section Functoriality

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Extensionality for semilinear maps out of `Ω[A⁄R]`: agreement on `D R A a` suffices. -/
theorem kaehler_semilinear_ext {B M : Type*} [Semiring B] [AddCommMonoid M] [Module B M]
    {σ : A →+* B} {f g : Ω[A⁄R] →ₛₗ[σ] M}
    (h : ∀ a : A, f (KaehlerDifferential.D R A a) = g (KaehlerDifferential.D R A a)) :
    f = g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span A (Set.range <| KaehlerDifferential.D R A) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    exact h a
  · rw [map_zero, map_zero]
  · intro u v _ _ hu hv
    rw [map_add, map_add, hu, hv]
  · intro a u _ hu
    rw [map_smulₛₗ, map_smulₛₗ, hu]

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]

/-- Pushforward of Kähler `1`-forms `Ω[A⁄R] →ₛₗ[φ.toRingHom] Ω[B⁄R]` along any `R`-algebra
homomorphism `φ : A →ₐ[R] B`. -/
def kaehlerMapAlgHom (φ : A →ₐ[R] B) : Ω[A⁄R] →ₛₗ[φ.toRingHom] Ω[B⁄R] :=
  letI : Algebra A B := φ.toRingHom.toAlgebra
  haveI : IsScalarTower R A B := .of_algebraMap_eq fun r => (φ.commutes r).symm
  let f : Ω[A⁄R] →ₗ[A] Ω[B⁄R] := KaehlerDifferential.map R R A B
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun a ω => by
      change f (a • ω) = φ a • f ω
      rw [f.map_smul]
      rfl }

/-- `kaehlerMapAlgHom φ` sends `D R A a` to `D R B (φ a)`. -/
@[simp, scoped grind =]
theorem kaehlerMapAlgHom_D (φ : A →ₐ[R] B) (a : A) :
    kaehlerMapAlgHom φ (KaehlerDifferential.D R A a) = KaehlerDifferential.D R B (φ a) := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have _ : IsScalarTower R A B := .of_algebraMap_eq fun r => (φ.commutes r).symm
  exact KaehlerDifferential.map_D R R A B a

/-- `kaehlerMapAlgHom` preserves the identity algebra homomorphism. -/
@[simp, scoped grind =]
theorem kaehlerMapAlgHom_id (ω : Ω[A⁄R]) : kaehlerMapAlgHom (AlgHom.id R A) ω = ω := by
  have h : kaehlerMapAlgHom (AlgHom.id R A) =
      (LinearMap.id : Ω[A⁄R] →ₗ[A] Ω[A⁄R]) :=
    kaehler_semilinear_ext fun a => by
      rw [kaehlerMapAlgHom_D]
      rfl
  exact LinearMap.congr_fun h ω

/-- `kaehlerMapAlgHom` respects composition of algebra homomorphisms. -/
@[simp, scoped grind =]
theorem kaehlerMapAlgHom_comp (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B) (ω : Ω[A⁄R]) :
    kaehlerMapAlgHom (ψ.comp φ) ω = kaehlerMapAlgHom ψ (kaehlerMapAlgHom φ ω) := by
  have h : kaehlerMapAlgHom (ψ.comp φ) = (kaehlerMapAlgHom ψ).comp (kaehlerMapAlgHom φ) :=
    kaehler_semilinear_ext fun a => by
      rw [kaehlerMapAlgHom_D, LinearMap.comp_apply, kaehlerMapAlgHom_D, kaehlerMapAlgHom_D]
      rfl
  exact LinearMap.congr_fun h ω

/-- Along a scalar tower `R → A → B`, `kaehlerMapAlgHom` agrees pointwise with
`KaehlerDifferential.map R R A B`. -/
theorem kaehlerMapAlgHom_toAlgHom [Algebra A B] [IsScalarTower R A B] (ω : Ω[A⁄R]) :
    kaehlerMapAlgHom (IsScalarTower.toAlgHom R A B) ω = KaehlerDifferential.map R R A B ω := by
  let g : Ω[A⁄R] →ₛₗ[(IsScalarTower.toAlgHom R A B).toRingHom] Ω[B⁄R] :=
    { toFun := KaehlerDifferential.map R R A B
      map_add' := (KaehlerDifferential.map R R A B).map_add
      map_smul' := fun a x => by
        rw [(KaehlerDifferential.map R R A B).map_smul]
        exact (algebraMap_smul B a _).symm }
  have heq : kaehlerMapAlgHom (IsScalarTower.toAlgHom R A B) = g :=
    kaehler_semilinear_ext fun a => by
      rw [kaehlerMapAlgHom_D]
      exact (KaehlerDifferential.map_D R R A B a).symm
  exact LinearMap.congr_fun heq ω

/-- An `R`-algebra equivalence `A ≃ₐ[R] B` induces a semilinear equivalence of Kähler
differentials `Ω[A⁄R] ≃ₛₗ[RingHomClass.toRingHom e.toRingEquiv] Ω[B⁄R]`. -/
def kaehlerEquivOfAlgEquiv (e : A ≃ₐ[R] B) :
    Ω[A⁄R] ≃ₛₗ[RingHomClass.toRingHom e.toRingEquiv] Ω[B⁄R] where
  __ := kaehlerMapAlgHom e.toAlgHom
  invFun := kaehlerMapAlgHom e.symm.toAlgHom
  left_inv x := by
    change kaehlerMapAlgHom e.symm.toAlgHom (kaehlerMapAlgHom e.toAlgHom x) = x
    rw [← kaehlerMapAlgHom_comp, AlgEquiv.symm_comp, kaehlerMapAlgHom_id]
  right_inv y := by
    change kaehlerMapAlgHom e.toAlgHom (kaehlerMapAlgHom e.symm.toAlgHom y) = y
    rw [← kaehlerMapAlgHom_comp, AlgEquiv.comp_symm, kaehlerMapAlgHom_id]

/-- Applying `kaehlerEquivOfAlgEquiv e` agrees with `kaehlerMapAlgHom e.toAlgHom`. -/
theorem kaehlerEquivOfAlgEquiv_apply (e : A ≃ₐ[R] B) (ω : Ω[A⁄R]) :
    kaehlerEquivOfAlgEquiv e ω = kaehlerMapAlgHom e.toAlgHom ω := by
  rfl

/-- Applying `(kaehlerEquivOfAlgEquiv e).symm` agrees with `kaehlerMapAlgHom e.symm.toAlgHom`. -/
theorem kaehlerEquivOfAlgEquiv_symm_apply (e : A ≃ₐ[R] B) (ω : Ω[B⁄R]) :
    (kaehlerEquivOfAlgEquiv e).symm ω = kaehlerMapAlgHom e.symm.toAlgHom ω := by
  rfl

/-- Evaluation of `kaehlerEquivOfAlgEquiv e` on `D R A a`. -/
@[simp, scoped grind =]
theorem kaehlerEquivOfAlgEquiv_D (e : A ≃ₐ[R] B) (a : A) :
    kaehlerEquivOfAlgEquiv e (KaehlerDifferential.D R A a) = KaehlerDifferential.D R B (e a) :=
  kaehlerMapAlgHom_D e.toAlgHom a

/-- Evaluation of `(kaehlerEquivOfAlgEquiv e).symm` on `D R B b`. -/
@[simp, scoped grind =]
theorem kaehlerEquivOfAlgEquiv_symm_D (e : A ≃ₐ[R] B) (b : B) :
    (kaehlerEquivOfAlgEquiv e).symm (KaehlerDifferential.D R B b) =
      KaehlerDifferential.D R A (e.symm b) :=
  kaehlerMapAlgHom_D e.symm.toAlgHom b

namespace DiffForm

/-- Auxiliary `A`-alternating map defining `DiffForm.map φ d`. -/
private def mapAlt (φ : A →ₐ[R] B) (d : ℕ) :
    letI : Module A (DiffForm R B d) := Module.compHom (DiffForm R B d) φ.toRingHom
    Ω[A⁄R] [⋀^Fin d]→ₗ[A] DiffForm R B d :=
  letI : Module A (DiffForm R B d) := Module.compHom (DiffForm R B d) φ.toRingHom
  { toFun := fun v => exteriorPower.ιMulti B d (kaehlerMapAlgHom φ ∘ v)
    map_update_add' := fun v i x y => by
      simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
    map_update_smul' := fun v i a x => by
      rw [Function.comp_update, Function.comp_update, map_smulₛₗ]
      exact (exteriorPower.ιMulti B d).map_update_smul
        (kaehlerMapAlgHom φ ∘ v) i (φ a) (kaehlerMapAlgHom φ x)
    map_eq_zero_of_eq' := fun v i j hv hij =>
      (exteriorPower.ιMulti B d).map_eq_zero_of_eq _ (by simp [hv]) hij }

/-- Functorial semilinear pushforward `DiffForm R A d →ₛₗ[φ.toRingHom] DiffForm R B d` induced by
an `R`-algebra homomorphism `φ : A →ₐ[R] B`. -/
def map (φ : A →ₐ[R] B) (d : ℕ) : DiffForm R A d →ₛₗ[φ.toRingHom] DiffForm R B d :=
  letI : Module A (DiffForm R B d) := Module.compHom (DiffForm R B d) φ.toRingHom
  let f : DiffForm R A d →ₗ[A] DiffForm R B d :=
    exteriorPower.alternatingMapLinearEquiv (mapAlt φ d)
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun a ω => f.map_smul a ω }

/-- `DiffForm.map φ d` acts entrywise on pure `ιMulti` forms. -/
@[simp, scoped grind =]
theorem map_ιMulti (φ : A →ₐ[R] B) (d : ℕ) (v : Fin d → Ω[A⁄R]) :
    map φ d (exteriorPower.ιMulti A d v) =
      exteriorPower.ιMulti B d (fun i => kaehlerMapAlgHom φ (v i)) := by
  let _ : Module A (DiffForm R B d) := Module.compHom (DiffForm R B d) φ.toRingHom
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (mapAlt φ d) v

/-- `DiffForm.map φ d` sends `wedgeD R A f` to `wedgeD R B (φ ∘ f)`. -/
@[simp, scoped grind =]
theorem map_wedgeD (φ : A →ₐ[R] B) {d : ℕ} (f : Fin d → A) :
    map φ d (wedgeD R A f) = wedgeD R B (φ ∘ f) := by
  unfold wedgeD
  rw [map_ιMulti]
  simp only [kaehlerMapAlgHom_D, Function.comp_apply]

/-- `DiffForm.map` preserves the identity algebra homomorphism. -/
@[simp, scoped grind =]
theorem map_id (d : ℕ) (ω : DiffForm R A d) : map (AlgHom.id R A) d ω = ω := by
  have h : map (AlgHom.id R A) d = (LinearMap.id : DiffForm R A d →ₗ[A] DiffForm R A d) :=
    Cslib.ForMathlib.ExteriorPower.semilinearMap_ext fun v => by
      rw [map_ιMulti]
      change exteriorPower.ιMulti A d (fun i => kaehlerMapAlgHom (AlgHom.id R A) (v i)) =
        exteriorPower.ιMulti A d v
      congr 1
      ext i
      exact kaehlerMapAlgHom_id (v i)
  exact LinearMap.congr_fun h ω

/-- `DiffForm.map` respects composition of algebra homomorphisms. -/
@[simp, scoped grind =]
theorem map_comp (ψ : B →ₐ[R] C) (φ : A →ₐ[R] B) (d : ℕ) (ω : DiffForm R A d) :
    map (ψ.comp φ) d ω = map ψ d (map φ d ω) := by
  have h : map (ψ.comp φ) d = (map ψ d).comp (map φ d) :=
    Cslib.ForMathlib.ExteriorPower.semilinearMap_ext fun v => by
      rw [map_ιMulti, LinearMap.comp_apply, map_ιMulti, map_ιMulti]
      congr 1
      ext i
      exact kaehlerMapAlgHom_comp ψ φ (v i)
  exact LinearMap.congr_fun h ω

/-- `DiffForm.map` preserves exterior wedge products. -/
@[scoped grind =]
theorem map_wedge (φ : A →ₐ[R] B) (k l : ℕ) (α : DiffForm R A k) (β : DiffForm R A l) :
    map φ (k + l) (exteriorPower.wedge A Ω[A⁄R] k l α β) =
      exteriorPower.wedge B Ω[B⁄R] k l (map φ k α) (map φ l β) := by
  let L₁ : DiffForm R A k →ₛₗ[φ.toRingHom] DiffForm R A l →ₛₗ[φ.toRingHom] DiffForm R B (k + l) :=
    { toFun := fun x => (map φ (k + l)).comp (exteriorPower.wedge A Ω[A⁄R] k l x)
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun a x => LinearMap.ext fun y => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, map_smulₛₗ,
          RingHom.id_apply] }
  let L₂ : DiffForm R A k →ₛₗ[φ.toRingHom] DiffForm R A l →ₛₗ[φ.toRingHom] DiffForm R B (k + l) :=
    { toFun := fun x => (exteriorPower.wedge B Ω[B⁄R] k l (map φ k x)).comp (map φ l)
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun a x => LinearMap.ext fun y => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, map_smulₛₗ,
          RingHom.id_apply] }
  have h : L₁ = L₂ :=
    Cslib.ForMathlib.ExteriorPower.semilinearMap_ext fun u =>
      Cslib.ForMathlib.ExteriorPower.semilinearMap_ext fun v => by
        simp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
          Cslib.ForMathlib.ExteriorPower.wedge_ιMulti, map_ιMulti]
        congr 1
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp
  exact LinearMap.congr_fun (LinearMap.congr_fun h α) β

/-- `DiffForm.map` preserves left exterior multiplication by a `1`-form. -/
@[simp, scoped grind =]
theorem map_wedgeLeft (φ : A →ₐ[R] B) (k : ℕ) (ω : Ω[A⁄R]) (η : DiffForm R A k) :
    map φ (k + 1) (Cslib.ForMathlib.ExteriorPower.wedgeLeft A Ω[A⁄R] k ω η) =
      Cslib.ForMathlib.ExteriorPower.wedgeLeft B Ω[B⁄R] k (kaehlerMapAlgHom φ ω) (map φ k η) := by
  let L₁ : DiffForm R A k →ₛₗ[φ.toRingHom] DiffForm R B (k + 1) :=
    (map φ (k + 1)).comp (Cslib.ForMathlib.ExteriorPower.wedgeLeft A Ω[A⁄R] k ω)
  let L₂ : DiffForm R A k →ₛₗ[φ.toRingHom] DiffForm R B (k + 1) :=
    (Cslib.ForMathlib.ExteriorPower.wedgeLeft B Ω[B⁄R] k (kaehlerMapAlgHom φ ω)).comp (map φ k)
  have h : L₁ = L₂ := Cslib.ForMathlib.ExteriorPower.semilinearMap_ext fun v => by
    simp only [L₁, L₂, LinearMap.coe_comp, Function.comp_apply,
      Cslib.ForMathlib.ExteriorPower.wedgeLeft_apply_ιMulti, map_ιMulti]
    congr 1
    ext i
    cases i using Fin.cases <;> simp
  exact LinearMap.congr_fun h η

/-- An `R`-algebra equivalence `A ≃ₐ[R] B` induces a semilinear equivalence
`DiffForm R A d ≃ₛₗ[RingHomClass.toRingHom e.toRingEquiv] DiffForm R B d`. -/
def equivOfAlgEquiv (e : A ≃ₐ[R] B) (d : ℕ) :
    DiffForm R A d ≃ₛₗ[RingHomClass.toRingHom e.toRingEquiv] DiffForm R B d where
  __ := map e.toAlgHom d
  invFun := map e.symm.toAlgHom d
  left_inv ω := by
    change map e.symm.toAlgHom d (map e.toAlgHom d ω) = ω
    rw [← map_comp, AlgEquiv.symm_comp, map_id]
  right_inv ω := by
    change map e.toAlgHom d (map e.symm.toAlgHom d ω) = ω
    rw [← map_comp, AlgEquiv.comp_symm, map_id]

/-- Applying `equivOfAlgEquiv e d` agrees with `map e.toAlgHom d`. -/
theorem equivOfAlgEquiv_apply (e : A ≃ₐ[R] B) (d : ℕ) (ω : DiffForm R A d) :
    equivOfAlgEquiv e d ω = map e.toAlgHom d ω := by
  rfl

/-- Applying `(equivOfAlgEquiv e d).symm` agrees with `map e.symm.toAlgHom d`. -/
theorem equivOfAlgEquiv_symm_apply (e : A ≃ₐ[R] B) (d : ℕ) (ω : DiffForm R B d) :
    (equivOfAlgEquiv e d).symm ω = map e.symm.toAlgHom d ω := by
  rfl

/-- Evaluation of `equivOfAlgEquiv e d` on a pure `ιMulti` form. -/
@[simp, scoped grind =]
theorem equivOfAlgEquiv_ιMulti (e : A ≃ₐ[R] B) (d : ℕ) (v : Fin d → Ω[A⁄R]) :
    equivOfAlgEquiv e d (exteriorPower.ιMulti A d v) =
      exteriorPower.ιMulti B d (fun i => kaehlerEquivOfAlgEquiv e (v i)) :=
  map_ιMulti e.toAlgHom d v

/-- Evaluation of `equivOfAlgEquiv e d` on `wedgeD R A f`. -/
@[simp, scoped grind =]
theorem equivOfAlgEquiv_wedgeD (e : A ≃ₐ[R] B) {d : ℕ} (f : Fin d → A) :
    equivOfAlgEquiv e d (wedgeD R A f) = wedgeD R B (e ∘ f) :=
  map_wedgeD e.toAlgHom f

/-- Evaluation of `(equivOfAlgEquiv e d).symm` on `wedgeD R B g`. -/
@[simp, scoped grind =]
theorem equivOfAlgEquiv_symm_wedgeD (e : A ≃ₐ[R] B) {d : ℕ} (g : Fin d → B) :
    (equivOfAlgEquiv e d).symm (wedgeD R B g) = wedgeD R A (e.symm ∘ g) :=
  map_wedgeD e.symm.toAlgHom g

section ScalarTower

variable (R A B) [Algebra A B] [IsScalarTower R A B]

/-- Base-change pushforward `B ⊗[A] DiffForm R A d →ₗ[B] DiffForm R B d` along a scalar tower
`R → A → B`. -/
def mapBaseChange (d : ℕ) : B ⊗[A] DiffForm R A d →ₗ[B] DiffForm R B d :=
  (exteriorPower.map d (KaehlerDifferential.mapBaseChange R A B)).comp
    (exteriorPower.baseChangeEquiv A Ω[A⁄R] B d).toLinearMap

/-- Evaluation of `mapBaseChange R A B d` on a pure tensor `b ⊗ₜ ιMulti A d v`. -/
theorem mapBaseChange_tmul_ιMulti (d : ℕ) (b : B) (v : Fin d → Ω[A⁄R]) :
    mapBaseChange R A B d (b ⊗ₜ[A] exteriorPower.ιMulti A d v) =
      b • exteriorPower.ιMulti B d (fun i => KaehlerDifferential.map R R A B (v i)) := by
  unfold mapBaseChange
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    exteriorPower.baseChangeEquiv_tmul_ιMulti, map_smul, exteriorPower.map_apply_ιMulti]
  congr 2
  ext i
  simp [Function.comp_apply, KaehlerDifferential.mapBaseChange_tmul]

/-- Evaluation of `mapBaseChange R A B d` on `b ⊗ₜ wedgeD R A f`. -/
theorem mapBaseChange_tmul_wedgeD {d : ℕ} (b : B) (f : Fin d → A) :
    mapBaseChange R A B d (b ⊗ₜ[A] wedgeD R A f) =
      b • wedgeD R B (algebraMap A B ∘ f) := by
  unfold wedgeD
  rw [mapBaseChange_tmul_ιMulti]
  simp only [KaehlerDifferential.map_D, Function.comp_apply]

/-- The canonical `A`-linear pushforward `DiffForm R A d →ₗ[A] DiffForm R B d` along a scalar
tower `R → A → B`. -/
def mapLinear (d : ℕ) : DiffForm R A d →ₗ[A] DiffForm R B d :=
  ((mapBaseChange R A B d).restrictScalars A).comp
    (TensorProduct.mk A B (DiffForm R A d) 1)

/-- Evaluation of `mapBaseChange R A B d` on any pure tensor `b ⊗ₜ ω`. -/
@[simp, scoped grind =]
theorem mapBaseChange_tmul (d : ℕ) (b : B) (ω : DiffForm R A d) :
    mapBaseChange R A B d (b ⊗ₜ[A] ω) = b • mapLinear R A B d ω := by
  change mapBaseChange R A B d (b ⊗ₜ[A] ω) = b • mapBaseChange R A B d (1 ⊗ₜ[A] ω)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- `mapLinear R A B d` acts entrywise on pure `ιMulti` forms. -/
@[simp, scoped grind =]
theorem mapLinear_ιMulti (d : ℕ) (v : Fin d → Ω[A⁄R]) :
    mapLinear R A B d (exteriorPower.ιMulti A d v) =
      exteriorPower.ιMulti B d (fun i => KaehlerDifferential.map R R A B (v i)) := by
  unfold mapLinear
  simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
    TensorProduct.mk_apply, mapBaseChange_tmul_ιMulti, one_smul]

/-- `mapLinear R A B d` sends `wedgeD R A f` to `wedgeD R B (algebraMap A B ∘ f)`. -/
@[simp, scoped grind =]
theorem mapLinear_wedgeD {d : ℕ} (f : Fin d → A) :
    mapLinear R A B d (wedgeD R A f) = wedgeD R B (algebraMap A B ∘ f) := by
  unfold wedgeD
  rw [mapLinear_ιMulti]
  simp only [KaehlerDifferential.map_D, Function.comp_apply]

/-- Pointwise agreement between `mapLinear R A B d` and
`DiffForm.map (IsScalarTower.toAlgHom R A B) d`. -/
theorem mapLinear_eq_map (d : ℕ) (ω : DiffForm R A d) :
    mapLinear R A B d ω = map (IsScalarTower.toAlgHom R A B) d ω := by
  let g : DiffForm R A d →ₛₗ[(IsScalarTower.toAlgHom R A B).toRingHom] DiffForm R B d :=
    { toFun := mapLinear R A B d
      map_add' := (mapLinear R A B d).map_add
      map_smul' := fun a x => by
        rw [(mapLinear R A B d).map_smul]
        exact (algebraMap_smul B a _).symm }
  have h : g = map (IsScalarTower.toAlgHom R A B) d :=
    Cslib.ForMathlib.ExteriorPower.semilinearMap_ext fun v => by
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, mapLinear_ιMulti, map_ιMulti,
        kaehlerMapAlgHom_toAlgHom]
  exact LinearMap.congr_fun h ω

/-- `mapLinear` preserves exterior wedge products. -/
@[scoped grind =]
theorem mapLinear_wedge (k l : ℕ) (α : DiffForm R A k) (β : DiffForm R A l) :
    mapLinear R A B (k + l) (exteriorPower.wedge A Ω[A⁄R] k l α β) =
      exteriorPower.wedge B Ω[B⁄R] k l (mapLinear R A B k α) (mapLinear R A B l β) := by
  simp only [mapLinear_eq_map, map_wedge]

/-- `mapLinear` preserves left exterior multiplication by a `1`-form. -/
@[simp, scoped grind =]
theorem mapLinear_wedgeLeft (k : ℕ) (ω : Ω[A⁄R]) (η : DiffForm R A k) :
    mapLinear R A B (k + 1) (Cslib.ForMathlib.ExteriorPower.wedgeLeft A Ω[A⁄R] k ω η) =
      Cslib.ForMathlib.ExteriorPower.wedgeLeft B Ω[B⁄R] k
        (KaehlerDifferential.map R R A B ω) (mapLinear R A B k η) := by
  simp only [mapLinear_eq_map, map_wedgeLeft, kaehlerMapAlgHom_toAlgHom]

end ScalarTower

end DiffForm

end Functoriality

/-! ### Formally étale base change and localization isomorphism (Stacks Project Tag 00RT) -/

namespace DiffForm

section EtaleAndLocalization

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- For a formally étale `A`-algebra `B`, the canonical base-change map
`B ⊗[A] DiffForm R A d ≃ₗ[B] DiffForm R B d` is a `B`-linear isomorphism. -/
def baseChangeEquivOfFormallyEtale [Algebra.FormallyEtale A B] (d : ℕ) :
    B ⊗[A] DiffForm R A d ≃ₗ[B] DiffForm R B d :=
  (exteriorPower.baseChangeEquiv A Ω[A⁄R] B d).trans
    (Cslib.ForMathlib.ExteriorPower.exteriorPowerEquiv B d
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B))

/-- Coercing `baseChangeEquivOfFormallyEtale` to a linear map recovers `mapBaseChange`. -/
theorem baseChangeEquivOfFormallyEtale_toLinearMap [Algebra.FormallyEtale A B] (d : ℕ) :
    (baseChangeEquivOfFormallyEtale R A B d).toLinearMap = mapBaseChange R A B d := by
  unfold baseChangeEquivOfFormallyEtale mapBaseChange
  rw [LinearEquiv.coe_trans,
    Cslib.ForMathlib.ExteriorPower.exteriorPowerEquiv_toLinearMap]
  rfl

/-- Evaluation of `baseChangeEquivOfFormallyEtale` on `b ⊗ₜ ιMulti A d v`. -/
@[simp, scoped grind =]
theorem baseChangeEquivOfFormallyEtale_tmul_ιMulti [Algebra.FormallyEtale A B] (d : ℕ) (b : B)
    (v : Fin d → Ω[A⁄R]) :
    baseChangeEquivOfFormallyEtale R A B d (b ⊗ₜ[A] exteriorPower.ιMulti A d v) =
      b • exteriorPower.ιMulti B d (fun i => KaehlerDifferential.map R R A B (v i)) := by
  rw [← LinearEquiv.coe_toLinearMap, baseChangeEquivOfFormallyEtale_toLinearMap,
    mapBaseChange_tmul_ιMulti]

/-- Evaluation of `baseChangeEquivOfFormallyEtale` on `b ⊗ₜ wedgeD R A f`. -/
@[simp, scoped grind =]
theorem baseChangeEquivOfFormallyEtale_tmul_wedgeD [Algebra.FormallyEtale A B] {d : ℕ} (b : B)
    (f : Fin d → A) :
    baseChangeEquivOfFormallyEtale R A B d (b ⊗ₜ[A] wedgeD R A f) =
      b • wedgeD R B (algebraMap A B ∘ f) := by
  rw [← LinearEquiv.coe_toLinearMap, baseChangeEquivOfFormallyEtale_toLinearMap,
    mapBaseChange_tmul_wedgeD]

/-- For a formally étale `A`-algebra `B`, `DiffForm.mapLinear R A B d` satisfies
`IsBaseChange B`. -/
theorem isBaseChange_of_formallyEtale [Algebra.FormallyEtale A B] (d : ℕ) :
    IsBaseChange B (mapLinear R A B d) := by
  change Function.Bijective _
  convert (baseChangeEquivOfFormallyEtale R A B d).bijective using 1
  change _ = ((baseChangeEquivOfFormallyEtale R A B d).toLinearMap.restrictScalars A :
    B ⊗[A] DiffForm R A d → _)
  congr 1
  apply TensorProduct.ext'
  intro b ω
  simp only [TensorProduct.lift.tmul, LinearMap.coe_restrictScalars, LinearMap.flip_apply,
    Algebra.linearMap_apply, baseChangeEquivOfFormallyEtale_toLinearMap, mapBaseChange_tmul]
  rfl

/-- **Localization isomorphism for exterior Kähler forms** [StacksProject, Tag 00RT]:
if `B` is the localization of `A` at a submonoid `S`, then
`B ⊗[A] DiffForm R A d ≃ₗ[B] DiffForm R B d`. -/
def localizationEquiv (S : Submonoid A) [IsLocalization S B] (d : ℕ) :
    B ⊗[A] DiffForm R A d ≃ₗ[B] DiffForm R B d :=
  haveI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  baseChangeEquivOfFormallyEtale R A B d

/-- Coercing `localizationEquiv` to a linear map recovers `mapBaseChange`. -/
theorem localizationEquiv_toLinearMap (S : Submonoid A) [IsLocalization S B] (d : ℕ) :
    (localizationEquiv R A B S d).toLinearMap = mapBaseChange R A B d := by
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  exact baseChangeEquivOfFormallyEtale_toLinearMap R A B d

/-- Evaluation of `localizationEquiv` on `b ⊗ₜ wedgeD R A f`. -/
@[simp, scoped grind =]
theorem localizationEquiv_tmul_wedgeD (S : Submonoid A) [IsLocalization S B] {d : ℕ} (b : B)
    (f : Fin d → A) :
    localizationEquiv R A B S d (b ⊗ₜ[A] wedgeD R A f) =
      b • wedgeD R B (algebraMap A B ∘ f) := by
  rw [← LinearEquiv.coe_toLinearMap, localizationEquiv_toLinearMap R A B S d,
    mapBaseChange_tmul_wedgeD]

/-- `DiffForm.mapLinear R A B d` exhibits `DiffForm R B d` as the localization of `DiffForm R A d`
at `S` [StacksProject, Tag 00RT]. -/
theorem isLocalizedModule_mapLinear (S : Submonoid A) [IsLocalization S B] (d : ℕ) :
    IsLocalizedModule S (mapLinear R A B d) :=
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  (isLocalizedModule_iff_isBaseChange S B _).mpr (isBaseChange_of_formallyEtale R A B d)

/-- If `DiffForm R A d` is free over `A` (in particular whenever `Ω[A⁄R]` is free over `A`),
`algebraMap A B` is injective, and `mapLinear R A B d` satisfies `IsBaseChange B`, then
`mapLinear R A B d : DiffForm R A d →ₗ[A] DiffForm R B d` is injective. -/
theorem mapLinear_injective_of_isBaseChange_of_free (d : ℕ) [Module.Free A (DiffForm R A d)]
    (hbc : IsBaseChange B (mapLinear R A B d)) (hinj : Function.Injective (algebraMap A B)) :
    Function.Injective (mapLinear R A B d) := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis A (DiffForm R A d)
  intro x y hxy
  apply b.repr.injective
  ext i
  apply hinj
  rw [← hbc.basis_repr_comp_apply b x i, ← hbc.basis_repr_comp_apply b y i, hxy]

/-- If `DiffForm R A d` is free over `A` (in particular whenever `Ω[A⁄R]` is free over `A`) and
`B` is a localization of `A` at `S` with injective `algebraMap A B` (for instance,
`B = FractionRing A`), then `mapLinear R A B d` is injective. -/
theorem mapLinear_injective_of_isLocalization_of_free (S : Submonoid A) [IsLocalization S B]
    (d : ℕ) [Module.Free A (DiffForm R A d)] (hinj : Function.Injective (algebraMap A B)) :
    Function.Injective (mapLinear R A B d) :=
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  mapLinear_injective_of_isBaseChange_of_free R A B d (isBaseChange_of_formallyEtale R A B d) hinj

end EtaleAndLocalization

/-! ### Polynomial differential-form basis and exact Jacobian-minor bridge (Tag 00RX) -/

section PolynomialAndJacobian

variable (R : Type*) [CommRing R]

/-- The canonical basis `{ dX_{i₁} ∧ ⋯ ∧ dX_{i_d} }` of `DiffForm R (MvPolynomial σ R) d`
indexed by `d`-element subsets of a linearly ordered variable set `σ` [StacksProject, Tag 00RX]. -/
def mvPolynomialBasis (σ : Type*) [LinearOrder σ] (d : ℕ) :
    Module.Basis (Set.powersetCard σ d) (MvPolynomial σ R) (DiffForm R (MvPolynomial σ R) d) :=
  (KaehlerDifferential.mvPolynomialBasis R σ).exteriorPower d

/-- The `s`-th element of `mvPolynomialBasis R σ d` is the ordered wedge product of `dX_i` for
`i ∈ s`. -/
@[simp, scoped grind =]
theorem mvPolynomialBasis_apply (σ : Type*) [LinearOrder σ] (d : ℕ)
    (s : Set.powersetCard σ d) :
    mvPolynomialBasis R σ d s =
      wedgeD R (MvPolynomial σ R)
        (fun i : Fin d => MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  unfold mvPolynomialBasis wedgeD
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1
  ext i
  exact KaehlerDifferential.mvPolynomialBasis_apply R σ _

/-- The `s`-th coordinate of `wedgeD R (MvPolynomial σ R) f` in `mvPolynomialBasis R σ d` is the
`d × d` determinant of partial derivatives `(∂f_i / ∂X_{s_j})`. -/
@[simp, scoped grind =]
theorem mvPolynomialBasis_repr_wedgeD {σ : Type*} [LinearOrder σ] {d : ℕ}
    (f : Fin d → MvPolynomial σ R) (s : Set.powersetCard σ d) :
    (mvPolynomialBasis R σ d).repr (wedgeD R (MvPolynomial σ R) f) s =
      (Matrix.of fun i j : Fin d =>
        MvPolynomial.pderiv (Set.powersetCard.ofFinEmbEquiv.symm s j) (f i)).det := by
  unfold mvPolynomialBasis wedgeD
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1
  ext i j
  simp [Module.Basis.coord_apply]

/-- Exact Jacobian-minor bridge: for `f : Fin d → MvPolynomial (Fin n) R`, the `s`-th basis
coordinate of `wedgeD R (MvPolynomial (Fin n) R) f` equals the `d × d` minor of
`Cslib.ForMathlib.MvPolynomial.jacobianMatrix f` on the columns indexed by `s`. -/
theorem mvPolynomialBasis_repr_wedgeD_eq_jacobianMinor {d n : ℕ}
    (f : Fin d → MvPolynomial (Fin n) R) (s : Set.powersetCard (Fin n) d) :
    (mvPolynomialBasis R (Fin n) d).repr (wedgeD R (MvPolynomial (Fin n) R) f) s =
      ((Cslib.ForMathlib.MvPolynomial.jacobianMatrix f).submatrix id
        (Set.powersetCard.ofFinEmbEquiv.symm s)).det := by
  rw [mvPolynomialBasis_repr_wedgeD]
  rfl

/-- Over any commutative ring `R`, `df₀ ∧ ⋯ ∧ df_{d-1} ≠ 0` in
`DiffForm R (MvPolynomial (Fin n) R) d` if and only if
`Cslib.ForMathlib.MvPolynomial.jacobianMatrix f` has a nonzero `d × d` minor. -/
theorem wedgeD_ne_zero_iff_exists_jacobian_minor_ne_zero {d n : ℕ}
    (f : Fin d → MvPolynomial (Fin n) R) :
    wedgeD R (MvPolynomial (Fin n) R) f ≠ 0 ↔
      ∃ ι : Fin d ↪ Fin n,
        ((Cslib.ForMathlib.MvPolynomial.jacobianMatrix f).submatrix id ι).det ≠ 0 := by
  constructor
  · intro hne
    have hrepr : (mvPolynomialBasis R (Fin n) d).repr (wedgeD R (MvPolynomial (Fin n) R) f) ≠ 0 :=
      fun h0 => hne ((mvPolynomialBasis R (Fin n) d).repr.injective (by simpa using h0))
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hrepr
    rw [mvPolynomialBasis_repr_wedgeD_eq_jacobianMinor] at hs
    exact ⟨(Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding, hs⟩
  · rintro ⟨ι, hdet⟩ h0
    let img : Finset (Fin n) := Finset.univ.image ι
    have hcard : img.card = d := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_fin]
    let s : Set.powersetCard (Fin n) d := ⟨img, hcard⟩
    let emb : Fin d ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
    have hmem (i : Fin d) : emb i ∈ img := Finset.orderEmbOfFin_mem img hcard i
    let σ_fun : Fin d → Fin d := fun i =>
      (Finset.mem_image.mp (hmem i)).choose
    have hσ_eq (i : Fin d) : ι (σ_fun i) = emb i :=
      (Finset.mem_image.mp (hmem i)).choose_spec.2
    have hσ_inj : Function.Injective σ_fun := fun a b hab =>
      emb.injective (by rw [← hσ_eq a, ← hσ_eq b, hab])
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
    have hsub :
        (Cslib.ForMathlib.MvPolynomial.jacobianMatrix f).submatrix id emb =
          ((Cslib.ForMathlib.MvPolynomial.jacobianMatrix f).submatrix id ι).submatrix id σ := by
      ext i j
      simp [Matrix.submatrix_apply, σ, hσ_eq]
    have hcoord : (mvPolynomialBasis R (Fin n) d).repr (wedgeD R (MvPolynomial (Fin n) R) f) s =
        0 := by rw [h0, map_zero, zero_apply]
    rw [mvPolynomialBasis_repr_wedgeD_eq_jacobianMinor, hsub, Matrix.det_permute'] at hcoord
    have hunit : IsUnit (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) R)) :=
      (Units.isUnit (Equiv.Perm.sign σ)).map (Int.castRingHom (MvPolynomial (Fin n) R))
    exact hdet (hunit.mul_right_eq_zero.mp hcoord)

/-- The canonical basis `{ dX_{i₁} ∧ ⋯ ∧ dX_{i_d} }` of
`DiffForm R (FractionRing (MvPolynomial σ R)) d` over the total fraction ring of `MvPolynomial σ R`
for any commutative ring `R` [StacksProject, Tags 00RT, 00RX]. -/
def mvPolynomialFractionBasis (σ : Type*) [LinearOrder σ] (d : ℕ) :
    Module.Basis (Set.powersetCard σ d) (FractionRing (MvPolynomial σ R))
      (DiffForm R (FractionRing (MvPolynomial σ R)) d) :=
  ((mvPolynomialBasis R σ d).baseChange (FractionRing (MvPolynomial σ R))).map
    (localizationEquiv R (MvPolynomial σ R) (FractionRing (MvPolynomial σ R))
      (nonZeroDivisors (MvPolynomial σ R)) d)

/-- Evaluation of `mvPolynomialFractionBasis` on a `d`-subset `s`. -/
@[simp, scoped grind =]
theorem mvPolynomialFractionBasis_apply (σ : Type*) [LinearOrder σ] (d : ℕ)
    (s : Set.powersetCard σ d) :
    mvPolynomialFractionBasis R σ d s =
      wedgeD R (FractionRing (MvPolynomial σ R))
        (fun i : Fin d =>
          algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R))
            (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s i))) := by
  unfold mvPolynomialFractionBasis
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
    localizationEquiv_tmul_wedgeD, one_smul]
  rfl

/-- The `s`-th coordinate of `wedgeD` of polynomials lifted to `FractionRing (MvPolynomial σ R)`
in `mvPolynomialFractionBasis R σ d` is the `d × d` determinant of partial derivatives lifted to
the total fraction ring. -/
@[simp, scoped grind =]
theorem mvPolynomialFractionBasis_repr_wedgeD {σ : Type*} [LinearOrder σ] {d : ℕ}
    (f : Fin d → MvPolynomial σ R) (s : Set.powersetCard σ d) :
    (mvPolynomialFractionBasis R σ d).repr
        (wedgeD R (FractionRing (MvPolynomial σ R))
          (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) ∘ f)) s =
      algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R))
        ((Matrix.of fun i j : Fin d =>
          MvPolynomial.pderiv (Set.powersetCard.ofFinEmbEquiv.symm s j) (f i)).det) := by
  have hpre :
      (localizationEquiv R (MvPolynomial σ R) (FractionRing (MvPolynomial σ R))
        (nonZeroDivisors (MvPolynomial σ R)) d).symm
        (wedgeD R (FractionRing (MvPolynomial σ R))
          (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) ∘ f)) =
      (1 : FractionRing (MvPolynomial σ R)) ⊗ₜ[MvPolynomial σ R]
        wedgeD R (MvPolynomial σ R) f := by
    rw [LinearEquiv.symm_apply_eq, localizationEquiv_tmul_wedgeD, one_smul]
  unfold mvPolynomialFractionBasis
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply, hpre, Module.Basis.baseChange_repr_tmul,
    ← Algebra.algebraMap_eq_smul_one, mvPolynomialBasis_repr_wedgeD]

/-- Exact Jacobian-minor coordinates of `wedgeD` inside `FractionRing (MvPolynomial (Fin n) R)`. -/
theorem mvPolynomialFractionBasis_repr_wedgeD_eq_jacobianMinor {d n : ℕ}
    (f : Fin d → MvPolynomial (Fin n) R) (s : Set.powersetCard (Fin n) d) :
    (mvPolynomialFractionBasis R (Fin n) d).repr
        (wedgeD R (FractionRing (MvPolynomial (Fin n) R))
          (algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R)) ∘ f)) s =
      algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R))
        (((Cslib.ForMathlib.MvPolynomial.jacobianMatrix f).submatrix id
          (Set.powersetCard.ofFinEmbEquiv.symm s)).det) := by
  rw [mvPolynomialFractionBasis_repr_wedgeD]
  rfl

/-- Over any commutative ring `R`, `df₀ ∧ ⋯ ∧ df_{d-1} ≠ 0` in
`DiffForm R (FractionRing (MvPolynomial (Fin n) R)) d` if and only if
`Cslib.ForMathlib.MvPolynomial.jacobianMatrix f` has a nonzero `d × d` minor. -/
theorem wedgeD_fractionRing_ne_zero_iff_exists_jacobian_minor_ne_zero {d n : ℕ}
    (f : Fin d → MvPolynomial (Fin n) R) :
    wedgeD R (FractionRing (MvPolynomial (Fin n) R))
        (algebraMap (MvPolynomial (Fin n) R) (FractionRing (MvPolynomial (Fin n) R)) ∘ f) ≠ 0 ↔
      ∃ ι : Fin d ↪ Fin n,
        ((Cslib.ForMathlib.MvPolynomial.jacobianMatrix f).submatrix id ι).det ≠ 0 := by
  have hinj : Function.Injective (mapLinear R (MvPolynomial (Fin n) R)
      (FractionRing (MvPolynomial (Fin n) R)) d) :=
    mapLinear_injective_of_isLocalization_of_free R (MvPolynomial (Fin n) R)
      (FractionRing (MvPolynomial (Fin n) R)) (nonZeroDivisors (MvPolynomial (Fin n) R)) d
      (IsFractionRing.injective _ _)
  rw [← mapLinear_wedgeD, ne_eq, map_eq_zero_iff _ hinj, ← ne_eq,
    wedgeD_ne_zero_iff_exists_jacobian_minor_ne_zero]

end PolynomialAndJacobian

end DiffForm

/-! ### Characteristic-zero field extensions: transcendence bases and `wedgeD` -/

section FieldExtensions

variable {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]

omit [CharZero F] in
/-- Transport an `A`-basis of `Ω[A⁄F]` along an `F`-algebra equivalence `e : A ≃ₐ[F] B` to a
`B`-basis of `Ω[B⁄F]`. -/
private def mapKaehlerBasisOfAlgEquiv {A B ι : Type*} [CommRing A] [CommRing B] [Algebra F A]
    [Algebra F B] (e : A ≃ₐ[F] B) (b : Module.Basis ι A Ω[A⁄F]) : Module.Basis ι B Ω[B⁄F] :=
  let eqv := kaehlerEquivOfAlgEquiv e
  Module.Basis.ofRepr
    { toFun := fun ω => (b.repr (eqv.symm ω)).mapRange e (map_zero e)
      invFun := fun c => eqv (b.repr.symm (c.mapRange e.symm (map_zero e.symm)))
      map_add' := fun x y => by
        ext i
        rw [Finsupp.mapRange_apply, add_apply, Finsupp.mapRange_apply,
          Finsupp.mapRange_apply, map_add, map_add, add_apply, map_add]
      map_smul' := fun r x => by
        ext i
        have hsmul : eqv.symm (r • x) = e.symm r • eqv.symm x := by
          simpa using eqv.symm.map_smulₛₗ r x
        rw [Finsupp.mapRange_apply, RingHom.id_apply, smul_apply, Finsupp.mapRange_apply,
          smul_eq_mul, hsmul, map_smul, smul_apply, smul_eq_mul, map_mul,
          AlgEquiv.apply_symm_apply]
      left_inv := fun ω => by
        have h : ((b.repr (eqv.symm ω)).mapRange e (map_zero e)).mapRange e.symm
            (map_zero e.symm) = b.repr (eqv.symm ω) := by
          ext i
          simp
        change eqv (b.repr.symm _) = ω
        rw [h, b.repr.symm_apply_apply, eqv.apply_symm_apply]
      right_inv := fun c => by
        ext i
        change e ((b.repr (eqv.symm (eqv (b.repr.symm (c.mapRange e.symm (map_zero e.symm)))))) i) =
          c i
        rw [eqv.symm_apply_apply, b.repr.apply_symm_apply, Finsupp.mapRange_apply,
          AlgEquiv.apply_symm_apply] }

omit [CharZero F] in
private theorem mapKaehlerBasisOfAlgEquiv_apply {A B ι : Type*} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (e : A ≃ₐ[F] B) (b : Module.Basis ι A Ω[A⁄F]) (i : ι) :
    mapKaehlerBasisOfAlgEquiv e b i = kaehlerEquivOfAlgEquiv e (b i) := by
  classical
  unfold mapKaehlerBasisOfAlgEquiv
  change kaehlerEquivOfAlgEquiv e
      (b.repr.symm ((Finsupp.single i (1 : B)).mapRange e.symm (map_zero e.symm))) = _
  simp [Finsupp.mapRange_single]

/-- Over a characteristic-zero field `F`, any transcendence basis `b : ι → K` of an arbitrary
field extension `K / F` induces a `K`-basis `{ db_i }` of `Ω[K⁄F]` [StacksProject, Tags 00RT,
00RX, 0320-0322], generalizing the classical finitely generated statement in [Eisenbud1995,
Corollary 16.17; Hartshorne1977, Theorem II.8.6A]. -/
def kaehlerBasisOfIsTranscendenceBasis {ι : Type*} {b : ι → K} (hb : IsTranscendenceBasis F b) :
    Module.Basis ι K Ω[K⁄F] :=
  let P := MvPolynomial ι F
  let E := FractionRing P
  let L : IntermediateField F K := IntermediateField.adjoin F (Set.range b)
  let e : E ≃ₐ[F] L := AlgebraicIndependent.aevalEquivField hb.1
  haveI : Algebra.FormallyEtale P E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  haveI : Algebra.IsAlgebraic L K := hb.isAlgebraic_field
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  haveI : Algebra.IsSeparable L K := inferInstance
  haveI : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let bE : Module.Basis ι E Ω[E⁄F] :=
    ((KaehlerDifferential.mvPolynomialBasis F ι).baseChange E).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F P E)
  let bL : Module.Basis ι L Ω[L⁄F] := mapKaehlerBasisOfAlgEquiv e bE
  (bL.baseChange K).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F L K)

/-- The `i`-th element of `kaehlerBasisOfIsTranscendenceBasis hb` is
`KaehlerDifferential.D F K (b i)`. -/
@[simp, scoped grind =]
theorem kaehlerBasisOfIsTranscendenceBasis_apply {ι : Type*} {b : ι → K}
    (hb : IsTranscendenceBasis F b) (i : ι) :
    kaehlerBasisOfIsTranscendenceBasis hb i = KaehlerDifferential.D F K (b i) := by
  unfold kaehlerBasisOfIsTranscendenceBasis
  dsimp only
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, mapKaehlerBasisOfAlgEquiv_apply,
    Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D,
    kaehlerEquivOfAlgEquiv_D, KaehlerDifferential.map_D]
  have hval : (AlgebraicIndependent.aevalEquivField hb.1 (algebraMap (MvPolynomial ι F)
      (FractionRing (MvPolynomial ι F)) (MvPolynomial.X i)) : K) = b i := by
    simp [MvPolynomial.aeval_X]
  exact congrArg (KaehlerDifferential.D F K) hval

/-- Over a characteristic-zero field `F`, any linearly ordered transcendence basis `b : ι → K` of
`K / F` induces a `K`-basis `{ db_{i₁} ∧ ⋯ ∧ db_{i_d} }` of `DiffForm F K d`. -/
def diffFormBasisOfIsTranscendenceBasis {ι : Type*} [LinearOrder ι] {b : ι → K}
    (hb : IsTranscendenceBasis F b) (d : ℕ) :
    Module.Basis (Set.powersetCard ι d) K (DiffForm F K d) :=
  (kaehlerBasisOfIsTranscendenceBasis hb).exteriorPower d

/-- Evaluation of `diffFormBasisOfIsTranscendenceBasis hb d` on a `d`-subset `s`. -/
@[simp, scoped grind =]
theorem diffFormBasisOfIsTranscendenceBasis_apply {ι : Type*} [LinearOrder ι] {b : ι → K}
    (hb : IsTranscendenceBasis F b) (d : ℕ) (s : Set.powersetCard ι d) :
    diffFormBasisOfIsTranscendenceBasis hb d s =
      DiffForm.wedgeD F K (fun i : Fin d => b (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  unfold diffFormBasisOfIsTranscendenceBasis DiffForm.wedgeD
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1
  ext i
  exact kaehlerBasisOfIsTranscendenceBasis_apply hb _

/-- Over a characteristic-zero field `F`, a family `f : ι → K` in an arbitrary field extension
`K / F` is algebraically independent over `F` if and only if its differentials
`fun i => KaehlerDifferential.D F K (f i)` are `K`-linearly independent in `Ω[K⁄F]`. -/
theorem algebraicIndependent_iff_linearIndependent_D {ι : Type*} (f : ι → K) :
    AlgebraicIndependent F f ↔ LinearIndependent K (fun i => KaehlerDifferential.D F K (f i)) := by
  classical
  constructor
  · intro hf
    obtain ⟨t, hft, htb⟩ := exists_isTranscendenceBasis_superset (R := F) (s := Set.range f)
      ((algebraicIndependent_subtype_range hf.injective).mpr hf)
    let b := kaehlerBasisOfIsTranscendenceBasis htb
    let g : ι → t := fun i => ⟨f i, hft ⟨i, rfl⟩⟩
    have hg_inj : Function.Injective g := fun a b hab =>
      hf.injective (congrArg Subtype.val hab)
    have hcomp : (fun i => KaehlerDifferential.D F K (f i)) = b ∘ g := by
      ext i
      exact (kaehlerBasisOfIsTranscendenceBasis_apply htb (g i)).symm
    rw [hcomp]
    exact b.linearIndependent.comp g hg_inj
  · intro hli
    by_contra hnot
    have hex : ∃ n : ℕ, ∃ g : MvPolynomial ι F,
        g ≠ 0 ∧ MvPolynomial.aeval f g = 0 ∧ g.totalDegree = n := by
      rw [algebraicIndependent_iff] at hnot
      push Not at hnot
      obtain ⟨g, hga, hg0⟩ := hnot
      exact ⟨g.totalDegree, g, hg0, hga, rfl⟩
    let d₀ := Nat.find hex
    obtain ⟨g, hg0, hga, hgdeg⟩ := Nat.find_spec hex
    have hmin : ∀ g' : MvPolynomial ι F, g' ≠ 0 → MvPolynomial.aeval f g' = 0 →
        d₀ ≤ g'.totalDegree :=
      fun g' hg'0 hg'a => Nat.find_min' hex ⟨g', hg'0, hg'a, rfl⟩
    have hD0 : ∑ i ∈ g.vars, MvPolynomial.aeval f (MvPolynomial.pderiv i g) •
        KaehlerDifferential.D F K (f i) = 0 := by
      rw [← Cslib.ForMathlib.MvPolynomial.derivation_aeval_eq_sum
        (KaehlerDifferential.D F K) f g.vars g Finset.Subset.rfl, hga, map_zero]
    have hp_all : ∀ i : ι, MvPolynomial.pderiv i g = 0 := by
      intro i
      by_cases hi : i ∈ g.vars
      · have hzero : MvPolynomial.aeval f (MvPolynomial.pderiv i g) = 0 :=
          linearIndependent_iff'.mp hli g.vars
            (fun j => MvPolynomial.aeval f (MvPolynomial.pderiv j g)) hD0 i hi
        by_contra hpne
        have hlt := MvPolynomial.totalDegree_pderiv_lt hpne
        have hle := hmin (MvPolynomial.pderiv i g) hpne hzero
        omega
      · exact MvPolynomial.pderiv_eq_zero_of_notMem_vars hi
    have hgC : g = MvPolynomial.C (MvPolynomial.constantCoeff g) :=
      MvPolynomial.eq_C_of_pderiv_eq_zero hp_all
    rw [hgC, MvPolynomial.aeval_C] at hga
    have hc0 : MvPolynomial.constantCoeff g = 0 :=
      (algebraMap F K).injective (by simpa using hga)
    exact hg0 (by rw [hgC, hc0, map_zero])

/-- Over a characteristic-zero field `F`, a family `f : ι → K` in an arbitrary field extension
`K / F` is a transcendence basis of `K / F` if and only if
`fun i => KaehlerDifferential.D F K (f i)` is a `K`-basis (linearly independent and spanning) of
`Ω[K⁄F]`, generalizing the classical finitely generated statement in [Eisenbud1995, Corollary
16.17; Hartshorne1977, Theorem II.8.6A]. -/
theorem isTranscendenceBasis_iff_linearIndependent_and_span_D {ι : Type*} (f : ι → K) :
    IsTranscendenceBasis F f ↔
      LinearIndependent K (fun i => KaehlerDifferential.D F K (f i)) ∧
        Submodule.span K (Set.range fun i => KaehlerDifferential.D F K (f i)) = ⊤ := by
  constructor
  · intro hb
    let B := kaehlerBasisOfIsTranscendenceBasis hb
    have hfun : (fun i => KaehlerDifferential.D F K (f i)) = B :=
      funext fun i => (kaehlerBasisOfIsTranscendenceBasis_apply hb i).symm
    rw [hfun]
    exact ⟨B.linearIndependent, B.span_eq⟩
  · rintro ⟨hli, hspan⟩
    have hf : AlgebraicIndependent F f := (algebraicIndependent_iff_linearIndependent_D f).mpr hli
    rw [hf.isTranscendenceBasis_iff_isAlgebraic]
    refine ⟨fun x => ?_⟩
    by_contra htr
    have hopt : AlgebraicIndependent F (Option.elim' x f) := by
      have h1 := (hf.option_iff_transcendental x).mpr htr
      have heq : Option.elim' x f = fun o : Option ι => o.elim x f := by
        funext o
        cases o <;> rfl
      rwa [heq]
    have hli_opt : LinearIndependent K (fun o : Option ι =>
        KaehlerDifferential.D F K (Option.elim' x f o)) :=
      (algebraicIndependent_iff_linearIndependent_D _).mp hopt
    have hnotmem : KaehlerDifferential.D F K x ∉
        Submodule.span K (Set.range fun i => KaehlerDifferential.D F K (f i)) := by
      have hmem := linearIndependent_iff_notMem_span.mp hli_opt none
      have hrange : (fun o : Option ι => KaehlerDifferential.D F K (Option.elim' x f o)) ''
          (Set.univ \ {none} : Set (Option ι)) =
            Set.range fun i => KaehlerDifferential.D F K (f i) := by
        ext ω
        simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
          Set.mem_range]
        constructor
        · rintro ⟨o, ho, rfl⟩
          cases o with
          | none => exact absurd rfl ho
          | some i => exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨some i, Option.some_ne_none i, rfl⟩
      simpa [hrange] using hmem
    exact hnotmem (hspan ▸ Submodule.mem_top)

/-- **Characteristic-zero differential criterion for algebraic independence:** over any field
extension `K / F` with `CharZero F`, a finite tuple `f : Fin d → K` is algebraically independent
over `F` if and only if `DiffForm.wedgeD F K f ≠ 0`. -/
theorem DiffForm.algebraicIndependent_iff_wedgeD_ne_zero {d : ℕ} (f : Fin d → K) :
    AlgebraicIndependent F f ↔ DiffForm.wedgeD F K f ≠ 0 :=
  (algebraicIndependent_iff_linearIndependent_D f).trans
    (Cslib.ForMathlib.ExteriorPower.linearIndependent_iff_ιMulti_ne_zero
      (fun i => KaehlerDifferential.D F K (f i)))

/-- Over a characteristic-zero field `F`, polynomials `f : Fin d → MvPolynomial σ F` in an
arbitrary variable type `σ` are algebraically independent over `F` if and only if
`DiffForm.wedgeD F (MvPolynomial σ F) f ≠ 0`. -/
theorem DiffForm.algebraicIndependent_iff_wedgeD_ne_zero_mvPolynomial {σ : Type*} {d : ℕ}
    (f : Fin d → MvPolynomial σ F) :
    AlgebraicIndependent F f ↔ DiffForm.wedgeD F (MvPolynomial σ F) f ≠ 0 := by
  classical
  let L := FractionRing (MvPolynomial σ F)
  have halg : AlgebraicIndependent F (algebraMap (MvPolynomial σ F) L ∘ f) ↔
      AlgebraicIndependent F f :=
    (IsScalarTower.toAlgHom F (MvPolynomial σ F) L).algebraicIndependent_iff
      (IsFractionRing.injective _ _)
  let _ : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  have _ : Module.Free (MvPolynomial σ F) (DiffForm F (MvPolynomial σ F) d) :=
    Module.Free.of_basis (DiffForm.mvPolynomialBasis F σ d)
  have hinj : Function.Injective (DiffForm.mapLinear F (MvPolynomial σ F) L d) :=
    DiffForm.mapLinear_injective_of_isLocalization_of_free F (MvPolynomial σ F) L
      (nonZeroDivisors (MvPolynomial σ F)) d (IsFractionRing.injective _ _)
  rw [← halg, DiffForm.algebraicIndependent_iff_wedgeD_ne_zero, ← DiffForm.mapLinear_wedgeD,
    ne_eq, map_eq_zero_iff _ hinj]

/-- If `K / F` has a finite transcendence basis `b : ι → K` in characteristic zero, then
`Module.finrank K Ω[K⁄F] = Fintype.card ι`. -/
theorem finrank_kaehlerDifferential_eq_of_isTranscendenceBasis {ι : Type*} [Fintype ι]
    {b : ι → K} (hb : IsTranscendenceBasis F b) :
    Module.finrank K Ω[K⁄F] = Fintype.card ι :=
  Module.finrank_eq_card_basis (kaehlerBasisOfIsTranscendenceBasis hb)

/-- If `K / F` has a finite transcendence basis `b : ι → K` in characteristic zero, then
`Module.finrank K (DiffForm F K d) = (Fintype.card ι).choose d`. -/
theorem DiffForm.finrank_eq_choose_of_isTranscendenceBasis {ι : Type*} [Fintype ι]
    {b : ι → K} (hb : IsTranscendenceBasis F b) (d : ℕ) :
    Module.finrank K (DiffForm F K d) = (Fintype.card ι).choose d := by
  have : Module.Finite K Ω[K⁄F] :=
    Module.Finite.of_basis (kaehlerBasisOfIsTranscendenceBasis hb)
  rw [exteriorPower.finrank_eq, finrank_kaehlerDifferential_eq_of_isTranscendenceBasis hb]

end FieldExtensions

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

/-- Non-vacuity witness: `dX₀ ∧ dX₁ ≠ 0` in `DiffForm ℚ (MvPolynomial (Fin 2) ℚ) 2`. -/
private example :
    DiffForm.wedgeD ℚ (MvPolynomial (Fin 2) ℚ)
      ![MvPolynomial.X 0, MvPolynomial.X 1] ≠ 0 := by
  rw [DiffForm.wedgeD_ne_zero_iff_exists_jacobian_minor_ne_zero]
  refine ⟨Function.Embedding.refl _, ?_⟩
  have hmat :
      (Cslib.ForMathlib.MvPolynomial.jacobianMatrix
        (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)).submatrix
        id (Function.Embedding.refl _) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Cslib.ForMathlib.MvPolynomial.jacobianMatrix, MvPolynomial.pderiv_X]
  rw [hmat, Matrix.det_one]
  exact one_ne_zero

/-- Degeneracy witness: `dX₀ ∧ d(X₀²) = 0` in `DiffForm ℚ (MvPolynomial (Fin 2) ℚ) 2`. -/
private example :
    DiffForm.wedgeD ℚ (MvPolynomial (Fin 2) ℚ)
      ![MvPolynomial.X 0, (MvPolynomial.X 0) ^ 2] = 0 := by
  by_contra hne
  obtain ⟨ι, hdet⟩ := (DiffForm.wedgeD_ne_zero_iff_exists_jacobian_minor_ne_zero ℚ _).mp hne
  have hrow : ∀ j : Fin 2,
      ((Cslib.ForMathlib.MvPolynomial.jacobianMatrix
        (![MvPolynomial.X 0, (MvPolynomial.X 0) ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℚ)).submatrix
        id ι) 1 j =
      (2 * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) *
        ((Cslib.ForMathlib.MvPolynomial.jacobianMatrix
          (![MvPolynomial.X 0, (MvPolynomial.X 0) ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℚ)).submatrix
          id ι) 0 j := by
    intro j
    generalize h : ι j = k
    fin_cases k
    · simp only [Cslib.ForMathlib.MvPolynomial.jacobianMatrix, Matrix.submatrix_apply, id_eq,
        Matrix.of_apply, h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      ring
    · simp [Cslib.ForMathlib.MvPolynomial.jacobianMatrix, h, pow_two, MvPolynomial.pderiv_X]
  rw [Matrix.det_fin_two] at hdet
  apply hdet
  rw [hrow 0, hrow 1]
  ring

/-- Boundary witness (`d = 0`): the empty tuple has nonzero `0`-form `wedgeD` over `ℚ`. -/
private example :
    DiffForm.wedgeD ℚ ℚ (Fin.elim0 : Fin 0 → ℚ) ≠ 0 := by
  intro h0
  have h1 := congrArg (exteriorPower.zeroEquiv ℚ Ω[ℚ⁄ℚ]) h0
  simp only [DiffForm.zeroEquiv_wedgeD, map_zero, one_ne_zero] at h1

end Witnesses

end Cslib.ForMathlib.KaehlerForms
