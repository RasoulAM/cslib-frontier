/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Contraction
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.Basic
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.Logarithmic
public import CslibFrontier.Init
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import CslibFrontier.Foundations.LinearAlgebra.ExteriorPower.Determinant
import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# DVR Kähler Freeness, Logarithmic-Pole Differential Forms, and the Regularity Criterion

This module develops the logarithmic-pole exterior differential module `Ω^d_{R/F}(log)` for a
discrete valuation ring `R` over a base ring `F` with fraction field `K` and residue field `κ`
[Deligne1970, Chapter II, Section 3; StacksProject, Tags 0FMU, 0FMV].

## Main definitions

* `Cslib.ForMathlib.KaehlerForms.kaehlerBasisOfDVRUniformizer`: free `R`-basis `{du, df_i}` of
  `Ω[R⁄F]` for a DVR `R` with finitely generated `Ω[R⁄F]` over a characteristic-zero field `F`.
* `Cslib.ForMathlib.KaehlerForms.HasLogPoleBasis`: DVR `R` over `F` with split-injective
  `g ↦ g • du` and injective `DiffForm F R d → DiffForm F (FractionRing R) d` [Tag 0FMV].
* `regDiffForms`, `reduceModMax`, `logDiffFormsWith`, `logDiffForms`: regular forms, reduction
  modulo the maximal ideal, and `Ω^d_{R/F} + dlog u ∧ Ω^{d-1}_{R/F}`.

## Main results

* `free_kaehlerDifferential_of_dvr`, `free_diffForm_of_dvr`, `mapLinear_injective_of_dvr`: Kähler
  freeness and pushforward injectivity for characteristic-zero DVRs with `[Module.Finite R Ω[R⁄F]]`.
* `HasLogPoleBasis.of_finite_kaehlerDifferential`, `HasLogPoleBasis.powerSeries`: instances for
  characteristic-zero DVRs with finitely generated `Ω[R⁄F]` (including essentially of finite type
  DVRs) and formal power series `F⟦X⟧` over any field `F`.
* `logDiffFormsWith_eq_of_irreducible`: uniformizer-independence of `logDiffForms`.
* `dlog_wedge_mem_regDiffForms_iff`: `dlog u ∧ θ ∈ regDiffForms ↔ reduceModMax θ = 0`.

## References

* [P. Deligne, *Equations Différentielles à Points Singuliers Réguliers*, LNM 163,
  Chapter II, Section 3][Deligne1970]
* [The Stacks project authors, *The Stacks project*, Section 50.15 (Tags 0FMU, 0FMV)][StacksProject]
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*,
  Chapter 16][Eisenbud1995]
* Direct in-repo exterior-power imports by Abdulrahman Diaa (with additions by Samuel Schlesinger):
  `CslibFrontier/Foundations/LinearAlgebra/ExteriorPower/Contraction.lean`
  (`wedgeLeft`, `wedgeLeft_apply_ιMulti`, `wedgeLeft_self_wedgeLeft`, `contractDual`,
  `contractDual_wedgeLeft_zero`, `contractDual_wedgeLeft_succ`,
  `mem_range_wedgeLeft_of_exteriorPower_map_eq_zero`) and
  `CslibFrontier/Foundations/LinearAlgebra/ExteriorPower/Determinant.lean`
  (`semilinearMap_ext`).
* Direct in-repo Kähler-form imports by Samuel Schlesinger:
  `CslibFrontier/Foundations/RingTheory/KaehlerForms/Basic.lean` and
  `CslibFrontier/Foundations/RingTheory/KaehlerForms/Logarithmic.lean`.
-/

public section

noncomputable section

open scoped TensorProduct BigOperators
open Cslib.ForMathlib.ExteriorPower

namespace Cslib.ForMathlib.KaehlerForms

/-! ### DVR Kähler freeness theorem over characteristic-zero fields -/

section DVRKaehlerFreeness

open IsLocalRing

section CharFreeAlgIndep

private theorem aeval_option_eq_eval₂ {F R ι : Type*} [CommRing F] [CommRing R] [Algebra F R]
    (u : R) (f : ι → R) (P : MvPolynomial (Option ι) F) :
    MvPolynomial.aeval (Option.elim' u f) P =
      (MvPolynomial.optionEquivLeft F ι P).eval₂ (MvPolynomial.aeval f).toRingHom u := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_mul, hp]
    | some i => simp [MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_mul, hp]

variable {F R ι : Type*} [CommRing F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra F R]

/-- Lifting any algebraically independent family `b : ι → ResidueField R` to `f : ι → R` and
adjoining a uniformizer `u` of the DVR `R` yields an algebraically independent family
`Option.elim' u f : Option ι → R` over `F` (in arbitrary characteristic). -/
theorem algebraicIndependent_option_uniformizer_of_residue {u : R} (hu : Irreducible u)
    {f : ι → R} (hb : AlgebraicIndependent F (residue R ∘ f)) :
    AlgebraicIndependent F (Option.elim' u f) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  let q : Polynomial (MvPolynomial ι F) := MvPolynomial.optionEquivLeft F ι P
  have hq0 : q ≠ 0 := fun h => hP0 ((MvPolynomial.optionEquivLeft F ι).map_eq_zero_iff.mp h)
  let n : ℕ := q.natTrailingDegree
  obtain ⟨r, hr⟩ := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd (p := q)
  have hq_eval : q.eval₂ (MvPolynomial.aeval f).toRingHom u = 0 := by
    rw [← aeval_option_eq_eval₂ u f P, hP]
  rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hq_eval
  have hr_eval := (mul_eq_zero.mp hq_eval).resolve_left (pow_ne_zero n hu.ne_zero)
  have hres_u : residue R u = 0 :=
    (residue_eq_zero_iff u).mpr (hu.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self u)
  have hcomp : (residue R).comp (MvPolynomial.aeval f).toRingHom =
      (MvPolynomial.aeval (R := F) (residue R ∘ f)).toRingHom := by
    have halg : (IsScalarTower.toAlgHom F R (ResidueField R)).comp (MvPolynomial.aeval f) =
        MvPolynomial.aeval (R := F) (residue R ∘ f) := MvPolynomial.algHom_ext fun i => by simp
    exact congrArg AlgHom.toRingHom halg
  have hres0 := congrArg (residue R) hr_eval
  rw [map_zero, Polynomial.hom_eval₂, hres_u, hcomp, Polynomial.eval₂_at_zero] at hres0
  have hr0 : r.coeff 0 = 0 := (algebraicIndependent_iff.mp hb) (r.coeff 0) hres0
  have hqn : q.coeff n = r.coeff 0 := by
    rw [hr]
    simpa using Polynomial.coeff_X_pow_mul r n 0
  exact Polynomial.trailingCoeff_ne_zero.mpr hq0 (hqn.trans hr0)

end CharFreeAlgIndep

private theorem ker_mapBaseChange_residueField {F' R' : Type*} [CommRing F'] [CommRing R']
    [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra F' R'] {u : R'} (hu : Irreducible u) :
    LinearMap.ker (KaehlerDifferential.mapBaseChange F' R' (ResidueField R')) =
      Submodule.span (ResidueField R')
        {(1 : ResidueField R') ⊗ₜ[R'] KaehlerDifferential.D F' R' u} := by
  have hru : residue R' u = 0 :=
    (residue_eq_zero_iff u).mpr (hu.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self u)
  apply le_antisymm
  · intro x hx
    obtain ⟨q, hq⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange F' R'
      (ResidueField R') residue_surjective x).mp hx
    obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ q
    have hy_mem : y ∈ Ideal.span {u} := by
      rw [← hu.maximalIdeal_eq, ← ker_residue]
      exact hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy_mem
    have htmul : (1 : ResidueField R') ⊗ₜ[R'] KaehlerDifferential.D F' R' (a * u) =
        (residue R' a) • ((1 : ResidueField R') ⊗ₜ[R'] KaehlerDifferential.D F' R' u) := by
      rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
        ResidueField.algebraMap_eq, hru, TensorProduct.zero_tmul, add_zero,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hq, KaehlerDifferential.kerCotangentToTensor_toCotangent, htmul]
    exact Submodule.smul_mem _ (residue R' a) (Submodule.subset_span (Set.mem_singleton_self _))
  · rw [Submodule.span_le]
    rintro _ rfl
    change KaehlerDifferential.mapBaseChange F' R' (ResidueField R') _ = 0
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
      ResidueField.algebraMap_eq, hru, map_zero]

section CharZeroFreeness

variable {F R ι : Type*} [Field F] [CharZero F] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Algebra F R]

/-- Over a characteristic-zero field `F`, if `u` is a uniformizer of a DVR `R` and
`residue R ∘ f` is algebraically independent over `F`, then `{du} ∪ {df_i}` is `R`-linearly
independent in `Ω[R⁄F]`. -/
theorem linearIndependent_D_option_uniformizer_of_residue {u : R} (hu : Irreducible u)
    {f : ι → R} (hb : AlgebraicIndependent F (residue R ∘ f)) :
    LinearIndependent R (fun o : Option ι => KaehlerDifferential.D F R (Option.elim' u f o)) := by
  have halgK : AlgebraicIndependent F (algebraMap R (FractionRing R) ∘ Option.elim' u f) :=
    ((IsScalarTower.toAlgHom F R (FractionRing R)).algebraicIndependent_iff
      (IsFractionRing.injective R (FractionRing R))).mpr
      (algebraicIndependent_option_uniformizer_of_residue hu hb)
  have hliK := (algebraicIndependent_iff_linearIndependent_D _).mp halgK
  rw [linearIndependent_iff']
  intro s c hc o ho
  have hmap := congrArg (KaehlerDifferential.map F F R (FractionRing R)) hc
  rw [map_zero, map_sum] at hmap
  have hsum : ∑ i ∈ s, algebraMap R (FractionRing R) (c i) •
      KaehlerDifferential.D F (FractionRing R)
        (algebraMap R (FractionRing R) (Option.elim' u f i)) = 0 :=
    (Finset.sum_congr rfl fun i _ => by
      rw [map_smul, KaehlerDifferential.map_D, algebraMap_smul]).symm.trans hmap
  have hco := linearIndependent_iff'.mp hliK s
    (fun i => algebraMap R (FractionRing R) (c i)) hsum o ho
  exact IsFractionRing.injective R (FractionRing R) (hco.trans (map_zero _).symm)

private theorem span_D_option_uniformizer_sup_max {u : R} (hu : Irreducible u) {f : ι → R}
    (hb : IsTranscendenceBasis F (residue R ∘ f)) :
    (⊤ : Submodule R Ω[R⁄F]) ≤
      Submodule.span R (Set.range fun o : Option ι =>
        KaehlerDifferential.D F R (Option.elim' u f o)) ⊔
        maximalIdeal R • (⊤ : Submodule R Ω[R⁄F]) := by
  let N := Submodule.span R (Set.range fun o : Option ι =>
    KaehlerDifferential.D F R (Option.elim' u f o))
  have hspanκ := ((isTranscendenceBasis_iff_linearIndependent_and_span_D (residue R ∘ f)).mp hb).2
  intro ω _
  have hmem : KaehlerDifferential.map F F R (ResidueField R) ω ∈
      Submodule.span (ResidueField R)
        (Set.range fun i => KaehlerDifferential.D F (ResidueField R) (residue R (f i))) :=
    hspanκ ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  choose lift_c hlift_c using fun i => residue_surjective (R := R) (c i)
  let s : Ω[R⁄F] := c.sum fun i _ => lift_c i • KaehlerDifferential.D F R (f i)
  have hs_mem : s ∈ N :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, rfl⟩)
  have hker₁ : (1 : ResidueField R) ⊗ₜ[R] (ω - s) ∈
      LinearMap.ker (KaehlerDifferential.mapBaseChange F R (ResidueField R)) := by
    simp only [LinearMap.mem_ker, TensorProduct.tmul_sub, map_sub, sub_eq_zero,
      KaehlerDifferential.mapBaseChange_tmul, one_smul]
    rw [← hc]
    simp only [s, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul (ResidueField R) (lift_c i),
      ResidueField.algebraMap_eq, hlift_c i]
  rw [ker_mapBaseChange_residueField hu, Submodule.mem_span_singleton] at hker₁
  obtain ⟨rκ, hrκ⟩ := hker₁
  obtain ⟨a, rfl⟩ := residue_surjective (R := R) rκ
  have hcot : (1 : ResidueField R) ⊗ₜ[R] (ω - s) =
      (1 : ResidueField R) ⊗ₜ[R] (a • KaehlerDifferential.D F R u) := by
    rw [← hrκ, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, Algebra.smul_def, mul_one]
    rfl
  have hω₂ : (ω - s) - a • KaehlerDifferential.D F R u ∈
      maximalIdeal R • (⊤ : Submodule R Ω[R⁄F]) := by
    rw [← LinearMap.ker_tensorProductMk]
    exact show (1 : ResidueField R) ⊗ₜ[R] _ = 0 by rw [TensorProduct.tmul_sub, hcot, sub_self]
  have ha_mem : a • KaehlerDifferential.D F R u ∈ N :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
  rw [show ω = (s + a • KaehlerDifferential.D F R u) +
      ((ω - s) - a • KaehlerDifferential.D F R u) by abel]
  exact Submodule.add_mem_sup (N.add_mem hs_mem ha_mem) hω₂

/-- Over a characteristic-zero field `F`, for a DVR `R` with finitely generated Kähler module
`Ω[R⁄F]`, lifting any transcendence basis of `ResidueField R / F` together with a uniformizer `u`
spans `Ω[R⁄F]`. -/
theorem span_D_option_uniformizer_eq_top [Module.Finite R Ω[R⁄F]] {u : R} (hu : Irreducible u)
    {f : ι → R} (hb : IsTranscendenceBasis F (residue R ∘ f)) :
    Submodule.span R (Set.range fun o : Option ι =>
      KaehlerDifferential.D F R (Option.elim' u f o)) = ⊤ :=
  eq_top_iff.mpr <| Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (IsLocalRing.ringJacobson_eq_maximalIdeal (R := R)).ge
    (span_D_option_uniformizer_sup_max hu hb)

/-- **DVR Kähler-freeness theorem (char 0):** for a DVR `R` over a characteristic-zero field `F`
with `[Module.Finite R Ω[R⁄F]]`, choosing a uniformizer `u` and lifting a transcendence basis of
`ResidueField R / F` to `f : ι → R` gives a free `R`-basis `{du, df_i}` of `Ω[R⁄F]`. -/
def kaehlerBasisOfDVRUniformizer [Module.Finite R Ω[R⁄F]] {u : R} (hu : Irreducible u)
    {f : ι → R} (hb : IsTranscendenceBasis F (residue R ∘ f)) :
    Module.Basis (Option ι) R Ω[R⁄F] :=
  Module.Basis.mk
    (linearIndependent_D_option_uniformizer_of_residue hu hb.1)
    (span_D_option_uniformizer_eq_top hu hb).ge

/-- The `none` basis element of `kaehlerBasisOfDVRUniformizer` is `D F R u`. -/
@[simp, scoped grind =]
theorem kaehlerBasisOfDVRUniformizer_none [Module.Finite R Ω[R⁄F]] {u : R}
    (hu : Irreducible u) {f : ι → R} (hb : IsTranscendenceBasis F (residue R ∘ f)) :
    kaehlerBasisOfDVRUniformizer hu hb none = KaehlerDifferential.D F R u := by
  simp [kaehlerBasisOfDVRUniformizer]

/-- The `some i` basis element of `kaehlerBasisOfDVRUniformizer` is `D F R (f i)`. -/
@[simp, scoped grind =]
theorem kaehlerBasisOfDVRUniformizer_some [Module.Finite R Ω[R⁄F]] {u : R}
    (hu : Irreducible u) {f : ι → R} (hb : IsTranscendenceBasis F (residue R ∘ f)) (i : ι) :
    kaehlerBasisOfDVRUniformizer hu hb (some i) = KaehlerDifferential.D F R (f i) := by
  simp [kaehlerBasisOfDVRUniformizer]

/-- For a DVR `R` over a characteristic-zero field `F` with `[Module.Finite R Ω[R⁄F]]`, `Ω[R⁄F]` is
a free `R`-module. -/
theorem free_kaehlerDifferential_of_dvr [Module.Finite R Ω[R⁄F]] :
    Module.Free R Ω[R⁄F] := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F (ResidueField R)
  choose f hf using fun i : s => residue_surjective (R := R) i.val
  have hcomp : residue R ∘ f = ((↑) : s → ResidueField R) := funext hf
  exact Module.Free.of_basis (kaehlerBasisOfDVRUniformizer hu (hcomp ▸ hs))

/-- For a DVR `R` over a characteristic-zero field `F` with `[Module.Finite R Ω[R⁄F]]`, every
exterior power `DiffForm F R d` is a free `R`-module. -/
theorem free_diffForm_of_dvr [Module.Finite R Ω[R⁄F]] (d : ℕ) :
    Module.Free R (DiffForm F R d) := by
  classical
  have : Module.Free R Ω[R⁄F] := free_kaehlerDifferential_of_dvr (F := F) (R := R)
  obtain ⟨ι', b⟩ := Module.Free.exists_basis R Ω[R⁄F]
  let _ : LinearOrder ι' := linearOrderOfSTO WellOrderingRel
  exact Module.Free.of_basis (b.exteriorPower d)

/-- For a DVR `R` over a characteristic-zero field `F` with `[Module.Finite R Ω[R⁄F]]` and any
fraction field `K` of `R`, the canonical pushforward `DiffForm.mapLinear F R K d` is injective. -/
theorem mapLinear_injective_of_dvr [Module.Finite R Ω[R⁄F]]
    (K : Type*) [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K]
    [IsFractionRing R K] (d : ℕ) :
    Function.Injective (DiffForm.mapLinear F R K d) := by
  have : Module.Free R (DiffForm F R d) := free_diffForm_of_dvr (F := F) (R := R) d
  exact DiffForm.mapLinear_injective_of_isLocalization_of_free F R K (nonZeroDivisors R) d
    (IsFractionRing.injective R K)

/-- Corollary for a finitely generated integral `F`-algebra `A` and a prime `p` whose localization
`R = Localization.AtPrime p` is a DVR: `DiffForm.mapLinear F R K d` is injective for every
fraction field `K` of `R`. -/
theorem mapLinear_injective_localizationAtPrime {A : Type*} [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A] (p : Ideal A) [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)] (K : Type*) [Field K] [Algebra F K]
    [Algebra (Localization.AtPrime p) K] [IsScalarTower F (Localization.AtPrime p) K]
    [IsFractionRing (Localization.AtPrime p) K] (d : ℕ) :
    Function.Injective (DiffForm.mapLinear F (Localization.AtPrime p) K d) := by
  have : Algebra.EssFiniteType A (Localization.AtPrime p) :=
    Algebra.EssFiniteType.of_isLocalization _ p.primeCompl
  have : Algebra.EssFiniteType F (Localization.AtPrime p) :=
    Algebra.EssFiniteType.comp F A (Localization.AtPrime p)
  exact mapLinear_injective_of_dvr (F := F) (R := Localization.AtPrime p) K d

end CharZeroFreeness

end DVRKaehlerFreeness

/-! ### Abstract class `HasLogPoleBasis` (Stacks Project Tag 0FMV) -/

section HasLogPoleBasisSection

open IsLocalRing

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- A discrete valuation ring `R` over `F` satisfies `HasLogPoleBasis F R` when (1) for every
uniformizer `u`, `g ↦ g • du : R →ₗ[R] Ω[R⁄F]` admits an `R`-linear retraction, and (2) the
pushforward `DiffForm.mapLinear F R (FractionRing R) d` is injective for every `d : ℕ`
[StacksProject, Tag 0FMV]. -/
class HasLogPoleBasis (F R : Type*) [CommRing F] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra F R] : Prop where
  /-- Every uniformizer differential `D F R u` admits an `R`-linear retraction `Ω[R⁄F] →ₗ[R] R`. -/
  exists_retraction :
    ∀ {u : R}, Irreducible u → ∃ f : Ω[R⁄F] →ₗ[R] R, f (KaehlerDifferential.D F R u) = 1
  /-- The canonical map from regular `d`-forms on `R` to `d`-forms on `FractionRing R` is
  injective. -/
  mapLinear_injective :
    ∀ d : ℕ, Function.Injective (DiffForm.mapLinear F R (FractionRing R) d)

namespace HasLogPoleBasis

variable {F R : Type*} [CommRing F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra F R]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem mapLinear_injective_iff_isFractionRing (K : Type*) [Field K] [Algebra F K]
    [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K] (d : ℕ) :
    Function.Injective (DiffForm.mapLinear F R K d) ↔
      Function.Injective (DiffForm.mapLinear F R (FractionRing R) d) := by
  let e : FractionRing R ≃ₐ[R] K := IsLocalization.algEquiv (nonZeroDivisors R) _ _
  let eF : FractionRing R ≃ₐ[F] K := AlgEquiv.ofCommutes e.toRingEquiv fun c => by
    change e (algebraMap F (FractionRing R) c) = algebraMap F K c
    rw [IsScalarTower.algebraMap_apply F R (FractionRing R), IsScalarTower.algebraMap_apply F R K]
    exact e.commutes (algebraMap F R c)
  have hcomp : (DiffForm.mapLinear F R K d : DiffForm F R d → DiffForm F K d) =
      DiffForm.equivOfAlgEquiv eF d ∘ DiffForm.mapLinear F R (FractionRing R) d := by
    funext ω
    rw [Function.comp_apply, DiffForm.equivOfAlgEquiv_apply, DiffForm.mapLinear_eq_map,
      DiffForm.mapLinear_eq_map, ← DiffForm.map_comp]
    have halg : eF.toAlgHom.comp (IsScalarTower.toAlgHom F R (FractionRing R)) =
        IsScalarTower.toAlgHom F R K := AlgHom.ext fun r => e.commutes r
    rw [halg]
  rw [hcomp, (DiffForm.equivOfAlgEquiv eF d).injective.of_comp_iff]

/-- Construct `HasLogPoleBasis F R` from a retraction at a single uniformizer `u₀` together with
injectivity of `DiffForm.mapLinear F R (FractionRing R) d`. -/
theorem of_uniformizer {u₀ : R} (hu₀ : Irreducible u₀)
    (hret : ∃ f : Ω[R⁄F] →ₗ[R] R, f (KaehlerDifferential.D F R u₀) = 1)
    (hinj : ∀ d : ℕ, Function.Injective (DiffForm.mapLinear F R (FractionRing R) d)) :
    HasLogPoleBasis F R where
  exists_retraction := by
    obtain ⟨f, hf⟩ := hret
    intro u hu
    obtain ⟨c, hc⟩ := IsDiscreteValuationRing.associated_of_irreducible R hu₀ hu
    have hDu : KaehlerDifferential.D F R u =
        (c : R) • KaehlerDifferential.D F R u₀ + u₀ • KaehlerDifferential.D F R (c : R) := by
      rw [← hc, Derivation.leibniz, add_comm]
    have hval : f (KaehlerDifferential.D F R u) =
        (c : R) + u₀ * f (KaehlerDifferential.D F R (c : R)) := by
      rw [hDu, map_add, map_smul, map_smul, hf, smul_eq_mul, mul_one, smul_eq_mul]
    have hunit : IsUnit (f (KaehlerDifferential.D F R u)) := by
      rw [hval]
      have hmem : u₀ * f (KaehlerDifferential.D F R (c : R)) ∈ maximalIdeal R :=
        Ideal.mul_mem_right _ _ (hu₀.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self u₀)
      by_contra hnu
      have hc_mem : (c : R) ∈ maximalIdeal R := by
        simpa using (maximalIdeal R).sub_mem
          ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)) hmem
      exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hc_mem) c.isUnit
    exact ⟨((hunit.unit⁻¹ : Rˣ) : R) • f, by
      rw [LinearMap.smul_apply, smul_eq_mul, hunit.val_inv_mul]⟩
  mapLinear_injective := hinj

/-- Under `HasLogPoleBasis F R`, `g ↦ g • D F R u : R →ₗ[R] Ω[R⁄F]` is split-injective for every
uniformizer `u`. -/
theorem smul_D_split_injective [HasLogPoleBasis F R] {u : R} (hu : Irreducible u) :
    ∃ f : Ω[R⁄F] →ₗ[R] R,
      f.comp (LinearMap.toSpanSingleton R Ω[R⁄F] (KaehlerDifferential.D F R u)) = LinearMap.id := by
  obtain ⟨f, hf⟩ := HasLogPoleBasis.exists_retraction (F := F) hu
  exact ⟨f, LinearMap.ext fun r => by simp [hf]⟩

/-- Under `HasLogPoleBasis F R`, `DiffForm.mapLinear F R K d` is injective for every fraction field
`K` of `R`. -/
theorem mapLinear_injective_of_isFractionRing [HasLogPoleBasis F R]
    (K : Type*) [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K]
    [IsFractionRing R K] (d : ℕ) :
    Function.Injective (DiffForm.mapLinear F R K d) :=
  (mapLinear_injective_iff_isFractionRing K d).mpr (HasLogPoleBasis.mapLinear_injective d)

/-- Every DVR over a characteristic-zero field with finitely generated Kähler module `Ω[R⁄F]`
satisfies `HasLogPoleBasis F R` (in particular, every essentially of finite type char-0 DVR). -/
instance of_finite_kaehlerDifferential {F R : Type*} [Field F] [CharZero F] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Algebra F R] [Module.Finite R Ω[R⁄F]] :
    HasLogPoleBasis F R := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F (ResidueField R)
  choose f hf using fun i : s => residue_surjective (R := R) i.val
  have hcomp : residue R ∘ f = ((↑) : s → ResidueField R) := funext hf
  let B := kaehlerBasisOfDVRUniformizer hu (hcomp ▸ hs)
  refine HasLogPoleBasis.of_uniformizer hu ⟨B.coord none, ?_⟩
    (mapLinear_injective_of_dvr (F := F) (R := R) (FractionRing R))
  rw [← kaehlerBasisOfDVRUniformizer_none hu (hcomp ▸ hs), Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same]

end HasLogPoleBasis

end HasLogPoleBasisSection

/-! ### Formal power series `F⟦X⟧` over arbitrary fields -/

section PowerSeriesLogPoleBasis

open scoped PowerSeries LaurentSeries

/-- Scalar tower `F → F⟦X⟧ → F⸨X⸩` induced by `HahnSeries.ofPowerSeries`. -/
instance isScalarTower_powerSeries_laurentSeries (F : Type*) [CommSemiring F] :
    @IsScalarTower F F⟦X⟧ F⸨X⸩ _ _ (HahnSeries.powerSeriesAlgebra ℤ F).toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := F⟦X⟧) (A := F⸨X⸩) fun _ => rfl

/-- Reflexive scalar tower `F → F → F⸨X⸩` for `HahnSeries.powerSeriesAlgebra`. -/
instance isScalarTower_self_laurentSeries (F : Type*) [CommSemiring F] :
    @IsScalarTower F F F⸨X⸩ _ (HahnSeries.powerSeriesAlgebra ℤ F).toSMul
      (HahnSeries.powerSeriesAlgebra ℤ F).toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := F) (A := F⸨X⸩) fun _ => rfl

private def powerSeriesShift2 {F : Type*} [Semiring F] (f : F⟦X⟧) : F⟦X⟧ :=
  PowerSeries.mk fun k => PowerSeries.coeff (k + 2) f

private theorem powerSeries_decomp_sq {F : Type*} [CommRing F] (f : F⟦X⟧) :
    f = PowerSeries.C (PowerSeries.coeff 0 f) +
      PowerSeries.C (PowerSeries.coeff 1 f) * PowerSeries.X +
      PowerSeries.X ^ 2 * powerSeriesShift2 f := by
  simpa [powerSeriesShift2, PowerSeries.trunc_succ, PowerSeries.monomial_eq_C_mul_X_pow,
    add_comm] using PowerSeries.eq_X_pow_mul_shift_add_trunc 2 f

private theorem powerSeriesShift2_mul {F : Type*} [CommRing F] (f g : F⟦X⟧) :
    powerSeriesShift2 (f * g) =
      PowerSeries.C (PowerSeries.coeff 1 f * PowerSeries.coeff 1 g) +
        PowerSeries.C (PowerSeries.coeff 0 f) * powerSeriesShift2 g +
        PowerSeries.C (PowerSeries.coeff 0 g) * powerSeriesShift2 f +
        PowerSeries.C (PowerSeries.coeff 1 f) * PowerSeries.X * powerSeriesShift2 g +
        PowerSeries.C (PowerSeries.coeff 1 g) * PowerSeries.X * powerSeriesShift2 f +
        PowerSeries.X ^ 2 * powerSeriesShift2 f * powerSeriesShift2 g := by
  have hmul : PowerSeries.X ^ 2 * powerSeriesShift2 (f * g) =
      PowerSeries.X ^ 2 * (PowerSeries.C (PowerSeries.coeff 1 f * PowerSeries.coeff 1 g) +
        PowerSeries.C (PowerSeries.coeff 0 f) * powerSeriesShift2 g +
        PowerSeries.C (PowerSeries.coeff 0 g) * powerSeriesShift2 f +
        PowerSeries.C (PowerSeries.coeff 1 f) * PowerSeries.X * powerSeriesShift2 g +
        PowerSeries.C (PowerSeries.coeff 1 g) * PowerSeries.X * powerSeriesShift2 f +
        PowerSeries.X ^ 2 * powerSeriesShift2 f * powerSeriesShift2 g) := by
    have hfg := powerSeries_decomp_sq (f * g)
    have hmul_fg := congrArg₂ (· * ·) (powerSeries_decomp_sq f) (powerSeries_decomp_sq g)
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.coeff_one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_mul, map_mul] at hfg
    rw [map_mul (PowerSeries.C (R := F)) (PowerSeries.coeff 1 f)]
    linear_combination hmul_fg - hfg
  ext k
  simpa [PowerSeries.coeff_X_pow_mul'] using congrArg (PowerSeries.coeff (k + 2)) hmul

private theorem derivationLiftXSmulPowerSeries_leibniz {F E : Type*} [CommRing F] [AddCommGroup E]
    [Module F⟦X⟧ E] [Module F E] (D : Derivation F F⟦X⟧ E)
    (e₀ : E) (he₀ : (PowerSeries.X : F⟦X⟧) • e₀ = D PowerSeries.X) (f g : F⟦X⟧) :
    PowerSeries.C (PowerSeries.coeff 1 (f * g)) • e₀ +
        (2 * powerSeriesShift2 (f * g)) • D PowerSeries.X +
        (PowerSeries.X : F⟦X⟧) • D (powerSeriesShift2 (f * g)) =
      f • (PowerSeries.C (PowerSeries.coeff 1 g) • e₀ +
          (2 * powerSeriesShift2 g) • D PowerSeries.X +
          (PowerSeries.X : F⟦X⟧) • D (powerSeriesShift2 g)) +
        g • (PowerSeries.C (PowerSeries.coeff 1 f) • e₀ +
          (2 * powerSeriesShift2 f) • D PowerSeries.X +
          (PowerSeries.X : F⟦X⟧) • D (powerSeriesShift2 f)) := by
  let a₀ := PowerSeries.C (PowerSeries.coeff 0 f)
  let a₁ := PowerSeries.C (PowerSeries.coeff 1 f)
  let b₀ := PowerSeries.C (PowerSeries.coeff 0 g)
  let b₁ := PowerSeries.C (PowerSeries.coeff 1 g)
  let h₁ := powerSeriesShift2 f
  let h₂ := powerSeriesShift2 g
  have hD_C (c : F) : D (PowerSeries.C c) = 0 := D.map_algebraMap c
  have hc1 : PowerSeries.C (PowerSeries.coeff 1 (f * g)) = a₀ * b₁ + a₁ * b₀ := by
    rw [PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      map_add, map_mul, map_mul]
    change a₁ * b₀ + b₁ * a₀ = a₀ * b₁ + a₁ * b₀
    ring
  have hf : f = a₀ + a₁ * PowerSeries.X + PowerSeries.X ^ 2 * h₁ := powerSeries_decomp_sq f
  have hg : g = b₀ + b₁ * PowerSeries.X + PowerSeries.X ^ 2 * h₂ := powerSeries_decomp_sq g
  have hDX2 : D ((PowerSeries.X : F⟦X⟧) ^ 2) = ((2 : F⟦X⟧) * PowerSeries.X) • D PowerSeries.X := by
    rw [sq, Derivation.leibniz, ← add_smul, two_mul]
  have hDH : D (powerSeriesShift2 (f * g)) =
      (a₁ * h₂ + b₁ * h₁ + 2 * PowerSeries.X * h₁ * h₂) • D PowerSeries.X +
        (b₀ + b₁ * PowerSeries.X + PowerSeries.X ^ 2 * h₂) • D h₁ +
        (a₀ + a₁ * PowerSeries.X + PowerSeries.X ^ 2 * h₁) • D h₂ := by
    rw [powerSeriesShift2_mul]
    simp only [map_add, Derivation.leibniz, hDX2, hD_C, smul_zero, add_zero, zero_add,
      smul_add, smul_smul]
    change a₀ • D h₂ + b₀ • D h₁ +
        ((a₁ * PowerSeries.X) • D h₂ + (h₂ * a₁) • D PowerSeries.X) +
        ((b₁ * PowerSeries.X) • D h₁ + (h₁ * b₁) • D PowerSeries.X) +
        ((PowerSeries.X ^ 2 * h₁) • D h₂ + ((h₂ * PowerSeries.X ^ 2) • D h₁ +
          (h₂ * (h₁ * ((2 : F⟦X⟧) * PowerSeries.X))) • D PowerSeries.X)) = _
    rw [show a₁ * h₂ + b₁ * h₁ + 2 * PowerSeries.X * h₁ * h₂ =
          h₂ * a₁ + h₁ * b₁ + h₂ * (h₁ * (2 * PowerSeries.X)) by ring,
      show b₀ + b₁ * PowerSeries.X + PowerSeries.X ^ 2 * h₂ =
          b₀ + b₁ * PowerSeries.X + h₂ * PowerSeries.X ^ 2 by ring]
    simp only [add_smul]
    abel
  have hce : (a₀ * b₁ + a₁ * b₀) +
      2 * (a₁ * b₁ + a₀ * h₂ + b₀ * h₁ + a₁ * PowerSeries.X * h₂ +
        b₁ * PowerSeries.X * h₁ + PowerSeries.X ^ 2 * h₁ * h₂) * PowerSeries.X +
      PowerSeries.X * (a₁ * h₂ + b₁ * h₁ + 2 * PowerSeries.X * h₁ * h₂) * PowerSeries.X =
      f * b₁ + f * 2 * h₂ * PowerSeries.X + (g * a₁ + g * 2 * h₁ * PowerSeries.X) := by
    rw [hf, hg]
    ring
  rw [hc1, hDH, powerSeriesShift2_mul,
    show PowerSeries.C (PowerSeries.coeff 1 f * PowerSeries.coeff 1 g) = a₁ * b₁ from
      map_mul _ _ _]
  simp only [← he₀, smul_add, smul_smul, ← mul_assoc]
  rw [← add_assoc, ← add_assoc, ← add_smul, ← add_smul, hce, ← hg, ← hf,
    mul_comm (PowerSeries.X : F⟦X⟧) g, mul_comm (PowerSeries.X : F⟦X⟧) f]
  simp only [add_smul]
  abel

private def derivationLiftXSmulPowerSeries {F E : Type*} [CommRing F] [AddCommGroup E]
    [Module F⟦X⟧ E] [Module F E] [IsScalarTower F F⟦X⟧ E] (D : Derivation F F⟦X⟧ E)
    (e₀ : E) (he₀ : (PowerSeries.X : F⟦X⟧) • e₀ = D PowerSeries.X) :
    Derivation F F⟦X⟧ E where
  toFun f := PowerSeries.C (PowerSeries.coeff 1 f) • e₀ +
    (2 * powerSeriesShift2 f) • D PowerSeries.X +
    (PowerSeries.X : F⟦X⟧) • D (powerSeriesShift2 f)
  map_add' f g := by
    have hadd : powerSeriesShift2 (f + g) = powerSeriesShift2 f + powerSeriesShift2 g :=
      PowerSeries.ext fun k => by simp [powerSeriesShift2]
    simp only [map_add, hadd, mul_add, add_smul, smul_add]
    abel
  map_smul' c f := by
    have hsm : powerSeriesShift2 (c • f) = c • powerSeriesShift2 f :=
      PowerSeries.ext fun k => by simp [powerSeriesShift2]
    have hDc : D (powerSeriesShift2 (c • f)) = PowerSeries.C c • D (powerSeriesShift2 f) := by
      rw [hsm, D.map_smul, ← algebraMap_smul F⟦X⟧ c, PowerSeries.algebraMap_eq]
    rw [RingHom.id_apply]
    conv_rhs => rw [← algebraMap_smul F⟦X⟧ c, PowerSeries.algebraMap_eq]
    rw [hDc, map_smul, smul_eq_mul, map_mul, hsm, PowerSeries.smul_eq_C_mul, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul, mul_left_comm (2 : F⟦X⟧),
      mul_comm (PowerSeries.X : F⟦X⟧)]
  map_one_eq_zero' := by
    have h1 : powerSeriesShift2 (1 : F⟦X⟧) = 0 :=
      PowerSeries.ext fun k => by simp [powerSeriesShift2, PowerSeries.coeff_one]
    simp [h1, PowerSeries.coeff_one]
  leibniz' f g := derivationLiftXSmulPowerSeries_leibniz D e₀ he₀ f g

private theorem X_smul_derivationLiftXSmulPowerSeries {F E : Type*} [CommRing F] [AddCommGroup E]
    [Module F⟦X⟧ E] [Module F E] [IsScalarTower F F⟦X⟧ E] (D : Derivation F F⟦X⟧ E)
    (e₀ : E) (he₀ : (PowerSeries.X : F⟦X⟧) • e₀ = D PowerSeries.X) (f : F⟦X⟧) :
    (PowerSeries.X : F⟦X⟧) • derivationLiftXSmulPowerSeries D e₀ he₀ f = D f := by
  have hD_C (c : F) : D (PowerSeries.C c) = 0 := D.map_algebraMap c
  have hDX2 : D ((PowerSeries.X : F⟦X⟧) ^ 2) =
      ((2 : F⟦X⟧) * PowerSeries.X) • D PowerSeries.X := by
    rw [sq, Derivation.leibniz, ← add_smul, two_mul]
  change (PowerSeries.X : F⟦X⟧) • (PowerSeries.C (PowerSeries.coeff 1 f) • e₀ +
      (2 * powerSeriesShift2 f) • D PowerSeries.X +
      (PowerSeries.X : F⟦X⟧) • D (powerSeriesShift2 f)) = D f
  conv_rhs => rw [powerSeries_decomp_sq f]
  simp only [map_add, Derivation.leibniz, hDX2, hD_C, smul_zero, add_zero, zero_add,
    smul_add, smul_smul, ← he₀, ← mul_assoc]
  rw [← add_assoc, ← add_smul,
    show PowerSeries.X * PowerSeries.C (PowerSeries.coeff 1 f) +
        PowerSeries.X * 2 * powerSeriesShift2 f * PowerSeries.X =
      PowerSeries.C (PowerSeries.coeff 1 f) * PowerSeries.X +
        powerSeriesShift2 f * 2 * PowerSeries.X * PowerSeries.X by ring,
    add_smul, ← sq]
  abel

private theorem baer_of_isPrincipalIdealRing_divisible {R Q : Type*} [CommRing R]
    [IsPrincipalIdealRing R] [AddCommGroup Q] [Module R Q]
    (hdiv : ∀ r : R, r ≠ 0 → ∀ y : Q, ∃ e : Q, r • e = y) :
    Module.Baer R Q := by
  intro I g
  let d : R := Submodule.IsPrincipal.generator I
  by_cases hd : d = 0
  · refine ⟨0, fun x hx => ?_⟩
    rw [← Submodule.IsPrincipal.span_singleton_generator I] at hx
    change x ∈ Ideal.span {d} at hx
    rw [hd, Ideal.span_singleton_zero, Ideal.mem_bot] at hx
    subst hx
    exact (map_zero g).symm
  · obtain ⟨e, he⟩ := hdiv d hd (g ⟨d, Submodule.IsPrincipal.generator_mem I⟩)
    refine ⟨LinearMap.toSpanSingleton R Q e, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp
      (Submodule.IsPrincipal.span_singleton_generator I ▸ hx)
    have hsub : (⟨a * d, hx⟩ : I) = a • ⟨d, Submodule.IsPrincipal.generator_mem I⟩ :=
      Subtype.ext (by simp [smul_eq_mul])
    rw [hsub, map_smul, ← he, LinearMap.toSpanSingleton_apply, mul_smul]

/-- For any field `F`, `Ω[F⟦X⟧⁄F]` is `X`-torsion-free: `PowerSeries.X • ω = 0 → ω = 0`. -/
theorem kaehlerDifferential_X_smul_eq_zero_powerSeries {F : Type*} [Field F]
    {ω : Ω[F⟦X⟧⁄F]} (hω : (PowerSeries.X : F⟦X⟧) • ω = 0) : ω = 0 := by
  by_contra hne
  let Q := F⸨X⸩ ⧸ LinearMap.range (Algebra.linearMap F⟦X⟧ F⸨X⸩)
  have hdiv : ∀ r : F⟦X⟧, r ≠ 0 → ∀ y : Q, ∃ e : Q, r • e = y := fun r hr y => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hrK := (map_ne_zero_iff _ (IsFractionRing.injective F⟦X⟧ F⸨X⸩)).mpr hr
    exact ⟨Submodule.Quotient.mk (z / algebraMap F⟦X⟧ F⸨X⸩ r), by
      rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, mul_div_cancel₀ _ hrK]⟩
  let u₁ : Q := Submodule.Quotient.mk (HahnSeries.single (-1) (1 : F))
  have hXu₁ : (PowerSeries.X : F⟦X⟧) • u₁ = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨1, ?_⟩
    change HahnSeries.ofPowerSeries ℤ F 1 =
      HahnSeries.ofPowerSeries ℤ F PowerSeries.X * HahnSeries.single (-1) 1
    rw [map_one, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  have hu₁_ne : u₁ ≠ 0 := fun h0 => by
    obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
    have hzero : (Algebra.linearMap F⟦X⟧ F⸨X⸩ r).coeff (-1) = 0 :=
      HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => by
        change (n : ℤ) = -1 at hn
        omega
    exact zero_ne_one (hzero.symm.trans
      ((congrArg (fun s : F⸨X⸩ => s.coeff (-1)) hr).trans (HahnSeries.coeff_single_same _ _)))
  let Lω := LinearMap.toSpanSingleton F⟦X⟧ Ω[F⟦X⟧⁄F] ω
  let Lu := LinearMap.toSpanSingleton F⟦X⟧ Q u₁
  have hker_le : LinearMap.ker Lω ≤ LinearMap.ker Lu := fun r hr => by
    have hnu : r ∈ nonunits F⟦X⟧ := fun hu => hne <| by
      simpa [Lω, smul_smul, hu.val_inv_mul] using
        congrArg (((hu.unit⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) • ·) (LinearMap.mem_ker.mp hr)
    have hmem : r ∈ Ideal.span {(PowerSeries.X : F⟦X⟧)} :=
      (PowerSeries.irreducible_X (R := F)).maximalIdeal_eq ▸
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hmem
    change (a * PowerSeries.X) • u₁ = 0
    rw [mul_smul, hXu₁, smul_zero]
  let f₀ :=
    (Submodule.liftQ (LinearMap.ker Lω) Lu hker_le).comp Lω.quotKerEquivRange.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := (baer_of_isPrincipalIdealRing_divisible hdiv).extension_property
    (LinearMap.range Lω).subtype Subtype.val_injective f₀
  have hφω : φ ω = u₁ := by
    have hq : Lω.quotKerEquivRange.symm ⟨ω, ⟨1, one_smul _ _⟩⟩ = Submodule.Quotient.mk 1 :=
      Lω.quotKerEquivRange.injective <| by
        rw [LinearEquiv.apply_symm_apply]
        exact Subtype.ext (one_smul F⟦X⟧ ω).symm
    have h1 := LinearMap.congr_fun hφ ⟨ω, ⟨1, one_smul _ _⟩⟩
    change φ ω = Submodule.liftQ (LinearMap.ker Lω) Lu hker_le
      (Lω.quotKerEquivRange.symm ⟨ω, ⟨1, one_smul _ _⟩⟩) at h1
    rw [h1, hq, Submodule.liftQ_apply]
    exact one_smul F⟦X⟧ u₁
  let _ : Module F Q := Module.compHom Q (algebraMap F F⟦X⟧)
  have _ : IsScalarTower F F⟦X⟧ Q := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let D : Derivation F F⟦X⟧ Q := φ.compDer (KaehlerDifferential.D F F⟦X⟧)
  obtain ⟨e₀, he₀⟩ := hdiv PowerSeries.X PowerSeries.X_ne_zero (D PowerSeries.X)
  let D' := derivationLiftXSmulPowerSeries D e₀ he₀
  have hXψ : (PowerSeries.X : F⟦X⟧) • D'.liftKaehlerDifferential = φ :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun f => by
      simp [D, D', X_smul_derivationLiftXSmulPowerSeries])
  exact hu₁_ne (hφω.symm.trans (by rw [← hXψ, LinearMap.smul_apply, ← map_smul, hω, map_zero]))

/-- For any field `F`, `KaehlerDifferential.map F F F⟦X⟧ F⸨X⸩` is injective. -/
theorem kaehlerDifferential_map_injective_powerSeries (F : Type*) [Field F] :
    Function.Injective (KaehlerDifferential.map F F F⟦X⟧ F⸨X⸩) := by
  rw [injective_iff_map_eq_zero]
  intro ω hω
  obtain ⟨⟨s, hs⟩, hsω⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors F⟦X⟧)
      (KaehlerDifferential.map F F F⟦X⟧ F⸨X⸩)).mp hω
  have hsne : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hdiv : PowerSeries.X ^ s.order.toNat * PowerSeries.divXPowOrder s = s :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  have hu : IsUnit (PowerSeries.divXPowOrder s) := PowerSeries.isUnit_divided_by_X_pow_order hsne
  have hpow : (PowerSeries.X : F⟦X⟧) ^ s.order.toNat • ω = 0 := by
    change s • ω = 0 at hsω
    rw [← hdiv, mul_comm, mul_smul] at hsω
    simpa [smul_smul, ← mul_assoc, hu.val_inv_mul] using
      congrArg (((hu.unit⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) • ·) hsω
  generalize s.order.toNat = n at hpow
  induction n with
  | zero => simpa using hpow
  | succ k ih =>
    exact ih (kaehlerDifferential_X_smul_eq_zero_powerSeries (by rwa [pow_succ', mul_smul] at hpow))

private theorem exteriorPower_exists_fg_submodule {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (d : ℕ) (ω : ⋀[R]^d M) :
    ∃ N : Submodule R M, N.FG ∧ ω ∈ LinearMap.range (exteriorPower.map d N.subtype) := by
  have hspan : ω ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R d (M := M))) :=
    exteriorPower.ιMulti_span R d M ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ⟨⊥, Submodule.fg_bot, ⟨0, map_zero _⟩⟩ ?_ ?_ hspan
  · rintro _ ⟨v, rfl⟩
    exact ⟨Submodule.span R (Set.range v), Submodule.fg_span (Set.finite_range v),
      ⟨exteriorPower.ιMulti R d fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩, by
        rw [exteriorPower.map_apply_ιMulti]
        rfl⟩⟩
  · rintro _ _ _ _ ⟨N₁, h₁, ⟨x₁, rfl⟩⟩ ⟨N₂, h₂, ⟨x₂, rfl⟩⟩
    refine ⟨N₁ ⊔ N₂, h₁.sup h₂, ⟨exteriorPower.map d (Submodule.inclusion le_sup_left) x₁ +
      exteriorPower.map d (Submodule.inclusion le_sup_right) x₂, ?_⟩⟩
    rw [map_add, ← LinearMap.comp_apply, ← exteriorPower.map_comp, ← LinearMap.comp_apply,
      ← exteriorPower.map_comp]
    rfl
  · rintro r _ _ ⟨N, hN, ⟨x, rfl⟩⟩
    exact ⟨N, hN, ⟨r • x, map_smul _ r x⟩⟩

private theorem liftBaseChange_injective {R K N V : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup N] [Module R N]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    {f : N →ₗ[R] V} (hf : Function.Injective f) :
    Function.Injective (f.liftBaseChange K) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  have hcd : ∀ z : K ⊗[R] N, ∃ (s : R) (x : N), s ≠ 0 ∧ algebraMap R K s • z = 1 ⊗ₜ[R] x := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k n =>
      obtain ⟨⟨r, s⟩, hks⟩ := IsLocalization.surj (nonZeroDivisors R) k
      refine ⟨s, r • n, nonZeroDivisors.ne_zero s.property, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hks, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    | add _ _ ih₁ ih₂ =>
      obtain ⟨s₁, x₁, hs₁, h₁⟩ := ih₁
      obtain ⟨s₂, x₂, hs₂, h₂⟩ := ih₂
      refine ⟨s₁ * s₂, s₂ • x₁ + s₁ • x₂, mul_ne_zero hs₁ hs₂, ?_⟩
      rw [smul_add, map_mul, mul_comm (algebraMap R K s₁), mul_smul, h₁,
        mul_comm (algebraMap R K s₂), mul_smul, h₂, algebraMap_smul, algebraMap_smul,
        ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, TensorProduct.tmul_add]
  obtain ⟨s, x, hs, hst⟩ := hcd t
  have hfx : f x = 0 := by
    simpa [LinearMap.liftBaseChange_tmul, ht] using (congrArg (f.liftBaseChange K) hst).symm
  rw [hf (hfx.trans (map_zero f).symm), TensorProduct.tmul_zero] at hst
  exact (smul_eq_zero.mp hst).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hs)

/-- For any PID `R` over `F` and fraction field `K`, injectivity of
`KaehlerDifferential.map F F R K` implies injectivity of `DiffForm.mapLinear F R K d` for every
degree `d : ℕ`. -/
theorem DiffForm.mapLinear_injective_of_pid_of_kaehler_injective {F R K : Type*} [CommRing F]
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra F R] [Field K] [Algebra F K]
    [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]
    (hinj : Function.Injective (KaehlerDifferential.map F F R K)) (d : ℕ) :
    Function.Injective (DiffForm.mapLinear F R K d) := by
  classical
  have : Module.IsTorsionFree R Ω[R⁄F] := Module.IsTorsionFree.of_smul_eq_zero fun r ω h => by
    by_cases hr : r = 0
    · exact Or.inl hr
    · refine Or.inr (hinj ?_)
      have h1 := congrArg (KaehlerDifferential.map F F R K) h
      rw [map_smul, map_zero, ← algebraMap_smul K r] at h1
      exact (smul_eq_zero.mp h1).resolve_left
        ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)
  rw [injective_iff_map_eq_zero]
  intro ω hω
  obtain ⟨N, hNFG, ⟨ωN, rfl⟩⟩ := exteriorPower_exists_fg_submodule d ω
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hNFG
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := N)
  let ψ : K ⊗[R] N →ₗ[K] Ω[K⁄F] :=
    ((KaehlerDifferential.map F F R K).comp N.subtype).liftBaseChange K
  have hψ_inj : Function.Injective ψ :=
    liftBaseChange_injective (hinj.comp Subtype.val_injective)
  obtain ⟨ρ, hρ⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hψ_inj)
  have hcomp : exteriorPower.map d ψ (exteriorPower.baseChangeEquiv R N K d (1 ⊗ₜ[R] ωN)) =
      DiffForm.mapLinear F R K d (exteriorPower.map d N.subtype ωN) := by
    let L₁ : ⋀[R]^d N →ₗ[R] DiffForm F K d :=
      ((exteriorPower.map d ψ).restrictScalars R).comp
        (((exteriorPower.baseChangeEquiv R N K d).toLinearMap.restrictScalars R).comp
          (TensorProduct.mk R K (⋀[R]^d N) 1))
    have hL : L₁ = (DiffForm.mapLinear F R K d).comp (exteriorPower.map d N.subtype) :=
      semilinearMap_ext fun w => by
        change exteriorPower.map d ψ (exteriorPower.baseChangeEquiv R N K d
          (1 ⊗ₜ[R] exteriorPower.ιMulti R d w)) =
          DiffForm.mapLinear F R K d (exteriorPower.map d N.subtype (exteriorPower.ιMulti R d w))
        rw [exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul, exteriorPower.map_apply_ιMulti,
          exteriorPower.map_apply_ιMulti, DiffForm.mapLinear_ιMulti]
        exact congrArg (exteriorPower.ιMulti K d)
          (funext fun i => by simp [ψ, LinearMap.liftBaseChange_tmul])
    exact LinearMap.congr_fun hL ωN
  have htmul0 : (1 : K) ⊗ₜ[R] ωN = 0 := by
    apply (exteriorPower.baseChangeEquiv R N K d).injective
    rw [map_zero]
    have h1 := congrArg (exteriorPower.map d ρ) (hcomp.trans hω)
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hρ, exteriorPower.map_id,
      LinearMap.id_apply, map_zero] at h1
    exact h1
  let B := b.exteriorPower d
  have hωN0 : ωN = 0 := by
    rw [← B.sum_repr ωN]
    refine Finset.sum_eq_zero fun u _ => ?_
    have h1 := congrArg (fun z => (B.baseChange K).repr z u) htmul0
    simp only [Module.Basis.baseChange_repr_tmul, map_zero, zero_apply,
      Algebra.smul_def, mul_one] at h1
    rw [IsFractionRing.injective R K (h1.trans (map_zero _).symm), zero_smul]
  rw [hωN0, map_zero]

/-- For any field `F`, the canonical pushforward `DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ d` from formal
power series to Laurent series is injective. -/
theorem DiffForm.mapLinear_injective_powerSeries {F : Type*} [Field F] (d : ℕ) :
    Function.Injective (DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ d) :=
  DiffForm.mapLinear_injective_of_pid_of_kaehler_injective
    (kaehlerDifferential_map_injective_powerSeries F) d

/-- Formal power series `F⟦X⟧` over any field `F` satisfy `HasLogPoleBasis F F⟦X⟧`
[StacksProject, Tag 0FMV]. -/
instance HasLogPoleBasis.powerSeries {F : Type*} [Field F] :
    HasLogPoleBasis F F⟦X⟧ :=
  HasLogPoleBasis.of_uniformizer PowerSeries.irreducible_X
    ⟨(PowerSeries.derivative (R := F)).liftKaehlerDifferential,
      (Derivation.liftKaehlerDifferential_comp_D _ _).trans PowerSeries.derivative_X⟩
    fun d => (HasLogPoleBasis.mapLinear_injective_iff_isFractionRing F⸨X⸩ d).mp
      (DiffForm.mapLinear_injective_powerSeries d)

end PowerSeriesLogPoleBasis

/-! ### Logarithmic-pole differential forms and the exact regularity criterion (Tag 0FMU) -/

section LogDiffForms

open IsLocalRing

section RegularAndReduction

variable (F R K : Type*) [CommRing F] [CommRing R] [Algebra F R] [CommRing K] [Algebra F K]
  [Algebra R K] [IsScalarTower F R K]

/-- The `R`-submodule of regular differential `d`-forms inside `DiffForm F K d`, defined as the
range of `DiffForm.mapLinear F R K d`. -/
def regDiffForms (d : ℕ) : Submodule R (DiffForm F K d) :=
  LinearMap.range (DiffForm.mapLinear F R K d)

/-- Definitional equation for `regDiffForms F R K d`. -/
theorem regDiffForms_eq (d : ℕ) :
    regDiffForms F R K d = LinearMap.range (DiffForm.mapLinear F R K d) := by
  rw [regDiffForms]

/-- Membership in `regDiffForms F R K d` characterizes forms in the image of
`DiffForm.mapLinear F R K d`. -/
@[simp, scoped grind =]
theorem mem_regDiffForms_iff (d : ℕ) (ω : DiffForm F K d) :
    ω ∈ regDiffForms F R K d ↔ ∃ η : DiffForm F R d, DiffForm.mapLinear F R K d η = ω := by
  rw [regDiffForms_eq, LinearMap.mem_range]

/-- Every `DiffForm.mapLinear F R K d η` lies in `regDiffForms F R K d`. -/
theorem mapLinear_mem_regDiffForms (d : ℕ) (η : DiffForm F R d) :
    DiffForm.mapLinear F R K d η ∈ regDiffForms F R K d :=
  (mem_regDiffForms_iff F R K d _).mpr ⟨η, rfl⟩

end RegularAndReduction

section ReduceModMax

variable (F R : Type*) [CommRing F] [CommRing R] [IsLocalRing R] [Algebra F R]

/-- Reduction of regular `d`-forms modulo the maximal ideal of `R`:
`DiffForm.mapLinear F R (ResidueField R) d`. -/
def reduceModMax (d : ℕ) : DiffForm F R d →ₗ[R] DiffForm F (ResidueField R) d :=
  DiffForm.mapLinear F R (ResidueField R) d

/-- Definitional equation for `reduceModMax F R d`. -/
theorem reduceModMax_eq (d : ℕ) :
    reduceModMax F R d = DiffForm.mapLinear F R (ResidueField R) d := by
  rw [reduceModMax]

/-- `reduceModMax F R d` acts entrywise on pure `ιMulti` forms. -/
@[simp, scoped grind =]
theorem reduceModMax_ιMulti (d : ℕ) (v : Fin d → Ω[R⁄F]) :
    reduceModMax F R d (exteriorPower.ιMulti R d v) =
      exteriorPower.ιMulti (ResidueField R) d
        (fun i => KaehlerDifferential.map F F R (ResidueField R) (v i)) := by
  rw [reduceModMax_eq, DiffForm.mapLinear_ιMulti]

/-- `reduceModMax F R d` sends `DiffForm.wedgeD F R f` to `DiffForm.wedgeD F κ (residue R ∘ f)`. -/
@[simp, scoped grind =]
theorem reduceModMax_wedgeD {d : ℕ} (f : Fin d → R) :
    reduceModMax F R d (DiffForm.wedgeD F R f) =
      DiffForm.wedgeD F (ResidueField R) (residue R ∘ f) := by
  rw [reduceModMax_eq, DiffForm.mapLinear_wedgeD]
  rfl

/-- `reduceModMax F R d` preserves left exterior multiplication. -/
@[simp, scoped grind =]
theorem reduceModMax_wedgeLeft (d : ℕ) (ω : Ω[R⁄F]) (η : DiffForm F R d) :
    reduceModMax F R (d + 1) (wedgeLeft R Ω[R⁄F] d ω η) =
      wedgeLeft (ResidueField R) Ω[ResidueField R⁄F] d
        (KaehlerDifferential.map F F R (ResidueField R) ω) (reduceModMax F R d η) := by
  rw [reduceModMax_eq, reduceModMax_eq, DiffForm.mapLinear_wedgeLeft]

/-- `reduceModMax F R d` sends `dlogWedgeUnits F R c` to `dlogWedgeUnits F κ (residue ∘ c)`. -/
@[simp, scoped grind =]
theorem reduceModMax_dlogWedgeUnits {d : ℕ} (c : Fin d → Rˣ) :
    reduceModMax F R d (dlogWedgeUnits F R c) =
      dlogWedgeUnits F (ResidueField R)
        (fun i => Units.map (residue R : R →* ResidueField R) (c i)) := by
  rw [reduceModMax_eq, mapLinear_dlogWedgeUnits]
  rfl

/-- `reduceModMax F R d` is surjective for every `d : ℕ`. -/
theorem reduceModMax_surjective (d : ℕ) : Function.Surjective (reduceModMax F R d) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  have hspanR : Submodule.span R
      (Set.range (exteriorPower.ιMulti (ResidueField R) d (M := Ω[ResidueField R⁄F]))) = ⊤ := by
    rw [← Submodule.restrictScalars_top R (ResidueField R),
      ← exteriorPower.ιMulti_span (ResidueField R) d Ω[ResidueField R⁄F],
      Submodule.restrictScalars_span _ _ residue_surjective]
  rw [← hspanR, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  choose v hv using fun i =>
    KaehlerDifferential.map_surjective_of_surjective F F R (ResidueField R) residue_surjective (w i)
  exact ⟨exteriorPower.ιMulti R d v, (reduceModMax_ιMulti F R d v).trans (congrArg _ (funext hv))⟩

end ReduceModMax

section LogPoleSubmodule

variable (F R K : Type*) [CommRing F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra F R] [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]

/-- Logarithmic-pole `d`-forms relative to a chosen element `u : R`:
`Ω^0_{R/F}` in degree `0`, and `Ω^{d+1}_{R/F} + dlog u ∧ Ω^d_{R/F}` in degree `d + 1`
[Deligne1970, Chapter II, Section 3; StacksProject, Tag 0FMU]. -/
def logDiffFormsWith (u : R) : ∀ d : ℕ, Submodule R (DiffForm F K d)
  | 0 => regDiffForms F R K 0
  | d + 1 =>
    regDiffForms F R K (d + 1) ⊔
      (regDiffForms F R K d).map
        ((wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u))).restrictScalars R)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- `logDiffFormsWith F R K u 0 = regDiffForms F R K 0`. -/
@[simp, scoped grind =]
theorem logDiffFormsWith_zero (u : R) :
    logDiffFormsWith F R K u 0 = regDiffForms F R K 0 := by
  rw [logDiffFormsWith]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- Explicit membership criterion for `logDiffFormsWith F R K u (d + 1)`. -/
theorem mem_logDiffFormsWith_succ_iff (u : R) (d : ℕ) (ω : DiffForm F K (d + 1)) :
    ω ∈ logDiffFormsWith F R K u (d + 1) ↔
      ∃ (β : DiffForm F R (d + 1)) (θ : DiffForm F R d),
        ω = DiffForm.mapLinear F R K (d + 1) β +
          wedgeLeft K Ω[K⁄F] d
            (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ) := by
  simp only [logDiffFormsWith, Submodule.mem_sup, mem_regDiffForms_iff, Submodule.mem_map,
    LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨_, ⟨β, rfl⟩, _, ⟨_, ⟨θ, rfl⟩, rfl⟩, rfl⟩
    exact ⟨β, θ, rfl⟩
  · rintro ⟨β, θ, rfl⟩
    exact ⟨_, ⟨β, rfl⟩, _, ⟨_, ⟨θ, rfl⟩, rfl⟩, rfl⟩

/-- Changing uniformizers `u` and `v` shifts `dlogField F K (algebraMap R K u)` by the regular
form `dlog F R c` of a unit `c : Rˣ`. -/
theorem dlogField_uniformizer_shift {u v : R} (hu : Irreducible u) (hv : Irreducible v) :
    ∃ c : Rˣ, dlogField F K (algebraMap R K u) =
      KaehlerDifferential.map F F R K (dlog F R c) + dlogField F K (algebraMap R K v) := by
  obtain ⟨c, hc⟩ := IsDiscreteValuationRing.associated_of_irreducible R hv hu
  have hvK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hv.ne_zero
  have hcK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr c.ne_zero
  refine ⟨c, ?_⟩
  rw [← hc, map_mul, dlogField_mul F K hvK hcK, add_comm, kaehlerMap_dlog, ← dlogField_units]
  rfl

/-- **Uniformizer-independence of logarithmic-pole forms:** any two uniformizers `u` and `v` of `R`
define the exact same `R`-submodule `logDiffFormsWith F R K u d = logDiffFormsWith F R K v d`. -/
theorem logDiffFormsWith_eq_of_irreducible {u v : R} (hu : Irreducible u) (hv : Irreducible v)
    (d : ℕ) : logDiffFormsWith F R K u d = logDiffFormsWith F R K v d := by
  cases d with
  | zero => rw [logDiffFormsWith_zero, logDiffFormsWith_zero]
  | succ d =>
    suffices hle : ∀ {u₁ u₂ : R}, Irreducible u₁ → Irreducible u₂ →
        logDiffFormsWith F R K u₁ (d + 1) ≤ logDiffFormsWith F R K u₂ (d + 1) from
      le_antisymm (hle hu hv) (hle hv hu)
    intro u₁ u₂ hu₁ hu₂ ω hω
    rw [mem_logDiffFormsWith_succ_iff] at hω ⊢
    obtain ⟨β, θ, rfl⟩ := hω
    obtain ⟨c, hdlog⟩ := dlogField_uniformizer_shift F R K hu₁ hu₂
    refine ⟨β + wedgeLeft R Ω[R⁄F] d (dlog F R c) θ, θ, ?_⟩
    rw [hdlog, map_add, LinearMap.add_apply, map_add, DiffForm.mapLinear_wedgeLeft, add_assoc]

/-- The canonical, uniformizer-independent `R`-submodule `Ω^d_{R/F}(log) ≤ DiffForm F K d` of
differential `d`-forms with at most logarithmic poles along the maximal ideal of `R`
[Deligne1970, Chapter II, Section 3; StacksProject, Tag 0FMU]. -/
def logDiffForms (d : ℕ) : Submodule R (DiffForm F K d) :=
  logDiffFormsWith F R K (IsDiscreteValuationRing.exists_irreducible R).choose d

/-- `logDiffForms F R K d` agrees with `logDiffFormsWith F R K u d` for every uniformizer `u`. -/
theorem logDiffForms_eq_logDiffFormsWith {u : R} (hu : Irreducible u) (d : ℕ) :
    logDiffForms F R K d = logDiffFormsWith F R K u d :=
  logDiffFormsWith_eq_of_irreducible F R K
    (IsDiscreteValuationRing.exists_irreducible R).choose_spec hu d

omit [IsFractionRing R K] in
/-- In degree `0`, `logDiffForms F R K 0 = regDiffForms F R K 0`. -/
@[simp, scoped grind =]
theorem logDiffForms_zero : logDiffForms F R K 0 = regDiffForms F R K 0 := by
  rw [logDiffForms, logDiffFormsWith_zero]

omit [IsFractionRing R K] in
/-- Regular forms are contained in logarithmic-pole forms: `regDiffForms ≤ logDiffForms`. -/
theorem regDiffForms_le_logDiffForms (d : ℕ) :
    regDiffForms F R K d ≤ logDiffForms F R K d := by
  cases d with
  | zero => rw [logDiffForms_zero]
  | succ d =>
    rw [logDiffForms, logDiffFormsWith]
    exact le_sup_left

omit [IsFractionRing R K] in
/-- Every regular form `DiffForm.mapLinear F R K d β` belongs to `logDiffForms F R K d`. -/
@[simp]
theorem mapLinear_mem_logDiffForms (d : ℕ) (β : DiffForm F R d) :
    DiffForm.mapLinear F R K d β ∈ logDiffForms F R K d :=
  regDiffForms_le_logDiffForms F R K d (mapLinear_mem_regDiffForms F R K d β)

/-- Explicit membership criterion for `logDiffForms F R K (d + 1)` using any uniformizer `u`. -/
theorem mem_logDiffForms_succ_iff {u : R} (hu : Irreducible u) (d : ℕ)
    (ω : DiffForm F K (d + 1)) :
    ω ∈ logDiffForms F R K (d + 1) ↔
      ∃ (β : DiffForm F R (d + 1)) (θ : DiffForm F R d),
        ω = DiffForm.mapLinear F R K (d + 1) β +
          wedgeLeft K Ω[K⁄F] d
            (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ) := by
  rw [logDiffForms_eq_logDiffFormsWith F R K hu, mem_logDiffFormsWith_succ_iff]

/-- For any uniformizer `u` and regular `d`-form `θ`, `dlog u ∧ θ` lies in
`logDiffForms F R K (d + 1)`. -/
@[simp]
theorem dlog_wedge_mem_logDiffForms {u : R} (hu : Irreducible u) (d : ℕ) (θ : DiffForm F R d) :
    wedgeLeft K Ω[K⁄F] d
      (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ) ∈
        logDiffForms F R K (d + 1) :=
  (mem_logDiffForms_succ_iff F R K hu d _).mpr ⟨0, θ, by simp⟩

/-! ### Exact regularity criterion for `dlog u ∧ θ` -/

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem smul_dlog_wedge {u : R} (hu : Irreducible u) (d : ℕ) (θ : DiffForm F R d) :
    u • wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ) =
      DiffForm.mapLinear F R K (d + 1) (wedgeLeft R Ω[R⁄F] d (KaehlerDifferential.D F R u) θ) := by
  have huK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero
  rw [DiffForm.mapLinear_wedgeLeft, KaehlerDifferential.map_D, ← algebraMap_smul K u,
    ← LinearMap.smul_apply, ← map_smul, dlogField_eq, smul_smul, mul_inv_cancel₀ huK, one_smul]

private theorem baseChangeEquiv_tmul_wedgeLeft {R' B : Type*} [CommRing R'] [CommRing B]
    [Algebra F R'] [Algebra R' B]
    (d : ℕ) (ω : Ω[R'⁄F]) (θ : DiffForm F R' d) :
    exteriorPower.baseChangeEquiv R' Ω[R'⁄F] B (d + 1) (1 ⊗ₜ[R'] wedgeLeft R' Ω[R'⁄F] d ω θ) =
      wedgeLeft B (B ⊗[R'] Ω[R'⁄F]) d (1 ⊗ₜ[R'] ω)
        (exteriorPower.baseChangeEquiv R' Ω[R'⁄F] B d (1 ⊗ₜ[R'] θ)) := by
  let L₁ : DiffForm F R' d →ₗ[R'] ⋀[B]^(d + 1) (B ⊗[R'] Ω[R'⁄F]) :=
    ((exteriorPower.baseChangeEquiv R' Ω[R'⁄F] B (d + 1)).toLinearMap.restrictScalars R').comp
      ((TensorProduct.mk R' B (DiffForm F R' (d + 1)) 1).comp (wedgeLeft R' Ω[R'⁄F] d ω))
  let L₂ : DiffForm F R' d →ₗ[R'] ⋀[B]^(d + 1) (B ⊗[R'] Ω[R'⁄F]) :=
    ((wedgeLeft B (B ⊗[R'] Ω[R'⁄F]) d (1 ⊗ₜ[R'] ω)).restrictScalars R').comp
      (((exteriorPower.baseChangeEquiv R' Ω[R'⁄F] B d).toLinearMap.restrictScalars R').comp
        (TensorProduct.mk R' B (DiffForm F R' d) 1))
  have hL : L₁ = L₂ := semilinearMap_ext fun w => by
    simp only [L₁, L₂, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, TensorProduct.mk_apply,
      wedgeLeft_apply_ιMulti, exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul]
    exact congrArg (exteriorPower.ιMulti B (d + 1))
      (funext fun i => by cases i using Fin.cases <;> rfl)
  exact LinearMap.congr_fun hL θ

private theorem map_baseChangeEquiv_tmul_eq_reduceModMax (d : ℕ) (θ : DiffForm F R d) :
    exteriorPower.map d (KaehlerDifferential.mapBaseChange F R (ResidueField R))
        (exteriorPower.baseChangeEquiv R Ω[R⁄F] (ResidueField R) d (1 ⊗ₜ[R] θ)) =
      reduceModMax F R d θ := by
  let L₁ : DiffForm F R d →ₗ[R] DiffForm F (ResidueField R) d :=
    ((exteriorPower.map d (KaehlerDifferential.mapBaseChange F R (ResidueField R))).restrictScalars
      R).comp
      (((exteriorPower.baseChangeEquiv R Ω[R⁄F] (ResidueField R) d).toLinearMap.restrictScalars
        R).comp (TensorProduct.mk R (ResidueField R) (DiffForm F R d) 1))
  have hL : L₁ = reduceModMax F R d := semilinearMap_ext fun w => by
    change exteriorPower.map d (KaehlerDifferential.mapBaseChange F R (ResidueField R))
      (exteriorPower.baseChangeEquiv R Ω[R⁄F] (ResidueField R) d
        (1 ⊗ₜ[R] exteriorPower.ιMulti R d w)) =
      reduceModMax F R d (exteriorPower.ιMulti R d w)
    rw [exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul, exteriorPower.map_apply_ιMulti,
      reduceModMax_ιMulti]
    exact congrArg (exteriorPower.ιMulti (ResidueField R) d)
      (funext fun i => by simp [KaehlerDifferential.mapBaseChange_tmul])
  exact LinearMap.congr_fun hL θ

private theorem ker_exteriorPower_baseChange_one_tmul {R' κ : Type*} [CommRing R']
    [Field κ] [Algebra F R'] [Algebra F κ] [Algebra R' κ] [IsScalarTower F R' κ]
    (hsurj : Function.Surjective (algebraMap R' κ)) {u : R'}
    (hker : LinearMap.ker (KaehlerDifferential.mapBaseChange F R' κ) =
      Submodule.span κ {(1 : κ) ⊗ₜ[R'] KaehlerDifferential.D F R' u})
    (k : ℕ) (θ : DiffForm F R' (k + 1))
    (hx0 : exteriorPower.map (k + 1) (KaehlerDifferential.mapBaseChange F R' κ)
      (exteriorPower.baseChangeEquiv R' Ω[R'⁄F] κ (k + 1) (1 ⊗ₜ[R'] θ)) = 0) :
    ∃ α : DiffForm F R' k,
      (1 : κ) ⊗ₜ[R'] (θ - wedgeLeft R' Ω[R'⁄F] k (KaehlerDifferential.D F R' u) α) = 0 := by
  obtain ⟨y, hy⟩ := mem_range_wedgeLeft_of_exteriorPower_map_eq_zero
    (KaehlerDifferential.mapBaseChange F R' κ) hker k
    (exteriorPower.baseChangeEquiv R' Ω[R'⁄F] κ (k + 1) (1 ⊗ₜ[R'] θ)) hx0
  obtain ⟨α, hα⟩ := TensorProduct.mk_surjective _ _ _ hsurj
    ((exteriorPower.baseChangeEquiv R' Ω[R'⁄F] κ k).symm y)
  refine ⟨α, (exteriorPower.baseChangeEquiv R' Ω[R'⁄F] κ (k + 1)).injective ?_⟩
  rw [TensorProduct.tmul_sub, map_sub, baseChangeEquiv_tmul_wedgeLeft,
    show (1 : κ) ⊗ₜ[R'] α = (exteriorPower.baseChangeEquiv R' Ω[R'⁄F] κ k).symm y from hα,
    LinearEquiv.apply_symm_apply, hy, map_zero, sub_self]

/-- Unconditional direction of the regularity criterion: for any DVR `R`, uniformizer `u`, and
regular `d`-form `θ` with `reduceModMax F R d θ = 0`, the logarithmic wedge `dlog u ∧ θ` is
regular (lies in `regDiffForms F R K (d + 1)`). -/
theorem dlog_wedge_mem_regDiffForms_of_reduceModMax_eq_zero {u : R} (hu : Irreducible u)
    (d : ℕ) (θ : DiffForm F R d) (hθ : reduceModMax F R d θ = 0) :
    wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ) ∈
      regDiffForms F R K (d + 1) := by
  let π := KaehlerDifferential.mapBaseChange F R (ResidueField R)
  have hx0 : exteriorPower.map d π
      (exteriorPower.baseChangeEquiv R Ω[R⁄F] (ResidueField R) d (1 ⊗ₜ[R] θ)) = 0 := by
    rw [map_baseChangeEquiv_tmul_eq_reduceModMax F R d θ, hθ]
  cases d with
  | zero =>
    have hz : exteriorPower.baseChangeEquiv R Ω[R⁄F] (ResidueField R) 0 (1 ⊗ₜ[R] θ) = 0 := by
      apply (exteriorPower.zeroEquiv (ResidueField R) (ResidueField R ⊗[R] Ω[R⁄F])).injective
      have hnat := LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality π)
        (exteriorPower.baseChangeEquiv R Ω[R⁄F] (ResidueField R) 0 (1 ⊗ₜ[R] θ))
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, hx0,
        map_zero] at hnat
      exact hnat.symm.trans (map_zero _).symm
    have hθ_mem : θ ∈ Ideal.span {u} • (⊤ : Submodule R (DiffForm F R 0)) := by
      rw [← hu.maximalIdeal_eq, ← LinearMap.ker_tensorProductMk]
      exact (exteriorPower.baseChangeEquiv R Ω[R⁄F] (ResidueField R) 0).injective
        (hz.trans (map_zero _).symm)
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hθ_mem
    obtain ⟨β, -, rfl⟩ := hθ_mem
    exact ⟨wedgeLeft R Ω[R⁄F] 0 (KaehlerDifferential.D F R u) β, by
      rw [map_smul, ← algebraMap_smul K u, map_smul, algebraMap_smul K u,
        smul_dlog_wedge F R K hu 0 β]⟩
  | succ k =>
    obtain ⟨α, h1⟩ := ker_exteriorPower_baseChange_one_tmul (F := F) (R' := R)
      (κ := ResidueField R) residue_surjective
      (ker_mapBaseChange_residueField (F' := F) hu) k θ hx0
    have hθ_mem : θ - wedgeLeft R Ω[R⁄F] k (KaehlerDifferential.D F R u) α ∈
        Ideal.span {u} • (⊤ : Submodule R (DiffForm F R (k + 1))) := by
      rw [← hu.maximalIdeal_eq, ← LinearMap.ker_tensorProductMk]
      exact h1
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hθ_mem
    obtain ⟨β, -, hβ⟩ := hθ_mem
    have hθ_eq : θ = wedgeLeft R Ω[R⁄F] k (KaehlerDifferential.D F R u) α + u • β :=
      eq_add_of_sub_eq' hβ.symm
    refine ⟨wedgeLeft R Ω[R⁄F] (k + 1) (KaehlerDifferential.D F R u) β, ?_⟩
    rw [hθ_eq, map_add, map_smul, map_add, ← algebraMap_smul K u, map_smul, algebraMap_smul K u,
      smul_dlog_wedge F R K hu (k + 1) β, dlogField_eq, map_smul, LinearMap.smul_apply,
      DiffForm.mapLinear_wedgeLeft F R K k, KaehlerDifferential.map_D,
      wedgeLeft_self_wedgeLeft, smul_zero, zero_add]

/-- **Exact regularity criterion:** under `HasLogPoleBasis F R`, for any uniformizer `u` of `R`
and any regular `d`-form `θ : DiffForm F R d`, the logarithmic wedge `dlog u ∧ θ` is regular (lies
in `regDiffForms F R K (d + 1)`) if and only if `reduceModMax F R d θ = 0` in
`DiffForm F (ResidueField R) d`. -/
theorem dlog_wedge_mem_regDiffForms_iff [HasLogPoleBasis F R] {u : R} (hu : Irreducible u)
    (d : ℕ) (θ : DiffForm F R d) :
    wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ) ∈
      regDiffForms F R K (d + 1) ↔ reduceModMax F R d θ = 0 := by
  refine ⟨fun hreg => ?_, dlog_wedge_mem_regDiffForms_of_reduceModMax_eq_zero F R K hu d θ⟩
  obtain ⟨η, hη⟩ := (mem_regDiffForms_iff F R K (d + 1) _).mp hreg
  have heqR : wedgeLeft R Ω[R⁄F] d (KaehlerDifferential.D F R u) θ = u • η :=
    HasLogPoleBasis.mapLinear_injective_of_isFractionRing (F := F) (R := R) K (d + 1)
      (by rw [map_smul, hη, smul_dlog_wedge F R K hu d θ])
  let κ := ResidueField R
  let V := κ ⊗[R] Ω[R⁄F]
  let π : V →ₗ[κ] Ω[κ⁄F] := KaehlerDifferential.mapBaseChange F R κ
  let v₀ : V := 1 ⊗ₜ[R] KaehlerDifferential.D F R u
  obtain ⟨f, hf⟩ := HasLogPoleBasis.exists_retraction (F := F) hu
  let φ : Module.Dual κ V := ((Algebra.linearMap R κ).comp f).liftBaseChange κ
  have hφv₀ : φ v₀ = 1 := by
    rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, hf, Algebra.linearMap_apply, map_one,
      smul_eq_mul, mul_one]
  have hru : residue R u = 0 :=
    (residue_eq_zero_iff u).mpr (hu.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self u)
  have hzero : wedgeLeft κ V d v₀ (exteriorPower.baseChangeEquiv R Ω[R⁄F] κ d (1 ⊗ₜ[R] θ)) = 0 := by
    rw [← baseChangeEquiv_tmul_wedgeLeft, heqR, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← Algebra.algebraMap_eq_smul_one, ResidueField.algebraMap_eq, hru,
      TensorProduct.zero_tmul, map_zero]
  rw [← map_baseChangeEquiv_tmul_eq_reduceModMax F R d θ]
  have hπv₀ : π v₀ = 0 := by
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
      ResidueField.algebraMap_eq, hru, map_zero]
  cases d with
  | zero =>
    have hc := congrArg (contractDual κ V 0 φ) hzero
    rw [contractDual_wedgeLeft_zero, hφv₀, one_smul, map_zero] at hc
    rw [hc, map_zero]
  | succ k =>
    have hc := congrArg (contractDual κ V (k + 1) φ) hzero
    rw [contractDual_wedgeLeft_succ, hφv₀, one_smul, map_zero, sub_eq_zero] at hc
    rw [hc]
    let M₁ : ⋀[κ]^k V →ₗ[κ] ⋀[κ]^(k + 1) Ω[κ⁄F] :=
      (exteriorPower.map (k + 1) π).comp (wedgeLeft κ V k v₀)
    have hM : M₁ = 0 := semilinearMap_ext fun w => by
      simp only [M₁, LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply,
        wedgeLeft_apply_ιMulti, exteriorPower.map_apply_ιMulti]
      exact (exteriorPower.ιMulti κ (k + 1)).map_coord_zero 0 (by simp [hπv₀])
    exact LinearMap.congr_fun hM _

end LogPoleSubmodule

end LogDiffForms

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

open scoped PowerSeries LaurentSeries

/-- Non-vacuity: `HasLogPoleBasis ℚ ℚ⟦X⟧`, with `dlog X` logarithmic and non-regular in `ℚ⸨X⸩`. -/
private example :
    let ω := wedgeLeft ℚ⸨X⸩ Ω[ℚ⸨X⸩⁄ℚ] 0 (dlogField ℚ ℚ⸨X⸩ (algebraMap ℚ⟦X⟧ ℚ⸨X⸩ PowerSeries.X))
      (DiffForm.mapLinear ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0 (exteriorPower.ιMulti ℚ⟦X⟧ 0 Fin.elim0))
    ω ∈ logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 1 ∧ ω ∉ regDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 1 := by
  refine ⟨dlog_wedge_mem_logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ PowerSeries.irreducible_X 0 _, fun hreg => ?_⟩
  have h0 := (dlog_wedge_mem_regDiffForms_iff ℚ ℚ⟦X⟧ ℚ⸨X⸩ PowerSeries.irreducible_X 0 _).mp hreg
  have h1 := congrArg (exteriorPower.zeroEquiv (IsLocalRing.ResidueField ℚ⟦X⟧)
    Ω[IsLocalRing.ResidueField ℚ⟦X⟧⁄ℚ]) h0
  rw [reduceModMax_ιMulti, map_zero, exteriorPower.zeroEquiv_ιMulti] at h1
  exact one_ne_zero h1

/-- Boundary witness (`d = 0`): `logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0 = regDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0`. -/
private example : logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0 = regDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0 :=
  logDiffForms_zero ℚ ℚ⟦X⟧ ℚ⸨X⸩

/-- Typeclass witness: `[Algebra.EssFiniteType F R]` synthesizes `HasLogPoleBasis F R` directly via
`HasLogPoleBasis.of_finite_kaehlerDifferential`. -/
private example {F R : Type*} [Field F] [CharZero F] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra F R] [Algebra.EssFiniteType F R] :
    HasLogPoleBasis F R :=
  inferInstance

end Witnesses

end Cslib.ForMathlib.KaehlerForms
