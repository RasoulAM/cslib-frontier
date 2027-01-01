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
public import CslibFrontier.Foundations.RingTheory.KaehlerForms.LogPoles
public import CslibFrontier.Init
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.FinCases

/-!
# Degreewise DVR Poincaré Residue Map, Exact Sequence, and Logarithmic Wedge Formula

This module develops an **independent algebraic degreewise DVR formulation** of the Poincaré
residue map and residue sequence over a discrete valuation ring `R` over a base ring `F` equipped
with `HasLogPoleBasis F R`, with fraction field `K` and residue field `κ = ResidueField R`.

For each degree `d : ℕ`, we construct the degreewise `R`-linear maps
`regToLogDiffForms F R K (d + 1) : DiffForm F R (d + 1) →ₗ[R] logDiffForms F R K (d + 1)` and
`poincareResidue F R K d : logDiffForms F R K (d + 1) →ₗ[R] DiffForm F (ResidueField R) d`,
prove well-definedness and uniformizer-independence of `poincareResidue`, and establish degreewise
short exactness of
`0 → DiffForm F R (d + 1) → logDiffForms F R K (d + 1) → DiffForm F (ResidueField R) d → 0`
(`regToLogDiffForms_injective`, `ker_poincareResidue`, `exact_regToLogDiffForms_poincareResidue`,
and `poincareResidue_surjective`).

## Scope and relation to the literature

This module formalizes only the local algebraic DVR setting degree by degree under
`HasLogPoleBasis F R`: every map and exactness theorem proved here operates on single-degree
`R`-modules of Kähler differential forms (`DiffForm` and `logDiffForms`). No de Rham exterior
differential, cochain complex of logarithmic differential forms, or scheme-level short exact
sequence of complexes is constructed or claimed here. Classical scheme- and complexes-level
treatments of logarithmic de Rham complexes and the Poincaré residue exact sequence in
[Deligne1970, Chapter II, Section 3.7] and
[StacksProject, Section 50.15, Tag 0FMW (Lemma 50.15.2)] are cited strictly as background
mathematical credit and inspiration, not as claimed formal source endpoints registered by this
module.

We also prove the multivariate logarithmic wedge residue formula with its three corollaries
(degree-1 valuation, single-pole reduction, and unit vanishing), and a one-variable Laurent-series
compatibility bridge over `F⟦X⟧ ⊂ F⸨X⸩` identifying `poincareResidue` with the classical
`X⁻¹`-coefficient residue (background credit: J. Tate, *Residues of differentials on curves*, 1968;
compatible with `CslibFrontier/Foundations/RingTheory/LaurentSeries/Cartier.lean`).

## Main definitions

* `Cslib.ForMathlib.KaehlerForms.dvrOrder`, `dvrUnitPartWith`: `ℤ`-valued order and unit factor.
* `Cslib.ForMathlib.KaehlerForms.poincareResidueWith`, `poincareResidue`: degreewise DVR Poincaré
  residue `R`-linear maps.
* `Cslib.ForMathlib.KaehlerForms.regToLogDiffForms`: degreewise `R`-linear inclusion of regular
  forms into log-pole forms.
* `Cslib.ForMathlib.KaehlerForms.powerSeriesResidueFieldEquiv`, `laurentDiffOne`: residue-field
  equivalence `ResidueField F⟦X⟧ ≃ₐ[F] F` and the Laurent `1`-form `g dX`.

## Main results

* `poincareResidueWith_eq_of_irreducible`: uniformizer-independence of `poincareResidueWith`.
* `regToLogDiffForms_injective`, `exact_regToLogDiffForms_poincareResidue`,
  `ker_poincareResidue`, `poincareResidue_surjective`: degreewise short exactness of the DVR
  residue sequence under `HasLogPoleBasis F R` (degreewise `R`-linear maps only; distinct from the
  complexes-level scheme statement in Stacks Project Tag 0FMW).
* `dlogWedge_mul_zpow`, `dlogWedge_mem_logDiffForms`, `poincareResidue_dlogWedge_mul_zpow`,
  `poincareResidue_dlogWedge`, `poincareResidue_dlogWedge_one`,
  `poincareResidue_dlogWedge_single_pole`, `poincareResidue_dlogWedge_units`:
  multivariate logarithmic wedge residue formula and corollaries.
* `laurentDiffOne_mem_logDiffForms_iff`, `laurentDiffOne_mem_logDiffForms_iff_le_orderTop`,
  `poincareResidue_laurentDiffOne_eq_coeff_neg_one`, `dvrOrder_laurentSeries_eq_order`,
  `poincareResidue_dlogWedge_laurentSeries_eq_order`, `coeff_neg_one_derivative_div_eq_order`:
  one-variable Laurent-series compatibility bridge.

## References

Background mathematical credit and inspiration (not claimed formal source endpoints):

* [P. Deligne, *Equations Différentielles à Points Singuliers Réguliers*, LNM 163,
  Chapter II, Section 3.7][Deligne1970] (background credit for the complexes-level logarithmic de
  Rham residue sequence; this module gives an independent degreewise algebraic DVR formulation).
* [The Stacks project authors, *The Stacks project*, Section 50.15
  (Tags 0FMU, 0FMV, 0FMW)][StacksProject] (background credit; Lemma 50.15.2 / Tag 0FMW states a
  short exact sequence of complexes on schemes, whereas this module proves degreewise `R`-linear
  short exactness over a DVR with `HasLogPoleBasis F R`).
* [Z. Guo, *Deterministic Depth-4 Polynomial Identity Testing I: Logarithmic Differentials and
  Residues*, ECCC TR26-377 (unrefereed motivating preprint)][Guo2026DepthFourPIT]
* J. Tate, *Residues of differentials on curves*, Ann. Sci. Éc. Norm. Supér. (4) 1 (1968),
  149-159 (background credit for the classical one-variable Laurent-series residue bridge).

In-repo compatibility and imports:

* Classical `coeff (-1)` Laurent-series residue compatibility noted alongside
  `CslibFrontier/Foundations/RingTheory/LaurentSeries/Cartier.lean` (by Vincent Liew),
  without modifying or importing `LaurentSeries/*`.
* Direct in-repo exterior-power imports by Abdulrahman Diaa:
  `CslibFrontier/Foundations/LinearAlgebra/ExteriorPower/Contraction.lean`
  (`wedgeLeft`, `wedgeLeft_apply_ιMulti`, `wedgeLeft_self_wedgeLeft`).
* Direct in-repo Kähler-form imports by Samuel Schlesinger:
  `CslibFrontier/Foundations/RingTheory/KaehlerForms/Basic.lean`,
  `CslibFrontier/Foundations/RingTheory/KaehlerForms/Logarithmic.lean`, and
  `CslibFrontier/Foundations/RingTheory/KaehlerForms/LogPoles.lean`.
-/

public section

noncomputable section

open scoped BigOperators
open Cslib.ForMathlib.ExteriorPower

namespace Cslib.ForMathlib.KaehlerForms

/-! ### DVR integer valuation and unit-part factorization -/

section DVRValuation

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem algebraMap_units_zpow (c : Rˣ) (k : ℤ) :
    algebraMap R K ((c ^ k : Rˣ) : R) = algebraMap R K (c : R) ^ k := by
  change ((Units.map (algebraMap R K : R →* K) (c ^ k) : Kˣ) : K) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem exists_unit_mul_zpow {u : R} (hu : Irreducible u) {x : K} (hx : x ≠ 0) :
    ∃ (n : ℤ) (c : Rˣ), algebraMap R K (c : R) * algebraMap R K u ^ n = x := by
  obtain ⟨n, c, hc⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hu hx
  exact ⟨n, c, by rw [hc, Units.smul_def, Algebra.smul_def]⟩

/-- Uniqueness of the integer exponent in a DVR uniformizer factorization `c * u ^ n` in `K`,
uniformly across any two uniformizers `u` and `v` of `R`. -/
theorem eq_of_unit_mul_zpow_eq {u v : R} (hu : Irreducible u) (hv : Irreducible v)
    (c₁ c₂ : Rˣ) (n₁ n₂ : ℤ)
    (h : algebraMap R K (c₁ : R) * algebraMap R K u ^ n₁ =
      algebraMap R K (c₂ : R) * algebraMap R K v ^ n₂) :
    n₁ = n₂ := by
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible R hu hv
  have huK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero
  let c₂' : Rˣ := c₂ * w ^ n₂
  have hsame : algebraMap R K (c₁ : R) * algebraMap R K u ^ n₁ =
      algebraMap R K (c₂' : R) * algebraMap R K u ^ n₂ := by
    rw [h, ← hw, map_mul, mul_zpow, ← mul_assoc, Units.val_mul, map_mul, algebraMap_units_zpow,
      mul_right_comm]
  let k : ℕ := max (-n₁).toNat (-n₂).toNat
  let m₁ : ℕ := (n₁ + k).toNat
  let m₂ : ℕ := (n₂ + k).toNat
  have hm₁ : (m₁ : ℤ) = n₁ + k := Int.toNat_of_nonneg (by omega)
  have hm₂ : (m₂ : ℤ) = n₂ + k := Int.toNat_of_nonneg (by omega)
  have hmul : algebraMap R K ((c₁ : R) * u ^ m₁) = algebraMap R K ((c₂' : R) * u ^ m₂) := by
    have h1 := congrArg (· * algebraMap R K u ^ (k : ℤ)) hsame
    rw [mul_assoc, mul_assoc, ← zpow_add₀ huK, ← zpow_add₀ huK, ← hm₁, ← hm₂, zpow_natCast,
      zpow_natCast] at h1
    simpa [map_mul, map_pow] using h1
  have hm := IsDiscreteValuationRing.unit_mul_pow_congr_pow hu hu c₁ c₂' m₁ m₂
    (IsFractionRing.injective R K hmul)
  omega

open Classical in
/-- The canonical `ℤ`-valued order (discrete valuation) on the fraction field `K` of a DVR `R`,
totalized to `0` at `x = 0`. -/
def dvrOrder (x : K) : ℤ :=
  if hx : x = 0 then 0
  else
    (exists_unit_mul_zpow R K (IsDiscreteValuationRing.exists_irreducible R).choose_spec hx).choose

open Classical in
/-- The unit factor `c : Rˣ` of `x : K` relative to a uniformizer `u : R`, satisfying
`algebraMap R K c * (algebraMap R K u) ^ (dvrOrder R K x) = x` for `x ≠ 0` (and `1` at `0`). -/
def dvrUnitPartWith {u : R} (hu : Irreducible u) (x : K) : Rˣ :=
  if hx : x = 0 then 1
  else (exists_unit_mul_zpow R K hu hx).choose_spec.choose

/-- `dvrOrder R K 0 = 0` (totalized boundary value). -/
@[simp, scoped grind =]
theorem dvrOrder_zero : dvrOrder R K 0 = 0 := dite_eq_left rfl

/-- `dvrUnitPartWith R K hu 0 = 1` (totalized boundary value). -/
@[simp, scoped grind =]
theorem dvrUnitPartWith_zero {u : R} (hu : Irreducible u) : dvrUnitPartWith R K hu 0 = 1 :=
  dite_eq_left rfl

/-- Characterization of `dvrOrder R K x` from any uniformizer factorization `c * u ^ n = x`. -/
theorem dvrOrder_eq_of_eq_mul_zpow {u : R} (hu : Irreducible u) (c : Rˣ) (n : ℤ) {x : K}
    (hx : algebraMap R K (c : R) * algebraMap R K u ^ n = x) : dvrOrder R K x = n := by
  have hxne : x ≠ 0 := hx ▸ mul_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr c.ne_zero)
    (zpow_ne_zero n ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero))
  rw [dvrOrder, dite_eq_right hxne]
  have hspec := (exists_unit_mul_zpow R K
    (IsDiscreteValuationRing.exists_irreducible R).choose_spec hxne).choose_spec
  exact eq_of_unit_mul_zpow_eq R K (IsDiscreteValuationRing.exists_irreducible R).choose_spec hu
    hspec.choose c _ n (hspec.choose_spec.trans hx.symm)

/-- Factorization identity `algebraMap R K (dvrUnitPartWith R K hu x) * u ^ (dvrOrder R K x) = x`
for every nonzero `x : K`. -/
theorem dvrUnitPartWith_mul_zpow {u : R} (hu : Irreducible u) {x : K} (hx : x ≠ 0) :
    algebraMap R K (dvrUnitPartWith R K hu x : R) * algebraMap R K u ^ dvrOrder R K x = x := by
  rw [dvrUnitPartWith, dite_eq_right hx]
  have hspec := (exists_unit_mul_zpow R K hu hx).choose_spec.choose_spec
  rw [dvrOrder_eq_of_eq_mul_zpow R K hu _ _ hspec]
  exact hspec

/-- Characterization of `dvrUnitPartWith R K hu x` from `c * u ^ n = x`. -/
theorem dvrUnitPartWith_eq_of_eq_mul_zpow {u : R} (hu : Irreducible u) (c : Rˣ) (n : ℤ) {x : K}
    (hx : algebraMap R K (c : R) * algebraMap R K u ^ n = x) : dvrUnitPartWith R K hu x = c := by
  have huK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero
  have hfac := dvrUnitPartWith_mul_zpow R K hu (hx ▸ mul_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr c.ne_zero) (zpow_ne_zero n huK))
  rw [dvrOrder_eq_of_eq_mul_zpow R K hu c n hx] at hfac
  exact Units.ext (IsFractionRing.injective R K
    (mul_right_cancel₀ (zpow_ne_zero n huK) (hfac.trans hx.symm)))

/-- `dvrOrder R K (c * u ^ n) = n` for any uniformizer `u`, unit `c : Rˣ`, and `n : ℤ`. -/
@[simp, scoped grind =]
theorem dvrOrder_unit_mul_zpow {u : R} (hu : Irreducible u) (c : Rˣ) (n : ℤ) :
    dvrOrder R K (algebraMap R K (c : R) * algebraMap R K u ^ n) = n :=
  dvrOrder_eq_of_eq_mul_zpow R K hu c n rfl

/-- `dvrUnitPartWith R K hu (c * u ^ n) = c` for any uniformizer `u`, unit `c : Rˣ`, `n : ℤ`. -/
@[simp, scoped grind =]
theorem dvrUnitPartWith_unit_mul_zpow {u : R} (hu : Irreducible u) (c : Rˣ) (n : ℤ) :
    dvrUnitPartWith R K hu (algebraMap R K (c : R) * algebraMap R K u ^ n) = c :=
  dvrUnitPartWith_eq_of_eq_mul_zpow R K hu c n rfl

/-- `dvrOrder R K 1 = 0`. -/
@[simp, scoped grind =]
theorem dvrOrder_one : dvrOrder R K 1 = 0 :=
  let ⟨_, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  dvrOrder_eq_of_eq_mul_zpow R K hu 1 0 (by simp)

/-- Every unit of `R` has `dvrOrder` equal to `0`. -/
@[simp, scoped grind =]
theorem dvrOrder_algebraMap_unit (c : Rˣ) : dvrOrder R K (algebraMap R K (c : R)) = 0 :=
  let ⟨_, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  dvrOrder_eq_of_eq_mul_zpow R K hu c 0 (by simp)

/-- Every unit of `R` is its own unit part under `dvrUnitPartWith`. -/
@[simp, scoped grind =]
theorem dvrUnitPartWith_algebraMap_unit {u : R} (hu : Irreducible u) (c : Rˣ) :
    dvrUnitPartWith R K hu (algebraMap R K (c : R)) = c :=
  dvrUnitPartWith_eq_of_eq_mul_zpow R K hu c 0 (by simp)

/-- Every uniformizer `u` of `R` has `dvrOrder` equal to `1`. -/
@[simp, scoped grind =]
theorem dvrOrder_uniformizer {u : R} (hu : Irreducible u) : dvrOrder R K (algebraMap R K u) = 1 :=
  dvrOrder_eq_of_eq_mul_zpow R K hu 1 1 (by simp)

/-- `dvrUnitPartWith R K hu (algebraMap R K u) = 1`. -/
@[simp, scoped grind =]
theorem dvrUnitPartWith_uniformizer {u : R} (hu : Irreducible u) :
    dvrUnitPartWith R K hu (algebraMap R K u) = 1 :=
  dvrUnitPartWith_eq_of_eq_mul_zpow R K hu 1 1 (by simp)

/-- Multiplicativity of `dvrOrder` on nonzero elements of `K`. -/
theorem dvrOrder_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dvrOrder R K (x * y) = dvrOrder R K x + dvrOrder R K y := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  have huK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero
  refine dvrOrder_eq_of_eq_mul_zpow R K hu
    (dvrUnitPartWith R K hu x * dvrUnitPartWith R K hu y) (dvrOrder R K x + dvrOrder R K y) ?_
  rw [Units.val_mul, map_mul, zpow_add₀ huK, mul_mul_mul_comm,
    dvrUnitPartWith_mul_zpow R K hu hx, dvrUnitPartWith_mul_zpow R K hu hy]

/-- `dvrOrder R K (x ^ k) = k * dvrOrder R K x` unconditionally for every `k : ℤ`. -/
@[simp, scoped grind =]
theorem dvrOrder_zpow (x : K) (k : ℤ) : dvrOrder R K (x ^ k) = k * dvrOrder R K x := by
  by_cases hx : x = 0
  · subst hx
    by_cases hk : k = 0 <;> simp [hk, zero_zpow]
  · obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
    refine dvrOrder_eq_of_eq_mul_zpow R K hu (dvrUnitPartWith R K hu x ^ k) (k * dvrOrder R K x) ?_
    conv_rhs => rw [← dvrUnitPartWith_mul_zpow R K hu hx]
    rw [mul_zpow, ← zpow_mul, mul_comm (dvrOrder R K x) k, algebraMap_units_zpow]

/-- `dvrOrder R K x⁻¹ = -dvrOrder R K x` unconditionally (including at `x = 0`). -/
@[simp, scoped grind =]
theorem dvrOrder_inv (x : K) : dvrOrder R K x⁻¹ = -dvrOrder R K x := by
  simpa using dvrOrder_zpow R K x (-1)

/-- `dvrOrder R K (x ^ n) = n * dvrOrder R K x` unconditionally for every `n : ℕ`. -/
@[simp, scoped grind =]
theorem dvrOrder_pow (x : K) (n : ℕ) : dvrOrder R K (x ^ n) = n * dvrOrder R K x := by
  rw [← zpow_natCast, dvrOrder_zpow]

end DVRValuation

/-! ### Degreewise canonical Poincaré residue map -/

section PoincareResidueMap

open IsLocalRing

variable (F R K : Type*) [CommRing F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra F R] [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]
  [HasLogPoleBasis F R]

/-- Well-definedness of the residue component `reduceModMax F R d θ` for any two decompositions
`β₁ + dlog u ∧ θ₁ = β₂ + dlog u ∧ θ₂` in `DiffForm F K (d + 1)`. -/
theorem reduceModMax_eq_of_add_dlog_wedge_eq {u : R} (hu : Irreducible u) (d : ℕ)
    (β₁ β₂ : DiffForm F R (d + 1)) (θ₁ θ₂ : DiffForm F R d)
    (heq : DiffForm.mapLinear F R K (d + 1) β₁ +
        wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ₁) =
      DiffForm.mapLinear F R K (d + 1) β₂ +
        wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ₂)) :
    reduceModMax F R d θ₁ = reduceModMax F R d θ₂ := by
  have hsub : wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u))
      (DiffForm.mapLinear F R K d (θ₁ - θ₂)) = DiffForm.mapLinear F R K (d + 1) (β₂ - β₁) := by
    rw [map_sub, map_sub, map_sub, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
    exact (add_comm _ _).trans heq
  have h0 := (dlog_wedge_mem_regDiffForms_iff F R K hu d (θ₁ - θ₂)).mp
    (hsub.symm ▸ mapLinear_mem_regDiffForms F R K (d + 1) (β₂ - β₁))
  rwa [map_sub, sub_eq_zero] at h0

private theorem poincareResidueWith_fun_eq {u : R} (hu : Irreducible u) (d : ℕ)
    {ω : DiffForm F K (d + 1)} (hω : ω ∈ logDiffForms F R K (d + 1))
    (β : DiffForm F R (d + 1)) (θ : DiffForm F R d)
    (heq : ω = DiffForm.mapLinear F R K (d + 1) β +
      wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ)) :
    reduceModMax F R d ((mem_logDiffForms_succ_iff F R K hu d ω).mp hω).choose_spec.choose =
      reduceModMax F R d θ :=
  reduceModMax_eq_of_add_dlog_wedge_eq F R K hu d _ β _ θ
    (((mem_logDiffForms_succ_iff F R K hu d ω).mp hω).choose_spec.choose_spec.symm.trans heq)

/-- Independent degreewise DVR Poincaré residue `R`-linear map
`logDiffForms F R K (d + 1) →ₗ[R] DiffForm F (ResidueField R) d` relative to a chosen uniformizer
`u` under `HasLogPoleBasis F R`, sending `β + dlog u ∧ θ ↦ reduceModMax F R d θ`. This is a
single-degree `R`-linear map over a DVR (no exterior differential or complex structure);
background credit: [Deligne1970, Chapter II, Section 3.7; StacksProject, Tag 0FMW]. -/
def poincareResidueWith {u : R} (hu : Irreducible u) (d : ℕ) :
    logDiffForms F R K (d + 1) →ₗ[R] DiffForm F (ResidueField R) d where
  toFun ω := reduceModMax F R d
    ((mem_logDiffForms_succ_iff F R K hu d ω.val).mp ω.property).choose_spec.choose
  map_add' ω₁ ω₂ := by
    obtain ⟨β₁, θ₁, h₁⟩ := (mem_logDiffForms_succ_iff F R K hu d ω₁.val).mp ω₁.property
    obtain ⟨β₂, θ₂, h₂⟩ := (mem_logDiffForms_succ_iff F R K hu d ω₂.val).mp ω₂.property
    have hsum : (ω₁ + ω₂).val = DiffForm.mapLinear F R K (d + 1) (β₁ + β₂) +
        wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u))
          (DiffForm.mapLinear F R K d (θ₁ + θ₂)) := by
      change ω₁.val + ω₂.val = _
      rw [h₁, h₂, map_add, map_add, map_add]
      abel
    rw [poincareResidueWith_fun_eq F R K hu d ω₁.property β₁ θ₁ h₁,
      poincareResidueWith_fun_eq F R K hu d ω₂.property β₂ θ₂ h₂,
      poincareResidueWith_fun_eq F R K hu d (ω₁ + ω₂).property (β₁ + β₂) (θ₁ + θ₂) hsum, map_add]
  map_smul' r ω := by
    obtain ⟨β, θ, h⟩ := (mem_logDiffForms_succ_iff F R K hu d ω.val).mp ω.property
    have hsm : (r • ω).val = DiffForm.mapLinear F R K (d + 1) (r • β) +
        wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u))
          (DiffForm.mapLinear F R K d (r • θ)) := by
      change r • ω.val = _
      rw [h, smul_add, ← map_smul, ← algebraMap_smul K r (wedgeLeft _ _ _ _ _), ← map_smul,
        algebraMap_smul K r, ← map_smul]
    rw [RingHom.id_apply, poincareResidueWith_fun_eq F R K hu d ω.property β θ h,
      poincareResidueWith_fun_eq F R K hu d (r • ω).property (r • β) (r • θ) hsm, map_smul]

/-- Evaluation formula for `poincareResidueWith F R K hu d` on `β + dlog u ∧ θ`. -/
theorem poincareResidueWith_apply_add_dlog_wedge {u : R} (hu : Irreducible u) (d : ℕ)
    (β : DiffForm F R (d + 1)) (θ : DiffForm F R d)
    (hmem : DiffForm.mapLinear F R K (d + 1) β +
      wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ) ∈
        logDiffForms F R K (d + 1)) :
    poincareResidueWith F R K hu d ⟨_, hmem⟩ = reduceModMax F R d θ :=
  poincareResidueWith_fun_eq F R K hu d hmem β θ rfl

/-- **Uniformizer-independence of the Poincaré residue map:** any two uniformizers `u` and `v` of
`R` define the exact same `R`-linear map `poincareResidueWith F R K hu d = poincareResidueWith F R K
hv d`. -/
theorem poincareResidueWith_eq_of_irreducible {u v : R} (hu : Irreducible u) (hv : Irreducible v)
    (d : ℕ) : poincareResidueWith F R K hu d = poincareResidueWith F R K hv d := by
  refine LinearMap.ext fun ω => ?_
  obtain ⟨β, θ, hω⟩ := (mem_logDiffForms_succ_iff F R K hu d ω.val).mp ω.property
  obtain ⟨c, hdlog⟩ := dlogField_uniformizer_shift F R K hu hv
  have hωv : ω.val = DiffForm.mapLinear F R K (d + 1) (β + wedgeLeft R Ω[R⁄F] d (dlog F R c) θ) +
      wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K v)) (DiffForm.mapLinear F R K d θ) := by
    rw [hω, hdlog, map_add, LinearMap.add_apply, map_add, DiffForm.mapLinear_wedgeLeft, add_assoc]
  exact (poincareResidueWith_fun_eq F R K hu d ω.property β θ hω).trans
    (poincareResidueWith_fun_eq F R K hv d ω.property _ θ hωv).symm

/-- The canonical, uniformizer-independent degreewise DVR Poincaré residue `R`-linear map
`logDiffForms F R K (d + 1) →ₗ[R] DiffForm F (ResidueField R) d` under `HasLogPoleBasis F R`.
Unlike the scheme- and complexes-level residue morphism in [Deligne1970, Chapter II, Section 3.7]
and [StacksProject, Tag 0FMW (Lemma 50.15.2)] (cited here strictly as background credit), this
declaration constructs an independent degreewise `R`-linear map over a DVR with no de Rham
differential or complex structure. -/
def poincareResidue (d : ℕ) :
    logDiffForms F R K (d + 1) →ₗ[R] DiffForm F (ResidueField R) d :=
  poincareResidueWith F R K (IsDiscreteValuationRing.exists_irreducible R).choose_spec d

/-- `poincareResidue F R K d` agrees with `poincareResidueWith F R K hu d` for every uniformizer
`u` of `R`. -/
theorem poincareResidue_eq_poincareResidueWith {u : R} (hu : Irreducible u) (d : ℕ) :
    poincareResidue F R K d = poincareResidueWith F R K hu d :=
  poincareResidueWith_eq_of_irreducible F R K
    (IsDiscreteValuationRing.exists_irreducible R).choose_spec hu d

/-- Evaluation of `poincareResidue F R K d` on any logarithmic-pole form equal to
`β + dlog u ∧ θ` relative to any uniformizer `u`. -/
theorem poincareResidue_apply_eq_of_eq {u : R} (hu : Irreducible u) (d : ℕ)
    (ω : logDiffForms F R K (d + 1)) (β : DiffForm F R (d + 1)) (θ : DiffForm F R d)
    (hω : (ω : DiffForm F K (d + 1)) = DiffForm.mapLinear F R K (d + 1) β +
      wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ)) :
    poincareResidue F R K d ω = reduceModMax F R d θ := by
  rw [poincareResidue_eq_poincareResidueWith F R K hu d]
  exact poincareResidueWith_fun_eq F R K hu d ω.property β θ hω

/-- Computation rule `poincareResidue (β + dlog u ∧ θ) = reduceModMax θ` for any uniformizer `u`. -/
@[simp, scoped grind =]
theorem poincareResidue_add_dlog_wedge {u : R} (hu : Irreducible u) (d : ℕ)
    (β : DiffForm F R (d + 1)) (θ : DiffForm F R d)
    (hmem : DiffForm.mapLinear F R K (d + 1) β +
      wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ) ∈
        logDiffForms F R K (d + 1)) :
    poincareResidue F R K d ⟨_, hmem⟩ = reduceModMax F R d θ :=
  poincareResidue_apply_eq_of_eq F R K hu d ⟨_, hmem⟩ β θ rfl

/-- Regular forms have zero Poincaré residue. -/
@[simp, scoped grind =]
theorem poincareResidue_reg (d : ℕ) (β : DiffForm F R (d + 1))
    (hmem : DiffForm.mapLinear F R K (d + 1) β ∈ logDiffForms F R K (d + 1)) :
    poincareResidue F R K d ⟨_, hmem⟩ = 0 := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [poincareResidue_apply_eq_of_eq F R K hu d ⟨_, hmem⟩ β 0 (by simp), map_zero]

/-- Pure logarithmic-pole computation rule `poincareResidue (dlog u ∧ θ) = reduceModMax θ`. -/
@[simp, scoped grind =]
theorem poincareResidue_dlog_wedge {u : R} (hu : Irreducible u) (d : ℕ) (θ : DiffForm F R d)
    (hmem : wedgeLeft K Ω[K⁄F] d (dlogField F K (algebraMap R K u)) (DiffForm.mapLinear F R K d θ) ∈
      logDiffForms F R K (d + 1)) :
    poincareResidue F R K d ⟨_, hmem⟩ = reduceModMax F R d θ :=
  poincareResidue_apply_eq_of_eq F R K hu d ⟨_, hmem⟩ 0 θ (by simp)

end PoincareResidueMap

/-! ### Degreewise short exact DVR Poincaré residue sequence -/

section ExactSequence

open IsLocalRing

variable (F R K : Type*) [CommRing F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra F R] [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]

omit [IsFractionRing R K] in
/-- Degreewise `R`-linear inclusion `DiffForm F R d →ₗ[R] logDiffForms F R K d` over a DVR `R`,
sending a regular form `β` to its pushforward in `DiffForm F K d` (a single-degree `R`-linear map,
not a morphism of complexes). -/
def regToLogDiffForms (d : ℕ) : DiffForm F R d →ₗ[R] logDiffForms F R K d :=
  (DiffForm.mapLinear F R K d).codRestrict (logDiffForms F R K d)
    (mapLinear_mem_logDiffForms F R K d)

omit [IsFractionRing R K] in
/-- Coercion of `regToLogDiffForms F R K d β` to `DiffForm F K d` is `DiffForm.mapLinear`. -/
@[simp, scoped grind =]
theorem regToLogDiffForms_coe (d : ℕ) (β : DiffForm F R d) :
    (regToLogDiffForms F R K d β : DiffForm F K d) = DiffForm.mapLinear F R K d β := by
  rw [regToLogDiffForms]
  rfl

variable [HasLogPoleBasis F R]

/-- Degreewise left exactness: for each `d`, the DVR inclusion `regToLogDiffForms F R K d` is
injective under `HasLogPoleBasis F R`. -/
theorem regToLogDiffForms_injective (d : ℕ) : Function.Injective (regToLogDiffForms F R K d) :=
  fun _ _ h => HasLogPoleBasis.mapLinear_injective_of_isFractionRing (F := F) (R := R) K d
    (congrArg Subtype.val h)

/-- `poincareResidue` vanishes on every element in the image of `regToLogDiffForms`. -/
@[simp, scoped grind =]
theorem poincareResidue_regToLogDiffForms (d : ℕ) (β : DiffForm F R (d + 1)) :
    poincareResidue F R K d (regToLogDiffForms F R K (d + 1) β) = 0 :=
  poincareResidue_reg F R K d β (mapLinear_mem_logDiffForms F R K (d + 1) β)

/-- Composition `(poincareResidue F R K d).comp (regToLogDiffForms F R K (d + 1)) = 0`. -/
@[simp, scoped grind =]
theorem poincareResidue_comp_regToLogDiffForms (d : ℕ) :
    (poincareResidue F R K d).comp (regToLogDiffForms F R K (d + 1)) = 0 :=
  LinearMap.ext fun β => poincareResidue_regToLogDiffForms F R K d β

/-- Degreewise right exactness: for each `d`, the DVR residue map `poincareResidue F R K d` is
surjective onto `DiffForm F (ResidueField R) d` under `HasLogPoleBasis F R`. -/
theorem poincareResidue_surjective (d : ℕ) : Function.Surjective (poincareResidue F R K d) := by
  intro η
  obtain ⟨θ, rfl⟩ := reduceModMax_surjective F R d η
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact ⟨⟨_, dlog_wedge_mem_logDiffForms F R K hu d θ⟩,
    poincareResidue_dlog_wedge F R K hu d θ _⟩

/-- Degreewise exactness criterion: a logarithmic-pole form `ω` has zero Poincaré residue if and
only if it is regular (`ω ∈ regDiffForms F R K (d + 1)`). -/
theorem poincareResidue_eq_zero_iff_mem_regDiffForms (d : ℕ) (ω : logDiffForms F R K (d + 1)) :
    poincareResidue F R K d ω = 0 ↔ (ω : DiffForm F K (d + 1)) ∈ regDiffForms F R K (d + 1) := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  constructor
  · intro h0
    obtain ⟨β, θ, hω⟩ := (mem_logDiffForms_succ_iff F R K hu d ω.val).mp ω.property
    have hθ := (poincareResidue_apply_eq_of_eq F R K hu d ω β θ hω).symm.trans h0
    exact hω ▸ add_mem (mapLinear_mem_regDiffForms F R K (d + 1) β)
      (dlog_wedge_mem_regDiffForms_of_reduceModMax_eq_zero F R K hu d θ hθ)
  · intro hreg
    obtain ⟨β, hβ⟩ := (mem_regDiffForms_iff F R K (d + 1) ω.val).mp hreg
    rw [show ω = regToLogDiffForms F R K (d + 1) β from Subtype.ext hβ.symm,
      poincareResidue_regToLogDiffForms]

/-- Degreewise kernel identity: the kernel of `poincareResidue F R K d` equals the range of
`regToLogDiffForms F R K (d + 1)` under `HasLogPoleBasis F R`. -/
theorem ker_poincareResidue (d : ℕ) :
    LinearMap.ker (poincareResidue F R K d) =
      LinearMap.range (regToLogDiffForms F R K (d + 1)) := by
  ext ω
  rw [LinearMap.mem_ker, poincareResidue_eq_zero_iff_mem_regDiffForms, mem_regDiffForms_iff,
    LinearMap.mem_range]
  simp only [Subtype.ext_iff, regToLogDiffForms_coe]

/-- **Degreewise exactness of the DVR Poincaré residue sequence:** for each `d`,
`regToLogDiffForms F R K (d + 1)` and `poincareResidue F R K d` form an exact pair
`DiffForm F R (d + 1) → logDiffForms F R K (d + 1) → DiffForm F (ResidueField R) d` over a DVR `R`
with `HasLogPoleBasis F R` (together with `regToLogDiffForms_injective` and
`poincareResidue_surjective`, giving degreewise short exactness). This is an independent algebraic
degreewise DVR formulation without a de Rham differential or complex structure; the scheme- and
complexes-level short exact sequence in [Deligne1970, Chapter II, Section 3.7] and
[StacksProject, Tag 0FMW (Lemma 50.15.2)] is cited strictly as background credit, not as a claimed
formal source endpoint. -/
theorem exact_regToLogDiffForms_poincareResidue (d : ℕ) :
    Function.Exact (regToLogDiffForms F R K (d + 1)) (poincareResidue F R K d) :=
  LinearMap.exact_iff.mpr (ker_poincareResidue F R K d)

end ExactSequence

/-! ### Multivariate logarithmic wedge residue formula and corollaries -/

section LogWedgeResidue

/-- Exterior-power rank-1 perturbation formula:
`⋀_{i=0}^k (α_i + a_i • v) = (⋀_i α_i) + v ∧ ∑_i (-1)^i a_i • (⋀_{j≠i} α_j)`. -/
theorem ιMulti_add_smul {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] :
    ∀ (k : ℕ) (α : Fin (k + 1) → M) (a : Fin (k + 1) → A) (v : M),
      exteriorPower.ιMulti A (k + 1) (fun i => α i + a i • v) =
        exteriorPower.ιMulti A (k + 1) α +
          wedgeLeft A M k v
            (∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) •
              (a i • exteriorPower.ιMulti A k (α ∘ i.succAbove)))
  | 0, α, a, v => by
    have hupd : (fun i : Fin 1 => α i + a i • v) = Function.update α 0 (α 0 + a 0 • v) :=
      funext fun i => by
        fin_cases i
        simp
    have hcons : Function.update α 0 v = Fin.cons v (α ∘ (0 : Fin 1).succAbove) :=
      funext fun i => by
        fin_cases i
        simp
    rw [hupd, (exteriorPower.ιMulti A 1).map_update_add, Function.update_eq_self,
      (exteriorPower.ιMulti A 1).map_update_smul, hcons, ← wedgeLeft_apply_ιMulti,
      Fin.sum_univ_one]
    simp
  | k + 1, α, a, v => by
    have hcons_lhs : (fun i : Fin (k + 2) => α i + a i • v) =
        Fin.cons (α 0 + a 0 • v) (fun j : Fin (k + 1) => α j.succ + a j.succ • v) :=
      funext fun i => by cases i using Fin.cases <;> rfl
    have hcons_α : α = Fin.cons (α 0) (α ∘ Fin.succ) :=
      funext fun i => by cases i using Fin.cases <;> rfl
    have ih := ιMulti_add_smul k (α ∘ Fin.succ) (a ∘ Fin.succ) v
    dsimp only [Function.comp_apply] at ih
    rw [hcons_lhs, ← wedgeLeft_apply_ιMulti, ih]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      wedgeLeft_self_wedgeLeft, smul_zero, add_zero]
    rw [wedgeLeft_apply_ιMulti, ← hcons_α, wedgeLeft_wedgeLeft_comm, ← map_neg, ← map_smul,
      add_assoc (exteriorPower.ιMulti A (k + 1 + 1) α), ← map_add]
    congr 2
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [Fin.val_zero, pow_zero, one_zsmul, show α ∘ Fin.succ = α ∘ (0 : Fin (k + 2)).succAbove from
      rfl, map_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_smul, ← neg_zsmul, Fin.val_succ, pow_succ', neg_one_mul,
      wedgeLeft_apply_ιMulti]
    congr 3
    ext m
    cases m using Fin.cases <;> simp [Fin.succ_succAbove_succ]

/-- Explicit decomposition of `dlogWedge F K (fun i => algebraMap R K (c i : R) * x ^ e i)`
for any nonzero `x : K` into its regular part `dlogWedgeUnits F R c` plus `dlogField F K x`
wedged with the signed residue form. -/
theorem dlogWedge_mul_zpow (F R K : Type*) [CommRing F] [CommRing R] [Algebra F R]
    [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K]
    {x : K} (hx : x ≠ 0) (d : ℕ) (c : Fin (d + 1) → Rˣ) (e : Fin (d + 1) → ℤ) :
    dlogWedge F K (fun i => algebraMap R K (c i : R) * x ^ e i) =
      DiffForm.mapLinear F R K (d + 1) (dlogWedgeUnits F R c) +
        wedgeLeft K Ω[K⁄F] d (dlogField F K x)
          (DiffForm.mapLinear F R K d
            (∑ i : Fin (d + 1), ((-1 : ℤ) ^ (i : ℕ) * e i) •
              dlogWedgeUnits F R (c ∘ i.succAbove))) := by
  have hfun : (fun i => dlogField F K (algebraMap R K (c i : R) * x ^ e i)) =
      fun i => KaehlerDifferential.map F F R K (dlog F R (c i)) +
        (e i : K) • dlogField F K x := by
    ext i
    have hcK : algebraMap R K (c i : R) ≠ 0 := ((c i).isUnit.map (algebraMap R K)).ne_zero
    rw [dlogField_mul F K hcK (zpow_ne_zero (e i) hx), dlogField_zpow,
      Int.cast_smul_eq_zsmul K (e i), kaehlerMap_dlog, ← dlogField_units]
    rfl
  rw [dlogWedge_eq_ιMulti, hfun, ιMulti_add_smul]
  congr 1
  · rw [mapLinear_dlogWedgeUnits, dlogWedgeUnits_eq_ιMulti]
    exact congrArg (exteriorPower.ιMulti K (d + 1)) (funext fun i => by simp)
  · congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, mul_zsmul, ← Int.cast_smul_eq_zsmul K (e i), mapLinear_dlogWedgeUnits,
      dlogWedgeUnits_eq_ιMulti]
    congr 2
    exact congrArg (exteriorPower.ιMulti K d) (funext fun j => by simp)

variable (F R K : Type*) [CommRing F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra F R] [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]

/-- Every logarithmic wedge `dlogWedge F K f` (for arbitrary `d : ℕ` and `f : Fin d → K`) has at
most logarithmic poles along the maximal ideal of `R`. -/
@[simp]
theorem dlogWedge_mem_logDiffForms {d : ℕ} (f : Fin d → K) :
    dlogWedge F K f ∈ logDiffForms F R K d := by
  cases d with
  | zero =>
    have h0 : dlogWedge F K f = DiffForm.mapLinear F R K 0 (dlogWedgeUnits F R Fin.elim0) := by
      rw [dlogWedge_eq_ιMulti, mapLinear_dlogWedgeUnits, dlogWedgeUnits_eq_ιMulti]
      exact congrArg (exteriorPower.ιMulti K 0) (funext fun i => i.elim0)
    exact h0 ▸ mapLinear_mem_logDiffForms F R K 0 _
  | succ k =>
    by_cases hf : ∃ i : Fin (k + 1), f i = 0
    · obtain ⟨i, hi⟩ := hf
      rw [dlogWedge_eq_zero_of_exists_zero F K hi]
      exact zero_mem _
    · push Not at hf
      obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
      have hfeq : f = fun i => algebraMap R K (dvrUnitPartWith R K hu (f i) : R) *
          algebraMap R K u ^ dvrOrder R K (f i) :=
        funext fun i => (dvrUnitPartWith_mul_zpow R K hu (hf i)).symm
      rw [hfeq, mem_logDiffForms_succ_iff F R K hu k]
      have huK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero
      exact ⟨_, _, dlogWedge_mul_zpow F R K huK k _ _⟩

section WedgeResidueFormulas

open IsLocalRing

variable [HasLogPoleBasis F R]

/-- **Multivariate logarithmic wedge residue formula (factorized form):** for `f_i = c_i * u^{e_i}`
with `c_i : Rˣ`,
`Res(dlog f₀ ∧ ⋯ ∧ dlog f_d) = ∑ i, (-1)^i * e_i • (dlog c̄₀ ∧ ⋯ ∧ omit_i ∧ ⋯ ∧ dlog c̄_d)`. -/
theorem poincareResidue_dlogWedge_mul_zpow {u : R} (hu : Irreducible u) (d : ℕ)
    (c : Fin (d + 1) → Rˣ) (e : Fin (d + 1) → ℤ)
    (hmem : dlogWedge F K (fun i => algebraMap R K (c i : R) * algebraMap R K u ^ e i) ∈
      logDiffForms F R K (d + 1)) :
    poincareResidue F R K d ⟨_, hmem⟩ =
      ∑ i : Fin (d + 1), ((-1 : ℤ) ^ (i : ℕ) * e i) •
        dlogWedgeUnits F (ResidueField R)
          (fun j => Units.map (residue R : R →* ResidueField R) (c (i.succAbove j))) := by
  have huK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu.ne_zero
  rw [poincareResidue_apply_eq_of_eq F R K hu d ⟨_, hmem⟩ _ _
    (dlogWedge_mul_zpow F R K huK d c e), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, reduceModMax_dlogWedgeUnits]
  rfl

/-- **Multivariate logarithmic wedge residue formula:** for any uniformizer `u` of `R` and any
tuple `f : Fin (d + 1) → K` (unconditionally, including when some `f i = 0`),
`Res(dlog f₀ ∧ ⋯ ∧ dlog f_d) = ∑ i, (-1)^i * ν_R(f_i) • dlog c̄_0 ∧ ⋯ ∧ omit_i ∧ ⋯ ∧ dlog c̄_d`
where `f_i = c_i * u^{ν_R(f_i)}` with `c_i = dvrUnitPartWith R K hu (f i)`. -/
theorem poincareResidue_dlogWedge {u : R} (hu : Irreducible u) (d : ℕ)
    (f : Fin (d + 1) → K)
    (hmem : dlogWedge F K f ∈ logDiffForms F R K (d + 1)) :
    poincareResidue F R K d ⟨dlogWedge F K f, hmem⟩ =
      ∑ i : Fin (d + 1), ((-1 : ℤ) ^ (i : ℕ) * dvrOrder R K (f i)) •
        dlogWedgeUnits F (ResidueField R)
          (fun j => Units.map (residue R : R →* ResidueField R)
            (dvrUnitPartWith R K hu (f (i.succAbove j)))) := by
  by_cases hf : ∃ k : Fin (d + 1), f k = 0
  · obtain ⟨k, hk⟩ := hf
    have hsub : (⟨dlogWedge F K f, hmem⟩ : logDiffForms F R K (d + 1)) = 0 :=
      Subtype.ext (dlogWedge_eq_zero_of_exists_zero F K hk)
    rw [hsub, map_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases hik : i = k
    · subst hik
      rw [hk, dvrOrder_zero, mul_zero, zero_zsmul]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
      have h0 : dlogWedgeUnits F (ResidueField R)
          (fun j => Units.map (residue R : R →* ResidueField R)
            (dvrUnitPartWith R K hu (f (i.succAbove j)))) = 0 := by
        rw [dlogWedgeUnits_eq_ιMulti]
        exact (exteriorPower.ιMulti (ResidueField R) d).map_coord_zero j (by simp [hj, hk])
      rw [h0, smul_zero]
  · push Not at hf
    have hfeq : f = fun i => algebraMap R K (dvrUnitPartWith R K hu (f i) : R) *
        algebraMap R K u ^ dvrOrder R K (f i) :=
      funext fun i => (dvrUnitPartWith_mul_zpow R K hu (hf i)).symm
    have hsub : (⟨dlogWedge F K f, hmem⟩ : logDiffForms F R K (d + 1)) =
        ⟨_, hfeq ▸ hmem⟩ := Subtype.ext (congrArg (dlogWedge F K) hfeq)
    rw [hsub]
    exact poincareResidue_dlogWedge_mul_zpow F R K hu d _ _ _

/-- **Corollary 1 (degree 1):** `Res(dlog f) = ν_R(f)` in `ResidueField R`, unconditionally for
every `f : Fin 1 → K` (including `f 0 = 0`). -/
@[simp, scoped grind =]
theorem poincareResidue_dlogWedge_one (f : Fin 1 → K)
    (hmem : dlogWedge F K f ∈ logDiffForms F R K 1) :
    exteriorPower.zeroEquiv (ResidueField R) Ω[ResidueField R⁄F]
      (poincareResidue F R K 0 ⟨dlogWedge F K f, hmem⟩) =
        (dvrOrder R K (f 0) : ResidueField R) := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [poincareResidue_dlogWedge F R K hu 0 f hmem, Fin.sum_univ_one, Fin.val_zero, pow_zero,
    one_mul, map_zsmul, zeroEquiv_dlogWedgeUnits, zsmul_eq_mul, mul_one]

/-- Degree-1 valuation formula stated directly on `(exteriorPower.oneEquiv K Ω[K⁄F]).symm
(dlogField F K x)`. -/
@[simp, scoped grind =]
theorem poincareResidue_oneEquiv_symm_dlogField (x : K)
    (hmem : (exteriorPower.oneEquiv K Ω[K⁄F]).symm (dlogField F K x) ∈ logDiffForms F R K 1) :
    exteriorPower.zeroEquiv (ResidueField R) Ω[ResidueField R⁄F]
      (poincareResidue F R K 0 ⟨_, hmem⟩) = (dvrOrder R K x : ResidueField R) := by
  have hsub : (⟨(exteriorPower.oneEquiv K Ω[K⁄F]).symm (dlogField F K x), hmem⟩ :
      logDiffForms F R K 1) = ⟨dlogWedge F K ![x], dlogWedge_mem_logDiffForms F R K ![x]⟩ :=
    Subtype.ext ((exteriorPower.oneEquiv K Ω[K⁄F]).injective (by simp))
  rw [hsub, poincareResidue_dlogWedge_one]
  rfl

/-- **Corollary 2 (single pole):** if `f₀ = c₀ * u^e` and `f₁, ..., f_d` are units `c_j : Rˣ`,
then `Res(dlog f₀ ∧ dlog c₁ ∧ ⋯ ∧ dlog c_d) = e • (dlog c̄₁ ∧ ⋯ ∧ dlog c̄_d)`. -/
theorem poincareResidue_dlogWedge_single_pole {u : R} (hu : Irreducible u) (d : ℕ)
    (c₀ : Rˣ) (e : ℤ) (c : Fin d → Rˣ)
    (hmem : dlogWedge F K (Fin.cons (algebraMap R K (c₀ : R) * algebraMap R K u ^ e)
      (fun j => algebraMap R K (c j : R))) ∈ logDiffForms F R K (d + 1)) :
    poincareResidue F R K d ⟨_, hmem⟩ =
      e • dlogWedgeUnits F (ResidueField R)
        (fun j => Units.map (residue R : R →* ResidueField R) (c j)) := by
  let cs : Fin (d + 1) → Rˣ := Fin.cons c₀ c
  let es : Fin (d + 1) → ℤ := Fin.cons e (fun _ => 0)
  have hfun : Fin.cons (algebraMap R K (c₀ : R) * algebraMap R K u ^ e)
      (fun j => algebraMap R K (c j : R)) =
      fun i => algebraMap R K (cs i : R) * algebraMap R K u ^ es i :=
    funext fun i => by cases i using Fin.cases <;> simp [cs, es]
  have hsub : (⟨_, hmem⟩ : logDiffForms F R K (d + 1)) =
      ⟨dlogWedge F K (fun i => algebraMap R K (cs i : R) * algebraMap R K u ^ es i),
        dlogWedge_mem_logDiffForms F R K _⟩ :=
    Subtype.ext (congrArg (dlogWedge F K) hfun)
  rw [hsub, poincareResidue_dlogWedge_mul_zpow F R K hu d cs es, Fin.sum_univ_succ]
  simp [cs, es]

/-- **Corollary 3 (unit vanishing):** the Poincaré residue of a logarithmic wedge of units of `R`
is zero. -/
@[simp, scoped grind =]
theorem poincareResidue_dlogWedge_units (d : ℕ) (c : Fin (d + 1) → Rˣ)
    (hmem : dlogWedge F K (fun i => algebraMap R K (c i : R)) ∈ logDiffForms F R K (d + 1)) :
    poincareResidue F R K d ⟨_, hmem⟩ = 0 := by
  have heq : dlogWedge F K (fun i => algebraMap R K (c i : R)) =
      DiffForm.mapLinear F R K (d + 1) (dlogWedgeUnits F R c) := by
    rw [mapLinear_dlogWedgeUnits, dlogWedge_eq_ιMulti, dlogWedgeUnits_eq_ιMulti]
    exact congrArg (exteriorPower.ιMulti K (d + 1)) (funext fun i => by
      rw [← dlogField_units]
      rfl)
  rw [show (⟨_, hmem⟩ : logDiffForms F R K (d + 1)) = ⟨_, mapLinear_mem_logDiffForms F R K (d + 1)
    (dlogWedgeUnits F R c)⟩ from Subtype.ext heq, poincareResidue_reg]

end WedgeResidueFormulas

end LogWedgeResidue

/-! ### One-variable Laurent-series compatibility bridge (`F⟦X⟧ ⊂ F⸨X⸩`) -/

section LaurentSeriesBridge

open scoped PowerSeries LaurentSeries
open IsLocalRing

private theorem coeff_algebraMap_of_neg (F : Type*) [CommSemiring F] (q : F⟦X⟧) {m : ℤ}
    (hm : m < 0) : (algebraMap F⟦X⟧ F⸨X⸩ q).coeff m = 0 :=
  HahnSeries.embDomain_of_notMem_range fun ⟨k, hk⟩ => by
    change (k : ℤ) = m at hk
    omega

private theorem laurentSeries_eq_add_single_neg_one (F : Type*) [CommSemiring F] (g : F⸨X⸩)
    (hg : ∀ n : ℤ, n < -1 → g.coeff n = 0) :
    g = algebraMap F⟦X⟧ F⸨X⸩ (PowerSeries.mk fun n : ℕ => g.coeff n) +
      HahnSeries.single (-1 : ℤ) (g.coeff (-1)) := by
  ext n
  rw [HahnSeries.coeff_add]
  by_cases hn0 : 0 ≤ n
  · lift n to ℕ using hn0
    rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
      HahnSeries.coeff_single_of_ne (by omega), add_zero]
  · rw [coeff_algebraMap_of_neg F _ (lt_of_not_ge hn0), zero_add]
    by_cases hneg1 : n = -1
    · subst hneg1
      simp
    · rw [HahnSeries.coeff_single_of_ne hneg1, hg n (by omega)]

variable (F : Type*) [Field F]

/-- Canonical `F`-algebra equivalence `ResidueField F⟦X⟧ ≃ₐ[F] F` induced by
`PowerSeries.constantCoeff`. -/
def powerSeriesResidueFieldEquiv : ResidueField F⟦X⟧ ≃ₐ[F] F :=
  AlgEquiv.ofCommutes (e := PowerSeries.residueFieldOfPowerSeries) fun c => by
    change RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj
      (Ideal.quotEquivOfEq _ (Ideal.Quotient.mk _ (PowerSeries.C c))) = c
    rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk,
      PowerSeries.constantCoeff_C]

/-- `powerSeriesResidueFieldEquiv F` sends `residue F⟦X⟧ f` to `PowerSeries.constantCoeff f`. -/
@[simp, scoped grind =]
theorem powerSeriesResidueFieldEquiv_residue (f : F⟦X⟧) :
    powerSeriesResidueFieldEquiv F (residue F⟦X⟧ f) = PowerSeries.constantCoeff f := by
  change RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj
    (Ideal.quotEquivOfEq _ (Ideal.Quotient.mk _ f)) = PowerSeries.constantCoeff f
  rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- `powerSeriesResidueFieldEquiv F` fixes `algebraMap F (ResidueField F⟦X⟧) c`. -/
@[scoped grind =]
theorem powerSeriesResidueFieldEquiv_algebraMap (c : F) :
    powerSeriesResidueFieldEquiv F (algebraMap F (ResidueField F⟦X⟧) c) = c :=
  (powerSeriesResidueFieldEquiv F).commutes c

/-- The Kähler `1`-form `g dX` in `DiffForm F F⸨X⸩ 1` associated to a Laurent series `g : F⸨X⸩`. -/
def laurentDiffOne (g : F⸨X⸩) : DiffForm F F⸨X⸩ 1 :=
  (exteriorPower.oneEquiv F⸨X⸩ Ω[F⸨X⸩⁄F]).symm
    (g • KaehlerDifferential.D F F⸨X⸩ (algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X))

/-- Definitional equation for `laurentDiffOne F g`. -/
theorem laurentDiffOne_eq (g : F⸨X⸩) :
    laurentDiffOne F g =
      (exteriorPower.oneEquiv F⸨X⸩ Ω[F⸨X⸩⁄F]).symm
        (g • KaehlerDifferential.D F F⸨X⸩ (algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X)) := by
  rw [laurentDiffOne]

/-- Evaluating `exteriorPower.oneEquiv` on `laurentDiffOne F g` yields `g • D X`. -/
@[simp, scoped grind =]
theorem oneEquiv_laurentDiffOne (g : F⸨X⸩) :
    exteriorPower.oneEquiv F⸨X⸩ Ω[F⸨X⸩⁄F] (laurentDiffOne F g) =
      g • KaehlerDifferential.D F F⸨X⸩ (algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X) := by
  rw [laurentDiffOne_eq, LinearEquiv.apply_symm_apply]

/-- `laurentDiffOne F 0 = 0`. -/
@[simp, scoped grind =]
theorem laurentDiffOne_zero : laurentDiffOne F 0 = 0 := by simp [laurentDiffOne]

/-- Additivity of `laurentDiffOne F`. -/
@[simp, scoped grind =]
theorem laurentDiffOne_add (g₁ g₂ : F⸨X⸩) :
    laurentDiffOne F (g₁ + g₂) = laurentDiffOne F g₁ + laurentDiffOne F g₂ := by
  simp [laurentDiffOne, add_smul]

/-- Multiplication scaling of `laurentDiffOne F`: `(c * g) dX = c • (g dX)`. -/
@[simp, scoped grind =]
theorem laurentDiffOne_mul (c g : F⸨X⸩) :
    laurentDiffOne F (c * g) = c • laurentDiffOne F g :=
  (exteriorPower.oneEquiv F⸨X⸩ Ω[F⸨X⸩⁄F]).injective (by
    rw [oneEquiv_laurentDiffOne, map_smul, oneEquiv_laurentDiffOne, mul_smul])

/-- Scalar-multiplication linearity of `laurentDiffOne F`: `(c • g) dX = c • (g dX)`. -/
@[scoped grind =]
theorem laurentDiffOne_smul (c g : F⸨X⸩) :
    laurentDiffOne F (c • g) = c • laurentDiffOne F g :=
  laurentDiffOne_mul F c g

private theorem laurentDiffOne_decomp (g : F⸨X⸩) (hg : ∀ n : ℤ, n < -1 → g.coeff n = 0) :
    laurentDiffOne F g =
      DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ 1
        ((exteriorPower.oneEquiv F⟦X⟧ Ω[F⟦X⟧⁄F]).symm
          ((PowerSeries.mk fun n : ℕ => g.coeff n) • KaehlerDifferential.D F F⟦X⟧ PowerSeries.X)) +
      wedgeLeft F⸨X⸩ Ω[F⸨X⸩⁄F] 0 (dlogField F F⸨X⸩ (algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X))
        (DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ 0
          (PowerSeries.C (g.coeff (-1)) • exteriorPower.ιMulti F⟦X⟧ 0 Fin.elim0)) := by
  have halg (h : F⟦X⟧) : laurentDiffOne F (algebraMap F⟦X⟧ F⸨X⸩ h) =
      DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ 1 ((exteriorPower.oneEquiv F⟦X⟧ Ω[F⟦X⟧⁄F]).symm
        (h • KaehlerDifferential.D F F⟦X⟧ PowerSeries.X)) :=
    (exteriorPower.oneEquiv F⸨X⸩ Ω[F⸨X⸩⁄F]).injective (by
      rw [laurentDiffOne, LinearEquiv.apply_symm_apply, exteriorPower.oneEquiv_symm_apply,
        DiffForm.mapLinear_ιMulti, exteriorPower.oneEquiv_ιMulti, map_smul,
        KaehlerDifferential.map_D, ← algebraMap_smul F⸨X⸩ h])
  have hsing (c : F) : laurentDiffOne F (HahnSeries.single (-1 : ℤ) c) =
      wedgeLeft F⸨X⸩ Ω[F⸨X⸩⁄F] 0 (dlogField F F⸨X⸩ (algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X))
        (DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ 0
          (PowerSeries.C c • exteriorPower.ιMulti F⟦X⟧ 0 Fin.elim0)) := by
    have hinv : (algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X)⁻¹ = HahnSeries.single (-1 : ℤ) (1 : F) :=
      (eq_inv_of_mul_eq_one_right (by
        rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
        simp)).symm
    have hsingle : HahnSeries.single (-1 : ℤ) c =
        algebraMap F⟦X⟧ F⸨X⸩ (PowerSeries.C c) * (algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X)⁻¹ := by
      rw [hinv, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
        HahnSeries.single_mul_single]
      simp
    apply (exteriorPower.oneEquiv F⸨X⸩ Ω[F⸨X⸩⁄F]).injective
    rw [laurentDiffOne, LinearEquiv.apply_symm_apply, hsingle, mul_smul, ← dlogField_eq, map_smul,
      DiffForm.mapLinear_ιMulti, ← algebraMap_smul F⸨X⸩ (PowerSeries.C c), map_smul,
      wedgeLeft_apply_ιMulti, map_smul, exteriorPower.oneEquiv_ιMulti, Fin.cons_zero]
  conv_lhs => rw [laurentSeries_eq_add_single_neg_one F g hg]
  rw [laurentDiffOne_add, halg, hsing]

/-- Exact pole-order characterization of logarithmic Laurent `1`-forms:
`g dX ∈ logDiffForms F F⟦X⟧ F⸨X⸩ 1` if and only if `g.coeff n = 0` for all `n < -1`. -/
theorem laurentDiffOne_mem_logDiffForms_iff (g : F⸨X⸩) :
    laurentDiffOne F g ∈ logDiffForms F F⟦X⟧ F⸨X⸩ 1 ↔ ∀ n : ℤ, n < -1 → g.coeff n = 0 := by
  refine ⟨fun hmem n hn => ?_, fun hg =>
    (mem_logDiffForms_succ_iff F F⟦X⟧ F⸨X⸩ PowerSeries.irreducible_X 0 _).mpr
      ⟨_, _, laurentDiffOne_decomp F g hg⟩⟩
  obtain ⟨β, θ, hω⟩ :=
    (mem_logDiffForms_succ_iff F F⟦X⟧ F⸨X⸩ PowerSeries.irreducible_X 0 _).mp hmem
  have hXK : algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F⟦X⟧ F⸨X⸩)).mpr PowerSeries.X_ne_zero
  let η : DiffForm F F⟦X⟧ 1 := (PowerSeries.X : F⟦X⟧) • β +
    wedgeLeft F⟦X⟧ Ω[F⟦X⟧⁄F] 0 (KaehlerDifferential.D F F⟦X⟧ PowerSeries.X) θ
  have hXω : algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X • laurentDiffOne F g =
      DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ 1 η := by
    rw [hω, smul_add, algebraMap_smul F⸨X⸩ PowerSeries.X, ← map_smul, ← LinearMap.smul_apply,
      ← map_smul, dlogField_eq, smul_smul, mul_inv_cancel₀ hXK, one_smul,
      ← KaehlerDifferential.map_D F F F⟦X⟧ F⸨X⸩, ← DiffForm.mapLinear_wedgeLeft, ← map_add]
  obtain ⟨f, hf⟩ := HasLogPoleBasis.exists_retraction (F := F) (R := F⟦X⟧) PowerSeries.irreducible_X
  let φ₁ : DiffForm F F⟦X⟧ 1 →ₗ[F⟦X⟧] F⸨X⸩ :=
    (Algebra.linearMap F⟦X⟧ F⸨X⸩).comp (f.comp (exteriorPower.oneEquiv F⟦X⟧ Ω[F⟦X⟧⁄F]).toLinearMap)
  let eLoc := DiffForm.localizationEquiv F F⟦X⟧ F⸨X⸩ (nonZeroDivisors F⟦X⟧) 1
  let ψ : DiffForm F F⸨X⸩ 1 →ₗ[F⸨X⸩] F⸨X⸩ := (φ₁.liftBaseChange F⸨X⸩).comp eLoc.symm.toLinearMap
  have hψ_map (ζ : DiffForm F F⟦X⟧ 1) :
      ψ (DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ 1 ζ) =
        algebraMap F⟦X⟧ F⸨X⸩ (f (exteriorPower.oneEquiv F⟦X⟧ Ω[F⟦X⟧⁄F] ζ)) := by
    have he : eLoc (1 ⊗ₜ[F⟦X⟧] ζ) = DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ 1 ζ := by
      rw [← LinearEquiv.coe_toLinearMap, DiffForm.localizationEquiv_toLinearMap,
        DiffForm.mapBaseChange_tmul, one_smul]
    change φ₁.liftBaseChange F⸨X⸩ (eLoc.symm (DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ 1 ζ)) = _
    rw [← he, LinearEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  have h1 : laurentDiffOne F 1 = DiffForm.mapLinear F F⟦X⟧ F⸨X⸩ 1
      ((exteriorPower.oneEquiv F⟦X⟧ Ω[F⟦X⟧⁄F]).symm (KaehlerDifferential.D F F⟦X⟧ PowerSeries.X)) :=
    (exteriorPower.oneEquiv F⸨X⸩ Ω[F⸨X⸩⁄F]).injective (by
      rw [oneEquiv_laurentDiffOne, one_smul, exteriorPower.oneEquiv_symm_apply,
        DiffForm.mapLinear_ιMulti, exteriorPower.oneEquiv_ιMulti, KaehlerDifferential.map_D])
  have hXg : algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X * g =
      algebraMap F⟦X⟧ F⸨X⸩ (f (exteriorPower.oneEquiv F⟦X⟧ Ω[F⟦X⟧⁄F] η)) := by
    have hψeq := congrArg ψ hXω
    rw [hψ_map, map_smul, show laurentDiffOne F g = g • laurentDiffOne F 1 from by
      rw [← laurentDiffOne_smul, smul_eq_mul, mul_one], map_smul, h1, hψ_map,
      LinearEquiv.apply_symm_apply, hf, map_one, smul_eq_mul, smul_eq_mul, mul_one] at hψeq
    exact hψeq
  have hcoeff : g.coeff n = (algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X * g).coeff (n + 1) := by
    rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, HahnSeries.coeff_single_mul_add,
      one_mul]
  rw [hcoeff, hXg]
  exact coeff_algebraMap_of_neg F _ (by omega)

/-- Exact `orderTop` characterization of logarithmic Laurent `1`-forms:
`g dX ∈ logDiffForms F F⟦X⟧ F⸨X⸩ 1` if and only if `(-1 : WithTop ℤ) ≤ g.orderTop`
(unconditionally, including `g = 0` where `g.orderTop = ⊤`). -/
theorem laurentDiffOne_mem_logDiffForms_iff_le_orderTop (g : F⸨X⸩) :
    laurentDiffOne F g ∈ logDiffForms F F⟦X⟧ F⸨X⸩ 1 ↔ (-1 : WithTop ℤ) ≤ g.orderTop := by
  rw [laurentDiffOne_mem_logDiffForms_iff]
  constructor
  · intro hg
    cases h : g.orderTop with
    | top => exact le_top
    | coe k =>
      exact WithTop.coe_le_coe.mpr
        (not_lt.mp fun hlt => HahnSeries.coeff_orderTop_ne h (hg k hlt))
  · intro hg _ hn
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hn) hg)

/-- **One-variable Laurent-series compatibility bridge:** on `F⟦X⟧ ⊂ F⸨X⸩`, the Poincaré residue
of any logarithmic Laurent `1`-form `g dX` equals the classical residue `g.coeff (-1)` (background
credit: Tate 1968; compatible with
`CslibFrontier/Foundations/RingTheory/LaurentSeries/Cartier.lean`). -/
theorem poincareResidue_laurentDiffOne_eq_coeff_neg_one (g : F⸨X⸩)
    (hmem : laurentDiffOne F g ∈ logDiffForms F F⟦X⟧ F⸨X⸩ 1) :
    powerSeriesResidueFieldEquiv F
      (exteriorPower.zeroEquiv (ResidueField F⟦X⟧) Ω[ResidueField F⟦X⟧⁄F]
        (poincareResidue F F⟦X⟧ F⸨X⸩ 0 ⟨laurentDiffOne F g, hmem⟩)) =
      g.coeff (-1) := by
  have hg := (laurentDiffOne_mem_logDiffForms_iff F g).mp hmem
  rw [poincareResidue_apply_eq_of_eq F F⟦X⟧ F⸨X⸩ PowerSeries.irreducible_X 0
    ⟨laurentDiffOne F g, hmem⟩ _ _ (laurentDiffOne_decomp F g hg), map_smul, reduceModMax_ιMulti,
    ← algebraMap_smul (ResidueField F⟦X⟧), map_smul, exteriorPower.zeroEquiv_ιMulti,
    smul_eq_mul, mul_one, ResidueField.algebraMap_eq, powerSeriesResidueFieldEquiv_residue,
    PowerSeries.constantCoeff_C]

private theorem powerSeriesPart_isUnit {g : F⸨X⸩} (hg : g ≠ 0) : IsUnit g.powerSeriesPart :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| isUnit_iff_ne_zero.mpr <| by
    rw [PowerSeries.coeff_zero_eq_constantCoeff.symm, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact mt HahnSeries.coeff_order_eq_zero.mp hg

/-- On `F⟦X⟧ ⊂ F⸨X⸩`, `dvrOrder` agrees unconditionally with `HahnSeries.order`. -/
@[simp, scoped grind =]
theorem dvrOrder_laurentSeries_eq_order (g : F⸨X⸩) :
    dvrOrder F⟦X⟧ F⸨X⸩ g = g.order := by
  by_cases hg : g = 0
  · subst hg
    simp
  · refine dvrOrder_eq_of_eq_mul_zpow F⟦X⟧ F⸨X⸩ PowerSeries.irreducible_X
      (powerSeriesPart_isUnit F hg).unit g.order ?_
    change algebraMap F⟦X⟧ F⸨X⸩ g.powerSeriesPart *
      algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X ^ g.order = g
    rw [mul_comm, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, ← RatFunc.single_zpow]
    exact LaurentSeries.single_order_mul_powerSeriesPart g

/-- On `F⟦X⟧ ⊂ F⸨X⸩`, the Poincaré residue of `dlog g` equals `(g.order : F)`. -/
@[scoped grind =]
theorem poincareResidue_dlogWedge_laurentSeries_eq_order (g : F⸨X⸩)
    (hmem : dlogWedge F F⸨X⸩ ![g] ∈ logDiffForms F F⟦X⟧ F⸨X⸩ 1) :
    powerSeriesResidueFieldEquiv F
      (exteriorPower.zeroEquiv (ResidueField F⟦X⟧) Ω[ResidueField F⟦X⟧⁄F]
        (poincareResidue F F⟦X⟧ F⸨X⸩ 0 ⟨dlogWedge F F⸨X⸩ ![g], hmem⟩)) =
      (g.order : F) := by
  rw [poincareResidue_dlogWedge_one, map_intCast, Matrix.cons_val_zero,
    dvrOrder_laurentSeries_eq_order]

private theorem coeff_single_mul_eq (a m : ℤ) (c : F) (x : F⸨X⸩) :
    (HahnSeries.single a c * x).coeff m = c * x.coeff (m - a) := by
  have h := HahnSeries.coeff_single_mul_add (a := m - a) (b := a) (r := c) (x := x)
  rwa [sub_add_cancel] at h

/-- Classical logarithmic-derivative residue on `F⸨X⸩`: for every nonzero Laurent series `g`,
`LaurentSeries.derivative F g * g⁻¹` has at most a simple pole and its `X⁻¹` coefficient equals
`(g.order : F)`, matching `poincareResidue` of `dlog g`. -/
theorem coeff_neg_one_derivative_div_eq_order {g : F⸨X⸩} (hg : g ≠ 0) :
    (∀ m : ℤ, m < -1 → (LaurentSeries.derivative F g * g⁻¹).coeff m = 0) ∧
      (LaurentSeries.derivative F g * g⁻¹).coeff (-1) = (g.order : F) := by
  let n : ℤ := g.order
  let u : F⟦X⟧ˣ := (powerSeriesPart_isUnit F hg).unit
  let uInv : F⟦X⟧ := ((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧)
  have hginv : g⁻¹ = HahnSeries.single (-n) (1 : F) * algebraMap F⟦X⟧ F⸨X⸩ uInv := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart g]
    change (HahnSeries.single n 1 * algebraMap F⟦X⟧ F⸨X⸩ (u : F⟦X⟧)) * _ = 1
    rw [mul_mul_mul_comm, HahnSeries.single_mul_single, add_neg_cancel, mul_one, ← map_mul,
      Units.mul_inv, (algebraMap F⟦X⟧ F⸨X⸩).map_one, mul_one]
    rfl
  let s : F⸨X⸩ := HahnSeries.single (-n) (1 : F) * LaurentSeries.derivative F g
  have hs_coeff : ∀ m : ℤ, s.coeff m = (m + n + 1) • g.coeff (m + n + 1) := fun m => by
    rw [coeff_single_mul_eq, sub_neg_eq_add, one_mul, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right]
  have hs_lt : ∀ m : ℤ, m < -1 → s.coeff m = 0 := fun m hm => by
    rw [hs_coeff m, HahnSeries.coeff_eq_zero_of_lt_order (by omega), smul_zero]
  have hs_neg1 : s.coeff (-1) = (n : F) * PowerSeries.constantCoeff g.powerSeriesPart := by
    rw [hs_coeff (-1), show (-1 : ℤ) + n + 1 = n by omega, zsmul_eq_mul,
      PowerSeries.coeff_zero_eq_constantCoeff.symm, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
  have hprod : LaurentSeries.derivative F g * g⁻¹ =
      algebraMap F⟦X⟧ F⸨X⸩ ((PowerSeries.mk fun k : ℕ => s.coeff k) * uInv) +
        HahnSeries.single (-1 : ℤ) (s.coeff (-1)) * algebraMap F⟦X⟧ F⸨X⸩ uInv := by
    rw [hginv, ← mul_assoc, mul_comm (LaurentSeries.derivative F g) (HahnSeries.single (-n) 1)]
    change s * _ = _
    conv_lhs => rw [laurentSeries_eq_add_single_neg_one F s hs_lt]
    rw [add_mul, ← map_mul]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hprod, HahnSeries.coeff_add, coeff_algebraMap_of_neg F _ (by omega), coeff_single_mul_eq,
      sub_neg_eq_add, coeff_algebraMap_of_neg F _ (by omega), mul_zero, add_zero]
  · rw [hprod, HahnSeries.coeff_add, coeff_algebraMap_of_neg F _ (by omega), zero_add,
      coeff_single_mul_eq, sub_self, LaurentSeries.coe_algebraMap,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, hs_neg1, mul_assoc, ← map_mul,
      show g.powerSeriesPart * uInv = 1 from Units.mul_inv u, map_one, mul_one]

end LaurentSeriesBridge

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

open scoped PowerSeries LaurentSeries
open IsLocalRing

/-- Non-vacuity witness on `ℚ⸨X⸩`: `poincareResidue` of `(5 X⁻¹ + 7) dX` equals `5`. -/
private example :
    let g : ℚ⸨X⸩ := HahnSeries.single (-1 : ℤ) (5 : ℚ) + HahnSeries.single (0 : ℤ) (7 : ℚ)
    ∃ hmem : laurentDiffOne ℚ g ∈ logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 1,
      powerSeriesResidueFieldEquiv ℚ (exteriorPower.zeroEquiv (ResidueField ℚ⟦X⟧)
        Ω[ResidueField ℚ⟦X⟧⁄ℚ] (poincareResidue ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0 ⟨laurentDiffOne ℚ g, hmem⟩)) = 5 := by
  intro g
  have hg : ∀ n : ℤ, n < -1 → g.coeff n = 0 := fun n hn => by
    simp [g, HahnSeries.coeff_single_of_ne (show n ≠ -1 by omega),
      HahnSeries.coeff_single_of_ne (show n ≠ 0 by omega)]
  exact ⟨(laurentDiffOne_mem_logDiffForms_iff ℚ g).mpr hg, by
    rw [poincareResidue_laurentDiffOne_eq_coeff_neg_one ℚ g]
    simp [g]⟩

/-- Non-vacuity witness (Corollary 1): `poincareResidue` of `dlog ((1 + X) * X^3)` equals `3`. -/
private example :
    let f : ℚ⸨X⸩ :=
      algebraMap ℚ⟦X⟧ ℚ⸨X⸩ (1 + PowerSeries.X) * algebraMap ℚ⟦X⟧ ℚ⸨X⸩ PowerSeries.X ^ (3 : ℤ)
    powerSeriesResidueFieldEquiv ℚ (exteriorPower.zeroEquiv (ResidueField ℚ⟦X⟧)
      Ω[ResidueField ℚ⟦X⟧⁄ℚ] (poincareResidue ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0
        ⟨dlogWedge ℚ ℚ⸨X⸩ ![f], dlogWedge_mem_logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ ![f]⟩)) = 3 := by
  intro f
  have hunit : IsUnit (1 + PowerSeries.X : ℚ⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  rw [poincareResidue_dlogWedge_one, map_intCast, Matrix.cons_val_zero,
    dvrOrder_eq_of_eq_mul_zpow ℚ⟦X⟧ ℚ⸨X⸩ PowerSeries.irreducible_X hunit.unit 3 (x := f) rfl]
  norm_num

/-- Boundary witness (unit vanishing): `1 + X ∈ ℚ⟦X⟧ˣ` has zero Poincaré residue under `dlog`. -/
private example :
    let u : ℚ⟦X⟧ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp :
      IsUnit (PowerSeries.constantCoeff (1 + PowerSeries.X : ℚ⟦X⟧)))).unit
    poincareResidue ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0 ⟨dlogWedge ℚ ℚ⸨X⸩ ![algebraMap ℚ⟦X⟧ ℚ⸨X⸩ (u : ℚ⟦X⟧)],
      dlogWedge_mem_logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ _⟩ = 0 := by
  intro u
  rw [show (⟨_, _⟩ : logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 1) = ⟨_, dlogWedge_mem_logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩
    (fun i => algebraMap ℚ⟦X⟧ ℚ⸨X⸩ ((![u] i : ℚ⟦X⟧ˣ) : ℚ⟦X⟧))⟩ from Subtype.ext <|
      congrArg (dlogWedge ℚ ℚ⸨X⸩) <| funext fun i => by simp [Fin.eq_zero i]]
  exact poincareResidue_dlogWedge_units ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0 ![u] _

/-- Higher-degree (`d = 1`, `2`-form) witness (Corollary 2):
`Res(dlog (u^2) ∧ dlog c) = 2 • dlog c̄`. -/
private example {F R K : Type*} [CommRing F] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra F R] [Field K] [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsFractionRing R K]
    [HasLogPoleBasis F R] {u : R} (hu : Irreducible u) (c : Rˣ) :
    poincareResidue F R K 1 ⟨dlogWedge F K ![algebraMap R K u ^ (2 : ℤ), algebraMap R K (c : R)],
      dlogWedge_mem_logDiffForms F R K _⟩ =
      (2 : ℤ) • dlogWedgeUnits F (ResidueField R)
        ![Units.map (residue R : R →* ResidueField R) c] := by
  let g : Fin 2 → K := Fin.cons (algebraMap R K ((1 : Rˣ) : R) * algebraMap R K u ^ (2 : ℤ))
    (fun j : Fin 1 => algebraMap R K ((![c] j : Rˣ) : R))
  rw [show (⟨_, _⟩ : logDiffForms F R K 2) = ⟨dlogWedge F K g, dlogWedge_mem_logDiffForms F R K g⟩
    from Subtype.ext <| congrArg (dlogWedge F K) <| funext fun i => by fin_cases i <;> simp [g],
    poincareResidue_dlogWedge_single_pole F R K hu 1 1 2 ![c]]
  exact congrArg ((2 : ℤ) • dlogWedgeUnits F (ResidueField R) ·) <|
    funext fun j => by simp [Fin.eq_zero j]

end Witnesses

end Cslib.ForMathlib.KaehlerForms
