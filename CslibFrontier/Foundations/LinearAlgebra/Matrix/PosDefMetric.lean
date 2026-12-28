/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import CslibFrontier.Foundations.Analysis.Lattice.Sublattice

/-!
# Positive-Definite Matrix Inner-Product Space and Inverse-Diagonal Bound

This module provides a standalone wrapper `Cslib.ForMathlib.Matrix.MetricVec` equipping
`Fin m → ℝ` with the inner product `⟪x, y⟫ = x ⬝ᵥ (M *ᵥ y)` induced by any positive-definite real
matrix `M`, together with its embedded integer lattice `ℤ^m` and a generic diagonal upper bound
on `M⁻¹`.

## Main definitions

* `Cslib.ForMathlib.Matrix.MetricVec`: `Fin m → ℝ` endowed with the `M.PosDef`-induced
  `NormedAddCommGroup`, `InnerProductSpace ℝ`, `FiniteDimensional ℝ`, and `BorelSpace` instances
  without typeclass conflicts on `Pi`.
* `Cslib.ForMathlib.Matrix.MetricVec.linearEquiv`: linear equivalence
  `MetricVec hM ≃ₗ[ℝ] (Fin m → ℝ)`.
* `Cslib.ForMathlib.Matrix.MetricVec.stdBasis`: standard basis vectors inside `MetricVec hM`.
* `Cslib.ForMathlib.Matrix.MetricVec.intLattice`: integer lattice `ℤ^m` inside `MetricVec hM`
  with `DiscreteTopology` and `IsZLattice ℝ` instances.

## Main results

* `Cslib.ForMathlib.Matrix.MetricVec.inner_eq`, `Cslib.ForMathlib.Matrix.MetricVec.norm_sq_eq`:
  inner product and squared norm formulas.
* `Cslib.ForMathlib.Matrix.MetricVec.linearIndependent_stdBasis`,
  `Cslib.ForMathlib.Matrix.MetricVec.inner_stdBasis`,
  `Cslib.ForMathlib.Matrix.MetricVec.mem_intLattice_iff`: standard basis and integer lattice API.
* `Cslib.ForMathlib.Matrix.inv_diag_le_of_dotProduct_ge`: diagonal upper bound `M⁻¹ i i <= r2⁻¹`
  from a quadratic lower bound `r2 * (y ⬝ᵥ y) <= y ⬝ᵥ (M *ᵥ y)`.
-/

public section

open InnerProductSpace

namespace Cslib.ForMathlib.Matrix

open scoped BigOperators RealInnerProductSpace _root_.Matrix

/-- Real vector space `Fin m → ℝ` equipped with the positive-definite inner product
`⟪x, y⟫ = x ⬝ᵥ (M *ᵥ y)` determined by `hM : M.PosDef`. Carrying `hM` as a type parameter gives
global `NormedAddCommGroup`, `InnerProductSpace ℝ`, `FiniteDimensional ℝ`, and `BorelSpace`
instances with no typeclass conflict against `Pi`. -/
@[ext]
structure MetricVec {m : ℕ} {M : _root_.Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) where
  /-- Underlying coordinate vector in `Fin m → ℝ`. -/
  val : Fin m → ℝ

namespace MetricVec

variable {m : ℕ} {M : _root_.Matrix (Fin m) (Fin m) ℝ} {hM : M.PosDef}

instance : AddCommGroup (MetricVec hM) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := MetricVec.ext (add_assoc a.val b.val c.val)
  zero_add a := MetricVec.ext (zero_add a.val)
  add_zero a := MetricVec.ext (add_zero a.val)
  nsmul_zero a := MetricVec.ext (zero_nsmul a.val)
  nsmul_succ n a := MetricVec.ext (succ_nsmul a.val n)
  zsmul_zero' a := MetricVec.ext (zero_zsmul a.val)
  zsmul_succ' n a := MetricVec.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    push_cast
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := MetricVec.ext (by
    change (Int.negSucc n) • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul]
    simp)
  neg_add_cancel a := MetricVec.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := MetricVec.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := MetricVec.ext (add_comm a.val b.val)

instance : Module ℝ (MetricVec hM) where
  smul r x := ⟨r • x.val⟩
  one_smul a := MetricVec.ext (one_smul ℝ a.val)
  mul_smul r s a := MetricVec.ext (mul_smul r s a.val)
  smul_zero r := MetricVec.ext (smul_zero r)
  smul_add r a b := MetricVec.ext (smul_add r a.val b.val)
  add_smul r s a := MetricVec.ext (add_smul r s a.val)
  zero_smul a := MetricVec.ext (zero_smul ℝ a.val)

@[simp, scoped grind =] theorem zero_val : (0 : MetricVec hM).val = 0 := rfl
@[simp, scoped grind =] theorem add_val (x y : MetricVec hM) : (x + y).val = x.val + y.val := rfl
@[simp, scoped grind =] theorem neg_val (x : MetricVec hM) : (-x).val = -x.val := rfl
@[simp, scoped grind =] theorem sub_val (x y : MetricVec hM) : (x - y).val = x.val - y.val := rfl
@[simp, scoped grind =] theorem nsmul_val (n : ℕ) (x : MetricVec hM) :
    (n • x).val = n • x.val := rfl
@[simp, scoped grind =] theorem zsmul_val (n : ℤ) (x : MetricVec hM) :
    (n • x).val = n • x.val := rfl
@[simp, scoped grind =] theorem smul_val (r : ℝ) (x : MetricVec hM) :
    (r • x).val = r • x.val := rfl

@[simp, scoped grind =] theorem sum_val {ι : Type*} (s : Finset ι) (f : ι → MetricVec hM) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `LinearEquiv` identifying `MetricVec hM` with `Fin m → ℝ`. -/
@[expose] def linearEquiv (hM : M.PosDef) : MetricVec hM ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun := MetricVec.val
  invFun := MetricVec.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ (MetricVec hM) :=
  Module.Finite.equiv (linearEquiv hM).symm

/-- Inner-product core on `MetricVec hM` defined by `⟪x, y⟫ = x.val ⬝ᵥ (M *ᵥ y.val)`. -/
@[instance_reducible, expose] noncomputable def core (hM : M.PosDef) :
    InnerProductSpace.Core ℝ (MetricVec hM) where
  inner x y := x.val ⬝ᵥ (M *ᵥ y.val)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose,
      show Mᵀ = M from by simpa [_root_.Matrix.IsHermitian] using hM.isHermitian, dotProduct_comm]
  re_inner_nonneg x := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg x.val
  definite x hx := by
    apply MetricVec.ext
    by_contra hne
    change x.val ≠ 0 at hne
    have hpos := (_root_.Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hne
    rw [star_trivial] at hpos
    linarith
  add_left x y z := add_dotProduct x.val y.val (M *ᵥ z.val)
  smul_left x y r := by
    simp [smul_dotProduct]

noncomputable instance : NormedAddCommGroup (MetricVec hM) :=
  (core hM).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (MetricVec hM) :=
  InnerProductSpace.ofCore (core hM).toCore

noncomputable instance : MeasurableSpace (MetricVec hM) :=
  borel (MetricVec hM)

noncomputable instance : BorelSpace (MetricVec hM) :=
  ⟨rfl⟩

/-- Explicit inner product formula in `MetricVec hM`. -/
theorem inner_eq (x y : MetricVec hM) : ⟪x, y⟫ = x.val ⬝ᵥ (M *ᵥ y.val) := rfl

/-- Squared norm in `MetricVec hM` equals the quadratic form `x.val ⬝ᵥ (M *ᵥ x.val)`. -/
theorem norm_sq_eq (x : MetricVec hM) : ‖x‖ ^ 2 = x.val ⬝ᵥ (M *ᵥ x.val) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

/-- Standard basis vectors `e_0, ..., e_{m - 1}` inside `MetricVec hM`. -/
@[expose] def stdBasis (hM : M.PosDef) (i : Fin m) : MetricVec hM :=
  ⟨Pi.single i (1 : ℝ)⟩

/-- Real linear independence of `MetricVec.stdBasis hM`. -/
theorem linearIndependent_stdBasis (hM : M.PosDef) : LinearIndependent ℝ (stdBasis hM) := by
  have hlin : stdBasis hM = (linearEquiv hM).symm ∘ Pi.basisFun ℝ (Fin m) := by
    funext i
    simp [stdBasis, linearEquiv, Pi.basisFun_apply]
  rw [hlin]
  exact (Pi.basisFun ℝ (Fin m)).linearIndependent.map' (linearEquiv hM).symm.toLinearMap
    (LinearEquiv.ker _)

/-- Inner product of standard basis vectors in `MetricVec hM` equals `M i j`. -/
@[simp, scoped grind =] theorem inner_stdBasis (hM : M.PosDef) (i j : Fin m) :
    ⟪stdBasis hM i, stdBasis hM j⟫ = M i j := by
  rw [inner_eq]
  simp [stdBasis, _root_.Matrix.mulVec_single]

/-- Integer lattice `ℤ^m` embedded inside `MetricVec hM`. -/
@[expose] def intLattice (hM : M.PosDef) : Submodule ℤ (MetricVec hM) :=
  Submodule.span ℤ (Set.range (stdBasis hM))

noncomputable instance instDiscreteTopologySpan (hM : M.PosDef) :
    DiscreteTopology (Submodule.span ℤ (Set.range (stdBasis hM))) :=
  ZLattice.discreteTopology_span_int (linearIndependent_stdBasis hM)

noncomputable instance instDiscreteTopologyIntLattice (hM : M.PosDef) :
    DiscreteTopology (intLattice hM) :=
  instDiscreteTopologySpan hM

noncomputable instance instIsZLatticeIntLattice (hM : M.PosDef) :
    IsZLattice ℝ (intLattice hM) :=
  ⟨by
    rw [intLattice, Submodule.span_span_of_tower ℤ ℝ]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card (linearIndependent_stdBasis hM), Fintype.card_fin,
      (linearEquiv hM).finrank_eq, Module.finrank_fin_fun]⟩

/-- Membership characterization for `MetricVec.intLattice hM`. -/
theorem mem_intLattice_iff (hM : M.PosDef) (x : MetricVec hM) :
    x ∈ intLattice hM ↔ ∃ z : Fin m → ℤ, (⟨fun i => (z i : ℝ)⟩ : MetricVec hM) = x := by
  simp only [intLattice, Submodule.mem_span_range_iff_exists_fun]
  have hcoord (z : Fin m → ℤ) :
      (∑ c : Fin m, z c • stdBasis hM c) = (⟨fun i => (z i : ℝ)⟩ : MetricVec hM) := by
    apply MetricVec.ext
    funext i
    simp only [sum_val, zsmul_val, stdBasis, Finset.sum_apply, zsmul_eq_mul]
    rw [Finset.sum_eq_single i (fun c _ hne => by simp [hne.symm])
      (fun hm => (hm (Finset.mem_univ i)).elim)]
    simp
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (hcoord z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, hcoord z⟩

end MetricVec

/-- Generic diagonal upper bound for the inverse of a real matrix satisfying a coercive quadratic
lower bound: if `0 < r2` and `r2 * (y ⬝ᵥ y) <= y ⬝ᵥ (M *ᵥ y)` for all `y`, then
`M⁻¹ i i <= r2⁻¹`. -/
theorem inv_diag_le_of_dotProduct_ge {m : ℕ} {M : _root_.Matrix (Fin m) (Fin m) ℝ}
    {r2 : ℝ} (hr2 : 0 < r2) (hge : ∀ y : Fin m → ℝ, r2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y))
    (i : Fin m) :
    M⁻¹ i i ≤ r2⁻¹ := by
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hMv⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hle : r2 * (v ⬝ᵥ v) ≤ 0 := by simpa [hMv] using hge v
    have hpos : 0 < v ⬝ᵥ v := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hv0
      have hsum : v k * v k ≤ v ⬝ᵥ v :=
        Finset.single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ k)
      exact lt_of_lt_of_le (mul_self_pos.mpr hk) hsum
    linarith [mul_pos hr2 hpos]
  let y : Fin m → ℝ := M⁻¹ *ᵥ Pi.single i 1
  have hMy : M *ᵥ y = Pi.single i 1 := by
    rw [_root_.Matrix.mulVec_mulVec,
      _root_.Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
      _root_.Matrix.one_mulVec]
  have hyi : y ⬝ᵥ (M *ᵥ y) = M⁻¹ i i := by
    rw [hMy, dotProduct_single, mul_one]
    simp [y, _root_.Matrix.mulVec_single]
  have hge_y := hge y
  rw [hyi] at hge_y
  have hcs : (M⁻¹ i i) ^ 2 ≤ y ⬝ᵥ y := by
    have h1 : (y i) ^ 2 ≤ y ⬝ᵥ y := by
      have := Finset.single_le_sum (f := fun j => y j * y j) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)
      simpa only [dotProduct, sq] using this
    simpa [y, _root_.Matrix.mulVec_single] using h1
  have hmul : r2 * (M⁻¹ i i) ^ 2 ≤ M⁻¹ i i := (mul_le_mul_of_nonneg_left hcs hr2.le).trans hge_y
  have hpos : 0 ≤ M⁻¹ i i := (mul_nonneg hr2.le (sq_nonneg _)).trans hmul
  by_cases h0 : M⁻¹ i i = 0
  · rw [h0]
    positivity
  · have hpos' : 0 < M⁻¹ i i := lt_of_le_of_ne hpos (Ne.symm h0)
    rw [← one_div r2, le_div_iff₀ hr2]
    nlinarith

end Cslib.ForMathlib.Matrix
