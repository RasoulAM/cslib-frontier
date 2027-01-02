/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Conditionally linear functions and register subspaces

A *conditionally linear (CL) function* on an ambient vector space `ι → F` applies linear maps in
stages to disjoint *register subspaces* `V_S = {x : ι → F | ∀ i ∉ S, x i = 0}`, allowing each
stage's register subspace and linear map to depend on the outputs of previous stages
([Ji, Natarajan, Vidick, Wright and Yuen, §4.1, Definition 4.1][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)).

Because the CL structure lemma, sampler query interface, and introspection hiding tests all refer
to the stage-by-stage decomposition (which the evaluated function does not uniquely determine), we
model an `ℓ`-level CL function directly as an inductive *presentation* `Cslib.PCP.CL.CLFun F ι ℓ`
on the fixed ambient space `ι → F`:

* `Cslib.PCP.CL.regProj S` and `Cslib.PCP.CL.regComplProj S` project onto the register subspace
  `V_S` and its complement `V_{Sᶜ}` without requiring `[Fintype ι]`.
* `Cslib.PCP.CL.RegLinear F S` packages an endomorphism of `ι → F` that reads only coordinates in
  `S` and writes only coordinates in `S` (`proj_S ∘ L ∘ proj_S = L`), matching `L₁ : V_S → V_S`
  while avoiding dependent-type transport across stages.
* `Cslib.PCP.CL.CLFun F ι ℓ` is either `zero` (level `0`) or `cons S L₁ next` (level `ℓ + 1`),
  evaluating by `L₁ x + (next (L₁ x)).eval (regComplProj S x)`.
* `Cslib.PCP.CL.CLFun.SupportedOn P T` states that every stage's register subspace lies inside the
  remaining coordinates of `T`; `Cslib.PCP.CL.CLFun.ExactlyOn P T` strengthens this so that the
  stage subspaces partition `T` along every execution path.
* `Cslib.PCP.CL.IsCLFun ℓ T f` is the extensional predicate that `f` is presented by some
  `ℓ`-level presentation supported on `T`.

Inline non-vacuity and separation witnesses at the end of the module verify that over `ZMod 2` on
`Fin 2`, every `1`-level CL function is linear whereas the `2`-level CL function
`x ↦ (x 0, x 0 * x 1)` is `ExactlyOn Finset.univ` and strictly nonlinear (`¬ IsCLFun 1`).

## Main definitions

* `Cslib.PCP.CL.regProj`, `Cslib.PCP.CL.regComplProj`: register coordinate projections.
* `Cslib.PCP.CL.RegLinear`: register-supported linear endomorphisms on `V_S`, with `id`,
  `ofLinearMap`, `extend`, and `directSum`.
* `Cslib.PCP.CL.CLFun`: inductive presentations of `ℓ`-level conditionally linear functions.
* `Cslib.PCP.CL.CLFun.eval`, `Cslib.PCP.CL.CLFun.SupportedOn`, `Cslib.PCP.CL.CLFun.ExactlyOn`,
  `Cslib.PCP.CL.CLFun.lift`, `Cslib.PCP.CL.CLFun.liftN`: evaluation, support invariants, and
  level padding.
* `Cslib.PCP.CL.IsCLFun`: extensional conditionally linear functions on `V_T`.

## Main results

* `Cslib.PCP.CL.CLFun.SupportedOn.eval_reads_only`,
  `Cslib.PCP.CL.CLFun.SupportedOn.eval_writes_only`: any CL presentation supported on `T` depends
  only on coordinates in `T` and vanishes outside `T`.
* `Cslib.PCP.CL.CLFun.eval_lift`, `Cslib.PCP.CL.CLFun.SupportedOn.exactlyOn_lift`,
  `Cslib.PCP.CL.IsCLFun.exists_exactlyOn`: level padding (Remark 4.4) preserves evaluation and
  upgrades `SupportedOn T` to `ExactlyOn T` (at the same level for `ℓ ≥ 1`, or at level `ℓ + 1` in
  general).
* `Cslib.PCP.CL.IsCLFun.map_add_of_one`, `Cslib.PCP.CL.IsCLFun.map_smul_of_one`: every
  `1`-level CL function is `F`-linear on `ι → F` (Remark 4.2), separating level `1` from level `2`.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §4.1 (Definition 4.1, Remark 4.2, Remark 4.4, and Lemma 4.6).
* Architectural design of presentation-based `CLFun` and ambient-space `RegLinear` informed by
  Thomas Vidick, `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; reference only, no code copied).
-/

public section

namespace Cslib.PCP.CL

universe u v

section Register

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι]

/-- Coordinate projection onto the register subspace `V_S`: keeps coordinates in `S` and zeroes all
other coordinates. -/
@[expose] def regProj (S : Finset ι) : (ι → F) →ₗ[F] (ι → F) where
  toFun x i := if i ∈ S then x i else 0
  map_add' x y := by
    ext i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' c x := by
    ext i
    by_cases h : i ∈ S <;> simp [h]

/-- Coordinate projection onto the complementary register subspace `V_{Sᶜ}`: zeroes coordinates in
`S` and keeps all other coordinates. Works without `[Fintype ι]`. -/
@[expose] def regComplProj (S : Finset ι) : (ι → F) →ₗ[F] (ι → F) where
  toFun x i := if i ∈ S then 0 else x i
  map_add' x y := by
    ext i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' c x := by
    ext i
    by_cases h : i ∈ S <;> simp [h]

/-- Coordinate evaluation of `regProj S`. -/
@[simp, scoped grind =]
theorem regProj_apply (S : Finset ι) (x : ι → F) (i : ι) :
    regProj S x i = if i ∈ S then x i else 0 :=
  rfl

/-- Coordinate evaluation of `regComplProj S`. -/
@[simp, scoped grind =]
theorem regComplProj_apply (S : Finset ι) (x : ι → F) (i : ι) :
    regComplProj S x i = if i ∈ S then 0 else x i :=
  rfl

/-- Composing two register projections projects onto the intersection of their index sets. -/
@[simp, scoped grind =]
theorem regProj_regProj (S T : Finset ι) (x : ι → F) :
    regProj S (regProj T x) = regProj (S ∩ T) x := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

/-- Composing two complementary register projections zeroes the union of their index sets. -/
@[simp, scoped grind =]
theorem regComplProj_regComplProj (S T : Finset ι) (x : ι → F) :
    regComplProj S (regComplProj T x) = regComplProj (S ∪ T) x := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

/-- Projecting onto `S` after zeroing `T` projects onto `S \ T`. -/
@[simp, scoped grind =]
theorem regProj_regComplProj (S T : Finset ι) (x : ι → F) :
    regProj S (regComplProj T x) = regProj (S \ T) x := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

/-- Zeroing `S` after projecting onto `T` projects onto `T \ S`. -/
@[simp, scoped grind =]
theorem regComplProj_regProj (S T : Finset ι) (x : ι → F) :
    regComplProj S (regProj T x) = regProj (T \ S) x := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

/-- Projecting onto the empty register set yields `0`. -/
@[simp, scoped grind =]
theorem regProj_empty (x : ι → F) : regProj (∅ : Finset ι) x = 0 := by
  ext i
  simp

/-- Zeroing the empty register set is the identity. -/
@[simp, scoped grind =]
theorem regComplProj_empty (x : ι → F) : regComplProj (∅ : Finset ι) x = x := by
  ext i
  simp

/-- Projecting onto all coordinates is the identity. -/
@[simp, scoped grind =]
theorem regProj_univ [Fintype ι] (x : ι → F) : regProj (Finset.univ : Finset ι) x = x := by
  ext i
  simp

/-- Zeroing all coordinates yields `0`. -/
@[simp, scoped grind =]
theorem regComplProj_univ [Fintype ι] (x : ι → F) :
    regComplProj (Finset.univ : Finset ι) x = 0 := by
  ext i
  simp

/-- On a finite index type, `regComplProj S` coincides with `regProj Sᶜ`. -/
@[scoped grind =]
theorem regComplProj_eq_regProj_compl [Fintype ι] (S : Finset ι) (x : ι → F) :
    regComplProj S x = regProj Sᶜ x := by
  ext i
  by_cases h : i ∈ S <;> simp [h]

/-- Every vector decomposes as the sum of its `S` and `Sᶜ` register projections. -/
@[simp, scoped grind =]
theorem regProj_add_regComplProj (S : Finset ι) (x : ι → F) :
    regProj S x + regComplProj S x = x := by
  ext i
  by_cases h : i ∈ S <;> simp [h]

/-- Register projections onto nested sets absorb the larger set on the inside. -/
theorem regProj_regProj_of_subset {S T : Finset ι} (h : S ⊆ T) (x : ι → F) :
    regProj S (regProj T x) = regProj S x := by
  rw [regProj_regProj, Finset.inter_eq_left.mpr h]

/-- Register projections onto nested sets absorb the larger set on the outside. -/
theorem regProj_regProj_of_subset' {S T : Finset ι} (h : S ⊆ T) (x : ι → F) :
    regProj T (regProj S x) = regProj S x := by
  rw [regProj_regProj, Finset.inter_eq_right.mpr h]

/-- Register projections onto disjoint sets compose to `0`. -/
theorem regProj_regProj_of_disjoint {S T : Finset ι} (h : Disjoint S T) (x : ι → F) :
    regProj S (regProj T x) = 0 := by
  rw [regProj_regProj, Finset.disjoint_iff_inter_eq_empty.mp h, regProj_empty]

/-- The projection onto a disjoint union is the sum of the component projections. -/
theorem regProj_union_of_disjoint {S T : Finset ι} (h : Disjoint S T) (x : ι → F) :
    regProj (S ∪ T) x = regProj S x + regProj T x := by
  ext i
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Finset.disjoint_left.mp h hS
    simp [hS, hT]
  · by_cases hT : i ∈ T <;> simp [hS, hT]

/-- A vector is fixed by `regProj S` iff it vanishes outside `S`. -/
theorem regProj_eq_self_iff {S : Finset ι} {x : ι → F} :
    regProj S x = x ↔ ∀ i, i ∉ S → x i = 0 := by
  constructor
  · intro h i hi
    simpa [hi] using (congrFun h i).symm
  · intro h
    ext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, h i hi]

/-- Two vectors have the same projection on `S` iff they agree on every coordinate in `S`. -/
theorem regProj_eq_regProj_iff {S : Finset ι} {x y : ι → F} :
    regProj S x = regProj S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro h i hi
    have hi' := congrFun h i
    simpa [hi] using hi'
  · intro h
    ext i
    by_cases hi : i ∈ S
    · simp [hi, h i hi]
    · simp [hi]

/-- A linear endomorphism of `ι → F` supported on the register subspace `V_S`: it reads only
coordinates in `S` and writes only coordinates in `S`. -/
@[ext]
structure RegLinear (F : Type u) [Semiring F] {ι : Type v} [DecidableEq ι] (S : Finset ι) where
  /-- The underlying linear endomorphism of `ι → F`. -/
  toLinearMap : (ι → F) →ₗ[F] (ι → F)
  /-- `toLinearMap` depends only on coordinates in `S`. -/
  reads_only : ∀ x : ι → F, toLinearMap (regProj S x) = toLinearMap x
  /-- `toLinearMap` outputs vectors supported on `S`. -/
  writes_only : ∀ x : ι → F, regProj S (toLinearMap x) = toLinearMap x

namespace RegLinear

instance (S : Finset ι) : CoeFun (RegLinear F S) (fun _ => (ι → F) → (ι → F)) where
  coe L := L.toLinearMap

/-- Applying `L` after `regProj S` equals `L x`. -/
@[simp, scoped grind =]
theorem apply_regProj {S : Finset ι} (L : RegLinear F S) (x : ι → F) :
    L (regProj S x) = L x :=
  L.reads_only x

/-- Projecting `L x` onto `S` equals `L x`. -/
@[simp, scoped grind =]
theorem regProj_apply {S : Finset ι} (L : RegLinear F S) (x : ι → F) :
    regProj S (L x) = L x :=
  L.writes_only x

/-- `L` maps `0` to `0`. -/
@[simp, scoped grind =]
theorem map_zero {S : Finset ι} (L : RegLinear F S) : L 0 = 0 :=
  L.toLinearMap.map_zero

/-- `L` preserves addition. -/
@[simp, scoped grind =]
theorem map_add {S : Finset ι} (L : RegLinear F S) (x y : ι → F) : L (x + y) = L x + L y :=
  L.toLinearMap.map_add x y

/-- `L` preserves scalar multiplication. -/
@[scoped grind =]
theorem map_smul {S : Finset ι} (L : RegLinear F S) (c : F) (x : ι → F) :
    L (c • x) = c • L x :=
  L.toLinearMap.map_smul c x

/-- `L x` vanishes on every coordinate outside `S`. -/
theorem apply_of_not_mem {S : Finset ι} (L : RegLinear F S) (x : ι → F) {i : ι} (hi : i ∉ S) :
    L x i = 0 :=
  regProj_eq_self_iff.mp (L.writes_only x) i hi

/-- `L x` agrees on any two inputs that agree on `S`. -/
theorem apply_eq_of_eq_on {S : Finset ι} (L : RegLinear F S) {x y : ι → F}
    (h : ∀ i ∈ S, x i = y i) : L x = L y := by
  rw [← L.reads_only x, ← L.reads_only y, regProj_eq_regProj_iff.mpr h]

/-- `L` vanishes on vectors projected onto the complement of a superset of `S`. -/
theorem apply_regComplProj_of_subset {S T : Finset ι} (L : RegLinear F S) (h : S ⊆ T)
    (x : ι → F) : L (regComplProj T x) = 0 := by
  rw [← L.reads_only, regProj_regComplProj, Finset.sdiff_eq_empty_iff_subset.mpr h,
    Cslib.PCP.CL.regProj_empty, L.map_zero]

/-- Projecting `L x` onto a set disjoint from `S` gives `0`. -/
theorem regProj_apply_of_disjoint {S T : Finset ι} (L : RegLinear F S) (h : Disjoint T S)
    (x : ι → F) : regProj T (L x) = 0 := by
  rw [← L.writes_only x, regProj_regProj_of_disjoint h]

/-- Projecting `L x` onto a superset of `S` leaves `L x` unchanged. -/
theorem regProj_apply_of_subset {S T : Finset ι} (L : RegLinear F S) (h : S ⊆ T) (x : ι → F) :
    regProj T (L x) = L x := by
  rw [← L.writes_only x, regProj_regProj_of_subset' h, L.writes_only]

/-- Zeroing a set disjoint from `S` leaves `L x` unchanged. -/
theorem regComplProj_apply_of_disjoint {S T : Finset ι} (L : RegLinear F S) (h : Disjoint T S)
    (x : ι → F) : regComplProj T (L x) = L x := by
  rw [← L.writes_only x, regComplProj_regProj,
    Finset.sdiff_eq_self_of_disjoint h.symm, L.writes_only]

/-- The zero register linear map on `V_S`. -/
instance (S : Finset ι) : Zero (RegLinear F S) where
  zero :=
    { toLinearMap := 0
      reads_only := fun _ => rfl
      writes_only := fun _ => by simp }

/-- Evaluation of the zero register linear map. -/
@[simp, scoped grind =]
theorem zero_apply {S : Finset ι} (x : ι → F) : (0 : RegLinear F S) x = 0 :=
  rfl

/-- The identity register linear map on `V_S`, acting as `regProj S`. -/
@[expose] def id (S : Finset ι) : RegLinear F S where
  toLinearMap := regProj S
  reads_only x := by simp
  writes_only x := by simp

/-- Evaluation of `RegLinear.id S`. -/
@[simp, scoped grind =]
theorem id_apply (S : Finset ι) (x : ι → F) : (id (F := F) S) x = regProj S x :=
  rfl

/-- Sandwich an arbitrary linear map `f` into `RegLinear F S` as `regProj S ∘ f ∘ regProj S`. -/
@[expose] def ofLinearMap (S : Finset ι) (f : (ι → F) →ₗ[F] (ι → F)) : RegLinear F S where
  toLinearMap := (regProj S).comp (f.comp (regProj S))
  reads_only x := by simp
  writes_only x := by simp

/-- Evaluation of `RegLinear.ofLinearMap`. -/
@[simp, scoped grind =]
theorem ofLinearMap_apply (S : Finset ι) (f : (ι → F) →ₗ[F] (ι → F)) (x : ι → F) :
    ofLinearMap S f x = regProj S (f (regProj S x)) :=
  rfl

/-- Pointwise sum of two register linear maps on the same register subspace `V_S`. -/
instance (S : Finset ι) : Add (RegLinear F S) where
  add L₁ L₂ :=
    { toLinearMap := L₁.toLinearMap + L₂.toLinearMap
      reads_only := fun x => by
        simp only [LinearMap.add_apply, L₁.reads_only, L₂.reads_only]
      writes_only := fun x => by
        simp only [LinearMap.add_apply, LinearMap.map_add, L₁.writes_only, L₂.writes_only] }

/-- Evaluation of the sum of two register linear maps on `V_S`. -/
@[simp, scoped grind =]
theorem add_apply {S : Finset ι} (L₁ L₂ : RegLinear F S) (x : ι → F) :
    (L₁ + L₂) x = L₁ x + L₂ x :=
  rfl

/-- Extend a register linear map from `S` to a superset `T`. -/
@[expose] def extend {S T : Finset ι} (h : S ⊆ T) (L : RegLinear F S) : RegLinear F T where
  toLinearMap := L.toLinearMap
  reads_only x := by
    rw [← L.reads_only (regProj T x), regProj_regProj_of_subset h, L.reads_only]
  writes_only x := L.regProj_apply_of_subset h x

/-- Evaluation of `RegLinear.extend`. -/
@[simp, scoped grind =]
theorem extend_apply {S T : Finset ι} (h : S ⊆ T) (L : RegLinear F S) (x : ι → F) :
    L.extend h x = L x :=
  rfl

/-- Direct sum of two register linear maps `L₁` on `S` and `L₂` on `T`, yielding a map on `S ∪ T`.
Evaluating gives `L₁ x + L₂ x` unconditionally; when `Disjoint S T`, projecting onto `S` or `T`
recovers each summand. -/
@[expose] def directSum {S T : Finset ι} (L₁ : RegLinear F S) (L₂ : RegLinear F T) :
    RegLinear F (S ∪ T) :=
  L₁.extend Finset.subset_union_left + L₂.extend Finset.subset_union_right

/-- Evaluation of `RegLinear.directSum`. -/
@[simp, scoped grind =]
theorem directSum_apply {S T : Finset ι} (L₁ : RegLinear F S) (L₂ : RegLinear F T) (x : ι → F) :
    (L₁.directSum L₂) x = L₁ x + L₂ x :=
  rfl

/-- Projecting a disjoint direct sum onto the left register recovers the left map. -/
theorem regProj_left_directSum {S T : Finset ι} (L₁ : RegLinear F S) (L₂ : RegLinear F T)
    (h : Disjoint S T) (x : ι → F) : regProj S ((L₁.directSum L₂) x) = L₁ x := by
  simp [L₂.regProj_apply_of_disjoint h]

/-- Projecting a disjoint direct sum onto the right register recovers the right map. -/
theorem regProj_right_directSum {S T : Finset ι} (L₁ : RegLinear F S) (L₂ : RegLinear F T)
    (h : Disjoint S T) (x : ι → F) : regProj T ((L₁.directSum L₂) x) = L₂ x := by
  simp [L₁.regProj_apply_of_disjoint h.symm]

end RegLinear

end Register

/-! ## Conditionally linear presentations -/

/-- Inductive presentation of an `ℓ`-level **conditionally linear (CL) function** on `ι → F`
([Ji, Natarajan, Vidick, Wright and Yuen, §4.1, Definition 4.1][JNVWY2020]).

`cons S L₁ next` presents `x ↦ L₁ x + (next (L₁ x)).eval (regComplProj S x)`, storing the stage
register subspace `S` and linear map `L₁ : RegLinear F S` explicitly so downstream structure and
sampler queries do not rely on non-canonical choice. -/
inductive CLFun (F : Type u) [Semiring F] (ι : Type v) [DecidableEq ι] : ℕ → Type (max u v)
  /-- The unique `0`-level presentation, evaluating to `0`. -/
  | zero : CLFun F ι 0
  /-- An `(ℓ + 1)`-level presentation: stage subspace `S`, stage linear map `L₁`, and
  continuation `next` selected by the stage output `L₁ x`. -/
  | cons {ℓ : ℕ} (S : Finset ι) (L₁ : RegLinear F S)
      (next : (ι → F) → CLFun F ι ℓ) : CLFun F ι (ℓ + 1)

namespace CLFun

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι] {ℓ : ℕ}

/-- Every `0`-level presentation is `CLFun.zero`. -/
theorem eq_zero (P : CLFun F ι 0) : P = zero := by
  cases P
  rfl

/-- Evaluation of a conditionally linear presentation on `x : ι → F`. -/
@[expose] def eval : {ℓ : ℕ} → CLFun F ι ℓ → (ι → F) → (ι → F)
  | _, zero, _ => 0
  | _, cons S L₁ next, x => L₁ x + (next (L₁ x)).eval (regComplProj S x)

/-- Evaluation of `CLFun.zero`. -/
@[simp, scoped grind =]
theorem eval_zero (x : ι → F) : (zero : CLFun F ι 0).eval x = 0 :=
  rfl

/-- Evaluation of `CLFun.cons`. -/
@[simp, scoped grind =]
theorem eval_cons {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ)
    (x : ι → F) :
    (cons S L₁ next).eval x = L₁ x + (next (L₁ x)).eval (regComplProj S x) :=
  rfl

/-- `P.SupportedOn T` states that `P` is a presentation on the register subspace `V_T`: its first
register subspace lies in `T`, and every continuation is supported on `T \ S`. -/
@[expose] def SupportedOn : {ℓ : ℕ} → CLFun F ι ℓ → Finset ι → Prop
  | _, zero, _ => True
  | _, cons S _ next, T => S ⊆ T ∧ ∀ v, (next v).SupportedOn (T \ S)

/-- `CLFun.zero` is supported on every coordinate set `T`. -/
@[simp]
theorem supportedOn_zero (T : Finset ι) : (zero : CLFun F ι 0).SupportedOn T :=
  trivial

/-- Unfolding `SupportedOn` at `CLFun.cons`. -/
@[simp]
theorem supportedOn_cons {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ)
    (T : Finset ι) :
    (cons S L₁ next).SupportedOn T ↔ S ⊆ T ∧ ∀ v, (next v).SupportedOn (T \ S) :=
  Iff.rfl

/-- `SupportedOn` is monotone in the ambient coordinate set `T`. -/
theorem SupportedOn.mono {P : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (h : T ⊆ T') : P.SupportedOn T' := by
  induction P generalizing T T' with
  | zero => trivial
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    exact ⟨hS.trans h, fun v => ih v (hnext v) (Finset.sdiff_subset_sdiff h Finset.Subset.rfl)⟩

/-- `P.ExactlyOn T` strengthens `SupportedOn T` by requiring that the stage register subspaces
exhaust `T` with no leftover coordinates at level `0`
(JNVWY2020, §4.1, Lemma 4.6, condition 2). -/
@[expose] def ExactlyOn : {ℓ : ℕ} → CLFun F ι ℓ → Finset ι → Prop
  | _, zero, T => T = ∅
  | _, cons S _ next, T => S ⊆ T ∧ ∀ v, (next v).ExactlyOn (T \ S)

/-- `CLFun.zero` is exact on `T` iff `T = ∅`. -/
@[simp, scoped grind =]
theorem exactlyOn_zero (T : Finset ι) : (zero : CLFun F ι 0).ExactlyOn T ↔ T = ∅ :=
  Iff.rfl

/-- Unfolding `ExactlyOn` at `CLFun.cons`. -/
@[simp]
theorem exactlyOn_cons {S : Finset ι} (L₁ : RegLinear F S) (next : (ι → F) → CLFun F ι ℓ)
    (T : Finset ι) :
    (cons S L₁ next).ExactlyOn T ↔ S ⊆ T ∧ ∀ v, (next v).ExactlyOn (T \ S) :=
  Iff.rfl

/-- Every exact presentation on `T` is supported on `T`. -/
theorem ExactlyOn.supportedOn {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) :
    P.SupportedOn T := by
  induction P generalizing T with
  | zero => trivial
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    exact ⟨hS, fun v => ih v (hnext v)⟩

/-- A presentation supported on `T` reads only coordinates in `T`. -/
theorem SupportedOn.eval_reads_only {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (x : ι → F) : P.eval (regProj T x) = P.eval x := by
  induction P generalizing T x with
  | zero => rfl
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    have hL : L₁ (regProj T x) = L₁ x := by
      rw [← L₁.reads_only (regProj T x), regProj_regProj_of_subset hS, L₁.reads_only]
    simp only [eval_cons, hL]
    congr 1
    have hsub : regProj (T \ S) (regComplProj S x) = regProj (T \ S) x := by
      rw [regProj_regComplProj]
      congr 1
      ext i
      simp
    rw [regComplProj_regProj, ih (L₁ x) (hnext (L₁ x)) x,
      ← ih (L₁ x) (hnext (L₁ x)) (regComplProj S x), hsub, ih (L₁ x) (hnext (L₁ x)) x]

/-- A presentation supported on `T` writes only coordinates in `T`. -/
theorem SupportedOn.eval_writes_only {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (x : ι → F) : regProj T (P.eval x) = P.eval x := by
  induction P generalizing T x with
  | zero => simp
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    simp only [eval_cons, LinearMap.map_add, L₁.regProj_apply_of_subset hS]
    congr 1
    have hsub := ih (L₁ x) (hnext (L₁ x)) (regComplProj S x)
    rw [← hsub, regProj_regProj_of_subset' Finset.sdiff_subset]

/-- A presentation supported on `T` vanishes at every coordinate outside `T`. -/
theorem SupportedOn.eval_apply_of_not_mem {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (x : ι → F) {i : ι} (hi : i ∉ T) : P.eval x i = 0 :=
  regProj_eq_self_iff.mp (hP.eval_writes_only x) i hi

/-- A presentation supported on `T` agrees on inputs that agree on `T`. -/
theorem SupportedOn.eval_eq_of_eq_on {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    {x y : ι → F} (h : ∀ i ∈ T, x i = y i) : P.eval x = P.eval y := by
  rw [← hP.eval_reads_only x, ← hP.eval_reads_only y, regProj_eq_regProj_iff.mpr h]

/-- Projecting the output of `P` onto a set disjoint from `T` yields `0`. -/
theorem SupportedOn.regProj_eval_of_disjoint {P : CLFun F ι ℓ} {T U : Finset ι}
    (hP : P.SupportedOn T) (h : Disjoint U T) (x : ι → F) : regProj U (P.eval x) = 0 := by
  rw [← hP.eval_writes_only x, regProj_regProj_of_disjoint h]

/-- Zeroing a set disjoint from `T` leaves `P.eval x` unchanged. -/
theorem SupportedOn.regComplProj_eval_of_disjoint {P : CLFun F ι ℓ} {T U : Finset ι}
    (hP : P.SupportedOn T) (h : Disjoint U T) (x : ι → F) :
    regComplProj U (P.eval x) = P.eval x := by
  rw [← hP.eval_writes_only x, regComplProj_regProj,
    Finset.sdiff_eq_self_of_disjoint h.symm, hP.eval_writes_only]

/-! ## Level padding (`lift` and `liftN`) -/

/-- Append one zero-map stage at the bottom of `P` absorbing the remaining coordinates of `T`
(JNVWY2020, §4.1, Remark 4.4). Using `T = ∅` preserves `ExactlyOn`; using the full support `T`
upgrades `SupportedOn T` to `ExactlyOn T`. -/
@[expose] def lift (T : Finset ι) : {ℓ : ℕ} → CLFun F ι ℓ → CLFun F ι (ℓ + 1)
  | _, zero => cons T 0 fun _ => zero
  | _, cons S L₁ next => cons S L₁ fun v => (next v).lift (T \ S)

/-- Padding `CLFun.zero` with `T`. -/
@[simp, scoped grind =]
theorem lift_zero (T : Finset ι) :
    (zero : CLFun F ι 0).lift T = cons T 0 fun _ => zero :=
  rfl

/-- Padding `CLFun.cons` pushes `T \ S` into the continuation. -/
@[simp, scoped grind =]
theorem lift_cons (T : Finset ι) {S : Finset ι} (L₁ : RegLinear F S)
    (next : (ι → F) → CLFun F ι ℓ) :
    (cons S L₁ next).lift T = cons S L₁ fun v => (next v).lift (T \ S) :=
  rfl

/-- Padding by one zero level does not change the evaluated function. -/
@[simp, scoped grind =]
theorem eval_lift (T : Finset ι) (P : CLFun F ι ℓ) (x : ι → F) :
    (P.lift T).eval x = P.eval x := by
  induction P generalizing T x with
  | zero => simp
  | cons S L₁ next ih =>
    simp [ih]

/-- `lift T'` preserves `SupportedOn T` whenever `T' ⊆ T`. -/
theorem SupportedOn.lift {P : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (h : T' ⊆ T) : (P.lift T').SupportedOn T := by
  induction P generalizing T T' with
  | zero => exact ⟨h, fun _ => trivial⟩
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    exact ⟨hS, fun v => ih v (hnext v) (Finset.sdiff_subset_sdiff h Finset.Subset.rfl)⟩

/-- Padding a `SupportedOn T` presentation by `lift T` makes it `ExactlyOn T`. -/
theorem SupportedOn.exactlyOn_lift {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T) :
    (P.lift T).ExactlyOn T := by
  induction P generalizing T with
  | zero => exact ⟨Finset.Subset.rfl, fun _ => Finset.sdiff_self T⟩
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    exact ⟨hS, fun v => ih v (hnext v)⟩

/-- Padding an `ExactlyOn T` presentation by `lift ∅` preserves `ExactlyOn T`. -/
theorem ExactlyOn.lift_empty {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) :
    (P.lift ∅).ExactlyOn T := by
  induction P generalizing T with
  | zero =>
    have hT : T = ∅ := hP
    subst hT
    exact ⟨Finset.Subset.rfl, fun _ => by simp⟩
  | cons S L₁ next ih =>
    obtain ⟨hS, hnext⟩ := hP
    refine ⟨hS, fun v => ?_⟩
    simpa only [Finset.empty_sdiff] using ih v (hnext v)

/-- Append `n` trivial zero-map levels at the bottom of `P` (absorbing `T` on the first padded
level and `∅` thereafter). -/
@[expose] def liftN (T : Finset ι) : (n : ℕ) → CLFun F ι ℓ → CLFun F ι (ℓ + n)
  | 0, P => P
  | 1, P => P.lift T
  | n + 2, P => (P.liftN T (n + 1)).lift ∅

/-- Zero levels of padding leaves `P` unchanged. -/
@[simp, scoped grind =]
theorem liftN_zero (T : Finset ι) (P : CLFun F ι ℓ) : P.liftN T 0 = P :=
  rfl

/-- One level of padding is `CLFun.lift`. -/
@[simp, scoped grind =]
theorem liftN_one (T : Finset ι) (P : CLFun F ι ℓ) : P.liftN T 1 = P.lift T :=
  rfl

/-- Additional levels of padding append empty zero stages. -/
@[simp, scoped grind =]
theorem liftN_succ_succ (T : Finset ι) (n : ℕ) (P : CLFun F ι ℓ) :
    P.liftN T (n + 2) = (P.liftN T (n + 1)).lift ∅ :=
  rfl

/-- Padding by `n` zero levels does not change the evaluated function. -/
@[simp, scoped grind =]
theorem eval_liftN (T : Finset ι) (n : ℕ) (P : CLFun F ι ℓ) (x : ι → F) :
    (P.liftN T n).eval x = P.eval x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact eval_lift T P x
    | succ n =>
      rw [liftN_succ_succ, eval_lift, ih]

/-- `liftN T' n` preserves `SupportedOn T` whenever `T' ⊆ T`. -/
theorem SupportedOn.liftN {P : CLFun F ι ℓ} {T T' : Finset ι} (hP : P.SupportedOn T)
    (h : T' ⊆ T) (n : ℕ) : (P.liftN T' n).SupportedOn T := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    cases n with
    | zero => exact hP.lift h
    | succ n => exact ih.lift (Finset.empty_subset T)

/-- Padding a `SupportedOn T` presentation by `n + 1` levels with `liftN T` makes it
`ExactlyOn T`. -/
theorem SupportedOn.exactlyOn_liftN_succ {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.SupportedOn T)
    (n : ℕ) : (P.liftN T (n + 1)).ExactlyOn T := by
  induction n with
  | zero => exact hP.exactlyOn_lift
  | succ n ih => exact ih.lift_empty

/-- Padding an `ExactlyOn T` presentation by `n` empty levels preserves `ExactlyOn T`. -/
theorem ExactlyOn.liftN_empty {P : CLFun F ι ℓ} {T : Finset ι} (hP : P.ExactlyOn T) (n : ℕ) :
    (P.liftN ∅ n).ExactlyOn T := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    cases n with
    | zero => exact hP.lift_empty
    | succ n => exact ih.lift_empty

/-- Every `1`-level CL presentation evaluates to a single register linear map. -/
theorem eval_one_eq_map (P : CLFun F ι 1) :
    ∃ (S : Finset ι) (L₁ : RegLinear F S), ∀ x, P.eval x = L₁ x := by
  cases P with
  | cons S L₁ next =>
    refine ⟨S, L₁, fun x => ?_⟩
    rw [eval_cons, (next (L₁ x)).eq_zero, eval_zero, add_zero]

/-- Any `(ℓ + 1)`-level presentation supported on `T` can be extended on its final stage to an
`ExactlyOn T` presentation of the same level `ℓ + 1` with identical evaluation. -/
theorem SupportedOn.exists_exactlyOn {P : CLFun F ι (ℓ + 1)} {T : Finset ι}
    (hP : P.SupportedOn T) :
    ∃ Q : CLFun F ι (ℓ + 1), Q.ExactlyOn T ∧ ∀ x, Q.eval x = P.eval x := by
  induction ℓ generalizing T with
  | zero =>
    cases P with
    | cons S L₁ next =>
      refine ⟨cons T (L₁.extend hP.1) fun _ => zero,
        ⟨Finset.Subset.rfl, fun _ => Finset.sdiff_self T⟩, fun x => ?_⟩
      simp [(next (L₁ x)).eq_zero]
  | succ ℓ ih =>
    cases P with
    | cons S L₁ next =>
      obtain ⟨hS, hnext⟩ := hP
      choose Q hQex hQeval using fun v => ih (hnext v)
      refine ⟨cons S L₁ Q, ⟨hS, hQex⟩, fun x => ?_⟩
      simp [hQeval]

end CLFun

/-- Extensional predicate: `f : (ι → F) → (ι → F)` is an `ℓ`-level conditionally linear function
on the register subspace `V_T` (JNVWY2020, §4.1, Definition 4.1). -/
@[expose] def IsCLFun {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι]
    (ℓ : ℕ) (T : Finset ι) (f : (ι → F) → (ι → F)) : Prop :=
  ∃ P : CLFun F ι ℓ, P.SupportedOn T ∧ ∀ x, P.eval x = f x

namespace IsCLFun

variable {F : Type u} [Semiring F] {ι : Type v} [DecidableEq ι]

/-- Every `0`-level CL function is identically `0`. -/
theorem eq_zero_of_zero {T : Finset ι} {f : (ι → F) → (ι → F)} (hf : IsCLFun 0 T f) (x : ι → F) :
    f x = 0 := by
  obtain ⟨P, -, hP⟩ := hf
  rw [← hP x, P.eq_zero, CLFun.eval_zero]

/-- Every `1`-level CL function is additive (JNVWY2020, §4.1, Remark 4.2). -/
theorem map_add_of_one {T : Finset ι} {f : (ι → F) → (ι → F)} (hf : IsCLFun 1 T f)
    (x y : ι → F) : f (x + y) = f x + f y := by
  obtain ⟨P, -, hP⟩ := hf
  obtain ⟨S, L₁, hL⟩ := P.eval_one_eq_map
  rw [← hP (x + y), ← hP x, ← hP y, hL, hL, hL, L₁.map_add]

/-- Every `1`-level CL function preserves scalar multiplication (JNVWY2020, §4.1, Remark 4.2). -/
theorem map_smul_of_one {T : Finset ι} {f : (ι → F) → (ι → F)} (hf : IsCLFun 1 T f)
    (c : F) (x : ι → F) : f (c • x) = c • f x := by
  obtain ⟨P, -, hP⟩ := hf
  obtain ⟨S, L₁, hL⟩ := P.eval_one_eq_map
  rw [← hP (c • x), ← hP x, hL, hL, L₁.map_smul]

/-- Every `ℓ`-level CL function on `T` is also an `(ℓ + 1)`-level CL function on `T`
(JNVWY2020, §4.1, Remark 4.4). -/
theorem lift {ℓ : ℕ} {T : Finset ι} {f : (ι → F) → (ι → F)} (hf : IsCLFun ℓ T f) :
    IsCLFun (ℓ + 1) T f := by
  obtain ⟨P, hS, hP⟩ := hf
  exact ⟨P.lift T, hS.lift Finset.Subset.rfl, fun x => by simp [hP]⟩

/-- Any `(ℓ + 1)`-level CL function on `T` has an `ExactlyOn T` presentation at the same level
`ℓ + 1`. -/
theorem exists_exactlyOn {ℓ : ℕ} {T : Finset ι} {f : (ι → F) → (ι → F)}
    (hf : IsCLFun (ℓ + 1) T f) :
    ∃ P : CLFun F ι (ℓ + 1), P.ExactlyOn T ∧ ∀ x, P.eval x = f x := by
  obtain ⟨P, hS, hP⟩ := hf
  obtain ⟨Q, hQex, hQeval⟩ := hS.exists_exactlyOn
  exact ⟨Q, hQex, fun x => (hQeval x).trans (hP x)⟩

/-- Any `ℓ`-level CL function on `T` has an `ExactlyOn T` presentation at level `ℓ + 1`
(covering `ℓ = 0` when `T` is nonempty). -/
theorem exists_exactlyOn_succ {ℓ : ℕ} {T : Finset ι} {f : (ι → F) → (ι → F)}
    (hf : IsCLFun ℓ T f) :
    ∃ P : CLFun F ι (ℓ + 1), P.ExactlyOn T ∧ ∀ x, P.eval x = f x :=
  hf.lift.exists_exactlyOn

end IsCLFun

/-! ### Concrete small-parameter positive and negative witnesses -/

section Witnesses

private def twoBitNonlinear : CLFun (ZMod 2) (Fin 2) 2 :=
  .cons {0} (RegLinear.id {0}) fun v =>
    .cons {1} (if v 0 = 1 then RegLinear.id {1} else 0) fun _ => .zero

private def twoBitProd (x : Fin 2 → ZMod 2) : Fin 2 → ZMod 2
  | 0 => x 0
  | 1 => x 0 * x 1

private example : twoBitNonlinear.ExactlyOn Finset.univ := by
  refine ⟨Finset.subset_univ _, fun _ => ⟨Finset.subset_iff.mpr (by decide), fun _ => ?_⟩⟩
  change ((Finset.univ : Finset (Fin 2)) \ {0}) \ {1} = ∅
  decide

private example :
    IsCLFun 2 Finset.univ twoBitProd ∧ ¬ IsCLFun 1 Finset.univ twoBitProd := by
  have heval : ∀ x : Fin 2 → ZMod 2, twoBitNonlinear.eval x = twoBitProd x := by
    intro x
    ext i
    have hlt : (x 0).val < 2 := ZMod.val_lt (x 0)
    rcases (by omega : (x 0).val = 0 ∨ (x 0).val = 1) with h0 | h0
    · have hx : x 0 = 0 := by
        simpa [h0] using (ZMod.natCast_zmod_val (x 0)).symm
      fin_cases i <;> simp [twoBitNonlinear, twoBitProd, hx]
    · have hx : x 0 = 1 := by
        simpa [h0] using (ZMod.natCast_zmod_val (x 0)).symm
      fin_cases i <;> simp [twoBitNonlinear, twoBitProd, hx]
  refine ⟨⟨twoBitNonlinear, ?_, heval⟩, fun h1 => ?_⟩
  · refine ⟨Finset.subset_univ _, fun _ => ⟨Finset.subset_iff.mpr (by decide), fun _ => trivial⟩⟩
  · let e₀ : Fin 2 → ZMod 2 := fun i => if i = 0 then 1 else 0
    let e₁ : Fin 2 → ZMod 2 := fun i => if i = 1 then 1 else 0
    have hadd := congrFun (h1.map_add_of_one e₀ e₁) 1
    simp [twoBitProd, e₀, e₁] at hadd

private example :
    ¬ IsCLFun 2 ({0} : Finset (Fin 2)) (id : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2)) := by
  rintro ⟨P, hP, heval⟩
  let e₁ : Fin 2 → ZMod 2 := fun i => if i = 1 then 1 else 0
  have h0 := hP.eval_apply_of_not_mem (x := e₁) (i := 1) (by decide)
  rw [heval] at h0
  simp [e₁] at h0

end Witnesses

end Cslib.PCP.CL
