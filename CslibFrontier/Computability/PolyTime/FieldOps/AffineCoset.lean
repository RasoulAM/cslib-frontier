/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.FieldOps.Kernel
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Pi
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD

/-!
# Executable affine-coset operations over represented fields

Executable construction, incremental equation enforcement, and intersection of nonempty affine
cosets in `F ^ cols` over an arbitrary represented field `ops : Cslib.FieldOps α`, reusing
`Cslib.FieldOps.kernelStep` and `Cslib.FieldOps.kernelBasisWord` from
`CslibFrontier.Computability.PolyTime.FieldOps.Kernel` without duplicating Gaussian elimination.

A nonempty affine coset `x₀ + W ⊆ F ^ cols` is stored as `Cslib.FieldOps.AffineCoset α` with
ambient dimension `cols`, origin `origin` of length `cols`, and a spanning family `basis` of
`cols` rows each of length `cols` (zeros and linear dependencies are permitted). Intersecting
`C₁` and `C₂` guards well-formedness to `none`, extracts a spanning annihilator of `C₂`'s
direction subspace via `ops.kernelBasisWord cols C₂.basis`, and folds `ops.addEquation` (which
shifts the origin when a pivot exists and restricts `basis` via `ops.kernelStep`) over those
equations. Because `ops.kernelStep` keeps `basis.length = cols` and produces new entries only from
`ops.sub` (while origin shifts use `ops.add`, and pivotless `ops.addEquation` steps keep the current
coset unchanged), all encoded intermediate states remain bounded uniformly in `cols`,
`FieldOps.IsPolyTime.elemBound`, and the initial coset's entry lengths (the entries of `C₁` for
`ops.affineCosetIntersect`, or `ops.zero` and `ops.one` for `ops.affineCosetOfEquations`).

## Main definitions

* `Cslib.FieldOps.AffineCoset`, `Cslib.FieldOps.encAffineCoset`: nonempty affine coset record and
  its `enc_structure` encoding (unary `cols`, framed list `origin`, `encWordMatrix` `basis`).
* `Cslib.FieldOps.LinearEquation`, `Cslib.FieldOps.encLinearEquation`: coefficient-list linear
  equation `coeffs ⬝ x = rhs` and its `enc_structure` encoding.
* `Cslib.FieldOps.AffineCoset.WellFormed`, `AffineCoset.isWellFormed`,
  `AffineCoset.EntriesSatisfy`, `AffineCoset.toSet`, `AffineCoset.optToSet`, `decodeVec`.
* `Cslib.FieldOps.affineCosetUniv`, `addEquation`, `affineCosetOfEquations`,
  `affineCosetIntersect`.

## Main results

* `Cslib.FieldOps.Lawful.affineCosetOfEquations_spec`: exact solution-set correctness of solving
  a finite list of linear equations starting from the full space.
* `Cslib.FieldOps.Lawful.affineCosetIntersect_spec`: well-formedness preservation and exact set
  intersection correctness for `FieldOps.affineCosetIntersect`.
* `Cslib.FieldOps.IsPolyTime.affineCosetOfEquations`,
  `Cslib.FieldOps.IsPolyTime.affineCosetIntersect_isPolyTime`: uniform multi-tape polynomial-time
  certificates (including malformed inputs guarded to `none`).

## References

* [P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity Theory*]
  [BurgisserClausenShokrollahi1997] (straight-line kernel elimination reused via `FieldOps.Kernel`)
-/

public section

namespace Cslib.FieldOps

open Finset Turing.MultiTapeTM
open scoped Matrix

/-- A nonempty affine coset `origin + span(basis)` in `F ^ cols` represented over a raw field
carrier `α`. Well-formedness (`AffineCoset.WellFormed cols`) requires `origin.length = cols`,
`basis.length = cols`, and every row of `basis` to have length `cols`; zero and dependent rows are
allowed. -/
structure AffineCoset (α : Type) where
  /-- Ambient vector-space dimension `cols`. -/
  cols : ℕ
  /-- Base point (origin) of the coset, of length `cols`. -/
  origin : List α
  /-- Spanning generator rows for the direction subspace, `cols` rows each of length `cols`. -/
  basis : List (List α)
deriving DecidableEq, Repr

/-- A single linear equation `coeffs ⬝ x = rhs` over a raw field carrier `α`. -/
structure LinearEquation (α : Type) where
  /-- Coefficient list (entries past the ambient dimension are ignored; missing ones are `0`). -/
  coeffs : List α
  /-- Right-hand side scalar. -/
  rhs : α
deriving DecidableEq, Repr

section Encodings

variable {α : Type}

/-- Framed encoding of `AffineCoset α`: unary ambient dimension `cols`, framed list `origin`
over `encα`, and row-major `encWordMatrix encα` matrix `basis`. -/
enc_structure encAffineCoset (encα : α ↪ List Bool) : AffineCoset α where
  cols : encUnary,
  origin : (encList encα),
  basis : (encWordMatrix encα)

/-- Framed encoding of `LinearEquation α`: framed list `coeffs` over `encα`, followed by `rhs`
over `encα`. -/
enc_structure encLinearEquation (encα : α ↪ List Bool) : LinearEquation α where
  coeffs : (encList encα),
  rhs : encα

end Encodings

section Ops

variable {α : Type}

/-- Structural well-formedness of an `AffineCoset` in dimension `cols`: matching `cols` field,
`origin` length `cols`, and `basis` a `cols × cols` list matrix. -/
@[expose] def AffineCoset.WellFormed (C : AffineCoset α) (cols : ℕ) : Prop :=
  C.cols = cols ∧ C.origin.length = cols ∧ C.basis.length = cols ∧
    ∀ row ∈ C.basis, row.length = cols

/-- Executable well-formedness guard checking `C.WellFormed C.cols`. -/
@[expose] def AffineCoset.isWellFormed (C : AffineCoset α) : Bool :=
  (C.origin.length == C.cols) && (C.basis.length == C.cols) &&
    (C.basis.all fun row => row.length == C.cols)

/-- Predicate stating that every entry in `C.origin` and every row of `C.basis` satisfies `P`. -/
@[expose] def AffineCoset.EntriesSatisfy (P : α → Prop) (C : AffineCoset α) : Prop :=
  (∀ v ∈ C.origin, P v) ∧ (∀ row ∈ C.basis, ∀ v ∈ row, P v)

/-- Decode a representative list into `Fin cols → R`, padding missing positions with `ops.zero`. -/
@[expose] def decodeVec {R : Type*} (ops : FieldOps α) (toRing : α → R) (cols : ℕ)
    (v : List α) : Fin cols → R :=
  fun j => toRing (v.getD j.val ops.zero)

/-- Semantic affine coset `origin + span(basis)` in `Fin cols → R`. Generalized to
`[CommSemiring R]` so it applies uniformly to fields `F` and to `ZMod n` for all `n : ℕ`. -/
@[expose] def AffineCoset.toSet {R : Type*} [CommSemiring R] (C : AffineCoset α)
    (ops : FieldOps α) (toRing : α → R) (cols : ℕ) : Set (Fin cols → R) :=
  {v | ∃ c : Fin cols → R,
    v = decodeVec ops toRing cols C.origin +
      ∑ i : Fin cols, c i • decodeVec ops toRing cols (C.basis.getD i.val [])}

/-- Semantic set of an `Option (AffineCoset α)`, mapping `none` to `∅`. -/
@[expose] def AffineCoset.optToSet {R : Type*} [CommSemiring R] (ops : FieldOps α)
    (toRing : α → R) (cols : ℕ) : Option (AffineCoset α) → Set (Fin cols → R)
  | none => ∅
  | some C => C.toSet ops toRing cols

/-- The full ambient space `F ^ cols` represented with zero origin and the identity basis. -/
@[expose] def affineCosetUniv (ops : FieldOps α) (cols : ℕ) : AffineCoset α where
  cols := cols
  origin := List.replicate cols ops.zero
  basis := (List.range cols).map fun i =>
    (List.range cols).map fun j => if i = j then ops.one else ops.zero

/-- Intersect a nonempty affine coset `C` with the hyperplane `a ⬝ x = rhs`. Uses `ops.norm`
against `ops.norm ops.zero` for zero tests and reuses `ops.kernelStep` to restrict `C.basis` while
preserving `basis.length = C.cols`. -/
@[expose] def addEquation [DecidableEq α] (ops : FieldOps α)
    (a : List α) (rhs : α) (C : AffineCoset α) : Option (AffineCoset α) :=
  let delta := ops.sub rhs (ops.dot a C.origin)
  let z0 := ops.norm ops.zero
  let bv := C.basis.map (ops.dot a)
  match (List.range bv.length).find? fun j => !decide (ops.norm (bv.getD j ops.zero) = z0) with
  | none => if decide (ops.norm delta = z0) then some C else none
  | some j =>
    let P := C.basis.getD j []
    let scale := ops.mul delta (ops.inv (bv.getD j ops.zero))
    let origin' := (List.range C.cols).map fun c =>
      ops.add (C.origin.getD c ops.zero) (ops.mul scale (P.getD c ops.zero))
    some ⟨C.cols, origin', ops.kernelStep a C.basis⟩

/-- Fold `ops.addEquation` over a list of equations, short-circuiting on `none`. -/
@[expose] def addEquationsWith [DecidableEq α] {β : Type*} (ops : FieldOps α)
    (coeff : β → List α) (rhs : β → α) (eqs : List β) (init : Option (AffineCoset α)) :
    Option (AffineCoset α) :=
  eqs.foldl (fun acc e => acc.elim none fun C => ops.addEquation (coeff e) (rhs e) C) init

/-- Solve a finite list of linear equations in `F ^ cols` by folding `ops.addEquation` from
`ops.affineCosetUniv cols`, returning `none` iff the system is inconsistent. -/
@[expose] def affineCosetOfEquations [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (eqs : List (LinearEquation α)) : Option (AffineCoset α) :=
  ops.addEquationsWith (fun e => e.coeffs) (fun e => e.rhs) eqs (some (ops.affineCosetUniv cols))

/-- Intersect two nonempty affine cosets `C₁` and `C₂` over `ops`, returning `none` whenever
either input is malformed, their ambient dimensions differ, or their intersection is empty.
Extracts annihilator equations for `C₂` via `ops.kernelBasisWord` and folds `ops.addEquation`
(reusing `ops.kernelStep`) onto `C₁`. -/
@[expose] def affineCosetIntersect [DecidableEq α] (ops : FieldOps α)
    (C₁ C₂ : AffineCoset α) : Option (AffineCoset α) :=
  if C₁.isWellFormed && C₂.isWellFormed && (C₁.cols == C₂.cols) then
    ops.addEquationsWith id (fun a => ops.dot a C₂.origin)
      (ops.kernelBasisWord C₁.cols C₂.basis) (some C₁)
  else none

end Ops

end Cslib.FieldOps

end

/-! ### Internal structural, algebraic, and complexity decomposition lemmas -/

namespace Cslib.FieldOps

open Finset Turing.MultiTapeTM
open scoped Matrix

theorem isWellFormed_eq_true_iff {α : Type} (C : AffineCoset α) :
    C.isWellFormed = true ↔ C.WellFormed C.cols := by
  simp only [AffineCoset.isWellFormed, AffineCoset.WellFormed, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, true_and, and_assoc]

theorem wellFormed_affineCosetUniv {α : Type} (ops : FieldOps α) (cols : ℕ) :
    (ops.affineCosetUniv cols).WellFormed cols := by
  simp [AffineCoset.WellFormed, affineCosetUniv]

theorem entriesSatisfy_affineCosetUniv {α : Type} (ops : FieldOps α) {P : α → Prop}
    (hzero : P ops.zero) (hone : P ops.one) (cols : ℕ) :
    (ops.affineCosetUniv cols).EntriesSatisfy P := by
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [affineCosetUniv, List.mem_replicate] at hv
    exact hv.2 ▸ hzero
  · intro row hrow v hv
    simp only [affineCosetUniv, List.mem_map] at hrow
    rcases hrow with ⟨i, _, rfl⟩
    simp only [List.mem_map] at hv
    rcases hv with ⟨j, _, rfl⟩
    split_ifs <;> assumption

theorem wellFormed_addEquation {α : Type} [DecidableEq α] (ops : FieldOps α) {cols : ℕ}
    (a : List α) (rhs : α) {C C' : AffineCoset α} (hC : C.WellFormed cols)
    (heq : ops.addEquation a rhs C = some C') : C'.WellFormed cols := by
  rcases hC with ⟨hcols, horig, hlen, hrow⟩
  dsimp only [addEquation] at heq
  split at heq
  · split_ifs at heq
    cases heq
    exact ⟨hcols, horig, hlen, hrow⟩
  · cases heq
    refine ⟨hcols, ?_, length_kernelStep ops a hlen hrow⟩
    simp only [List.length_map, List.length_range, hcols]

theorem entriesSatisfy_addEquation {α : Type} [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (hadd : ∀ x y, P (ops.add x y)) (hsub : ∀ x y, P (ops.sub x y))
    (a : List α) (rhs : α) {C C' : AffineCoset α}
    (hP : C.EntriesSatisfy P) (heq : ops.addEquation a rhs C = some C') :
    C'.EntriesSatisfy P := by
  dsimp only [addEquation] at heq
  cases hfind : (List.range (C.basis.map (ops.dot a)).length).find? _ with
  | none =>
    rw [hfind] at heq
    dsimp only at heq
    split_ifs at heq
    cases heq
    exact hP
  | some j =>
    rw [hfind] at heq
    dsimp only at heq
    cases heq
    refine ⟨fun _ hv => ?_, fun _ hrow _ hv => mem_kernelStep_closed ops hsub a hP.2 hrow hv⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv
    exact hadd _ _

private theorem addEquationsWith_inv {α : Type} [DecidableEq α] {β : Type*} (ops : FieldOps α)
    {Q : AffineCoset α → Prop} (coeff : β → List α) (rhs : β → α)
    (hstep : ∀ e C C', Q C → ops.addEquation (coeff e) (rhs e) C = some C' → Q C')
    (eqs : List β) {init : Option (AffineCoset α)} (hinit : ∀ C, init = some C → Q C)
    {C' : AffineCoset α} (heq : ops.addEquationsWith coeff rhs eqs init = some C') : Q C' := by
  induction eqs generalizing init with
  | nil => exact hinit C' heq
  | cons e eqs ih =>
    refine ih (fun C hC => ?_) heq
    cases init with
    | none => cases hC
    | some C₀ => exact hstep e C₀ C (hinit C₀ rfl) hC

theorem wellFormed_addEquationsWith {α : Type} [DecidableEq α] {β : Type*} (ops : FieldOps α)
    (coeff : β → List α) (rhs : β → α) {cols : ℕ} (eqs : List β)
    {init : Option (AffineCoset α)} (hinit : ∀ C, init = some C → C.WellFormed cols)
    {C' : AffineCoset α} (heq : ops.addEquationsWith coeff rhs eqs init = some C') :
    C'.WellFormed cols :=
  addEquationsWith_inv ops coeff rhs
    (fun e _ _ hC hC' => wellFormed_addEquation ops (coeff e) (rhs e) hC hC') eqs hinit heq

theorem entriesSatisfy_addEquationsWith {α : Type} [DecidableEq α] {β : Type*} (ops : FieldOps α)
    {P : α → Prop} (hadd : ∀ x y, P (ops.add x y)) (hsub : ∀ x y, P (ops.sub x y))
    (coeff : β → List α) (rhs : β → α) (eqs : List β)
    {init : Option (AffineCoset α)}
    (hinit : ∀ C, init = some C → C.EntriesSatisfy P)
    {C' : AffineCoset α} (heq : ops.addEquationsWith coeff rhs eqs init = some C') :
    C'.EntriesSatisfy P :=
  addEquationsWith_inv ops coeff rhs
    (fun e _ _ hC hC' => entriesSatisfy_addEquation ops hadd hsub (coeff e) (rhs e) hC hC')
    eqs hinit heq

theorem toSet_affineCosetUniv {α : Type} {F : Type*} [Field F] {ops : FieldOps α}
    {toField : α → F} {q : ℕ} (h : ops.Lawful toField q) (cols : ℕ) :
    (ops.affineCosetUniv cols).toSet ops toField cols = Set.univ := by
  ext v
  refine ⟨fun _ => trivial, fun _ => ⟨v, ?_⟩⟩
  funext j
  have h0 : decodeVec ops toField cols (ops.affineCosetUniv cols).origin j = 0 := by
    simp [decodeVec, affineCosetUniv, h.toRing_zero]
  have hb : ∀ i : Fin cols,
      decodeVec ops toField cols ((ops.affineCosetUniv cols).basis.getD i.val []) j =
        if i = j then 1 else 0 := fun i => by
    simp only [decodeVec, affineCosetUniv, List.getD_map_range _ _ i.isLt,
      List.getD_map_range _ _ j.isLt, ← Fin.ext_iff]
    split_ifs <;> simp [h.toRing_one, h.toRing_zero]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h0, zero_add, hb]
  simp

theorem addEquation_spec_aux {α : Type} [DecidableEq α] {F : Type*} [Field F] {ops : FieldOps α}
    {toField : α → F} {q : ℕ} (h : ops.Lawful toField q) {cols : ℕ}
    (a : List α) (rhs : α) {C : AffineCoset α} (hC : C.WellFormed cols) :
    AffineCoset.optToSet ops toField cols (ops.addEquation a rhs C) =
      {v ∈ C.toSet ops toField cols | decodeVec ops toField cols a ⬝ᵥ v = toField rhs} := by
  classical
  let aF := decodeVec ops toField cols a
  let x₀ := decodeVec ops toField cols C.origin
  let B : Fin cols → Fin cols → F := fun i => decodeVec ops toField cols (C.basis.getD i.val [])
  let bv := C.basis.map (ops.dot a)
  have hbv_len : bv.length = cols := by simp [bv, hC.2.2.1]
  have hbv (i : Fin cols) : toField (bv.getD i.val ops.zero) = aF ⬝ᵥ B i := by
    have hi : i.val < C.basis.length := hC.2.2.1.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ (by simp [bv, hi]), List.getElem_map,
      ← List.getD_eq_getElem C.basis [] hi]
    exact h.toRingLawful.toRing_dot a _ ((Nat.min_le_right _ _).trans
      (List.getD_eq_getElem C.basis [] hi ▸ hC.2.2.2 _ (List.getElem_mem hi)).le)
  have hdelta : toField (ops.sub rhs (ops.dot a C.origin)) = toField rhs - aF ⬝ᵥ x₀ :=
    (h.toRing_sub _ _).trans (congrArg (toField rhs - ·)
      (h.toRingLawful.toRing_dot a C.origin ((Nat.min_le_right _ _).trans hC.2.1.le)))
  dsimp only [addEquation]
  cases hfind : (List.range (C.basis.map (ops.dot a)).length).find? _ with
  | none =>
    have hzero (i : Fin cols) : aF ⬝ᵥ B i = 0 := by
      have hmem := List.find?_eq_none.1 hfind i.val (List.mem_range.2 (hbv_len ▸ i.isLt))
      rw [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq, h.norm_eq_iff, h.toRing_zero]
        at hmem
      exact (hbv i).symm.trans hmem
    have hdot_eq {v : Fin cols → F} (hv : v ∈ C.toSet ops toField cols) :
        aF ⬝ᵥ v = aF ⬝ᵥ x₀ := by
      rcases hv with ⟨c, rfl⟩
      simp only [dotProduct_add, dotProduct_sum, dotProduct_smul]
      rw [Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (hzero i), add_zero]
    have hnorm : ops.norm (ops.sub rhs (ops.dot a C.origin)) = ops.norm ops.zero ↔
        aF ⬝ᵥ x₀ = toField rhs := by
      rw [h.norm_eq_iff, h.toRing_zero, hdelta, sub_eq_zero, eq_comm]
    ext v
    simp only [AffineCoset.optToSet]
    split_ifs with hd
    · exact ⟨fun hv => ⟨hv, (hdot_eq hv).trans (hnorm.1 (of_decide_eq_true hd))⟩, (·.1)⟩
    · refine ⟨False.elim, fun ⟨hv, hveq⟩ => ?_⟩
      exact hd (decide_eq_true (hnorm.2 ((hdot_eq hv).symm.trans hveq)))
  | some j =>
    let j' : Fin cols := ⟨j, hbv_len ▸ List.mem_range.1 (List.mem_of_find?_eq_some hfind)⟩
    have hj_ne : aF ⬝ᵥ B j' ≠ 0 := by
      have hne := List.find?_some hfind
      rw [Bool.not_eq_true', decide_eq_false_iff_not, h.norm_eq_iff, h.toRing_zero] at hne
      exact (hbv j').symm ▸ hne
    let s := toField (ops.sub rhs (ops.dot a C.origin)) * (aF ⬝ᵥ B j')⁻¹
    have horig' : decodeVec ops toField cols ((List.range C.cols).map fun c =>
        ops.add (C.origin.getD c ops.zero) (ops.mul (ops.mul (ops.sub rhs (ops.dot a C.origin))
          (ops.inv ((C.basis.map (ops.dot a)).getD j ops.zero)))
          ((C.basis.getD j []).getD c ops.zero))) = x₀ + s • B j' := funext fun c => by
      rw [decodeVec, List.getD_map_range _ _ (hC.1.symm ▸ c.isLt), h.toRing_add, h.toRing_mul,
        h.toRing_mul, h.toField_inv (hbv j' ▸ hj_ne), hbv j']
      rfl
    have ha_orig' : aF ⬝ᵥ (x₀ + s • B j') = toField rhs := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, inv_mul_cancel_right₀ hj_ne, hdelta,
        add_sub_cancel]
    have hker (i : Fin cols) :
        decodeVec ops toField cols ((ops.kernelStep a C.basis).getD i.val []) =
          LinearAlgebra.kernelStep aF B i :=
      funext fun c => h.toField_getD_kernelStep a hC.2.2.1 hC.2.2.2 i c
    have hshift {w : Fin cols → F} (t : F)
        (hw : ∃ c : Fin cols → F, w + t • B j' = ∑ i, c i • B i) :
        ∃ c : Fin cols → F, w = ∑ i, c i • B i :=
      let ⟨c, hc⟩ := hw
      ⟨c - Pi.single j' t, by simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ← hc]⟩
    ext v
    simp only [AffineCoset.optToSet, AffineCoset.toSet, Set.mem_ofPred_eq, horig', hker,
      ← sub_eq_iff_eq_add', LinearAlgebra.exists_eq_sum_kernelStep_iff, dotProduct_sub, ha_orig',
      sub_eq_zero]
    exact and_congr_left'
      ⟨fun hc => hshift (-s) (by rwa [neg_smul, ← sub_eq_add_neg, ← sub_add_eq_sub_sub]),
       fun hc => hshift s (by rwa [sub_add_eq_sub_sub, sub_add_cancel])⟩

theorem addEquationsWith_spec {α : Type} [DecidableEq α] {β : Type*} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q : ℕ} (h : ops.Lawful toField q)
    (coeff : β → List α) (rhs : β → α) {cols : ℕ} (eqs : List β)
    {init : Option (AffineCoset α)} (hinit : ∀ C, init = some C → C.WellFormed cols) :
    AffineCoset.optToSet ops toField cols (ops.addEquationsWith coeff rhs eqs init) =
      {v ∈ AffineCoset.optToSet ops toField cols init |
        ∀ e ∈ eqs, decodeVec ops toField cols (coeff e) ⬝ᵥ v = toField (rhs e)} := by
  induction eqs generalizing init with
  | nil =>
    rw [addEquationsWith, List.foldl_nil]
    ext v
    simp only [Set.mem_ofPred_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  | cons e eqs ih =>
    cases init with
    | none =>
      rw [addEquationsWith, List.foldl_cons, Option.elim_none]
      change AffineCoset.optToSet ops toField cols (ops.addEquationsWith coeff rhs eqs none) = _
      rw [ih (fun C hC => by cases hC)]
      ext v
      simp only [AffineCoset.optToSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and]
    | some C =>
      have hC := hinit C rfl
      rw [addEquationsWith, List.foldl_cons, Option.elim_some]
      change AffineCoset.optToSet ops toField cols
        (ops.addEquationsWith coeff rhs eqs (ops.addEquation (coeff e) (rhs e) C)) = _
      rw [ih (fun C' hC' => wellFormed_addEquation ops (coeff e) (rhs e) hC hC'),
        addEquation_spec_aux h (coeff e) (rhs e) hC]
      ext v
      simp only [AffineCoset.optToSet, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp,
        and_assoc]

theorem mem_toSet_iff_forall_kernelBasisWord {α : Type} [DecidableEq α] {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q : ℕ} (h : ops.Lawful toField q) {cols : ℕ}
    {C : AffineCoset α} (hC : C.WellFormed cols) (v : Fin cols → F) :
    v ∈ C.toSet ops toField cols ↔
      ∀ a ∈ ops.kernelBasisWord cols C.basis,
        decodeVec ops toField cols a ⬝ᵥ v =
          toField (ops.dot a C.origin) := by
  classical
  let x₀ := decodeVec ops toField cols C.origin
  let A : Matrix (Fin C.basis.length) (Fin cols) F :=
    Matrix.of fun r c => toField (C.basis[r].getD c.val ops.zero)
  have hblen : C.basis.length = cols := hC.2.2.1
  have hsum (c : Fin cols → F) :
      ∑ i : Fin cols, c i • decodeVec ops toField cols (C.basis.getD i.val []) =
        ∑ i : Fin C.basis.length, c (i.cast hblen) • A i :=
    (Fintype.sum_equiv (Fin.castOrderIso hblen).toEquiv _ _ fun i => by
      congr 1; ext j
      exact (congrArg (fun r => toField (r.getD j.val ops.zero))
        (List.getD_eq_getElem C.basis [] i.isLt)).symm).symm
  have hset : v ∈ C.toSet ops toField cols ↔
      ∃ c : Fin C.basis.length → F, v - x₀ = ∑ i, c i • A i := by
    simp only [AffineCoset.toSet, Set.mem_ofPred_eq, sub_eq_iff_eq_add', eq_comm (a := v), x₀]
    exact ⟨fun ⟨c, hc⟩ => ⟨fun i => c (i.cast hblen), by dsimp only; rw [← hsum c]; exact hc⟩,
      fun ⟨c, hc⟩ => ⟨fun i => c (i.cast hblen.symm), by
        dsimp only; rw [hsum]; simp only [Fin.cast_cast, Fin.cast_refl, id_eq]; exact hc⟩⟩
  have hNlen : (ops.kernelBasisWord cols C.basis).length = cols :=
    (length_kernelBasisWord ops cols C.basis).1
  have hker (i : Fin cols) :
      LinearAlgebra.kernelBasis A i =
        decodeVec ops toField cols ((ops.kernelBasisWord cols C.basis).getD i.val []) :=
    funext fun j => (h.toField_getD_kernelBasisWord cols C.basis i j).symm
  have hdot (a : List α) :
      toField (ops.dot a C.origin) = decodeVec ops toField cols a ⬝ᵥ x₀ :=
    h.toRingLawful.toRing_dot a C.origin ((Nat.min_le_right _ _).trans hC.2.1.le)
  have hrhs : (∀ a ∈ ops.kernelBasisWord cols C.basis,
      decodeVec ops toField cols a ⬝ᵥ v = toField (ops.dot a C.origin)) ↔
      ∀ i : Fin cols, LinearAlgebra.kernelBasis A i ⬝ᵥ (v - x₀) = 0 := by
    refine ⟨fun hk i => ?_, fun hk a ha => ?_⟩
    · have hi : i.val < (ops.kernelBasisWord cols C.basis).length := hNlen.symm ▸ i.isLt
      rw [hker, dotProduct_sub, sub_eq_zero, ← hdot]
      exact hk _ ((List.getD_eq_getElem _ [] hi) ▸ List.getElem_mem hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      let i' : Fin cols := ⟨i, hNlen ▸ hi⟩
      have hsub := hk i'
      rw [hker, List.getD_eq_getElem _ [] hi, dotProduct_sub, sub_eq_zero] at hsub
      exact hsub.trans (hdot _).symm
  exact hset.trans
    ((LinearAlgebra.exists_eq_sum_iff_forall_kernelBasis_dotProduct A _).trans hrhs.symm)

theorem entriesSatisfy_length_le_encAffineCoset {α : Type} (encα : α ↪ List Bool)
    (C : AffineCoset α) :
    C.EntriesSatisfy (fun v => (encα v).length ≤ (encAffineCoset encα C).length) := by
  refine ⟨fun v hv => ?_, fun row hrow v hv => ?_⟩
  · exact (length_le_encList_of_mem encα hv).trans (encAffineCoset_origin_length_le encα C)
  · exact ((length_le_encList_of_mem encα hv).trans
      (length_le_encList_of_mem (encList encα) hrow)).trans
      (encAffineCoset_basis_length_le encα C)

end Cslib.FieldOps

public section

namespace Cslib.FieldOps

open Turing.MultiTapeTM

/-- Polynomial size bound for the framed encoding `encAffineCoset encα C` of a well-formed coset
whose entries all have encoded length at most `M`. -/
theorem length_encAffineCoset_le {α : Type} (encα : α ↪ List Bool) {cols M : ℕ}
    {C : AffineCoset α} (hC : C.WellFormed cols)
    (hP : C.EntriesSatisfy (fun v => (encα v).length ≤ M)) :
    (encAffineCoset encα C).length ≤
      4 * cols + 4 + (cols + 2) * (2 * (cols * (2 * M + 1)) + 1) := by
  rcases hC with ⟨hcols, horig, hbasis, hrows⟩
  have ho : (encList encα C.origin).length ≤ cols * (2 * M + 1) :=
    (length_encList_le encα C.origin hP.1).trans (by rw [horig])
  have hb : (encWordMatrix encα C.basis).length ≤ cols * (2 * (cols * (2 * M + 1)) + 1) :=
    (length_encList_le (encList encα) C.basis fun row hrow =>
      (length_encList_le encα row (hP.2 row hrow)).trans (by rw [hrows row hrow])).trans
      (by rw [hbasis])
  simp only [encAffineCoset_apply, encAffineCosetFields, length_encProd, encUnary_apply,
    List.length_replicate, hcols, Nat.add_mul]
  omega

end Cslib.FieldOps

end

namespace Cslib.FieldOps

open Finset Turing.MultiTapeTM
open scoped Matrix

theorem isPolyTime_isWellFormed {α γ : Type} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {C : γ → AffineCoset α} (hC : ComputableInPolyTime C encIn (encAffineCoset encα)) :
    ComputableInPolyTime (fun x => (C x).isWellFormed) encIn encBool := by
  polytime [AffineCoset.isWellFormed]

theorem isPolyTime_affineCosetUniv {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : IsPolyTime ops encπ encα) {s : γ → π} {cols : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hcols : ComputableInPolyTime cols encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).affineCosetUniv (cols x))
      encIn (encAffineCoset encα) := by
  have _ := h.zero hs
  have _ := h.one hs
  polytime [affineCosetUniv]

theorem isPolyTime_addEquation {π α γ : Type} [DecidableEq α] {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : IsPolyTime ops encπ encα) {s : γ → π} {a : γ → List α} {rhs : γ → α}
    {C : γ → AffineCoset α} (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn (encList encα))
    (hrhs : ComputableInPolyTime rhs encIn encα)
    (hC : ComputableInPolyTime C encIn (encAffineCoset encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).addEquation (a x) (rhs x) (C x))
      encIn (encSilentOption (encAffineCoset encα)) := by
  open ComputableInPolyTime in
  have hbv : ComputableInPolyTime (fun x => (C x).basis.map ((ops (s x)).dot (a x)))
      encIn (encList encα) :=
    mapWithInput (by polytime) (h.dot (hs.comp (fst _ _)) (ha.comp (fst _ _)) (snd _ _))
  have hdelta : ComputableInPolyTime (fun x =>
      (ops (s x)).sub (rhs x) ((ops (s x)).dot (a x) (C x).origin)) encIn encα :=
    h.sub hs hrhs (h.dot hs ha (by polytime))
  have hz0 : ComputableInPolyTime (fun x => (ops (s x)).norm (ops (s x)).zero) encIn encα :=
    h.norm hs (h.zero hs)
  have hfind : ComputableInPolyTime (fun x =>
      (List.range ((C x).basis.map ((ops (s x)).dot (a x))).length).find? fun j =>
        !decide ((ops (s x)).norm
          (((C x).basis.map ((ops (s x)).dot (a x))).getD j (ops (s x)).zero) =
            (ops (s x)).norm (ops (s x)).zero))
      encIn (encSilentOption encUnary) := by
    refine findWithInput (range.comp hbv.length_list') ?_
    have _ := decide_eq'
      (h.norm (hs.comp (fst _ _))
        (listGetD_dyn (hbv.comp (fst _ _)) (snd _ _) (h.zero (hs.comp (fst _ _)))))
      (hz0.comp (fst _ _))
    polytime
  have hnone := ComputableInPolyTime.ite (decide_eq' (h.norm hs hdelta) hz0)
    ((optionSome (encAffineCoset encα)).comp hC) (const none)
  have hsome : ComputableInPolyTime (fun p : γ × ℕ =>
      some ⟨(C p.1).cols,
        (List.range (C p.1).cols).map fun c =>
          (ops (s p.1)).add ((C p.1).origin.getD c (ops (s p.1)).zero)
            ((ops (s p.1)).mul
              ((ops (s p.1)).mul
                ((ops (s p.1)).sub (rhs p.1) ((ops (s p.1)).dot (a p.1) (C p.1).origin))
                ((ops (s p.1)).inv
                  (((C p.1).basis.map ((ops (s p.1)).dot (a p.1))).getD p.2 (ops (s p.1)).zero)))
              (((C p.1).basis.getD p.2 []).getD c (ops (s p.1)).zero)),
        (ops (s p.1)).kernelStep (a p.1) (C p.1).basis⟩)
      (encProd encIn encUnary) (encSilentOption (encAffineCoset encα)) := by
    have hker := h.kernelStep (hs.comp (fst encIn encUnary)) (ha.comp (fst encIn encUnary))
      (encAffineCoset_basis_polyTime encα (hC.comp (fst encIn encUnary)))
    have hscale := h.mul (hs.comp (fst encIn encUnary)) (hdelta.comp (fst encIn encUnary))
      (h.inv (hs.comp (fst encIn encUnary))
        (listGetD_dyn (hbv.comp (fst encIn encUnary)) (snd encIn encUnary)
          (h.zero (hs.comp (fst encIn encUnary)))))
    have horigin : ComputableInPolyTime (fun p : γ × ℕ =>
        (List.range (C p.1).cols).map fun c =>
          (ops (s p.1)).add ((C p.1).origin.getD c (ops (s p.1)).zero)
            ((ops (s p.1)).mul
              ((ops (s p.1)).mul
                ((ops (s p.1)).sub (rhs p.1) ((ops (s p.1)).dot (a p.1) (C p.1).origin))
                ((ops (s p.1)).inv
                  (((C p.1).basis.map ((ops (s p.1)).dot (a p.1))).getD p.2 (ops (s p.1)).zero)))
              (((C p.1).basis.getD p.2 []).getD c (ops (s p.1)).zero)))
        (encProd encIn encUnary) (encList encα) := by
      refine mapWithInput (by polytime) ?_
      have hP := listGetD_dyn
        (listGetD_dyn
          (encAffineCoset_basis_polyTime encα
            (hC.comp ((fst encIn encUnary).comp (fst _ encUnary))))
          ((snd encIn encUnary).comp (fst _ encUnary)) (const []))
        (snd _ encUnary) (h.zero (hs.comp ((fst encIn encUnary).comp (fst _ encUnary))))
      have hO := listGetD_dyn
        (encAffineCoset_origin_polyTime encα
          (hC.comp ((fst encIn encUnary).comp (fst _ encUnary))))
        (snd _ encUnary) (h.zero (hs.comp ((fst encIn encUnary).comp (fst _ encUnary))))
      polytime
    exact (optionSome (encAffineCoset encα)).comp (by polytime)
  unfold FieldOps.addEquation
  dsimp only
  option_match_to_elim
  exact optionElimWithInput hfind hnone hsome

theorem isPolyTime_addEquationsWith {π α β γ : Type} [DecidableEq α] {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encβ : β ↪ List Bool}
    {encIn : γ ↪ List Bool} (h : IsPolyTime ops encπ encα) {s : γ → π} {cols M : γ → ℕ}
    {eqs : γ → List β} {coeff : γ → β → List α} {rhs : γ → β → α}
    {init : γ → Option (AffineCoset α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hcols : ComputableInPolyTime cols encIn encUnary)
    (hM : PolyBounded (fun x => (encIn x).length) M)
    (heqs : ComputableInPolyTime eqs encIn (encList encβ))
    (hcoeff : ComputableInPolyTime (fun p : γ × β => coeff p.1 p.2)
      (encProd encIn encβ) (encList encα))
    (hrhs : ComputableInPolyTime (fun p : γ × β => rhs p.1 p.2) (encProd encIn encβ) encα)
    (hinit : ComputableInPolyTime init encIn (encSilentOption (encAffineCoset encα)))
    (hinv : ∀ x C, init x = some C →
      C.WellFormed (cols x) ∧ C.EntriesSatisfy (fun v => (encα v).length ≤ M x)) :
    ComputableInPolyTime
      (fun x => (ops (s x)).addEquationsWith (coeff x) (rhs x) (eqs x) (init x))
      encIn (encSilentOption (encAffineCoset encα)) := by
  obtain ⟨B, hB, _, hadd_le, hsub_le, _⟩ := h.elemBound
  let B' (x : γ) : ℕ := M x + B (s x)
  have hB' : PolyBounded (fun x => (encIn x).length) B' := by growth_poly
  have haddEq : ∀ {δ : Type} {encδ : δ ↪ List Bool} {s' : δ → π} {a' : δ → List α}
      {rhs' : δ → α} {C' : δ → AffineCoset α},
      ComputableInPolyTime s' encδ encπ →
      ComputableInPolyTime a' encδ (encList encα) →
      ComputableInPolyTime rhs' encδ encα →
      ComputableInPolyTime C' encδ (encAffineCoset encα) →
      ComputableInPolyTime (fun y => (ops (s' y)).addEquation (a' y) (rhs' y) (C' y))
        encδ (encSilentOption (encAffineCoset encα)) :=
    fun hs' ha' hrhs' hC' => isPolyTime_addEquation h hs' ha' hrhs' hC'
  have hstep : ComputableInPolyTime
      (fun q : (γ × Option (AffineCoset α)) × β =>
        q.1.2.elim none fun C => (ops (s q.1.1)).addEquation (coeff q.1.1 q.2) (rhs q.1.1 q.2) C)
      (encProd (encProd encIn (encSilentOption (encAffineCoset encα))) encβ)
      (encSilentOption (encAffineCoset encα)) := by
    polytime
  exact ComputableInPolyTime.foldlWith_inv (par := fun x => x) (init := init)
    (step := fun x acc e => acc.elim none fun C => (ops (s x)).addEquation (coeff x e) (rhs x e) C)
    (by polytime) heqs hinit hstep
    (fun x acc => ∀ C, acc = some C →
      C.WellFormed (cols x) ∧ C.EntriesSatisfy (fun v => (encα v).length ≤ B' x))
    (fun x C hC => ⟨(hinv x C hC).1,
      ⟨fun v hv => ((hinv x C hC).2.1 v hv).trans (Nat.le_add_right _ _),
       fun row hrow v hv => ((hinv x C hC).2.2 row hrow v hv).trans (Nat.le_add_right _ _)⟩⟩)
    (fun x acc e _ hacc C hC => by
      cases acc with
      | none => cases hC
      | some C0 =>
        have h0 := hacc C0 rfl
        exact ⟨wellFormed_addEquation (ops (s x)) (coeff x e) (rhs x e) h0.1 hC,
          entriesSatisfy_addEquation (ops (s x))
            (fun u v => (hadd_le (s x) u v).trans (Nat.le_add_left _ _))
            (fun u v => (hsub_le (s x) u v).trans (Nat.le_add_left _ _))
            (coeff x e) (rhs x e) h0.2 hC⟩)
    (size := fun x => 4 * cols x + 4 + (cols x + 2) * (2 * (cols x * (2 * B' x + 1)) + 1) + 1)
    (by growth_poly)
    (fun x acc hacc => length_encOption_le (encAffineCoset encα) fun C hC =>
      length_encAffineCoset_le encα (hacc C hC).1 (hacc C hC).2)

end Cslib.FieldOps

/-! ### Public theorems -/

public section

namespace Cslib.FieldOps

open Turing.MultiTapeTM
open scoped Matrix

/-- Every coset returned by `ops.affineCosetOfEquations cols eqs` is well-formed in dimension
`cols`. -/
theorem wellFormed_affineCosetOfEquations {α : Type} [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (eqs : List (LinearEquation α)) {C : AffineCoset α}
    (heq : ops.affineCosetOfEquations cols eqs = some C) : C.WellFormed cols :=
  wellFormed_addEquationsWith ops _ _ eqs
    (fun _ hC => Option.some.inj hC ▸ wellFormed_affineCosetUniv ops cols) heq

/-- Every entry of a coset returned by `ops.affineCosetOfEquations` satisfies any predicate
containing `ops.zero` and `ops.one` and closed under `ops.add` and `ops.sub`. -/
theorem entriesSatisfy_affineCosetOfEquations {α : Type} [DecidableEq α] (ops : FieldOps α)
    {P : α → Prop} (hzero : P ops.zero) (hone : P ops.one) (hadd : ∀ x y, P (ops.add x y))
    (hsub : ∀ x y, P (ops.sub x y)) (cols : ℕ) (eqs : List (LinearEquation α)) {C : AffineCoset α}
    (heq : ops.affineCosetOfEquations cols eqs = some C) : C.EntriesSatisfy P :=
  entriesSatisfy_addEquationsWith ops hadd hsub (fun e => e.coeffs) (fun e => e.rhs) eqs
    (fun _ hC₀ => (Option.some.inj hC₀).symm ▸ entriesSatisfy_affineCosetUniv ops hzero hone cols)
    heq

/-- Every coset returned by `ops.affineCosetIntersect C₁ C₂` is well-formed in dimension `C₁.cols`
(even without a `Lawful` hypothesis on `ops`). -/
theorem wellFormed_affineCosetIntersect {α : Type} [DecidableEq α] (ops : FieldOps α)
    {C₁ C₂ C : AffineCoset α} (heq : ops.affineCosetIntersect C₁ C₂ = some C) :
    C.WellFormed C₁.cols := by
  dsimp only [affineCosetIntersect] at heq
  split_ifs at heq with hwf
  simp only [Bool.and_eq_true] at hwf
  exact wellFormed_addEquationsWith ops id (fun a => ops.dot a C₂.origin)
    (ops.kernelBasisWord C₁.cols C₂.basis)
    (fun _ hC => by cases hC; exact (isWellFormed_eq_true_iff C₁).1 hwf.1.1) heq

/-- Every entry of a coset returned by `ops.affineCosetIntersect C₁ C₂` satisfies any predicate
holding on `C₁` and closed under `ops.add` and `ops.sub` (regardless of `C₂`'s entries or
lawfulness of `ops`). -/
theorem entriesSatisfy_affineCosetIntersect {α : Type} [DecidableEq α] (ops : FieldOps α)
    {P : α → Prop} (hadd : ∀ x y, P (ops.add x y)) (hsub : ∀ x y, P (ops.sub x y))
    {C₁ C₂ C : AffineCoset α} (hP : C₁.EntriesSatisfy P)
    (heq : ops.affineCosetIntersect C₁ C₂ = some C) : C.EntriesSatisfy P := by
  dsimp only [affineCosetIntersect] at heq
  split_ifs at heq
  exact entriesSatisfy_addEquationsWith ops hadd hsub id (fun a => ops.dot a C₂.origin)
    (ops.kernelBasisWord C₁.cols C₂.basis) (fun _ hC => Option.some.inj hC ▸ hP) heq

namespace Lawful

/-- Exact solution-set specification for `ops.affineCosetOfEquations`. -/
theorem affineCosetOfEquations_spec {α : Type} [DecidableEq α] {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q : ℕ} (h : ops.Lawful toField q)
    (cols : ℕ) (eqs : List (LinearEquation α)) :
    AffineCoset.optToSet ops toField cols (ops.affineCosetOfEquations cols eqs) =
      {v | ∀ e ∈ eqs, decodeVec ops toField cols e.coeffs ⬝ᵥ v = toField e.rhs} := by
  rw [affineCosetOfEquations, addEquationsWith_spec h _ _ eqs
      (fun _ hC => Option.some.inj hC ▸ wellFormed_affineCosetUniv ops cols),
    AffineCoset.optToSet, toSet_affineCosetUniv h cols]
  simp only [Set.sep_univ]

/-- Exact intersection specification and well-formedness preservation for
`ops.affineCosetIntersect`. -/
theorem affineCosetIntersect_spec {α : Type} [DecidableEq α] {F : Type*}
    [Field F] {ops : FieldOps α} {toField : α → F} {q : ℕ}
    (h : ops.Lawful toField q) {cols : ℕ} {C₁ C₂ : AffineCoset α}
    (h₁ : C₁.WellFormed cols) (h₂ : C₂.WellFormed cols) :
    (∀ C, ops.affineCosetIntersect C₁ C₂ = some C → C.WellFormed cols) ∧
    AffineCoset.optToSet ops toField cols (ops.affineCosetIntersect C₁ C₂) =
      C₁.toSet ops toField cols ∩ C₂.toSet ops toField cols := by
  refine ⟨fun C heq => h₁.1 ▸ wellFormed_affineCosetIntersect ops heq, ?_⟩
  have hwf₁ : C₁.isWellFormed = true := (isWellFormed_eq_true_iff C₁).2 (h₁.1 ▸ h₁)
  have hwf₂ : C₂.isWellFormed = true := (isWellFormed_eq_true_iff C₂).2 (h₂.1 ▸ h₂)
  have hcols : (C₁.cols == C₂.cols) = true := beq_iff_eq.2 (h₁.1.trans h₂.1.symm)
  rw [affineCosetIntersect, hwf₁, hwf₂, hcols, Bool.true_and, Bool.true_and, ite_eq_left rfl, h₁.1,
    addEquationsWith_spec h id (fun a => ops.dot a C₂.origin) (ops.kernelBasisWord cols C₂.basis)
      (fun _ hC => Option.some.inj hC ▸ h₁)]
  ext v
  simp only [AffineCoset.optToSet, Set.mem_ofPred_eq, Set.mem_inter_iff, id_eq,
    mem_toSet_iff_forall_kernelBasisWord h h₂]

end Lawful

namespace IsPolyTime

/-- Uniform multi-tape polynomial-time certificate for `FieldOps.affineCosetOfEquations`. -/
@[fun_prop]
theorem affineCosetOfEquations {π α γ : Type} [DecidableEq α] {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : IsPolyTime ops encπ encα) {s : γ → π} {cols : γ → ℕ}
    {eqs : γ → List (LinearEquation α)}
    (hs : ComputableInPolyTime s encIn encπ) (hcols : ComputableInPolyTime cols encIn encUnary)
    (heqs : ComputableInPolyTime eqs encIn (encList (encLinearEquation encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).affineCosetOfEquations (cols x) (eqs x))
      encIn (encSilentOption (encAffineCoset encα)) := by
  have _ := (h.zero hs).polyBounded_length
  have _ := (h.one hs).polyBounded_length
  exact isPolyTime_addEquationsWith h hs hcols
    (M := fun x => (encα (ops (s x)).zero).length + (encα (ops (s x)).one).length)
    (by growth_poly) heqs (by polytime) (by polytime)
    ((ComputableInPolyTime.optionSome (encAffineCoset encα)).comp
      (isPolyTime_affineCosetUniv h hs hcols))
    fun x C hC => Option.some.inj hC ▸
      ⟨wellFormed_affineCosetUniv (ops (s x)) (cols x),
       entriesSatisfy_affineCosetUniv (ops (s x)) (Nat.le_add_right _ _) (Nat.le_add_left _ _) _⟩

/-- Uniform multi-tape polynomial-time certificate for `FieldOps.affineCosetIntersect` over any
`FieldOps.IsPolyTime`, including malformed inputs guarded to `none`. -/
theorem affineCosetIntersect_isPolyTime {π α γ : Type} [DecidableEq α]
    {ops : π → FieldOps α} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (h : IsPolyTime ops encπ encα)
    {s : γ → π} {C₁ C₂ : γ → AffineCoset α}
    (hs : ComputableInPolyTime s encIn encπ)
    (h₁ : ComputableInPolyTime C₁ encIn (encAffineCoset encα))
    (h₂ : ComputableInPolyTime C₂ encIn (encAffineCoset encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).affineCosetIntersect (C₁ x) (C₂ x))
      encIn (encSilentOption (encAffineCoset encα)) := by
  open ComputableInPolyTime in
  have hwf₁ := isPolyTime_isWellFormed h₁
  have hwf₂ := isPolyTime_isWellFormed h₂
  have hcols₁ := encAffineCoset_cols_polyTime encα h₁
  have hcols₂ := encAffineCoset_cols_polyTime encα h₂
  have hcond : ComputableInPolyTime
      (fun x => (C₁ x).isWellFormed && (C₂ x).isWellFormed && ((C₁ x).cols == (C₂ x).cols))
      encIn encBool := by
    have _ := decide_eq' hcols₁ hcols₂
    polytime
  have hinit : ComputableInPolyTime
      (fun x => if (C₁ x).isWellFormed then some (C₁ x) else none)
      encIn (encSilentOption (encAffineCoset encα)) :=
    ite hwf₁ ((optionSome (encAffineCoset encα)).comp h₁) (const none)
  have hbody := isPolyTime_addEquationsWith (coeff := fun _ => (id : List α → List α))
    (rhs := fun x (a : List α) => (ops (s x)).dot a (C₂ x).origin)
    h hs hcols₁ h₁.polyBounded_length
    (h.kernelBasisWord hs hcols₁ (encAffineCoset_basis_polyTime encα h₂))
    (snd encIn (encList encα))
    (h.dot (hs.comp (fst encIn (encList encα))) (snd encIn (encList encα))
      (encAffineCoset_origin_polyTime encα (h₂.comp (fst encIn (encList encα)))))
    hinit
    (fun x C hC => by
      split_ifs at hC with hwf
      cases hC
      exact ⟨(isWellFormed_eq_true_iff (C₁ x)).1 hwf,
        entriesSatisfy_length_le_encAffineCoset encα (C₁ x)⟩)
  have heq : (fun x => (ops (s x)).affineCosetIntersect (C₁ x) (C₂ x)) =
      (fun x => if (C₁ x).isWellFormed && (C₂ x).isWellFormed && ((C₁ x).cols == (C₂ x).cols) then
        (ops (s x)).addEquationsWith id (fun a => (ops (s x)).dot a (C₂ x).origin)
          ((ops (s x)).kernelBasisWord (C₁ x).cols (C₂ x).basis)
          (if (C₁ x).isWellFormed then some (C₁ x) else none)
      else none) := by
    ext x
    unfold FieldOps.affineCosetIntersect
    split_ifs with h1 h2
    · rfl
    · simp only [Bool.and_eq_true] at h1
      exact absurd h1.1.1 h2
    · rfl
  rw [heq]
  exact ite hcond hbody (const none)

attribute [fun_prop] affineCosetIntersect_isPolyTime

end IsPolyTime

/-! ### Concrete evaluation witnesses -/

-- Intersecting two lines in (ZMod 7)^2: x + y = 3 and x - y = 1 gives {(2, 1)};
-- parallel disjoint lines x + y = 3 and x + y = 4 give `none`;
-- unnormalized representatives (`8` for `1`, `10` for `3`) give the same intersection.
private example :
    let ops := zmodBinOps 7
    let l₁ : AffineCoset ℕ := ⟨2, [0, 3], [[1, 6], [0, 0]]⟩
    let l₂ : AffineCoset ℕ := ⟨2, [1, 0], [[1, 1], [0, 0]]⟩
    let l₃ : AffineCoset ℕ := ⟨2, [0, 4], [[1, 6], [0, 0]]⟩
    let l₁Unnorm : AffineCoset ℕ := ⟨2, [7, 10], [[8, 13], [0, 0]]⟩
    (ops.affineCosetIntersect l₁ l₂).map (·.origin) = some [2, 1] ∧
    ops.affineCosetIntersect l₁ l₃ = none ∧
    (ops.affineCosetIntersect l₁Unnorm l₂).map (·.origin) = some [2, 1] := by
  unfold affineCosetIntersect addEquationsWith addEquation kernelBasisWord kernelStep
    AffineCoset.isWellFormed zmodBinOps zmodOps BinaryGcd.modInv
  decide

-- Boundary witnesses: dimension 0, malformed inputs guarded to `none`, and constant equations.
private example :
    let ops := zmodBinOps 5
    ops.affineCosetIntersect ⟨0, [], []⟩ ⟨0, [], []⟩ = some ⟨0, [], []⟩ ∧
    ops.affineCosetIntersect ⟨2, [0], [[1, 0], [0, 1]]⟩ ⟨2, [0, 0], [[1, 0], [0, 1]]⟩ = none ∧
    ops.affineCosetIntersect ⟨2, [0, 0], [[1, 0]]⟩ ⟨2, [0, 0], [[1, 0], [0, 1]]⟩ = none ∧
    ops.affineCosetIntersect ⟨2, [0, 0], [[1, 0], [0]]⟩ ⟨2, [0, 0], [[1, 0], [0, 1]]⟩ = none ∧
    ops.affineCosetIntersect ⟨1, [0], [[1]]⟩ ⟨2, [0, 0], [[1, 0], [0, 1]]⟩ = none ∧
    ops.affineCosetOfEquations 0 [⟨[], 5⟩] = some ⟨0, [], []⟩ ∧
    ops.affineCosetOfEquations 0 [⟨[], 1⟩] = none := by
  unfold affineCosetIntersect affineCosetOfEquations affineCosetUniv addEquationsWith addEquation
    kernelBasisWord kernelStep AffineCoset.isWellFormed zmodBinOps zmodOps BinaryGcd.modInv
  decide

end Cslib.FieldOps

end
