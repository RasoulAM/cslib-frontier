/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import CslibFrontier.Foundations.Data.Fintype.ScopedTensor
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import CslibFrontier.Logics.Propositional.CSP.PartitionFunction.Properties
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SeparatorFactor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Open-variable separator factorization for weighted and relational CSPs

This module provides the open-variable analogue of
`Cslib.Logic.PL.CSP.partitionFunctionOn_separator`
(`CslibFrontier/Logics/Propositional/CSP/PartitionFunction/Properties.lean`):

* `Cslib.Logic.PL.CSP.openPartitionFunctionOn`: weighted partition function of `F : CSP Rel V`
  over `declared` with variables in `openVars` pinned to `α : openVars → D` and the remaining
  variables `declared \ openVars` summed out.
* `Cslib.Logic.PL.CSP.OpenSatisfiable`: relational satisfiability extending a fixed open-variable
  assignment `α : openVars → D`.
* `Cslib.Logic.PL.CSP.openPartitionFunctionOn_separator`: when `F₁` and `F₂` share only separator
  variables `B` (with disjoint exterior open sets `X`, `Y` and disjoint closed interior sets
  `d₁`, `d₂`), the open-variable partition function of `F₁ ++ F₂` factors across `B → D` as
  `F(x, y) = ∑ s : B → D, L(x, s) * R(s, y)` over any semiring.
* `Cslib.Logic.PL.CSP.sum_openPartitionFunctionOn_separator`: closing the exterior variables
  `X` and `Y` recovers both `(F₁ ++ F₂).partitionFunctionOn wt declared` and the scalar
  `partitionFunctionOn_separator` calculation.
* `Cslib.Logic.PL.CSP.openSatisfiable_separator`: relational separator factorization
  `OpenSatisfiable (F₁ ++ F₂) (x, y) ↔ ∃ s : B → D, OpenSatisfiable F₁ (x, s) ∧ ...`,
  yielding the communication cover bound `≤ |D| ^ |B|` (`coverNumberFun_openSatisfiable_le`).
* `Cslib.Logic.PL.CSP.rank_openPartitionFunctionOn_le` and
  `Cslib.Logic.PL.CSP.hasNonnegFactorization_openPartitionFunctionOn`: ordinary matrix rank and
  nonnegative factorization bounds with inner budget `|D| ^ |B|` (`1` when `B = ∅`).

## Main definitions

* `Cslib.Logic.PL.CSP.openPartitionFunctionOn`: open-variable weighted partition function.
* `Cslib.Logic.PL.CSP.OpenSatisfiable`: open-variable relational satisfiability predicate.

## Main results

* `Cslib.Logic.PL.CSP.openPartitionFunctionOn_eq_marginal`: identifies `openPartitionFunctionOn`
  with `Cslib.BitString.ScopedTensor.marginal` of the full declared-variable CSP weight, together
  with staged partial contraction (`marginal_openPartitionFunctionOn`).
* `Cslib.Logic.PL.CSP.openPartitionFunctionOn_separator`: open-variable separator factorization.
* `Cslib.Logic.PL.CSP.sum_openPartitionFunctionOn_separator`: closing exterior variables recovers
  `partitionFunctionOn_separator`.
* `Cslib.Logic.PL.CSP.openSatisfiable_separator`: relational open-variable separator factorization.
* `Cslib.Logic.PL.CSP.openPartitionFunctionOn_ne_zero_iff_openSatisfiable`: `0`/`1`-weight bridge.
* `Cslib.Logic.PL.CSP.rank_openPartitionFunctionOn_le`: matrix rank bound across a CSP separator.
* `Cslib.Logic.PL.CSP.openPartitionFunctionOn_nonneg`: nonnegativity of open-variable partition
  functions under nonnegative constraint weights.
* `Cslib.Logic.PL.CSP.hasNonnegFactorization_openPartitionFunctionOn`: nonnegative factorization
  across a CSP separator.
* `Cslib.Logic.PL.CSP.coverNumberFun_openSatisfiable_le`: rectangle cover bound across a CSP
  separator.
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Rel V D R : Type*}

/-- Open-variable weighted partition function of `F` over `declared`, pinning `openVars` to
`α : openVars → D` and summing over `declared \ openVars`. -/
@[expose] def openPartitionFunctionOn [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → R) (F : CSP Rel V) (declared openVars : Finset V)
    (α : openVars → D) : R :=
  (F.restrictOn openVars
      fun v => if h : v ∈ openVars then α ⟨v, h⟩ else default).partitionFunctionOn
    (pinnedWeight wt) (declared \ openVars)

/-- Open-variable relational satisfiability of `F` over `declared`, extending a fixed assignment
`α : openVars → D` on `openVars` (and `default` outside `declared ∪ openVars`). -/
@[expose] def OpenSatisfiable [DecidableEq V] [Inhabited D]
    (sem : Rel → List D → Prop) (F : CSP Rel V) (declared openVars : Finset V)
    (α : openVars → D) : Prop :=
  ∃ τ : (declared \ openVars : Finset V) → D,
    ∀ c ∈ F, sem c.rel (c.scope.map fun v =>
      if h : v ∈ openVars then α ⟨v, h⟩
      else if h' : v ∈ declared \ openVars then τ ⟨v, h'⟩
      else default)

/-- Unfold `openPartitionFunctionOn` as a direct sum over assignments to `declared \ openVars`. -/
theorem openPartitionFunctionOn_eq_sum [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → R) (F : CSP Rel V) (declared openVars : Finset V)
    (α : openVars → D) :
    F.openPartitionFunctionOn wt declared openVars α =
      ∑ τ : (declared \ openVars : Finset V) → D,
        F.weight wt fun v =>
          if h : v ∈ openVars then α ⟨v, h⟩
          else if h' : v ∈ declared \ openVars then τ ⟨v, h'⟩
          else default := by
  unfold openPartitionFunctionOn partitionFunctionOn
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [weight_restrictOn]
  exact weight_congr fun v _ => by by_cases hv : v ∈ openVars <;> simp [hv]

/-- Identify `openPartitionFunctionOn` on `openVars ⊆ declared` with
`Cslib.BitString.ScopedTensor.marginal` of the full declared-variable CSP weight. -/
theorem openPartitionFunctionOn_eq_marginal [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → R) (F : CSP Rel V) {declared openVars : Finset V}
    (hopen : openVars ⊆ declared) (α : openVars → D) :
    F.openPartitionFunctionOn wt declared openVars α =
      Cslib.BitString.ScopedTensor.marginal (fun _ => D) hopen
        (fun z => F.weight wt fun v => if h : v ∈ declared then z ⟨v, h⟩ else default) α := by
  rw [openPartitionFunctionOn_eq_sum]
  have haux : ∀ (u : Finset V) (hd : Disjoint u openVars) (hu : u ∪ openVars = declared),
      (∑ τ : u → D, F.weight wt fun v =>
          if h : v ∈ openVars then α ⟨v, h⟩
          else if h' : v ∈ u then τ ⟨v, h'⟩
          else default) =
        Cslib.BitString.ScopedTensor.marginal (fun _ => D) hopen
          (fun z => F.weight wt fun v => if h : v ∈ declared then z ⟨v, h⟩ else default) α := by
    intro u hd hu
    subst hu
    rw [Cslib.BitString.ScopedTensor.marginal_eq_sum (fun _ => D) hd]
    refine Finset.sum_congr rfl fun τ _ => weight_congr fun v _ => ?_
    by_cases hv : v ∈ openVars
    · simp [hv, Equiv.piFinsetUnion_right]
    · by_cases hu' : v ∈ u <;> simp [hv, hu', Equiv.piFinsetUnion_left]
  exact haux (declared \ openVars) disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hopen)

/-- Staged partial contraction of an open-variable CSP partition function via
`Cslib.BitString.ScopedTensor.marginal`. -/
theorem marginal_openPartitionFunctionOn [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → R) (F : CSP Rel V) {declared openVars subVars : Finset V}
    (hopen : openVars ⊆ declared) (hsub : subVars ⊆ openVars) :
    Cslib.BitString.ScopedTensor.marginal (fun _ => D) hsub
        (F.openPartitionFunctionOn wt declared openVars) =
      F.openPartitionFunctionOn wt declared subVars := by
  have h₁ : F.openPartitionFunctionOn wt declared openVars =
      Cslib.BitString.ScopedTensor.marginal (fun _ => D) hopen
        (fun z => F.weight wt fun v => if h : v ∈ declared then z ⟨v, h⟩ else default) :=
    funext (openPartitionFunctionOn_eq_marginal wt F hopen)
  have h₂ : F.openPartitionFunctionOn wt declared subVars =
      Cslib.BitString.ScopedTensor.marginal (fun _ => D) (hsub.trans hopen)
        (fun z => F.weight wt fun v => if h : v ∈ declared then z ⟨v, h⟩ else default) :=
    funext (openPartitionFunctionOn_eq_marginal wt F (hsub.trans hopen))
  rw [h₁, h₂, Cslib.BitString.ScopedTensor.marginal_marginal]

/-- **Open-variable separator factorization for CSPs.** Let `X, Y` be disjoint open variable sets,
`B ⊆ declared \ (X ∪ Y)` be a separator, and `d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B` be a disjoint
split of the remaining closed variables with `F₁.vars ⊆ X ∪ B ∪ d₁` and `F₂.vars ⊆ Y ∪ B ∪ d₂`.
Keeping `x : X → D` and `y : Y → D` free, the open-variable partition function of `F₁ ++ F₂`
factors across `B → D` over any semiring. -/
theorem openPartitionFunctionOn_separator [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → R) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂)
    (x : X → D) (y : Y → D) :
    let hXB : Disjoint X B :=
      (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
    let hYB : Disjoint Y B :=
      (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
    openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
        (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) =
      ∑ s : B → D,
        openPartitionFunctionOn wt F₁ (X ∪ B ∪ d₁) (X ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)) *
        openPartitionFunctionOn wt F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)) := by
  intro hXB hYB
  have hU : (X ∪ B ∪ d₁) ∪ (Y ∪ B ∪ d₂) = declared ∪ (X ∪ Y) := by
    ext v
    have hpartv := Finset.ext_iff.mp hpart v
    have hBv := @hB v
    simp only [Finset.mem_union, Finset.mem_sdiff] at hpartv hBv ⊢
    tauto
  have hsep : (X ∪ B ∪ d₁) ∩ (Y ∪ B ∪ d₂) ⊆ B := fun v hv => by
    have hpartv := Finset.ext_iff.mp hpart v
    have hxy : v ∈ X → v ∉ Y := fun h => Finset.disjoint_left.mp hXY h
    have hd : v ∈ d₁ → v ∉ d₂ := fun h => Finset.disjoint_left.mp hdisj h
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hv hpartv
    tauto
  have hS₁ : X ∪ B ∪ d₁ ⊆ declared ∪ (X ∪ Y) := Finset.subset_union_left.trans hU.le
  have hS₂ : Y ∪ B ∪ d₂ ⊆ declared ∪ (X ∪ Y) := Finset.subset_union_right.trans hU.le
  let f₁ (z₁ : ↥(X ∪ B ∪ d₁) → D) : R :=
    F₁.weight wt fun v => if h : v ∈ X ∪ B ∪ d₁ then z₁ ⟨v, h⟩ else default
  let f₂ (z₂ : ↥(Y ∪ B ∪ d₂) → D) : R :=
    F₂.weight wt fun v => if h : v ∈ Y ∪ B ∪ d₂ then z₂ ⟨v, h⟩ else default
  have hwt : (fun z : ↥(declared ∪ (X ∪ Y)) → D =>
      (F₁ ++ F₂).weight wt fun v => if h : v ∈ declared ∪ (X ∪ Y) then z ⟨v, h⟩ else default) =
      fun z : ↥(declared ∪ (X ∪ Y)) → D =>
        f₁ (Finset.restrict₂ (π := fun _ => D) hS₁ z) *
        f₂ (Finset.restrict₂ (π := fun _ => D) hS₂ z) :=
    funext fun z => (weight_append wt F₁ F₂ _).trans <| congrArg₂ (· * ·)
      (weight_congr fun v hv => by
        have hv₁ := h₁ (List.mem_toFinset.mpr hv)
        rw [dite_eq_left (hS₁ hv₁), dite_eq_left hv₁]
        rfl)
      (weight_congr fun v hv => by
        have hv₂ := h₂ (List.mem_toFinset.mpr hv)
        rw [dite_eq_left (hS₂ hv₂), dite_eq_left hv₂]
        rfl)
  rw [show openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y) =
      openPartitionFunctionOn wt (F₁ ++ F₂) (declared ∪ (X ∪ Y)) (X ∪ Y) by
      funext α
      simp only [openPartitionFunctionOn, Finset.union_sdiff_distrib, Finset.sdiff_self,
        Finset.union_empty],
    openPartitionFunctionOn_eq_marginal wt (F₁ ++ F₂) Finset.subset_union_right, hwt,
    Cslib.ForMathlib.Matrix.marginal_mul_separator_factor (fun _ => D) hXY hXB hYB
      Finset.subset_union_left Finset.subset_union_left hsep hU f₁ f₂ x y]
  dsimp only [f₁, f₂]
  simp_rw [← openPartitionFunctionOn_eq_marginal wt F₁ Finset.subset_union_left,
    ← openPartitionFunctionOn_eq_marginal wt F₂ Finset.subset_union_left]

private lemma sum_openPartitionFunctionOn_left [Semiring R] [DecidableEq V] [Fintype D]
    [Inhabited D] (wt : Rel → List D → R) (F : CSP Rel V) {X B d : Finset V}
    (hXB : Disjoint X B) (hBd : Disjoint B d) (s : B → D) :
    (∑ x : X → D,
        F.openPartitionFunctionOn wt (X ∪ B ∪ d) (X ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hXB (x, s))) =
      (F.restrictOn B fun v => if h : v ∈ B then s ⟨v, h⟩ else default).partitionFunctionOn
        (pinnedWeight wt) (X ∪ d) := by
  rw [← Cslib.BitString.ScopedTensor.marginal_eq_sum (fun _ => D) hXB,
    marginal_openPartitionFunctionOn wt F Finset.subset_union_left Finset.subset_union_right,
    openPartitionFunctionOn,
    show (X ∪ B ∪ d) \ B = X ∪ d by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hB⟩ => by tauto, fun h => ⟨by tauto, fun hB =>
        h.elim (Finset.disjoint_left.mp hXB · hB) (Finset.disjoint_right.mp hBd · hB)⟩⟩]

/-- **Closing exterior variables recovers `partitionFunctionOn_separator`.** Summing the
open-variable factorization over `x : X → D` and `y : Y → D` yields both
`partitionFunctionOn wt (F₁ ++ F₂) declared` and the exact scalar separator sum of
`partitionFunctionOn_separator` on `X ∪ d₁` and `Y ∪ d₂`. -/
theorem sum_openPartitionFunctionOn_separator [Semiring R] [DecidableEq V] [Fintype D]
    [Inhabited D] (wt : Rel → List D → R) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hopen : X ∪ Y ⊆ declared) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂) :
    (F₁ ++ F₂).partitionFunctionOn wt declared =
      ∑ x : X → D, ∑ y : Y → D,
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) ∧
    (∑ x : X → D, ∑ y : Y → D,
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y))) =
      ∑ s : B → D,
        let ext : V → D := fun v => if h : v ∈ B then s ⟨v, h⟩ else default
        (F₁.restrictOn B ext).partitionFunctionOn (pinnedWeight wt) (X ∪ d₁) *
          (F₂.restrictOn B ext).partitionFunctionOn (pinnedWeight wt) (Y ∪ d₂) := by
  have hclose : (F₁ ++ F₂).partitionFunctionOn wt declared =
      ∑ x : X → D, ∑ y : Y → D,
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) := by
    rw [partitionFunctionOn, ← Cslib.BitString.ScopedTensor.sum_marginal (fun _ => D) hopen,
      ← (Equiv.piFinsetUnion (fun _ => D) hXY).sum_comp, Fintype.sum_prod_type]
    simp_rw [openPartitionFunctionOn_eq_marginal wt (F₁ ++ F₂) hopen]
  refine ⟨hclose, ?_⟩
  have hXB : Disjoint X B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
  have hYB : Disjoint Y B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
  have hBd : Disjoint B (d₁ ∪ d₂) := hpart ▸ disjoint_sdiff_self_right
  simp_rw [openPartitionFunctionOn_separator wt hXY hB hpart hdisj h₁ h₂]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul_sum,
    sum_openPartitionFunctionOn_left wt F₁ hXB (hBd.mono_right Finset.subset_union_left) s,
    sum_openPartitionFunctionOn_left wt F₂ hYB (hBd.mono_right Finset.subset_union_right) s]

private lemma assign_agree_side [DecidableEq V] [Inhabited D] {S Z B d I declared : Finset V}
    (hZS : Z ⊆ S) (hdI : d ⊆ I) (hB : B ⊆ declared \ S) (hpart : I = (declared \ S) \ B)
    (hZB : Disjoint Z B) (hs : (Z ∪ B ∪ d) \ (Z ∪ B) = d)
    (α : S → D) (z : Z → D) (hα : ∀ (v : V) (hv : v ∈ Z), α ⟨v, hZS hv⟩ = z ⟨v, hv⟩)
    (h : (i : ↥(B ∪ I)) → D) {v : V} (hv : v ∈ Z ∪ B ∪ d) :
    (if h₁ : v ∈ S then α ⟨v, h₁⟩
      else if h₂ : v ∈ declared \ S then
        h ⟨v, by rwa [hpart, Finset.union_sdiff_of_subset hB]⟩
      else default) =
    (if h₁ : v ∈ Z ∪ B then
        Equiv.piFinsetUnion (fun _ => D) hZB
          (z, fun i => h ⟨i.val, Finset.mem_union_left _ i.property⟩) ⟨v, h₁⟩
      else if h₂ : v ∈ (Z ∪ B ∪ d) \ (Z ∪ B) then
        h ⟨v, Finset.mem_union_right _ (hdI (hs ▸ h₂))⟩
      else default) := by
  by_cases hvZ : v ∈ Z
  · simp [hvZ, hZS hvZ, Finset.mem_union_left B hvZ, hα v hvZ, Equiv.piFinsetUnion_left]
  · by_cases hvB : v ∈ B
    · have hvs : v ∈ declared \ S := hB hvB
      simp [hvB, (Finset.mem_sdiff.mp hvs).2, Finset.mem_union_right Z hvB, hvs,
        Equiv.piFinsetUnion_right]
    · have hvd : v ∈ d := by
        simp only [Finset.mem_union] at hv
        tauto
      have hvs : v ∈ declared \ S := Finset.sdiff_subset (hpart ▸ hdI hvd)
      have hvZB : v ∉ Z ∪ B := by simp [hvZ, hvB]
      simp [(Finset.mem_sdiff.mp hvs).2, hvZB, hvs, hvd]

/-- **Relational open-variable separator factorization for CSPs.** -/
theorem openSatisfiable_separator [DecidableEq V] [Inhabited D]
    (sem : Rel → List D → Prop) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂)
    (x : X → D) (y : Y → D) :
    let hXB : Disjoint X B :=
      (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
    let hYB : Disjoint Y B :=
      (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
    OpenSatisfiable sem (F₁ ++ F₂) declared (X ∪ Y)
        (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) ↔
      ∃ s : B → D,
        OpenSatisfiable sem F₁ (X ∪ B ∪ d₁) (X ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)) ∧
        OpenSatisfiable sem F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
          (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)) := by
  intro hXB hYB
  have hBI : Disjoint B (d₁ ∪ d₂) := by
    rw [hpart]
    exact disjoint_sdiff_self_right
  have hdom : B ∪ (d₁ ∪ d₂) = declared \ (X ∪ Y) := by
    rw [hpart, Finset.union_sdiff_of_subset hB]
  have hs₁ : (X ∪ B ∪ d₁) \ (X ∪ B) = d₁ := Finset.union_sdiff_cancel_left <|
    Finset.disjoint_left.mpr fun v hv hvd₁ => by
      have hv' : v ∈ (declared \ (X ∪ Y)) \ B := hpart ▸ Finset.mem_union_left d₂ hvd₁
      simp only [Finset.mem_sdiff, Finset.mem_union] at hv hv'
      tauto
  have hs₂ : (Y ∪ B ∪ d₂) \ (Y ∪ B) = d₂ := Finset.union_sdiff_cancel_left <|
    Finset.disjoint_left.mpr fun v hv hvd₂ => by
      have hv' : v ∈ (declared \ (X ∪ Y)) \ B := hpart ▸ Finset.mem_union_right d₁ hvd₂
      simp only [Finset.mem_sdiff, Finset.mem_union] at hv hv'
      tauto
  let P₁ (x : X → D) (s : B → D) (u₁ : d₁ → D) : Prop :=
    ∀ c ∈ F₁, sem c.rel (c.scope.map fun v =>
      if h₁ : v ∈ X ∪ B then Equiv.piFinsetUnion (fun _ => D) hXB (x, s) ⟨v, h₁⟩
      else if h₂ : v ∈ (X ∪ B ∪ d₁) \ (X ∪ B) then u₁ ⟨v, by simpa only [hs₁] using h₂⟩
      else default)
  let P₂ (s : B → D) (y : Y → D) (u₂ : d₂ → D) : Prop :=
    ∀ c ∈ F₂, sem c.rel (c.scope.map fun v =>
      if h₁ : v ∈ Y ∪ B then Equiv.piFinsetUnion (fun _ => D) hYB (y, s) ⟨v, h₁⟩
      else if h₂ : v ∈ (Y ∪ B ∪ d₂) \ (Y ∪ B) then u₂ ⟨v, by simpa only [hs₂] using h₂⟩
      else default)
  have heq₁ (s : B → D) : OpenSatisfiable sem F₁ (X ∪ B ∪ d₁) (X ∪ B)
      (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)) ↔ ∃ u₁, P₁ x s u₁ :=
    ⟨fun ⟨τ, hτ⟩ => ⟨fun i => τ ⟨i.val, by simpa only [hs₁] using i.property⟩, hτ⟩,
      fun ⟨u₁, hu₁⟩ => ⟨fun i => u₁ ⟨i.val, by simpa only [hs₁] using i.property⟩, hu₁⟩⟩
  have heq₂ (s : B → D) : OpenSatisfiable sem F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
      (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)) ↔ ∃ u₂, P₂ s y u₂ :=
    ⟨fun ⟨τ, hτ⟩ => ⟨fun i => τ ⟨i.val, by simpa only [hs₂] using i.property⟩, hτ⟩,
      fun ⟨u₂, hu₂⟩ => ⟨fun i => u₂ ⟨i.val, by simpa only [hs₂] using i.property⟩, hu₂⟩⟩
  simp_rw [heq₁, heq₂,
    ← Cslib.ForMathlib.Matrix.exists_separator_factor (fun _ => D) hdisj hBI P₁ P₂ x y]
  have hL (h : (i : ↥(B ∪ (d₁ ∪ d₂))) → D) {c} (hc : c ∈ F₁) :=
    List.map_congr_left fun v hv => assign_agree_side Finset.subset_union_left
      Finset.subset_union_left hB hpart hXB hs₁ (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) x
      (fun _ hv => Equiv.piFinsetUnion_left _ hXY hv _) h
      (h₁ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)))
  have hR (h : (i : ↥(B ∪ (d₁ ∪ d₂))) → D) {c} (hc : c ∈ F₂) :=
    List.map_congr_left fun v hv => assign_agree_side Finset.subset_union_right
      Finset.subset_union_right hB hpart hYB hs₂ (Equiv.piFinsetUnion (fun _ => D) hXY (x, y)) y
      (fun _ hv => Equiv.piFinsetUnion_right _ hXY hv _) h
      (h₂ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)))
  refine ⟨fun ⟨τ, hτ⟩ =>
      let h : (i : ↥(B ∪ (d₁ ∪ d₂))) → D := fun i => τ ⟨i.val, hdom ▸ i.property⟩
      ⟨h, fun c hc => (hL h hc).subst (motive := sem c.rel) (hτ c (List.mem_append_left F₂ hc)),
        fun c hc => (hR h hc).subst (motive := sem c.rel) (hτ c (List.mem_append_right F₁ hc))⟩,
    fun ⟨h, hl, hr⟩ => ⟨fun i => h ⟨i.val, by simpa only [hdom] using i.property⟩,
      fun c hc => (List.mem_append.mp hc).elim
        (fun hc₁ => by simpa only [hL h hc₁] using hl c hc₁)
        (fun hc₂ => by simpa only [hR h hc₂] using hr c hc₂)⟩⟩

/-- Under `0`/`1` natural weights, `openPartitionFunctionOn` is nonzero iff `OpenSatisfiable`. -/
theorem openPartitionFunctionOn_ne_zero_iff_openSatisfiable [DecidableEq V] [Fintype D]
    [Inhabited D] (sem : Rel → List D → Bool) (F : CSP Rel V) (declared openVars : Finset V)
    (α : openVars → D) :
    F.openPartitionFunctionOn (fun r w => if sem r w then (1 : ℕ) else 0) declared openVars α ≠ 0 ↔
      OpenSatisfiable (fun r w => sem r w = true) F declared openVars α := by
  rw [openPartitionFunctionOn_eq_sum]
  simp only [ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall,
    weight, List.prod_eq_zero_iff, List.mem_map, OpenSatisfiable]
  refine exists_congr fun τ => ?_
  constructor
  · intro h c hc
    by_contra hf
    exact h ⟨c, hc, by rw [ite_eq_right hf]⟩
  · rintro h ⟨c, hc, hc0⟩
    simp only [h c hc, ↓reduceIte, one_ne_zero] at hc0

/-- **Matrix rank bound for an open-variable CSP table across separator `B`.** -/
theorem rank_openPartitionFunctionOn_le [CommSemiring R] [StrongRankCondition R] [DecidableEq V]
    [Fintype D] [Inhabited D] (wt : Rel → List D → R) {X Y B d₁ d₂ declared : Finset V}
    {F₁ F₂ : CSP Rel V} (hXY : Disjoint X Y)
    (hB : B ⊆ declared \ (X ∪ Y)) (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B)
    (hdisj : Disjoint d₁ d₂) (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁)
    (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂) :
    (Matrix.of fun (x : X → D) (y : Y → D) =>
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y))).rank ≤
      Fintype.card D ^ B.card := by
  have hcard : Fintype.card (B → D) = Fintype.card D ^ B.card := by simp
  rw [← hcard]
  exact Cslib.ForMathlib.Matrix.rank_le_card_of_eq_sum_mul _ _ fun x y =>
    openPartitionFunctionOn_separator wt hXY hB hpart hdisj h₁ h₂ x y

/-- Nonnegativity of `openPartitionFunctionOn` when every constraint weight is nonnegative. -/
theorem openPartitionFunctionOn_nonneg [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [DecidableEq V] [Fintype D] [Inhabited D] (wt : Rel → List D → R) (hwt : ∀ r w, 0 ≤ wt r w)
    (F : CSP Rel V) (declared openVars : Finset V) (α : openVars → D) :
    0 ≤ F.openPartitionFunctionOn wt declared openVars α := by
  have hwt_nonneg : ∀ (G : CSP Rel V) (g : V → D), 0 ≤ G.weight wt g := fun G g => by
    induction G with
    | nil => simp [weight]
    | cons c cs ih =>
      rw [weight, List.map_cons, List.prod_cons]
      exact mul_nonneg (hwt _ _) ih
  rw [openPartitionFunctionOn_eq_sum]
  exact Finset.sum_nonneg fun _ _ => hwt_nonneg F _

/-- **Nonnegative factorization for an open-variable CSP table with nonnegative weights.** -/
theorem hasNonnegFactorization_openPartitionFunctionOn [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [DecidableEq V] [Fintype D] [Inhabited D] (wt : Rel → List D → R)
    (hwt : ∀ r w, 0 ≤ wt r w) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂) :
    (Matrix.of fun (x : X → D) (y : Y → D) =>
        openPartitionFunctionOn wt (F₁ ++ F₂) declared (X ∪ Y)
          (Equiv.piFinsetUnion (fun _ => D) hXY (x, y))).HasNonnegFactorization (B → D) := by
  have hXB : Disjoint X B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
  have hYB : Disjoint Y B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
  refine ⟨Matrix.of fun x s => openPartitionFunctionOn wt F₁ (X ∪ B ∪ d₁) (X ∪ B)
      (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)),
    Matrix.of fun s y => openPartitionFunctionOn wt F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
      (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)),
    fun x s => openPartitionFunctionOn_nonneg wt hwt _ _ _ _,
    fun s y => openPartitionFunctionOn_nonneg wt hwt _ _ _ _, Matrix.ext fun x y => by
      simpa only [Matrix.mul_apply, Matrix.of_apply] using
        (openPartitionFunctionOn_separator wt hXY hB hpart hdisj h₁ h₂ x y).symm⟩

open Classical in
/-- **Rectangle cover bound for relational open-variable CSP satisfiability across separator `B`.**
-/
theorem coverNumberFun_openSatisfiable_le [DecidableEq V] [Fintype D] [Inhabited D]
    (sem : Rel → List D → Prop) {X Y B d₁ d₂ declared : Finset V} {F₁ F₂ : CSP Rel V}
    (hXY : Disjoint X Y) (hB : B ⊆ declared \ (X ∪ Y))
    (hpart : d₁ ∪ d₂ = (declared \ (X ∪ Y)) \ B) (hdisj : Disjoint d₁ d₂)
    (h₁ : F₁.vars.toFinset ⊆ X ∪ B ∪ d₁) (h₂ : F₂.vars.toFinset ⊆ Y ∪ B ∪ d₂) :
    Communication.Nondeterministic.coverNumberFun true
        (fun (x : X → D) (y : Y → D) =>
          decide (OpenSatisfiable sem (F₁ ++ F₂) declared (X ∪ Y)
            (Equiv.piFinsetUnion (fun _ => D) hXY (x, y))))
        Set.univ Set.univ ≤
      (Fintype.card D ^ B.card : ℕ) := by
  have hXB : Disjoint X B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_left
  have hYB : Disjoint Y B :=
    (Finset.disjoint_sdiff.mono_right hB).mono_left Finset.subset_union_right
  have hcard : Fintype.card (B → D) = Fintype.card D ^ B.card := by simp
  rw [← hcard]
  exact Communication.Nondeterministic.coverNumberFun_le_card_of_rectangularFibers
    (S := B → D)
    (fun x y s =>
      OpenSatisfiable sem F₁ (X ∪ B ∪ d₁) (X ∪ B)
        (Equiv.piFinsetUnion (fun _ => D) hXB (x, s)) ∧
      OpenSatisfiable sem F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
        (Equiv.piFinsetUnion (fun _ => D) hYB (y, s)))
    (fun s => ⟨{x | OpenSatisfiable sem F₁ (X ∪ B ∪ d₁) (X ∪ B)
        (Equiv.piFinsetUnion (fun _ => D) hXB (x, s))},
      {y | OpenSatisfiable sem F₂ (Y ∪ B ∪ d₂) (Y ∪ B)
        (Equiv.piFinsetUnion (fun _ => D) hYB (y, s))},
      fun _ _ _ _ => Iff.rfl⟩)
    fun x _ y _ => by
      simpa only [decide_eq_true_eq] using
        openSatisfiable_separator sem hXY hB hpart hdisj h₁ h₂ x y

end Cslib.Logic.PL.CSP
