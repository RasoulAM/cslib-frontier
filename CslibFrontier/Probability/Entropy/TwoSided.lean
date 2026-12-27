/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.Rate
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# The two-sided process of a stationary source

A `StationarySource` gives the laws of the blocks `(X₀, …, Xₙ₋₁)` of a one-sided stationary
process. [Gray, proof of Lemma 8.6.3, p. 188][Gray1988] embeds such a process in a two-sided one:
the stationary process `p` on sequences indexed by `ℤ` with
`p((Xₖ, …, Xₖ₊ₙ₋₁) ∈ F) = m((X₀, …, Xₙ₋₁) ∈ F)` for all integers `k` and all `n`-dimensional
sets `F`, which this condition
specifies uniquely. Its existence is the Kolmogorov extension theorem
[Gray, Theorem 2.7.1, p. 37][Gray1988], which mathlib proves for Polish alphabets
(`MeasureTheory.isProjectiveLimit_projectiveLimit`); a countable alphabet with the discrete
topology is one.

## Main definitions

* `StationarySource.finiteDimLaw S J`: the law of the letters at the finitely many positions `J`.
* `StationarySource.twoSided S`: the two-sided process, a probability measure on `ℤ → α`.

## Main statements

* `StationarySource.map_twoSided_block`: every window `(Xₐ, …, Xₐ₊ₙ₋₁)` of the two-sided process
  has the law of the block of length `n`.
* `StationarySource.eq_twoSided_of_map_block`: this property characterizes the two-sided process.
* `StationarySource.measurePreserving_shift_twoSided`: the two-sided process is stationary, that
  is, the left shift preserves it.
-/

public section

open MeasureTheory

namespace Cslib.Probability.StationarySource

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  (S : StationarySource α)

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] in
/-- The letters at the positions `J ⊆ [a, a + N)` of a block placed at positions `a, …, a + N - 1`.
-/
private def winMap {J : Finset ℤ} {a : ℤ} {N : ℕ} (hJ : ∀ j ∈ J, a ≤ j ∧ j < a + N)
    (x : Fin N → α) : J → α :=
  fun j => x ⟨(j - a).toNat, by have := hJ j j.property; omega⟩

/-- Placing a block in a larger window does not change the law of the letters at `J`. -/
private lemma map_winMap_of_le {J : Finset ℤ} {a b : ℤ} {N M : ℕ}
    (hJa : ∀ j ∈ J, a ≤ j ∧ j < a + N) (hJb : ∀ j ∈ J, b ≤ j ∧ j < b + M) (hab : a ≤ b)
    (hba : b + M ≤ a + N) :
    (S.block N).toMeasure.map (winMap hJa) = (S.block M).toMeasure.map (winMap hJb) := by
  have h : (b - a).toNat + M ≤ N := by omega
  have e : winMap (α := α) hJa =
      winMap hJb ∘ fun x => x ∘ Fin.castLE h ∘ Fin.natAdd (b - a).toNat := by
    funext x j
    simp only [winMap, Function.comp_apply]
    congr 1
    ext
    simp only [Fin.val_castLE, Fin.val_natAdd]
    have := hJb j j.property
    omega
  rw [e, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    PMF.toMeasure_map _ _ Measurable.of_discrete, S.map_window h]

/-- Any two windows containing `J` give the same law of the letters at `J`. -/
private lemma map_winMap_eq {J : Finset ℤ} {a b : ℤ} {N M : ℕ}
    (hJa : ∀ j ∈ J, a ≤ j ∧ j < a + N) (hJb : ∀ j ∈ J, b ≤ j ∧ j < b + M) :
    (S.block N).toMeasure.map (winMap hJa) = (S.block M).toMeasure.map (winMap hJb) := by
  set L := (max (a + N) (b + M) - min a b).toNat
  have hJc : ∀ j ∈ J, min a b ≤ j ∧ j < min a b + L := fun j hj => by
    have := hJa j hj; omega
  rw [← S.map_winMap_of_le hJc hJa (min_le_left a b) (by omega),
    ← S.map_winMap_of_le hJc hJb (min_le_right a b) (by omega)]

/-- The radius of a window `[-r, r)` containing `J`. -/
private def rad (J : Finset ℤ) : ℕ := J.sup Int.natAbs + 1

private lemma mem_window (J : Finset ℤ) :
    ∀ j ∈ J, -(rad J : ℤ) ≤ j ∧ j < -(rad J : ℤ) + (2 * rad J : ℕ) := fun j hj => by
  have := Finset.le_sup (f := Int.natAbs) hj
  simp only [rad]
  omega

/-- The law of the letters at the finitely many positions `J ⊆ ℤ` of the two-sided process: the law
of those letters in a block placed over a window that contains `J`. -/
noncomputable def finiteDimLaw (J : Finset ℤ) : Measure (J → α) :=
  (S.block (2 * rad J)).toMeasure.map (winMap (mem_window J))

instance (J : Finset ℤ) : IsProbabilityMeasure (S.finiteDimLaw J) :=
  by unfold finiteDimLaw; infer_instance

private lemma finiteDimLaw_eq {J : Finset ℤ} {a : ℤ} {N : ℕ} (hJ : ∀ j ∈ J, a ≤ j ∧ j < a + N) :
    S.finiteDimLaw J = (S.block N).toMeasure.map (winMap hJ) :=
  S.map_winMap_eq _ _

/-- The laws of the letters at finite sets of positions are consistent. -/
theorem isProjectiveMeasureFamily_finiteDimLaw :
    IsProjectiveMeasureFamily (α := fun _ : ℤ => α) S.finiteDimLaw := by
  intro I J hJI
  conv_rhs => rw [finiteDimLaw, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rw [S.finiteDimLaw_eq fun j hj => mem_window I j (hJI hj)]
  rfl

/-- The two-sided process of a stationary source: the probability measure on `ℤ → α` whose
finite-dimensional laws are `finiteDimLaw`, by the Kolmogorov extension theorem. -/
noncomputable def twoSided : Measure (ℤ → α) :=
  letI : TopologicalSpace α := ⊥
  haveI : DiscreteTopology α := ⟨rfl⟩
  projectiveLimit S.finiteDimLaw S.isProjectiveMeasureFamily_finiteDimLaw

theorem isProjectiveLimit_twoSided : IsProjectiveLimit S.twoSided S.finiteDimLaw :=
  letI : TopologicalSpace α := ⊥
  haveI : DiscreteTopology α := ⟨rfl⟩
  isProjectiveLimit_projectiveLimit _

instance : IsProbabilityMeasure S.twoSided := S.isProjectiveLimit_twoSided.isProbabilityMeasure

/-- Every window `(Xₐ, …, Xₐ₊ₙ₋₁)` of the two-sided process has the law of the block of
length `n` [Gray, proof of Lemma 8.6.3, p. 188][Gray1988]. -/
theorem map_twoSided_block (a : ℤ) (N : ℕ) :
    S.twoSided.map (fun x (i : Fin N) => x (a + i)) = (S.block N).toMeasure := by
  set I := (Finset.range N).image fun i : ℕ => a + i
  have hI : ∀ j ∈ I, a ≤ j ∧ j < a + N := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    simp only [Finset.mem_range] at hi
    omega
  have hmem : ∀ i : Fin N, a + i ∈ I := fun i =>
    Finset.mem_image.2 ⟨i, Finset.mem_range.2 i.isLt, rfl⟩
  let e : (I → α) → Fin N → α := fun y i => y ⟨a + i, hmem i⟩
  have he : (fun (x : ℤ → α) (i : Fin N) => x (a + i)) = e ∘ I.restrict := rfl
  have hid : e ∘ winMap hI = id := by
    funext x i
    simp only [e, winMap, Function.comp_apply, id_eq]
    congr 1
    ext
    simp
  rw [he, ← Measure.map_map (show Measurable e from .of_discrete)
      (I.measurable_restrict (X := fun _ : ℤ => α)),
    S.isProjectiveLimit_twoSided I, S.finiteDimLaw_eq hI,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete, hid, Measure.map_id]

/-- The two-sided process is the only measure on `ℤ → α` all of whose windows
`(Xₐ, …, Xₐ₊ₙ₋₁)` have the laws of the blocks [Gray, proof of Lemma 8.6.3, p. 188][Gray1988]. -/
theorem eq_twoSided_of_map_block {ν : Measure (ℤ → α)}
    (h : ∀ (a : ℤ) (N : ℕ), ν.map (fun x (i : Fin N) => x (a + i)) = (S.block N).toMeasure) :
    ν = S.twoSided := by
  refine IsProjectiveLimit.unique (fun J => ?_) S.isProjectiveLimit_twoSided
  have hg : Measurable fun (x : ℤ → α) (i : Fin (2 * rad J)) => x (-(rad J : ℤ) + i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have e : J.restrict =
      winMap (mem_window J) ∘ fun (x : ℤ → α) (i : Fin (2 * rad J)) => x (-(rad J : ℤ) + i) := by
    funext x j
    simp only [Finset.restrict, winMap, Function.comp_apply]
    congr 1
    have := mem_window J j j.property
    omega
  rw [e, ← Measure.map_map Measurable.of_discrete hg, h]
  rfl

/-- The two-sided process is stationary: the left shift `(xᵢ) ↦ (xᵢ₊₁)` preserves it. -/
theorem measurePreserving_shift_twoSided :
    MeasurePreserving (fun (x : ℤ → α) i => x (i + 1)) S.twoSided S.twoSided := by
  have hs : Measurable fun (x : ℤ → α) i => x (i + 1) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine ⟨hs, S.eq_twoSided_of_map_block fun a N => ?_⟩
  rw [Measure.map_map (measurable_pi_iff.2 fun i => measurable_pi_apply _) hs,
    ← S.map_twoSided_block (a + 1) N]
  congr 1
  funext x i
  simp only [Function.comp_apply]
  congr 1
  ring

end Cslib.Probability.StationarySource
