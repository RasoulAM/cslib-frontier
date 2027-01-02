/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurable embeddings of countable spaces and finite tuples

On a countable space with measurable singletons every set is countable, hence measurable. So an
injective map from such a space into a space with measurable singletons is measurable, and it
sends every set to a countable, hence measurable, set: it is a measurable embedding. This removes
the measurability side conditions when transferring measures and integrals along an injection of a
finite or countable space, for instance a finite subdomain or a finite cube of signs.

## Main results

* `Cslib.ForMathlib.MeasurableEmbedding.of_countable`: an injective map from a countable space with
  measurable singletons into a space with measurable singletons is a measurable embedding.
* `Cslib.ForMathlib.MeasurableEmbedding.splitLast`: split a tuple at its final coordinate.
-/

public section

namespace Cslib.ForMathlib.MeasurableEmbedding

/-- An injective map from a countable space with measurable singletons into a space with
measurable singletons is a measurable embedding: every set of the source is countable, and so is
its image. -/
theorem of_countable {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : α → β} (hf : Function.Injective f) : MeasurableEmbedding f where
  injective := hf
  measurable := .of_discrete
  measurableSet_image' _ _ := ((Set.to_countable _).image f).measurableSet

/-- Splitting off the last coordinate is a measurable embedding, written with
`castSucc` so that the prefix agrees definitionally with the shorter tuple. -/
theorem splitLast {n : ℕ} (α : Fin (n + 1) → Type*)
    [∀ i, MeasurableSpace (α i)] :
    MeasurableEmbedding (fun x : ∀ i, α i => (fun j : Fin n => x j.castSucc, x (Fin.last n))) := by
  have h : MeasurableEmbedding (fun x : ∀ i, α i =>
      (fun j : Fin n => x ((Fin.last n).succAbove j), x (Fin.last n))) :=
    ((MeasurableEquiv.piFinSuccAbove α (Fin.last n)).trans
      MeasurableEquiv.prodComm).measurableEmbedding
  rwa [Fin.succAbove_last] at h

end Cslib.ForMathlib.MeasurableEmbedding
