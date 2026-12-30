/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fintype/CardEmbedding.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Counting ordered selections from a bipartite matching

When neither coordinate repeats in a finite set of pairs, selecting distinct pairs
is equivalent to selecting two lists of distinct coordinates paired pointwise in the set.

## Main results

* `Cslib.ForMathlib.Finset.card_embedding_pairs_of_injOn`
-/

public section

open Finset

/-- If both projections are injective on `D`, pairs of embeddings that land pointwise in
`D` are counted by the falling factorial of its size. -/
theorem Cslib.ForMathlib.Finset.card_embedding_pairs_of_injOn (ι : Type*) {α β : Type*}
    [Fintype ι] [Fintype α] [Fintype β] (D : Finset (α × β))
    [DecidablePred fun p : (ι ↪ α) × (ι ↪ β) => ∀ i, (p.1 i, p.2 i) ∈ D]
    (h₁ : Set.InjOn Prod.fst (D : Set (α × β)))
    (h₂ : Set.InjOn Prod.snd (D : Set (α × β))) :
    #{p : (ι ↪ α) × (ι ↪ β) | ∀ i, (p.1 i, p.2 i) ∈ D} =
      D.card.descFactorial (Fintype.card ι) := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_coe D, ← Fintype.card_embedding_eq]
  let r : ↥D ↪ α := ⟨fun d => d.val.1, fun d e h => Subtype.ext (h₁ d.property e.property h)⟩
  let c : ↥D ↪ β := ⟨fun d => d.val.2, fun d e h => Subtype.ext (h₂ d.property e.property h)⟩
  exact Fintype.card_congr
    { toFun := fun p => ⟨fun i => ⟨(p.val.1 i, p.val.2 i), p.property i⟩,
        fun _ _ h => p.val.1.injective (congrArg (fun d : ↥D => d.val.1) h)⟩
      invFun := fun f => ⟨(f.trans r, f.trans c), fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
