/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork

/-!
# Networks with new observations

A reduction can add observations to a `ConditionalNetwork`. Then the given time-points get even
numbers, and the new observations odd ones. This module has the bijection for this, and a network
for inputs that are not valid.

## Main definitions

* `Cslib.Complexity.ConditionalNetwork.evenOdd`: the time-points of the new network.
* `Cslib.Complexity.ConditionalNetwork.sameObservation`: a network that is not valid.

## Main results

* `Cslib.Complexity.ConditionalNetwork.forall_even_iff`: what has to hold for the time-points of a
  constraint can be stated for the given time-points.
-/

public section

namespace Cslib.Complexity.ConditionalNetwork

variable {z n : ℕ} {A B : List ℕ}

private theorem mem_evenOdd {v : ℕ} :
    v ∈ 2 * z :: ((A.map (2 * ·) ++ (List.range n).map (2 * · + 1)) ++ B.map (2 * ·)) ↔
      (∃ x ∈ z :: (A ++ B), 2 * x = v) ∨ ∃ k < n, 2 * k + 1 = v := by
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | (⟨x, hx, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact .inl ⟨_, .inl rfl, rfl⟩
    · exact .inl ⟨x, .inr (.inl hx), rfl⟩
    · exact .inr ⟨k, hk, rfl⟩
    · exact .inl ⟨x, .inr (.inr hx), rfl⟩
  · rintro (⟨x, rfl | hx | hx, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl (.inl ⟨x, hx, rfl⟩))
    · exact .inr (.inr ⟨x, hx, rfl⟩)
    · exact .inr (.inl (.inr ⟨k, hk, rfl⟩))

/-- The time-points of a network with `n` new observations. The time-point `x` gets the number
`2 * x`, and the new observation `k` the number `2 * k + 1`. -/
noncomputable def evenOdd (z : ℕ) (A B : List ℕ) (n : ℕ) : {v // v ∈ z :: (A ++ B)} ⊕ Fin n ≃
    {v // v ∈ 2 * z :: ((A.map (2 * ·) ++ (List.range n).map (2 * · + 1)) ++ B.map (2 * ·))} :=
  Equiv.ofBijective (Sum.elim (fun x => ⟨2 * x.val, mem_evenOdd.mpr (.inl ⟨_, x.property, rfl⟩)⟩)
    fun k => ⟨2 * k.val + 1, mem_evenOdd.mpr (.inr ⟨_, k.isLt, rfl⟩)⟩) (by
    constructor
    · rintro (x | j) (y | k) h <;> have := congrArg Subtype.val h <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at this
      · exact congrArg _ (Subtype.ext (by omega))
      · omega
      · omega
      · exact congrArg _ (Fin.ext (by omega))
    · rintro ⟨v, hv⟩
      rcases mem_evenOdd.mp hv with ⟨x, hx, rfl⟩ | ⟨k, hk, rfl⟩
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr ⟨k, hk⟩, rfl⟩)

/-- The given time-points get even numbers. -/
@[simp] theorem evenOdd_inl (x : {v // v ∈ z :: (A ++ B)}) :
    (evenOdd z A B n (.inl x)).val = 2 * x.val := by rfl

/-- The new observations get odd numbers. -/
@[simp] theorem evenOdd_inr (k : Fin n) : (evenOdd z A B n (.inr k)).val = 2 * k.val + 1 := by rfl

/-- What holds for all time-points with the numbers `2 * a` and `2 * b` holds for the given
time-points `a` and `b`. -/
theorem forall_even_iff {a b : ℕ} {p : {v // v ∈ 2 * z ::
      ((A.map (2 * ·) ++ (List.range n).map (2 * · + 1)) ++ B.map (2 * ·))} → _ → Prop} :
    (∀ x y, x.val = 2 * a → y.val = 2 * b → p x y) ↔ ∀ x y, x.val = a → y.val = b →
      p (evenOdd z A B n (.inl x)) (evenOdd z A B n (.inl y)) := by
  constructor
  · exact fun h x y hx hy => h _ _ (by simp [hx]) (by simp [hy])
  · intro h x y hx hy
    obtain ⟨x | k, rfl⟩ := (evenOdd z A B n).surjective x
    · obtain ⟨y | k, rfl⟩ := (evenOdd z A B n).surjective y
      · exact h x y (by simpa using hx) (by simpa using hy)
      · simp only [evenOdd_inr] at hy; omega
    · simp only [evenOdd_inr] at hx; omega

/-- A network in which two propositions have the same observation. -/
@[expose] def sameObservation : ConditionalNetwork := ⟨0, [0, 0], [], []⟩

/-- This is not allowed. -/
theorem sameObservation_notMem (K : Type*) [Ring K] [LinearOrder K] :
    sameObservation ∉ dynamicallyConsistent K := fun h => by simpa [sameObservation] using h.1

end Cslib.Complexity.ConditionalNetwork
