/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Digraph.Torso
import Batteries.Data.Vector.Lemmas

/-!
# Computing the directed torso by Warshall's algorithm

A Boolean mask identifies the omitted vertices. Only these vertices may act as
pivots, so a shortcut cannot use a retained vertex internally. Each round
materializes the next table on the original vertex numbering. The final round
clears the diagonal, including cycles through omitted vertices.

## Main definitions

* `Cslib.Complexity.OCT.Closure.run` processes a list of pivots from right to left.
* `Cslib.Complexity.OCT.Closure.table` processes all vertices and removes loops.

## Main results

* `Cslib.Complexity.OCT.Closure.table_correct` identifies the entries at retained
  endpoints with the arcs of the directed torso.

## References

Adapted from SiliconRaven's [OCT/Closure.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Closure.lean
-/

public section

namespace Cslib.Complexity.OCT.Closure

open Cslib.ForMathlib.Digraph

variable {V A B : Type*} {G : Digraph V} {n : ℕ}

/-- Process the tail first, allowing each marked pivot to join two segments
from the previous table. A direct edge needs no pivot. -/
@[expose] def run (edges : Fin n → Fin n → Bool) (a : Fin n → Bool) :
    List (Fin n) → Vector (Vector Bool n) n
  | [] => Vector.ofFn fun i => Vector.ofFn (edges i)
  | k :: ks =>
    let t := run edges a ks
    Vector.ofFn fun i => Vector.ofFn fun j =>
      (t.get i).get j || (a k && ((t.get i).get k && (t.get k).get j))

/-- Process the marked vertices in descending order and clear the diagonal.
Both axes retain the input numbering. -/
@[expose] def table (edges : Fin n → Fin n → Bool) (a : Fin n → Bool) :
    Vector (Vector Bool n) n :=
  let t := run edges a (List.finRange n)
  Vector.ofFn fun i => Vector.ofFn fun j => decide (i ≠ j) && (t.get i).get j

private theorem enlarge {e : A ↪ V} {f : B ↪ V} {x y : V}
    (h : ∀ u, u ∉ Set.range e → u ∉ Set.range f) (s : Segment G e x y) :
    Segment G f x y := by
  induction s with
  | direct edge => exact .direct edge
  | step _ hv edge ih => exact .step ih (h _ hv) edge

-- A segment using the new pivot more than once can skip the intervening cycle.
private theorem pivot {e : A ↪ V} {f : B ↪ V} {k x y : V} {p : Prop}
    (h : ∀ u, u ∉ Set.range f ↔ u ∉ Set.range e ∨ u = k ∧ p) :
    Segment G f x y ↔ Segment G e x y ∨ p ∧ Segment G e x k ∧ Segment G e k y := by
  constructor
  · intro s
    induction s with
    | direct edge => exact .inl (.direct edge)
    | step _ hu edge ih =>
      rcases (h _).mp hu with hv | ⟨rfl, hp⟩
      · rcases ih with ih | ⟨hp, a, b⟩
        · exact .inl (.step ih hv edge)
        · exact .inr ⟨hp, a, .step b hv edge⟩
      · rcases ih with ih | ⟨_, ih, _⟩ <;> exact .inr ⟨hp, ih, .direct edge⟩
  · have up (u : V) (hu : u ∉ Set.range e) := (h u).mpr (.inl hu)
    rintro (s | ⟨hp, left, right⟩)
    · exact enlarge up s
    · induction right with
      | direct edge => exact .step (enlarge up left) ((h k).mpr (.inr ⟨rfl, hp⟩)) edge
      | step _ hu edge ih => exact .step ih (up _ hu) edge

-- Remove precisely the marked vertices among the pivots processed so far.
private def retained (ρ : Fin n ≃ V) (a : Fin n → Bool) (ks : List (Fin n)) :=
  Function.Embedding.subtype (fun x => ¬ (ρ.symm x ∈ ks ∧ a (ρ.symm x) = true))

private theorem run_correct (ρ : Fin n ≃ V) (edges : Fin n → Fin n → Bool)
    (a : Fin n → Bool) (he : ∀ i j, edges i j = true ↔ G.Adj (ρ i) (ρ j))
    (ks : List (Fin n)) (i j : Fin n) :
    ((run edges a ks).get i).get j = true ↔ Segment G (retained ρ a ks) (ρ i) (ρ j) := by
  induction ks generalizing i j with
  | nil =>
    simp only [run, Vector.get_ofFn, he]
    refine ⟨Segment.direct, fun h => ?_⟩
    cases h with
    | direct edge => exact edge
    | step _ h _ => simp [retained] at h
  | cons k ks ih =>
    simp only [run, Vector.get_ofFn, Bool.or_eq_true, Bool.and_eq_true, ih]
    symm
    apply pivot
    intro x
    obtain ⟨l, rfl⟩ := ρ.surjective x
    by_cases h : l = k <;> simp [retained, h, or_comm]

/-- At retained endpoints the table decides torso adjacency. The bit mask marks
exactly those vertices outside the embedding, independently of the endpoint choices. -/
theorem table_correct (e : A ↪ V) (ρ : Fin n ≃ V)
    (edges : Fin n → Fin n → Bool) (a : Fin n → Bool)
    (he : ∀ i j, edges i j = true ↔ G.Adj (ρ i) (ρ j))
    (ha : ∀ i, a i = true ↔ ρ i ∉ Set.range e) (u v : A) :
    ((table edges a).get (ρ.symm (e u))).get (ρ.symm (e v)) = true ↔ (torso G e).Adj u v := by
  have omitted (x : V) : x ∉ Set.range (retained ρ a (List.finRange n)) ↔ x ∉ Set.range e := by
    simp [retained, ha]
  simp only [table, Vector.get_ofFn, Bool.and_eq_true, decide_eq_true_eq, run_correct ρ edges a he,
    Equiv.apply_symm_apply, ne_eq, Equiv.symm_apply_eq, Function.Embedding.apply_eq_iff_eq, torso]
  exact and_congr_right fun _ => ⟨enlarge fun x => (omitted x).mp, enlarge fun x => (omitted x).mpr⟩

end Cslib.Complexity.OCT.Closure
