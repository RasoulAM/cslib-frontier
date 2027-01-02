/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses
public import CslibFrontier.Computability.Complexity.Problems.MaxCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Weighted local Max-Cut

Find a cut of a binary-encoded weighted edge list whose crossing weight cannot be increased by
flipping one vertex. Either side may be empty, as in the proof of Theorem 3.1 of
[Roughgarden2013CS364A], Lecture 19, rather than the nonempty-side convention of §2.1.
Vertices not named in the edge list cannot affect the score. As in `MaxCut.cutWeight`,
parallel edges contribute separately and loops never cross.

The direct membership proof follows the algorithm of §2.2: score the cut and check every
single-vertex move, returning an improving neighbor if one exists. We minimize total edge weight
minus crossing weight. The first occurrence of each vertex in `MaxCut.endpoints` supplies its
bit position, so neither the cut width nor the scan ranges over the magnitudes of vertex labels.

## Main definitions

* `Cslib.Complexity.MaxCut.cutSide`: decode a bit string into a side assignment.
* `Cslib.Complexity.MaxCut.LocalMaxCut`: the single-flip search relation.

## Main results

* `Cslib.Complexity.MaxCut.exists_cutSide`: every cut has a representation on the endpoints.
* `Cslib.Complexity.MaxCut.localMaxCut_mem_PLS`: the relation is in `PLS`.

## References

* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, Lecture 19][Roughgarden2013CS364A]
-/

public section

namespace Cslib.Complexity.MaxCut

open Turing.MultiTapeTM ComputableInPolyTime

/-- The framed list encoding of weighted edges, with binary endpoints and weights. -/
abbrev encWeightedEdges : List WeightedEdge ↪ List Bool := encList encWeightedEdge

/-- The side of a vertex is the bit at its first occurrence among the endpoints.
Later occurrences do not read separate bits. Missing positions default to `false`. -/
@[expose] def cutSide (E : List WeightedEdge) (u : List Bool) (v : ℕ) : Bool :=
  u.getD ((endpoints E).idxOf v) false

/-- Local Max-Cut asks for a bit string with one position per endpoint occurrence that
encodes a cut admitting no improving single-vertex flip. -/
@[expose] def LocalMaxCut (E : List WeightedEdge) (u : List Bool) : Prop :=
  u.length = (endpoints E).length ∧
    ∀ v ∈ endpoints E,
      cutWeight E (Function.update (cutSide E u) v (!(cutSide E u v))) ≤ cutWeight E (cutSide E u)

/-- Reading a cut represented by mapping the endpoints returns the assigned side. -/
theorem cutSide_map_endpoints (E : List WeightedEdge) (side : ℕ → Bool)
    {v : ℕ} (hv : v ∈ endpoints E) :
    cutSide E ((endpoints E).map side) v = side v := by
  simp only [cutSide, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hv,
    Option.map_some, Option.getD_some]

/-- Every assignment of sides can be represented on the endpoints, with no nonemptiness
condition on either side. -/
theorem exists_cutSide (E : List WeightedEdge) (side : ℕ → Bool) :
    ∃ u : List Bool, u.length = (endpoints E).length ∧
      ∀ v ∈ endpoints E, cutSide E u v = side v :=
  ⟨(endpoints E).map side, List.length_map _, fun _ => cutSide_map_endpoints E side⟩

private def flip (E : List WeightedEdge) (u : List Bool) (v : ℕ) : List Bool :=
  (endpoints E).map fun w => if w = v then !(cutSide E u w) else cutSide E u w

private def cost (E : List WeightedEdge) (u : List Bool) : ℕ :=
  (E.map WeightedEdge.weight).sum - cutWeight E (cutSide E u)

private def improving (E : List WeightedEdge) (u : List Bool) (v : ℕ) : Bool :=
  decide (cost E (flip E u v) < cost E u)

private def neighbor (E : List WeightedEdge) (u : List Bool) : List Bool :=
  ((endpoints E).find? (improving E u)).elim u (flip E u)

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool} {E : γ → List WeightedEdge}
  {u : γ → List Bool} {v : γ → ℕ}

/-- Listing the endpoints of an encoded weighted edge list takes polynomial time. -/
@[fun_prop]
theorem endpoints_polyTime (hE : ComputableInPolyTime E enc encWeightedEdges) :
    ComputableInPolyTime (fun x => endpoints (E x)) enc (encList encNat) := by
  unfold endpoints
  fun_prop

@[fun_prop]
private theorem cutSide_polyTime (hE : ComputableInPolyTime E enc encWeightedEdges)
    (hu : ComputableInPolyTime u enc encBits) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => cutSide (E x) (u x) (v x)) enc encBool := by
  unfold cutSide
  exact bitsGetDWithInput hu (idxOfWithInput_beq (endpoints_polyTime hE) hv) false

@[fun_prop]
private theorem flip_polyTime (hE : ComputableInPolyTime E enc encWeightedEdges)
    (hu : ComputableInPolyTime u enc encBits) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => flip (E x) (u x) (v x)) enc encBits := by
  unfold flip
  fun_prop

@[fun_prop]
private theorem cost_polyTime (hE : ComputableInPolyTime E enc encWeightedEdges)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun x => cost (E x) (u x)) enc encNat := by
  unfold cost cutWeight crosses
  fun_prop

@[fun_prop]
private theorem improving_polyTime (hE : ComputableInPolyTime E enc encWeightedEdges)
    (hu : ComputableInPolyTime u enc encBits) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => improving (E x) (u x) (v x)) enc encBool := by
  unfold improving
  fun_prop

end PolyTime

private theorem cutWeight_le_total (E : List WeightedEdge) (side : ℕ → Bool) :
    cutWeight E side ≤ (E.map WeightedEdge.weight).sum :=
  (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _

private theorem cost_flip_lt_iff (E : List WeightedEdge) (u : List Bool)
    (v : ℕ) : cost E (flip E u v) < cost E u ↔
      cutWeight E (cutSide E u) <
        cutWeight E (Function.update (cutSide E u) v (!(cutSide E u v))) := by
  have hcut : cutWeight E (cutSide E (flip E u v)) =
      cutWeight E (Function.update (cutSide E u) v (!(cutSide E u v))) := by
    apply cutWeight_congr
    intro w hw
    rw [flip, cutSide_map_endpoints E _ hw]
    by_cases h : w = v <;> simp [h]
  have h₁ := cutWeight_le_total E (cutSide E u)
  have h₂ := cutWeight_le_total E (cutSide E (flip E u v))
  unfold cost
  omega

private theorem localOptRel_eq_localMaxCut :
    localOptRel (fun E => (endpoints E).length) (Function.uncurry neighbor)
      (Function.uncurry cost) = LocalMaxCut := by
  funext E u
  apply propext
  simp only [localOptRel, Function.uncurry, LocalMaxCut, and_congr_right_iff]
  intro _
  unfold neighbor
  cases h : (endpoints E).find? (improving E u) with
  | none =>
    simp only [Option.elim_none, le_refl, true_iff]
    intro v hv
    simpa only [improving, decide_eq_true_eq, cost_flip_lt_iff, not_lt]
      using List.find?_eq_none.mp h v hv
  | some v =>
    simp only [Option.elim_some]
    have hlt : cost E (flip E u v) < cost E u := by
      simpa only [improving, decide_eq_true_eq] using List.find?_some h
    exact ⟨fun hle => (not_le_of_gt hlt hle).elim,
      fun hall => (not_le_of_gt ((cost_flip_lt_iff E u v).1 hlt)
        (hall v (List.mem_of_find?_eq_some h))).elim⟩

/-- Finding a weighted cut with no improving single-vertex flip is in `PLS`. -/
theorem localMaxCut_mem_PLS : LocalMaxCut ∈ PLS encWeightedEdges := by
  rw [← localOptRel_eq_localMaxCut]
  apply localOptRel_mem_PLS
  · fun_prop
  · unfold Function.uncurry neighbor
    fun_prop
  · unfold Function.uncurry
    fun_prop
  · intro E u hu
    simp only [Function.uncurry, neighbor]
    cases (endpoints E).find? (improving E u) with
    | none => exact hu
    | some v => exact List.length_map _

end Cslib.Complexity.MaxCut
