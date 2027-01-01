/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Orientation.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Orientations of simple graphs

An orientation `D : Cslib.ForMathlib.SimpleGraph.GraphOrientation G` of a simple graph `G` assigns
each undirected edge of `G` a unique direction via a Boolean arc predicate `D.arc u v` and exposes
the equivalent skew-symmetric `{-1, 0, 1}` incidence sign `D.sign u v`, constructor `ofSign`,
subgraph restriction `ofLE`, vertex-cut gauge switching `flipVertices`, and finite-graph arc
finset/outdegree `arcFinset` and `arcOutdeg` (with zero `Real` dependency).

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.GraphOrientation`: orientation of a simple graph `G` with
  extensionality on `arc`.
* `Cslib.ForMathlib.SimpleGraph.GraphOrientation.sign`: skew-symmetric `{-1, 0, 1}` incidence sign.
* `Cslib.ForMathlib.SimpleGraph.GraphOrientation.ofSign`: constructor from a skew-symmetric
  `{-1, 0, 1}` incidence sign.
* `Cslib.ForMathlib.SimpleGraph.GraphOrientation.ofLE`: restriction of an orientation to a subgraph.
* `Cslib.ForMathlib.SimpleGraph.GraphOrientation.flipVertices`: vertex-cut switching across
  `(S, Sᶜ)`.
* `Cslib.ForMathlib.SimpleGraph.GraphOrientation.arcFinset`,
  `Cslib.ForMathlib.SimpleGraph.GraphOrientation.arcOutdeg`: directed arc finset and vertex
  outdegree for finite vertex types.

## Main results

* `Cslib.ForMathlib.SimpleGraph.GraphOrientation.skew`,
  `Cslib.ForMathlib.SimpleGraph.GraphOrientation.sq_eq_one`,
  `Cslib.ForMathlib.SimpleGraph.GraphOrientation.sign_eq_zero_iff`: skew-symmetric `{-1, 0, 1}`
  characterization of `sign`.
* `Cslib.ForMathlib.SimpleGraph.GraphOrientation.flipVertices_flipVertices`,
  `Cslib.ForMathlib.SimpleGraph.GraphOrientation.flipVertices_empty`: involution and identity laws
  for vertex-cut switching.

## Attribution

Factored from `GraphOrientation`, `arcFinset`, and `arcOutdeg` originally authored by
Samuel Schlesinger in `AlonTarsi.lean` (under `Cslib.Combinatorics.Choosability`, Apache-2.0) and
extended with skew-symmetric `{-1, 0, 1}` signs, subgraph restriction, and vertex-cut switching for
`CslibFrontier/Foundations/Combinatorics/SimpleGraph/PfaffianOrientation.lean`.
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib.SimpleGraph

universe u

/-- Orientation of a simple graph `G` assigning every undirected edge exactly one direction. -/
@[ext] structure GraphOrientation {V : Type u} (G : SimpleGraph V) where
  /-- Oriented adjacency predicate: `arc u v = true` means edge `{u, v}` is directed `u → v`. -/
  arc : V → V → Bool
  /-- No self-loops are oriented. -/
  arc_irrefl : ∀ v : V, arc v v = false
  /-- Each edge is oriented in at most one direction. -/
  arc_antisymm : ∀ u v : V, arc u v = true → arc v u = false
  /-- The underlying undirected graph of `arc` is `G`. -/
  adj_iff_arc : ∀ u v : V, G.Adj u v ↔ (arc u v = true ∨ arc v u = true)

namespace GraphOrientation

variable {V : Type u} {G H : SimpleGraph V} (D : GraphOrientation G)

/-- Oriented incidence sign: `1` along `u → v`, `-1` along `v → u`, and `0` off edges. -/
def sign (u v : V) : ℤ :=
  if D.arc u v then 1 else if D.arc v u then -1 else 0

/-- Defining equation for `GraphOrientation.sign`. -/
theorem sign_def (u v : V) :
    D.sign u v = if D.arc u v then 1 else if D.arc v u then -1 else 0 := by
  rw [sign]

/-- The incidence sign equals `1` iff the edge is directed `u → v`. -/
theorem sign_eq_one_iff {u v : V} : D.sign u v = 1 ↔ D.arc u v = true := by
  rw [sign]
  cases h1 : D.arc u v <;> cases h2 : D.arc v u <;> decide

/-- The incidence sign equals `-1` iff the edge is directed `v → u`. -/
theorem sign_eq_neg_one_iff {u v : V} : D.sign u v = -1 ↔ D.arc v u = true := by
  rw [sign]
  cases h1 : D.arc u v
  · cases h2 : D.arc v u <;> decide
  · simp [D.arc_antisymm u v h1]

/-- Non-edges carry incidence sign `0`. -/
theorem zero_of_not_adj {u v : V} (h : ¬G.Adj u v) : D.sign u v = 0 := by
  have hna := (D.adj_iff_arc u v).not.mp h
  push Not at hna
  rw [sign, Bool.eq_false_iff.mpr hna.1, Bool.eq_false_iff.mpr hna.2]
  rfl

/-- Reversing an ordered pair negates the incidence sign. -/
theorem skew (u v : V) : D.sign v u = -D.sign u v := by
  rw [sign, sign]
  cases h1 : D.arc u v
  · cases h2 : D.arc v u <;> rfl
  · simp [D.arc_antisymm u v h1]

/-- Adjacent vertices carry incidence sign `±1`. -/
theorem sq_eq_one {u v : V} (h : G.Adj u v) : D.sign u v * D.sign u v = 1 := by
  rcases (D.adj_iff_arc u v).mp h with h1 | h2
  · rw [D.sign_eq_one_iff.mpr h1]
    rfl
  · rw [D.sign_eq_neg_one_iff.mpr h2]
    rfl

/-- Every diagonal sign vanishes because `G` is loopless. -/
@[simp] theorem sign_self (u : V) : D.sign u u = 0 :=
  D.zero_of_not_adj (G.loopless.irrefl u)

/-- On an edge of `G`, the incidence sign is `1` or `-1`. -/
theorem sign_eq_one_or_neg_one {u v : V} (h : G.Adj u v) : D.sign u v = 1 ∨ D.sign u v = -1 := by
  rcases (D.adj_iff_arc u v).mp h with h1 | h2
  · exact Or.inl (D.sign_eq_one_iff.mpr h1)
  · exact Or.inr (D.sign_eq_neg_one_iff.mpr h2)

/-- An edge of `G` has nonzero incidence sign. -/
theorem sign_ne_zero_of_adj {u v : V} (h : G.Adj u v) : D.sign u v ≠ 0 := by
  rcases D.sign_eq_one_or_neg_one h with h1 | h1 <;> omega

/-- The incidence sign vanishes iff the pair is not an edge of `G`. -/
@[simp] theorem sign_eq_zero_iff {u v : V} : D.sign u v = 0 ↔ ¬G.Adj u v :=
  ⟨fun h0 hadj => D.sign_ne_zero_of_adj hadj h0, fun h => D.zero_of_not_adj h⟩

/-- Every edge of `G` has incidence sign of absolute value `1`. -/
@[simp] theorem natAbs_sign_of_adj {u v : V} (h : G.Adj u v) : (D.sign u v).natAbs = 1 := by
  rcases D.sign_eq_one_or_neg_one h with h1 | h1 <;> simp [h1]

/-- Construct a `GraphOrientation G` from a skew-symmetric `{-1, 0, 1}` incidence sign. -/
def ofSign (sign : V → V → ℤ)
    (zero_of_not_adj : ∀ ⦃u v : V⦄, ¬G.Adj u v → sign u v = 0)
    (skew : ∀ u v : V, sign v u = -sign u v)
    (sq_eq_one : ∀ ⦃u v : V⦄, G.Adj u v → sign u v * sign u v = 1) :
    GraphOrientation G where
  arc u v := decide (sign u v = 1)
  arc_irrefl v := by simp [zero_of_not_adj (G.loopless.irrefl v)]
  arc_antisymm u v h := by
    have h1 : sign u v = 1 := of_decide_eq_true h
    simp [skew u v, h1]
  adj_iff_arc u v := by
    simp only [decide_eq_true_eq]
    refine ⟨fun hadj => ?_, fun h => by
      by_contra hna
      have h0 := zero_of_not_adj hna
      have h0' := zero_of_not_adj (mt SimpleGraph.Adj.symm hna)
      rcases h with h1 | h1 <;> omega⟩
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (sq_eq_one hadj) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr (by
        rw [skew, h1]
        rfl)

/-- Oriented arc predicate of `GraphOrientation.ofSign`. -/
theorem ofSign_arc (sign : V → V → ℤ)
    (zero_of_not_adj : ∀ ⦃u v : V⦄, ¬G.Adj u v → sign u v = 0)
    (skew : ∀ u v : V, sign v u = -sign u v)
    (sq_eq_one : ∀ ⦃u v : V⦄, G.Adj u v → sign u v * sign u v = 1) (u v : V) :
    (ofSign sign zero_of_not_adj skew sq_eq_one).arc u v = decide (sign u v = 1) := by
  rw [ofSign]

/-- Incidence sign of `GraphOrientation.ofSign`. -/
theorem ofSign_sign (sign : V → V → ℤ)
    (zero_of_not_adj : ∀ ⦃u v : V⦄, ¬G.Adj u v → sign u v = 0)
    (skew : ∀ u v : V, sign v u = -sign u v)
    (sq_eq_one : ∀ ⦃u v : V⦄, G.Adj u v → sign u v * sign u v = 1) (u v : V) :
    (ofSign sign zero_of_not_adj skew sq_eq_one).sign u v = sign u v := by
  by_cases hadj : G.Adj u v
  · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (sq_eq_one hadj) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [GraphOrientation.sign, ofSign_arc, h1]
      rfl
    · rw [GraphOrientation.sign, ofSign_arc, ofSign_arc, skew u v, h1]
      rfl
  · rw [(ofSign sign zero_of_not_adj skew sq_eq_one).zero_of_not_adj hadj, zero_of_not_adj hadj]

open Classical in
/-- Restricting an orientation `D` of `G` to a subgraph `H ≤ G`. -/
noncomputable def ofLE (h : H ≤ G) : GraphOrientation H where
  arc u v := if H.Adj u v then D.arc u v else false
  arc_irrefl v := by simp
  arc_antisymm u v huv := by
    by_cases hadj : H.Adj u v
    · simp only [hadj, hadj.symm, ↓reduceIte] at huv ⊢
      exact D.arc_antisymm u v huv
    · simp [hadj] at huv
  adj_iff_arc u v := by
    by_cases hadj : H.Adj u v
    · simp only [hadj, hadj.symm, ↓reduceIte, true_iff]
      exact (D.adj_iff_arc u v).mp (h hadj)
    · simp [hadj, mt SimpleGraph.Adj.symm hadj]

/-- Oriented arc predicate of `GraphOrientation.ofLE`. -/
@[simp] theorem ofLE_arc (h : H ≤ G) (u v : V) [Decidable (H.Adj u v)] :
    (D.ofLE h).arc u v = if H.Adj u v then D.arc u v else false := by
  rw [ofLE]
  by_cases huv : H.Adj u v <;> simp only [huv, ↓reduceIte]

/-- Incidence sign of `GraphOrientation.ofLE`. -/
@[simp] theorem ofLE_sign (h : H ≤ G) (u v : V) [Decidable (H.Adj u v)] :
    (D.ofLE h).sign u v = if H.Adj u v then D.sign u v else 0 := by
  classical
  by_cases huv : H.Adj u v
  · simp only [sign, huv, ↓reduceIte, ofLE_arc, huv.symm]
  · simp [sign, huv, mt SimpleGraph.Adj.symm huv]

open Classical in
/-- Gauge switching (vertex-cut reversal): reverse all edges crossing `(S, Sᶜ)`. -/
noncomputable def flipVertices (S : Set V) : GraphOrientation G where
  arc u v := if (u ∈ S ↔ v ∈ S) then D.arc u v else D.arc v u
  arc_irrefl v := by simp [D.arc_irrefl]
  arc_antisymm u v huv := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp only [hu, hv, iff_self, iff_false, iff_true, not_true_eq_false, ↓reduceIte] at huv ⊢
    · exact D.arc_antisymm u v huv
    · exact D.arc_antisymm v u huv
    · exact D.arc_antisymm v u huv
    · exact D.arc_antisymm u v huv
  adj_iff_arc u v := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [hu, hv, iff_self, ↓reduceIte]
      exact D.adj_iff_arc u v
    · simp only [hu, hv, iff_false, iff_true, not_true_eq_false, ↓reduceIte, or_comm]
      exact D.adj_iff_arc u v
    · simp only [hu, hv, iff_false, iff_true, not_true_eq_false, ↓reduceIte, or_comm]
      exact D.adj_iff_arc u v
    · simp only [hu, hv, iff_self, ↓reduceIte]
      exact D.adj_iff_arc u v

/-- Oriented arc predicate of `GraphOrientation.flipVertices`. -/
@[simp] theorem flipVertices_arc (S : Set V) (u v : V) [Decidable (u ∈ S)] [Decidable (v ∈ S)] :
    (D.flipVertices S).arc u v = if (u ∈ S ↔ v ∈ S) then D.arc u v else D.arc v u := by
  rw [flipVertices]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- Incidence sign of `GraphOrientation.flipVertices`. -/
@[simp] theorem flipVertices_sign (S : Set V) (u v : V) [Decidable (u ∈ S)] [Decidable (v ∈ S)] :
    (D.flipVertices S).sign u v =
      (if u ∈ S then (-1 : ℤ) else 1) * (if v ∈ S then (-1 : ℤ) else 1) * D.sign u v := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp [sign, hu, hv]
  · simp only [sign, hu, hv, ↓reduceIte, flipVertices_arc, iff_false, not_true_eq_false,
      mul_one, neg_one_mul]
    exact D.skew u v
  · simp only [sign, hu, hv, ↓reduceIte, flipVertices_arc, iff_true, one_mul, neg_one_mul]
    exact D.skew u v
  · simp [sign, hu, hv]

/-- Vertex-cut switching at `S` is an involution. -/
@[simp] theorem flipVertices_flipVertices (S : Set V) :
    (D.flipVertices S).flipVertices S = D := by
  classical
  ext u v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- Vertex-cut switching at the empty set leaves `D` unchanged. -/
@[simp] theorem flipVertices_empty : D.flipVertices ∅ = D := by
  classical
  ext u v
  simp

/-- Directed arc finset of `D : GraphOrientation G`. -/
def arcFinset [Fintype V] : Finset (V × V) :=
  Finset.univ.filter fun e => D.arc e.fst e.snd = true

/-- Membership characterization of `GraphOrientation.arcFinset`. -/
@[simp] theorem mem_arcFinset [Fintype V] {e : V × V} :
    e ∈ D.arcFinset ↔ D.arc e.fst e.snd = true := by
  simp [arcFinset]

/-- Outdegree of `v` in `D : GraphOrientation G`. -/
def arcOutdeg [Fintype V] (v : V) : ℕ :=
  (Finset.univ.filter fun w : V => D.arc v w = true).card

/-- Defining equation for `GraphOrientation.arcOutdeg`. -/
theorem arcOutdeg_eq_card_filter [Fintype V] (v : V) :
    D.arcOutdeg v = (Finset.univ.filter fun w : V => D.arc v w = true).card := by
  rw [arcOutdeg]

end GraphOrientation

attribute [scoped grind =] GraphOrientation.sign_self GraphOrientation.sign_eq_zero_iff
  GraphOrientation.natAbs_sign_of_adj GraphOrientation.ofSign_arc GraphOrientation.ofSign_sign
  GraphOrientation.ofLE_arc GraphOrientation.ofLE_sign
  GraphOrientation.flipVertices_arc GraphOrientation.flipVertices_sign
  GraphOrientation.flipVertices_flipVertices GraphOrientation.flipVertices_empty
  GraphOrientation.mem_arcFinset

end Cslib.ForMathlib.SimpleGraph
