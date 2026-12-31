/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.ConstraintGraph
public import CslibFrontier.Foundations.Data.LocalTest
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Local tests and their constraint graphs

Re-exports the canonical non-adaptive local test core `Cslib.PCP.LocalTest` from
`CslibFrontier/Foundations/Data/LocalTest.lean` and constructs the constraint graph of a local test
[Arora and Barak, Chapter 22][AroraBarak09] (`Cslib.PCP.LocalTest.toConstraintGraph`): a vertex for
every position, carrying a symbol, and a vertex for every random string, carrying the symbols the
test is to read on it; for every random string `r` and query `i`, an edge from the vertex of `r` to
the position `query r i` holds when the symbols claimed at `r` make the test accept and the `i`-th
of them is the symbol at the position. On a random string where the test rejects the proof read off
the positions, the claimed symbols either make the test reject or differ from the proof at some
query, so one of the edges of the random string is violated. A labelling therefore violates a
proportion of the edges at least the rejection probability of the test divided by `|Q|`
(`Cslib.PCP.LocalTest.one_sub_acceptProb_le_card_mul_unsatFrac`).

## Main definitions

* `Cslib.PCP.LocalTest.toConstraintGraph`: the constraint graph of a local test.
* `Cslib.PCP.LocalTest.proofOf`: the proof that a labelling of that graph carries at the positions.
* `Cslib.PCP.LocalTest.labellingOf`: the labelling of that graph by a proof.

## Main results

* `Cslib.PCP.LocalTest.card_filter_not_passes_le_card_unsatEdges`,
  `Cslib.PCP.LocalTest.one_sub_acceptProb_le_card_mul_unsatFrac`: soundness of the constraint
  graph, every rejecting random string accounting for a violated edge.
* `Cslib.PCP.LocalTest.satisfiable_toConstraintGraph`: completeness of the constraint graph.
* `Cslib.PCP.LocalTest.unsatFrac_labellingOf`: its exact value on the labelling carried by a proof.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* Directly imports `CslibFrontier/Foundations/Data/LocalTest.lean` (Bolton Bailey, Samuel
  Schlesinger), `CslibFrontier/Computability/PCP/ConstraintGraph.lean` (Bolton Bailey, Samuel
  Schlesinger), and `CslibFrontier/Foundations/Data/Finset/Expect.lean` (Samuel Schlesinger).
-/

@[expose] public section

namespace Cslib.PCP.LocalTest

open Finset
open scoped BigOperators

variable {P R Q Γ : Type*} (T : LocalTest P R Q Γ)

/-! ### The constraint graph of a local test -/

/-- The **constraint graph of a local test** [Arora and Barak, Chapter 22][AroraBarak09]. Its
vertices are the positions, labelled by a symbol, and the random strings, labelled by the symbols
the test is to read. For every random string `r` and query `i`, the edge `(r, i)` goes from the
vertex of `r` to the position `query r i`, and holds when the symbols claimed at `r` make the test
accept and the `i`-th of them is the symbol of the position. The alphabet `Γ × (Q → Γ)` serves both
kinds of vertices: positions use the first component and random strings the second one. -/
def toConstraintGraph : ConstraintGraph (P ⊕ R) (R × Q) (Γ × (Q → Γ)) where
  src x := .inr x.1
  dst x := .inl (T.query x.1 x.2)
  rel x a b := T.Accepts x.1 a.2 ∧ a.2 x.2 = b.1

/-- The proof carried by a labelling of the constraint graph of a test: the symbols of the
positions. -/
def proofOf (A : P ⊕ R → Γ × (Q → Γ)) (p : P) : Γ :=
  (A (.inl p)).1

variable {T}

/-- The edge `(r, i)` holds when the symbols claimed at `r` make the test accept and the `i`-th of
them is the symbol of the position read. -/
theorem satisfies_toConstraintGraph {A : P ⊕ R → Γ × (Q → Γ)} {x : R × Q} :
    T.toConstraintGraph.Satisfies A x ↔
      T.Accepts x.1 (A (.inr x.1)).2 ∧ (A (.inr x.1)).2 x.2 = proofOf A (T.query x.1 x.2) :=
  Iff.rfl

/-- A random string on which the test does not pass the proof carried by a labelling has a
violated edge. -/
theorem exists_not_satisfies_of_not_passes [Nonempty Q] {A : P ⊕ R → Γ × (Q → Γ)} {r : R}
    (h : ¬ T.Passes (proofOf A) r) : ∃ i, ¬ T.toConstraintGraph.Satisfies A (r, i) := by
  by_contra! hall
  have hacc := (satisfies_toConstraintGraph.1 (hall (Classical.arbitrary Q))).1
  rw [show (A (.inr r)).2 = fun i ↦ proofOf A (T.query r i) from funext fun i ↦ (hall i).2]
    at hacc
  exact h hacc

section Count

variable [Fintype R] [Fintype Q]

open Classical in
/-- **Soundness of the constraint graph of a test**, counting version: the random strings on which
the test does not pass the proof carried by a labelling are at most as many as the edges the
labelling violates. -/
theorem card_filter_not_passes_le_card_unsatEdges [Nonempty Q] (A : P ⊕ R → Γ × (Q → Γ)) :
    #{r | ¬ T.Passes (proofOf A) r} ≤ #(T.toConstraintGraph.unsatEdges A) := by
  classical
  choose! i hi using fun r (h : ¬ T.Passes (proofOf A) r) ↦ exists_not_satisfies_of_not_passes h
  refine card_le_card_of_injOn (fun r ↦ (r, i r)) (fun r hr ↦ ?_) fun _ _ _ _ h ↦
    congrArg Prod.fst h
  simpa using hi r (by simpa using hr)

/-- **Soundness of the constraint graph of a test**: a labelling violates a proportion of the edges
at least the rejection probability of the test on the proof it carries, divided by the number of
queries. -/
theorem one_sub_acceptProb_le_card_mul_unsatFrac [Nonempty R] [Nonempty Q]
    (A : P ⊕ R → Γ × (Q → Γ)) :
    1 - T.acceptProb (proofOf A) ≤ Fintype.card Q * T.toConstraintGraph.unsatFrac A := by
  classical
  rw [one_sub_acceptProb, ConstraintGraph.unsatFrac, Fintype.card_prod, Nat.cast_mul,
    mul_div_assoc', mul_comm (Fintype.card R : ℝ),
    mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero)]
  gcongr
  exact_mod_cast card_filter_not_passes_le_card_unsatEdges A

end Count

variable (T) in
/-- The labelling of the constraint graph of a test by a proof `π`: every position carries its
symbol, and every random string the symbols of `π` that the test reads on it. The symbol `γ` fills
the components that the constraints do not read. -/
def labellingOf (π : P → Γ) (γ : Γ) : P ⊕ R → Γ × (Q → Γ) :=
  Sum.elim (fun p ↦ (π p, fun _ ↦ γ)) fun r ↦ (γ, fun i ↦ π (T.query r i))

/-- The labelling of the constraint graph by a proof carries that proof. -/
@[simp]
theorem proofOf_labellingOf (π : P → Γ) (γ : Γ) : proofOf (T.labellingOf π γ) = π :=
  rfl

/-- The labelling by a proof satisfies the edges of the random strings on which the test passes
that proof. -/
theorem satisfies_labellingOf {π : P → Γ} {γ : Γ} {x : R × Q} (h : T.Passes π x.1) :
    T.toConstraintGraph.Satisfies (T.labellingOf π γ) x :=
  ⟨h, rfl⟩

/-- When the claimed answers are read from a proof, every edge at a random string is violated
exactly when the test rejects. The violated fraction is therefore the rejection probability. -/
theorem unsatFrac_labellingOf [Fintype R] [Fintype Q] [Nonempty R] [Nonempty Q]
    (π : P → Γ) (γ : Γ) :
    T.toConstraintGraph.unsatFrac (T.labellingOf π γ) = 1 - T.acceptProb π := by
  classical
  rw [← ConstraintGraph.expect_mem_unsatEdges, Fintype.expect_prod_type, acceptProb]
  simp only [ConstraintGraph.mem_unsatEdges, ConstraintGraph.Satisfies, toConstraintGraph,
    labellingOf, Sum.elim_inl, Sum.elim_inr, and_true, Fintype.expect_const]
  conv_rhs =>
    arg 1
    rw [← Fintype.expect_const (ι := R) (1 : ℝ)]
  rw [← expect_sub_distrib]
  exact expect_congr rfl fun r _ ↦ by
    change (if ¬ T.Passes π r then (1 : ℝ) else 0) = 1 - if T.Passes π r then 1 else 0
    split_ifs <;> norm_num

/-- **Completeness of the constraint graph of a test**: if the test passes the proof `π` on every
random string, the labelling by `π` satisfies the constraint graph. -/
theorem satisfiable_toConstraintGraph [Nonempty Γ] {π : P → Γ} (h : ∀ r, T.Passes π r) :
    T.toConstraintGraph.Satisfiable :=
  ⟨T.labellingOf π (Classical.arbitrary Γ), fun x ↦ satisfies_labellingOf (h x.1)⟩

end Cslib.PCP.LocalTest
