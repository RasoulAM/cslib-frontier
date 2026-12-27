/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Tabulate
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.DenseTransfer
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Isolation
import Batteries.Data.Vector.Lemmas

/-!
# Deterministic transfer tables for a port graph

One isolating family labels the two rectangular patterns. Both pattern matrices
are tabulated before their Cramer minors are computed. The resulting rows depend
on the graph and the chosen vertex order, independently of the active terminals.

## Main results

* `Cslib.Complexity.OCT.Weights.Input.rows_spec` certifies both lists at every position,
  with bounds on length, degree and coefficient magnitude.
* `Cslib.Complexity.OCT.Weights.Input.separates` proves the separation property
  for those same lists without an isolation hypothesis.

## References

Adapted from SiliconRaven's [OCT/Weights.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Weights.lean
-/

public section

namespace Cslib.Complexity.OCT.Weights

variable {W U V P : Type*} [Fintype W] [Fintype U] {m n L : ℕ}

/-- The two numberings used for the grid indices and both output tables. -/
structure Input (W U : Type*) [Fintype W] [Fintype U] where
  /-- Order of the retained interior vertices. -/
  interior : Fin (Fintype.card U) ≃ U
  /-- Boundary order, before pairing with Boolean labels. -/
  base : Fin (Fintype.card W) ≃ W

/-- The two transfer matrices, indexed by retained vertex and colored port. -/
structure Rows (W U : Type*) where
  /-- Rows from the copy vertices in the forward pattern. -/
  copies : Matrix U (W × Bool) (List ℤ)
  /-- Rows from the original vertices in the reverse pattern. -/
  originals : Matrix U (W × Bool) (List ℤ)

/-- The forward pattern has the most columns, two per interior and two per boundary vertex. -/
@[expose] def grid (W U : Type*) [Fintype W] [Fintype U] :=
  Fintype.card U + Fintype.card U + Fintype.card W * 2

/-- Use the initial segment of the common grid, in the order of the enumeration. -/
@[expose] def indices (e : Fin n ≃ V) (h : n ≤ L) : V ↪ Fin L :=
  e.symm.toEmbedding.trans (Fin.castLEEmb h)

/-- Embed a pattern into the deterministic square family, preserving the row and column orders. -/
@[expose] def labels (E : V → P → Prop) [DecidableRel E] (a : V ↪ Fin L) (b : P ↪ Fin L) :=
  Matching.label E (fun j i k => Isolation.weights L j (a i) (b k)) L (Isolation.bound L)

/-- Exponent of the common coefficient bound on all output minors. -/
@[expose] def bits (L : ℕ) :=
  let n := Isolation.count L
  let B := Isolation.bound L
  L * (n + Matching.exponent L n B * n + B + L)

private theorem small [Fintype V] [DecidableEq V] (E : V → V ⊕ P → Prop)
    [DecidableRel E] (a : V ↪ Fin L) (b : V ⊕ P ↪ Fin L) (r : Bool) (i : V) (p : P) :
    Minors.Small (Transfer.numerator r (labels E a b) i p) L (bits L) :=
  Transfer.numerator_bound r (labels E a b)
    (Fintype.card_le_of_embedding a |>.trans (by simp)) i p
    (fun x _ => Matching.label_bound _ _ (fun j s t => Isolation.weights_le L j (a s) (b t)) x _)

private def buffered {α : Type*} (a : Fin n ≃ V) (b : Fin m ≃ P) (f : Matrix V P α) :
    Matrix V P α :=
  let t := Vector.ofFn fun i => Vector.ofFn fun j => f (a i) (b j)
  fun i j => (t.get (a.symm i)).get (b.symm j)

private theorem buffered_eq {α : Type*} (a : Fin n ≃ V) (b : Fin m ≃ P) (f : Matrix V P α) :
    buffered a b f = f := by
  ext i j
  simp only [buffered, Vector.get_ofFn, Equiv.apply_symm_apply]

namespace Input

variable (A : Input W U) (E : Digraph (PortVertex W U)) [DecidableEq U] [DecidableRel E.Adj]

/-- Forward labels with original vertices followed by their copies. -/
@[expose] def forwardLabels : Transfer.Input (U ⊕ U) (W × Bool) :=
  let e := sumEnum A.interior A.interior
  labels (forward E) (indices e (by unfold grid; omega : _ ≤ grid W U))
    (indices (sumEnum e (portEnum A.base)) le_rfl)

/-- Reverse labels with the same port numbering and only the original rows. -/
@[expose] def reverseLabels : Transfer.Input U (W × Bool) :=
  labels (OCT.reverse E) (indices A.interior (by unfold grid; omega : _ ≤ grid W U))
    (indices (sumEnum A.interior (portEnum A.base)) (by unfold grid; omega))

/-- Materialize both label matrices and both tables of minors. Read the result
by interior vertex and port, with the copy row first and original row second. -/
def rows : Rows W U :=
  let p := portEnum A.base
  let e := sumEnum A.interior A.interior
  let F := buffered e (sumEnum e p) (A.forwardLabels E)
  let G := buffered A.interior (sumEnum A.interior p) (A.reverseLabels E)
  ⟨buffered A.interior p (fun i => Transfer.denseNumerator e false F (.inr i)),
    buffered A.interior p (Transfer.denseNumerator A.interior true G)⟩

/-- The lists for a port represent the indicated minors with their exact padded lengths.
The bound on coefficients includes both endpoints. -/
theorem rows_spec (i : U) (p : W × Bool) :
    let x := (A.rows E).copies i p
    let y := (A.rows E).originals i p
    let a := Transfer.numerator false (A.forwardLabels E) (.inr i) p
    let b := Transfer.numerator true (A.reverseLabels E) i p
    let L := grid W U
    Polynomial.ofCoeffList x = a ∧ Polynomial.ofCoeffList y = b ∧
      x.length = 2 * Fintype.card U + 1 ∧
      y.length = Fintype.card U + 1 ∧ Minors.Small a L (bits L) ∧ Minors.Small b L (bits L) := by
  simp only [rows, buffered_eq, two_mul]
  simp only [buffered, Vector.get_ofFn, Equiv.apply_symm_apply]
  exact ⟨Transfer.denseNumerator_rep .., Transfer.denseNumerator_rep ..,
    Transfer.denseNumerator_length .., Transfer.denseNumerator_length ..,
    small (forward E) _ _ false (.inr i) p, small (OCT.reverse E) _ _ true i p⟩

/-- Reading both stored tables supplies the tests for all subsets of a canonical cut. -/
theorem separates {K : Finset W} {c : W → Bool} {D : Finset U}
    (s : PortShape E) (can : Canonical E K c D) :
    Shadow.Separates atZero
      (fun i p => toRatFunc (Polynomial.ofCoeffList ((A.rows E).copies i p)))
      (fun i p => toRatFunc (Polynomial.ofCoeffList ((A.rows E).originals i p))) D := by
  have ha (i p) := (A.rows_spec E i p).1
  have hb (i p) := (A.rows_spec E i p).2.1
  simp only [ha, hb]
  apply Transfer.poly_tests (F := A.forwardLabels E) (G := A.reverseLabels E) _ _ s can
  · exact Transfer.fromWeights (Isolation.universal _) (Isolation.weights_le _) (forward E) _ _
  · exact Transfer.fromWeights (Isolation.universal _) (Isolation.weights_le _) (OCT.reverse E) _ _

end Input

end Cslib.Complexity.OCT.Weights
