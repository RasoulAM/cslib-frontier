/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Weights
public import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Computability.Complexity.Parameterized.OCT.TransferTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Materializing the two tables of OCT minors

The table carries a pair of signed coefficient lists at every retained vertex and
port. The first list uses the copy row of the doubled pattern. The second uses
the original row of the reverse pattern. Both keep the determinant padding.

## Main results

* `Cslib.Complexity.OCT.Weights.minorTable_eq` identifies the table with the ordered
  entries of the two typed matrices.
* `Cslib.Complexity.OCT.Weights.computableInPolyTime_minorTable` constructs the entire
  table from unary dimensions and signed label access.
-/

public section

namespace Cslib.Complexity.OCT.Weights

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Transfer

/-- Row-major lists with delimited rows and entries. Each entry pairs the delimited
copy list with the original list, both storing delimited signed binary coefficients. -/
abbrev encMinorTable := encList (encList (encProd (encList encIntBin) (encList encIntBin)))

/-- Tabulate the two minors for each interior and each of the two ports per boundary
vertex. Port numbers start after the full row block in each pattern. -/
def minorTable (n w : ℕ) (label : Bool → ℕ → ℕ → ℤ) : List (List (List ℤ × List ℤ)) :=
  (RowTable.tabulate n (w * 2) fun i j =>
    (indexedNumerator (n + n) false (label false) (n + i) (n + n + j),
      indexedNumerator n true (label true) i (n + j))).rows

private theorem read_minor {U P : Type*} [DecidableEq U] {n m : ℕ}
    (r : Fin n ≃ U) (s : Fin m ≃ P) (rev : Bool) (M : Transfer.Input U P)
    {label : ℕ → ℕ → ℤ} (hl : ∀ u v, label (r.symm u) ((sumEnum r s).symm v) = M u v)
    (u : U) (p : P) :
    indexedNumerator n rev label (r.symm u) (n + (s.symm p).val) =
      denseNumerator r rev M u p := by
  have hu (a b : Fin n) : label a b = M (r a) (.inl (r b)) := by
    simpa [sumEnum] using hl (r a) (.inl (r b))
  have hp (a : Fin n) : label a (n + (s.symm p).val) = M (r a) (.inr p) := by
    simpa [sumEnum] using hl (r a) (.inr p)
  simpa using indexedNumerator_eq r rev M (r.symm u) p hu hp

/-- Agreement with the two label matrices implies equality of the ordered tables,
including all coefficients after the last nonzero term of each minor. -/
theorem minorTable_eq {W U : Type*} [Fintype W] [Fintype U] [DecidableEq U]
    (A : Input W U) (E : Digraph (PortVertex W U)) [DecidableRel E.Adj]
    (label : Bool → ℕ → ℕ → ℤ)
    (hf : let r := sumEnum A.interior A.interior
          ∀ u v, label false (r.symm u) ((sumEnum r (portEnum A.base)).symm v) =
            A.forwardLabels E u v)
    (hr : ∀ u v, label true (A.interior.symm u)
      ((sumEnum A.interior (portEnum A.base)).symm v) = A.reverseLabels E u v) :
    minorTable (Fintype.card U) (Fintype.card W) label =
      List.ofFn fun i => List.ofFn fun j =>
        let u := A.interior i
        let p := portEnum A.base j
        ((A.rows E).copies u p, (A.rows E).originals u p) := by
  simp only [minorTable, RowTable.tabulate, List.map_range_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  let r := sumEnum A.interior A.interior
  let u := A.interior i
  let p := portEnum A.base j
  obtain ⟨hx, hy, lx, ly, _⟩ := A.rows_spec E u p
  have fi : (r.symm (.inr u)).val = Fintype.card U + i.val := by
    simp [r, sumEnum, u, Nat.add_comm]
  have ri : A.interior.symm u = i := A.interior.symm_apply_apply _
  have pj : (portEnum A.base).symm p = j := Equiv.symm_apply_apply _ _
  rw [← fi, ← pj, read_minor r _ _ _ hf, ← ri, read_minor A.interior _ _ _ hr,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Prod.ext
  all_goals dsimp only [Prod.fst, Prod.snd]
  · apply Polynomial.ofCoeffList_injective_of_length_eq
    · rw [denseNumerator_length, lx, two_mul]
    exact (denseNumerator_rep ..).trans hx.symm
  · apply Polynomial.ofCoeffList_injective_of_length_eq
    · rw [denseNumerator_length, ly]
    exact (denseNumerator_rep ..).trans hy.symm

/-- Produce all pairs of padded minors in polynomial time, uniformly in both
dimensions. The label reader gets the input and two unary coordinates. -/
theorem computableInPolyTime_minorTable {α : Type} {enc : α ↪ List Bool}
    {n w : α → ℕ} {label : α → Bool → ℕ → ℕ → ℤ}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hl : ∀ rev, ComputableInPolyTime
      (fun p : TableIndex α => label p.ctx rev p.row p.col) (encTableIndex enc) encIntBin) :
    ComputableInPolyTime (fun x => minorTable (n x) (w x) (label x)) enc encMinorTable := by
  have read (rev : Bool) : ComputableInPolyTime (fun q : TableIndex ((α × ℕ) × ℕ) =>
      label q.ctx.1.1 rev q.row q.col) (encTableIndex (encProd (encProd enc encUnary) encUnary))
      encIntBin :=
    (hl rev).comp' (g := fun q : TableIndex ((α × ℕ) × ℕ) =>
      ⟨q.ctx.1.1, q.row, q.col⟩) (by polytime)
  unfold minorTable RowTable.tabulate
  apply mapWithInput (unary_range' hn)
  apply mapWithInput (by polytime)
  apply ComputableInPolyTime.prod
  · exact computableInPolyTime_indexedNumerator (by polytime) (const false) (read false)
      (by polytime) (by polytime)
  · exact computableInPolyTime_indexedNumerator (by polytime) (const true) (read true)
      (by polytime) (by polytime)

end Cslib.Complexity.OCT.Weights
