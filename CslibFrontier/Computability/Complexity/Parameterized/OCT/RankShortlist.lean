/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.EssentialBypass
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Complexity.Parameterized.OCT.MatrixTime
import CslibFrontier.Foundations.Data.BitString.Support
import CslibFrontier.Tactic.PolyTime

/-!
# Computing the OCT shortlist by rank loss

Build two integer matrices from the adjacency table, one for each orientation.
In the threefold product of their coordinate spaces, remove one vertex block at
a time. Retain a vertex if the rational rank drops by more than half the size
of its block. The dimensions and exponents are polynomial in the order of the
graph. The entries themselves are computed in signed binary.

This implements the shortlist and hence the bypass loop. Showing that the
shortlist contains every forced nonterminal and bounding its cardinality are
separate mathematical questions.

## Main definitions

* `Cslib.Complexity.OCT.Preprocess.RankLoss.matrix` gives the four groups of rows.
* `Cslib.Complexity.OCT.Preprocess.RankLoss.shortlist` tests the change in rank.

## Main results

* `Cslib.Complexity.OCT.Preprocess.RankLoss.polyTime_shortlist` computes the mask
  on a deterministic multitape machine.

## References

Adapted from SiliconRaven's [folded entries][fold], [block matrix][block] and
[choice of scale and coordinates][cubic].

[fold]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/FoldMatrix.lean
[block]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/PrivateMatrix.lean
[cubic]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/CubicMatrix.lean
-/

public section

namespace Cslib.Complexity.OCT.Preprocess.RankLoss

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.BitString Finset

/-- The number of coordinates per original, copy or terminal. -/
@[expose] def scale (n : ℕ) := 16 * (n + 1) * ((n + n) * (2 * (n + n + n)) + 1)

/-- Evaluate the monomial of degree `a` times the factor vanishing on the
column interval `v`, at sample `h` of row interval `u`. -/
@[expose] def sample (N t u h v a : ℕ) : ℤ :=
  let w := N * (t + N) + 1
  let j := N * w + u * (t + 2 * N) + h
  (2 : ℤ) ^ (j * a) * ∏ i ∈ range w, ((2 : ℤ) ^ j - 2 ^ (v * w + i))

variable {n t : ℕ}

/-- Each original vertex and its sink-only copy have the same incoming edges.
A separate terminal can enter just the two rows of its vertex. The last rows
annihilate the coordinates of all inactive terminals. -/
@[expose] def relations (t : ℕ) (E : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    Matrix (((Fin n ⊕ Fin n) × Fin (t + 2 * (n + n + n))) ⊕ (Fin n × Fin t))
      (((Fin n ⊕ Fin n) ⊕ Fin n) × Fin t) ℤ
  | .inl (u, h), (v, a) =>
    let b := Sum.elim id id u
    let ok := v == .inl u || match v with
      | .inl (.inl i) => E i b
      | .inl (.inr _) => false
      | .inr p => p == b
    let col := Weights.sumEnum finSumFinEquiv.symm (Equiv.refl (Fin n))
    if ok then sample (n + n + n) t (finSumFinEquiv u) h (col.symm v) a else 0
  | .inr (p, h), (v, a) => if p ∉ S ∧ v = .inr p ∧ a = h then 1 else 0

/-- Three groups of relations, respectively forward, backward and forward
in the three factors, followed by one block of coordinate vectors per vertex.
A block uses two copy coordinates and one original. Omitted blocks are zeroed. -/
@[expose] def matrix (t : ℕ) (E : Fin n → Fin n → Bool) (S T K : Finset (Fin n)) :=
  let F := relations t E S
  let G := relations t (flip E) T
  let I := ((Fin n ⊕ Fin n) × Fin (t + 2 * (n + n + n))) ⊕ (Fin n × Fin t)
  let J := ((Fin n ⊕ Fin n) ⊕ Fin n) × Fin t
  let A := I × J × J
  let B := Fin n × Fin t × Fin t × Fin t
  (show Matrix (A ⊕ A ⊕ A ⊕ B) (J × J × J) ℤ from fun r col =>
    let (x, y, z) := col
    match r with
    | .inl (i, u, v) => if y = u ∧ z = v then F i x else 0
    | .inr (.inl (i, u, v)) => if x = u ∧ z = v then G i y else 0
    | .inr (.inr (.inl (i, u, v))) => if x = u ∧ y = v then F i z else 0
    | .inr (.inr (.inr (v, a, b, c))) =>
      if v ∈ K ∧ x = (.inl (.inr v), a) ∧ y = (.inl (.inr v), b) ∧
        z = (.inl (.inl v), c) then 1 else 0)

/-- Retain exactly those vertices whose individual removal costs strictly
more than half a block in rational rank. -/
@[expose] noncomputable def shortlist : Procedure := fun n E S T =>
  let rank := fun K => ((matrix (scale n) (fun i j => (E.get i).get j) S T K).map
    (Int.cast : ℤ → ℚ)).rank
  univ.filter fun v => (scale n) ^ 3 < 2 * (rank univ - rank (univ.erase v))

@[local fun_prop] private theorem sample_poly {α : Type} {enc : α ↪ List Bool}
    {N t u h v a : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => sample (N x) (t x) (u x) (h x) (v x) (a x)) enc encIntBin := by
  let w := fun x => N x * (t x + N x) + 1
  let j := fun x => N x * w x + u x * (t x + 2 * N x) + h x
  have hw : ComputableInPolyTime w enc encUnary := by polytime [w]
  have hj : ComputableInPolyTime j enc encUnary := by polytime [j]
  exact intBin_mul' (intBin_pow' (const 2) (unary_mul' hj ha))
    (intBin_prod_range (f := fun p => 2 ^ j p.1 - 2 ^ (v p.1 * w p.1 + p.2)) (by polytime) hw)

-- Row-major indexing within products. For sums, concatenate the blocks.
private def readRelation (n t : ℕ) (edge mask : List Bool) (rev : Bool) (r c : ℕ) : ℤ :=
  let h := t + 2 * (n + n + n)
  let i := r / h
  let j := c / t
  let b := if i < n then i else i - n
  let idx := if rev then b * n + j else j * n + b
  let ok := i == j || (decide (j < n) && edge.getD idx false) || (j == n + n + b)
  let p := r - (n + n) * h
  if r < (n + n) * h then
    if ok then sample (n + n + n) t i (r % h) j (c % t) else 0
  else
    if !mask.getD (p / t) false && j == n + n + p / t && c % t == p % t then 1 else 0

@[local fun_prop] private theorem readRelation_poly {α : Type} {enc : α ↪ List Bool}
    {n t r c : α → ℕ} {edge mask : α → List Bool} {rev : α → Bool}
    (hn : ComputableInPolyTime n enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (he : ComputableInPolyTime edge enc encBits) (hs : ComputableInPolyTime mask enc encBits)
    (hb : ComputableInPolyTime rev enc encBool)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => readRelation (n x) (t x) (edge x) (mask x) (rev x) (r x) (c x))
      enc encIntBin := by
  polytime [readRelation]

private def rowEnum (n t : ℕ) :=
  Weights.sumEnum
    (finProdFinEquiv.symm.trans (finSumFinEquiv.symm.prodCongr
      (Equiv.refl (Fin (t + 2 * (n + n + n))))) :
      Fin ((n + n) * (t + 2 * (n + n + n))) ≃ _)
    (finProdFinEquiv.symm : Fin (n * t) ≃ Fin n × Fin t)

private def colEnum (n t : ℕ) :
    Fin ((n + n + n) * t) ≃ ((Fin n ⊕ Fin n) ⊕ Fin n) × Fin t :=
  finProdFinEquiv.symm.trans ((Weights.sumEnum finSumFinEquiv.symm (.refl _)).prodCongr (.refl _))

private theorem readRelation_eq (E : Fin n → Fin n → Bool) (S : Finset (Fin n))
    (rev : Bool) (i j) :
    readRelation n t (adjacencyMatrix E) (indicatorList S) rev
      ((rowEnum n t).symm i) ((colEnum n t).symm j) =
    relations t (if rev then flip E else E) S i j := by
  rcases j with ⟨v, a⟩
  rcases i with ⟨u, h⟩ | ⟨p, h⟩
  all_goals
    simp only [readRelation, rowEnum, colEnum, Weights.sumEnum, Equiv.symm_trans,
      Equiv.trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.prodCongr_symm,
      Equiv.sumCongr_apply, Equiv.prodCongr_apply, Sum.map_inl, Sum.map_inr, Prod.map_apply,
      Equiv.refl_symm, Equiv.refl_apply, finSumFinEquiv_apply_left, Fin.val_castAdd,
      finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.isLt, ite_true,
      ite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
    simp only [finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt a.isLt),
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h.isLt), Nat.div_eq_of_lt a.isLt,
      Nat.div_eq_of_lt h.isLt, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt h.isLt, Nat.zero_add]
  · rcases u with u | u <;> rcases v with (v | v) | v <;> cases rev <;>
      simp [relations, Weights.sumEnum, u.isLt, v.isLt, flip, -List.getD_eq_getElem?_getD,
        getD_adjacencyMatrix, Fin.ext_iff, show ¬n + n + v.val < n by omega] <;> grind
  · rw [getD_indicatorList]
    rcases v with (v | v) | v <;>
      simp [relations, Fin.ext_iff, and_assoc] <;> omega

-- One arc from 0 to 1 contributes to the original destination row only
-- in the forward orientation. A terminal gets a unit row only when inactive.
private example :
    let e := [false, true, false, false]
    readRelation 2 1 e [] false 13 0 = sample 6 1 1 0 0 0 ∧
    readRelation 2 1 e [] true 13 0 = 0 ∧
    readRelation 2 1 e [false, false] false 52 4 = 1 ∧
    readRelation 2 1 e [true, false] false 52 4 = 0 := by
  simp [readRelation]

private def groupSize (n t : ℕ) :=
  let m := (n + n + n) * t
  ((n + n) * (t + 2 * (n + n + n)) + n * t) * (m * m)

private def readCell (n t : ℕ) (q : CutInput) (skip r c : ℕ) : ℤ :=
  let m := (n + n + n) * t
  let b := groupSize n t
  let x := c / (m * m)
  let y := c % (m * m) / m
  let z := c % (m * m) % m
  if r < b then
    if y == r % (m * m) / m && z == r % (m * m) % m then
      readRelation n t q.matrix q.sources false (r / (m * m)) x
    else 0
  else
    let r := r - b
    if r < b then
      if x == r % (m * m) / m && z == r % (m * m) % m then
        readRelation n t q.matrix q.sinks true (r / (m * m)) y
      else 0
    else
      let r := r - b
      if r < b then
        if x == r % (m * m) / m && y == r % (m * m) % m then
          readRelation n t q.matrix q.sources false (r / (m * m)) z
        else 0
      else
        let r := r - b
        let v := r / (t * (t * t))
        let rest := r % (t * (t * t))
        if v != skip && x == rest / (t * t) + t * (n + v) &&
            y == rest % (t * t) / t + t * (n + v) && z == rest % (t * t) % t + t * v then 1
        else 0

private def numRows (n t : ℕ) :=
  let b := groupSize n t
  b + (b + (b + n * (t * (t * t))))

private def numCols (n t : ℕ) :=
  let m := (n + n + n) * t
  m * (m * m)

private def table (n t : ℕ) (q : CutInput) (skip : ℕ) :
    Matrix (Fin (numRows n t)) (Fin (numCols n t)) ℤ :=
  fun i j => readCell n t q skip i j

private noncomputable def testRank (q : CutInput) (skip : ℕ) : ℕ :=
  let n := q.sources.length
  ((table n (scale n) q skip).map (Int.cast : ℤ → ℚ)).rank

private theorem rank_poly :
    ComputableInPolyTime (fun p : CutInput × ℕ => testRank p.1 p.2)
      (encProd encCutInput encUnary) encUnary := by
  let order := fun p : CutInput × ℕ => p.1.sources.length
  have ho : ComputableInPolyTime order (encProd encCutInput encUnary) encUnary := by
    polytime [order]
  have hs : ComputableInPolyTime (fun p => scale (order p))
      (encProd encCutInput encUnary) encUnary := by polytime [scale]
  refine computableInPolyTime_matrixRank
    (fun p => table (order p) (scale (order p)) p.1 p.2) (fun _ => .refl _) (fun _ => .refl _)
    ?_ ?_ (cell := fun p => readCell (order p) (scale (order p)) p.1 p.2) ?_ (fun _ _ _ => rfl)
  · polytime [numRows, groupSize]
  · polytime [numCols]
  · polytime [readCell, groupSize]

private def columns (n t : ℕ) :=
  let j := colEnum n t
  finProdFinEquiv.symm.trans (j.prodCongr (finProdFinEquiv.symm.trans (j.prodCongr j)))

private def rows (n t : ℕ) :=
  let j := colEnum n t
  let a := finProdFinEquiv.symm.trans
    ((rowEnum n t).prodCongr (finProdFinEquiv.symm.trans (j.prodCongr j)))
  let b := finProdFinEquiv.symm.trans ((Equiv.refl (Fin n)).prodCongr
    (finProdFinEquiv.symm.trans ((Equiv.refl (Fin t)).prodCongr
      (finProdFinEquiv.symm : Fin (t * t) ≃ Fin t × Fin t))))
  Weights.sumEnum a (Weights.sumEnum a (Weights.sumEnum a b))

private theorem cell_eq (E : Fin n → Fin n → Bool) (S T : Finset (Fin n)) (skip : ℕ) (i j) :
    readCell n t ⟨adjacencyMatrix E, indicatorList S, indicatorList T⟩ skip
      ((rows n t).symm i) ((columns n t).symm j) =
    matrix t E S T (univ.filter fun v => v.val ≠ skip) i j := by
  have div {m l : ℕ} (p : Fin (m * l)) : p.divNat = (finProdFinEquiv.symm p).1 := rfl
  have modEq {m l : ℕ} (p : Fin (m * l)) : p.modNat = (finProdFinEquiv.symm p).2 := rfl
  rcases j with ⟨x, y, z⟩
  rcases i with ⟨i, u, v⟩ | ⟨i, u, v⟩ | ⟨i, u, v⟩ | ⟨v, a, b, c⟩
  all_goals
    simp only [readCell, rows, columns, Weights.sumEnum, Equiv.symm_trans,
      Equiv.trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.prodCongr_symm,
      Equiv.sumCongr_apply, Equiv.prodCongr_apply, Sum.map_inl, Sum.map_inr, Prod.map_apply,
      Equiv.refl_symm, Equiv.refl_apply, finSumFinEquiv_apply_left, Fin.val_castAdd,
      finSumFinEquiv_apply_right, Fin.val_natAdd, groupSize, Fin.isLt,
      ite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
      ← Fin.coe_divNat, ← Fin.coe_modNat, ite_true]
    simp only [div, modEq, Equiv.symm_apply_apply, readRelation_eq,
      Bool.and_eq_true, beq_iff_eq, Fin.val_inj, Equiv.apply_eq_iff_eq, matrix,
      Bool.false_eq_true, ite_false, ite_true]
  have clone (k : Fin t) :
      k.val + t * (n + v.val) = ((colEnum n t).symm (.inl (.inr v), k)).val := by
    simp [colEnum, Weights.sumEnum, add_comm]
  have original :
      c.val + t * v.val = ((colEnum n t).symm (.inl (.inl v), c)).val := rfl
  rw [clone a, clone b, original]
  simp [and_assoc, Fin.val_inj]

private theorem rank_eq (E : Fin n → Fin n → Bool) (S T : Finset (Fin n)) (skip : ℕ) :
    testRank ⟨adjacencyMatrix E, indicatorList S, indicatorList T⟩ skip =
      ((matrix (scale n) E S T (univ.filter fun v => v.val ≠ skip)).map
        (Int.cast : ℤ → ℚ)).rank := by
  unfold testRank
  dsimp only
  rw [length_indicatorList]
  refine (Matrix.rank_submatrix _ (rows n (scale n)).symm
    (columns n (scale n)).symm).symm.trans ?_
  congr 1
  ext i j
  exact congrArg (Int.cast : ℤ → ℚ) (cell_eq E S T skip i j)

/-- Compute the exact rank-loss mask from the row-major table and the two
terminal masks. The full rank uses the out-of-range index `n` so that no
vertex block is omitted, including when the order is zero. -/
theorem polyTime_shortlist : PolyTime shortlist := by
  let bit (q : CutInput) (v : ℕ) := decide (scale q.sources.length ^ 3 <
    2 * (testRank q q.sources.length - testRank q v))
  have size : ComputableInPolyTime (fun q : CutInput => q.sources.length)
      encCutInput encUnary := by polytime
  have sc : ComputableInPolyTime (fun q : CutInput => scale q.sources.length)
      encCutInput encUnary := by polytime [scale]
  have full := rank_poly.comp' ((id' (encIn := encCutInput)).prod size)
  have test := unary_lt' ((unary_pow 3).comp' (sc.comp' (fst encCutInput encUnary)))
    (unary_mul' (const 2) (unary_sub' (full.comp' (fst encCutInput encUnary)) rank_poly))
  have mask := (bits_encList_polyTime encBool).2.comp' (mapWithInput
    (f := bit) (ComputableInPolyTime.range.comp' size) test)
  refine ⟨_, mask, ?_⟩
  intro n E S T
  change (List.range (indicatorList S).length).map
    (bit ⟨adjacencyMatrix (fun i j => (E.get i).get j), indicatorList S, indicatorList T⟩) = _
  rw [length_indicatorList, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  apply List.map_congr_left
  intro v _
  have all : (univ.filter fun i : Fin n => i.val ≠ n) = univ := by
    ext i
    simp [i.isLt.ne]
  have omitV : (univ.filter fun i : Fin n => i.val ≠ v.val) = univ.erase v := by
    ext i
    simp [Fin.val_inj]
  simp only [Function.comp_apply, bit, length_indicatorList, rank_eq, all, omitV, shortlist,
    mem_filter, mem_univ, true_and]

-- A concrete uniform client of the bypass implementation, with no input promise.
private example : PolyTime (bypassCover shortlist) := polyTime_shortlist.bypassCover

end Cslib.Complexity.OCT.Preprocess.RankLoss
