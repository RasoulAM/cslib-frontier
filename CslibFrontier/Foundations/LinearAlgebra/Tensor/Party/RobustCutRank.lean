/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixRank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Foundations.LinearAlgebra.Matrix.RobustCutRank

/-!
# Rank of the flattening of a product of shared indices under two errors

A *product of shared indices* `Y = ⊗_l D_{J l}(d l)` (`Cslib.PartyTensor.sharedIndices`) has, for
each index `l`, a value in `Fin (d l)` and a set `J l` of legs, the leg `j` held by the party
`π l j`. An entry of `Y` is `1` if the legs of each index all carry the same value, and `0`
otherwise. A cut `c : I → Fin 2` sorts the parties into two sides; the flattening of a tensor `t`
across `c` is the matrix `(push c t).toMatrix`. An index is *crossing* if it has legs on both
sides, and *internal* to a side if all its legs, at least one, lie on that side. Let `r` be the
product of the sizes of the crossing indices.

After deleting zero rows and columns, the flattening of `Y` consists of disjoint `r × r` identity
blocks, one for each choice of values of the internal indices: a row and a column give a nonzero
entry exactly when they agree on the internal indices of their sides and on the crossing values
[OpenAI2026ArithmeticTensorGeometry, §2]. These blocks carry the whole Frobenius norm. Hence the
matrix theorem `Cslib.ForMathlib.Matrix.rank_bound_of_identity_blocks` applies: if
`Y = 2 ^ (-b) z + 2 ^ q g + e` with integer arrays `z`, `g` and `‖e‖ ≤ ε ‖Y‖`, `0 ≤ ε < 1`,
then the rank `R` of the flattening of `z` satisfies
`(1 - ε ^ 2) r (q - log₂ (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) R`
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1].

The source takes `r` to be the rank of the flattening of `Y` and states that it is the product of
the crossing sizes. Here `r` is that product. The second theorem, with `z = Y` and `g = 0`,
shows that the flattening of `Y` has rank at least `r`. Equality, and the theorem with `r` the
rank, are `Cslib.PartyTensor.rank_toMatrix_push_sharedIndices` and
`Cslib.PartyTensor.rank_bound_sharedIndices_flattening`. The source fixes a cut with two nonempty
sides, while `c` here is arbitrary: with an empty side no index crosses and `r = 1`.

## Main definitions

* `Cslib.PartyTensor.sharedIndices`: the product of shared indices `⊗_l D_{J l}(d l)`.

## Main results

* `Cslib.PartyTensor.rank_bound_sharedIndices`: rank under a norm error and a divisible error.
* `Cslib.PartyTensor.le_rank_sharedIndices`: with no denominators and no norm error, and
  `q ≥ 1`, the flattening of `z` has rank at least `r`, however large `g` is.

## References

* [OpenAI2026ArithmeticTensorGeometry], §2 and Theorem 2.1.
-/

public section

namespace Cslib.PartyTensor

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

section Cut

variable {K : Type*} (c : I → Fin 2) (t : PartyTensor K I)

/-- A row and a column of the flattening across `c` together choose one index per party: the
equivalence `toMatrix` uses to split the two sides, followed by the fiberwise equivalence behind
`push`. -/
private def cutEquiv : (push c t).Index 0 × (push c t).Index 1 ≃ ∀ p, t.Index p :=
  (piFinTwoEquiv (push c t).Index).symm.trans
    (Equiv.piCongrFiberwise (f := c) fun _ => Equiv.refl _).symm

private theorem cutEquiv_apply_aux {x : (push c t).Index 0} {y : (push c t).Index 1} {p : I}
    (s : Fin 2) (h : c p = s) :
    (piFinTwoEquiv (push c t).Index).symm (x, y) s ⟨p, h⟩ =
      if h : c p = 0 then x ⟨p, h⟩ else y ⟨p, Fin.eq_one_of_ne_zero _ h⟩ := by
  match s, h with
  | 0, h => simp [h]
  | 1, h => simp [h]

private theorem cutEquiv_of_eq_zero {x : (push c t).Index 0} {y : (push c t).Index 1} {p : I}
    (h : c p = 0) : cutEquiv c t (x, y) p = x ⟨p, h⟩ :=
  (cutEquiv_apply_aux c t _ rfl).trans (dite_eq_left h)

private theorem cutEquiv_of_eq_one {x : (push c t).Index 0} {y : (push c t).Index 1} {p : I}
    (h : c p = 1) : cutEquiv c t (x, y) p = y ⟨p, h⟩ :=
  (cutEquiv_apply_aux c t _ rfl).trans (dite_eq_right (by rw [h]; decide))

private theorem toMatrix_push_apply (x : (push c t).Index 0) (y : (push c t).Index 1) :
    (push c t).toMatrix x y = t.entry (cutEquiv c t (x, y)) :=
  rfl

/-- Sums over the rows and columns of the flattening are sums over all choices of indices. -/
private theorem sum_cutEquiv {M : Type*} [AddCommMonoid M] [∀ p, Fintype (t.Index p)]
    (f : (∀ p, t.Index p) → M) :
    ∑ x, ∑ y, f (cutEquiv c t (x, y)) = ∑ w, f w := by
  rw [← Fintype.sum_prod_type' fun x y => f (cutEquiv c t (x, y))]
  exact (cutEquiv c t).sum_comp f

end Cut

/-! ### Products of shared indices -/

variable {L : Type} [Fintype L] [DecidableEq L] {J : L → Type} [∀ l, Fintype (J l)]
  [∀ l, DecidableEq (J l)]

/-- The product of shared indices `⊗_l D_{J l}(d l)` [OpenAI2026ArithmeticTensorGeometry, §2]:
the index `l` takes `d l` values and has the legs `J l`, the leg `j` held by the party `π l j`.
An entry is `1` if, for every index, all its legs carry the same value, and `0` otherwise. -/
abbrev sharedIndices (K : Type*) [CommSemiring K] (π : ∀ l, J l → I) (d : L → ℕ) :
    PartyTensor K I :=
  prod fun l => push (π l) (unit K (J l) (d l))

/-- The value at the leg `j` of the index `l` in a choice `x` of indices of the parties. -/
private abbrev entryLeg {π : ∀ l, J l → I} {d : L → ℕ} (x : ∀ p, (sharedIndices ℝ π d).Index p)
    (l : L) (j : J l) : Fin (d l) :=
  x (π l j) l ⟨j, rfl⟩

omit [Fintype I] in
/-- An entry of a product of shared indices is `1` if all legs of each index agree. -/
private theorem sharedIndices_entry (π : ∀ l, J l → I) (d : L → ℕ)
    (x : ∀ p, (sharedIndices ℝ π d).Index p) :
    (sharedIndices ℝ π d).entry x =
      if ∀ l (j j' : J l), entryLeg x l j = entryLeg x l j' then 1 else 0 := by
  convert Fintype.prod_boole (M₀ := ℝ)
    (p := fun l => ∀ j j' : J l, entryLeg x l j = entryLeg x l j') using 1
  refine prod_congr rfl fun l _ => ?_
  simp only [push_entry]
  congr

section Shared

variable (c : I → Fin 2) (π : ∀ l, J l → I) (d : L → ℕ)

/-- The value at the leg `j` of the index `l`, at a row `x` and a column `y` of the flattening. -/
private abbrev legValue (x : (push c (sharedIndices ℝ π d)).Index 0)
    (y : (push c (sharedIndices ℝ π d)).Index 1) (l : L) (j : J l) : Fin (d l) :=
  entryLeg (cutEquiv c _ (x, y)) l j

private theorem toMatrix_sharedIndices_apply (x : (push c (sharedIndices ℝ π d)).Index 0)
    (y : (push c (sharedIndices ℝ π d)).Index 1) :
    (push c (sharedIndices ℝ π d)).toMatrix x y =
      if ∀ l (j j' : J l), legValue c π d x y l j = legValue c π d x y l j' then 1 else 0 := by
  rw [toMatrix_push_apply]
  exact sharedIndices_entry π d _

/-- The values of the indices internal to the two sides of the cut: those with legs on one side
only. Each choice gives a diagonal block of the flattening. -/
private abbrev Block :=
  (∀ l : {l // (∃ j, c (π l j) = 0) ∧ ¬ ∃ j, c (π l j) = 1}, Fin (d l)) ×
    (∀ l : {l // (∃ j, c (π l j) = 1) ∧ ¬ ∃ j, c (π l j) = 0}, Fin (d l))

/-- The values of the crossing indices, those with legs on both sides of the cut. -/
private abbrev Crossing := ∀ l : {l // (∃ j, c (π l j) = 0) ∧ ∃ j, c (π l j) = 1}, Fin (d l)

variable {c π d}

/-- The value of the index `l`, which has a leg on side `0`, on the rows of the block `β` at the
crossing values `k`. -/
private def rowValue (β : Block c π d) (k : Crossing c π d) (l : L)
    (h0 : ∃ j, c (π l j) = 0) : Fin (d l) :=
  if h1 : ∃ j, c (π l j) = 1 then k ⟨l, h0, h1⟩ else β.1 ⟨l, h0, h1⟩

/-- The value of the index `l`, which has a leg on side `1`, on the columns of the block `β` at
the crossing values `k`. -/
private def colValue (β : Block c π d) (k : Crossing c π d) (l : L)
    (h1 : ∃ j, c (π l j) = 1) : Fin (d l) :=
  if h0 : ∃ j, c (π l j) = 0 then k ⟨l, h0, h1⟩ else β.2 ⟨l, h1, h0⟩

/-- The row of the flattening at the internal values `β` and the crossing values `k`. -/
private def blockRow (β : Block c π d) (k : Crossing c π d) :
    (push c (sharedIndices ℝ π d)).Index 0 := fun p l j =>
  rowValue β k l ⟨j.val, (congrArg c j.property).trans p.property⟩

/-- The column of the flattening at the internal values `β` and the crossing values `k`. -/
private def blockCol (β : Block c π d) (k : Crossing c π d) :
    (push c (sharedIndices ℝ π d)).Index 1 := fun p l j =>
  colValue β k l ⟨j.val, (congrArg c j.property).trans p.property⟩

private theorem legValue_of_eq_zero {x : (push c (sharedIndices ℝ π d)).Index 0}
    {y : (push c (sharedIndices ℝ π d)).Index 1} {l : L} {j : J l} (h : c (π l j) = 0) :
    legValue c π d x y l j = x ⟨π l j, h⟩ l ⟨j, rfl⟩ := by
  unfold legValue entryLeg
  rw [cutEquiv_of_eq_zero c _ h]

private theorem legValue_of_eq_one {x : (push c (sharedIndices ℝ π d)).Index 0}
    {y : (push c (sharedIndices ℝ π d)).Index 1} {l : L} {j : J l} (h : c (π l j) = 1) :
    legValue c π d x y l j = y ⟨π l j, h⟩ l ⟨j, rfl⟩ := by
  unfold legValue entryLeg
  rw [cutEquiv_of_eq_one c _ h]

/-- The block at `β` is the identity on the crossing values. -/
private theorem toMatrix_blockRow_blockCol (β : Block c π d) (k k' : Crossing c π d) :
    (push c (sharedIndices ℝ π d)).toMatrix (blockRow β k) (blockCol β k') =
      if k = k' then 1 else 0 := by
  rw [toMatrix_sharedIndices_apply]
  refine if_congr ⟨fun h => funext fun ⟨l, ⟨j0, h0⟩, ⟨j1, h1⟩⟩ => ?_, fun h => ?_⟩ rfl rfl
  · have := h l j0 j1
    rwa [legValue_of_eq_zero h0, legValue_of_eq_one h1, blockRow, blockCol, rowValue,
      colValue, dite_eq_left ⟨j1, h1⟩, dite_eq_left ⟨j0, h0⟩] at this
  · subst h
    intro l j j'
    by_cases hj : c (π l j) = 0 <;> by_cases hj' : c (π l j') = 0
    · rw [legValue_of_eq_zero hj, legValue_of_eq_zero hj']
      rfl
    · have hj' := Fin.eq_one_of_ne_zero _ hj'
      rw [legValue_of_eq_zero hj, legValue_of_eq_one hj', blockRow, blockCol, rowValue, colValue,
        dite_eq_left ⟨j', hj'⟩, dite_eq_left ⟨j, hj⟩]
    · have hj := Fin.eq_one_of_ne_zero _ hj
      rw [legValue_of_eq_one hj, legValue_of_eq_zero hj', blockRow, blockCol, rowValue, colValue,
        dite_eq_left ⟨j', hj'⟩, dite_eq_left ⟨j, hj⟩]
    · rw [legValue_of_eq_one (Fin.eq_one_of_ne_zero _ hj),
        legValue_of_eq_one (Fin.eq_one_of_ne_zero _ hj')]
      rfl

private theorem rowValue_eq_of_blockRow_eq {β β' : Block c π d} {k k' : Crossing c π d}
    (h : blockRow β k = blockRow β' k') (l : L) (h0 : ∃ j, c (π l j) = 0) :
    rowValue β k l h0 = rowValue β' k' l h0 := by
  obtain ⟨j, hj⟩ := h0
  exact congrFun (congrFun (congrFun h ⟨π l j, hj⟩) l) ⟨j, rfl⟩

private theorem colValue_eq_of_blockCol_eq {β β' : Block c π d} {k k' : Crossing c π d}
    (h : blockCol β k = blockCol β' k') (l : L) (h1 : ∃ j, c (π l j) = 1) :
    colValue β k l h1 = colValue β' k' l h1 := by
  obtain ⟨j, hj⟩ := h1
  exact congrFun (congrFun (congrFun h ⟨π l j, hj⟩) l) ⟨j, rfl⟩

/-- Distinct blocks, rows and columns give distinct entries of the flattening. -/
private theorem blockRow_blockCol_injective :
    Function.Injective fun x : Block c π d × Crossing c π d × Crossing c π d =>
      (blockRow x.1 x.2.1, blockCol x.1 x.2.2) := by
  rintro ⟨⟨a0, a1⟩, k1, k2⟩ ⟨⟨a0', a1'⟩, k1', k2'⟩ h
  obtain ⟨hr, hc⟩ := Prod.mk.inj h
  have ha0 : a0 = a0' := funext fun ⟨l, h0, h1⟩ => by
    have := rowValue_eq_of_blockRow_eq hr l h0
    rwa [rowValue, rowValue, dite_eq_right h1, dite_eq_right h1] at this
  have hk1 : k1 = k1' := funext fun ⟨l, h0, h1⟩ => by
    have := rowValue_eq_of_blockRow_eq hr l h0
    rwa [rowValue, rowValue, dite_eq_left h1, dite_eq_left h1] at this
  have ha1 : a1 = a1' := funext fun ⟨l, h1, h0⟩ => by
    have := colValue_eq_of_blockCol_eq hc l h1
    rwa [colValue, colValue, dite_eq_right h0, dite_eq_right h0] at this
  have hk2 : k2 = k2' := funext fun ⟨l, h0, h1⟩ => by
    have := colValue_eq_of_blockCol_eq hc l h1
    rwa [colValue, colValue, dite_eq_left h0, dite_eq_left h0] at this
  subst ha0 hk1 ha1 hk2
  rfl

private theorem index_apply_eq {s : Fin 2} (x : (push c (sharedIndices ℝ π d)).Index s) {p : I}
    (hp : c p = s) {l : L} {j : J l} (hj : π l j = p) :
    x ⟨p, hp⟩ l ⟨j, hj⟩ = x ⟨π l j, hj ▸ hp⟩ l ⟨j, rfl⟩ := by
  subst hj
  rfl

/-- Every nonzero entry of the flattening lies on the diagonal of a block. -/
private theorem exists_block_of_toMatrix_ne_zero {x : (push c (sharedIndices ℝ π d)).Index 0}
    {y : (push c (sharedIndices ℝ π d)).Index 1}
    (hxy : (push c (sharedIndices ℝ π d)).toMatrix x y ≠ 0) :
    ∃ β k, blockRow β k = x ∧ blockCol β k = y := by
  rw [toMatrix_sharedIndices_apply] at hxy
  have h : ∀ l (j j' : J l), legValue c π d x y l j = legValue c π d x y l j' := by
    by_contra h
    exact hxy (ite_eq_right h)
  refine ⟨(fun l => legValue c π d x y l.val l.property.1.choose,
    fun l => legValue c π d x y l.val l.property.1.choose),
    fun l => legValue c π d x y l.val l.property.1.choose, ?_, ?_⟩
  · funext ⟨p, hp⟩ l ⟨j, hj⟩
    refine Eq.trans ?_ (index_apply_eq x hp hj).symm
    refine Eq.trans ?_ (legValue_of_eq_zero (y := y) (hj ▸ hp))
    change rowValue _ _ l _ = _
    unfold rowValue
    split_ifs <;> exact h _ _ _
  · funext ⟨p, hp⟩ l ⟨j, hj⟩
    refine Eq.trans ?_ (index_apply_eq y hp hj).symm
    refine Eq.trans ?_ (legValue_of_eq_one (x := x) (hj ▸ hp))
    change colValue _ _ l _ = _
    unfold colValue
    split_ifs <;> exact h _ _ _

/-- The squared Frobenius norm of the flattening is the number of block entries on diagonals. -/
private theorem sum_toMatrix_sq_le :
    ∑ x, ∑ y, (push c (sharedIndices ℝ π d)).toMatrix x y ^ 2 ≤
      Fintype.card (Crossing c π d) * Fintype.card (Block c π d) := by
  let S := univ.image fun x : Block c π d × Crossing c π d =>
    (blockRow x.1 x.2, blockCol x.1 x.2)
  have hle : ∀ x y, (push c (sharedIndices ℝ π d)).toMatrix x y ^ 2 ≤ 1 := fun x y => by
    rw [toMatrix_sharedIndices_apply]
    split_ifs <;> norm_num
  calc ∑ x, ∑ y, (push c (sharedIndices ℝ π d)).toMatrix x y ^ 2
        = ∑ q ∈ S, (push c (sharedIndices ℝ π d)).toMatrix q.1 q.2 ^ 2 := by
        rw [← Fintype.sum_prod_type' fun x y => (push c (sharedIndices ℝ π d)).toMatrix x y ^ 2]
        refine (sum_subset (subset_univ S) fun (q : (push c (sharedIndices ℝ π d)).Index 0 ×
          (push c (sharedIndices ℝ π d)).Index 1) _ hq => ?_).symm
        by_contra hne
        obtain ⟨β, k, h1, h2⟩ :=
          exists_block_of_toMatrix_ne_zero ((pow_ne_zero_iff two_ne_zero).mp hne)
        exact hq (mem_image.mpr ⟨(β, k), mem_univ _, Prod.ext h1 h2⟩)
    _ ≤ #S := by
        simpa using sum_le_sum fun q (_ : q ∈ S) => hle q.1 q.2
    _ ≤ Fintype.card (Crossing c π d) * Fintype.card (Block c π d) := by
        rw [mul_comm]
        exact_mod_cast (card_image_le.trans (card_univ.trans (Fintype.card_prod _ _)).le)

omit [Fintype I] [DecidableEq I] [∀ l, DecidableEq (J l)] in
private theorem card_crossing :
    Fintype.card (Crossing c π d) = ∏ l with (∃ j, c (π l j) = 0) ∧ ∃ j, c (π l j) = 1, d l := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (prod_subtype _ (fun _ => mem_filter_univ _) d).symm

/-- Each block of the flattening is the identity on the crossing values. -/
private theorem toMatrix_block (β : Block c π d) :
    (push c (sharedIndices ℝ π d)).toMatrix.submatrix (blockRow β) (blockCol β) = 1 := by
  ext i j
  rw [Matrix.submatrix_apply, toMatrix_blockRow_blockCol, Matrix.one_apply]

/-- The flattening of `z` is the integer matrix of `z` at the rows and columns. -/
private theorem map_cast_eq_toMatrix (z : (∀ p, (sharedIndices ℝ π d).Index p) → ℤ) :
    (Matrix.of fun x y => z (cutEquiv c _ (x, y))).map (Int.cast : ℤ → ℝ) =
      (push c ((sharedIndices ℝ π d).withEntry fun x => (z x : ℝ))).toMatrix := by
  ext x y
  exact (toMatrix_push_apply c ((sharedIndices ℝ π d).withEntry fun x => (z x : ℝ)) x y).symm

/-- The block with every internal value `0`, when the internal indices have positive sizes. -/
private def blockZero (hd : ∀ l, (∃ j, c (π l j) = 0) ≠ (∃ j, c (π l j) = 1) → 0 < d l) :
    Block c π d :=
  (fun ⟨l, h0, h1⟩ => ⟨0, hd l (by simp [h0, h1])⟩, fun ⟨l, h1, h0⟩ => ⟨0, hd l (by simp [h0, h1])⟩)

end Shared

/-! ### Rank under a norm error and a divisible error -/

/-- **Rank under a norm error and a divisible error**
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1]. Let `Y = ⊗_l D_{J l}(d l)` be a product of
shared indices whose internal indices have positive sizes, and let `r` be the product of the sizes
of the indices that cross the cut `c`, with legs on both sides. If `Y = 2 ^ (-b) z + 2 ^ q g + e`
entrywise with integer arrays `z` and `g` and `‖e‖ ≤ ε ‖Y‖` with `0 ≤ ε < 1`, then every `R` at
least the rank of the flattening of `z` across `c` satisfies
`(1 - ε ^ 2) r (q - log₂ (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) R`. -/
theorem rank_bound_sharedIndices {π : ∀ l, J l → I} {d : L → ℕ} (c : I → Fin 2)
    (hd : ∀ l, (∃ j, c (π l j) = 0) ≠ (∃ j, c (π l j) = 1) → 0 < d l)
    {z g : (∀ p, (sharedIndices ℝ π d).Index p) → ℤ}
    {e : (∀ p, (sharedIndices ℝ π d).Index p) → ℝ} {b q R : ℕ} {ε : ℝ}
    (hY : ∀ x, (sharedIndices ℝ π d).entry x = ((2 : ℝ) ^ b)⁻¹ * z x + (2 : ℝ) ^ q * g x + e x)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (he : ∑ x, e x ^ 2 ≤ ε ^ 2 * ∑ x, (sharedIndices ℝ π d).entry x ^ 2)
    (hR : (push c ((sharedIndices ℝ π d).withEntry fun x => (z x : ℝ))).toMatrix.rank ≤ R) :
    (1 - ε ^ 2) * (∏ l with (∃ j, c (π l j) = 0) ∧ ∃ j, c (π l j) = 1, d l : ℕ) *
      (q - Real.logb 2 (1 + ε / √(1 - ε ^ 2))) ≤ (q + b) * R := by
  have : Nonempty (Block c π d) := ⟨blockZero hd⟩
  rw [← card_crossing]
  refine Cslib.ForMathlib.Matrix.rank_bound_of_identity_blocks
    (Y := (push c (sharedIndices ℝ π d)).toMatrix) (ρ := blockRow) (κ := blockCol)
    (hinj := ?_) (hblock := toMatrix_block) (hnorm := sum_toMatrix_sq_le)
    (Z := Matrix.of fun x y => z (cutEquiv c _ (x, y)))
    (G := Matrix.of fun x y => g (cutEquiv c _ (x, y)))
    (E := Matrix.of fun x y => e (cutEquiv c _ (x, y)))
    (hY := ?_) (hε0 := hε0) (hε1 := hε1) (hE := ?_) (hR := ?_)
  · intro β i j β' i' j' h1 h2
    simpa only [Prod.mk.injEq] using
      blockRow_blockCol_injective (a₁ := (β, i, j)) (a₂ := (β', i', j')) (Prod.ext h1 h2)
  · ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      smul_eq_mul, toMatrix_push_apply, hY]
  · simp only [Matrix.of_apply, toMatrix_push_apply]
    rwa [sum_cutEquiv c _ (fun v => e v ^ 2), sum_cutEquiv c _ fun v => _ ^ 2]
  · rwa [map_cast_eq_toMatrix]

/-- **Undiminished cut rank** [OpenAI2026ArithmeticTensorGeometry, §2]. If a product of shared
indices whose internal indices have positive sizes is `Y = z + 2 ^ q g` entrywise with integer
arrays `z` and `g` and `q ≥ 1`, then the flattening of `z` across the cut `c` has rank at least the
product `r` of the sizes of the crossing indices, however large `g` is. -/
theorem le_rank_sharedIndices {π : ∀ l, J l → I} {d : L → ℕ} (c : I → Fin 2)
    (hd : ∀ l, (∃ j, c (π l j) = 0) ≠ (∃ j, c (π l j) = 1) → 0 < d l)
    {z g : (∀ p, (sharedIndices ℝ π d).Index p) → ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hY : ∀ x, (sharedIndices ℝ π d).entry x = z x + (2 : ℝ) ^ q * g x) :
    ∏ l with (∃ j, c (π l j) = 0) ∧ ∃ j, c (π l j) = 1, d l ≤
      (push c ((sharedIndices ℝ π d).withEntry fun x => (z x : ℝ))).toMatrix.rank := by
  let β : Block c π d := blockZero hd
  rw [← map_cast_eq_toMatrix, ← card_crossing]
  refine Cslib.ForMathlib.Matrix.le_rank_of_submatrix_eq_one (blockRow β) (blockCol β)
    (toMatrix_block β)
    (G := Matrix.of fun x y => g (cutEquiv c _ (x, y))) hq ?_
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    smul_eq_mul, toMatrix_push_apply, hY]



/-- A binary wire of size `n` across the cut: `r = n`, so the bound reads
`(3 / 4) n (q - log₂ (1 + 1 / √3)) ≤ (q + b) R` at `ε = 1 / 2`. -/
private example (n : ℕ) (hn : 0 < n)
    {z g : (∀ p, (sharedIndices ℝ (fun _ : Unit => ![(0 : Fin 2), 1]) fun _ => n).Index p) → ℤ}
    {e : (∀ p, (sharedIndices ℝ (fun _ : Unit => ![(0 : Fin 2), 1]) fun _ => n).Index p) → ℝ}
    {b q R : ℕ}
    (hY : ∀ x, (sharedIndices ℝ (fun _ : Unit => ![(0 : Fin 2), 1]) fun _ => n).entry x =
      ((2 : ℝ) ^ b)⁻¹ * z x + (2 : ℝ) ^ q * g x + e x)
    (he : ∑ x, e x ^ 2 ≤ (1 / 2) ^ 2 *
      ∑ x, (sharedIndices ℝ (fun _ : Unit => ![(0 : Fin 2), 1]) fun _ => n).entry x ^ 2)
    (hR : (push id ((sharedIndices ℝ (fun _ : Unit => ![(0 : Fin 2), 1]) fun _ => n).withEntry
      fun x => (z x : ℝ))).toMatrix.rank ≤ R) :
    (1 - (1 / 2) ^ 2) * n * (q - Real.logb 2 (1 + 1 / 2 / √(1 - (1 / 2) ^ 2))) ≤ (q + b) * R := by
  have h := rank_bound_sharedIndices id (fun _ _ => hn) hY (by norm_num) (by norm_num) he hR
  rwa [filter_true_of_mem fun _ _ => by decide, prod_const, card_univ, Fintype.card_unit,
    pow_one] at h

/-- Two wires of sizes `n₁` and `n₂` across the cut and an index of size `m` with both legs on
side `1`, which gives `m` blocks: `r = n₁ n₂`. Then `Y - 2 g` has a flattening of rank at least
`n₁ n₂` for every integer array `g`. -/
private example (n₁ n₂ m : ℕ) (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hm : 0 < m)
    (g : (∀ p, (sharedIndices ℝ (J := fun _ : Fin 3 => Fin 2) ![![0, 1], ![1, 0], ![1, 1]]
      ![n₁, n₂, m]).Index p) → ℤ) :
    n₁ * n₂ ≤ (push id ((sharedIndices ℝ (J := fun _ : Fin 3 => Fin 2)
      ![![0, 1], ![1, 0], ![1, 1]] ![n₁, n₂, m]).withEntry fun x =>
        (((if ∀ l (j j' : Fin 2), entryLeg x l j = entryLeg x l j' then 1 else 0) - 2 * g x : ℤ) :
          ℝ))).toMatrix.rank := by
  have h := le_rank_sharedIndices id (fun l _ => by fin_cases l <;> assumption) (q := 1) le_rfl
    (g := g) (z := fun x => (if ∀ l (j j' : Fin 2), entryLeg x l j = entryLeg x l j' then 1 else 0)
      - 2 * g x) fun x => by
      rw [sharedIndices_entry]
      split_ifs <;> push_cast <;> ring
  convert h using 1
  simp [prod_filter, Fin.prod_univ_three, Fin.exists_fin_two]
end Cslib.PartyTensor
