/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Bottleneck
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The subdominant ultrametric

Gondran and Minoux ([GondranMinoux2008], Chapter 4, §6.14) work in the bottleneck semiring
`(ℝ₊, min, max)`; here it is `Cslib.Algorithms.ShortestPaths.Bottleneck α` for any linear order
`α` with a least and a greatest element, the top being added so that `min` has a neutral element
(for instance `ℝ≥0∞`, or any finite linear order).

A dissimilarity matrix `D` with `⊥` on the diagonal is an ultrametric when
`D i j ≤ max (D i k) (D k j)`; equivalently `D² = D` in the bottleneck semiring
(Proposition 6.14.1). Among the ultrametrics below `D` there is a largest one, the
*subdominant ultrametric*, and it is `Dⁿ⁻¹ = Dⁿ = ⋯` (Proposition 6.14.2).

`subdominant D` is defined as `(I ⊕ D)ⁿ⁻¹`, the quasi-inverse `D*` of the book's §3, so that it
is the subdominant ultrametric of every `D`: the diagonal of `D` is ignored, as no ultrametric
below `D` can use it. When `D` has `⊥` on the diagonal, `I ⊕ D = D` and this is the book's
`Dⁿ⁻¹` (`toBottleneck_pow_eq_subdominant`). Mathlib's `IsUltrametricDist` is the analogous
notion for a metric space, where symmetry and `d i j = 0 → i = j` are built in.

The book's dissimilarities are symmetric with `d i j = 0` exactly when `i = j`. Here the
diagonal is still `⊥`, but symmetry and the converse (`d i j = ⊥ → i = j`) are not assumed:
`IsUltrametricMatrix` asks only for `⊥` on the diagonal and the ultrametric inequality, so it
also covers asymmetric matrices and pseudo-ultrametrics. Symmetry passes to the
subdominant ultrametric (`Cslib.Algorithms.ShortestPaths.isSymm_subdominant`). The book's
link with indexed hierarchical classifications (which it cites from Benzécri) is not
formalized here.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.toBottleneck`: a matrix read in the bottleneck semiring.
* `Cslib.Algorithms.ShortestPaths.IsUltrametricMatrix`: `⊥` diagonal and the ultrametric
  triangle inequality.
* `Cslib.Algorithms.ShortestPaths.subdominant`: `(I ⊕ D)ⁿ⁻¹` computed in the bottleneck semiring.

## Main results

* `Cslib.Algorithms.ShortestPaths.isUltrametricMatrix_iff_sq`: with `⊥` on the diagonal, `D` is
  ultrametric iff `D² = D` (Proposition 6.14.1).
* `Cslib.Algorithms.ShortestPaths.le_subdominant_iff`: `subdominant D` is the largest
  ultrametric below `D` (Proposition 6.14.2), with
  `Cslib.Algorithms.ShortestPaths.isUltrametricMatrix_subdominant`,
  `Cslib.Algorithms.ShortestPaths.subdominant_le` and
  `Cslib.Algorithms.ShortestPaths.le_subdominant`.
* `Cslib.Algorithms.ShortestPaths.one_add_pow_eq_subdominant` and
  `Cslib.Algorithms.ShortestPaths.toBottleneck_pow_eq_subdominant`: the powers `(I ⊕ D)ᵏ`, and
  `Dᵏ` when `D` has `⊥` on the diagonal, are constant from `k = n - 1` on (Proposition 6.14.2,
  through Theorem 1 of §3.3).
* `Cslib.Algorithms.ShortestPaths.isSymm_subdominant`: a symmetric `D` has a symmetric
  subdominant ultrametric.

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Finset

namespace Cslib.Algorithms.ShortestPaths

open Bottleneck

variable {V α : Type*} [Fintype V] [DecidableEq V] [LinearOrder α] [BoundedOrder α]

/-- `D` read in the bottleneck semiring. -/
@[expose] def toBottleneck (D : Matrix V V α) : Matrix V V (Bottleneck α) := D.map of

omit [Fintype V] [DecidableEq V] [LinearOrder α] [BoundedOrder α] in
@[simp] theorem toBottleneck_apply (D : Matrix V V α) (i j : V) :
    toBottleneck D i j = of (D i j) := rfl

/-- A matrix is *ultrametric* if its diagonal is `⊥` and `D i j ≤ max (D i k) (D k j)`
([GondranMinoux2008], Chapter 4, §6.14). Symmetry and `D i j = ⊥ → i = j`, which the book also
asks of a dissimilarity, are not required. -/
structure IsUltrametricMatrix {β : Type*} [LinearOrder β] [OrderBot β] (D : Matrix V V β) :
    Prop where
  /-- The diagonal is `⊥`. -/
  diag : ∀ i, D i i = ⊥
  /-- The ultrametric triangle inequality. -/
  le_max : ∀ i j k, D i j ≤ max (D i k) (D k j)

omit [DecidableEq V] in
private theorem down_mul_apply (A B : Matrix V V (Bottleneck α)) (i j : V) :
    down ((A * B) i j) = univ.inf fun k => max (down (A i k)) (down (B k j)) := by
  rw [Matrix.mul_apply, down_sum]
  rfl

/-- **Ultrametric matrices are the idempotents** ([GondranMinoux2008], Chapter 4,
Proposition 6.14.1): with `⊥` on the diagonal, `D` is ultrametric iff `D² = D` in the
bottleneck semiring. -/
theorem isUltrametricMatrix_iff_sq {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) :
    IsUltrametricMatrix D ↔ toBottleneck D ^ 2 = toBottleneck D := by
  have hinf : ∀ i j, (univ.inf fun k => max (D i k) (D k j)) ≤ D i j := fun i j =>
    (inf_le (mem_univ i)).trans (by simp [hD i])
  constructor
  · rintro ⟨-, htri⟩
    ext i j
    refine ext ?_
    rw [sq, down_mul_apply]
    exact le_antisymm (hinf i j) (Finset.le_inf fun k _ => htri i j k)
  · intro h
    refine ⟨hD, fun i j k => ?_⟩
    have := congrArg down (congrFun (congrFun h i) j)
    rw [sq, down_mul_apply] at this
    simp only [toBottleneck_apply, down_of] at this
    rw [← this]
    exact inf_le (mem_univ k)

omit [DecidableEq V] in
/-- The bottleneck min-max product is monotone in the order of `α`. -/
private theorem down_mul_apply_mono {A A' B B' : Matrix V V (Bottleneck α)}
    (hA : ∀ i j, down (A i j) ≤ down (A' i j)) (hB : ∀ i j, down (B i j) ≤ down (B' i j))
    (i j : V) :
    down ((A * B) i j) ≤ down ((A' * B') i j) := by
  rw [down_mul_apply, down_mul_apply]
  exact inf_mono_fun fun k _ => max_le_max (hA i k) (hB k j)

private theorem down_pow_apply_mono {A B : Matrix V V (Bottleneck α)}
    (h : ∀ i j, down (A i j) ≤ down (B i j)) (k : ℕ) (i j : V) :
    down ((A ^ k) i j) ≤ down ((B ^ k) i j) := by
  induction k generalizing i j with
  | zero => exact le_rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact down_mul_apply_mono ih h i j

omit [Fintype V] in
private theorem one_add_toBottleneck {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) :
    1 + toBottleneck D = toBottleneck D := by
  ext i j
  refine ext ?_
  by_cases h : i = j
  · subst h; simp [hD]
  · simp [Matrix.one_apply_ne h]

omit [Fintype V] [DecidableEq V] in
private theorem cycleAbsorbed_bottleneck (W : Matrix V V (Bottleneck α)) : CycleAbsorbed W :=
  fun _ _ _ => ext (by simp)

/-- The subdominant ultrametric of `D`: `(I ⊕ D)ⁿ⁻¹` in the bottleneck semiring, where
`n = card V`. The diagonal of `D` plays no role; for `D` with `⊥` on the diagonal it is `Dⁿ⁻¹`
(`toBottleneck_pow_eq_subdominant`). -/
@[expose] def subdominant (D : Matrix V V α) : Matrix V V α :=
  ((1 + toBottleneck D) ^ (Fintype.card V - 1)).map down

/-- **Stabilization** ([GondranMinoux2008], Chapter 4, Proposition 6.14.2 and Theorem 1 of
§3.3): `(I ⊕ D)ᵏ = (I ⊕ D)ⁿ⁻¹` for all `k ≥ n - 1`. -/
theorem one_add_pow_eq_subdominant (D : Matrix V V α) {k : ℕ} (hk : Fintype.card V - 1 ≤ k) :
    ((1 + toBottleneck D) ^ k).map down = subdominant D := by
  rw [subdominant, one_add_pow_eq_of_cycleAbsorbed (cycleAbsorbed_bottleneck _) hk]

/-- **Stabilization with `⊥` on the diagonal** ([GondranMinoux2008], Chapter 4,
Proposition 6.14.2): then `Dᵏ = Dⁿ⁻¹` for all `k ≥ n - 1`. -/
theorem toBottleneck_pow_eq_subdominant {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) : (toBottleneck D ^ k).map down = subdominant D := by
  rw [← one_add_pow_eq_subdominant D hk, one_add_toBottleneck hD]

omit [Fintype V] in
/-- `D` with its diagonal replaced by `⊥`. -/
private theorem toBottleneck_diagBot (D : Matrix V V α) :
    toBottleneck ((1 + toBottleneck D).map down) = 1 + toBottleneck D := rfl

omit [Fintype V] in
private theorem diagBot_diag (D : Matrix V V α) (i : V) :
    (1 + toBottleneck D).map down i i = ⊥ := by
  simp

omit [Fintype V] in
private theorem diagBot_le (D : Matrix V V α) (i j : V) :
    (1 + toBottleneck D).map down i j ≤ D i j := by
  simp

private theorem subdominant_diagBot (D : Matrix V V α) :
    subdominant ((1 + toBottleneck D).map down) = subdominant D := by
  have h : (1 : Matrix V V (Bottleneck α)) + 1 = 1 := by
    ext i j
    rw [Matrix.add_apply]
    exact IsAddIdempotent.add_idem ((1 : Matrix V V (Bottleneck α)) i j)
  rw [subdominant, subdominant, toBottleneck_diagBot, ← add_assoc, h]

private theorem pow_diag {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) (k : ℕ) (i : V) :
    down ((toBottleneck D ^ k) i i) = ⊥ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, down_mul_apply]
    exact le_bot_iff.mp ((inf_le (mem_univ i)).trans (by simp [ih, hD]))

private theorem subdominant_eq_pow {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) :
    subdominant D = (toBottleneck D ^ (Fintype.card V - 1)).map down :=
  (toBottleneck_pow_eq_subdominant hD le_rfl).symm

private theorem isUltrametricMatrix_subdominant_of_diag {D : Matrix V V α}
    (hD : ∀ i, D i i = ⊥) : IsUltrametricMatrix (subdominant D) := by
  have hdiag : ∀ i, subdominant D i i = ⊥ := fun i => by
    rw [subdominant_eq_pow hD]; exact pow_diag hD _ i
  refine (isUltrametricMatrix_iff_sq hdiag).2 ?_
  have hsd : toBottleneck (subdominant D) = toBottleneck D ^ (Fintype.card V - 1) := by
    rw [subdominant_eq_pow hD]; ext i j; rfl
  rw [hsd, ← pow_mul]
  have h1 := toBottleneck_pow_eq_subdominant hD
    (k := (Fintype.card V - 1) * 2) (by omega)
  rw [subdominant_eq_pow hD] at h1
  ext i j
  exact congrFun (congrFun h1 i) j

/-- **The subdominant ultrametric is ultrametric** ([GondranMinoux2008], Chapter 4,
Proposition 6.14.2). -/
theorem isUltrametricMatrix_subdominant (D : Matrix V V α) :
    IsUltrametricMatrix (subdominant D) := by
  rw [← subdominant_diagBot]
  exact isUltrametricMatrix_subdominant_of_diag (diagBot_diag D)

private theorem subdominant_le_of_diag {D : Matrix V V α} (hD : ∀ i, D i i = ⊥) (i j : V) :
    subdominant D i j ≤ D i j := by
  have hcard : Fintype.card V - 1 ≤ Fintype.card V := Nat.sub_le _ _
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [← toBottleneck_pow_eq_subdominant hD hcard]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  change down ((toBottleneck D ^ Fintype.card V) i j) ≤ D i j
  rw [hm, pow_succ, down_mul_apply]
  exact (inf_le (mem_univ i)).trans (by simp [pow_diag hD m i])

/-- **The subdominant ultrametric lies below `D`** ([GondranMinoux2008], Chapter 4,
Proposition 6.14.2). -/
theorem subdominant_le (D : Matrix V V α) (i j : V) : subdominant D i j ≤ D i j := by
  rw [← subdominant_diagBot]
  exact (subdominant_le_of_diag (diagBot_diag D) i j).trans (diagBot_le D i j)

/-- An ultrametric lies below each of its bottleneck powers: `A⁰ = 1` has `⊥` on the diagonal
and `⊤` elsewhere, and `Aᵏ⁺¹ = A`. -/
private theorem le_down_pow {A : Matrix V V α} (hA : IsUltrametricMatrix A) (k : ℕ) (i j : V) :
    A i j ≤ down ((toBottleneck A ^ k) i j) := by
  cases k with
  | zero =>
    by_cases h : i = j
    · subst h; simp [hA.diag]
    · simp [Matrix.one_apply_ne h]
  | succ k =>
    have hsq := (isUltrametricMatrix_iff_sq hA.diag).1 hA
    have hpow : toBottleneck A ^ (k + 1) = toBottleneck A := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← sq, hsq]
    rw [hpow]
    rfl

/-- **Every ultrametric below `D` lies below the subdominant ultrametric**
([GondranMinoux2008], Chapter 4, Proposition 6.14.2). -/
theorem le_subdominant {D A : Matrix V V α} (hA : IsUltrametricMatrix A)
    (hAD : ∀ i j, A i j ≤ D i j) (i j : V) : A i j ≤ subdominant D i j := by
  refine (le_down_pow hA _ i j).trans (down_pow_apply_mono (fun i j => ?_) _ i j)
  by_cases h : i = j
  · subst h; simp [hA.diag]
  · simpa [Matrix.one_apply_ne h] using hAD i j

/-- **The subdominant ultrametric is the largest ultrametric below `D`** ([GondranMinoux2008],
Chapter 4, Proposition 6.14.2): an ultrametric lies below `D` exactly when it lies below
`subdominant D`, which is itself an ultrametric (`isUltrametricMatrix_subdominant`). -/
theorem le_subdominant_iff {D A : Matrix V V α} (hA : IsUltrametricMatrix A) :
    (∀ i j, A i j ≤ subdominant D i j) ↔ ∀ i j, A i j ≤ D i j :=
  ⟨fun h i j => (h i j).trans (subdominant_le D i j), fun h => le_subdominant hA h⟩

omit [Fintype V] [DecidableEq V] [LinearOrder α] [BoundedOrder α] in
private theorem transpose_toBottleneck (D : Matrix V V α) :
    (toBottleneck D).transpose = toBottleneck D.transpose := rfl

/-- A symmetric dissimilarity has a symmetric subdominant ultrametric. -/
theorem isSymm_subdominant {D : Matrix V V α} (hD : D.IsSymm) : (subdominant D).IsSymm := by
  have h : (1 + toBottleneck D).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one, transpose_toBottleneck, hD.eq]
  have hp := (h.pow (Fintype.card V - 1)).eq
  ext i j
  exact congrArg down (congrFun (congrFun hp i) j)

/-! ### Witnesses -/

/-- A non-constant ultrametric on three points. -/
private example :
    IsUltrametricMatrix (V := Fin 3) (β := Fin 3) ![![0, 1, 2], ![1, 0, 2], ![2, 2, 0]] :=
  ⟨by decide, by decide⟩

/-- A dissimilarity that is not ultrametric (`2 > max 1 1` through the third point), its
subdominant ultrametric computed, and an asymmetric one. -/
private example :
    let D : Matrix (Fin 3) (Fin 3) (Fin 3) := ![![0, 2, 1], ![2, 0, 1], ![1, 1, 0]]
    ¬ IsUltrametricMatrix D ∧
      ∀ i j, subdominant D i j = ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] i j := by
  intro D
  refine ⟨fun h => absurd (h.le_max 0 1 2) (by decide), fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> decide

private example :
    let D : Matrix (Fin 3) (Fin 3) (Fin 3) := ![![2, 2, 1], ![0, 1, 2], ![1, 2, 0]]
    ∀ i j, subdominant D i j = ![![0, 2, 1], ![0, 0, 1], ![1, 2, 0]] i j := by
  intro D i j
  fin_cases i <;> fin_cases j <;> decide

end Cslib.Algorithms.ShortestPaths
