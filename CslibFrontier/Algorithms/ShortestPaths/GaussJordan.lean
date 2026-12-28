/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.QuasiInverse
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Ideal.Operations

/-!
# The generalized Gauss–Jordan method in the idempotent case

[GondranMinoux2008], Chapter 4, §5.2, computes the quasi-inverse `A*` of a square matrix by
pivoting on each vertex in turn. When the graph of `A` has no 0-absorbing circuit, every pivot's
quasi-inverse is `e` and the method becomes Algorithm 4′: start from `A[0] = A`, set
`A[k] i j = A[k-1] i j + A[k-1] i k * A[k-1] k j` for each pivot `k`, and return
`A* = I + A[n]`. As the book notes, over `(min, +)` this is Floyd's algorithm; no `(min, +)`
instance is built here.

One pivot step is `Cslib.Algorithms.ShortestPaths.fwStep`. Over an additively idempotent
semiring it commutes with adding the identity (`fwStep_one_add`), so Algorithm 4′ started from
`A` and the Floyd–Warshall run from `I + A` agree after adding `I`. The existing correctness
theorem for the latter (`foldl_fwStep_apply_eq_simpleWalkSum`) then gives
`I + A[n] = A⁽ᴷ⁾` for every `K ≥ n - 1`.

"No 0-absorbing circuit" in the book means `e + w(γ) = e` for every circuit `γ`
([GondranMinoux2008], Chapter 4, §3.2). `CycleAbsorbed A` also asks this of the empty circuit,
that is `1 + 1 = 1`, so it already forces additive idempotence, which is derived rather than
assumed in the main results. The book states the method over topological
dioids, which need not be idempotent (path counting over `ℕ`). With the generality allowed here,
idempotence is needed and not just convenient: the pivots may come in any order and may repeat,
and a repeated pivot counts some walks twice. Over `ℕ` with the arcs `0 → 1`, `1 → 2`, `0 → 2`,
every nonempty circuit has weight `0` and `A* 0 2 = 2`, but the pivot list `[0, 1, 1, 2]` gives
`3` (see the witness below). Multiplication need not be commutative.

The book's further claim `A⁺ = A[n]`, Algorithm 4 with pivot quasi-inverses, and Theorem 7 are
not formalized.

## Main results

* `Cslib.Algorithms.ShortestPaths.fwStep_one_add` and
  `Cslib.Algorithms.ShortestPaths.foldl_fwStep_one_add`: over an idempotent semiring,
  `fwStep (1 + D) k = 1 + fwStep D k`, and so for a whole run of pivot steps.
* `Cslib.Algorithms.ShortestPaths.one_add_foldl_fwStep_eq_partialStar`: when `CycleAbsorbed A`
  holds (no 0-absorbing circuit, and `1 + 1 = 1`), Algorithm 4′ with any pivot list covering
  every vertex computes `A*`: `I + A[n] = A⁽ᴷ⁾` for `K ≥ n - 1`.

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V S : Type*} [Fintype V] [DecidableEq V] [Semiring S]

omit [Fintype V] in
/-- Over an additively idempotent semiring, a pivot step commutes with adding the identity:
`fwStep (1 + D) k = 1 + fwStep D k`. No hypothesis on circuits is needed. -/
theorem fwStep_one_add [IsAddIdempotent S] (D : Matrix V V S) (k : V) :
    fwStep (1 + D) k = 1 + fwStep D k := by
  have idem : ∀ a : S, a + a = a := IsAddIdempotent.add_idem
  have absorb : ∀ a b : S, a + (a + b) = a + b := fun a b => by rw [← add_assoc, idem]
  ext i j
  simp only [fwStep, Matrix.add_apply]
  by_cases hik : i = k
  · subst k
    by_cases hij : i = j
    · subst j
      simp only [Matrix.one_apply_eq]
      rw [add_mul, one_mul, mul_add, mul_one]
      calc 1 + D i i + (1 + D i i + (D i i + D i i * D i i))
          = (1 + 1) + ((D i i + D i i) + (D i i + D i i * D i i)) := by abel
        _ = 1 + (D i i + D i i * D i i) := by rw [idem 1, idem (D i i), absorb (D i i)]
    · simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hij, zero_add]
      -- goal: `D i j + (1 + D i i) * D i j = D i j + D i i * D i j`
      rw [add_mul, one_mul, absorb]
  · by_cases hkj : k = j
    · subst j
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne hik, zero_add]
      -- goal: `D i k + D i k * (1 + D k k) = D i k + D i k * D k k`
      rw [mul_add, mul_one, absorb]
    · simp only [Matrix.one_apply_ne hik, Matrix.one_apply_ne hkj, zero_add, add_assoc]

omit [Fintype V] in
/-- Running the pivots `ks` from `I + D` gives `I` plus the run from `D`. -/
theorem foldl_fwStep_one_add [IsAddIdempotent S] (D : Matrix V V S) (ks : List V) :
    ks.foldl fwStep (1 + D) = 1 + ks.foldl fwStep D := by
  induction ks generalizing D with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, List.foldl_cons, fwStep_one_add, ih]

omit [Fintype V] [DecidableEq V] in
/-- Absorption of the empty circuit, `1 + 1 = 1`, makes addition idempotent. -/
private theorem isAddIdempotent_of_cycleAbsorbed {A : Matrix V V S} (hA : CycleAbsorbed A)
    (i : V) : IsAddIdempotent S where
  add_idem a := by
    have h : (1 : S) + 1 = 1 := by simpa using hA i [] rfl
    calc a + a = a * (1 + 1) := by rw [mul_add, mul_one]
      _ = a := by rw [h, mul_one]

/-- **Algorithm 4′ computes `A*`, idempotent case** ([GondranMinoux2008], Chapter 4, §5.2): if
`CycleAbsorbed A` holds, that is, the graph of `A` has no 0-absorbing circuit and also `1 + 1 = 1`
(the empty circuit, which makes addition idempotent), and the pivot list `ks` contains every
vertex, possibly with repeats, then `I + ks.foldl fwStep A = A⁽ᴷ⁾` for every `K ≥ card V - 1`.
The non-idempotent case with each vertex pivoted once is not covered. -/
theorem one_add_foldl_fwStep_eq_partialStar {A : Matrix V V S} (hA : CycleAbsorbed A)
    {ks : List V} (hks : ∀ v, v ∈ ks) {K : ℕ} (hK : Fintype.card V - 1 ≤ K) :
    1 + ks.foldl fwStep A = partialStar A K := by
  cases isEmpty_or_nonempty V with
  | inl _ => ext i; exact isEmptyElim i
  | inr hV =>
  have := isAddIdempotent_of_cycleAbsorbed hA hV.some
  rw [← foldl_fwStep_one_add, one_add_eq_withOneDiag_of_cycleAbsorbed hA,
    partialStar_eq_one_add_pow]
  ext i j
  rw [foldl_fwStep_apply_eq_simpleWalkSum hA hks, one_add_pow_apply_eq_simpleWalkSum hA hK]

/-! ### A witness

The final `I +` of Algorithm 4′ is needed: on one vertex with no arc, every pivot step leaves
`A = 0` unchanged, while `A* = I`. -/

private example :
    ([0] : List (Fin 1)).foldl fwStep (0 : Matrix (Fin 1) (Fin 1) ℕ) = 0 := by
  ext i j
  simp [fwStep]

private example :
    partialStar (0 : Matrix (Fin 1) (Fin 1) ℕ) 0 ≠ 0 := by
  rw [partialStar_zero]
  exact one_ne_zero

/-- The main theorem applies: over the ideals of `ℚ` (the Boolean semiring of reachability),
where `1 = ⊤`, every matrix has no 0-absorbing circuit. -/
private example (A : Matrix (Fin 3) (Fin 3) (Ideal ℚ)) :
    1 + [0, 1, 2].foldl fwStep A = partialStar A 2 :=
  one_add_foldl_fwStep_eq_partialStar
    (fun _ _ _ => by rw [Ideal.one_eq_top, Submodule.add_eq_sup, top_sup_eq])
    (by decide) le_rfl

/-- Idempotence is needed once pivots may repeat: over `ℕ`, with the arcs `0 → 1`, `1 → 2` and
`0 → 2`, pivoting on `1` twice counts the walk `0 → 1 → 2` twice. -/
private example :
    (1 + [0, 1, 1, 2].foldl fwStep
      (Matrix.of ![![0, 1, 1], ![0, 0, 1], ![0, 0, 0]] : Matrix (Fin 3) (Fin 3) ℕ)) 0 2 = 3 := by
  decide

end Cslib.Algorithms.ShortestPaths
