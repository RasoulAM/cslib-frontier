/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.QuasiInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The generalized Gauss–Seidel iteration

For the row system `z = z A + b` over a canonically ordered semiring, a Gauss–Seidel sweep
updates the components one at a time, in a given order, each time using the newest values:
`z j ↦ b j + (z A) j` ([GondranMinoux2008], Chapter 4, §4.2, Algorithm 2). As the book notes,
applied to shortest paths this is Ford's algorithm; Mathlib's `MinTropical` carries the order
dual to its canonical one, so no such instance is built here.

Started from `0`, sweep `t + 1` lies above the Jacobi value `b A⁽ᵗ⁾` and below every pre-fixed
point, so if `A⁽ᴷ⁾ = A⁽ᴷ⁺¹⁾` the sweeps equal `b A*` from sweep `K + 1` on. For the book's data in
Theorem 5 (i) (a unit row `b = eⱼ`, a sweep starting at `j`, and `A j j = 0`) one sweep already
reaches `b A⁽¹⁾`, which gives the book's bound of `K` sweeps for `K ≥ 1`. The book's printed
proof compares with Jacobi started from `0` and only supports `K + 1` sweeps; the first-sweep
argument is added here. At `K = 0` the book's statement fails (sweep `0` is `0`, not `eⱼ`), hence
`max K 1`. The general `K + 1` is sharp: with the single arc `1 → 0`, `b = e₁` and order
`[0, 1]`, `A⁽²⁾ = A⁽¹⁾` and one sweep gives `e₁`, not `e₀ + e₁`.

The book splits `A = L + U` and assumes a zero diagonal; here each update uses the current value
of every component, including its own, and the sweep order is any list of indices that visits
every index (repetitions allowed). The second half of Theorem 5 (i) (if the iterates have not
stabilized after `K` sweeps then `A⁽ᴷ⁾ ≠ A*`) is the contrapositive of the main result for
`K ≥ 1` and fails at `K = 0` (with `A = 0`, `A* = A⁽⁰⁾` but sweep `1` differs from sweep `0`); it
is not stated separately. The stopping rule `y^{t+1} = y^t` itself is not modelled: the results
are about the values of the iterates. The variant with a quasi-invertible diagonal and Theorem 5
(ii) are not treated.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.gaussSeidelSweep`: one sweep in the order `l`.
* `Cslib.Algorithms.ShortestPaths.gaussSeidelIter`: the sweeps started from `0`.

## Main results

* `Cslib.Algorithms.ShortestPaths.vecMul_partialStar_le_gaussSeidelIter`: sweep `t + 1` lies above
  the Jacobi value `b A⁽ᵗ⁾`.
* `Cslib.Algorithms.ShortestPaths.gaussSeidelIter_le`: the sweeps stay below every `z` with
  `z A + b ≤ z`, in particular below `b A*`.
* `Cslib.Algorithms.ShortestPaths.gaussSeidelIter_eq_of_ge`: if `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾`, every sweep from
  `K + 1` on equals `b A⁽ᴷ⁾`.
* `Cslib.Algorithms.ShortestPaths.gaussSeidelIter_single_eq_of_ge` ([GondranMinoux2008],
  Chapter 4, Theorem 5 (i)): for a unit row `b = eⱼ`, an order starting at `j` and `A j j = 0`,
  every sweep from `max K 1` on equals `eⱼ A⁽ᴷ⁾`.

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Finset Matrix

namespace Cslib.Algorithms.ShortestPaths

variable {V S : Type*} [Fintype V] [DecidableEq V] [Semiring S]

/-- One generalized Gauss–Seidel sweep for `z = z A + b`: for `j` in the order `l`, replace
`z j` by `b j + (z A) j`, using the current values ([GondranMinoux2008], Chapter 4,
Algorithm 2). -/
@[expose] def gaussSeidelSweep (A : Matrix V V S) (b : V → S) (l : List V) (y : V → S) : V → S :=
  l.foldl (fun w j => Function.update w j (b j + (w ᵥ* A) j)) y

/-- The generalized Gauss–Seidel iterates, started from `0`. -/
def gaussSeidelIter (A : Matrix V V S) (b : V → S) (l : List V) : ℕ → V → S
  | 0 => 0
  | t + 1 => gaussSeidelSweep A b l (gaussSeidelIter A b l t)

@[simp] theorem gaussSeidelIter_zero (A : Matrix V V S) (b : V → S) (l : List V) :
    gaussSeidelIter A b l 0 = 0 := by
  rw [gaussSeidelIter]

theorem gaussSeidelIter_succ (A : Matrix V V S) (b : V → S) (l : List V) (t : ℕ) :
    gaussSeidelIter A b l (t + 1) = gaussSeidelSweep A b l (gaussSeidelIter A b l t) := by
  rw [gaussSeidelIter]

section Preorder

variable [Preorder S] [CanonicallyOrderedAdd S]

omit [DecidableEq V] in
/-- `x ↦ x A` is monotone, entrywise. -/
private theorem vecMul_apply_mono {x y : V → S} (M : Matrix V V S) (h : ∀ i, x i ≤ y i)
    (j : V) : (x ᵥ* M) j ≤ (y ᵥ* M) j :=
  Finset.sum_le_sum fun i _ => by
    obtain ⟨d, hd⟩ := exists_add_of_le (h i)
    rw [hd, add_mul]
    exact le_self_add

omit [Preorder S] [CanonicallyOrderedAdd S] in
private theorem gaussSeidelSweep_cons (A : Matrix V V S) (b y : V → S) (j : V) (l : List V) :
    gaussSeidelSweep A b (j :: l) y =
      gaussSeidelSweep A b l (Function.update y j (b j + (y ᵥ* A) j)) := rfl

omit [Preorder S] [CanonicallyOrderedAdd S] in
/-- The Jacobi step: `b A⁽ᵗ⁺¹⁾ = (b A⁽ᵗ⁾) A + b`. -/
private theorem vecMul_partialStar_succ (A : Matrix V V S) (b : V → S) (t : ℕ) :
    b ᵥ* partialStar A (t + 1) = (b ᵥ* partialStar A t) ᵥ* A + b := by
  rw [partialStar_succ', vecMul_add, vecMul_one, vecMul_vecMul, add_comm]

/-- A sweep keeps every component below a pre-fixed point `z` (`z A + b ≤ z`). -/
private theorem gaussSeidelSweep_le {A : Matrix V V S} {b z : V → S}
    (hz : ∀ j, (z ᵥ* A) j + b j ≤ z j) :
    ∀ (l : List V) (y : V → S), (∀ i, y i ≤ z i) → ∀ i, gaussSeidelSweep A b l y i ≤ z i
  | [], _, hy => hy
  | j :: l, y, hy => by
    rw [gaussSeidelSweep_cons]
    refine gaussSeidelSweep_le hz l _ fun i => ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, add_comm]
      exact (add_le_add_left (vecMul_apply_mono A hy i) _).trans (hz i)
    · rw [Function.update_of_ne hij]
      exact hy i

/-- A sweep from above `ŷ` stays above `ŷ`, and every index it visits, or that was already above
the Jacobi step `ŷ A + b`, ends above `ŷ A + b`. -/
private theorem le_gaussSeidelSweep {A : Matrix V V S} {b ŷ : V → S}
    (hmono : ∀ i, ŷ i ≤ (ŷ ᵥ* A) i + b i) :
    ∀ (l : List V) (y : V → S), (∀ i, ŷ i ≤ y i) →
      (∀ i, ŷ i ≤ gaussSeidelSweep A b l y i) ∧
      ∀ i, (i ∈ l ∨ (ŷ ᵥ* A) i + b i ≤ y i) → (ŷ ᵥ* A) i + b i ≤ gaussSeidelSweep A b l y i
  | [], _, hy => ⟨hy, fun _ hi => hi.resolve_left List.not_mem_nil⟩
  | j :: l, y, hy => by
    rw [gaussSeidelSweep_cons]
    set y₁ := Function.update y j (b j + (y ᵥ* A) j)
    have hj : (ŷ ᵥ* A) j + b j ≤ y₁ j := by
      simp only [y₁, Function.update_self]
      rw [add_comm]
      exact add_le_add_right (vecMul_apply_mono A hy j) _
    have hy₁ : ∀ i, ŷ i ≤ y₁ i := fun i => by
      rcases eq_or_ne i j with rfl | hij
      · exact (hmono i).trans hj
      · simp only [y₁, Function.update_of_ne hij]; exact hy i
    obtain ⟨h1, h2⟩ := le_gaussSeidelSweep hmono l y₁ hy₁
    refine ⟨h1, fun i hi => h2 i ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inr hj
    · rcases hi with hi | hi
      · exact Or.inl ((List.mem_cons.mp hi).resolve_left hij)
      · right; simp only [y₁, Function.update_of_ne hij]; exact hi

/-- One sweep from above the Jacobi value `b A⁽ᵗ⁾` ends above `b A⁽ᵗ⁺¹⁾`. -/
private theorem vecMul_partialStar_succ_le_sweep {A : Matrix V V S} {b y : V → S} {l : List V}
    (hl : ∀ j, j ∈ l) {t : ℕ} (hy : ∀ i, (b ᵥ* partialStar A t) i ≤ y i) (i : V) :
    (b ᵥ* partialStar A (t + 1)) i ≤ gaussSeidelSweep A b l y i := by
  have hmono : ∀ i, (b ᵥ* partialStar A t) i ≤ ((b ᵥ* partialStar A t) ᵥ* A) i + b i := by
    intro i
    rw [← Pi.add_apply, ← vecMul_partialStar_succ, partialStar_succ_eq_add_pow, vecMul_add]
    exact le_self_add
  rw [vecMul_partialStar_succ]
  exact (le_gaussSeidelSweep hmono l y hy).2 i (Or.inl (hl i))

/-- **Gauss–Seidel dominates Jacobi** (proof of [GondranMinoux2008], Chapter 4, Theorem 5 (i)):
if the sweep order visits every index, sweep `t + 1` from `0` lies above `b A⁽ᵗ⁾`, the Jacobi
iterate `t + 1` from `0`. -/
theorem vecMul_partialStar_le_gaussSeidelIter (A : Matrix V V S) (b : V → S) {l : List V}
    (hl : ∀ j, j ∈ l) (t : ℕ) (i : V) :
    (b ᵥ* partialStar A t) i ≤ gaussSeidelIter A b l (t + 1) i := by
  induction t generalizing i with
  | zero =>
    have h := (le_gaussSeidelSweep (ŷ := 0) (A := A) (b := b) (fun i => zero_le) l 0
      fun _ => le_rfl).2 i (Or.inl (hl i))
    simpa [gaussSeidelIter] using h
  | succ t ih => exact vecMul_partialStar_succ_le_sweep hl ih i

/-- The Gauss–Seidel iterates stay below every pre-fixed point `z`, in particular below `b A*`
(`Cslib.Algorithms.ShortestPaths.vecMul_partialStar_apply_le`). -/
theorem gaussSeidelIter_le {A : Matrix V V S} {b z : V → S} (hz : ∀ j, (z ᵥ* A) j + b j ≤ z j)
    (l : List V) (t : ℕ) (i : V) : gaussSeidelIter A b l t i ≤ z i := by
  induction t generalizing i with
  | zero => exact zero_le
  | succ t ih => exact gaussSeidelSweep_le hz l _ ih i

/-- For a unit row `b = eⱼ`, a sweep starting at `j` and `A j j = 0`, the first sweep already
lies above `b A⁽¹⁾`. -/
private theorem vecMul_partialStar_one_le_gaussSeidelIter_single {A : Matrix V V S} {j : V}
    (hjj : A j j = 0) {l : List V} (hl : ∀ i, i ∈ j :: l) (i : V) :
    (Pi.single j 1 ᵥ* partialStar A 1) i ≤ gaussSeidelIter A (Pi.single j 1) (j :: l) 1 i := by
  set b : V → S := Pi.single j 1
  have hy₁ : Function.update (0 : V → S) j (b j + ((0 : V → S) ᵥ* A) j) = b := by
    funext k
    rcases eq_or_ne k j with rfl | hk
    · simp [b]
    · simp [b, hk]
  have hmono : ∀ i, b i ≤ (b ᵥ* A) i + b i := fun _ => le_add_self
  have h := (le_gaussSeidelSweep hmono l b fun _ => le_rfl).2 i
  rw [vecMul_partialStar_succ, partialStar_zero, vecMul_one]
  simp only [gaussSeidelIter, gaussSeidelSweep_cons, hy₁]
  refine h ?_
  rcases List.mem_cons.mp (hl i) with rfl | hi
  · right
    simp [b, vecMul, dotProduct, Pi.single_apply, hjj]
  · exact Or.inl hi

end Preorder

section PartialOrder

variable [PartialOrder S] [CanonicallyOrderedAdd S]

/-- Under `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾`, an iterate that lies above `b A⁽ᵗ⁾` for some `t ≥ K` equals `b A⁽ᴷ⁾`. -/
private theorem gaussSeidelIter_eq_of_le {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) {b : V → S} {l : List V} {s t : ℕ}
    (ht : K ≤ t) (hle : ∀ i, (b ᵥ* partialStar A t) i ≤ gaussSeidelIter A b l s i) :
    gaussSeidelIter A b l s = b ᵥ* partialStar A K := by
  have hfix : b ᵥ* partialStar A K = (b ᵥ* partialStar A K) ᵥ* A + b := by
    rw [← vecMul_partialStar_succ, h]
  funext i
  refine le_antisymm (gaussSeidelIter_le (fun j => (congrFun hfix j).ge) l _ i) ?_
  rw [← partialStar_eq_of_succ_eq h ht]
  exact hle i

/-- **Finite convergence of Gauss–Seidel**: if `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾` and the sweep order visits every
index, every Gauss–Seidel iterate from sweep `K + 1` on equals `b A*`. -/
theorem gaussSeidelIter_eq_of_ge {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) (b : V → S) {l : List V} (hl : ∀ j, j ∈ l)
    {t : ℕ} (ht : K + 1 ≤ t) : gaussSeidelIter A b l t = b ᵥ* partialStar A K := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact gaussSeidelIter_eq_of_le h (t := s + K) (by omega)
    (vecMul_partialStar_le_gaussSeidelIter A b hl (s + K))

/-- **Finite convergence of Gauss–Seidel** ([GondranMinoux2008], Chapter 4, Theorem 5 (i)): for
the unit row `b = eⱼ`, a sweep order starting at `j` and visiting every index, and `A j j = 0`,
if `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾` then every iterate from sweep `max K 1` on is row `j` of `A⁽ᴷ⁾`. -/
theorem gaussSeidelIter_single_eq_of_ge {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) {j : V} (hjj : A j j = 0) {l : List V}
    (hl : ∀ i, i ∈ j :: l) {t : ℕ} (hKt : K ≤ t) (ht : 1 ≤ t) :
    gaussSeidelIter A (Pi.single j 1) (j :: l) t = Pi.single j 1 ᵥ* partialStar A K := by
  refine gaussSeidelIter_eq_of_le h hKt ?_
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear hKt ht
  induction s with
  | zero => exact vecMul_partialStar_one_le_gaussSeidelIter_single hjj hl
  | succ s ih => exact vecMul_partialStar_succ_le_sweep hl ih

end PartialOrder

/-! ### A witness

Over `ℕ` with the arc `0 → 1`, one sweep in the order `[0, 1]` already gives `b A* = (1, 1)`,
while one Jacobi step from `0` gives `b = (1, 0)`. -/

private example :
    gaussSeidelIter (Matrix.of ![![0, 1], ![0, 0]]) ![1, 0] [0, 1] 1 = ![(1 : ℕ), 1] := by
  ext i
  fin_cases i <;>
    simp [gaussSeidelIter, gaussSeidelSweep, vecMul, dotProduct, Fin.sum_univ_two,
      Function.update]

/-- The bound `K + 1` of `gaussSeidelIter_eq_of_ge` is sharp: with the arc `1 → 0`, `b = e₁` and
order `[0, 1]`, `A⁽²⁾ = A⁽¹⁾` (so `K = 1`), but one sweep gives `e₁`, not `b A⁽¹⁾ = e₀ + e₁`. -/
private example :
    let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![0, 0], ![1, 0]]
    partialStar A 2 = partialStar A 1 ∧ gaussSeidelIter A ![0, 1] [0, 1] 1 = ![0, 1] ∧
      ![0, 1] ᵥ* partialStar A 1 = ![1, 1] := by
  intro A
  have hA2 : A ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : partialStar A 1 = 1 + A := by
    rw [partialStar_succ_eq_add_pow, partialStar_zero, pow_one]
  refine ⟨by rw [partialStar_succ_eq_add_pow, hA2, add_zero], ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [A, gaussSeidelIter, gaussSeidelSweep, vecMul, dotProduct, Fin.sum_univ_two,
        Function.update]
  · rw [h1]
    ext i
    fin_cases i <;> simp [A, vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

end Cslib.Algorithms.ShortestPaths
