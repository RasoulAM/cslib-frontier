/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Semiring
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Defs

/-!
# The quasi-inverse of a matrix over a semiring

Let `A` be a square matrix over a semiring `S`, not necessarily commutative or idempotent. Its
partial sums `A⁽ᵏ⁾ = I + A + ⋯ + Aᵏ` (`partialStar A k`) sum the weights of the walks with at most
`k` arcs in the weighted digraph of `A`. When they stabilize, `A⁽ᴷ⁾ = A⁽ᴷ⁺¹⁾`, their value is the
*quasi-inverse* `A*` of Gondran and Minoux ([GondranMinoux2008], Chapter 4, Definition 3.1.2),
the algebraic path matrix: over `(ℝ ∪ {+∞}, min, +)` with no negative cycle its entries are
shortest-path lengths. Definition 3.1.2 takes `A*` as a limit; only finite stabilization is
formalized here.

The quasi-inverse solves the linear systems `Y = Y A + B` and `Z = A Z + B`, and in a canonically
ordered semiring (a dioid) it gives the least solutions. Mathlib's `MinTropical R` carries the
order dual to its canonical one (see `IsAddIdempotent`), so there "least" in the canonical order
reads as "greatest" in `MinTropical`'s own order: the minimality results below are stated for
`CanonicallyOrderedAdd` and do not apply to `MinTropical` as instantiated. The generalized
Jacobi iteration `Y_{t+1} = Y_t A + B`, which is Bellman's algorithm over `(min, +)`, computes
`B A⁽ᵗ⁾`.

This module covers part of [GondranMinoux2008], Chapter 4, §3–4.1. Theorem 1 (no 0-absorbing
circuit) holds over any semiring (`partialStar_eq_of_absorbs_circuits`), with absorption
required of every nonempty closed walk. Property 3.2.3, Theorem 2 (commutative,
p-absorbing circuits), Theorem 4 (ii) (topological dioids) and Proposition 4.1.1 (complexity) are
not formalized. For ω-continuous semirings, the star of a matrix is
`Cslib.Automata.Weighted.matrixFullStar`.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.partialStar`: the partial sum `A⁽ᵏ⁾ = ∑_{i ≤ k} Aⁱ`.
* `Cslib.Algorithms.ShortestPaths.jacobiIter`: the generalized Jacobi iterates
  `Y₀ = B`, `Y_{t+1} = Y_t A + B`.

## Main results

* `Cslib.Algorithms.ShortestPaths.partialStar_apply_eq_sum_walksLe`: `A⁽ᵏ⁾ i j` is the sum of the
  weights of the walks from `i` to `j` with at most `k` arcs (Property 3.2.1 (ii)).
* `Cslib.Algorithms.ShortestPaths.partialStar_eq_one_add_pow`: over an idempotent semiring,
  `A⁽ᵏ⁾ = (I + A)ᵏ` (Proposition 3.1.1).
* `Cslib.Algorithms.ShortestPaths.partialStar_eq_of_succ_eq`: once `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾`, the sequence
  is constant from `K` on.
* `Cslib.Algorithms.ShortestPaths.partialStar_eq_of_absorbs_circuits`: without 0-absorbing
  circuits the sequence is constant from `n - 1` on, `n = card V` (Theorem 1).
* `Cslib.Algorithms.ShortestPaths.partialStar_eq_one_add_mul` and
  `Cslib.Algorithms.ShortestPaths.partialStar_eq_one_add_mul_self`: the stable value satisfies
  `A* = I + A A* = I + A* A` (equation (11)).
* `Cslib.Algorithms.ShortestPaths.partialStar_eq_of_nilpotent`: if every product of `p + 1`
  entries of `A` vanishes, then `A⁽ᵏ⁾ = A⁽ᵖ⁾` for `k ≥ p` (Theorem 3, Minoux 1976).
* `Cslib.Algorithms.ShortestPaths.mul_partialStar_eq` and
  `Cslib.Algorithms.ShortestPaths.partialStar_mul_eq`: in any semiring, `B A*` and `A* B` solve
  `Y = Y A + B` and `Z = A Z + B` (Property 3.4.1).
* `Cslib.Algorithms.ShortestPaths.mul_partialStar_isLeast` and
  `Cslib.Algorithms.ShortestPaths.partialStar_mul_isLeast`: in a canonically ordered semiring,
  `B A*` and `A* B` are the least solutions of `Y = Y A + B` and `Z = A Z + B`
  (Properties 3.4.1 and 3.4.2).
* `Cslib.Algorithms.ShortestPaths.mul_partialStar_apply_le`,
  `Cslib.Algorithms.ShortestPaths.partialStar_mul_apply_le` and the row-vector form
  `Cslib.Algorithms.ShortestPaths.vecMul_partialStar_apply_le`: `B A⁽ᵏ⁾` lies below every `Y`
  with `Y A + B ≤ Y`, and `A⁽ᵏ⁾ B` below every `Z` with `A Z + B ≤ Z`, entrywise.
* `Cslib.Algorithms.ShortestPaths.jacobiIter_eq` and
  `Cslib.Algorithms.ShortestPaths.jacobiIter_succ_eq_of_ge`: the Jacobi iterates are `B A⁽ᵗ⁾`, and
  they are constant from `K` on when `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾` (Theorem 4 (i)).
* `Cslib.Algorithms.ShortestPaths.jacobiIter_eq_mul_partialStar_of_succ_eq`: if `A*` exists, the
  first iterate with `Y_{t+1} = Y_t`, where Algorithm 1 stops, is already `B A*` (Theorem 4 (i)).

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Finset

namespace Cslib.Algorithms.ShortestPaths

variable {V S : Type*} [Fintype V] [DecidableEq V] [Semiring S]

/-- The partial sum `A⁽ᵏ⁾ = I + A + ⋯ + Aᵏ` of the quasi-inverse of `A`
([GondranMinoux2008], Chapter 4, §3.1). -/
def partialStar (A : Matrix V V S) (k : ℕ) : Matrix V V S :=
  ∑ i ∈ range (k + 1), A ^ i

theorem partialStar_def (A : Matrix V V S) (k : ℕ) :
    partialStar A k = ∑ i ∈ range (k + 1), A ^ i := by
  simp only [partialStar]

@[simp] theorem partialStar_zero (A : Matrix V V S) : partialStar A 0 = 1 := by
  simp [partialStar]

/-- `A⁽ᵏ⁺¹⁾ = A⁽ᵏ⁾ + Aᵏ⁺¹`. -/
theorem partialStar_succ_eq_add_pow (A : Matrix V V S) (k : ℕ) :
    partialStar A (k + 1) = partialStar A k + A ^ (k + 1) :=
  sum_range_succ _ _

/-- `A⁽ᵏ⁺¹⁾ = I + A A⁽ᵏ⁾`. -/
theorem partialStar_succ (A : Matrix V V S) (k : ℕ) :
    partialStar A (k + 1) = 1 + A * partialStar A k := by
  rw [partialStar, sum_range_succ', partialStar, mul_sum, add_comm, pow_zero]
  simp only [pow_succ']

/-- `A⁽ᵏ⁺¹⁾ = I + A⁽ᵏ⁾ A`. -/
theorem partialStar_succ' (A : Matrix V V S) (k : ℕ) :
    partialStar A (k + 1) = 1 + partialStar A k * A := by
  rw [partialStar, sum_range_succ', partialStar, sum_mul, add_comm, pow_zero]
  simp only [pow_succ]

/-- **Walk sums** ([GondranMinoux2008], Chapter 4, Property 3.2.1 (ii)): over any semiring,
`A⁽ᵏ⁾ i j` is the sum of the weights of the walks from `i` to `j` with at most `k` arcs. -/
theorem partialStar_apply_eq_sum_walksLe (A : Matrix V V S) (k : ℕ) (i j : V) :
    partialStar A k i j = ∑ l ∈ walksLe k i j, walkWeight A i l := by
  have hwalks : walksLe k i j = (range (k + 1)).biUnion fun m => walksOfLen m i j := by
    ext l
    simp only [mem_walksLe, mem_biUnion, mem_range, mem_walksOfLen, Nat.lt_succ_iff]
    exact ⟨fun ⟨hl, hlast⟩ => ⟨l.length, hl, rfl, hlast⟩,
      fun ⟨_, hm, hl, hlast⟩ => ⟨hl ▸ hm, hlast⟩⟩
  rw [partialStar, Matrix.sum_apply, hwalks, sum_biUnion]
  · exact sum_congr rfl fun m _ => pow_apply_eq_sum_walksOfLen A m i j
  · intro m _ m' _ hmm'
    refine Finset.disjoint_left.mpr fun l hl hl' => hmm' ?_
    rw [(mem_walksOfLen.mp hl).1.symm, (mem_walksOfLen.mp hl').1]

/-- Over an idempotent semiring the binomial coefficients collapse, so `A⁽ᵏ⁾ = (I + A)ᵏ`
([GondranMinoux2008], Chapter 4, Proposition 3.1.1). -/
theorem partialStar_eq_one_add_pow [IsAddIdempotent S] (A : Matrix V V S) (k : ℕ) :
    partialStar A k = (1 + A) ^ k := by
  ext i j
  rw [partialStar_apply_eq_sum_walksLe, one_add_pow_apply_eq_sum_walksLe]

/-- Once `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾`, the partial sums are constant from `K` on: the quasi-inverse exists
and equals `A⁽ᴷ⁾`. -/
theorem partialStar_eq_of_succ_eq {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) {k : ℕ} (hk : K ≤ k) :
    partialStar A k = partialStar A K := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hKk ih => rw [partialStar_succ, ih, ← partialStar_succ, h]

/-- **Theorem 1** ([GondranMinoux2008], Chapter 4, §3.3, Carré et al. 1971; Gondran 1973): over
any semiring, if `1 + w(γ) = 1` for the weight of every nonempty closed walk `γ` (no 0-absorbing
circuit), the partial sums are constant from `n - 1` on, `n = card V`, so `A* = A⁽ⁿ⁻¹⁾` exists.
Neither commutativity nor idempotence is needed. -/
theorem partialStar_eq_of_absorbs_circuits {A : Matrix V V S}
    (hA : ∀ (u : V) (c : List V), c ≠ [] → c.getLastD u = u → 1 + walkWeight A u c = 1)
    {k : ℕ} (hk : Fintype.card V - 1 ≤ k) :
    partialStar A k = partialStar A (Fintype.card V - 1) := by
  refine partialStar_eq_of_succ_eq ?_ hk
  ext i j
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨i⟩
  rw [partialStar_succ_eq_add_pow, Matrix.add_apply, partialStar_apply_eq_sum_walksLe,
    Nat.sub_add_cancel hpos, pow_apply_eq_sum_walksOfLen]
  exact sum_walksLe_add_sum_walksOfLen_card hA i j

/-- The stable value satisfies `A* = I + A A*` ([GondranMinoux2008], Chapter 4, (11)). -/
theorem partialStar_eq_one_add_mul {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) :
    partialStar A K = 1 + A * partialStar A K := by
  rw [← partialStar_succ, h]

/-- The stable value satisfies `A* = I + A* A` ([GondranMinoux2008], Chapter 4, (11)). -/
theorem partialStar_eq_one_add_mul_self {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) :
    partialStar A K = 1 + partialStar A K * A := by
  rw [← partialStar_succ', h]

omit [Fintype V] [DecidableEq V] in
/-- A product of entries of `A` whose first factors already multiply to `0` along a walk is `0`:
the walk weight of a walk whose arcs, together with `pre`, number at least `p + 1` vanishes. -/
private theorem prod_mul_walkWeight_eq_zero {A : Matrix V V S} {p : ℕ}
    (hA : ∀ l : List S, l.length = p + 1 → (∀ x ∈ l, ∃ i j, A i j = x) → l.prod = 0) :
    ∀ (l : List V) (i : V) (pre : List S), (∀ x ∈ pre, ∃ i j, A i j = x) →
      p + 1 ≤ pre.length + l.length → pre.prod * walkWeight A i l = 0
  | [], _, pre, hpre, hlen => by
    rw [List.length_nil, add_zero] at hlen
    rw [← List.prod_take_mul_prod_drop pre (p + 1), hA _ (List.length_take_of_le hlen)
        fun x hx => hpre x (List.mem_of_mem_take hx)]
    simp
  | v :: l, i, pre, hpre, hlen => by
    have := prod_mul_walkWeight_eq_zero hA l v (pre ++ [A i v])
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hpre x hx
        · exact ⟨i, v, (List.mem_singleton.mp hx).symm⟩)
      (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
    rwa [List.prod_append, List.prod_singleton, mul_assoc, ← walkWeight_cons] at this

/-- **Nilpotent entries** ([GondranMinoux2008], Chapter 4, Theorem 3, Minoux 1976): if every
product of `p + 1` entries of `A`, taken in any order and with repetition, is `0`, then the
partial sums are constant from `p` on. Commutativity is not needed, and `p = 0` is allowed
(the book asks `p > 0`). -/
theorem partialStar_eq_of_nilpotent {A : Matrix V V S} {p : ℕ}
    (hA : ∀ l : List S, l.length = p + 1 → (∀ x ∈ l, ∃ i j, A i j = x) → l.prod = 0)
    {k : ℕ} (hk : p ≤ k) : partialStar A k = partialStar A p := by
  refine partialStar_eq_of_succ_eq ?_ hk
  suffices h0 : A ^ (p + 1) = 0 by rw [partialStar_succ_eq_add_pow, h0, add_zero]
  ext i j
  rw [pow_apply_eq_sum_walksOfLen, Matrix.zero_apply]
  refine sum_eq_zero fun l hl => ?_
  simpa using prod_mul_walkWeight_eq_zero hA l i [] (by simp)
    (by simp [(mem_walksOfLen.mp hl).1])

section Solutions

variable {m : Type*}

/-- `B A*` solves `Y = Y A + B` ([GondranMinoux2008], Chapter 4, Property 3.4.1 (i)). -/
theorem mul_partialStar_eq {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) (B : Matrix m V S) :
    B * partialStar A K = B * partialStar A K * A + B := by
  conv_lhs => rw [partialStar_eq_one_add_mul_self h]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, add_comm]

/-- `A* B` solves `Z = A Z + B` ([GondranMinoux2008], Chapter 4, Property 3.4.1 (ii)). -/
theorem partialStar_mul_eq {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) (B : Matrix V m S) :
    partialStar A K * B = A * (partialStar A K * B) + B := by
  conv_lhs => rw [partialStar_eq_one_add_mul h]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, add_comm]

variable [Preorder S] [CanonicallyOrderedAdd S]

open Matrix in
/-- In a canonically ordered semiring, every row vector `z` with `z A + b ≤ z` entrywise lies
above each `b A⁽ᵏ⁾`; with `A*` existing, `b A*` is therefore the least such `z`. -/
theorem vecMul_partialStar_apply_le {A : Matrix V V S} {b z : V → S}
    (hz : ∀ j, (z ᵥ* A) j + b j ≤ z j) (k : ℕ) (j : V) : (b ᵥ* partialStar A k) j ≤ z j := by
  induction k generalizing j with
  | zero => simpa using le_add_self.trans (hz j)
  | succ k ih =>
    rw [partialStar_succ', vecMul_add, vecMul_one, ← vecMul_vecMul, Pi.add_apply, add_comm]
    refine (add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _).trans (hz j)
    obtain ⟨d, hd⟩ := exists_add_of_le (ih i)
    rw [hd, add_mul]
    exact le_self_add

/-- In a canonically ordered semiring every `Y` with `Y A + B ≤ Y` entrywise lies above each
`B A⁽ᵏ⁾`, entrywise. -/
theorem mul_partialStar_apply_le {A : Matrix V V S} {B Y : Matrix m V S}
    (hY : ∀ i j, (Y * A) i j + B i j ≤ Y i j) (k : ℕ) (i : m) (j : V) :
    (B * partialStar A k) i j ≤ Y i j :=
  vecMul_partialStar_apply_le (b := B i) (z := Y i) (hY i) k j

/-- In a canonically ordered semiring every `Z` with `A Z + B ≤ Z` entrywise lies above each
`A⁽ᵏ⁾ B`, entrywise. -/
theorem partialStar_mul_apply_le {A : Matrix V V S} {B Z : Matrix V m S}
    (hZ : ∀ i j, (A * Z) i j + B i j ≤ Z i j) (k : ℕ) (i : V) (j : m) :
    (partialStar A k * B) i j ≤ Z i j := by
  induction k generalizing i with
  | zero => simpa using le_add_self.trans (hZ i j)
  | succ k ih =>
    rw [partialStar_succ, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.add_apply,
      add_comm]
    refine (add_le_add_left (Finset.sum_le_sum fun l _ => ?_) _).trans (hZ i j)
    obtain ⟨d, hd⟩ := exists_add_of_le (ih l)
    change A i l * _ ≤ A i l * Z l j
    rw [hd, mul_add]
    exact le_self_add

/-- **Least solution** ([GondranMinoux2008], Chapter 4, Properties 3.4.1 (i) and 3.4.2): in a
canonically ordered semiring, if `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾` then `B A⁽ᴷ⁾` solves `Y = Y A + B` and is
entrywise below every solution. -/
theorem mul_partialStar_isLeast {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) (B : Matrix m V S) :
    B * partialStar A K = B * partialStar A K * A + B ∧
      ∀ Y : Matrix m V S, Y = Y * A + B → ∀ i j, (B * partialStar A K) i j ≤ Y i j :=
  ⟨mul_partialStar_eq h B, fun _ hY =>
    mul_partialStar_apply_le (fun i j => (congrFun (congrFun hY i) j).ge) K⟩

/-- **Least solution** ([GondranMinoux2008], Chapter 4, Properties 3.4.1 (ii) and 3.4.2): in a
canonically ordered semiring, if `A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾` then `A⁽ᴷ⁾ B` solves `Z = A Z + B` and is
entrywise below every solution. -/
theorem partialStar_mul_isLeast {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) (B : Matrix V m S) :
    partialStar A K * B = A * (partialStar A K * B) + B ∧
      ∀ Z : Matrix V m S, Z = A * Z + B → ∀ i j, (partialStar A K * B) i j ≤ Z i j :=
  ⟨partialStar_mul_eq h B, fun _ hZ =>
    partialStar_mul_apply_le (fun i j => (congrFun (congrFun hZ i) j).ge) K⟩

end Solutions

section Jacobi

variable {m : Type*}

/-- The generalized Jacobi iterates for `Y = Y A + B` ([GondranMinoux2008], Chapter 4,
Algorithm 1): `Y₀ = B` and `Y_{t+1} = Y_t A + B`. Over `(min, +)` with `B` a unit row this is
Bellman's algorithm. -/
def jacobiIter (A : Matrix V V S) (B : Matrix m V S) : ℕ → Matrix m V S
  | 0 => B
  | t + 1 => jacobiIter A B t * A + B

omit [DecidableEq V] in
@[simp] theorem jacobiIter_zero (A : Matrix V V S) (B : Matrix m V S) : jacobiIter A B 0 = B := by
  rw [jacobiIter]

omit [DecidableEq V] in
theorem jacobiIter_succ (A : Matrix V V S) (B : Matrix m V S) (t : ℕ) :
    jacobiIter A B (t + 1) = jacobiIter A B t * A + B := by
  rw [jacobiIter]

/-- The Jacobi iterates are `Y_t = B A⁽ᵗ⁾` ([GondranMinoux2008], Chapter 4, proof of
Theorem 4). -/
theorem jacobiIter_eq (A : Matrix V V S) (B : Matrix m V S) (t : ℕ) :
    jacobiIter A B t = B * partialStar A t := by
  induction t with
  | zero => simp [jacobiIter]
  | succ t ih =>
    rw [jacobiIter, ih, partialStar_succ', Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc,
      add_comm]

/-- **Termination of the Jacobi iteration** ([GondranMinoux2008], Chapter 4, Theorem 4 (i)): if
`A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾`, then from iteration `K` on the iterates no longer change and equal `B A*`. The
book's remark that a change after step `K` shows `A* ≠ A⁽ᴷ⁾` is the contrapositive of the first
conjunct at `t = K`. -/
theorem jacobiIter_succ_eq_of_ge {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) (B : Matrix m V S) {t : ℕ} (ht : K ≤ t) :
    jacobiIter A B (t + 1) = jacobiIter A B t ∧ jacobiIter A B t = B * partialStar A K := by
  simp only [jacobiIter_eq, partialStar_eq_of_succ_eq h ht,
    partialStar_eq_of_succ_eq h (Nat.le_succ_of_le ht), and_self]

omit [DecidableEq V] in
/-- Once two consecutive Jacobi iterates agree, all later ones do. -/
theorem jacobiIter_eq_of_succ_eq {A : Matrix V V S} {B : Matrix m V S} {t : ℕ}
    (ht : jacobiIter A B (t + 1) = jacobiIter A B t) {s : ℕ} (hs : t ≤ s) :
    jacobiIter A B s = jacobiIter A B t := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s _ ih => rw [jacobiIter, ih, ← jacobiIter, ht]

/-- **The stopping rule of Algorithm 1** ([GondranMinoux2008], Chapter 4, Theorem 4 (i)): if
`A⁽ᴷ⁺¹⁾ = A⁽ᴷ⁾` and two consecutive iterates agree, `Y_{t+1} = Y_t`, then already `Y_t = B A*`,
even when `t < K`. -/
theorem jacobiIter_eq_mul_partialStar_of_succ_eq {A : Matrix V V S} {K : ℕ}
    (h : partialStar A (K + 1) = partialStar A K) {B : Matrix m V S} {t : ℕ}
    (ht : jacobiIter A B (t + 1) = jacobiIter A B t) :
    jacobiIter A B t = B * partialStar A K := by
  rw [← jacobiIter_eq_of_succ_eq ht (le_max_left t K), jacobiIter_eq,
    partialStar_eq_of_succ_eq h (le_max_right t K)]

end Jacobi

/-! ### A witness

Theorem 3 applies to a nonzero matrix: over `ZMod 4` every entry of the all-`2` matrix is `2`,
and a product of two entries is `4 = 0`, so its quasi-inverse is `I + A`. -/

private example :
    (Matrix.of fun _ _ => (2 : ZMod 4) : Matrix (Fin 2) (Fin 2) (ZMod 4)) ≠ 0 ∧
      ∀ k, 1 ≤ k → partialStar (Matrix.of fun _ _ => (2 : ZMod 4) : Matrix (Fin 2) (Fin 2) _) k =
        partialStar (Matrix.of fun _ _ => (2 : ZMod 4)) 1 := by
  refine ⟨fun h => absurd (by simpa using congrFun (congrFun h 0) 0) (by decide), fun k hk => ?_⟩
  refine partialStar_eq_of_nilpotent (fun l hl hmem => ?_) hk
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
  obtain ⟨_, _, hx⟩ := hmem x (by simp)
  obtain ⟨_, _, hy⟩ := hmem y (by simp)
  simp only [Matrix.of_apply] at hx hy
  subst hx hy
  decide

end Cslib.Algorithms.ShortestPaths
