/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.QuasiInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel

/-!
# The generalized Dijkstra algorithm in selective dioids

Let `S` be a semiring whose canonical order is a partial order (`CanonicallyOrderedAdd`) and in
which `1` is the largest element (`∀ a, a ≤ 1`); addition is then idempotent. Gondran and Minoux
([GondranMinoux2008], Chapter 4, §4.3) show that in a *selective* such dioid (`a + b ∈ {a, b}`)
the least solution `b A*` of the row system `z = z A + b` can be computed greedily: a largest
component of `b` is already final, and removing that index leaves a system of the same kind.
The book assumes selectivity throughout §4.3; that a largest component is final
(`vecMul_partialStar_apply_eq_of_le`, `vecMul_partialStar_dijkstraRelax`) is proved here from
`∀ a, a ≤ 1` alone, a generalization. Selectivity is used only so that a largest unsettled
label always exists. Algorithm 3 starts from the unit row `e_r`; here `b` is any row. As the book
notes, over `(ℝ≥0 ∪ {+∞}, min, +)`, where `0` is the largest element of the canonical order,
this is Dijkstra's algorithm; no such instance is constructed here. The ideals of a field give a
witness (the Boolean semiring of reachability). Given `∀ a, a ≤ 1`, selectivity is equivalent
to the canonical order being total; it is stated as the book's `a + b ∈ {a, b}`.

The book's `T` is the set of unsettled indices; here `T` is the set of settled ones. The book
lets step (b1) settle any index with a largest label. `dijkstraFrom` fixes one such index by
choice, so its correctness theorems are about that run; the step it relies on,
`vecMul_partialStar_dijkstraRelax`, holds for every largest index.

Indices that have been settled are handled by masking: `dijkstraMask T A` zeroes the rows and
columns of `A` indexed by `T`, so those components of the system are fixed to their right-hand
side. In such a dioid every matrix is stable at `card V - 1` (Theorem 1 of the same chapter,
`Cslib.Algorithms.ShortestPaths.partialStar_eq_of_absorbs_circuits`), so no existence hypothesis
is needed. Mathlib's `MinTropical R` carries the order dual to its canonical one and is
not an instance of the hypotheses here. The algorithm is a noncomputable functional
specification; its running time (Proposition 4.3.1) is not treated.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.dijkstraMask`: `A` with the rows and columns in `T` set to `0`.
* `Cslib.Algorithms.ShortestPaths.dijkstraRelax`: settle `u` and relax its out-arcs,
  `b j ↦ b j + b u * A u j` for the unsettled `j`.
* `Cslib.Algorithms.ShortestPaths.dijkstraFrom`: from a settled set, settle a largest unsettled
  component, relax, and repeat until every index is settled ([GondranMinoux2008], Chapter 4,
  Algorithm 3).
* `Cslib.Algorithms.ShortestPaths.generalizedDijkstra`: `dijkstraFrom` with nothing settled.

## Main results

* `Cslib.Algorithms.ShortestPaths.vecMul_partialStar_apply_eq_of_le`: a largest component of `b`
  is final, `(b A*) u = b u` ([GondranMinoux2008], Chapter 4, Theorem 6).
* `Cslib.Algorithms.ShortestPaths.vecMul_partialStar_dijkstraRelax`: settling a largest
  component and relaxing leaves the least solution unchanged (the reduction in the proof of
  Theorem 6).
* `Cslib.Algorithms.ShortestPaths.dijkstraFrom_eq` and
  `Cslib.Algorithms.ShortestPaths.generalizedDijkstra_eq`: in a selective dioid with `1` largest,
  the algorithm returns `b A*`.
* `Cslib.Algorithms.ShortestPaths.generalizedDijkstra_isLeast`: the output is the least solution
  of `z = z A + b`.

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Finset Matrix

namespace Cslib.Algorithms.ShortestPaths

variable {V S : Type*}

/-! ### Order facts in idempotent canonically ordered semirings -/

section Order

variable [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S]

private theorem add_eq_right_of_le [IsAddIdempotent S] {a x : S} (h : a ≤ x) : a + x = x := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [← add_assoc, IsAddIdempotent.add_idem]

private theorem add_le_of_le_of_le [IsAddIdempotent S] {a b x : S} (ha : a ≤ x) (hb : b ≤ x) :
    a + b ≤ x := by
  have : a + b + x = x := by rw [add_assoc, add_eq_right_of_le hb, add_eq_right_of_le ha]
  rw [← this]
  exact le_self_add

private theorem sum_le_of_forall_le [IsAddIdempotent S] {ι : Type*} {s : Finset ι} {f : ι → S}
    {x : S} (h : ∀ i ∈ s, f i ≤ x) : ∑ i ∈ s, f i ≤ x :=
  Finset.sum_induction f (· ≤ x) (fun _ _ => add_le_of_le_of_le) zero_le h

/-- If `1` is the largest element, addition is idempotent: `a + a = a (1 + 1) = a`. -/
private theorem isAddIdempotent_of_le_one (hone : ∀ a : S, a ≤ 1) : IsAddIdempotent S where
  add_idem a := by
    have h : (1 : S) + 1 = 1 := le_antisymm (hone _) le_self_add
    calc a + a = a * (1 + 1) := by rw [mul_add, mul_one]
      _ = a := by rw [h, mul_one]

omit [PartialOrder S] [CanonicallyOrderedAdd S] in
/-- In a selective semiring, a nonempty finite sum is attained by one of its terms. -/
private theorem exists_eq_sum (hsel : ∀ a b : S, a + b = a ∨ a + b = b) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → S) : ∃ u ∈ s, f u = ∑ i ∈ s, f i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, mem_singleton_self a, by simp⟩
  | cons a s ha _ ih =>
    obtain ⟨u, hu, hsum⟩ := ih
    rw [sum_cons, ← hsum]
    rcases hsel (f a) (f u) with h | h
    · exact ⟨a, mem_cons_self a s, h.symm⟩
    · exact ⟨u, mem_cons_of_mem hu, h.symm⟩

end Order

/-! ### Dioids in which `1` is the largest element -/

section TopOne

variable [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S]

/-- When `1` is the largest element, every matrix absorbs its circuits. -/
theorem cycleAbsorbed_of_le_one {V : Type*} (hone : ∀ a : S, a ≤ 1) (M : Matrix V V S) :
    CycleAbsorbed M := fun _ _ _ => le_antisymm (hone _) le_self_add

variable [Fintype V] [DecidableEq V]

/-- When `1` is the largest element, every matrix is stable at `card V - 1`. -/
private theorem partialStar_succ_card_sub_one (hone : ∀ a : S, a ≤ 1) (M : Matrix V V S) :
    partialStar M (Fintype.card V - 1 + 1) = partialStar M (Fintype.card V - 1) :=
  partialStar_eq_of_absorbs_circuits (fun u c _ hcu => cycleAbsorbed_of_le_one hone M u c hcu)
    (Nat.le_succ _)

/-- In a canonically ordered semiring, `b ≤ b A⁽ᵏ⁾` entrywise. -/
private theorem le_vecMul_partialStar_apply (A : Matrix V V S)
    (b : V → S) (k : ℕ) (j : V) : b j ≤ (b ᵥ* partialStar A k) j := by
  cases k with
  | zero => simp
  | succ k =>
    rw [partialStar_succ', Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply]
    exact le_self_add

/-- `A` with the rows and columns indexed by the settled set `T` replaced by `0`. -/
@[expose] def dijkstraMask (T : Finset V) (A : Matrix V V S) : Matrix V V S :=
  Matrix.of fun i j => if i ∈ T ∨ j ∈ T then 0 else A i j

omit [Fintype V] [PartialOrder S] [CanonicallyOrderedAdd S] in
@[simp] theorem dijkstraMask_apply (T : Finset V) (A : Matrix V V S) (i j : V) :
    dijkstraMask T A i j = if i ∈ T ∨ j ∈ T then 0 else A i j := rfl

omit [PartialOrder S] [CanonicallyOrderedAdd S] in
/-- A settled row of `A⁽ᵏ⁾` is a row of the identity. -/
theorem partialStar_dijkstraMask_apply_of_mem {T : Finset V} (A : Matrix V V S) {i : V}
    (hi : i ∈ T) (k : ℕ) (j : V) :
    partialStar (dijkstraMask T A) k i j = (1 : Matrix V V S) i j := by
  cases k with
  | zero => simp
  | succ k =>
    rw [partialStar_succ, Matrix.add_apply, Matrix.mul_apply,
      sum_eq_zero fun l _ => by simp [dijkstraMask_apply, hi], add_zero]

omit [PartialOrder S] [CanonicallyOrderedAdd S] in
/-- A settled column receives nothing. -/
theorem vecMul_dijkstraMask_apply_of_mem {T : Finset V} (A : Matrix V V S) (z : V → S) {j : V}
    (hj : j ∈ T) : (z ᵥ* dijkstraMask T A) j = 0 := by
  simp [vecMul, dotProduct, dijkstraMask_apply, hj]

/-- The stable value solves its system: `b A* = (b A*) A + b`. -/
private theorem vecMul_star_eq (hone : ∀ a : S, a ≤ 1) (M : Matrix V V S) (b : V → S) :
    b ᵥ* partialStar M (Fintype.card V - 1) =
      (b ᵥ* partialStar M (Fintype.card V - 1)) ᵥ* M + b := by
  conv_lhs => rw [partialStar_eq_one_add_mul_self (partialStar_succ_card_sub_one hone M)]
  rw [vecMul_add, vecMul_one, vecMul_vecMul, add_comm]

/-- **A largest component is final** ([GondranMinoux2008], Chapter 4, Theorem 6, there for
selective dioids; selectivity is not needed here). If `1` is the largest element and
`b i ≤ b u` for every unsettled `i`, then `(b A⁽ᵏ⁾) u = b u` for the system with settled set `T`.
The case of interest is an unsettled `u`; for a settled `u` the column is masked and it is
immediate. -/
theorem vecMul_partialStar_apply_eq_of_le (hone : ∀ a : S, a ≤ 1) {T : Finset V}
    (A : Matrix V V S) {b : V → S} {u : V} (hb : ∀ i ∉ T, b i ≤ b u) (k : ℕ) :
    (b ᵥ* partialStar (dijkstraMask T A) k) u = b u := by
  by_cases hu : u ∈ T
  · cases k with
    | zero => simp
    | succ k =>
      rw [partialStar_succ', vecMul_add, vecMul_one, Pi.add_apply, ← vecMul_vecMul,
        vecMul_dijkstraMask_apply_of_mem A _ hu, add_zero]
  have := isAddIdempotent_of_le_one hone
  refine le_antisymm ?_ (le_vecMul_partialStar_apply _ b k u)
  simp only [vecMul, dotProduct]
  refine sum_le_of_forall_le fun i _ => ?_
  by_cases hi : i ∈ T
  · rw [partialStar_dijkstraMask_apply_of_mem A hi,
      Matrix.one_apply_ne (by rintro rfl; exact hu hi),
      mul_zero]
    exact zero_le
  · exact (mul_le_of_le_one_right' (hone _)).trans (hb i hi)

/-- Settle `u` and relax its out-arcs: `b j ↦ b j + b u * A u j` for the indices `j` that stay
unsettled. -/
@[expose] def dijkstraRelax (T : Finset V) (A : Matrix V V S) (b : V → S) (u : V) : V → S :=
  fun j => if j ∈ insert u T then b j else b j + b u * A u j

omit [PartialOrder S] [CanonicallyOrderedAdd S] in
private theorem vecMul_dijkstraMask_insert_add {T : Finset V} (A : Matrix V V S) (z : V → S)
    {u j : V} (hu : u ∉ T) (hj : j ∉ insert u T) :
    (z ᵥ* dijkstraMask T A) j = (z ᵥ* dijkstraMask (insert u T) A) j + z u * A u j := by
  have hjT : j ∉ T := fun h => hj (mem_insert_of_mem h)
  simp only [vecMul, dotProduct, dijkstraMask_apply, mem_insert, hj, hjT, or_false]
  rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ (mem_univ u), add_comm (_ * _)]
  simp only [hu, true_or, ↓reduceIte, mul_zero, zero_add]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp [(mem_erase.mp hi).1]

private theorem dijkstra_reduction_le (hone : ∀ a : S, a ≤ 1) {T : Finset V} (A : Matrix V V S)
    {b : V → S} {u : V} (hu : u ∉ T) (hb : ∀ i ∉ T, b i ≤ b u) (j : V) :
    (dijkstraRelax T A b u ᵥ* partialStar (dijkstraMask (insert u T) A)
        (Fintype.card V - 1)) j ≤
      (b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1)) j := by
  have := isAddIdempotent_of_le_one hone
  set z := b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1) with hzdef
  have hz : ∀ j, z j = (z ᵥ* dijkstraMask T A) j + b j := fun j =>
    congrFun (vecMul_star_eq hone (dijkstraMask T A) b) j
  have hzu : z u = b u := vecMul_partialStar_apply_eq_of_le hone A hb _
  refine vecMul_partialStar_apply_le (fun j => ?_) _ j
  by_cases hj : j ∈ insert u T
  · rw [vecMul_dijkstraMask_apply_of_mem A z hj, zero_add]
    simpa [dijkstraRelax, hj] using le_vecMul_partialStar_apply (dijkstraMask T A) b _ j
  · have hsum : (z ᵥ* dijkstraMask T A) j ≤ z j := by
      rw [hz j]
      exact le_self_add
    rw [vecMul_dijkstraMask_insert_add A z hu hj] at hsum
    simp only [dijkstraRelax, hj, ↓reduceIte]
    rw [← add_assoc]
    refine add_le_of_le_of_le (add_le_of_le_of_le (le_self_add.trans hsum)
      (le_vecMul_partialStar_apply _ b _ j)) ?_
    rw [← hzu]
    exact le_add_self.trans hsum

private theorem dijkstra_reduction_ge (hone : ∀ a : S, a ≤ 1) {T : Finset V} (A : Matrix V V S)
    {b : V → S} {u : V} (hu : u ∉ T) (hb : ∀ i ∉ T, b i ≤ b u) (j : V) :
    (b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1)) j ≤
      (dijkstraRelax T A b u ᵥ* partialStar (dijkstraMask (insert u T) A)
        (Fintype.card V - 1)) j := by
  have := isAddIdempotent_of_le_one hone
  set b' := dijkstraRelax T A b u
  set P' := partialStar (dijkstraMask (insert u T) A) (Fintype.card V - 1)
  set w := b' ᵥ* P'
  have hw : ∀ j, w j = (w ᵥ* dijkstraMask (insert u T) A) j + b' j := fun j =>
    congrFun (vecMul_star_eq hone (dijkstraMask (insert u T) A) b') j
  have hwT : ∀ i ∈ insert u T, w i = b i := fun i hi => by
    rw [hw i, vecMul_dijkstraMask_apply_of_mem A _ hi, zero_add]
    simp [b', dijkstraRelax, hi]
  have hb' : ∀ l ∉ insert u T, b' l ≤ b u := fun l hl => by
    simp only [b', dijkstraRelax, hl, ↓reduceIte]
    exact add_le_of_le_of_le (hb l fun h => hl (mem_insert_of_mem h))
      (mul_le_of_le_one_right' (hone _))
  have hwle : ∀ i ∉ T, w i ≤ b u := fun i hi => by
    by_cases hiu : i = u
    · rw [hiu, hwT u (mem_insert_self u T)]
    · have hi' : i ∉ insert u T := by simp [hiu, hi]
      change (b' ᵥ* P') i ≤ b u
      simp only [vecMul, dotProduct]
      refine sum_le_of_forall_le fun l _ => ?_
      by_cases hl : l ∈ insert u T
      · rw [show P' l i = (1 : Matrix V V S) l i from
          partialStar_dijkstraMask_apply_of_mem A hl _ i,
          Matrix.one_apply_ne (by rintro rfl; exact hi' hl), mul_zero]
        exact zero_le
      · exact (mul_le_of_le_one_right' (hone _)).trans (hb' l hl)
  refine vecMul_partialStar_apply_le (fun j => ?_) _ j
  by_cases hjT : j ∈ T
  · rw [vecMul_dijkstraMask_apply_of_mem A w hjT, zero_add, hwT j (mem_insert_of_mem hjT)]
  by_cases hju : j = u
  · subst hju
    rw [hwT j (mem_insert_self j T)]
    simp only [vecMul, dotProduct]
    refine add_le_of_le_of_le (sum_le_of_forall_le fun i _ => ?_) le_rfl
    by_cases hi : i ∈ T
    · simp [dijkstraMask_apply, hi]
    · exact (mul_le_of_le_one_right' (hone _)).trans (hwle i hi)
  · have hj : j ∉ insert u T := by simp [hju, hjT]
    rw [vecMul_dijkstraMask_insert_add A w hu hj, hwT u (mem_insert_self u T)]
    rw [hw j]
    simp only [b', dijkstraRelax, hj, ↓reduceIte]
    calc (w ᵥ* dijkstraMask (insert u T) A) j + b u * A u j + b j
        = (w ᵥ* dijkstraMask (insert u T) A) j + (b j + b u * A u j) := by abel
      _ ≤ _ := le_rfl

/-- **Reduction step** (proof of [GondranMinoux2008], Chapter 4, Theorem 6): settling a largest
unsettled component `u` and relaxing its out-arcs leaves the least solution unchanged. -/
theorem vecMul_partialStar_dijkstraRelax (hone : ∀ a : S, a ≤ 1) {T : Finset V}
    (A : Matrix V V S) {b : V → S} {u : V} (hu : u ∉ T) (hb : ∀ i ∉ T, b i ≤ b u) :
    dijkstraRelax T A b u ᵥ* partialStar (dijkstraMask (insert u T) A) (Fintype.card V - 1) =
      b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1) :=
  funext fun j => le_antisymm (dijkstra_reduction_le hone A hu hb j)
    (dijkstra_reduction_ge hone A hu hb j)

end TopOne

/-! ### The algorithm -/

section Algorithm

variable [Fintype V] [DecidableEq V] [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S]

open scoped Classical in
/-- The generalized Dijkstra algorithm from settled set `T` with current labels `b`
([GondranMinoux2008], Chapter 4, Algorithm 3): while some unsettled index carries a largest
unsettled label, settle it, relax its out-arcs and continue; otherwise return the labels. In a
selective dioid a largest unsettled label exists whenever an index is unsettled. -/
noncomputable def dijkstraFrom (A : Matrix V V S) (T : Finset V) (b : V → S) : V → S :=
  if h : ∃ u ∈ univ \ T, ∀ i ∈ univ \ T, b i ≤ b u then
    dijkstraFrom A (insert h.choose T) (dijkstraRelax T A b h.choose)
  else b
termination_by (univ \ T).card
decreasing_by
  refine card_lt_card ((ssubset_iff_of_subset
    (sdiff_subset_sdiff le_rfl (subset_insert _ _))).2 ⟨h.choose, h.choose_spec.1, ?_⟩)
  simp

omit [CanonicallyOrderedAdd S] in
open scoped Classical in
/-- The unfolding equation of `dijkstraFrom`: one step of Algorithm 3. -/
theorem dijkstraFrom_def (A : Matrix V V S) (T : Finset V) (b : V → S) :
    dijkstraFrom A T b =
      if h : ∃ u ∈ univ \ T, ∀ i ∈ univ \ T, b i ≤ b u then
        dijkstraFrom A (insert h.choose T) (dijkstraRelax T A b h.choose)
      else b := by
  rw [dijkstraFrom]

/-- The generalized Dijkstra algorithm, started with nothing settled. -/
noncomputable def generalizedDijkstra (A : Matrix V V S) (b : V → S) : V → S :=
  dijkstraFrom A ∅ b

omit [CanonicallyOrderedAdd S] in
/-- The defining equation of `generalizedDijkstra`. -/
theorem generalizedDijkstra_def (A : Matrix V V S) (b : V → S) :
    generalizedDijkstra A b = dijkstraFrom A ∅ b := by
  rw [generalizedDijkstra]

omit [PartialOrder S] [CanonicallyOrderedAdd S] in
private theorem partialStar_zero_matrix (k : ℕ) : partialStar (0 : Matrix V V S) k = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [partialStar_succ, zero_mul, add_zero]

/-- Running the algorithm from settled set `T` returns the least solution of the masked
system. -/
theorem dijkstraFrom_eq (hsel : ∀ a b : S, a + b = a ∨ a + b = b) (hone : ∀ a : S, a ≤ 1)
    (A : Matrix V V S) (T : Finset V) (b : V → S) :
    dijkstraFrom A T b = b ᵥ* partialStar (dijkstraMask T A) (Fintype.card V - 1) := by
  induction T, b using dijkstraFrom.induct A with
  | case1 T b h ih =>
    rw [dijkstraFrom]
    simp only [h, ↓reduceDIte]
    rw [ih]
    have hu := mem_sdiff.mp h.choose_spec.1
    exact vecMul_partialStar_dijkstraRelax hone A hu.2
      fun i hi => h.choose_spec.2 i (mem_sdiff.mpr ⟨mem_univ i, hi⟩)
  | case2 T b h =>
    rw [dijkstraFrom]
    simp only [h, ↓reduceDIte]
    have hT : T = univ := by
      by_contra hT
      have hne : (univ \ T).Nonempty := by
        rw [sdiff_nonempty]
        exact fun hsub => hT (eq_univ_of_forall fun i => hsub (mem_univ i))
      obtain ⟨u, hu, hsum⟩ := exists_eq_sum hsel hne b
      exact h ⟨u, hu, fun i hi => hsum ▸ Finset.single_le_sum_of_canonicallyOrdered hi⟩
    have hmask : dijkstraMask T A = 0 := by
      ext i j
      simp [dijkstraMask_apply, hT]
    rw [hmask, partialStar_zero_matrix, vecMul_one]

/-- **Correctness of the generalized Dijkstra algorithm** ([GondranMinoux2008], Chapter 4,
Theorem 6 and Algorithm 3): in a selective semiring whose canonical order is a partial order
with `1` as its largest element, the algorithm returns `b A*` (here `b A⁽ⁿ⁻¹⁾`, which is
stable). Taking `b` the `i`-th unit row gives the `i`-th row of `A*`. -/
theorem generalizedDijkstra_eq (hsel : ∀ a b : S, a + b = a ∨ a + b = b)
    (hone : ∀ a : S, a ≤ 1) (A : Matrix V V S) (b : V → S) :
    generalizedDijkstra A b = b ᵥ* partialStar A (Fintype.card V - 1) := by
  rw [generalizedDijkstra, dijkstraFrom_eq hsel hone,
    show dijkstraMask ∅ A = A from by ext i j; simp [dijkstraMask_apply]]

/-- The Dijkstra output solves `z = z A + b` and lies below every solution. -/
theorem generalizedDijkstra_isLeast (hsel : ∀ a b : S, a + b = a ∨ a + b = b)
    (hone : ∀ a : S, a ≤ 1) (A : Matrix V V S) (b : V → S) :
    generalizedDijkstra A b = generalizedDijkstra A b ᵥ* A + b ∧
      ∀ z : V → S, z = z ᵥ* A + b → ∀ j, generalizedDijkstra A b j ≤ z j := by
  rw [generalizedDijkstra_eq hsel hone]
  refine ⟨vecMul_star_eq hone A b, fun z hz j => ?_⟩
  exact vecMul_partialStar_apply_le (fun j => (congrFun hz j).ge) _ j

end Algorithm

/-! ### A witness

The ideals of a field form a selective dioid with `1 = ⊤` largest: the Boolean semiring
`({0, 1}, ∨, ∧)` of reachability. Mathlib's semiring structure on `Bool` is the Boolean ring
`(xor, ∧)` instead, and `MinTropical` has the dual order. -/

private theorem ideal_rat_le_one : ∀ I : Ideal ℚ, I ≤ 1 := fun I => by
  rw [Ideal.one_eq_top]
  exact le_top

private theorem ideal_rat_selective : ∀ I J : Ideal ℚ, I + J = I ∨ I + J = J := fun I J => by
  rcases Ideal.eq_bot_or_top I with rfl | rfl <;> simp [Submodule.add_eq_sup]

private example (A : Matrix (Fin 3) (Fin 3) (Ideal ℚ)) (b : Fin 3 → Ideal ℚ) :
    generalizedDijkstra A b = b ᵥ* partialStar A 2 :=
  generalizedDijkstra_eq ideal_rat_selective ideal_rat_le_one A b

end Cslib.Algorithms.ShortestPaths
