/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.List.Last
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Data.List.Append
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Duplicate
import Mathlib.Data.List.OfFn

/-!
# Algebraic path infrastructure over idempotent semirings

Shared algebraic path infrastructure over additively idempotent semirings (`IsAddIdempotent`),
unifying matrix powering and Floyd–Warshall across `CslibFrontier.Algorithms.ShortestPaths.Walk`,
`CslibFrontier.Algorithms.ShortestPaths.Power`,
`CslibFrontier.Algorithms.ShortestPaths.FloydWarshall`, and
`CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall` without requiring commutativity of
multiplication.

## Model

A weighted digraph on a vertex type `V` over a semiring `S` is a matrix `W : Matrix V V S`. A walk
starting at `i` is a list `l : List V` of vertices visited after `i`; it ends at `l.getLastD i`,
has `l.length` edges, and has weight `walkWeight W i l`, the ordered product of its edge entries.

* **Idempotent semirings (`IsAddIdempotent S`):** a `Prop`-valued mixin recording `a + a = a`.
  Because it imposes no order instance on `S`, it applies directly to `MinTropical R` (whose
  existing `LinearOrder` is dual to the join order `a + b = b`) without order diamonds.
* **Cycle absorption (`CycleAbsorbed W`):** every closed walk `l` at `i` satisfies
  `1 + walkWeight W i l = 1`. Over `MinTropical R`, this is equivalent to `NoNegCycle W`.
* **Matrix powering and Floyd–Warshall:** for any semiring `S`, `(W ^ m) i j` is the sum of
  `walkWeight W i l` over all `m`-edge walks `l` from `i` to `j` (`pow_apply_eq_sum_walksOfLen`).
  Over any `[Semiring S] [IsAddIdempotent S]`, `((1 + W) ^ k) i j` is the sum over all walks of
  length at most `k` (`one_add_pow_apply_eq_sum_walksLe`), and under `CycleAbsorbed W` both
  `(1 + W) ^ k` (`k ≥ card V - 1`) and `ks.foldl fwStep (withOneDiag W)` (`∀ v, v ∈ ks`) equal
  `simpleWalkSum W i j` (`one_add_pow_apply_eq_simpleWalkSum`,
  `foldl_fwStep_apply_eq_simpleWalkSum`). None of these require commutativity of multiplication.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.IsAddIdempotent`: additive idempotence mixin (`a + a = a`).
* `Cslib.Algorithms.ShortestPaths.walkWeight`, `CycleAbsorbed`, `withOneDiag`, `fwStep`: walk
  weights, cycle absorption, unit-diagonal initialization, and Floyd–Warshall pivot steps.
* `Cslib.Algorithms.ShortestPaths.walksOfLen`, `walksLe`, `simpleWalks`, `simpleWalkSum`: finite
  walk collections and the sum of simple walk weights.

## Main results

* `Cslib.Algorithms.ShortestPaths.pow_apply_eq_sum_walksOfLen`: `(W ^ m) i j` sums `m`-edge walks
  over any semiring `S`.
* `Cslib.Algorithms.ShortestPaths.one_add_pow_apply_eq_sum_walksLe`: `((1 + W) ^ k) i j` sums walks
  of length at most `k` over any idempotent semiring.
* `Cslib.Algorithms.ShortestPaths.exists_nodup_walk_absorb`,
  `Cslib.Algorithms.ShortestPaths.cycleAbsorbed_of_forall_length_le`,
  `Cslib.Algorithms.ShortestPaths.cycleAbsorbed_iff_one_add_pow_diag`: cycle absorption, simple-walk
  reduction, and finite-power characterization.
* `Cslib.Algorithms.ShortestPaths.one_add_pow_apply_eq_simpleWalkSum`,
  `Cslib.Algorithms.ShortestPaths.one_add_pow_eq_of_cycleAbsorbed`,
  `Cslib.Algorithms.ShortestPaths.foldl_fwStep_apply_eq_simpleWalkSum`: stabilization of matrix
  powering and Floyd–Warshall to `simpleWalkSum W` under `CycleAbsorbed W`.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

/-! ### Idempotent addition -/

/-- A `Prop`-valued mixin recording that addition is idempotent (`a + a = a`). Unlike Mathlib's
`IdemSemiring`, this carries no order instance, so it applies to `MinTropical R` (whose order is
dual to the join order) without order diamonds. -/
class IsAddIdempotent (S : Type*) [Add S] : Prop where
  /-- Addition is idempotent. -/
  add_idem : ∀ a : S, a + a = a

section IdemAdd

variable {S : Type*}

private theorem add_self_idem [Add S] [IsAddIdempotent S] (a : S) : a + a = a :=
  IsAddIdempotent.add_idem a

private theorem absorb_trans [AddSemigroup S] {a b c : S} (hab : a + b = a) (hbc : b + c = b) :
    a + c = a := by
  rw [← hab, add_assoc, hbc]

private theorem absorb_add [AddCommMonoid S] {a b c : S} (hb : a + b = a) (hc : a + c = a) :
    a + (b + c) = a := by
  rw [← add_assoc, hb, hc]

private theorem absorb_mul [Semiring S] [IsAddIdempotent S] {a a' b b' : S}
    (ha : a + a' = a) (hb : b + b' = b) : a * b + a' * b' = a * b := by
  calc a * b + a' * b' = (a + a') * (b + b') + a' * b' := by rw [ha, hb]
    _ = a * b + a * b' + (a' * b + (a' * b' + a' * b')) := by
      rw [add_mul, mul_add, mul_add, add_assoc (a * b + a * b'), add_assoc (a' * b)]
    _ = (a + a') * (b + b') := by
      rw [add_self_idem, add_mul, mul_add, mul_add]
    _ = a * b := by rw [ha, hb]

private theorem sum_union_of_add_idem {ι : Type*} [DecidableEq ι] [AddCommMonoid S]
    [IsAddIdempotent S] (A B : Finset ι) (f : ι → S) :
    (∑ x ∈ A, f x) + (∑ x ∈ B, f x) = ∑ x ∈ A ∪ B, f x := by
  induction A using Finset.induction with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_union, add_assoc, ih]
    by_cases hab : a ∈ A ∪ B
    · rw [Finset.insert_eq_of_mem hab, ← Finset.add_sum_erase _ _ hab, ← add_assoc, add_self_idem]
    · rw [Finset.sum_insert hab]

private theorem sum_absorb_of_mem {ι : Type*} [AddCommMonoid S] [IsAddIdempotent S]
    {s : Finset ι} (f : ι → S) {a : ι} (ha : a ∈ s) :
    (∑ x ∈ s, f x) + f a = ∑ x ∈ s, f x := by
  classical
  rw [← Finset.add_sum_erase _ _ ha, add_comm (f a), add_assoc, add_self_idem, add_comm]

private theorem absorb_sum {ι : Type*} [AddCommMonoid S] {s : Finset ι} {b : S} {f : ι → S}
    (h : ∀ x ∈ s, b + f x = b) : b + ∑ x ∈ s, f x = b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← add_assoc, h a (Finset.mem_insert_self a s),
      ih fun x hx => h x (Finset.mem_insert_of_mem hx)]

end IdemAdd

/-! ### Walks, weights, and matrix steps -/

section Walks

variable {V : Type*}

/-- The weight of the walk that starts at `i` and then visits the vertices of `l` in order: the
product of its edge entries. Over `MinTropical R` this is the sum of the edge weights. -/
@[expose] def walkWeight {α : Type*} [Mul α] [One α] (W : Matrix V V α) : V → List V → α
  | _, [] => 1
  | i, v :: l => W i v * walkWeight W v l

@[simp] theorem walkWeight_nil {α : Type*} [Mul α] [One α] (W : Matrix V V α) (i : V) :
    walkWeight W i [] = 1 := rfl

@[simp] theorem walkWeight_cons {α : Type*} [Mul α] [One α] (W : Matrix V V α) (i v : V)
    (l : List V) : walkWeight W i (v :: l) = W i v * walkWeight W v l := rfl

/-- The weight of a concatenation of walks. -/
theorem walkWeight_append {α : Type*} [Monoid α] (W : Matrix V V α) (i : V) (l₁ l₂ : List V) :
    walkWeight W i (l₁ ++ l₂) = walkWeight W i l₁ * walkWeight W (l₁.getLastD i) l₂ := by
  induction l₁ generalizing i with
  | nil => simp
  | cons v l ih => simp only [List.cons_append, walkWeight_cons, ih, List.getLastD_cons, mul_assoc]

/-- Relabelling the vertices of a walk. -/
theorem walkWeight_submatrix {U : Type*} {α : Type*} [Mul α] [One α] (W : Matrix V V α)
    (e : U → V) :
    ∀ (u : U) (l : List U), walkWeight (W.submatrix e e) u l = walkWeight W (e u) (l.map e)
  | _, [] => rfl
  | u, v :: l => by
    simp only [walkWeight_cons, List.map_cons, Matrix.submatrix_apply, walkWeight_submatrix W e v l]

/-- `W` with every diagonal entry replaced by `1`: the weight matrix with an identity loop at every
vertex. -/
@[expose] def withOneDiag [DecidableEq V] {α : Type*} [One α] (W : Matrix V V α) : Matrix V V α :=
  fun i j => if i = j then 1 else W i j

/-- One round of Floyd–Warshall with pivot `k`: `D' i j = D i j + D i k * D k j`. -/
@[expose] def fwStep {α : Type*} [Add α] [Mul α] (D : Matrix V V α) (k : V) : Matrix V V α :=
  fun i j => D i j + D i k * D k j

/-- `W` is **cycle-absorbed**: every closed walk is absorbed by `1` under semiring addition
(`1 + walkWeight W i l = 1`). Over `MinTropical R` this is equivalent to `NoNegCycle W`. -/
@[expose] def CycleAbsorbed {S : Type*} [Add S] [Mul S] [One S] (W : Matrix V V S) : Prop :=
  ∀ (i : V) (l : List V), l.getLastD i = i → 1 + walkWeight W i l = 1

/-- Relabelling vertices preserves cycle absorption. -/
theorem CycleAbsorbed.submatrix {U S : Type*} [Add S] [Mul S] [One S] {W : Matrix V V S}
    (hW : CycleAbsorbed W) (e : U ≃ V) : CycleAbsorbed (W.submatrix e e) := by
  intro u l hl
  rw [walkWeight_submatrix]
  exact hW (e u) (l.map e) (by rw [List.getLastD_map, hl])

/-- A walk that revisits a vertex splits as a prefix `p` ending at `u`, a nonempty closed walk `c`
at `u`, and a suffix `s`. -/
private theorem exists_split_of_not_nodup (i : V) (l : List V) (h : ¬ (i :: l).Nodup) :
    ∃ (u : V) (p c s : List V), l = p ++ c ++ s ∧ p.getLastD i = u ∧ c ≠ [] ∧
      c.getLastD u = u := by
  obtain ⟨u, hu⟩ := List.exists_duplicate_iff_not_nodup.mpr h
  obtain ⟨p, c, s, hsplit⟩ :=
    (List.duplicate_iff_sublist.mp hu).exists_eq_append_cons_append_cons
  have hlast (xs : List V) (v : V) : (xs ++ [u]).getLastD v = u := by
    rw [List.getLastD_append]
    rfl
  cases p with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
    exact ⟨_, [], c ++ [_], s, by simp [List.append_assoc], rfl, by simp, hlast c _⟩
  | cons j p =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
    exact ⟨u, p ++ [u], c ++ [u], s, by simp [List.append_assoc], hlast p _, by simp, hlast c u⟩

private theorem getLastD_split {i u : V} {p c s : List V} (hp : p.getLastD i = u)
    (hcu : c.getLastD u = u) : (p ++ c ++ s).getLastD i = (p ++ s).getLastD i := by
  rw [List.getLastD_append, List.getLastD_append, List.getLastD_append, hp, hcu]

private theorem walkWeight_split_absorb {S : Type*} [Semiring S] {W : Matrix V V S}
    {i u : V} {p c s : List V} (hp : p.getLastD i = u) (hcu : c.getLastD u = u)
    (hc : 1 + walkWeight W u c = 1) :
    walkWeight W i (p ++ s) + walkWeight W i (p ++ c ++ s) = walkWeight W i (p ++ s) := by
  rw [walkWeight_append W i p s, hp, walkWeight_append W i (p ++ c) s,
    List.getLastD_append, hp, hcu, walkWeight_append W i p c, hp]
  calc walkWeight W i p * walkWeight W u s +
        walkWeight W i p * walkWeight W u c * walkWeight W u s
      = walkWeight W i p * (1 + walkWeight W u c) * walkWeight W u s := by
          rw [mul_add, mul_one, add_mul]
    _ = walkWeight W i p * walkWeight W u s := by rw [hc, mul_one]

/-- **Algebraic cycle removal.** Under cycle absorption, every walk is absorbed by a walk with the
same endpoints and no repeated vertex. Does not require commutativity of multiplication. -/
theorem exists_nodup_walk_absorb {S : Type*} [Semiring S] [IsAddIdempotent S]
    {W : Matrix V V S} (hW : CycleAbsorbed W) (i : V) (l : List V) :
    ∃ l' : List V, (i :: l').Nodup ∧ l'.getLastD i = l.getLastD i ∧
      walkWeight W i l' + walkWeight W i l = walkWeight W i l' := by
  induction l using (_root_.measure List.length).wf.induction with
  | h l ih =>
    by_cases hnd : (i :: l).Nodup
    · exact ⟨l, hnd, rfl, add_self_idem _⟩
    · obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ := exists_split_of_not_nodup i l hnd
      have hcpos : 0 < c.length := List.length_pos_iff.2 hc
      obtain ⟨l', hnd', hlast, habs⟩ :=
        ih (p ++ s) (show (p ++ s).length < (p ++ c ++ s).length by
          simp only [List.length_append]; omega)
      refine ⟨l', hnd', by rw [hlast, getLastD_split hp hcu], ?_⟩
      exact absorb_trans habs (walkWeight_split_absorb hp hcu (hW u c hcu))

/-- Closed walks are absorbed by `1` as soon as closed walks of length at most `card V` are. -/
theorem cycleAbsorbed_of_forall_length_le [Fintype V] {S : Type*} [Semiring S]
    {W : Matrix V V S}
    (h : ∀ (i : V) (l : List V), l.length ≤ Fintype.card V → l.getLastD i = i →
      1 + walkWeight W i l = 1) : CycleAbsorbed W := by
  intro i l hl
  induction l using (_root_.measure List.length).wf.induction generalizing i with
  | h l ih =>
    by_cases hnd : l.Nodup
    · exact h i l hnd.length_le_card hl
    · rcases l with _ | ⟨v, l'⟩
      · exact absurd List.nodup_nil hnd
      obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ := exists_split_of_not_nodup v l' hnd
      have hp' : (v :: p).getLastD i = u := by rw [List.getLastD_cons, hp]
      have hcpos : 0 < c.length := List.length_pos_iff.2 hc
      have hshort : ((v :: p) ++ s).length < ((v :: p) ++ c ++ s).length := by
        simp only [List.length_append]; omega
      have hcycle : c.length < ((v :: p) ++ c ++ s).length := by
        simp only [List.length_append, List.length_cons]; omega
      have h1 : 1 + walkWeight W i ((v :: p) ++ s) = 1 :=
        ih ((v :: p) ++ s) hshort i (by rw [← getLastD_split hp' hcu]; exact hl)
      have h2 : 1 + walkWeight W u c = 1 := ih c hcycle u hcu
      change 1 + walkWeight W i ((v :: p) ++ c ++ s) = 1
      calc 1 + walkWeight W i ((v :: p) ++ c ++ s)
          = (1 + walkWeight W i ((v :: p) ++ s)) + walkWeight W i ((v :: p) ++ c ++ s) := by
              rw [h1]
        _ = 1 + (walkWeight W i ((v :: p) ++ s) + walkWeight W i ((v :: p) ++ c ++ s)) := by
              rw [add_assoc]
        _ = 1 + walkWeight W i ((v :: p) ++ s) := by
              rw [walkWeight_split_absorb hp' hcu h2]
        _ = 1 := h1

/-- Under cycle absorption, `1 + W` replaces the diagonal by `1`. -/
theorem one_add_eq_withOneDiag_of_cycleAbsorbed [DecidableEq V] {S : Type*} [Semiring S]
    {W : Matrix V V S} (hW : CycleAbsorbed W) : 1 + W = withOneDiag W := by
  ext i j
  rw [Matrix.add_apply]
  by_cases h : i = j
  · subst h
    simp only [withOneDiag, Matrix.one_apply_eq, ↓reduceIte]
    simpa [walkWeight] using hW i [i] rfl
  · simp [withOneDiag, Matrix.one_apply_ne h, h]

end Walks

/-! ### Finite walk collections, matrix powers, and Floyd–Warshall -/

section MatrixPaths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All vertex lists of exact length `m`. -/
private def allListsOfLen (m : ℕ) : Finset (List V) :=
  (Finset.univ : Finset (Fin m → V)).image List.ofFn

private theorem mem_allListsOfLen {m : ℕ} {l : List V} :
    l ∈ allListsOfLen m ↔ l.length = m := by
  simp only [allListsOfLen, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · intro h
    refine ⟨fun k => l[k.val]'(h ▸ k.isLt), ?_⟩
    apply List.ext_getElem (by rw [List.length_ofFn, h])
    intro n hn _
    simp

/-- All walks from `i` to `j` of exact length `m`. -/
def walksOfLen (m : ℕ) (i j : V) : Finset (List V) :=
  (allListsOfLen m).filter fun l => l.getLastD i = j

theorem mem_walksOfLen {m : ℕ} {i j : V} {l : List V} :
    l ∈ walksOfLen m i j ↔ l.length = m ∧ l.getLastD i = j := by
  simp only [walksOfLen, Finset.mem_filter, mem_allListsOfLen]

/-- All walks from `i` to `j` of length at most `k`. -/
def walksLe (k : ℕ) (i j : V) : Finset (List V) :=
  (Finset.range (k + 1)).biUnion fun m => walksOfLen m i j

theorem mem_walksLe {k : ℕ} {i j : V} {l : List V} :
    l ∈ walksLe k i j ↔ l.length ≤ k ∧ l.getLastD i = j := by
  simp only [walksLe, Finset.mem_biUnion, Finset.mem_range, mem_walksOfLen, Nat.lt_succ_iff]
  exact ⟨fun ⟨_, hm, hl, hlast⟩ => ⟨hl ▸ hm, hlast⟩,
    fun ⟨hle, hlast⟩ => ⟨l.length, hle, rfl, hlast⟩⟩

/-- **Long walks are absorbed.** If `1 + w(c) = 1` for the weight of every nonempty closed walk,
the walks of length `card V` add nothing to the sum over the walks with at most `card V - 1`
arcs: each repeats a vertex, and dropping the closed walk between the repeats leaves a shorter
walk that absorbs it. Neither commutativity nor idempotence is needed. -/
theorem sum_walksLe_add_sum_walksOfLen_card {S : Type*} [Semiring S] {W : Matrix V V S}
    (hW : ∀ (u : V) (c : List V), c ≠ [] → c.getLastD u = u → 1 + walkWeight W u c = 1)
    (i j : V) :
    (∑ q ∈ walksLe (Fintype.card V - 1) i j, walkWeight W i q) +
        ∑ l ∈ walksOfLen (Fintype.card V) i j, walkWeight W i l =
      ∑ q ∈ walksLe (Fintype.card V - 1) i j, walkWeight W i q := by
  refine absorb_sum fun l hl => ?_
  obtain ⟨hlen, hlast⟩ := mem_walksOfLen.mp hl
  have hnd : ¬ (i :: l).Nodup := fun h => by
    have := h.length_le_card
    simp only [List.length_cons] at this
    omega
  obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ := exists_split_of_not_nodup i l hnd
  have hq : p ++ s ∈ walksLe (Fintype.card V - 1) i j := by
    rw [mem_walksLe, ← getLastD_split hp hcu]
    refine ⟨?_, hlast⟩
    have := List.length_pos_iff.2 hc
    simp only [List.length_append] at hlen ⊢
    omega
  rw [← Finset.add_sum_erase _ _ hq, add_right_comm,
    walkWeight_split_absorb hp hcu (hW u c hc hcu)]

/-- All simple walks from `i` to `j` (no repeated vertex, including the start `i`). -/
def simpleWalks (i j : V) : Finset (List V) :=
  (walksLe (Fintype.card V - 1) i j).filter fun l => (i :: l).Nodup

theorem mem_simpleWalks {i j : V} {l : List V} :
    l ∈ simpleWalks i j ↔ (i :: l).Nodup ∧ l.getLastD i = j := by
  simp only [simpleWalks, Finset.mem_filter, mem_walksLe]
  refine ⟨fun ⟨⟨_, hlast⟩, hnd⟩ => ⟨hnd, hlast⟩, fun ⟨hnd, hlast⟩ => ⟨⟨?_, hlast⟩, hnd⟩⟩
  have h := hnd.length_le_card
  simp only [List.length_cons] at h
  omega

/-- The sum of weights of all simple walks from `i` to `j`. -/
@[expose] def simpleWalkSum {S : Type*} [AddCommMonoid S] [Mul S] [One S]
    (W : Matrix V V S) (i j : V) : S :=
  ∑ l ∈ simpleWalks i j, walkWeight W i l

private theorem pairwiseDisjoint_image_cons (f : V → Finset (List V)) :
    Set.PairwiseDisjoint (Finset.univ : Finset V) fun v => (f v).image (List.cons v) := by
  intro u _ v _ huv
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l hu hv
  simp only [Finset.mem_image] at hu hv
  obtain ⟨_, _, rfl⟩ := hu
  obtain ⟨_, _, hcons⟩ := hv
  exact huv (List.cons.inj hcons).1.symm

/-- Exact walk-sum expansion of matrix powers over any semiring `S` (not necessarily idempotent or
commutative): `(W ^ m) i j` is the sum of `walkWeight W i l` over all `m`-edge walks from `i` to
`j`. -/
theorem pow_apply_eq_sum_walksOfLen {S : Type*} [Semiring S] (W : Matrix V V S) :
    ∀ (m : ℕ) (i j : V), (W ^ m) i j = ∑ l ∈ walksOfLen m i j, walkWeight W i l
  | 0, i, j => by
    rw [pow_zero]
    rcases eq_or_ne i j with rfl | hij
    · have hset : walksOfLen 0 i i = {[]} := by
        ext l
        simp only [mem_walksOfLen, List.length_eq_zero_iff, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ List.getLastD_nil⟩⟩
      simp [hset]
    · have hset : walksOfLen 0 i j = ∅ := by
        ext l
        simp only [mem_walksOfLen, List.length_eq_zero_iff, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        exact hij
      simp [Matrix.one_apply_ne hij, hset]
  | m + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    have hset : walksOfLen (m + 1) i j =
        Finset.univ.biUnion fun v : V => (walksOfLen m v j).image (List.cons v) := by
      ext l
      simp only [mem_walksOfLen, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
      constructor
      · rintro ⟨hlen, hlast⟩
        cases l with
        | nil => simp at hlen
        | cons v l =>
          exact ⟨v, l, ⟨Nat.succ.inj hlen, List.getLastD_cons ▸ hlast⟩, rfl⟩
      · rintro ⟨v, l, ⟨hlen, hlast⟩, rfl⟩
        exact ⟨by simp [hlen], by rw [List.getLastD_cons, hlast]⟩
    rw [hset, Finset.sum_biUnion (pairwiseDisjoint_image_cons fun v => walksOfLen m v j)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
      pow_apply_eq_sum_walksOfLen W m v j, Finset.mul_sum]
    rfl

/-- Bounded-length walk-sum expansion of `(1 + W) ^ k` over any additively idempotent semiring:
`((1 + W) ^ k) i j` is the sum of `walkWeight W i l` over all walks from `i` to `j` with at most
`k` edges. -/
theorem one_add_pow_apply_eq_sum_walksLe {S : Type*} [Semiring S] [IsAddIdempotent S]
    (W : Matrix V V S) :
    ∀ (k : ℕ) (i j : V), ((1 + W) ^ k) i j = ∑ l ∈ walksLe k i j, walkWeight W i l
  | 0, i, j => by
    have hset : walksLe 0 i j = walksOfLen 0 i j := by
      ext l
      simp [mem_walksLe, mem_walksOfLen]
    rw [pow_zero, hset, ← pow_zero W, pow_apply_eq_sum_walksOfLen]
  | k + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [Matrix.add_apply, add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ v : V, (1 : Matrix V V S) i v * ((1 + W) ^ k) v j) = ((1 + W) ^ k) i j := by
      rw [← Matrix.mul_apply, one_mul]
    rw [h1, one_add_pow_apply_eq_sum_walksLe W k i j]
    have h2 : (∑ v : V, W i v * ((1 + W) ^ k) v j) =
        ∑ l ∈ Finset.univ.biUnion (fun v : V => (walksLe k v j).image (List.cons v)),
          walkWeight W i l := by
      rw [Finset.sum_biUnion (pairwiseDisjoint_image_cons fun v => walksLe k v j)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
        one_add_pow_apply_eq_sum_walksLe W k v j, Finset.mul_sum]
      rfl
    rw [h2, sum_union_of_add_idem]
    congr 1
    ext l
    simp only [Finset.mem_union, mem_walksLe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      true_and]
    constructor
    · rintro (⟨hle, hlast⟩ | ⟨v, l', ⟨hle, hlast⟩, rfl⟩)
      · exact ⟨Nat.le_succ_of_le hle, hlast⟩
      · exact ⟨Nat.succ_le_succ hle, by rw [List.getLastD_cons, hlast]⟩
    · rintro ⟨hle, hlast⟩
      cases l with
      | nil => exact Or.inl ⟨Nat.zero_le k, hlast⟩
      | cons v l' =>
        exact Or.inr ⟨v, l', ⟨Nat.le_of_succ_le_succ hle, List.getLastD_cons ▸ hlast⟩, rfl⟩

section CycleAbsorbedResults

variable {S : Type*} [Semiring S] [IsAddIdempotent S] {W : Matrix V V S}

/-- Under cycle absorption, `simpleWalkSum W i j` absorbs the weight of every walk from `i` to `j`.
-/
theorem simpleWalkSum_absorb_walkWeight (hW : CycleAbsorbed W) {i j : V} (l : List V)
    (hl : l.getLastD i = j) :
    simpleWalkSum W i j + walkWeight W i l = simpleWalkSum W i j := by
  obtain ⟨l', hnd', hlast', habs⟩ := exists_nodup_walk_absorb hW i l
  have hmem : l' ∈ simpleWalks i j := mem_simpleWalks.mpr ⟨hnd', hlast'.trans hl⟩
  exact absorb_trans (sum_absorb_of_mem (walkWeight W i) hmem) habs

omit [IsAddIdempotent S] in
private theorem eq_simpleWalkSum_of_absorb {D : Matrix V V S} {i j : V}
    (hsound : simpleWalkSum W i j + D i j = simpleWalkSum W i j)
    (hcomplete : ∀ l, (i :: l).Nodup → l.getLastD i = j →
      D i j + walkWeight W i l = D i j) :
    D i j = simpleWalkSum W i j := by
  have h1 : D i j + simpleWalkSum W i j = D i j :=
    absorb_sum fun l hl => hcomplete l (mem_simpleWalks.mp hl).1 (mem_simpleWalks.mp hl).2
  rw [← h1, add_comm, hsound]

/-- Over any idempotent semiring, under `CycleAbsorbed W`, `((1 + W) ^ k) i j = simpleWalkSum W i j`
for every `k ≥ card V - 1`. -/
theorem one_add_pow_apply_eq_simpleWalkSum (hW : CycleAbsorbed W) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) (i j : V) :
    ((1 + W) ^ k) i j = simpleWalkSum W i j := by
  rw [one_add_pow_apply_eq_sum_walksLe]
  have hsub : simpleWalks i j ⊆ walksLe k i j := fun l hl => by
    obtain ⟨hnd, hlast⟩ := mem_simpleWalks.mp hl
    have hlen := hnd.length_le_card
    simp only [List.length_cons] at hlen
    exact mem_walksLe.mpr ⟨by omega, hlast⟩
  have h1 : simpleWalkSum W i j + ∑ l ∈ walksLe k i j, walkWeight W i l = simpleWalkSum W i j :=
    absorb_sum fun l hl => simpleWalkSum_absorb_walkWeight hW l (mem_walksLe.mp hl).2
  have h2 : (∑ l ∈ walksLe k i j, walkWeight W i l) + simpleWalkSum W i j =
      ∑ l ∈ walksLe k i j, walkWeight W i l :=
    absorb_sum fun l hl => sum_absorb_of_mem (walkWeight W i) (hsub hl)
  rw [← h2, add_comm, h1]

/-- Under cycle absorption, the powers of `1 + W` stabilize at `card V - 1`. -/
theorem one_add_pow_eq_of_cycleAbsorbed (hW : CycleAbsorbed W) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) :
    (1 + W) ^ k = (1 + W) ^ (Fintype.card V - 1) := by
  ext i j
  rw [one_add_pow_apply_eq_simpleWalkSum hW hk, one_add_pow_apply_eq_simpleWalkSum hW le_rfl]

/-- `W` is cycle-absorbed iff `1` absorbs every diagonal entry of `(1 + W) ^ card V`. -/
theorem cycleAbsorbed_iff_one_add_pow_diag :
    CycleAbsorbed W ↔ ∀ i, 1 + ((1 + W) ^ Fintype.card V) i i = 1 := by
  constructor
  · intro hW i
    rw [one_add_pow_apply_eq_sum_walksLe]
    exact absorb_sum fun l hl => hW i l (mem_walksLe.mp hl).2
  · intro h
    refine cycleAbsorbed_of_forall_length_le fun i l hlen hl => ?_
    have hi := h i
    rw [one_add_pow_apply_eq_sum_walksLe] at hi
    exact absorb_trans hi (sum_absorb_of_mem (walkWeight W i) (mem_walksLe.mpr ⟨hlen, hl⟩))

/-! #### Generalized Floyd–Warshall over idempotent semirings -/

private structure SemiringFWInv (W : Matrix V V S) (P : Set V) (D : Matrix V V S) : Prop where
  sound : ∀ i j, simpleWalkSum W i j + D i j = simpleWalkSum W i j
  complete : ∀ i (l : List V), (i :: l).Nodup → (∀ v ∈ l.dropLast, v ∈ P) →
    D i (l.getLastD i) + walkWeight W i l = D i (l.getLastD i)

private theorem simpleWalkSum_absorb_mul (hW : CycleAbsorbed W) (i k j : V) :
    simpleWalkSum W i j + simpleWalkSum W i k * simpleWalkSum W k j = simpleWalkSum W i j := by
  simp only [simpleWalkSum, Finset.mul_sum, Finset.sum_mul]
  refine absorb_sum fun l₂ hl₂ => absorb_sum fun l₁ hl₁ => ?_
  have h1 := (mem_simpleWalks.mp hl₁).2
  have h2 := (mem_simpleWalks.mp hl₂).2
  rw [← h1, ← walkWeight_append]
  exact simpleWalkSum_absorb_walkWeight hW (l₁ ++ l₂) (by rw [List.getLastD_append, h1, h2])

private theorem semiringFWInv_withOneDiag (hW : CycleAbsorbed W) :
    SemiringFWInv W ∅ (withOneDiag W) where
  sound i j := by
    rcases eq_or_ne i j with rfl | h
    · simpa [withOneDiag] using simpleWalkSum_absorb_walkWeight hW [] rfl
    · simpa [withOneDiag, h] using simpleWalkSum_absorb_walkWeight hW [j] rfl
  complete i l hnd hP := by
    match l, hnd, hP with
    | [], _, _ => simp [withOneDiag, add_self_idem]
    | [v], hnd, _ =>
      have hne : i ≠ v := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
      simp [withOneDiag, hne, add_self_idem]
    | v :: _ :: _, _, hP => exact absurd (hP v (by simp)) (Set.notMem_empty _)

private theorem SemiringFWInv.step (hW : CycleAbsorbed W) {P : Set V} {D : Matrix V V S}
    (h : SemiringFWInv W P D) (k : V) : SemiringFWInv W (insert k P) (fwStep D k) where
  sound i j := by
    dsimp only [fwStep]
    exact absorb_add (h.sound i j)
      (absorb_trans (simpleWalkSum_absorb_mul hW i k j) (absorb_mul (h.sound i k) (h.sound k j)))
  complete i l hnd hP := by
    dsimp only [fwStep]
    by_cases hk : k ∈ l
    · obtain ⟨s, u, rfl⟩ := List.append_of_mem hk
      have hlast₁ : (s ++ [k]).getLastD i = k := by simp
      have hnd₂ : (k :: u).Nodup := hnd.sublist (by simp)
      have hP₁ : ∀ v ∈ (s ++ [k]).dropLast, v ∈ P := fun v hv => by
        rw [List.dropLast_concat] at hv
        have hvk : v ≠ k := fun he =>
          (List.nodup_append.1 (List.nodup_cons.1 hnd).2).2.2 k (he ▸ hv) k List.mem_cons_self rfl
        have hmem : v ∈ (s ++ k :: u).dropLast := by
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          exact List.mem_append_left _ hv
        exact (Set.mem_insert_iff.1 (hP v hmem)).resolve_left hvk
      have hP₂ : ∀ v ∈ u.dropLast, v ∈ P := fun v hv => by
        have hvk : v ≠ k := fun he => (List.nodup_cons.1 hnd₂).1 (he ▸ List.dropLast_subset _ hv)
        have hmem : v ∈ (s ++ k :: u).dropLast := by
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_cons_of_ne_nil (by rintro rfl; simp at hv)]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
        exact (Set.mem_insert_iff.1 (hP v hmem)).resolve_left hvk
      have h1 := hlast₁ ▸ h.complete i (s ++ [k]) (hnd.sublist (by simp)) hP₁
      have h2 := h.complete k u hnd₂ hP₂
      rw [List.append_cons, List.getLastD_append, hlast₁, walkWeight_append, hlast₁, add_assoc,
        absorb_mul h1 h2]
    · have hP' : ∀ v ∈ l.dropLast, v ∈ P := by
        intro v hv
        have hvk : v ≠ k := fun h' => hk (h' ▸ List.dropLast_subset _ hv)
        simpa [hvk] using hP v hv
      rw [add_right_comm, h.complete i l hnd hP']

private theorem SemiringFWInv.foldl (hW : CycleAbsorbed W) {P : Set V} {D : Matrix V V S}
    (h : SemiringFWInv W P D) (ks : List V) :
    SemiringFWInv W (P ∪ {v | v ∈ ks}) (ks.foldl fwStep D) := by
  induction ks generalizing P D with
  | nil => simpa using h
  | cons k ks ih =>
    have e : P ∪ {v | v ∈ k :: ks} = insert k P ∪ {v | v ∈ ks} :=
      Set.ext fun _ => by simp [or_left_comm, or_assoc]
    rw [List.foldl_cons, e]
    exact ih (h.step hW k)

/-- Over any additively idempotent semiring, if `W` is cycle-absorbed and `ks` contains every
vertex, then running `fwStep` over `ks` from `withOneDiag W` yields `simpleWalkSum W`. -/
theorem foldl_fwStep_apply_eq_simpleWalkSum (hW : CycleAbsorbed W) {ks : List V}
    (hks : ∀ v, v ∈ ks) (i j : V) :
    (ks.foldl fwStep (withOneDiag W)) i j = simpleWalkSum W i j := by
  have h := (semiringFWInv_withOneDiag hW).foldl hW ks
  exact eq_simpleWalkSum_of_absorb (h.sound i j) fun l hnd hl =>
    hl ▸ h.complete i l hnd fun v _ => by simp [hks v]

end CycleAbsorbedResults

end MatrixPaths

end Cslib.Algorithms.ShortestPaths
