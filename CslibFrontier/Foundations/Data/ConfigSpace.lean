/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Nat.Bitwise.SumTree
public import CslibFrontier.Tactic.CheckNatIntervals
public import Mathlib.Data.List.ProdSigma
import CslibFrontier.Foundations.Data.List.Product
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite configuration spaces for kernel-checked quantification and counting

A `Cslib.ConfigSpace α` pairs a complete, duplicate-free enumeration `elems : List α` with
`Bool`-valued universal quantification (`all`) and exact `ℕ`-valued counting (`count`) that need
not materialize `elems` or build a `Decidable` proof tree during kernel reduction.

* `Cslib.ConfigSpace.fin` delegates `all` to `Cslib.checkNatInterval` and `count` to
  `Cslib.BitString.sumTree` at balanced binary-tree depth `0` for `n ≤ 1` and `(n - 1).log2 + 1`
  for `n ≥ 2`, keeping recursion depth logarithmic in `n` rather than linear in `n`.
* `Cslib.ConfigSpace.prod` nests `all` directly over the two factors without constructing the
  product list or performing `ℕ` division and modulo, and sums `S₂.count` over `S₁.elems`;
  `Cslib.ConfigSpace.count_prod_and` rewrites `count` on a separable conjunction into the product
  of the two factor counts.
* `Cslib.ConfigSpace.bool` and `Cslib.ConfigSpace.mapEquiv` build the two-element Boolean space and
  transport an existing space along an equivalence.

When closing a `ConfigSpace.all` or `ConfigSpace.count` goal by reflection, prefer
`decide +kernel` over plain `decide` so reduction runs once in the kernel without duplicating work
in the elaborator. The depth bounds above describe recursion depth of the `Bool` and `ℕ` folds,
not running time in a machine model.

## Main definitions

* `Cslib.ConfigSpace`: finite space with `card`, `elems`, `all`, `count`, and their soundness and
  completeness laws.
* `Cslib.ConfigSpace.bool`, `Cslib.ConfigSpace.fin`, `Cslib.ConfigSpace.prod`,
  `Cslib.ConfigSpace.mapEquiv`: base spaces and combinators.

## Main results

* `Cslib.ConfigSpace.card_filter_eq_count`: rewrites a `Finset.univ.filter` cardinality to
  `ConfigSpace.count` without requiring `DecidableEq`.
* `Cslib.ConfigSpace.count_prod_and`: exact factorization of `count` on `ConfigSpace.prod` for
  separable predicates `fun z => p z.1 && q z.2`.
-/

public section

namespace Cslib

/-- A finite configuration space over `α` equipped with a complete, duplicate-free enumeration,
a sound and complete `Bool`-valued universal quantifier, and an exact `ℕ`-valued counter. -/
structure ConfigSpace (α : Type*) where
  /-- Exact cardinality of `α`. -/
  card : ℕ
  /-- Complete, duplicate-free list of all elements of `α`. -/
  elems : List α
  /-- Universal `Bool` quantifier; may short-circuit and avoid constructing `elems`. -/
  all : (α → Bool) → Bool
  /-- Exact count of elements satisfying a `Bool` predicate. -/
  count : (α → Bool) → ℕ
  /-- Every element of `α` appears in `elems`. -/
  mem_elems : ∀ x : α, x ∈ elems
  /-- `elems` has no duplicates. -/
  nodup_elems : elems.Nodup
  /-- `elems.length` equals `card`. -/
  length_elems : elems.length = card
  /-- Soundness and completeness of `all`. -/
  all_eq_true_iff : ∀ p : α → Bool, all p = true ↔ ∀ x : α, p x = true
  /-- `count` agrees with `elems.countP`. -/
  count_eq_countP : ∀ p : α → Bool, count p = elems.countP p

namespace ConfigSpace

variable {α β : Type*}

attribute [simp] mem_elems
attribute [simp, scoped grind =] length_elems

/-- Soundness of `S.all` for universal `Bool` predicates, with `p` inferred from the goal. -/
theorem forall_of_all (S : ConfigSpace α) {p : α → Bool} (h : S.all p = true) :
    ∀ x : α, p x = true :=
  (S.all_eq_true_iff p).mp h

private theorem card_filter_eq_countP [Fintype α] {xs : List α}
    (hmem : ∀ x : α, x ∈ xs) (hnodup : xs.Nodup) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = xs.countP (fun x => decide (P x)) := by
  have huniv : (⟨↑xs, hnodup⟩ : Finset α) = Finset.univ := Finset.eq_univ_of_forall hmem
  rw [← huniv, Finset.card_def, Finset.filter_val, Multiset.filter_coe, Multiset.coe_card,
    ← List.countP_eq_length_filter]

/-- Counting a decidable predicate over `Finset.univ` equals `S.count` on its `decide`
indicator. -/
theorem card_filter_eq_count [Fintype α] (S : ConfigSpace α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = S.count (fun x => decide (P x)) :=
  (card_filter_eq_countP S.mem_elems S.nodup_elems P).trans (S.count_eq_countP _).symm

/-! ### Base spaces and combinators -/

/-- The two-element configuration space `Bool`. -/
@[expose] def bool : ConfigSpace Bool where
  card := 2
  elems := [false, true]
  all p := p false && p true
  count p := (p false).toNat + (p true).toNat
  mem_elems b := by cases b <;> simp
  nodup_elems := by decide
  length_elems := rfl
  all_eq_true_iff p := by
    simp only [Bool.and_eq_true]
    exact ⟨fun ⟨hf, ht⟩ b => by cases b <;> assumption, fun h => ⟨h false, h true⟩⟩
  count_eq_countP p := by
    cases hf : p false <;> cases ht : p true <;> simp [hf, ht]

private theorem checkNatInterval_complete (test : ℕ → Bool) (depth offset : ℕ)
    (h : ∀ i < 2 ^ depth, test (offset + i) = true) :
    checkNatInterval test depth offset = true := by
  induction depth generalizing offset with
  | zero => exact h 0 Nat.one_pos
  | succ depth ih =>
    change (checkNatInterval test depth offset &&
      checkNatInterval test depth (offset + 2 ^ depth)) = true
    rw [Bool.and_eq_true]
    refine ⟨ih offset fun i hi => h i (by rw [Nat.pow_succ]; omega),
      ih (offset + 2 ^ depth) fun i hi => ?_⟩
    rw [Nat.add_assoc]
    exact h (2 ^ depth + i) (by rw [Nat.pow_succ]; omega)

private theorem le_two_pow_finDepth (n : ℕ) :
    n ≤ 2 ^ (if n ≤ 1 then 0 else (n - 1).log2 + 1) := by
  split_ifs with h
  · simpa using h
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-- Configuration space over `Fin n` whose `all` and `count` fold by balanced binary recursion
via `Cslib.checkNatInterval` and `Cslib.BitString.sumTree` at depth `0` for `n ≤ 1` and
`(n - 1).log2 + 1` for `n ≥ 2`. -/
@[expose] def fin (n : ℕ) : ConfigSpace (Fin n) where
  card := n
  elems := List.finRange n
  all p :=
    checkNatInterval (fun i => if h : i < n then p ⟨i, h⟩ else true)
      (if n ≤ 1 then 0 else (n - 1).log2 + 1) 0
  count p :=
    BitString.sumTree (fun i => if h : i < n then p ⟨i, h⟩ else false)
      (if n ≤ 1 then 0 else (n - 1).log2 + 1) 0
  mem_elems := List.mem_finRange
  nodup_elems := List.nodup_finRange n
  length_elems := List.length_finRange
  all_eq_true_iff p := by
    have hd := le_two_pow_finDepth n
    constructor
    · intro h ⟨i, hi⟩
      simpa [hi] using checkNatInterval_sound _ _ 0 i (lt_of_lt_of_le hi hd) h
    · intro h
      refine checkNatInterval_complete _ _ 0 fun i _ => ?_
      simp only [Nat.zero_add]
      split_ifs with hi
      · exact h ⟨i, hi⟩
      · rfl
  count_eq_countP p := by
    have hd := le_two_pow_finDepth n
    rw [BitString.sumTree_eq_sum]
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [← Finset.sum_subset (Finset.range_mono hd) fun i _ hi => by
      simp [Finset.mem_range.not.mp hi]]
    rw [← Fin.sum_univ_eq_sum_range]
    have hcard : (List.finRange n).countP p =
        (Finset.univ.filter fun i : Fin n => p i = true).card := by
      simpa using (card_filter_eq_countP List.mem_finRange (List.nodup_finRange n)
        (fun i => p i = true)).symm
    rw [hcard, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.isLt, ↓reduceDIte]
    cases p i <;> rfl

/-- Cartesian product of two configuration spaces. `all` nests directly without materializing
`elems` or performing `ℕ` division and modulo; `count` sums `S₂.count` over `S₁.elems`. -/
@[expose] def prod (S₁ : ConfigSpace α) (S₂ : ConfigSpace β) : ConfigSpace (α × β) where
  card := S₁.card * S₂.card
  elems := S₁.elems ×ˢ S₂.elems
  all p := S₁.all fun x => S₂.all fun y => p (x, y)
  count p := (S₁.elems.map fun x => S₂.count fun y => p (x, y)).sum
  mem_elems := fun (x, y) => List.mem_product.mpr ⟨S₁.mem_elems x, S₂.mem_elems y⟩
  nodup_elems := S₁.nodup_elems.product S₂.nodup_elems
  length_elems := by rw [List.length_product, S₁.length_elems, S₂.length_elems]
  all_eq_true_iff p := by simp only [S₁.all_eq_true_iff, S₂.all_eq_true_iff, Prod.forall]
  count_eq_countP p := by
    change _ = (S₁.elems.flatMap fun x => S₂.elems.map (x, ·)).countP p
    rw [List.countP_flatMap]
    simp only [Function.comp_def, List.countP_map, S₂.count_eq_countP]

/-- Transport a `ConfigSpace` along an equivalence `e : α ≃ β`. -/
@[expose] def mapEquiv (S : ConfigSpace α) (e : α ≃ β) : ConfigSpace β where
  card := S.card
  elems := S.elems.map e
  all p := S.all fun x => p (e x)
  count p := S.count fun x => p (e x)
  mem_elems y := List.mem_map.mpr ⟨e.symm y, S.mem_elems _, e.apply_symm_apply y⟩
  nodup_elems := S.nodup_elems.map e.injective
  length_elems := by rw [List.length_map, S.length_elems]
  all_eq_true_iff p := by
    rw [S.all_eq_true_iff]
    exact ⟨fun h y => by simpa using h (e.symm y), fun h x => h (e x)⟩
  count_eq_countP p := by
    rw [S.count_eq_countP, List.countP_map]
    rfl

/-- Exact factorization of `count` on a Cartesian product for separable predicates. -/
theorem count_prod_and (S₁ : ConfigSpace α) (S₂ : ConfigSpace β)
    (p : α → Bool) (q : β → Bool) :
    (S₁.prod S₂).count (fun z => p z.1 && q z.2) = S₁.count p * S₂.count q := by
  rw [(S₁.prod S₂).count_eq_countP, S₁.count_eq_countP, S₂.count_eq_countP,
    List.countP_eq_length_filter, List.countP_eq_length_filter, List.countP_eq_length_filter]
  change ((S₁.elems ×ˢ S₂.elems).filter fun z => p z.1 && q z.2).length = _
  rw [← List.filter_filter, ForMathlib.List.filter_product_right,
    ForMathlib.List.filter_product_left, List.length_product]

/-- Cardinality of `ConfigSpace.bool`. -/
@[simp, scoped grind =]
theorem card_bool : bool.card = 2 := rfl

/-- Cardinality of `ConfigSpace.fin`. -/
@[simp, scoped grind =]
theorem card_fin (n : ℕ) : (fin n).card = n := rfl

/-- Cardinality of `ConfigSpace.prod`. -/
@[simp, scoped grind =]
theorem card_prod (S₁ : ConfigSpace α) (S₂ : ConfigSpace β) :
    (S₁.prod S₂).card = S₁.card * S₂.card := rfl

/-- Cardinality of `ConfigSpace.mapEquiv`. -/
@[simp, scoped grind =]
theorem card_mapEquiv (S : ConfigSpace α) (e : α ≃ β) :
    (S.mapEquiv e).card = S.card := rfl

-- Boundary witnesses for `fin 0`, `fin 1`, and `fin 2`, plus scoped `grind` rules on `card`.
private example :
    (fin 0).all (fun _ => false) = true ∧ (fin 0).count (fun _ => true) = 0 ∧
      (fin 1).all (fun _ => false) = false ∧ (fin 1).count (fun _ => true) = 1 ∧
      (fin 2).all (fun i => i.val < 2) = true ∧ (fin 2).count (fun i => i.val == 1) = 1 := by
  decide +kernel

private example (e : Bool × Fin 3 ≃ Fin 6) :
    ((bool.prod (fin 3)).mapEquiv e).elems.length = 6 := by
  grind

end ConfigSpace

end Cslib
