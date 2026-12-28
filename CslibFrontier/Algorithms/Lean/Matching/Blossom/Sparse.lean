/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.VertexCover.Matching
import CslibFrontier.Algorithms.Lean.Matching.Blossom.Algorithm
import CslibFrontier.Foundations.Data.List.SumBounds

/-!
# Minimum-weight perfect matching with forbidden pairs and integer costs

This independent reduction uses the dense solver `edmondsMinPerfectMatching` on the complete
graph. For Boolean pair permissions on `Fin n`, compute the maximum absolute permitted cost
`W` once for even `n`, shift permitted integer costs by `W`, and charge `n * W + 1` for
each forbidden pair. A permitted perfect matching has shifted cost at most `n * W`. Every
perfect matching has the same number of pairs, so the shift preserves the ordering of permitted
matchings by total cost.

## Main definitions

* `edmondsMinPerfectMatchingSparse` returns an optional list of pairs. It rejects odd order
  and checks the dense solver's output for forbidden pairs.

## Main results

* `edmondsMinPerfectMatchingSparse_some` proves vertex coverage, permission, and minimum total
  integer cost under symmetric permissions and costs symmetric on permitted pairs.
* `edmondsMinPerfectMatchingSparse_none_iff` characterizes failure as nonexistence of a permitted
  perfect matching under symmetric permissions, with arbitrary costs.

## Limitations

The input uses a pair predicate and an integer cost function on `Fin n`. The reduction scans
all ordered pairs and runs on a complete graph. The results certify correctness of this reduction
and leave its running time unspecified.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

variable {n : ℕ}

private def weightBound (allowed : Fin n → Fin n → Bool) (cost : Fin n → Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin n => allowed e.1 e.2).sup
    fun e => (cost e.1 e.2).natAbs

private theorem natAbs_le_weightBound {allowed : Fin n → Fin n → Bool} (cost : Fin n → Fin n → ℤ)
    {a b : Fin n} (hab : allowed a b = true) : (cost a b).natAbs ≤ weightBound allowed cost :=
  Finset.le_sup (f := fun e : Fin n × Fin n => (cost e.1 e.2).natAbs)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)

private def shiftedCost (allowed : Fin n → Fin n → Bool) (cost : Fin n → Fin n → ℤ)
    (W : ℕ) (a b : Fin n) : ℕ :=
  if allowed a b then (cost a b + W).toNat else n * W + 1

private def sparseCost (allowed : Fin n → Fin n → Bool) (cost : Fin n → Fin n → ℤ)
    (W : ℕ) : Fin n → Fin n → ℕ :=
  symmCost (shiftedCost allowed cost W)

/-- Compute a minimum-cost perfect matching on `Fin n` for symmetric Boolean permissions and
integer costs symmetric on permitted pairs. Return `none` if no permitted perfect matching exists,
including when `n` is odd. -/
def edmondsMinPerfectMatchingSparse (allowed : Fin n → Fin n → Bool) (cost : Fin n → Fin n → ℤ) :
    Option (List (Fin n × Fin n)) :=
  if n % 2 = 0 then
    let W := weightBound allowed cost
    let M := edmondsMinPerfectMatching (sparseCost allowed cost W)
    if M.all (fun e => allowed e.1 e.2) then some M else none
  else none

variable {allowed : Fin n → Fin n → Bool} {cost : Fin n → Fin n → ℤ}

private theorem sparseCost_of_orientations {W : ℕ} {a b : Fin n} {P : ℕ → Prop}
    (hab : P (shiftedCost allowed cost W a b)) (hba : P (shiftedCost allowed cost W b a)) :
    P (sparseCost allowed cost W a b) := by
  unfold sparseCost symmCost
  split
  · exact hab
  · exact hba

private theorem sparseCost_le (hallowed : ∀ a b, allowed a b = allowed b a)
    {a b : Fin n} (hab : allowed a b = true) :
    sparseCost allowed cost (weightBound allowed cost) a b ≤ 2 * weightBound allowed cost := by
  have bound (i j : Fin n) (hij : allowed i j = true) :
      shiftedCost allowed cost (weightBound allowed cost) i j ≤ 2 * weightBound allowed cost := by
    simp only [shiftedCost, hij, ↓reduceIte]
    have h := natAbs_le_weightBound cost hij
    have hi : cost i j ≤ (cost i j).natAbs := Int.le_natAbs
    omega
  exact sparseCost_of_orientations (P := fun d => d ≤ 2 * weightBound allowed cost)
    (bound a b hab) (bound b a ((hallowed b a).trans hab))

private theorem sum_sparseCost_le (hallowed : ∀ a b, allowed a b = allowed b a)
    {M : List (Fin n × Fin n)} (hM : (endpoints M).Perm (List.finRange n))
    (hperm : ∀ e ∈ M, allowed e.1 e.2 = true) :
    (M.map fun e => sparseCost allowed cost (weightBound allowed cost) e.1 e.2).sum ≤
      n * weightBound allowed cost := by
  have h := List.sum_map_le_length_mul fun e he =>
    sparseCost_le (cost := cost) hallowed (hperm e he)
  rwa [Nat.cast_id, ← Nat.mul_assoc, Nat.mul_comm M.length 2,
    two_mul_length_eq_of_endpoints_perm hM, List.length_finRange] at h

private theorem sum_sparseCost_eq (hallowed : ∀ a b, allowed a b = allowed b a)
    (hcost : ∀ a b, allowed a b = true → cost a b = cost b a)
    {M : List (Fin n × Fin n)} (hM : ∀ e ∈ M, allowed e.1 e.2 = true) :
    ((M.map fun e => sparseCost allowed cost (weightBound allowed cost) e.1 e.2).sum : ℤ) =
      (M.map fun e => cost e.1 e.2).sum + M.length * (weightBound allowed cost : ℤ) := by
  have hedge (e : Fin n × Fin n) (he : e ∈ M) :
      (sparseCost allowed cost (weightBound allowed cost) e.1 e.2 : ℤ) =
        cost e.1 e.2 + weightBound allowed cost := by
    have hab := hM e he
    have hba := (hallowed e.2 e.1).trans hab
    have hnonneg : 0 ≤ cost e.1 e.2 + weightBound allowed cost := by
      have h := natAbs_le_weightBound cost hab
      have hneg : -cost e.1 e.2 ≤ (-cost e.1 e.2).natAbs := Int.le_natAbs
      rw [Int.natAbs_neg] at hneg
      omega
    apply sparseCost_of_orientations
      (P := fun d => (d : ℤ) = cost e.1 e.2 + weightBound allowed cost)
    · simpa only [shiftedCost, hab, ↓reduceIte] using Int.toNat_of_nonneg hnonneg
    · rw [shiftedCost, ite_eq_left hba, ← hcost _ _ hab, Int.toNat_of_nonneg hnonneg]
  rw [Nat.cast_list_sum, List.map_map, Function.comp_def, List.map_congr_left hedge]
  simp only [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul]

/-- A returned matching covers every vertex once, uses only permitted pairs, and minimizes
total integer cost among all permitted perfect matchings. -/
theorem edmondsMinPerfectMatchingSparse_some
    (hallowed : ∀ a b, allowed a b = allowed b a)
    (hcost : ∀ a b, allowed a b = true → cost a b = cost b a)
    {M : List (Fin n × Fin n)} (h : edmondsMinPerfectMatchingSparse allowed cost = some M) :
    (endpoints M).Perm (List.finRange n) ∧ (∀ e ∈ M, allowed e.1 e.2 = true) ∧
      ∀ M' : List (Fin n × Fin n), (endpoints M').Perm (List.finRange n) →
        (∀ e ∈ M', allowed e.1 e.2 = true) →
        (M.map fun e => cost e.1 e.2).sum ≤ (M'.map fun e => cost e.1 e.2).sum := by
  unfold edmondsMinPerfectMatchingSparse at h
  split at h
  next heven =>
    dsimp only at h
    split at h
    next hall =>
      obtain rfl := Option.some.inj h
      have hM := endpoints_edmondsMinPerfectMatching_perm
        (δ := sparseCost allowed cost (weightBound allowed cost)) (Nat.even_iff.mpr heven)
      have hperm := List.all_eq_true.mp hall
      refine ⟨hM, hperm, fun M' hM' hperm' => ?_⟩
      have hle := Int.ofNat_le.mpr (sum_edmondsMinPerfectMatching_le
        (δ := sparseCost allowed cost (weightBound allowed cost)) (symmCost_symm _) hM')
      rw [sum_sparseCost_eq hallowed hcost hperm, sum_sparseCost_eq hallowed hcost hperm'] at hle
      have hlen₁ := two_mul_length_eq_of_endpoints_perm hM
      have hlen₂ := two_mul_length_eq_of_endpoints_perm hM'
      have hlen :
          M'.length = (edmondsMinPerfectMatching (sparseCost allowed cost
            (weightBound allowed cost))).length := by
        omega
      rw [hlen] at hle
      exact le_of_add_le_add_right hle
    next => contradiction
  next => contradiction

/-- Failure is equivalent to nonexistence of a permitted perfect matching.
This characterization requires symmetry of permissions and holds for arbitrary costs. -/
theorem edmondsMinPerfectMatchingSparse_none_iff
    (hallowed : ∀ a b, allowed a b = allowed b a) :
    edmondsMinPerfectMatchingSparse allowed cost = none ↔
      ¬ ∃ M : List (Fin n × Fin n), (endpoints M).Perm (List.finRange n) ∧
        ∀ e ∈ M, allowed e.1 e.2 = true := by
  unfold edmondsMinPerfectMatchingSparse
  split
  next heven =>
    dsimp only
    split
    next hall =>
      simp only [Option.some_ne_none, false_iff, not_not]
      exact ⟨_, endpoints_edmondsMinPerfectMatching_perm (Nat.even_iff.mpr heven),
        List.all_eq_true.mp hall⟩
    next hnot =>
      simp only [true_iff]
      rintro ⟨M, hM, hperm⟩
      obtain ⟨e, he, hbad⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr hnot)
      have hbad := Bool.eq_false_iff.mpr hbad
      have hpen :
          sparseCost allowed cost (weightBound allowed cost) e.1 e.2 =
            n * weightBound allowed cost + 1 := by
        apply sparseCost_of_orientations (P := fun d => d = n * weightBound allowed cost + 1)
        · simp only [shiftedCost, hbad, Bool.false_eq_true, ↓reduceIte]
        · simp only [shiftedCost, (hallowed e.2 e.1).trans hbad, Bool.false_eq_true, ↓reduceIte]
      have hmem := List.mem_map_of_mem
        (f := fun e => sparseCost allowed cost (weightBound allowed cost) e.1 e.2) he
      have hlo := List.le_sum_of_mem hmem
      have hle := sum_edmondsMinPerfectMatching_le
        (δ := sparseCost allowed cost (weightBound allowed cost)) (symmCost_symm _) hM
      have hhi := sum_sparseCost_le (cost := cost) hallowed hM hperm
      rw [hpen] at hlo
      omega
  next hodd =>
    simp only [true_iff]
    rintro ⟨M, hM, _⟩
    have hlen := two_mul_length_eq_of_endpoints_perm hM
    rw [List.length_finRange] at hlen
    omega

/-! ### Boundary witnesses -/

-- The empty graph succeeds even when every pair is forbidden.
private example : edmondsMinPerfectMatchingSparse (n := 0) (fun _ _ => false) (fun _ _ => 0) =
    some [] := by
  generalize h : edmondsMinPerfectMatchingSparse (n := 0) (fun _ _ => false) (fun _ _ => 0) = result
  cases result with
  | none =>
    exact ((edmondsMinPerfectMatchingSparse_none_iff (fun _ _ => rfl)).mp h
      ⟨[], List.Perm.nil, fun _ he => False.elim (List.not_mem_nil he)⟩).elim
  | some M =>
    obtain ⟨hM, _, _⟩ := edmondsMinPerfectMatchingSparse_some (fun _ _ => rfl) (fun _ _ _ => rfl) h
    have hlen := two_mul_length_eq_of_endpoints_perm hM
    rw [List.length_finRange] at hlen
    rw [List.eq_nil_of_length_eq_zero (by omega : M.length = 0)]

-- The odd-order guard rejects even when all pairs are permitted.
private example : edmondsMinPerfectMatchingSparse (n := 3) (fun _ _ => true) (fun _ _ => 0) =
    none := rfl

-- At even order, forbidden pairs can prevent a perfect matching at zero cost bound.
private example : edmondsMinPerfectMatchingSparse (n := 2) (fun _ _ => false) (fun _ _ => 0) =
    none := by
  apply (edmondsMinPerfectMatchingSparse_none_iff (fun _ _ => rfl)).mpr
  rintro ⟨M, hM, hall⟩
  have hlen := two_mul_length_eq_of_endpoints_perm hM
  rw [List.length_finRange] at hlen
  cases M with
  | nil => simp at hlen
  | cons e M => exact Bool.false_ne_true (hall e List.mem_cons_self)

-- At even order, permitting every diagonal still cannot cover distinct vertices.
private example : edmondsMinPerfectMatchingSparse (n := 2) (fun a b => decide (a = b))
    (fun _ _ => -1) = none := by
  apply (edmondsMinPerfectMatchingSparse_none_iff (by decide)).mpr
  rintro ⟨M, hM, hall⟩
  cases M with
  | nil =>
    have hlen := two_mul_length_eq_of_endpoints_perm hM
    rw [List.length_finRange] at hlen
    simp at hlen
  | cons e M =>
    obtain ⟨a, b⟩ := e
    have hab : a = b := of_decide_eq_true (hall (a, b) List.mem_cons_self)
    subst b
    have hnd := hM.nodup_iff.mpr (List.nodup_finRange 2)
    exact (List.nodup_cons.mp hnd).1 List.mem_cons_self

-- The permitted four-cycle has perfect matchings of costs -6 and 2.
private def cycleAllowed (a b : Fin 4) : Bool := a.val % 2 != b.val % 2

private def cycleCost (a b : Fin 4) : ℤ := if a.val / 2 = b.val / 2 then -3 else 1

private example :
    ∃ M, edmondsMinPerfectMatchingSparse cycleAllowed cycleCost = some M ∧
      (M.map fun e => cycleCost e.1 e.2).sum = -6 := by
  have hallowed : ∀ a b, cycleAllowed a b = cycleAllowed b a := by decide
  have hcost : ∀ a b, cycleAllowed a b = true → cycleCost a b = cycleCost b a := by decide
  let best : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]
  have hbest : (endpoints best).Perm (List.finRange 4) := List.Perm.refl _
  have hbestAllowed : ∀ e ∈ best, cycleAllowed e.1 e.2 = true := by decide
  generalize h : edmondsMinPerfectMatchingSparse cycleAllowed cycleCost = result
  cases result with
  | none =>
    exact ((edmondsMinPerfectMatchingSparse_none_iff hallowed).mp h
      ⟨best, hbest, hbestAllowed⟩).elim
  | some M =>
    obtain ⟨hM, _, hmin⟩ := edmondsMinPerfectMatchingSparse_some hallowed hcost h
    refine ⟨M, rfl, le_antisymm (hmin best hbest hbestAllowed) ?_⟩
    have hlen := two_mul_length_eq_of_endpoints_perm hM
    rw [List.length_finRange] at hlen
    have hlo : (M.length : ℤ) * (-3) ≤ (M.map fun e => cycleCost e.1 e.2).sum := by
      apply List.length_mul_le_sum_map
      intro e _
      unfold cycleCost
      split <;> decide
    omega

private example :
    let other : List (Fin 4 × Fin 4) := [(0, 3), (1, 2)]
    (endpoints other).Perm (List.finRange 4) ∧ (∀ e ∈ other, cycleAllowed e.1 e.2 = true) ∧
      (other.map fun e => cycleCost e.1 e.2).sum = 2 := by
  refine ⟨?_, by decide, rfl⟩
  exact (List.Perm.cons 0 ((List.Perm.swap 1 3 [2]).trans
    (List.Perm.cons 1 (List.Perm.swap 2 3 []))))

end Cslib.Algorithms.Lean.Matching
