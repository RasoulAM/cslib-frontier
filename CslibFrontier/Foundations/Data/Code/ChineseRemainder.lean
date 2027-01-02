/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Sort

/-!
# Chinese remainder codes

A pair of messages can agree only on positions whose moduli have product strictly below the
message bound. With increasing prime moduli this yields the Hamming distance bound of
[GuruswamiRudraSudan2025, Exercise 5.17].
-/

public section

namespace Cslib.Code

open Finset

variable {n k : ℕ} {p : Fin n → ℕ} {x y K : ℕ}

/-- The product of the moduli at differing positions exceeds the total product divided by
the message bound, stated by cross multiplication to avoid rounding. -/
theorem prod_lt_mul_prod_ne_mod (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hx : x < K) (hy : y < K) (hne : x ≠ y) :
    (∏ i, p i) < K * ∏ i with x % p i ≠ y % p i, p i := by
  let S : Finset (Fin n) := {i | x % p i = y % p i}
  have he : x ≡ y [MOD ∏ i ∈ S, p i] := by
    rw [← prod_map_toList]
    refine (Nat.modEq_list_map_prod_iff ((nodup_toList S).pairwise_of_forall_ne
      fun i _ j _ hij => (Nat.coprime_primes (hp i) (hp j)).2 (hi.ne hij))).2 ?_
    exact fun i h => (mem_filter.1 (mem_toList.1 h : i ∈ S)).2
  have hlt : ∏ i ∈ S, p i < K := by
    by_contra! h
    exact hne (he.eq_of_lt_of_lt (hx.trans_le h) (hy.trans_le h))
  rw [← prod_filter_mul_prod_filter_not univ (fun i => x % p i = y % p i) p]
  exact Nat.mul_lt_mul_of_pos_right hlt (prod_pos fun i _ => (hp i).pos)

/-- Distinct messages below the product of the first `k` primes in an increasing list
differ in at least `n - k + 1` residue coordinates. -/
theorem le_hammingDist_mod (hp : ∀ i, (p i).Prime) (hm : StrictMono p) (hk : k ≤ n)
    (hx : x < ∏ i : Fin k, p (Fin.castLE hk i))
    (hy : y < ∏ i : Fin k, p (Fin.castLE hk i)) (hne : x ≠ y) :
    n - k + 1 ≤ hammingDist (fun i => x % p i) (fun i => y % p i) := by
  let S : Finset (Fin n) := {i | x % p i = y % p i}
  have hcard : #S + hammingDist (fun i => x % p i) (fun i => y % p i) = n :=
    (card_filter_add_card_filter_not _).trans (card_fin n)
  by_contra! h
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (s := S) (n := k) (by omega)
  let e := T.orderEmbOfFin ht
  have hl : ∀ i : Fin k, i.val ≤ (e i).val := by
    cases k with
    | zero => exact fun i => Fin.elim0 i
    | succ k =>
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (e.strictMono i.castSucc_lt_succ))
  have hprod : (∏ i : Fin k, p (Fin.castLE hk i)) ≤ ∏ i ∈ S, p i := by
    refine prod_le_prod_of_injOn₀ e e.injective.injOn ?_ (fun i _ => hm.monotone (hl i))
      (fun _ _ => Nat.zero_le _) (fun i _ _ => (hp i).pos)
    exact image_subset_iff.2 fun i _ => hT (T.orderEmbOfFin_mem ht i)
  have hlt := prod_lt_mul_prod_ne_mod hp hm.injective hx hy hne
  rw [← prod_filter_mul_prod_filter_not univ (fun i => x % p i = y % p i) p] at hlt
  exact (Nat.mul_le_mul_right _ hprod).not_gt hlt

end Cslib.Code
