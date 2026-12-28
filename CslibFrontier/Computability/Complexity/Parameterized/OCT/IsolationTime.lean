/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Isolation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PrimeSearch
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Tactic.PolyTime

/-!
# Computing the matching isolation family

Compute the first prime above the threshold by bounded search. Read the index in that base
and sum the modular evaluations in the packing radix. Intermediate powers remain in binary.
A unary budget covering the isolation bound permits conversion of the results to unary.

## Main results

* `Cslib.Complexity.OCT.Isolation.weightAt_eq` identifies numeric entries with the typed weights.
* `Cslib.Complexity.OCT.Isolation.computableInPolyTime_weightAt` computes a single weight.
-/

public section

namespace Cslib.Complexity.OCT.Isolation

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {L B : α → ℕ}

/-- The numeric isolation weight at row `a` and column `b` for evaluation index `j`.
The exponent uses the column first, matching the transposition in `weights`. -/
def weightAt (L j a b : ℕ) : ℕ :=
  let p := prime L
  Nat.ofDigits (radix L p) (List.ofFn fun i : Fin (rounds L) =>
    (j / p ^ i.val) ^ (a + L * b) % p)

/-- On valid coordinates the numeric computation gives the prescribed isolation weight. -/
theorem weightAt_eq (L : ℕ) (j : Fin (count L)) (a b : Fin L) :
    weightAt L j a b = weights L j a b := by
  let p := prime L
  suffices ∀ n j : ℕ, Nat.ofDigits (radix L p) (List.ofFn fun i : Fin n =>
      (j / p ^ i.val) ^ (a.val + L * b.val) % p) = packed L p n j b a from this _ _
  intro n
  induction n with
  | zero => simp [packed]
  | succ n ih =>
    intro j
    rw [Nat.ofDigits_ofFn_succ, packed, update, ← ih, add_comm]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      Nat.div_div_eq_div_mul, digit, ZMod.natCast_mod, ← Nat.cast_pow, ZMod.val_natCast]
    rfl

private theorem prime_time (hL : ComputableInPolyTime L enc encUnary) :
    ComputableInPolyTime (fun x => prime (L x)) enc encUnary := by
  have ht : ComputableInPolyTime (fun x => threshold (L x)) enc encUnary := by
    unfold threshold
    polytime
  apply (unary_leastPrimeIn (unary_add' ht (const 1)) (unary_mul' (const 2) ht)).of_enc_eq
  intro x
  obtain ⟨hp, hlo, hhi⟩ := prime_spec (L x)
  congr 1
  symm
  apply leastPrimeIn_eq_of_least hp hlo hhi
  intro q hq hqlo
  by_contra! hlt
  exact (lt_prime_iff _ _).mp hlt q le_rfl ⟨hq, hqlo, hlt.le.trans hhi⟩

/-- Compute the weight bound in unary when it fits a supplied unary budget. -/
theorem computableInPolyTime_bound (hL : ComputableInPolyTime L enc encUnary)
    (hB : ComputableInPolyTime B enc encUnary) (h : ∀ x, bound (L x) ≤ B x) :
    ComputableInPolyTime (fun x => bound (L x)) enc encUnary := by
  apply binary_to_unary_bounded _ hB h
  unfold bound rounds threshold
  polytime

/-- Compute the number of evaluation indices in unary under the same budget. -/
theorem computableInPolyTime_count (hL : ComputableInPolyTime L enc encUnary)
    (hBound : ComputableInPolyTime (fun x => bound (L x)) enc encUnary) :
    ComputableInPolyTime (fun x => count (L x)) enc encUnary := by
  have hp := prime_time hL
  apply binary_to_unary_bounded _ hBound fun x => count_le (L x)
  unfold count rounds
  polytime

/-- Compute a numeric weight in unary. All coordinates are total, including off-grid inputs. -/
theorem computableInPolyTime_weightAt {j a b : α → ℕ}
    (hL : ComputableInPolyTime L enc encUnary)
    (hBound : ComputableInPolyTime (fun x => bound (L x)) enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => weightAt (L x) (j x) (a x) (b x)) enc encUnary := by
  refine binary_to_unary_bounded ?_ hBound ?_
  · let p (x : α) := prime (L x)
    have hp : ComputableInPolyTime p enc encUnary := prime_time hL
    let term (x : α) (i : ℕ) :=
      (j x / p x ^ i) ^ (a x + L x * b x) % p x * radix (L x) (p x) ^ i
    have ht : ComputableInPolyTime (fun q : α × ℕ => term q.1 q.2)
        (encProd enc encUnary) encNat := by
      unfold term radix
      polytime
    apply (binary_sum.comp (mapWithInput (f := term) (unary_range'
      (unary_add' ((unary_clog_const 2).comp hL) (const 1))) ht)).of_enc_eq
    intro x
    simp only [weightAt, Nat.ofDigits_ofFn_eq_sum, Function.comp_apply, List.sum_map_range]
    rfl
  · intro x
    refine le_trans ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (prime_spec (L x)).2.2) _)
    apply Nat.le_of_lt
    apply Nat.ofDigits_ofFn_lt
    intro i
    exact (Nat.mod_lt _ (prime_spec (L x)).1.pos).trans_le (by simp [radix, add_mul])

end Cslib.Complexity.OCT.Isolation
