/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Algebra.BigOperators.Fin

/-!
# Summing a list of unary natural numbers

Unary addition increases the accumulator length by the value of the summand, which is bounded
by the length of the framed input list. This gives a polynomial bound for every prefix of the fold,
and lifts to fixed-arity `Fin n` sums via `List.finRange`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Sum a framed list of unary natural numbers, returning the sum in unary. -/
@[fun_prop]
theorem unary_sum : ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have houter := fst (encProd (encList encUnary) encUnary) encUnary
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (par := fun l : List ℕ => l) (list := fun l => l)
    (step := fun _ acc a => acc + a) id' id' (const 0) (unary_add' houter.snd' (snd _ _))
    (growth := fun l => (encList encUnary l).length) .self (fun l acc a ha => by
      have hlen := length_le_encList_of_mem encUnary ha
      simp only [encUnary_apply, List.length_replicate] at hlen ⊢
      omega)
  simpa only [← List.sum_eq_foldl_nat] using h

/-- Sum a fixed-arity `Fin n`-indexed family of unary natural numbers in polynomial time. -/
theorem unary_finSum {n : ℕ} {γ : Type} {eg : γ ↪ List Bool} {f : γ → Fin n → ℕ}
    (hf : ∀ i, ComputableInPolyTime (fun x => f x i) eg encUnary) :
    ComputableInPolyTime (fun x => ∑ i : Fin n, f x i) eg encUnary :=
  (unary_sum.comp
    (mapConst (List.finRange n) (f := f) fun i _ => hf i)).of_enc_eq
    fun _ => congrArg encUnary (by
      rw [← List.sum_ofFn, List.ofFn_eq_map]
      rfl)

end Turing.MultiTapeTM.ComputableInPolyTime
