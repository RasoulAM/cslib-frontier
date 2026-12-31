/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.CounterMachine.Basic
public import CslibFrontier.Foundations.Computability.KleenePostJump
public import Mathlib.Computability.RE
import CslibFrontier.Computability.Machines.CounterMachine.MultiTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.BitsComputable
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Universality of counter machines

Counter machines (Minsky machines) recognize every recursively enumerable set of natural numbers
up to a computable translation of the input [Minsky1967]: for every r.e. predicate `P` there are a
counter machine `M` and a computable `f` with `P n ↔ M.Halts (f n)`. In particular the halting
problem many-one reduces to the halting of one fixed counter machine.

The proof goes through multi-tape Turing machines: `Turing.MultiTapeTM.isRE_of_rePred_enc` gives a
Turing machine over `Bool` with finitely many states halting on the unary encoding of exactly the
elements of `P`, and `Cslib.Machines.CounterMachine.exists_halts_iff_multiTapeTM` simulates it by a
counter machine. The translation `f n` is the unary word `n` written as a stack of base-`4` digits
(`Cslib.Machines.CounterMachine.OfMultiTape.listVal`), namely `2 * (4 ^ n - 1) / 3`.

## Main results

* `Cslib.Machines.CounterMachine.exists_of_rePred`: every r.e. predicate on `ℕ` reduces to the
  halting of a counter machine by a computable function.
* `Cslib.Machines.CounterMachine.exists_halting`: the diagonal halting set reduces to the halting
  of a counter machine by a computable function.

## References

* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967]
-/

public section

namespace Cslib.Machines.CounterMachine

open OfMultiTape

/-- The stack of the unary word `n` is the `n`-th iterate of `v ↦ 4 * v + 2` from `0`. -/
private theorem listVal_replicate (n : ℕ) :
    listVal (List.replicate n true) = (fun v => 4 * v + 2)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply', ← ih]
    rfl

/-- **Counter machines are universal.** Every recursively enumerable predicate on `ℕ` many-one
reduces, by a computable function, to the halting of some counter machine. -/
theorem exists_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    ∃ (M : CounterMachine) (f : ℕ → ℕ), Computable f ∧ ∀ n, P n ↔ M.Halts (f n) := by
  obtain ⟨k, State, hfin, tm, htm⟩ := Turing.MultiTapeTM.isRE_of_rePred_enc (L := {n | P n})
    (enc := Turing.MultiTapeTM.encUnary) (fun w => P w.length)
    (hP.comp Computable.list_length) fun n => by simp
  obtain ⟨M, hM⟩ := exists_halts_iff_multiTapeTM tm
  refine ⟨M, fun n => listVal (List.replicate n true), ?_, fun n => ?_⟩
  · have hiter : Primrec fun n : ℕ => (fun v => 4 * v + 2)^[n] 0 :=
      Primrec.nat_iterate Primrec.id (Primrec.const 0)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
          (Primrec.const 2)).to₂
    exact hiter.to_comp.of_eq fun n => (listVal_replicate n).symm
  · rw [hM]
    exact htm n

/-- **The halting problem reduces to a counter machine.** The diagonal halting set of partial
recursive functions many-one reduces, by a computable function, to the halting of some counter
machine. -/
theorem exists_halting :
    ∃ (M : CounterMachine) (f : ℕ → ℕ), Computable f ∧
      ∀ c, c ∈ Nat.RecursiveIn.KleenePost.halting ↔ M.Halts (f c) :=
  exists_of_rePred (Nat.Partrec.Code.eval_part.comp
    (Computable.ofNat Nat.Partrec.Code) Computable.id).dom_re

end Cslib.Machines.CounterMachine
