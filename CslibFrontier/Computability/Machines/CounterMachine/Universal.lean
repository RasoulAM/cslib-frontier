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
import CslibFrontier.Computability.Machines.CounterMachine.Gadgets
import CslibFrontier.Computability.Machines.CounterMachine.MultiTape
import CslibFrontier.Computability.Machines.Turing.SingleTape.Partrec
import CslibFrontier.Foundations.Computability.StateTransition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.BitsComputable
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Universality of counter machines

Counter machines (Minsky machines) recognize exactly the recursively enumerable sets of natural
numbers [Minsky1967]: a predicate `P` on `ℕ` is r.e. exactly when there is a counter machine `M`
with `P n ↔ M.Halts n` for all `n`, the input `n` sitting in register `0` as usual. In particular
the halting problem many-one reduces to the halting of one fixed counter machine.

The halting set of a counter machine is r.e. because the step function, restricted to the
finitely many registers the program names, is primitive recursive, and running a computable step
function to completion is partial recursive (`Computable.stateTransition_eval`).

Conversely, `Turing.MultiTapeTM.isRE_of_rePred_enc` gives a Turing machine over `Bool` with
finitely many states halting on the unary encoding of exactly the elements of `P`, and
`Cslib.Machines.CounterMachine.exists_halts_iff_multiTapeTM` simulates it by a counter machine
that expects the unary word `n` as a stack of base-`4` digits
(`Cslib.Machines.CounterMachine.OfMultiTape.listVal`), namely `2 * (4 ^ n - 1) / 3`. A preamble
loop, prepended with `Cslib.Machines.CounterMachine.prepend`, turns the input `n` into this stack by
pushing the digit `2` onto register `0` `n` times.

## Main results

* `Cslib.Machines.CounterMachine.rePred_halts`: the halting set of a counter machine is
  recursively enumerable.
* `Cslib.Machines.CounterMachine.rePred_iff_exists`: a predicate on `ℕ` is recursively enumerable
  exactly when it is the halting set of some counter machine.
* `Cslib.Machines.CounterMachine.exists_halting`: the diagonal halting set is the halting set of
  some counter machine.

## References

* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967]
-/

public section

namespace Cslib.Machines.CounterMachine

open OfMultiTape StateTransition Function Relation
open Cslib.ForMathlib.StateTransition (eval_of_map_step)

/-! ### From unary input to the input stack -/

/-- One step `v ↦ 4 * v + 2` of building the input stack: push the digit of the letter `true`. -/
private abbrev pushTrue (v : ℕ) : ℕ := 4 * v + 2

/-- The stack of the unary word `n` is the `n`-th iterate of `pushTrue` from `0`. -/
private theorem listVal_replicate (n : ℕ) :
    listVal (List.replicate n true) = pushTrue^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply', ← ih]
    rfl

/-- The preamble: move the input from register `0` to the counter register `2`, then, while the
counter is nonzero, decrement it and push the digit `2` onto register `0` (temporary register
`1`). It ends at address `13`. -/
private def preamble : List Instr :=
  transfer 0 2 0 ++ [.dec 2 3 13] ++ mulAdd 0 1 4 2 3 ++ [.dec 1 2 2]

private theorem length_preamble : preamble.length = 13 := rfl

/-- The loop of the preamble, from its head at address `2`. -/
private theorem preamble_loop {M : CounterMachine} (h : M.HasCode 0 preamble) :
    ∀ (m : ℕ) (regs : ℕ → ℕ), regs 2 = m → regs 1 = 0 →
      Reaches₁ M.step ⟨2, regs⟩ ⟨13, update (update regs 0 (pushTrue^[m] (regs 0))) 2 0⟩ := by
  simp only [preamble, HasCode.append_iff, length_transfer] at h
  obtain ⟨⟨⟨-, hhead⟩, hbody⟩, hjump⟩ := h
  have hhead : M.prog[2]? = some (.dec 2 3 13) := hhead.single
  have hjump : M.prog[12]? = some (.dec 1 2 2) := hjump.single
  intro m
  induction m with
  | zero =>
    intro regs h2 _
    refine reaches₁_of_step ((step_dec_zero hhead h2).trans ?_)
    congr 2
    funext x
    simp only [update_apply, Function.iterate_zero, id]
    split_ifs <;> subst_vars <;> simp_all
  | succ m ih =>
    intro regs h2 h1
    have s1 := mulAdd_spec (show 0 < 4 by omega) hbody (show (0 : ℕ) ≠ 1 by omega)
      (regs := update regs 2 m) (by simp [h1])
    have s2 := step_dec_zero hjump (regs := update (update regs 2 m) 0
      (4 * update regs 2 m 0 + 2)) (by simp [h1])
    have s3 := ih (update (update regs 2 m) 0 (4 * update regs 2 m 0 + 2)) (by simp) (by simp [h1])
    have key : update (update regs 0 (pushTrue^[m + 1] (regs 0))) 2 0 =
        update (update (update (update regs 2 m) 0 (4 * update regs 2 m 0 + 2)) 0
          (pushTrue^[m] (update (update regs 2 m) 0 (4 * update regs 2 m 0 + 2) 0))) 2 0 := by
      rw [Function.iterate_succ_apply]
      funext x
      simp only [update_apply]
      split_ifs <;> simp_all
    rw [key]
    exact Reaches₁.head_step (step_dec_succ hhead h2)
      (s1.trans (TransGen.head (Option.mem_def.mpr s2) s3)).to_reflTransGen

/-- **The preamble.** From the initial configuration on `n`, a machine starting with the preamble
reaches its end with the initial registers on `pushTrue^[n] 0`. -/
private theorem preamble_spec {M : CounterMachine} (h : M.HasCode 0 preamble) (n : ℕ) :
    Reaches M.step (init n) ⟨13, (init (pushTrue^[n] 0)).regs⟩ := by
  have s1 := transfer_spec (HasCode.append_iff.mp (HasCode.append_iff.mp
    (HasCode.append_iff.mp h).1).1).1 (show (0 : ℕ) ≠ 2 by omega) (init n).regs
  have s2 := preamble_loop h n (update (update (init n).regs 2
    ((init n).regs 2 + (init n).regs 0)) 0 0) (by simp [init]) (by simp [init])
  have key : (init (pushTrue^[n] 0)).regs = update (update (update (update (init n).regs 2
      ((init n).regs 2 + (init n).regs 0)) 0 0) 0 (pushTrue^[n] (update (update (init n).regs 2
      ((init n).regs 2 + (init n).regs 0)) 0 0 0))) 2 0 := by
    funext x
    simp only [init, update_apply]
    split_ifs <;> simp_all
  rw [key]
  exact (s1.trans s2).to_reflTransGen

/-! ### Halting sets are recursively enumerable -/

/-- A configuration restricted to the registers the program names. -/
private def encCfg (M : CounterMachine) (c : Cfg) : ℕ × List ℕ :=
  (c.pc, (List.range M.maxRegister).map c.regs)

/-- An instruction as data: the register and target of an increment, or the register and the two
targets of a decrement. -/
private def instrData : Instr → (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  | .inc r next => .inl (r, next)
  | .dec r next onZero => .inr (r, next, onZero)

/-- The step of `M` on restricted configurations. -/
private def encStep (M : CounterMachine) (x : ℕ × List ℕ) : Option (ℕ × List ℕ) :=
  ((M.prog.map instrData)[x.1]?).map fun i => i.elim
    (fun i => (i.2, x.2.set i.1 (x.2.getD i.1 0 + 1)))
    (fun i => if x.2.getD i.1 0 = 0 then (i.2.2, x.2)
      else (i.2.1, x.2.set i.1 (x.2.getD i.1 0 - 1)))

private theorem primrec_encStep (M : CounterMachine) : Primrec (encStep M) := by
  have hl : Primrec₂ fun (x : ℕ × List ℕ) (i : ℕ × ℕ) => x.2.getD i.1 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hl' : Primrec₂ fun (x : ℕ × List ℕ) (i : ℕ × ℕ × ℕ) => x.2.getD i.1 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  refine Primrec.option_map ((Primrec.list_getElem?₁ _).comp Primrec.fst) ?_
  refine Primrec.sumCasesOn Primrec.snd ?_ ?_
  · exact Primrec.pair (Primrec.snd.comp Primrec.snd)
      (Primrec.list_set.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.succ.comp (hl.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))))
  · refine Primrec.ite (Primrec.eq.comp (hl'.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)) ?_ ?_
    · exact Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    · exact Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd)))
        (Primrec.list_set.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.fst.comp Primrec.snd)
            (Primrec.pred.comp (hl'.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))))

private theorem getD_encCfg {M : CounterMachine} {r : ℕ} (hr : r < M.maxRegister)
    (regs : ℕ → ℕ) : ((List.range M.maxRegister).map regs).getD r 0 = regs r := by
  rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map, List.getElem_range]

private theorem set_encCfg {M : CounterMachine} {r : ℕ} (v : ℕ) (regs : ℕ → ℕ) :
    ((List.range M.maxRegister).map regs).set r v =
      (List.range M.maxRegister).map (update regs r v) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_set, List.getElem_map, List.getElem_range, update_apply]
  by_cases hi : i = r
  · simp [hi]
  · simp [hi, Ne.symm hi]

private theorem map_step_encCfg (M : CounterMachine) (c : Cfg) :
    (M.step c).map (encCfg M) = encStep M (encCfg M c) := by
  unfold step encStep encCfg
  simp only [List.getElem?_map]
  rcases h : M.prog[c.pc]? with _ | ins
  · rfl
  · have hr := reg_lt_maxRegister (List.mem_of_getElem? h)
    rcases ins with ⟨r, n⟩ | ⟨r, n, z⟩ <;> simp only [Instr.reg] at hr
    · simp only [Option.map_some, instrData, Sum.elim_inl, getD_encCfg hr, set_encCfg]
    · simp only [Option.map_some, instrData, Sum.elim_inr, getD_encCfg hr]
      split_ifs <;> simp [set_encCfg]

/-- **The halting set of a counter machine is recursively enumerable.** -/
theorem rePred_halts (M : CounterMachine) : REPred M.Halts := by
  have hregs : Primrec₂ fun (n i : ℕ) => (init n).regs i :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst
      (Primrec.const 0)).of_eq fun x => by simp [init, update_apply]
  have hinit : Primrec fun n => encCfg M (init n) :=
    Primrec.pair (Primrec.const 0) (Primrec.list_map (Primrec.const _) hregs)
  refine (((primrec_encStep M).to_comp.stateTransition_eval).comp hinit.to_comp).dom_re.of_eq
    fun n => ?_
  rw [eval_of_map_step (map_step_encCfg M)]
  rfl

/-! ### Universality -/

/-- **Counter machines are universal.** A predicate on `ℕ` is recursively enumerable exactly when
it is the halting set of some counter machine. -/
theorem rePred_iff_exists {P : ℕ → Prop} :
    REPred P ↔ ∃ M : CounterMachine, ∀ n, P n ↔ M.Halts n := by
  refine ⟨fun hP => ?_, fun ⟨M, hM⟩ => (rePred_halts M).of_eq fun n => (hM n).symm⟩
  obtain ⟨k, State, hfin, tm, htm⟩ := Turing.MultiTapeTM.isRE_of_rePred_enc (L := {n | P n})
    (enc := Turing.MultiTapeTM.encUnary) (fun w => P w.length)
    (hP.comp Computable.list_length) fun n => by simp
  obtain ⟨M, hM⟩ := exists_halts_iff_multiTapeTM tm
  refine ⟨prepend preamble M, fun n => ?_⟩
  rw [CounterMachine.Halts, reaches_eval (preamble_spec (HasCode.prepend preamble M) n),
    ← length_preamble, show preamble.length = preamble.length + (init (pushTrue^[n] 0)).pc from rfl,
    eval_prepend_dom_iff, ← CounterMachine.Halts, ← listVal_replicate, hM]
  exact htm n

/-- **The halting problem of a counter machine.** Some counter machine halts on input `c` exactly
when `c` is in the diagonal halting set of partial recursive functions. -/
theorem exists_halting :
    ∃ M : CounterMachine, ∀ c, c ∈ Nat.RecursiveIn.KleenePost.halting ↔ M.Halts c :=
  rePred_iff_exists.mp (Nat.Partrec.Code.eval_part.comp
    (Computable.ofNat Nat.Partrec.Code) Computable.id).dom_re

end Cslib.Machines.CounterMachine
