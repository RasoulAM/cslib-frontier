/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.CounterMachine.Gadgets
import Mathlib.Data.List.OfFn

/-!
# Stack programs compiled to counter machines

A *stack program* (`CounterMachine.Stmt B`) treats registers as stacks of base-`B` digits. It is a
finite tree whose nodes push a constant digit onto a register (`push`), pop the top digit of a
register and branch on it (`pop`), or jump to a numbered label (`goto`). Its meaning
(`CounterMachine.Stmt.run`) is a function from register contents to the label jumped to and the
final register contents.

`CounterMachine.Stmt.compile` turns a stack program into relocatable counter-machine code built
from the gadgets of `CslibFrontier.Computability.Machines.CounterMachine.Gadgets`; it uses one
temporary register `t` that the program must not name (`CounterMachine.Stmt.Avoids`), and jumps
to labels through an address map. `CounterMachine.link` lays out a list of stack programs one after
the other, label `l` being the start of the `l`-th program; a jump to a label past the end of the
list halts the machine.

## Main definitions

* `Cslib.Machines.CounterMachine.Stmt`, `Cslib.Machines.CounterMachine.Stmt.run`: stack programs
  and their meaning.
* `Cslib.Machines.CounterMachine.Stmt.compile`: compilation to relocatable code.
* `Cslib.Machines.CounterMachine.link`, `Cslib.Machines.CounterMachine.linkAddr`: a list of stack
  programs as one counter machine, and the addresses of its labels.

## Main results

* `Cslib.Machines.CounterMachine.Stmt.compile_spec`: compiled code runs the stack program.
* `Cslib.Machines.CounterMachine.link_spec`: from the address of a label, the linked machine reaches
  the address of the label its program jumps to, with the registers the program computes.
* `Cslib.Machines.CounterMachine.step_link_eq_none`: past the last label the linked machine halts.
-/

public section

namespace Cslib.Machines.CounterMachine

open StateTransition Function Relation

/-- A stack program over base-`B` digits: a finite tree of pushes and branching pops ending in
jumps to labels. -/
inductive Stmt (B : ℕ) where
  /-- Push the digit `d` onto register `r` (replace `v` by `B * v + d`), then continue. -/
  | push (r d : ℕ) (s : Stmt B)
  /-- Pop the top digit `c` of register `r` (replace `v` by `v / B`, `c = v % B`), then continue
  with `ks c`. -/
  | pop (r : ℕ) (ks : Fin B → Stmt B)
  /-- Jump to label `l`. -/
  | goto (l : ℕ)

namespace Stmt

variable {B : ℕ}

/-- The length of the compiled code of a stack program. -/
@[expose] def size : Stmt B → ℕ
  | push _ d s => 3 + B + d + s.size
  | pop _ ks => B + 1 + (List.ofFn fun c => 2 + (ks c).size).sum
  | goto _ => 1

/-- The offset of the code of branch `c` within the branches of a pop. -/
@[expose] def offset (ks : Fin B → Stmt B) (c : ℕ) : ℕ :=
  ((List.ofFn fun c => 2 + (ks c).size).take c).sum

/-- The code of a stack program placed at address `b`, with temporary register `t` and labels at
the addresses `addr`. A pop runs `divLoop` and, in branch `c`, moves the quotient back from `t`
and continues with the code of `ks c`; a jump is a decrement of the clear register `t`. -/
@[expose] def compile (t : ℕ) (addr : ℕ → ℕ) : Stmt B → ℕ → List Instr
  | push r d s, b => mulAdd r t B d b ++ compile t addr s (b + 3 + B + d)
  | pop r ks, b => divLoop r t B b (fun c => b + B + 1 + offset ks c) ++
      (List.ofFn fun c : Fin B => transfer t r (b + B + 1 + offset ks c) ++
        compile t addr (ks c) (b + B + 1 + offset ks c + 2)).flatten
  | goto l, _ => [.dec t (addr l) (addr l)]

/-- The registers named by a stack program differ from `t`. -/
@[expose] def Avoids (t : ℕ) : Stmt B → Prop
  | push r _ s => r ≠ t ∧ s.Avoids t
  | pop r ks => r ≠ t ∧ ∀ c, (ks c).Avoids t
  | goto _ => True

/-- The meaning of a stack program: the label it jumps to and the final register contents. -/
@[expose] def run [NeZero B] : Stmt B → (ℕ → ℕ) → ℕ × (ℕ → ℕ)
  | push r d s, regs => s.run (update regs r (B * regs r + d))
  | pop r ks, regs =>
    (ks ⟨regs r % B, Nat.mod_lt _ (NeZero.pos B)⟩).run (update regs r (regs r / B))
  | goto l, regs => (l, regs)

theorem length_compile [NeZero B] (t : ℕ) (addr : ℕ → ℕ) (s : Stmt B) (b : ℕ) :
    (compile t addr s b).length = s.size := by
  induction s generalizing b with
  | push r d s ih => simp [compile, size, length_mulAdd (NeZero.pos B), ih]
  | pop r ks ih =>
    simp only [compile, size, List.length_append, length_divLoop, List.length_flatten,
      List.map_ofFn]
    congr 3
    funext c
    simp [ih]
  | goto l => rfl

/-- A program that avoids `t` leaves `t` alone. -/
theorem run_snd_apply_of_avoids [NeZero B] {t : ℕ} {s : Stmt B} (hs : s.Avoids t)
    (regs : ℕ → ℕ) : (s.run regs).2 t = regs t := by
  induction s generalizing regs with
  | push r d s ih => rw [run, ih hs.2, update_of_ne hs.1.symm]
  | pop r ks ih => rw [run, ih _ (hs.2 _), update_of_ne hs.1.symm]
  | goto l => rfl

variable {M : CounterMachine}

/-- **Compiled code runs the stack program.** From the start of the compiled code of `s`, with
the temporary register clear, the machine reaches the address of the label `s` jumps to, with the
register contents `s` computes. -/
theorem compile_spec [NeZero B] {t : ℕ} {addr : ℕ → ℕ} (s : Stmt B) {b : ℕ}
    (h : M.HasCode b (compile t addr s b)) (hs : s.Avoids t) {regs : ℕ → ℕ} (ht : regs t = 0) :
    Reaches₁ M.step ⟨b, regs⟩ ⟨addr (s.run regs).1, (s.run regs).2⟩ := by
  induction s generalizing b regs with
  | push r d s ih =>
    rw [compile, HasCode.append_iff, length_mulAdd (NeZero.pos B)] at h
    rw [run]
    refine (mulAdd_spec (NeZero.pos B) h.1 hs.1 ht).trans (ih ?_ hs.2 ?_)
    · simpa [add_assoc] using h.2
    · rw [update_of_ne hs.1.symm, ht]
  | pop r ks ih =>
    rw [compile, HasCode.append_iff, length_divLoop] at h
    rw [run]
    set c : Fin B := ⟨regs r % B, Nat.mod_lt _ (NeZero.pos B)⟩
    have hL := h.2.flatten (i := c) (by simp)
    have hoff : (List.take c (List.ofFn fun c : Fin B => transfer t r (b + B + 1 + offset ks c) ++
        compile t addr (ks c) (b + B + 1 + offset ks c + 2))).flatten.length = offset ks c := by
      rw [List.length_flatten, List.map_take, offset, List.map_ofFn]
      congr 3
      funext c
      simp [length_compile]
    rw [hoff, List.getElem_ofFn, HasCode.append_iff, length_transfer] at hL
    have h1 := divLoop_spec (NeZero.pos B) h.1 hs.1 regs
    have h2 := transfer_spec hL.1 (Ne.symm hs.1) (update (update regs r 0) t (regs t + regs r / B))
    have key : update (update (update (update regs r 0) t (regs t + regs r / B)) r
        (update (update regs r 0) t (regs t + regs r / B) r +
          update (update regs r 0) t (regs t + regs r / B) t)) t 0 =
        update regs r (regs r / B) := by
      funext x
      by_cases hx : x = r
      · subst hx; simp [hs.1, ht]
      · by_cases hy : x = t
        · subst hy; simp [ht, hx]
        · simp [hx, hy]
    rw [key] at h2
    refine (h1.trans h2).trans (ih c ?_ (hs.2 c) ?_)
    · simpa [add_assoc] using hL.2
    · rw [update_of_ne hs.1.symm, ht]
  | goto l =>
    have hj : M.prog[b]? = some (.dec t (addr l) (addr l)) := HasCode.single h
    exact reaches₁_of_step (step_dec_zero hj ht)

end Stmt

variable {B : ℕ}

/-- The address of label `l` when the stack programs `ss` are laid out one after the other: the
total size of the programs before it. Labels from `ss.length` on all lie at the end. -/
@[expose] def linkAddr (ss : List (Stmt B)) (l : ℕ) : ℕ := ((ss.map Stmt.size).take l).sum

/-- The counter machine that lays out the stack programs `ss` one after the other, compiled with
the temporary register `t`; label `l` is the start of `ss[l]`. -/
@[expose] def link (t : ℕ) (ss : List (Stmt B)) : CounterMachine :=
  ⟨(List.ofFn fun l : Fin ss.length => ss[l].compile t (linkAddr ss) (linkAddr ss l)).flatten⟩

theorem length_link [NeZero B] (t : ℕ) (ss : List (Stmt B)) :
    (link t ss).prog.length = linkAddr ss ss.length := by
  change (List.flatten _).length = _
  rw [List.length_flatten, List.map_ofFn]
  conv_rhs => rw [linkAddr, List.take_of_length_le (by simp), ← List.ofFn_getElem_eq_map]
  congr 2
  funext l
  simp [Stmt.length_compile]

/-- **Past the last label the linked machine halts.** -/
theorem step_link_eq_none [NeZero B] {t : ℕ} {ss : List (Stmt B)} {l : ℕ} (hl : ss.length ≤ l)
    (regs : ℕ → ℕ) : (link t ss).step ⟨linkAddr ss l, regs⟩ = none := by
  rw [step_eq_none_iff, length_link]
  simp only [linkAddr]
  rw [List.take_of_length_le (by simpa using hl : (ss.map Stmt.size).length ≤ l),
    List.take_of_length_le (by simp)]

/-- **The linked machine runs its stack programs.** From the address of label `l`, with the
temporary register clear, the machine reaches the address of the label `ss[l]` jumps to, with the
register contents `ss[l]` computes. -/
theorem link_spec [NeZero B] {t : ℕ} {ss : List (Stmt B)} {l : ℕ} (hl : l < ss.length)
    (hs : ss[l].Avoids t) {regs : ℕ → ℕ} (ht : regs t = 0) :
    Reaches₁ (link t ss).step ⟨linkAddr ss l, regs⟩
      ⟨linkAddr ss (ss[l].run regs).1, (ss[l].run regs).2⟩ := by
  have h := HasCode.flatten (b := 0) (HasCode.prog (M := link t ss)) (i := l) (by simpa using hl)
  have hoff : (List.take l (List.ofFn fun l : Fin ss.length =>
      ss[l].compile t (linkAddr ss) (linkAddr ss l))).flatten.length = linkAddr ss l := by
    rw [List.length_flatten, List.map_take, List.map_ofFn, linkAddr,
      ← List.ofFn_getElem_eq_map]
    congr 3
    funext l
    simp [Stmt.length_compile]
  rw [hoff, zero_add, List.getElem_ofFn] at h
  exact Stmt.compile_spec ss[l] h hs ht

end Cslib.Machines.CounterMachine
