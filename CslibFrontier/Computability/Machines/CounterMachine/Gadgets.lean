/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.CounterMachine.Basic
import CslibFrontier.Foundations.Computability.StateTransition

/-!
# Counter-machine gadgets

Relocatable straight-line fragments of counter-machine code with proved specifications. A fragment
is a function of the address `b` it is placed at; `CounterMachine.HasCode M b code` says that the
program of `M` holds `code` from address `b` on. Every specification says that from the first
instruction of the fragment the machine reaches, in at least one step, a stated exit with stated
register contents.

The gadgets implement a stack of base-`B` digits in one register: pushing a digit `d` replaces the
contents `v` by `B * v + d` (`CounterMachine.mulAdd`), popping replaces `v` by `v / B` and branches
on `v % B` (`CounterMachine.divLoop`, followed by `CounterMachine.transfer`). Both use one temporary
register that is zero before and after.

`CounterMachine.prepend code M` runs the fragment `code` from address `0` and then `M`, whose
program is relocated past `code`; started right after `code`, it
halts exactly when `M` halts.

## Main definitions

* `Cslib.Machines.CounterMachine.HasCode`: a program holds a fragment at an address.
* `Cslib.Machines.CounterMachine.prepend`: a fragment run before a machine, whose program is
  relocated past the fragment.
* `Cslib.Machines.CounterMachine.transfer`: add one register to another and clear it.
* `Cslib.Machines.CounterMachine.incs`: add a constant to a register.
* `Cslib.Machines.CounterMachine.mulAdd`: replace `v` by `B * v + d`.
* `Cslib.Machines.CounterMachine.divLoop`: divide by `B` into a temporary register, exiting
  according to the remainder.

## Main results

* `Cslib.Machines.CounterMachine.HasCode.append_iff`,
  `Cslib.Machines.CounterMachine.HasCode.flatten`: sequential composition of fragments.
* `Cslib.Machines.CounterMachine.eval_prepend_dom_iff`: after the prepended fragment, the machine
  halts exactly when the original machine halts.
* `Cslib.Machines.CounterMachine.transfer_spec`, `Cslib.Machines.CounterMachine.incs_spec`,
  `Cslib.Machines.CounterMachine.mulAdd_spec`, `Cslib.Machines.CounterMachine.divLoop_spec`: the
  specifications of the gadgets.

## References

* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967]
-/

public section

namespace Cslib.Machines.CounterMachine

open StateTransition Function Relation
open Cslib.ForMathlib.StateTransition (eval_of_map_step)

variable {M : CounterMachine}

/-- Close an equation between register functions built from `Function.update` by cases on the
register. -/
local macro "update_ext" : tactic =>
  `(tactic| (funext x; simp only [Function.update_apply]; split_ifs <;> subst_vars <;> omega))

/-- The program of `M` holds the fragment `code` from address `base` on. -/
def HasCode (M : CounterMachine) (base : ℕ) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), M.prog[base + i]? = some code[i]

/-- A program holds itself from address `0` on. -/
theorem HasCode.prog : M.HasCode 0 M.prog := fun i hi => by simp

/-- A program holds a concatenation exactly when it holds both parts one after the other. -/
theorem HasCode.append_iff {b : ℕ} {c₁ c₂ : List Instr} :
    M.HasCode b (c₁ ++ c₂) ↔ M.HasCode b c₁ ∧ M.HasCode (b + c₁.length) c₂ := by
  refine ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun ⟨h₁, h₂⟩ i hi => ?_⟩
  · rw [h i (by simp; omega), List.getElem_append_left hi]
  · rw [add_assoc, h _ (by simp; omega), List.getElem_append_right (by omega)]
    simp
  · by_cases hi' : i < c₁.length
    · rw [h₁ i hi', List.getElem_append_left hi']
    · have := h₂ (i - c₁.length) (by simp at hi; omega)
      rw [show b + c₁.length + (i - c₁.length) = b + i by omega] at this
      rw [this, List.getElem_append_right (by omega)]

/-- A program holding a concatenation of fragments holds each fragment at its offset. -/
theorem HasCode.flatten {b : ℕ} {L : List (List Instr)} (h : M.HasCode b L.flatten) {i : ℕ}
    (hi : i < L.length) : M.HasCode (b + (L.take i).flatten.length) L[i] := by
  rw [← List.take_append_drop i L, List.flatten_append, ← List.getElem_cons_drop hi,
    List.flatten_cons] at h
  exact (HasCode.append_iff.mp (HasCode.append_iff.mp h).2).1

/-- The instruction at a given position of a held fragment. -/
theorem HasCode.get {b : ℕ} {code : List Instr} (h : M.HasCode b code) {i : ℕ}
    (hi : i < code.length) {ins : Instr} (hins : code[i] = ins) : M.prog[b + i]? = some ins :=
  hins ▸ h i hi

/-- A program holding a one-instruction fragment holds that instruction. -/
theorem HasCode.single {b : ℕ} {ins : Instr} (h : M.HasCode b [ins]) : M.prog[b]? = some ins :=
  h.get (i := 0) (by simp) rfl

theorem step_inc {pc r n : ℕ} (h : M.prog[pc]? = some (.inc r n)) (regs : ℕ → ℕ) :
    M.step ⟨pc, regs⟩ = some ⟨n, update regs r (regs r + 1)⟩ := by
  simp [step, h]

theorem step_dec_zero {pc r n z : ℕ} (h : M.prog[pc]? = some (.dec r n z)) {regs : ℕ → ℕ}
    (hr : regs r = 0) : M.step ⟨pc, regs⟩ = some ⟨z, regs⟩ := by
  simp [step, h, hr]

theorem step_dec_succ {pc r n z : ℕ} (h : M.prog[pc]? = some (.dec r n z)) {regs : ℕ → ℕ}
    {m : ℕ} (hr : regs r = m + 1) : M.step ⟨pc, regs⟩ = some ⟨n, update regs r m⟩ := by
  simp [step, h, hr]

theorem reaches₁_of_step {a b : Cfg} (h : M.step a = some b) : Reaches₁ M.step a b :=
  TransGen.single (Option.mem_def.mpr h)

/-- Prefix a run by one step. -/
theorem Reaches₁.head_step {a b c : Cfg} (h : M.step a = some b) (h' : Reaches M.step b c) :
    Reaches₁ M.step a c :=
  TransGen.head' (Option.mem_def.mpr h) h'

/-! ### Relocation -/

/-- An instruction with its targets moved `k` addresses up. -/
private def Instr.shift (k : ℕ) : Instr → Instr
  | .inc r next => .inc r (k + next)
  | .dec r next onZero => .dec r (k + next) (k + onZero)

/-- The machine that runs the fragment `code` from address `0` and then the program of `M`,
relocated to start right after `code`. -/
def prepend (code : List Instr) (M : CounterMachine) : CounterMachine :=
  ⟨code ++ M.prog.map (Instr.shift code.length)⟩

/-- A machine with a prepended fragment holds that fragment from address `0` on. -/
theorem HasCode.prepend (code : List Instr) (M : CounterMachine) :
    (prepend code M).HasCode 0 code :=
  (HasCode.append_iff.mp (HasCode.prog (M := CounterMachine.prepend code M))).1

/-- Right after the prepended fragment, a step of the relocated program is a step of the original
program. -/
theorem step_prepend (code : List Instr) (M : CounterMachine) (c : Cfg) :
    (prepend code M).step ⟨code.length + c.pc, c.regs⟩ =
      (M.step c).map fun c' => ⟨code.length + c'.pc, c'.regs⟩ := by
  have hget : (prepend code M).prog[code.length + c.pc]? =
      M.prog[c.pc]?.map (Instr.shift code.length) := by
    simp [prepend, List.getElem?_append_right]
  unfold step
  rw [hget]
  rcases M.prog[c.pc]? with _ | ⟨r, n⟩ | ⟨r, n, z⟩
  · rfl
  · rfl
  · simp only [Option.map_some, Instr.shift]
    split <;> rfl

/-- **Relocation preserves halting.** Started right after the prepended fragment, the machine
halts exactly when the original machine halts from the corresponding configuration. -/
theorem eval_prepend_dom_iff (code : List Instr) (M : CounterMachine) (c : Cfg) :
    (eval (prepend code M).step ⟨code.length + c.pc, c.regs⟩).Dom ↔ (eval M.step c).Dom := by
  rw [eval_of_map_step (tr := fun c : Cfg => (⟨code.length + c.pc, c.regs⟩ : Cfg))
    (f₂ := (prepend code M).step) (fun c => (step_prepend code M c).symm) c]
  rfl

/-! ### Transfer -/

/-- Add register `src` to register `dst` and clear `src`; falls through to `b + 2`. -/
@[expose] def transfer (src dst b : ℕ) : List Instr := [.dec src (b + 1) (b + 2), .inc dst b]

@[simp] theorem length_transfer (src dst b : ℕ) : (transfer src dst b).length = 2 := rfl

/-- **Transfer.** The fragment adds `src` to `dst` and clears `src`. -/
theorem transfer_spec {src dst b : ℕ} (h : M.HasCode b (transfer src dst b)) (hne : src ≠ dst)
    (regs : ℕ → ℕ) :
    Reaches₁ M.step ⟨b, regs⟩ ⟨b + 2, update (update regs dst (regs dst + regs src)) src 0⟩ := by
  have h0 : M.prog[b + 0]? = _ := h.get (i := 0) (by simp) rfl
  have h1 : M.prog[b + 1]? = _ := h.get (i := 1) (by simp) rfl
  simp only [transfer, add_zero, List.getElem_cons_zero] at h0
  simp only [transfer, List.getElem_cons_succ, List.getElem_cons_zero] at h1
  induction hn : regs src generalizing regs with
  | zero =>
    refine reaches₁_of_step ((step_dec_zero h0 hn).trans ?_)
    congr 2
    update_ext
  | succ n ih =>
    refine Reaches₁.head_step (step_dec_succ h0 hn) (TransGen.to_reflTransGen ?_)
    refine TransGen.head (Option.mem_def.mpr (step_inc h1 _)) ?_
    have key : update (update regs dst (regs dst + (n + 1))) src 0 =
        update (update (update (update regs src n) dst (update regs src n dst + 1)) dst
          (update (update regs src n) dst (update regs src n dst + 1) dst + n)) src 0 := by
      update_ext
    rw [key]
    exact ih _ (by simp only [update_apply]; split_ifs <;> subst_vars <;> omega)

/-! ### Adding constants -/

/-- Add `d` to register `r`, one increment at a time; falls through to `a + d`. -/
@[expose] def incs (r d a : ℕ) : List Instr := (List.range d).map fun i => .inc r (a + i + 1)

@[simp] theorem length_incs (r d a : ℕ) : (incs r d a).length = d := by simp [incs]

/-- **Adding a constant.** The fragment adds `d` to `r`. -/
theorem incs_spec {r d a : ℕ} (h : M.HasCode a (incs r d a)) (regs : ℕ → ℕ) :
    Reaches M.step ⟨a, regs⟩ ⟨a + d, update regs r (regs r + d)⟩ := by
  induction d generalizing regs with
  | zero => simp only [add_zero, update_eq_self]; exact ReflTransGen.refl
  | succ d ih =>
    have hsplit : incs r (d + 1) a = incs r d a ++ [.inc r (a + d + 1)] := by
      simp [incs, List.range_succ]
    rw [hsplit, HasCode.append_iff] at h
    have hd : M.prog[a + d]? = some (.inc r (a + d + 1)) := by simpa using h.2.single
    refine (ih h.1 regs).tail (Option.mem_def.mpr ((step_inc hd _).trans ?_))
    simp only [update_self, update_idem]
    rfl

/-! ### Multiply and add -/

/-- Replace the contents `v` of register `r` by `B * v + d`, using the temporary register `t`;
falls through to `b + 3 + B + d`. -/
@[expose] def mulAdd (r t B d b : ℕ) : List Instr :=
  transfer r t b ++ [.dec t (b + 3) (b + 3 + B)] ++ incs r (B - 1) (b + 3) ++ [.inc r (b + 2)] ++
    incs r d (b + 3 + B)

theorem length_mulAdd {r t B d b : ℕ} (hB : 0 < B) : (mulAdd r t B d b).length = 3 + B + d := by
  simp [mulAdd]; omega

/-- **Multiply and add.** With the temporary register `t` clear, the fragment replaces the contents
`v` of `r` by `B * v + d` and leaves `t` clear. -/
theorem mulAdd_spec {r t B d b : ℕ} (hB : 0 < B) (h : M.HasCode b (mulAdd r t B d b))
    (hrt : r ≠ t) {regs : ℕ → ℕ} (ht : regs t = 0) :
    Reaches₁ M.step ⟨b, regs⟩ ⟨b + 3 + B + d, update regs r (B * regs r + d)⟩ := by
  simp only [mulAdd, HasCode.append_iff, List.length_append, length_transfer, List.length_cons,
    List.length_nil, length_incs] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  rw [show b + (2 + (0 + 1) + (B - 1)) = b + 3 + (B - 1) by omega] at h₄
  rw [show b + (2 + (0 + 1) + (B - 1) + (0 + 1)) = b + 3 + B by omega] at h₅
  rw [show b + (2 + (0 + 1)) = b + 3 by omega] at h₃
  have hdec : M.prog[b + 2]? = some (.dec t (b + 3) (b + 3 + B)) := h₂.single
  have hinc : M.prog[b + 3 + (B - 1)]? = some (.inc r (b + 2)) := h₄.single
  -- the loop: from `b + 2`, empty `t` into `B` copies added to `r`
  have loop : ∀ (m : ℕ) (regs : ℕ → ℕ), regs t = m →
      Reaches₁ M.step ⟨b + 2, regs⟩ ⟨b + 3 + B, update (update regs t 0) r (regs r + B * m)⟩ := by
    intro m
    induction m with
    | zero =>
      intro regs hm
      refine reaches₁_of_step ((step_dec_zero hdec hm).trans ?_)
      congr 2
      funext x; simp only [update_apply]; split_ifs <;> subst_vars <;> simp_all
    | succ m ih =>
      intro regs hm
      have s1 := incs_spec h₃ (update regs t m)
      have s2 := step_inc hinc (update (update regs t m) r (update regs t m r + (B - 1)))
      have s3 := ih (update (update (update regs t m) r (update regs t m r + (B - 1))) r
        (update (update regs t m) r (update regs t m r + (B - 1)) r + 1)) (by
          simp only [update_apply]; split_ifs <;> subst_vars <;> omega)
      have key : update (update regs t 0) r (regs r + B * (m + 1)) =
          update (update (update (update (update regs t m) r (update regs t m r + (B - 1))) r
            (update (update regs t m) r (update regs t m r + (B - 1)) r + 1)) t 0) r
            (update (update (update regs t m) r (update regs t m r + (B - 1))) r
              (update (update regs t m) r (update regs t m r + (B - 1)) r + 1) r + B * m) := by
        rw [Nat.mul_succ]
        update_ext
      rw [key]
      exact Reaches₁.head_step (step_dec_succ hdec hm)
        ((s1.tail (Option.mem_def.mpr s2)).trans s3.to_reflTransGen)
  have hstart := transfer_spec h₁ hrt regs
  have hloop := loop (regs r) (update (update regs t (regs t + regs r)) r 0)
    (by simp only [update_apply]; split_ifs <;> subst_vars <;> omega)
  have hend := incs_spec h₅ (update (update (update (update regs t (regs t + regs r)) r 0) t 0) r
    (update (update regs t (regs t + regs r)) r 0 r + B * regs r))
  have key : update regs r (B * regs r + d) =
      update (update (update (update (update regs t (regs t + regs r)) r 0) t 0) r
        (update (update regs t (regs t + regs r)) r 0 r + B * regs r)) r
        (update (update (update (update regs t (regs t + regs r)) r 0) t 0) r
          (update (update regs t (regs t + regs r)) r 0 r + B * regs r) r + d) := by
    update_ext
  rw [key]
  exact (hstart.trans hloop).trans_left hend

/-! ### Division with remainder -/

/-- Divide register `r` by `B` into the temporary register `t`, clearing `r`: the instruction at
`b + c` (for `c < B`) decrements `r` while counting `c` up modulo `B`, adding one to `t` at every
wrap-around. When `r` runs out with count `c`, the fragment exits to `exit c`. -/
@[expose] def divLoop (r t B b : ℕ) (exit : ℕ → ℕ) : List Instr :=
  (List.range B).map (fun c => .dec r (b + c + 1) (exit c)) ++ [.inc t b]

@[simp] theorem length_divLoop (r t B b : ℕ) (exit : ℕ → ℕ) :
    (divLoop r t B b exit).length = B + 1 := by
  simp [divLoop]

/-- **Division with remainder**, from any count `c < B`: the fragment adds `(c + v) / B` to `t`,
clears `r` and exits to `exit ((c + v) % B)`, where `v` is the contents of `r`. -/
private theorem divLoop_spec' {r t B b : ℕ} {exit : ℕ → ℕ}
    (h : M.HasCode b (divLoop r t B b exit)) (hrt : r ≠ t) {c : ℕ} (hc : c < B) (regs : ℕ → ℕ) :
    Reaches₁ M.step ⟨b + c, regs⟩
      ⟨exit ((c + regs r) % B), update (update regs r 0) t (regs t + (c + regs r) / B)⟩ := by
  have hdec : ∀ c < B, M.prog[b + c]? = some (.dec r (b + c + 1) (exit c)) := fun c hc =>
    h.get (i := c) (by simp; omega) (by simp [divLoop, List.getElem_append_left, hc])
  have hinc : M.prog[b + B]? = some (.inc t b) := by
    simpa [divLoop] using (HasCode.append_iff.mp h).2.single
  induction hn : regs r generalizing c regs with
  | zero =>
    refine reaches₁_of_step ((step_dec_zero (hdec c hc) hn).trans ?_)
    rw [add_zero, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc]
    congr 2
    update_ext
  | succ n ih =>
    refine Reaches₁.head_step (step_dec_succ (hdec c hc) hn) ?_
    by_cases hc' : c + 1 < B
    · have := ih (c := c + 1) hc' (update regs r n) (by simp)
      have key : update (update regs r 0) t (regs t + (c + 1 + n) / B) =
          update (update (update regs r n) r 0) t (update regs r n t + (c + 1 + n) / B) := by
        update_ext
      rw [show c + (n + 1) = c + 1 + n by omega, key, show b + c + 1 = b + (c + 1) by omega]
      exact this.to_reflTransGen
    · have hcB : c + 1 = B := by omega
      have hB : 0 < B := by omega
      have := ih (c := 0) hB (update (update regs r n) t (update regs r n t + 1))
        (by simp [hrt])
      rw [show b + c + 1 = b + B by omega]
      refine ReflTransGen.head (Option.mem_def.mpr (step_inc hinc _)) ?_
      rw [show c + (n + 1) = n + B by omega, Nat.add_mod_right, Nat.add_div_right _ hB]
      simp only [add_zero, zero_add] at this
      have key : update (update regs r 0) t (regs t + (n / B + 1)) =
          update (update (update (update regs r n) t (update regs r n t + 1)) r 0) t
            (update (update regs r n) t (update regs r n t + 1) t + n / B) := by
        update_ext
      rw [key]
      exact this.to_reflTransGen

/-- **Division with remainder.** The fragment adds `v / B` to `t`, clears `r` and exits to
`exit (v % B)`, where `v` is the contents of `r`. -/
theorem divLoop_spec {r t B b : ℕ} {exit : ℕ → ℕ} (hB : 0 < B)
    (h : M.HasCode b (divLoop r t B b exit)) (hrt : r ≠ t) (regs : ℕ → ℕ) :
    Reaches₁ M.step ⟨b, regs⟩
      ⟨exit (regs r % B), update (update regs r 0) t (regs t + regs r / B)⟩ := by
  simpa using divLoop_spec' h hrt hB regs

end Cslib.Machines.CounterMachine
