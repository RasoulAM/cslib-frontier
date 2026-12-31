/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.CounterMachine.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
import CslibFrontier.Computability.Machines.CounterMachine.Compile

/-!
# Counter machines simulate multi-tape Turing machines

Every multi-tape Turing machine over `Bool` with finitely many states is simulated by a counter
machine [Minsky1967]: there is a counter machine that halts on `listVal w` exactly when the Turing
machine halts on the word `w` (`Cslib.Machines.CounterMachine.exists_halts_iff_multiTapeTM`).

The simulation keeps every tape, the read-only input tape included, in two registers holding
stacks of base-`4` digits, blank being the digit `0`: the cells from the head rightwards, and
the cells left of the head leftwards. One step of the Turing machine pops the top digit of every
stack, looks up the action of the transition function on the symbols read, and pushes digits
back so that the stacks describe the new tapes. The input tape has a marker digit `3` in its
leftmost cell, which together with the blank right of the input implements the clamping of the
input head. The output tape is ignored. The input `w` sits in register `0` in the form
`listVal w`; the first label pushes the marker.

The simulator is a list of stack programs (`CounterMachine.Stmt`), one per state, linked by
`CounterMachine.link`.

## Main definitions

* `Cslib.Machines.CounterMachine.OfMultiTape.listVal`: a word as a stack of base-`4` digits.
* `Cslib.Machines.CounterMachine.OfMultiTape.machine`: the simulating counter machine.

## Main results

* `Cslib.Machines.CounterMachine.OfMultiTape.halts_machine_iff`: the simulator halts on
  `listVal w` exactly when the Turing machine halts on `w`.
* `Cslib.Machines.CounterMachine.exists_halts_iff_multiTapeTM`: every multi-tape Turing machine
  over `Bool` with finitely many states is simulated by a counter machine.

## References

* [M. L. Minsky, *Computation: Finite and Infinite Machines*][Minsky1967]
-/

public section

namespace Cslib.Machines.CounterMachine

namespace OfMultiTape

open StateTransition Function Relation Turing

/-! ### Digits and stacks -/

/-- The digit of a tape symbol; blank is `0`. -/
private def symDigit : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- The tape symbol of a digit; `0` and the marker `3` read as blank. -/
private def digitSym : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

private theorem digitSym_symDigit (s : Option Bool) : digitSym (symDigit s) = s := by
  rcases s with _ | _ | _ <;> rfl

private theorem symDigit_lt (s : Option Bool) : symDigit s < 3 := by
  rcases s with _ | _ | _ <;> decide

private theorem symDigit_eq_zero_iff {s : Option Bool} : symDigit s = 0 ↔ s = none := by
  rcases s with _ | _ | _ <;> decide

/-- The digits of `v` in base `4` are the values of `f`. -/
private def Encodes (f : ℕ → ℕ) (v : ℕ) : Prop := ∀ j, f j = v / 4 ^ j % 4

private theorem encodes_iff {f : ℕ → ℕ} {v : ℕ} :
    Encodes f v ↔ f 0 = v % 4 ∧ Encodes (fun j => f (j + 1)) (v / 4) := by
  refine ⟨fun h => ⟨by simpa using h 0, fun j => ?_⟩, fun ⟨h0, h⟩ j => ?_⟩
  · change f (j + 1) = _
    rw [h (j + 1), pow_succ', Nat.div_div_eq_div_mul]
  · cases j with
    | zero => simpa using h0
    | succ j => rw [show f (j + 1) = _ from h j, pow_succ', Nat.div_div_eq_div_mul]

private theorem encodes_mulAdd_iff {f : ℕ → ℕ} {v d : ℕ} (hd : d < 4) :
    Encodes f (4 * v + d) ↔ f 0 = d ∧ Encodes (fun j => f (j + 1)) v := by
  rw [encodes_iff, show (4 * v + d) % 4 = d by omega, show (4 * v + d) / 4 = v by omega]

private theorem Encodes.congr {f g : ℕ → ℕ} {v : ℕ} (h : Encodes f v) (hfg : ∀ j, f j = g j) :
    Encodes g v := fun j => (hfg j).symm.trans (h j)

private theorem encodes_zero {f : ℕ → ℕ} (hf : ∀ j, f j = 0) : Encodes f 0 := fun j => by simp [hf]

/-- A word as a stack of base-`4` digits, its first letter on top: `false` is the digit `1` and
`true` the digit `2`. -/
@[expose] def listVal (w : List Bool) : ℕ := w.foldr (fun b v => 4 * v + if b then 2 else 1) 0

private theorem encodes_listVal (w : List Bool) :
    Encodes (fun j => symDigit w[j]?) (listVal w) := by
  induction w with
  | nil => exact encodes_zero fun j => by simp [symDigit]
  | cons b w ih =>
    rw [listVal, List.foldr_cons, ← listVal, encodes_mulAdd_iff (by split <;> omega)]
    exact ⟨by cases b <;> rfl, ih.congr fun j => by simp⟩

/-- Tape `cell`, read with the head at `p`, is held by the stack `R` of the cells from `p`
rightwards and the stack `L` of the cells left of `p`. -/
private def TapeEnc (cell : ℤ → ℕ) (p : ℤ) (R L : ℕ) : Prop :=
  Encodes (fun j => cell (p + j)) R ∧ Encodes (fun j => cell (p - 1 - j)) L

/-! ### Registers -/

/-- The registers of the tapes: `reg τ false` holds the stack from the head rightwards,
`reg τ true` the stack left of the head, for the input tape `none` and the work tapes `some i`.
Register `1` is the temporary register of the compiled stack programs. -/
private def reg {k : ℕ} : Option (Fin k) → Bool → ℕ
  | none, false => 0
  | none, true => 2
  | some i, false => 3 + 2 * i
  | some i, true => 4 + 2 * i

private theorem reg_ne_one {k : ℕ} (τ : Option (Fin k)) (s : Bool) : reg τ s ≠ 1 := by
  rcases τ with _ | i <;> cases s <;> simp [reg] <;> omega

private theorem reg_inj {k : ℕ} {τ τ' : Option (Fin k)} {s s' : Bool} :
    reg τ s = reg τ' s' ↔ τ = τ' ∧ s = s' := by
  rcases τ with _ | i <;> rcases τ' with _ | i' <;> cases s <;> cases s' <;>
    simp [reg, Fin.ext_iff] <;> omega

/-! ### Writing and moving on one tape -/

/-- The pushes onto the stacks of tape `τ` that write the digit `e` under the head and move the
head by `m`, once the top digits of both stacks were popped; `y` is the popped top of the left
stack, the cell left of the head. -/
private def tapeOps {k : ℕ} (τ : Option (Fin k)) (e y : ℕ) : SignType → List (ℕ × ℕ)
  | .pos => [(reg τ true, y), (reg τ true, e)]
  | .zero => [(reg τ true, y), (reg τ false, e)]
  | .neg => [(reg τ false, e), (reg τ false, y)]

/-- The digits that the pushes `ps` push onto register `r`, in order. -/
private def pushedOnto (ps : List (ℕ × ℕ)) (r : ℕ) : List ℕ :=
  (ps.filter (·.1 = r)).map (·.2)

/-- The stack `v` after pushing the digits `ds` in order. -/
private def pushAll (v : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun v d => 4 * v + d) v

/-- Close a goal about a cell of an updated tape by cases on the cell. -/
local macro "cell_tac" hL0:term : tactic =>
  `(tactic| (simp only [update_apply]; split_ifs <;>
    first | rfl | omega | (congr 1; omega) | (rw [← $hL0]; congr 1; omega)))

/-- **Writing and moving on one tape.** If `R` and `L` hold the tape `cell` with the head at `p`,
then the stacks popped once and pushed by `tapeOps` hold the tape with `e` written at `p` and the
head moved by `m`. -/
private theorem tapeEnc_tapeOps {k : ℕ} {cell : ℤ → ℕ} {p : ℤ} {R L : ℕ} (h : TapeEnc cell p R L)
    {e : ℕ} (he : e < 4) (m : SignType) (τ : Option (Fin k)) :
    TapeEnc (update cell p e) (p + m)
      (pushAll (R / 4) (pushedOnto (tapeOps τ e (L % 4) m) (reg τ false)))
      (pushAll (L / 4) (pushedOnto (tapeOps τ e (L % 4) m) (reg τ true))) := by
  obtain ⟨hR, hL⟩ := h
  have hR' := (encodes_iff.mp hR).2
  have hL' := (encodes_iff.mp hL).2
  have hL0 : cell (p - 1) = L % 4 := by simpa using (encodes_iff.mp hL).1
  have hne : reg τ true ≠ reg τ false := by simp [reg_inj]
  have hy : L % 4 < 4 := Nat.mod_lt _ (by omega)
  rcases m with _ | _ | _
  · have e1 : pushAll (R / 4) (pushedOnto (tapeOps τ e (L % 4) .zero) (reg τ false)) =
        4 * (R / 4) + e := by
      simp [tapeOps, pushedOnto, pushAll, hne]
    have e2 : pushAll (L / 4) (pushedOnto (tapeOps τ e (L % 4) .zero) (reg τ true)) =
        4 * (L / 4) + L % 4 := by
      simp [tapeOps, pushedOnto, pushAll, hne.symm]
    rw [e1, e2, SignType.zero_eq_zero, SignType.coe_zero]
    refine ⟨(encodes_mulAdd_iff he).mpr ⟨?_, hR'.congr fun j => ?_⟩,
      (encodes_mulAdd_iff hy).mpr ⟨?_, hL'.congr fun j => ?_⟩⟩ <;> cell_tac hL0
  · have e1 : pushAll (R / 4) (pushedOnto (tapeOps τ e (L % 4) .neg) (reg τ false)) =
        4 * (4 * (R / 4) + e) + L % 4 := by
      simp [tapeOps, pushedOnto, pushAll]
    have e2 : pushAll (L / 4) (pushedOnto (tapeOps τ e (L % 4) .neg) (reg τ true)) = L / 4 := by
      simp [tapeOps, pushedOnto, pushAll, hne.symm]
    rw [e1, e2, SignType.neg_eq_neg_one, SignType.coe_neg_one]
    refine ⟨(encodes_mulAdd_iff hy).mpr ⟨?_, (encodes_mulAdd_iff he).mpr ⟨?_,
      hR'.congr fun j => ?_⟩⟩, hL'.congr fun j => ?_⟩ <;> cell_tac hL0
  · have e1 : pushAll (R / 4) (pushedOnto (tapeOps τ e (L % 4) .pos) (reg τ false)) = R / 4 := by
      simp [tapeOps, pushedOnto, pushAll, hne]
    have e2 : pushAll (L / 4) (pushedOnto (tapeOps τ e (L % 4) .pos) (reg τ true)) =
        4 * (4 * (L / 4) + L % 4) + e := by
      simp [tapeOps, pushedOnto, pushAll]
    rw [e1, e2, SignType.pos_eq_one, SignType.coe_one]
    refine ⟨hR'.congr fun j => ?_, (encodes_mulAdd_iff he).mpr ⟨?_,
      (encodes_mulAdd_iff hy).mpr ⟨?_, hL'.congr fun j => ?_⟩⟩⟩ <;> cell_tac hL0

/-! ### Reading and writing all tapes -/

variable {k : ℕ}

/-- Pop the top digits of both stacks of each tape in `ts`, record them in `acc` (the digit under
the head, the digit left of it), then continue with `cont`. -/
private def readPhase (cont : (Option (Fin k) → ℕ × ℕ) → Stmt 4) :
    List (Option (Fin k)) → (Option (Fin k) → ℕ × ℕ) → Stmt 4
  | [], acc => cont acc
  | τ :: ts, acc => .pop (reg τ false) fun d => .pop (reg τ true) fun y =>
      readPhase cont ts (update acc τ (d.val, y.val))

/-- Push the digits `ps` (register, digit) in order, then continue with `s`. -/
private def pushes : List (ℕ × ℕ) → Stmt 4 → Stmt 4
  | [], s => s
  | p :: ps, s => .push p.1 p.2 (pushes ps s)

/-- The register contents after the pushes `ps`. -/
private def applyPushes (ps : List (ℕ × ℕ)) (regs : ℕ → ℕ) : ℕ → ℕ :=
  ps.foldl (fun regs p => update regs p.1 (4 * regs p.1 + p.2)) regs

private theorem run_pushes (ps : List (ℕ × ℕ)) (s : Stmt 4) (regs : ℕ → ℕ) :
    (pushes ps s).run regs = s.run (applyPushes ps regs) := by
  induction ps generalizing regs with
  | nil => rfl
  | cons p ps ih => exact ih _

private theorem applyPushes_apply (ps : List (ℕ × ℕ)) (regs : ℕ → ℕ) (x : ℕ) :
    applyPushes ps regs x = pushAll (regs x) (pushedOnto ps x) := by
  induction ps generalizing regs with
  | nil => rfl
  | cons p ps ih =>
    change applyPushes ps _ x = _
    rw [ih]
    by_cases hp : p.1 = x
    · subst hp
      have : pushedOnto (p :: ps) p.1 = p.2 :: pushedOnto ps p.1 := by
        simp [pushedOnto]
      rw [this]
      exact congrArg (pushAll · _) (update_self ..)
    · have : pushedOnto (p :: ps) x = pushedOnto ps x := by
        simp [pushedOnto, hp]
      rw [this]
      exact congrArg (pushAll · _) (update_of_ne (Ne.symm hp) ..)

private theorem pushedOnto_eq_nil {ps : List (ℕ × ℕ)} {x : ℕ} (h : ∀ p ∈ ps, p.1 ≠ x) :
    pushedOnto ps x = [] := by
  simpa [pushedOnto, List.filter_eq_nil_iff] using h

private theorem avoids_pushes {t : ℕ} {ps : List (ℕ × ℕ)} {s : Stmt 4} (hps : ∀ p ∈ ps, p.1 ≠ t)
    (hs : s.Avoids t) : (pushes ps s).Avoids t := by
  induction ps with
  | nil => exact hs
  | cons p ps ih =>
    exact ⟨hps p (by simp), ih fun q hq => hps q (by simp [hq])⟩

private theorem avoids_readPhase {cont : (Option (Fin k) → ℕ × ℕ) → Stmt 4}
    (hc : ∀ acc, (cont acc).Avoids 1) (ts : List (Option (Fin k)))
    (acc : Option (Fin k) → ℕ × ℕ) : (readPhase cont ts acc).Avoids 1 := by
  induction ts generalizing acc with
  | nil => exact hc acc
  | cons τ ts ih => exact ⟨reg_ne_one _ _, fun _ => ⟨reg_ne_one _ _, fun _ => ih _⟩⟩

/-- **Reading all tapes.** Running the read phase pops the top digit of both stacks of each tape
in `ts` and continues with the popped digits recorded. -/
private theorem run_readPhase (cont : (Option (Fin k) → ℕ × ℕ) → Stmt 4)
    {ts : List (Option (Fin k))} (hts : ts.Nodup) (acc : Option (Fin k) → ℕ × ℕ) (regs : ℕ → ℕ) :
    ∃ regs', (readPhase cont ts acc).run regs =
        (cont fun τ => if τ ∈ ts then (regs (reg τ false) % 4, regs (reg τ true) % 4)
          else acc τ).run regs' ∧
      (∀ τ ∈ ts, ∀ s, regs' (reg τ s) = regs (reg τ s) / 4) ∧
      ∀ x, (∀ τ ∈ ts, ∀ s, x ≠ reg τ s) → regs' x = regs x := by
  induction ts generalizing acc regs with
  | nil => exact ⟨regs, by simp [readPhase], by simp, fun _ _ => rfl⟩
  | cons τ ts ih =>
    obtain ⟨hτ, hts⟩ := List.nodup_cons.mp hts
    have hne : reg τ true ≠ reg τ false := by simp [reg_inj]
    set regs₁ := update (update regs (reg τ false) (regs (reg τ false) / 4)) (reg τ true)
      (regs (reg τ true) / 4) with hregs₁
    obtain ⟨regs', h1, h2, h3⟩ := ih hts
      (update acc τ (regs (reg τ false) % 4, regs (reg τ true) % 4)) regs₁
    have hfar : ∀ τ' ∈ ts, ∀ s, regs₁ (reg τ' s) = regs (reg τ' s) := by
      intro τ' hτ' s
      have : τ' ≠ τ := fun h => hτ (h ▸ hτ')
      rw [hregs₁, update_of_ne (by simp [reg_inj, this]), update_of_ne (by simp [reg_inj, this])]
    refine ⟨regs', ?_, ?_, ?_⟩
    · have hrun : (readPhase cont (τ :: ts) acc).run regs = (readPhase cont ts
          (update acc τ (regs (reg τ false) % 4, regs (reg τ true) % 4))).run regs₁ := by
        simp only [readPhase, Stmt.run, update_of_ne hne]
        rfl
      rw [hrun, h1]
      congr 2
      funext τ'
      by_cases h' : τ' ∈ ts
      · have : τ' ≠ τ := fun h => hτ (h ▸ h')
        simp [h', hfar τ' h', this]
      · by_cases h'' : τ' = τ
        · subst h''; simp [h']
        · simp [h', h'']
    · intro τ' hτ' s
      rcases List.mem_cons.mp hτ' with rfl | hτ'
      · rw [h3 _ fun τ'' hτ'' s' h => hτ (by rw [(reg_inj.mp h).1]; exact hτ'')]
        cases s
        · rw [hregs₁, update_of_ne hne.symm, update_self]
        · rw [hregs₁, update_self]
      · rw [h2 τ' hτ' s, hfar τ' hτ' s]
    · intro x hx
      rw [h3 x fun τ' hτ' s => hx τ' (by simp [hτ']) s, hregs₁,
        update_of_ne (hx τ (by simp) true), update_of_ne (hx τ (by simp) false)]

private theorem pushedOnto_append (ps qs : List (ℕ × ℕ)) (x : ℕ) :
    pushedOnto (ps ++ qs) x = pushedOnto ps x ++ pushedOnto qs x := by
  simp [pushedOnto]

/-- Of pushes collected over a list of tapes, only those of one tape reach a register that no
other tape pushes onto. -/
private theorem pushedOnto_flatMap {α : Type*} {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l)
    {g : α → List (ℕ × ℕ)} {x : ℕ} (hg : ∀ b ≠ a, ∀ p ∈ g b, p.1 ≠ x) :
    pushedOnto (l.flatMap g) x = pushedOnto (g a) x := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, pushedOnto_append]
    by_cases hab : b = a
    · subst hab
      rw [pushedOnto_eq_nil (ps := l.flatMap g), List.append_nil]
      simp only [List.mem_flatMap, forall_exists_index, and_imp]
      exact fun p c hc hp => hg c (fun h => hb (h ▸ hc)) p hp
    · rw [pushedOnto_eq_nil (hg b hab), List.nil_append,
        ih hl (by simpa [Ne.symm hab] using ha)]

private theorem exists_eq_reg_of_mem_tapeOps {τ : Option (Fin k)} {e y : ℕ} {m : SignType}
    {p : ℕ × ℕ} (hp : p ∈ tapeOps τ e y m) : ∃ s, p.1 = reg τ s := by
  rcases m with _ | _ | _ <;> simp only [tapeOps, List.mem_cons, List.not_mem_nil, or_false] at hp
    <;> rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩

/-! ### The simulator -/

/-- The digits of the input tape: the marker `3` in cell `0`, the letters of `input` from cell `1`
on, blank elsewhere. -/
private def inCell (input : List Bool) (x : ℤ) : ℕ :=
  if x = 0 then 3 else if 0 < x then symDigit input[(x - 1).toNat]? else 0

/-- The move of the input head, clamped: no move right from the blank right of the input
(digit `0`), and no move left from the marker (digit `3`). -/
private def clampMove (d : ℕ) : SignType → SignType
  | .pos => if d = 0 then 0 else .pos
  | .neg => if d = 3 then 0 else .neg
  | .zero => 0

variable {State : Type} (tm : MultiTapeTM k Bool State) {N : ℕ} (e : State ≃ Fin N)

/-- The action of `tm` in state `q` reading the digits `D τ` (the digit under the head of tape
`τ`, and the digit left of it). -/
private noncomputable def act (q : State) (D : Option (Fin k) → ℕ × ℕ) : Action k Bool State :=
  tm.tr q (digitSym (D none).1) fun i => digitSym (D (some i)).1

/-- The digit that the action `a` leaves under the head of tape `τ`. -/
private def newDigit (a : Action k Bool State) (D : Option (Fin k) → ℕ × ℕ) :
    Option (Fin k) → ℕ
  | none => (D none).1
  | some i => match (a.workTapes i).1 with
    | none => (D (some i)).1
    | some s => symDigit s

/-- The move of the head of tape `τ` under the action `a`. -/
private def headMove (a : Action k Bool State) (D : Option (Fin k) → ℕ × ℕ) :
    Option (Fin k) → SignType
  | none => clampMove (D none).1 a.inputTape
  | some i => (a.workTapes i).2

/-- The pushes performing the action `a` on tape `τ`. -/
private def opsOf (a : Action k Bool State) (D : Option (Fin k) → ℕ × ℕ) (τ : Option (Fin k)) :
    List (ℕ × ℕ) :=
  tapeOps τ (newDigit a D τ) (D τ).2 (headMove a D τ)

/-- The label of a state; `0` is the start label, and halting is the label `N + 1` past the end. -/
private def label : Option State → ℕ
  | none => N + 1
  | some q => e q + 1

/-- All tapes. -/
private noncomputable def allTapes : List (Option (Fin k)) := Finset.univ.toList

private theorem nodup_allTapes : (allTapes (k := k)).Nodup := Finset.nodup_toList _

private theorem mem_allTapes (τ : Option (Fin k)) : τ ∈ allTapes := by simp [allTapes]

/-- The stack program of a state `q`: read all tapes, perform the action, jump to the label of
the next state. -/
private noncomputable def stateProg (q : State) : Stmt 4 :=
  readPhase (fun D => pushes (allTapes.flatMap (opsOf (act tm q D) D))
    (.goto (label e (act tm q D).state))) allTapes fun _ => (0, 0)

/-- The stack programs of the simulator: the start label pushes the marker onto the left stack
of the input tape, then label `e q + 1` simulates state `q`. -/
private noncomputable def progs : List (Stmt 4) :=
  .push (reg (k := k) none true) 3 (.goto (label e (some tm.q₀))) ::
    List.ofFn fun i => stateProg tm e (e.symm i)

/-- **The simulating counter machine.** -/
noncomputable def machine : CounterMachine := link 1 (progs tm e)

private theorem length_progs : (progs tm e).length = N + 1 := by simp [progs]

private theorem getElem_progs (q : State) :
    (progs tm e)[(e q : ℕ) + 1]'(by simp [length_progs]) = stateProg tm e q := by
  simp [progs]

private theorem avoids_stateProg (q : State) : (stateProg tm e q).Avoids 1 := by
  refine avoids_readPhase (fun D => avoids_pushes (s := .goto _) (fun p hp => ?_) trivial) _ _
  obtain ⟨τ, -, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨s, hs⟩ := exists_eq_reg_of_mem_tapeOps hp
  rw [hs]
  exact reg_ne_one _ _

/-- **One state of the simulator.** The stack program of `q` jumps to the label of the next
state of the action on the popped digits `D`, and leaves each stack popped and pushed by `opsOf`.
-/
private theorem run_stateProg (q : State) (regs : ℕ → ℕ) :
    ∃ R, (stateProg tm e q).run regs = (label e (act tm q fun τ =>
        (regs (reg τ false) % 4, regs (reg τ true) % 4)).state, R) ∧ R 1 = regs 1 ∧
      ∀ τ s, R (reg τ s) = pushAll (regs (reg τ s) / 4) (pushedOnto (opsOf (act tm q fun τ =>
        (regs (reg τ false) % 4, regs (reg τ true) % 4)) (fun τ =>
        (regs (reg τ false) % 4, regs (reg τ true) % 4)) τ) (reg τ s)) := by
  obtain ⟨regs', h1, h2, h3⟩ := run_readPhase (fun D => pushes (allTapes.flatMap
    (opsOf (act tm q D) D)) (.goto (label e (act tm q D).state))) nodup_allTapes
    (fun _ => (0, 0)) regs
  simp only [mem_allTapes, ite_true, forall_const] at h1 h2 h3
  refine ⟨_, by rw [stateProg, h1, run_pushes]; rfl, ?_, fun τ s => ?_⟩
  · have h := Stmt.run_snd_apply_of_avoids (avoids_stateProg tm e q) regs
    rw [stateProg, h1, run_pushes] at h
    exact h
  · rw [applyPushes_apply, h2 τ s, pushedOnto_flatMap nodup_allTapes (mem_allTapes τ)]
    intro τ' hτ' p hp
    obtain ⟨s', hs'⟩ := exists_eq_reg_of_mem_tapeOps hp
    rw [hs', Ne, reg_inj]
    exact fun h => hτ' h.1

/-! ### The input tape -/

section InputTape

variable {input : List Bool}

private theorem inCell_eq_three_iff {x : ℤ} (hx : 0 ≤ x) : inCell input x = 3 ↔ x = 0 := by
  unfold inCell
  split_ifs with h0 h1
  · simp [h0]
  · have := symDigit_lt input[(x - 1).toNat]?
    omega
  · omega

private theorem inCell_eq_zero_iff {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ input.length + 1) :
    inCell input x = 0 ↔ x = input.length + 1 := by
  unfold inCell
  split_ifs with h0 h1
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · rw [symDigit_eq_zero_iff, List.getElem?_eq_none_iff]
    have e := Int.toNat_of_nonneg (show 0 ≤ x - 1 by omega)
    constructor
    · intro h
      have h' : (input.length : ℤ) ≤ ((x - 1).toNat : ℤ) := by exact_mod_cast h
      omega
    · intro h
      have h' : (input.length : ℤ) ≤ ((x - 1).toNat : ℤ) := by omega
      exact_mod_cast h'
  · omega

private theorem inputSymbol_eq (c : Turing.Cfg k Bool State input) :
    c.inputSymbol = digitSym (inCell input c.inputPos.val) := by
  have hlt := c.inputPos.isLt
  by_cases h0 : c.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0), inCell, ite_eq_left (by simp [h0])]
    rfl
  by_cases h1 : c.inputPos.val = input.length + 1
  · rw [inputSymbol_eq_none_of_boundary (Or.inr h1), inCell, ite_eq_right (by omega),
      ite_eq_left (by omega), show ((c.inputPos.val : ℤ) - 1).toNat = input.length by omega,
      List.getElem?_eq_none (le_refl _)]
    rfl
  rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega), inCell, ite_eq_right (by omega),
    ite_eq_left (by omega), show ((c.inputPos.val : ℤ) - 1).toNat = c.inputPos.val - 1 by omega,
    List.getElem?_eq_getElem (show c.inputPos.val - 1 < input.length by omega),
    digitSym_symDigit]

private theorem val_moveInputPos (pos : Fin (input.length + 2)) (m : SignType) :
    ((moveInputPos pos m).val : ℤ) = pos.val + clampMove (inCell input pos.val) m := by
  have hlt := pos.isLt
  rw [val_moveInputPos_eq]
  have h3 := inCell_eq_three_iff (input := input) (x := pos.val) (by omega)
  have h0 := inCell_eq_zero_iff (input := input) (x := pos.val) (by omega) (by omega)
  rcases m with _ | _ | _
  · simp only [clampMove, SignType.zero_eq_zero, SignType.coe_zero]
    omega
  · simp only [clampMove]
    split_ifs with h
    · simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one, SignType.coe_zero]
      omega
    · simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one]
      omega
  · simp only [clampMove]
    split_ifs with h
    · simp only [SignType.pos_eq_one, SignType.coe_one, SignType.coe_zero]
      omega
    · simp only [SignType.pos_eq_one, SignType.coe_one]
      omega

end InputTape

/-! ### The simulation relation -/

section Relation

variable {input : List Bool}

/-- The digits of tape `τ` of a configuration. -/
private def cellOf (c : Turing.Cfg k Bool State input) : Option (Fin k) → ℤ → ℕ
  | none => inCell input
  | some i => fun x => symDigit (c.workTapes i x)

/-- The head position on tape `τ` of a configuration. -/
private def posOf (c : Turing.Cfg k Bool State input) : Option (Fin k) → ℤ
  | none => c.inputPos.val
  | some i => c.workTapePos i

/-- The simulation relation: a halted configuration corresponds to a halted counter machine; a
running configuration in state `q` corresponds to the label of `q` with the tapes held by their
stacks and the temporary register clear. -/
private def Rel (c : Turing.Cfg k Bool State input) (cm : CounterMachine.Cfg) : Prop :=
  (c.state = none → (machine tm e).step cm = none) ∧
  ∀ q, c.state = some q → cm.pc = linkAddr (progs tm e) (label e (some q)) ∧ cm.regs 1 = 0 ∧
    ∀ τ, TapeEnc (cellOf c τ) (posOf c τ) (cm.regs (reg τ false)) (cm.regs (reg τ true))

variable {tm}

private theorem act_eq {c : Turing.Cfg k Bool State input} (q : State) {D : Option (Fin k) → ℕ × ℕ}
    (hD : ∀ τ, (D τ).1 = cellOf c τ (posOf c τ)) :
    act tm q D = tm.tr q c.inputSymbol c.workTapeSymbols := by
  rw [act, inputSymbol_eq, hD none]
  congr 1
  funext i
  rw [hD (some i)]
  exact digitSym_symDigit _

private theorem newDigit_lt (a : Action k Bool State) {D : Option (Fin k) → ℕ × ℕ}
    (hD : ∀ τ, (D τ).1 < 4) (τ : Option (Fin k)) : newDigit a D τ < 4 := by
  rcases τ with _ | i
  · exact hD none
  · simp only [newDigit]
    split
    · exact hD _
    · have := symDigit_lt ‹_›
      omega

private theorem cellOf_step {c : Turing.Cfg k Bool State input} {q : State} (hq : c.state = some q)
    {D : Option (Fin k) → ℕ × ℕ} (hD : ∀ τ, (D τ).1 = cellOf c τ (posOf c τ))
    {a : Action k Bool State} (ha : a = tm.tr q c.inputSymbol c.workTapeSymbols)
    (τ : Option (Fin k)) :
    cellOf (tm.step c) τ = update (cellOf c τ) (posOf c τ) (newDigit a D τ) := by
  rcases τ with _ | i
  · rw [newDigit, hD none, update_eq_self]
    rfl
  · funext x
    simp only [cellOf, posOf]
    rw [MultiTapeTM.step_workTapes_of_state hq, ← ha]
    simp only [newDigit]
    rcases hw : (a.workTapes i).1 with _ | w
    · dsimp only
      rw [hD (some i)]
      exact (congrFun (update_eq_self (f := fun x => symDigit (c.workTapes i x))
        (c.workTapePos i)) x).symm
    · simp only [update_apply]
      split_ifs <;> rfl

private theorem posOf_step {c : Turing.Cfg k Bool State input} {q : State} (hq : c.state = some q)
    {D : Option (Fin k) → ℕ × ℕ} (hD : ∀ τ, (D τ).1 = cellOf c τ (posOf c τ))
    {a : Action k Bool State} (ha : a = tm.tr q c.inputSymbol c.workTapeSymbols)
    (τ : Option (Fin k)) :
    posOf (tm.step c) τ = posOf c τ + headMove a D τ := by
  rcases τ with _ | i
  · simp only [posOf, headMove]
    rw [MultiTapeTM.step_inputPos_of_state hq, ← ha, val_moveInputPos, hD none]
    rfl
  · simp only [posOf, headMove]
    rw [MultiTapeTM.step_workTapePos_of_state hq, ← ha]

end Relation

/-! ### The simulation -/

section Simulation

variable {input : List Bool}

/-- The run of `tm` as a state transition system: a halted configuration has no successor. -/
private noncomputable def tmStep (c : Turing.Cfg k Bool State input) :
    Option (Turing.Cfg k Bool State input) :=
  match c.state with
  | none => none
  | some _ => some (tm.step c)

private theorem tmStep_of_some {c : Turing.Cfg k Bool State input} {q : State}
    (hq : c.state = some q) :
    tmStep tm c = some (tm.step c) := by
  simp [tmStep, hq]

private theorem tmStep_of_none {c : Turing.Cfg k Bool State input} (hq : c.state = none) :
    tmStep tm c = none := by
  simp [tmStep, hq]

private theorem eval_dom_of_iterate (c : Turing.Cfg k Bool State input) (t : ℕ)
    (ht : (tm.step^[t] c).state = none) : (eval (tmStep tm) c).Dom := by
  induction t generalizing c with
  | zero => exact Part.dom_iff_mem.mpr ⟨c, mem_eval.mpr ⟨ReflTransGen.refl, tmStep_of_none tm ht⟩⟩
  | succ t ih =>
    cases hq : c.state with
    | none =>
      exact Part.dom_iff_mem.mpr ⟨c, mem_eval.mpr ⟨ReflTransGen.refl, tmStep_of_none tm hq⟩⟩
    | some q =>
      rw [reaches_eval (ReflTransGen.single (Option.mem_def.mpr (tmStep_of_some tm hq)))]
      exact ih _ (by rwa [Function.iterate_succ_apply] at ht)

private theorem exists_iterate_of_reaches {c b : Turing.Cfg k Bool State input}
    (h : Reaches (tmStep tm) c b) : ∃ t, b = tm.step^[t] c := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨t, rfl⟩ := ih
    rename_i b' _
    cases hq : (tm.step^[t] c).state with
    | none => rw [tmStep_of_none tm hq] at hbc; exact absurd hbc (Option.not_mem_none _)
    | some q =>
      rw [tmStep_of_some tm hq, Option.mem_def, Option.some_inj] at hbc
      exact ⟨t + 1, by rw [Function.iterate_succ_apply', hbc]⟩

/-- A Turing machine halts exactly when its run as a state transition system terminates. -/
private theorem halts_iff_eval_dom :
    tm.Halts input ↔ (eval (tmStep tm) (tm.initCfg input)).Dom := by
  refine ⟨fun ⟨t, ht⟩ => eval_dom_of_iterate tm _ t ht, fun h => ?_⟩
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp h
  obtain ⟨hr, hn⟩ := mem_eval.mp hb
  obtain ⟨t, rfl⟩ := exists_iterate_of_reaches tm hr
  refine ⟨t, ?_⟩
  cases hq : (tm.step^[t] (tm.initCfg input)).state with
  | none => exact hq
  | some q => rw [tmStep_of_some tm hq] at hn; cases hn

/-- **The simulation respects the steps of the Turing machine.** -/
private theorem respects :
    Respects (tmStep tm) (machine tm e).step (Rel tm e (input := input)) := by
  rintro c ⟨pc, regs⟩ ⟨hnone, hsome⟩
  cases hq : c.state with
  | none =>
    rw [tmStep_of_none tm hq]
    exact hnone hq
  | some q =>
    rw [tmStep_of_some tm hq]
    obtain ⟨hpc, ht, henc⟩ := hsome q hq
    dsimp only at hpc ht henc
    subst hpc
    obtain ⟨R, hrun, hR1, hR⟩ := run_stateProg tm e q regs
    have hl : label e (some q) < (progs tm e).length := by
      simp [label, length_progs]
    have hget : (progs tm e)[label e (some q)]'hl = stateProg tm e q := getElem_progs tm e q
    have hreach := link_spec (t := 1) hl (by rw [hget]; exact avoids_stateProg tm e q) ht
    rw [hget, hrun] at hreach
    set D : Option (Fin k) → ℕ × ℕ := fun τ => (regs (reg τ false) % 4, regs (reg τ true) % 4)
    have hD : ∀ τ, (D τ).1 = cellOf c τ (posOf c τ) := fun τ => by
      simpa using ((henc τ).1 0).symm
    have hact := act_eq (tm := tm) q hD
    have hst : (tm.step c).state = (act tm q D).state := by
      rw [hact, MultiTapeTM.step_of_state hq]
      rfl
    refine ⟨⟨linkAddr (progs tm e) (label e (act tm q D).state), R⟩,
      ⟨fun h => ?_, fun q' h' => ?_⟩, hreach⟩
    · rw [← hst, h]
      exact step_link_eq_none (by simp [length_progs, label]) R
    · rw [← hst, h']
      refine ⟨rfl, hR1.trans ht, fun τ => ?_⟩
      dsimp only
      rw [hR τ false, hR τ true, cellOf_step hq hD hact τ, posOf_step hq hD hact τ]
      exact tapeEnc_tapeOps (henc τ) (newDigit_lt _ (fun τ => Nat.mod_lt _ (by omega)) τ) _ τ

private theorem inCell_one_add (input : List Bool) (j : ℕ) :
    inCell input (1 + j) = symDigit input[j]? := by
  rw [inCell, ite_eq_right (by omega), ite_eq_left (by omega),
    show (1 + (j : ℤ) - 1).toNat = j by omega]

private theorem inCell_of_neg (input : List Bool) {x : ℤ} (hx : x < 0) : inCell input x = 0 := by
  rw [inCell, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The registers of the simulator after the start label. -/
private def startRegs (input : List Bool) : ℕ → ℕ :=
  update (update (fun _ => 0) 0 (listVal input)) 2 3

private theorem rel_init (input : List Bool) :
    Rel tm e (tm.initCfg input)
      ⟨linkAddr (progs tm e) (label e (some tm.q₀)), startRegs input⟩ := by
  refine ⟨fun h => absurd h (by simp), fun q hq => ?_⟩
  simp only [MultiTapeNTM.initCfg, Cfg.init, Option.some_inj] at hq
  subst hq
  refine ⟨rfl, by simp [startRegs], fun τ => ?_⟩
  dsimp only
  rcases τ with _ | i
  · have h0 : startRegs input (reg (k := k) none false) = listVal input := by simp [startRegs, reg]
    have h2 : startRegs input (reg (k := k) none true) = 4 * 0 + 3 := by simp [startRegs, reg]
    have hp : posOf (tm.initCfg input) none = 1 := by simp [posOf]
    rw [h0, h2, hp]
    refine ⟨(encodes_listVal input).congr fun j => ?_,
      (encodes_mulAdd_iff (by omega)).mpr ⟨?_, encodes_zero fun j => ?_⟩⟩
    · exact (inCell_one_add input j).symm
    · simp [cellOf, inCell]
    · exact inCell_of_neg _ (by omega)
  · have hz : ∀ s, startRegs input (reg (some i) s) = 0 := by
      intro s
      cases s <;> simp only [startRegs, reg] <;>
        rw [update_of_ne (by omega), update_of_ne (by omega)]
    rw [hz, hz]
    exact ⟨encodes_zero fun j => rfl, encodes_zero fun j => rfl⟩

/-- **The simulator halts exactly when the Turing machine halts.** -/
theorem halts_machine_iff (input : List Bool) :
    (machine tm e).Halts (listVal input) ↔ tm.Halts input := by
  have h0 : 0 < (progs tm e).length := by simp [length_progs]
  have hget : (progs tm e)[0] = .push (reg (k := k) none true) 3
      (.goto (label e (some tm.q₀))) := rfl
  have hreach := link_spec (t := 1) h0 (by rw [hget]; exact ⟨reg_ne_one _ _, trivial⟩)
    (regs := update (fun _ => 0) 0 (listVal input)) (by simp)
  have hrun : (Stmt.push (B := 4) (reg (k := k) none true) 3 (.goto (label e (some tm.q₀)))).run
      (update (fun _ => 0) 0 (listVal input)) = (label e (some tm.q₀), startRegs input) := by
    simp [Stmt.run, startRegs, reg]
  rw [hget, hrun] at hreach
  have hinit : init (listVal input) =
      ⟨linkAddr (progs tm e) 0, update (fun _ => 0) 0 (listVal input)⟩ := by
    simp [init, linkAddr]
  rw [CounterMachine.Halts, hinit, show machine tm e = link 1 (progs tm e) from rfl,
    reaches_eval hreach.to_reflTransGen]
  exact (tr_eval_dom (respects tm e) (rel_init tm e input)).trans (halts_iff_eval_dom tm).symm

end Simulation

end OfMultiTape

/-- **Counter machines simulate multi-tape Turing machines.** For every multi-tape Turing machine
over `Bool` with finitely many states there is a counter machine that halts on input `listVal w`
exactly when the Turing machine halts on `w`. -/
theorem exists_halts_iff_multiTapeTM {k : ℕ} {State : Type} [Finite State]
    (tm : Turing.MultiTapeTM k Bool State) :
    ∃ M : CounterMachine, ∀ w, M.Halts (OfMultiTape.listVal w) ↔ tm.Halts w := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin State
  exact ⟨OfMultiTape.machine tm e, OfMultiTape.halts_machine_iff tm e⟩

end Cslib.Machines.CounterMachine
