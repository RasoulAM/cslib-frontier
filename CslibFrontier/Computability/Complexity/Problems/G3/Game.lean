/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.G3.Clock
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Basic
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import CslibFrontier.Logics.Propositional.CNF.ThreeCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.Views
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Foundations.Order.InflationaryIteration

/-!
# The game for a bounded-space alternating machine

A paced machine view records whose turn it is separately from the owner of the current state.
The two banks store the previous and proposed machine configurations. A selected transition row
checks the old configuration and determines all fields of the new one.

## Main definitions

* `Turing.MultiTapeATM.G3PacedViews.Position`: a finite view and the actual turn of play.
* `Turing.MultiTapeATM.G3NativeGame.instanceFromView`: the game for a machine and its input.

## Main results

* `Turing.MultiTapeATM.G3NativeGame.instanceFromView_mem_iff`: a win in the constructed game
  agrees with the space-bounded machine's acceptance.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

/-!
## Strictly alternating play on ATM views

`nextViews` gives the legal moves; `Position.after` flips the turn on every move.
`WinsWithin` uses G₃'s finite marking convention: II stuck at stage zero, then retain
old wins and add existential or universal predecessors. The stage transfers do not require
the view graph to be acyclic.
-/

namespace Turing.MultiTapeATM.G3PacedViews

variable {k : ℕ} {State : Type}

/-- A finite ATM view together with the actual turn of the paced game. -/
public structure Position (k : ℕ) (State : Type) where
  /-- `false` for I, `true` for II. -/
  secondToMove : Bool
  /-- The underlying machine view. -/
  view : FiniteCfg k Bool State

/-- Every move changes turns, even when the view is unchanged. -/
def Position.after (p : Position k State) (w : FiniteCfg k Bool State) : Position k State :=
  ⟨!p.secondToMove, w⟩

variable (atm : MultiTapeATM k Bool State)

/-- The native owner on a running view, and the losing player on a halted view. -/
def preferred (v : FiniteCfg k Bool State) : Bool :=
  match v.state with
  | some q => atm.universal q
  | none => decide (v.output = [true])

private def native (v : FiniteCfg k Bool State) (q : State) (b : Bool) : FiniteCfg k Bool State :=
  (v.step (atm.action q v.inputSymbol v.workTapeSymbols b)).summarizeOutput

/-- Each listed view `w` is reached in one move to `p.after w`. A wrong turn has exactly
one dummy move; a matched running turn has both native choices; a matched halt is stuck. -/
def nextViews (p : Position k State) : List (FiniteCfg k Bool State) :=
  if p.secondToMove = preferred atm p.view then
    match p.view.state with
    | none => []
    | some q => [native atm p.view q false, native atm p.view q true]
  else [p.view]

/-- Start on I's turn, regardless of which player owns the initial ATM state. -/
@[expose] public def start (input : List Bool) : Position k State :=
  ⟨false, atm.toPTM.toNTM.initView input⟩

private def Pre (t : Bool) (xs : List (FiniteCfg k Bool State))
    (P : FiniteCfg k Bool State → Prop) : Prop :=
  match t with
  | false => ∃ w ∈ xs, P w
  | true => ∀ w ∈ xs, P w

/-- Finite winning stages for I in the paced game. -/
def WinsWithin : ℕ → Position k State → Prop
  | 0, p => p.secondToMove = true ∧ nextViews atm p = []
  | n + 1, p => WinsWithin n p ∨
      Pre p.secondToMove (nextViews atm p) (fun w => WinsWithin n (p.after w))

variable {atm}

theorem preferred_running {v : FiniteCfg k Bool State} {q : State} (h : v.state = some q) :
    preferred atm v = atm.universal q := by
  simp only [preferred, h]

theorem preferred_halted {v : FiniteCfg k Bool State} (h : v.state = none) :
    preferred atm v = decide (v.output = [true]) := by
  simp only [preferred, h]

theorem nextViews_wrong {p : Position k State} (h : p.secondToMove ≠ preferred atm p.view) :
    nextViews atm p = [p.view] :=
  ite_eq_right h

theorem nextViews_halted {p : Position k State} (ht : p.secondToMove = preferred atm p.view)
    (hs : p.view.state = none) : nextViews atm p = [] := by
  simp only [nextViews, ite_eq_left ht, hs]

theorem mem_nextViews_running [Finite State] {p : Position k State} {q : State}
    {w : FiniteCfg k Bool State} (ht : p.secondToMove = preferred atm p.view)
    (hs : p.view.state = some q) :
    w ∈ nextViews atm p ↔ w ∈ atm.toPTM.toNTM.viewSucc p.view := by
  rw [nextViews, ite_eq_left ht, hs, mem_viewSucc_iff (atm := atm) hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (hw | hw)
    · exact ⟨false, hw⟩
    · exact ⟨true, hw⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

theorem winsWithin_zero_iff {p : Position k State} :
    WinsWithin atm 0 p ↔
      p.secondToMove = true ∧ p.view.state = none ∧ p.view.output = [true] := by
  rcases p with ⟨t, v⟩
  cases t with
  | false => simp [WinsWithin]
  | true =>
    cases hs : v.state with
    | none => by_cases ho : v.output = [true] <;> simp [WinsWithin, nextViews, preferred, hs, ho]
    | some q => cases hq : atm.universal q <;> simp [WinsWithin, nextViews, preferred, hs, hq]

private theorem pre_singleton {t : Bool} {v : FiniteCfg k Bool State}
    {P : FiniteCfg k Bool State → Prop} : Pre t [v] P ↔ P v := by
  cases t <;> simp [Pre]

private theorem pre_nil {t : Bool} {P : FiniteCfg k Bool State → Prop} :
    Pre t [] P ↔ t = true := by
  cases t <;> simp [Pre]

private theorem pre_mono {t : Bool} {xs : List (FiniteCfg k Bool State)}
    {P Q : FiniteCfg k Bool State → Prop} (h : ∀ w, P w → Q w) : Pre t xs P → Pre t xs Q := by
  cases t with
  | false =>
    rintro ⟨w, hw, hP⟩
    exact ⟨w, hw, h w hP⟩
  | true => exact fun hP w hw => h w (hP w hw)

private theorem winsWithin_succ_pre_iff {p : Position k State} (n : ℕ) :
    WinsWithin atm (n + 1) p ↔
      Pre p.secondToMove (nextViews atm p) (fun w => WinsWithin atm n (p.after w)) := by
  let pre (P : Position k State → Prop) (q : Position k State) :=
    Pre q.secondToMove (nextViews atm q) (fun w => P (q.after w))
  have hmono : Monotone pre := fun _ _ h q => pre_mono (fun w => h (q.after w))
  have h₀ : WinsWithin atm 0 ≤ pre (WinsWithin atm 0) := by
    rintro q ⟨ht, hnil⟩
    change Pre q.secondToMove (nextViews atm q) _
    rw [ht, hnil, pre_nil]
  exact Iff.of_eq (congrFun
    (Cslib.ForMathlib.succ_eq_map_of_succ_eq_sup hmono h₀ (fun _ => rfl) n) p)

theorem winsWithin_succ_move_iff {p : Position k State} (n : ℕ) :
    WinsWithin atm (n + 1) p ↔
      if p.secondToMove then ∀ w ∈ nextViews atm p, WinsWithin atm n (p.after w)
      else ∃ w ∈ nextViews atm p, WinsWithin atm n (p.after w) := by
  rw [winsWithin_succ_pre_iff]
  cases p.secondToMove <;> rfl

private theorem pre_running [Finite State] {p : Position k State} {q : State}
    {P : FiniteCfg k Bool State → Prop} (ht : p.secondToMove = atm.universal q)
    (hs : p.view.state = some q) :
    Pre p.secondToMove (nextViews atm p) P ↔
      Pre (atm.universal q) (atm.toPTM.toNTM.viewSucc p.view) P := by
  have ha : p.secondToMove = preferred atm p.view := by simpa only [preferred, hs] using ht
  have hm (w) := mem_nextViews_running (p := p) (w := w) ha hs
  rw [ht]
  cases atm.universal q
  · exact exists_congr fun w => and_congr (hm w) Iff.rfl
  · exact forall_congr' fun w => imp_congr (hm w) Iff.rfl

private theorem view_succ_running [Finite State] {v : FiniteCfg k Bool State} {q : State}
    {n : ℕ} (hs : v.state = some q) :
    atm.ViewAcceptsWithin (n + 1) v ↔
      Pre (atm.universal q) (atm.toPTM.toNTM.viewSucc v) (atm.ViewAcceptsWithin n) := by
  cases ht : atm.universal q
  · exact viewAcceptsWithin_succ_of_existential hs ht
  · exact viewAcceptsWithin_succ_of_universal hs ht

private theorem pad {n : ℕ} (p : Position k State)
    (h : WinsWithin atm n ⟨preferred atm p.view, p.view⟩) : WinsWithin atm (n + 1) p := by
  rcases p with ⟨t, v⟩
  by_cases ht : t = preferred atm v
  · subst t
    exact Or.inl h
  · have hflip : (!t) = preferred atm v := by
      cases t <;> cases hv : preferred atm v <;> simp_all
    refine Or.inr ?_
    change Pre t (nextViews atm ⟨t, v⟩) (fun w => WinsWithin atm n ⟨!t, w⟩)
    rw [nextViews_wrong (p := ⟨t, v⟩) ht, pre_singleton]
    change WinsWithin atm n ⟨!t, v⟩
    rwa [hflip]

/-- Each native step costs at most two game moves; allow one extra for a terminal dummy. -/
theorem winsWithin_of_viewAcceptsWithin [Finite State] {n : ℕ} {p : Position k State}
    (h : atm.ViewAcceptsWithin n p.view) : WinsWithin atm (2 * n + 1) p := by
  induction n generalizing p with
  | zero =>
    obtain ⟨hs, ho⟩ := viewAcceptsWithin_zero_iff.mp h
    have ht : preferred atm p.view = true := by simp [preferred, hs, ho]
    exact pad (n := 0) p (winsWithin_zero_iff.mpr ⟨ht, hs, ho⟩)
  | succ n ih =>
    rw [Nat.mul_succ]
    apply pad (atm := atm) p
    let a : Position k State := ⟨preferred atm p.view, p.view⟩
    change WinsWithin atm ((2 * n + 1) + 1) a
    cases hs : p.view.state with
    | none =>
      have ho := (viewAcceptsWithin_of_halted hs).mp h
      exact Or.inl (ih (p := a) ((viewAcceptsWithin_of_halted hs).mpr ho))
    | some q =>
      have ht : a.secondToMove = atm.universal q := by simp only [a, preferred, hs]
      refine Or.inr ((pre_running (p := a) ht hs).mpr ?_)
      exact pre_mono (fun w hw => ih (p := a.after w) hw) ((view_succ_running hs).mp h)

/-- Erasing dummy moves never increases the finite stage. -/
theorem viewAcceptsWithin_of_winsWithin [Finite State] {n : ℕ} {p : Position k State}
    (h : WinsWithin atm n p) : atm.ViewAcceptsWithin n p.view := by
  induction n generalizing p with
  | zero =>
    obtain ⟨_, hs, ho⟩ := winsWithin_zero_iff.mp h
    exact viewAcceptsWithin_zero_iff.mpr ⟨hs, ho⟩
  | succ n ih =>
    change WinsWithin atm n p ∨
      Pre p.secondToMove (nextViews atm p) (fun w => WinsWithin atm n (p.after w)) at h
    rcases h with h | h
    · exact (ih h).mono (Nat.le_succ n)
    by_cases ht : p.secondToMove = preferred atm p.view
    · cases hs : p.view.state with
      | none =>
        have hII : p.secondToMove = true := by
          simpa only [nextViews_halted (p := p) ht hs, pre_nil] using h
        have ho : decide (p.view.output = [true]) = true := by
          simpa only [preferred, hs] using ht.symm.trans hII
        exact (viewAcceptsWithin_of_halted hs).mpr (of_decide_eq_true ho)
      | some q =>
        have hq : p.secondToMove = atm.universal q := by simpa only [preferred, hs] using ht
        exact (view_succ_running hs).mpr
          (pre_mono (fun w hw => ih (p := p.after w) hw) ((pre_running (p := p) hq hs).mp h))
    · have hstep : WinsWithin atm n (p.after p.view) := by
        simpa only [nextViews_wrong (p := p) ht, pre_singleton] using h
      exact (ih hstep).mono (Nat.le_succ n)

/-- ATM acceptance is a finite win from the initial I-turn position. -/
theorem accepts_iff_exists_winsWithin [Finite State] (input : List Bool) :
    atm.Accepts input ↔ ∃ n, WinsWithin atm n (start atm input) := by
  rw [accepts_iff_exists_viewAcceptsWithin (atm := atm) (input := input)]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨2 * n + 1, winsWithin_of_viewAcceptsWithin (p := start atm input) h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, viewAcceptsWithin_of_winsWithin h⟩

end Turing.MultiTapeATM.G3PacedViews

/-!
## Local work-tape cells on bounded native views

At radius `r`, slot `j` holds relative cell `j - r`. The padded read is blank
outside the window. An action reads a destination's shifted source slot, except
when the source is the head cell and the action replaces its symbol.
-/

namespace Turing.G3TapeWindow

open Cslib.Turing

/-- Read slot `j` of the radius-`r` window centered at the work-tape head. -/
@[expose] public def capture {α : Type*} (tape : BiTape α) (r : ℕ) (j : Fin (2 * r + 1)) :
    Option α :=
  tape.read ((j.val : ℤ) - r)

/-- Convert a head-relative offset to a window slot, if the offset is inside the window. -/
@[expose] public def offsetSlot (r : ℕ) (z : ℤ) : Option (Fin (2 * r + 1)) :=
  if h : -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ) then
    some ⟨((r : ℤ) + z).toNat, by omega⟩
  else none

private def paddedRead {α : Type*} {r : ℕ} (cells : Fin (2 * r + 1) → Option α) (z : ℤ) :
    Option α :=
  (offsetSlot r z).elim none cells

private theorem outside_blank {α : Type*} (tape : BiTape α) (r : ℕ)
    (hsize : tape.spaceUsed ≤ r + 1) (z : ℤ)
    (hout : ¬ (-(r : ℤ) ≤ z ∧ z ≤ (r : ℤ))) : tape.read z = none := by
  change 1 + tape.left.toList.length + tape.right.toList.length ≤ r + 1 at hsize
  cases z with
  | ofNat n =>
    change ¬ (-(r : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (r : ℤ)) at hout
    cases n with
    | zero => exact (hout (by omega)).elim
    | succ n =>
      have hlen : tape.right.toList.length ≤ n := by omega
      simp only [BiTape.read, StackTape.read_eq_getElem?, List.getElem?_eq_none hlen, Option.join]
      rfl
  | negSucc n =>
    have hlen : tape.left.toList.length ≤ n := by
      simp only [Int.negSucc_eq] at hout
      omega
    simp only [BiTape.read, StackTape.read_eq_getElem?, List.getElem?_eq_none hlen, Option.join]
    rfl

private theorem paddedRead_capture {α : Type*} (tape : BiTape α) (r : ℕ)
    (hsize : tape.spaceUsed ≤ r + 1) (z : ℤ) :
    paddedRead (capture tape r) z = tape.read z := by
  unfold paddedRead offsetSlot
  split
  next hin =>
    change tape.read (((r : ℤ) + z).toNat - (r : ℤ)) = tape.read z
    apply congrArg tape.read
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  next hout => exact (outside_blank tape r hsize z hout).symm

private def afterWrite {α : Type*} (cells : ℤ → Option α)
    (write : Option (Option α)) (z : ℤ) : Option α :=
  write.elim (cells z) (fun symbol => if z = 0 then symbol else cells z)

/-- A work-cell value supplied by a constant symbol or copied from the old tape window. -/
public inductive WorkCellSource (α : Type*) (r : ℕ)
  | constant (symbol : Option α)
  | copy (slot : Fin (2 * r + 1))

private def WorkCellSource.eval {α : Type*} {r : ℕ}
    (source : WorkCellSource α r) (cells : Fin (2 * r + 1) → Option α) : Option α :=
  match source with
  | .constant symbol => symbol
  | .copy i => cells i

/-- Select the source of the cell at offset `z` after writing at the old head. -/
@[expose] public def workCellSource {α : Type*} (r : ℕ) (write : Option (Option α)) (z : ℤ) :
    WorkCellSource α r :=
  let old := (offsetSlot r z).elim (.constant none) .copy
  write.elim old fun symbol => if z = 0 then .constant symbol else old

private theorem eval_workCellSource {α : Type*} {r : ℕ}
    (cells : Fin (2 * r + 1) → Option α) (write : Option (Option α)) (z : ℤ) :
    (workCellSource r write z).eval cells = afterWrite (paddedRead cells) write z := by
  cases write with
  | none =>
    cases h : offsetSlot r z <;>
      simp [workCellSource, WorkCellSource.eval, afterWrite, paddedRead, h]
  | some symbol =>
    by_cases h : z = 0
    · simp [workCellSource, WorkCellSource.eval, afterWrite, h]
    · cases hslot : offsetSlot r z <;>
        simp [workCellSource, WorkCellSource.eval, afterWrite, paddedRead, h, hslot]

private theorem read_step {α : Type*} (tape : BiTape α)
    (action : Option (Option α) × SignType) (z : ℤ) :
    (tape.step action).read z = afterWrite tape.read action.1 (z + (action.2 : ℤ)) := by
  have hr : tape.Represents tape.read 0 := fun p => by simp only [zero_add]
  have hs := (hr.step action) z
  cases hw : action.1 <;> simpa only [afterWrite, hw, Option.elim_none, Option.elim_some,
    zero_add, Function.update_apply, add_comm (action.2 : ℤ) z] using hs

private theorem capture_step {α : Type*} (tape : BiTape α) (r : ℕ)
    (hsize : tape.spaceUsed ≤ r + 1) (action : Option (Option α) × SignType)
    (j : Fin (2 * r + 1)) :
    capture (tape.step action) r j =
      afterWrite (paddedRead (capture tape r)) action.1 ((j.val : ℤ) - r + (action.2 : ℤ)) := by
  change (tape.step action).read ((j.val : ℤ) - r) = _
  rw [read_step]
  have hpad : paddedRead (capture tape r) = tape.read := funext (paddedRead_capture tape r hsize)
  rw [hpad]

private theorem capture_step_source {α : Type*} (tape : BiTape α) (r : ℕ)
    (hsize : tape.spaceUsed ≤ r + 1) (action : Option (Option α) × SignType)
    (j : Fin (2 * r + 1)) :
    capture (tape.step action) r j =
      (workCellSource r action.1 ((j.val : ℤ) - r + (action.2 : ℤ))).eval (capture tape r) := by
  rw [eval_workCellSource, capture_step _ _ hsize]

/-- The configuration data stored in a game bank, with work tapes limited to head windows. -/
public structure Snapshot (k r : ℕ) (State : Type) where
  /-- The current machine state, or `none` after halting. -/
  state : Option State
  /-- The input head position, including the endmarker positions. -/
  inputPos : ℕ
  /-- The cells of each work tape at offsets `-r` through `r` from its head. -/
  work : Fin k → Fin (2 * r + 1) → Option Bool
  /-- The output category used to determine acceptance at a halt. -/
  output : OutputSummary

/-- Read a finite configuration into windows of radius `r` and summarize its output. -/
@[expose] public def snapshot {k : ℕ} {State : Type} (r : ℕ) (v : FiniteCfg k Bool State) :
    Snapshot k r State :=
  ⟨v.state, v.inputPos.val, fun tape => capture (v.workTapes tape) r,
    OutputSummary.ofList v.output⟩

/-- A core bit: the turn, a one-hot state, output or input field, or a work-cell bit. -/
public inductive CoreBit (k r n : ℕ) (State : Type)
  | turn
  | state (q : Option State)
  | output (summary : OutputSummary)
  | input (slot : Fin (n + 2))
  | work (tape : Fin k) (slot : Fin (2 * r + 1)) (valueBit : Bool)

private def CoreBit.fields (k r n : ℕ) (State : Type) :
    CoreBit k r n State ≃
      Unit ⊕ Option State ⊕ OutputSummary ⊕ Fin (n + 2) ⊕ (Fin k × Fin (2 * r + 1) × Bool) where
  toFun
    | .turn => .inl ()
    | .state q => .inr (.inl q)
    | .output s => .inr (.inr (.inl s))
    | .input j => .inr (.inr (.inr (.inl j)))
    | .work t j b => .inr (.inr (.inr (.inr (t, j, b))))
  invFun
    | .inl _ => .turn
    | .inr (.inl q) => .state q
    | .inr (.inr (.inl s)) => .output s
    | .inr (.inr (.inr (.inl j))) => .input j
    | .inr (.inr (.inr (.inr (t, j, b)))) => .work t j b
  left_inv b := by cases b <;> rfl
  right_inv := by
    rintro (⟨⟩ | q | s | i | ⟨t, j, b⟩) <;> rfl

/-- Enumerate core bits in turn, state, output, input, and work-tape order. -/
public noncomputable def CoreBit.numbering (k r n : ℕ) (State : Type) [Fintype State] :
    CoreBit k r n State ≃
      Fin (1 + (Fintype.card (Option State) + (Fintype.card OutputSummary +
        ((n + 2) + k * ((2 * r + 1) * 2))))) :=
  let cell := ((Equiv.refl (Fin (2 * r + 1))).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let work := ((Equiv.refl (Fin k)).prodCongr cell).trans finProdFinEquiv
  let tapes := ((Equiv.refl (Fin (n + 2))).sumCongr work).trans finSumFinEquiv
  let output := ((Fintype.equivFin OutputSummary).sumCongr tapes).trans finSumFinEquiv
  let state := ((Fintype.equivFin (Option State)).sumCongr output).trans finSumFinEquiv
  (CoreBit.fields k r n State).trans ((finOneEquiv.symm.sumCongr state).trans finSumFinEquiv)

/-- Core fields are numbered by the offsets of the header, input, and work regions. -/
public theorem CoreBit.numbering_apply_val {k r n : ℕ} {State : Type} [Fintype State]
    (bit : CoreBit k r n State) :
    (CoreBit.numbering k r n State bit).val =
      match bit with
      | .turn => 0
      | .state q => 1 + (Fintype.equivFin (Option State) q).val
      | .output s => 1 + (Fintype.card (Option State) + (Fintype.equivFin OutputSummary s).val)
      | .input j => 1 + (Fintype.card (Option State) + (Fintype.card OutputSummary + j.val))
      | .work t j b => 1 + (Fintype.card (Option State) + (Fintype.card OutputSummary +
          ((n + 2) + ((finTwoEquiv.symm b).val + 2 * j.val + (2 * r + 1) * 2 * t.val)))) := by
  cases bit <;> rfl

/-- Read a work cell's presence bit or its value bit, using `false` for a blank value. -/
@[expose] public def workBit (cell : Option Bool) (valueBit : Bool) : Bool :=
  if valueBit then cell.getD false else cell.isSome

private theorem workBit_injective : Function.Injective workBit := by
  intro left right h
  have hp := congrFun h false
  have hv := congrFun h true
  cases left <;> cases right <;> simp_all [workBit]

/-- Interpret a core bit using the turn flag, the snapshot's one-hot fields, and its tape cells. -/
@[expose] public def coreVal {k r n : ℕ} {State : Type} [DecidableEq State]
    (second : Bool) (s : Snapshot k r State) : CoreBit k r n State → Bool
  | .turn => second
  | .state q => decide (s.state = q)
  | .output summary => decide (s.output = summary)
  | .input slot => decide (s.inputPos = slot.val)
  | .work tape slot tag => workBit (s.work tape slot) tag

end Turing.G3TapeWindow

/-!
## A finite table for paced native moves

A native row combines an existing transition-table instruction with the old
output summary. Two dummy row families align the turn without changing the
view. An aligned halt enables no row.
-/

namespace Turing.MultiTapeATM.G3NativeRows

open G3PacedViews (Position preferred preferred_running preferred_halted
  nextViews nextViews_halted nextViews_wrong mem_nextViews_running)
open MultiTapeNTM.ConfigurationGraph (Instruction instructions mem_instructions)

/-- A native instruction with its source output, or a dummy row for a mismatched turn. -/
public inductive Row (k : ℕ) (State : Type)
  | native (entry : Instruction k State) (output : OutputSummary)
  | dummyRunning (state : State)
  | dummyHalted (output : OutputSummary)

variable {k : ℕ} {State : Type} (atm : MultiTapeATM k Bool State)

/-- List native instructions paired with outputs, then the running and halting dummy rows. -/
@[expose] public noncomputable def rows [Fintype State] : List (Row k State) :=
  let outputs := (Finset.univ : Finset OutputSummary).toList
  (instructions atm.toPTM.toNTM).flatMap (fun entry => outputs.map (.native entry)) ++
    (Finset.univ : Finset State).toList.map .dummyRunning ++ outputs.map .dummyHalted

private theorem mem_rows_native [Fintype State] (entry : Instruction k State)
    (output : OutputSummary) :
    Row.native entry output ∈ rows atm ↔
      atm.toPTM.toNTM.Tr entry.state entry.input entry.workTapes entry.action := by
  simp [rows, List.mem_flatMap, List.mem_map, mem_instructions]

private theorem dummyRunning_mem_rows [Fintype State] (q : State) :
    Row.dummyRunning (k := k) q ∈ rows atm := by
  simp [rows, List.mem_flatMap, List.mem_map]

private theorem dummyHalted_mem_rows [Fintype State] (output : OutputSummary) :
    Row.dummyHalted (k := k) output ∈ rows atm := by
  simp [rows, List.mem_flatMap, List.mem_map]

private def enabled (p : Position k State) : Row k State → Prop
  | .native entry output =>
    p.secondToMove = atm.universal entry.state ∧ p.view.state = some entry.state ∧
      p.view.inputSymbol = entry.input ∧ p.view.workTapeSymbols = entry.workTapes ∧
      OutputSummary.ofList p.view.output = output
  | .dummyRunning q => p.view.state = some q ∧ p.secondToMove ≠ atm.universal q
  | .dummyHalted output =>
    p.view.state = none ∧ OutputSummary.ofList p.view.output = output ∧
      p.secondToMove ≠ decide (output = .accept)

/-- The turn on which the row may start, opposite the preferred turn for dummy rows. -/
public def sourceTurn : Row k State → Bool
  | .native entry _ => atm.universal entry.state
  | .dummyRunning q => !(atm.universal q)
  | .dummyHalted output => !(decide (output = .accept))

/-- The required source state; `none` requires a halted configuration. -/
public def Row.requiredState : Row k State → Option State
  | .native entry _ => some entry.state
  | .dummyRunning q => some q
  | .dummyHalted _ => none

/-- The required source output, if the row tests it. -/
public def Row.requiredOutput : Row k State → Option OutputSummary
  | .native _ output | .dummyHalted output => some output
  | .dummyRunning _ => none

/-- The machine instruction for a native row; a dummy row has no instruction. -/
@[expose] public def Row.instruction : Row k State → Option (Instruction k State)
  | .native entry _ => some entry
  | .dummyRunning _ | .dummyHalted _ => none

private theorem enabled_iff_required {p : Position k State} (row : Row k State) :
    enabled atm p row ↔
      p.secondToMove = sourceTurn atm row ∧ p.view.state = row.requiredState ∧
      (∀ entry, row.instruction = some entry →
        p.view.inputSymbol = entry.input ∧ p.view.workTapeSymbols = entry.workTapes) ∧
      (∀ output, row.requiredOutput = some output →
        OutputSummary.ofList p.view.output = output) := by
  cases row with
  | native entry output =>
    simp [enabled, sourceTurn, Row.requiredState, Row.requiredOutput, Row.instruction, and_assoc]
  | dummyRunning q =>
    cases ht : p.secondToMove <;> cases hq : atm.universal q <;>
      simp [enabled, sourceTurn, Row.requiredState, Row.requiredOutput, Row.instruction, ht, hq]
  | dummyHalted output =>
    cases ht : p.secondToMove <;> cases ho : decide (output = .accept) <;>
      simp [enabled, sourceTurn, Row.requiredState, Row.requiredOutput, Row.instruction, ht, ho]

private theorem enabled_sourceTurn {p : Position k State} {row : Row k State}
    (he : enabled atm p row) : p.secondToMove = sourceTurn atm row :=
  ((enabled_iff_required atm row).mp he).1

private def target (v : FiniteCfg k Bool State) : Row k State → FiniteCfg k Bool State
  | .native entry output =>
    { v.step entry.action with output := (output.append entry.action.output).toList }
  | .dummyRunning _ | .dummyHalted _ => v

/-- The output summary after a native instruction, or `none` if the row leaves it unchanged. -/
public def Row.writtenOutput : Row k State → Option OutputSummary
  | .native entry output => some (output.append entry.action.output)
  | .dummyRunning _ | .dummyHalted _ => none

private theorem target_state (v : FiniteCfg k Bool State) (row : Row k State) :
    (target v row).state = (row.instruction.map fun entry => entry.action.state).getD v.state := by
  cases row <;> rfl

private theorem target_outputSummary (v : FiniteCfg k Bool State) (row : Row k State) :
    OutputSummary.ofList (target v row).output =
      row.writtenOutput.getD (OutputSummary.ofList v.output) := by
  cases row <;> simp [target, Row.writtenOutput, OutputSummary.ofList_toList]

private theorem target_input (v : FiniteCfg k Bool State) (row : Row k State) :
    (target v row).input = v.input := by
  cases row <;> rfl

private theorem preferred_of_halted {v : FiniteCfg k Bool State} (h : v.state = none) :
    preferred atm v = decide (OutputSummary.ofList v.output = .accept) := by
  simp only [preferred_halted h, OutputSummary.ofList_eq_accept_iff]

private theorem target_native (v : FiniteCfg k Bool State) (entry : Instruction k State)
    (output : OutputSummary) (ho : OutputSummary.ofList v.output = output) :
    target v (.native entry output) = (v.step entry.action).summarizeOutput := by
  simp only [target, ← ho, FiniteCfg.summarizeOutput, MultiTapeNTM.outputClass, FiniteCfg.step,
    OutputSummary.ofList_append]

private theorem mem_nextViews_iff_exists_row [Fintype State] {p : Position k State}
    {w : FiniteCfg k Bool State} :
    w ∈ nextViews atm p ↔ ∃ row ∈ rows atm, enabled atm p row ∧ w = target p.view row := by
  constructor
  · intro hm
    by_cases ht : p.secondToMove = preferred atm p.view
    · cases hs : p.view.state with
      | none => simp only [nextViews_halted ht hs, List.not_mem_nil] at hm
      | some q =>
        obtain ⟨b, he⟩ :=
          (mem_viewSucc_iff (atm := atm) hs).mp ((mem_nextViews_running ht hs).mp hm)
        let entry : Instruction k State :=
          ⟨q, p.view.inputSymbol, p.view.workTapeSymbols,
            atm.action q p.view.inputSymbol p.view.workTapeSymbols b⟩
        refine ⟨.native entry (OutputSummary.ofList p.view.output), ?_,
          ⟨?_, hs, rfl, rfl, rfl⟩, ?_⟩
        · exact (mem_rows_native atm _ _).mpr ((tr_toNTM_iff_action atm).mpr ⟨b, rfl⟩)
        · simpa only [entry, preferred_running hs] using ht
        · rw [target_native _ _ _ rfl]
          exact he
    · rw [nextViews_wrong ht, List.mem_singleton] at hm
      cases hs : p.view.state with
      | none =>
        exact ⟨.dummyHalted (OutputSummary.ofList p.view.output),
          dummyHalted_mem_rows atm _,
          ⟨hs, rfl, (preferred_of_halted atm hs) ▸ ht⟩, hm⟩
      | some q =>
        exact ⟨.dummyRunning q, dummyRunning_mem_rows atm _,
          ⟨hs, by simpa only [preferred_running hs] using ht⟩, hm⟩
  · rintro ⟨row, hr, he, rfl⟩
    cases row with
    | native entry output =>
      obtain ⟨ht, hs, hi, hh, ho⟩ := he
      have hturn : p.secondToMove = preferred atm p.view := by
        rwa [preferred_running hs]
      obtain ⟨b, hb⟩ := (tr_toNTM_iff_action atm).mp ((mem_rows_native atm _ _).mp hr)
      refine (mem_nextViews_running hturn hs).mpr ((mem_viewSucc_iff (atm := atm) hs).mpr ⟨b, ?_⟩)
      rw [target_native _ _ _ ho, hb, hi, hh]
    | dummyRunning q =>
      obtain ⟨hs, ht⟩ := he
      have hturn : p.secondToMove ≠ preferred atm p.view := by
        rwa [preferred_running hs]
      rw [nextViews_wrong hturn]
      exact List.mem_singleton_self _
    | dummyHalted output =>
      obtain ⟨hs, ho, ht⟩ := he
      have hturn : p.secondToMove ≠ preferred atm p.view := by
        rwa [preferred_of_halted atm hs, ho]
      rw [nextViews_wrong hturn]
      exact List.mem_singleton_self _

private theorem reachable_of_mem_nextViews [Finite State] {input : List Bool} {p : Position k State}
    {w : FiniteCfg k Bool State}
    (hp : Relation.ReflTransGen atm.toPTM.toNTM.ViewStep (atm.toPTM.toNTM.initView input) p.view)
    (hw : w ∈ nextViews atm p) :
    Relation.ReflTransGen atm.toPTM.toNTM.ViewStep (atm.toPTM.toNTM.initView input) w := by
  by_cases ht : p.secondToMove = preferred atm p.view
  · cases hs : p.view.state with
    | none => simp only [nextViews_halted ht hs, List.not_mem_nil] at hw
    | some q => exact hp.tail (MultiTapeNTM.viewStep_of_mem_viewSucc
        ((mem_nextViews_running ht hs).mp hw))
  · rw [nextViews_wrong ht, List.mem_singleton] at hw
    exact hw ▸ hp

end Turing.MultiTapeATM.G3NativeRows

/-!
## A fixed-stride clause row

Use one slot per old header bit, two per new header bit, and one input-symbol check
plus four marker-movement clauses per input position. Work tapes use two head-symbol
checks and four clauses per cell. Tautologies fill unused slots, so the emitter can
find a clause's row and position without counting any preceding active checks.
-/

namespace Cslib.Complexity.G3IndexedRow

open Cslib.Logic.PL
open _root_.Turing (moveInputPos moveInputPosNat val_moveInputPos_eq_moveInputPosNat
  le_add_one_of_moveInputPosNat_eq)

variable {V : Type*} {header inputs tapes cells : ℕ}

/-- A clause containing both polarities of `v`, used for an unconstrained slot. -/
@[expose] public def tautology (v : V) : Clause V :=
  [(v, false), (v, true)]

private theorem eval_tautology (a : V → Bool) (v : V) :
    (tautology v).eval a = true := by
  cases h : a v <;> simp [tautology, h]

/-- Require a value of `v` if one is given, and impose no constraint otherwise. -/
@[expose] public def pin (v : V) (required : Option Bool) : Clause V :=
  required.elim (tautology v) fun b => [(v, b)]

private theorem eval_pin (a : V → Bool) (v : V) (required : Option Bool) :
    (pin v required).eval a = true ↔ ∀ b, required = some b → a v = b := by
  cases required <;> simp [pin, eval_tautology]

private theorem length_pin_le (v : V) (required : Option Bool) :
    (pin v required).length ≤ 2 := by
  cases required <;> simp [pin, tautology]

/-- One of the two clauses forcing `dst` to equal a constant or a source variable. -/
@[expose] public def writeClause (dst : V) (src : Bool ⊕ V) (direction : Bool) : Clause V :=
  match src with
  | .inl b => if direction then tautology dst else [(dst, b)]
  | .inr v => [(v, !direction), (dst, direction)]

private theorem eval_write (a : V → Bool) (dst : V) (src : Bool ⊕ V) :
    (∀ d, (writeClause dst src d).eval a = true) ↔ a dst = src.elim id a := by
  cases src with
  | inl b => simp [Bool.forall_bool, writeClause, eval_tautology]
  | inr v =>
    cases hs : a v <;> cases hd : a dst <;> simp [Bool.forall_bool, writeClause, hs, hd]

private theorem length_writeClause_le (dst : V) (src : Bool ⊕ V) (direction : Bool) :
    (writeClause dst src direction).length ≤ 2 := by
  cases src <;> cases direction <;> simp [writeClause, tautology]

/-- Four clauses equating the new marker bit to the disjunction of its possible sources. -/
@[expose] public def markerClause (dst : V) (incoming : Fin 3 → Option V) : Fin 4 → Clause V :=
  Fin.cases
    ((dst, false) :: List.ofFn fun i => (incoming i).elim (dst, false) fun v => (v, true))
    (fun i => (incoming i).elim (tautology dst) fun v => [(v, false), (dst, true)])

private theorem eval_marker_back (a : V → Bool) (dst : V) (incoming : Fin 3 → Option V) :
    (markerClause dst incoming 0).eval a = true ↔
      a dst = true → ∃ j v, incoming j = some v ∧ a v = true := by
  change Clause.eval a
    ((dst, false) :: List.ofFn fun i => (incoming i).elim (dst, false) fun v => (v, true)) =
      true ↔ _
  rw [Clause.eval_eq_true_iff]
  constructor
  · intro h hd
    obtain ⟨l, hl, hv⟩ := h
    rcases List.mem_cons.mp hl with rfl | hl
    · simp [hd] at hv
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      cases hi : incoming j with
      | none => simp [hi, hd] at hv
      | some v => exact ⟨j, v, hi, by simpa only [hi, Option.elim_some] using hv⟩
  · intro h
    cases hd : a dst with
    | false => exact ⟨(dst, false), List.mem_cons_self, hd⟩
    | true =>
      obtain ⟨j, v, hj, hv⟩ := h hd
      refine ⟨(v, true), List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, ?_⟩), hv⟩
      simp only [hj, Option.elim_some]

private theorem eval_marker_forward (a : V → Bool) (dst : V) (incoming : Fin 3 → Option V)
    (j : Fin 3) : (markerClause dst incoming j.succ).eval a = true ↔
      ∀ v, incoming j = some v → a v = true → a dst = true := by
  change ((incoming j).elim (tautology dst) fun v => [(v, false), (dst, true)]).eval a =
    true ↔ _
  cases incoming j with
  | none => simp [eval_tautology]
  | some v => cases hv : a v <;> cases hd : a dst <;> simp [hv, hd]

private theorem eval_marker (a : V → Bool) (dst : V) (incoming : Fin 3 → Option V) :
    (∀ j, (markerClause dst incoming j).eval a = true) ↔
      (a dst = true ↔ ∃ j v, incoming j = some v ∧ a v = true) := by
  constructor
  · intro h
    exact ⟨(eval_marker_back a dst incoming).mp (h 0), fun ⟨j, v, hj, hv⟩ =>
      (eval_marker_forward a dst incoming j).mp (h j.succ) v hj hv⟩
  · intro h j
    exact Fin.cases ((eval_marker_back a dst incoming).mpr h.mp)
      (fun i => (eval_marker_forward a dst incoming i).mpr fun v hi hv => h.mpr ⟨i, v, hi, hv⟩) j

private theorem length_markerClause_le (dst : V) (incoming : Fin 3 → Option V) (j : Fin 4) :
    (markerClause dst incoming j).length ≤ 4 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [markerClause]
  · cases h : incoming i <;> simp [markerClause, h, tautology]

/-- The left neighbor (clipped at zero), current slot, or right neighbor of `j`. -/
@[expose] public def candidate (j : ℕ) (i : Fin 3) : ℕ :=
  if i.val = 0 then j - 1 else if i.val = 1 then j else j + 1

/-- Keep a candidate source only if it lies on the input tape and the move sends it to `j`. -/
@[expose] public def markerSourceAt {n : ℕ} (d : SignType) (j : Fin (n + 2)) (i : Fin 3) :
    Option (Fin (n + 2)) :=
  if h : candidate j.val i < n + 2 ∧ moveInputPosNat n (candidate j.val i) d = j.val then
    some ⟨candidate j.val i, h.1⟩
  else none

private theorem exists_markerSourceAt_iff {n : ℕ} (p j : Fin (n + 2)) (d : SignType) :
    (∃ i, markerSourceAt d j i = some p) ↔ moveInputPos p d = j := by
  constructor
  · rintro ⟨i, hi⟩
    unfold markerSourceAt at hi
    split at hi
    next h =>
      have hv : candidate j.val i = p.val := congrArg Fin.val (Option.some.inj hi)
      exact Fin.ext ((val_moveInputPos_eq_moveInputPosNat p d).trans (hv ▸ h.2))
    next _ => cases hi
  · intro hm
    have he := (val_moveInputPos_eq_moveInputPosNat p d).symm.trans (congrArg Fin.val hm)
    have hb := le_add_one_of_moveInputPosNat_eq p.isLt he
    have hc : p.val = j.val - 1 ∨ p.val = j.val ∨ p.val = j.val + 1 := by omega
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, candidate j.val i = p.val := by
      rcases hc with h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
    have hvalid : candidate j.val i < n + 2 ∧
        moveInputPosNat n (candidate j.val i) d = j.val := by
      rw [hi]
      exact ⟨p.isLt, he⟩
    exact ⟨i, by
      rw [markerSourceAt, dite_eq_left hvalid]
      exact congrArg some (Fin.ext hi)⟩

/-- Variable names for the header, one-hot input marker, and bounded work cells of a bank. -/
public structure Fields (V : Type*) (header inputs tapes cells : ℕ) where
  /-- The variable for each header bit. -/
  headerBit : Fin header → V
  /-- The variable for each position of the one-hot input marker. -/
  markerBit : Fin inputs → V
  /-- The presence or value variable for a cell of a work tape. -/
  workBit : Fin tapes → Fin cells → Bool → V

/-- The old bit requirements and new bit sources for one native transition-table row. -/
public structure Row (header inputs tapes cells : ℕ) where
  /-- The required value of an old header bit, if constrained. -/
  headerGuard : Fin header → Option Bool
  /-- The constant or old header bit to write at each new header position. -/
  headerSource : Fin header → Bool ⊕ Fin header
  /-- The required value of an old input marker bit, if constrained. -/
  inputGuard : Fin inputs → Option Bool
  /-- The possible old marker positions that move to each new position. -/
  markerSource : Fin inputs → Fin 3 → Option (Fin inputs)
  /-- The required presence and value bits of the old head cell on each work tape. -/
  headGuard : Fin tapes → Bool → Option Bool
  /-- The constant or old cell supplying each bit of the updated work window. -/
  cellSource : Fin tapes → Fin cells → Bool → Bool ⊕ Fin cells

/-- The six regions of a row's fixed-stride clause block, in serialization order. -/
public abbrev Slot (header inputs tapes cells : ℕ) :=
  Fin header ⊕ (Fin header × Bool) ⊕ Fin inputs ⊕ (Fin inputs × Fin 4) ⊕
    (Fin tapes × Bool) ⊕ (Fin tapes × Fin cells × Bool × Bool)

/-- The number of clause slots in one row, including unconstrained slots. -/
public abbrev Stride (header inputs tapes cells : ℕ) :=
  header + (header * 2 + (inputs + (inputs * 4 + (tapes * 2 + tapes * (cells * (2 * 2))))))

/-- Flatten the six clause slot regions into consecutive indices within a row. -/
@[expose] public def slotNumbering :
    Slot header inputs tapes cells ≃ Fin (Stride header inputs tapes cells) :=
  let boolPair := (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let workCell := ((Equiv.refl (Fin cells)).prodCongr boolPair).trans finProdFinEquiv
  let workWrite := ((Equiv.refl (Fin tapes)).prodCongr workCell).trans finProdFinEquiv
  let workRead := ((Equiv.refl (Fin tapes)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let work := (workRead.sumCongr workWrite).trans finSumFinEquiv
  let move := ((finProdFinEquiv : Fin inputs × Fin 4 ≃ _).sumCongr work).trans finSumFinEquiv
  let input := ((Equiv.refl (Fin inputs)).sumCongr move).trans finSumFinEquiv
  let headerWrite := ((Equiv.refl (Fin header)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let afterRead := (headerWrite.sumCongr input).trans finSumFinEquiv
  ((Equiv.refl (Fin header)).sumCongr afterRead).trans finSumFinEquiv

/-- Emit the clause for a given row slot using the variable names of the old and new banks. -/
@[expose] public def clauseAt (old new : Fields V header inputs tapes cells) (head : Fin cells)
    (row : Row header inputs tapes cells) : Slot header inputs tapes cells → Clause V
  | .inl i => pin (old.headerBit i) (row.headerGuard i)
  | .inr (.inl (i, d)) =>
    writeClause (new.headerBit i) ((row.headerSource i).map id old.headerBit) d
  | .inr (.inr (.inl j)) => pin (old.markerBit j) (row.inputGuard j)
  | .inr (.inr (.inr (.inl (j, d)))) =>
    markerClause (new.markerBit j) (fun i => (row.markerSource j i).map old.markerBit) d
  | .inr (.inr (.inr (.inr (.inl (t, b))))) => pin (old.workBit t head b) (row.headGuard t b)
  | .inr (.inr (.inr (.inr (.inr (t, j, b, d))))) =>
    writeClause (new.workBit t j b) ((row.cellSource t j b).map id fun i => old.workBit t i b) d

private def clauses (old new : Fields V header inputs tapes cells) (head : Fin cells)
    (row : Row header inputs tapes cells) : CNF V :=
  List.ofFn (clauseAt old new head row ∘ slotNumbering.symm)

private theorem length_of_mem_clauses_le (old new : Fields V header inputs tapes cells)
    (head : Fin cells) (row : Row header inputs tapes cells) {c : Clause V}
    (hc : c ∈ clauses old new head row) : c.length ≤ 4 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  change (clauseAt old new head row (slotNumbering.symm i)).length ≤ 4
  rcases slotNumbering.symm i with j | ⟨j, d⟩ | j | ⟨j, d⟩ | ⟨t, b⟩ | ⟨t, j, b, d⟩
  · exact (length_pin_le _ _).trans (by decide)
  · exact (length_writeClause_le _ _ _).trans (by decide)
  · exact (length_pin_le _ _).trans (by decide)
  · exact length_markerClause_le _ _ _
  · exact (length_pin_le _ _).trans (by decide)
  · exact (length_writeClause_le _ _ _).trans (by decide)

private theorem eval_clauses (a : V → Bool) (old new : Fields V header inputs tapes cells)
    (head : Fin cells) (row : Row header inputs tapes cells) :
    (clauses old new head row).eval a = true ↔
      (∀ i b, row.headerGuard i = some b → a (old.headerBit i) = b) ∧
      (∀ i, a (new.headerBit i) = ((row.headerSource i).map id old.headerBit).elim id a) ∧
      (∀ i b, row.inputGuard i = some b → a (old.markerBit i) = b) ∧
      (∀ i, a (new.markerBit i) = true ↔
        ∃ j v, (row.markerSource i j).map old.markerBit = some v ∧ a v = true) ∧
      (∀ t b v, row.headGuard t b = some v → a (old.workBit t head b) = v) ∧
      (∀ t j b, a (new.workBit t j b) =
        ((row.cellSource t j b).map id fun i => old.workBit t i b).elim id a) := by
  rw [CNF.eval_eq_true_iff]
  have heval :
      (∀ c ∈ clauses old new head row, Clause.eval a c = true) ↔
        ∀ s, (clauseAt old new head row s).eval a = true := by
    constructor
    · intro h s
      exact h _ (List.mem_ofFn.mpr ⟨slotNumbering s, by
        simp only [Function.comp_apply, Equiv.symm_apply_apply]⟩)
    · intro h c hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      exact h (slotNumbering.symm i)
  rw [heval]
  simp only [Sum.forall, Prod.forall, clauseAt, eval_pin, eval_write, eval_marker]

/-- Enumerate row checks in row-major order, with the corresponding selector guarding each. -/
@[expose] public def guardedGridClause {rows stride : ℕ} (select : Fin rows → V)
    (checks : Fin rows → Fin stride → Clause V) : Fin (rows * stride) → Clause V :=
  Cslib.BitString.blocksEquiv.symm fun r s => (select r, false) :: checks r s

end Cslib.Complexity.G3IndexedRow

/-!
## Lowering a native row to indexed bit constraints

Old one-hot fields need only positive pins. New one-hot fields are written in
full. A dummy row copies the input marker, work cells and header except for
turn; a native row uses the actual input movement and work-tape update.
-/

namespace Turing.MultiTapeATM.G3NativeCompiler

open G3PacedViews (Position)
open G3TapeWindow (CoreBit capture capture_step_source coreVal snapshot
  workBit workBit_injective workCellSource)
open Cslib.Complexity.G3IndexedRow (Fields markerSourceAt)

variable {k r n : ℕ} {State V : Type}

/-- Turn, state, and output-summary fields of the core header. -/
public abbrev Header (State : Type) := Unit ⊕ Option State ⊕ OutputSummary

/-- The number of header bits: one for turn and one-hot fields for state and output. -/
public abbrev HeaderSize (State : Type) [Fintype State] :=
  1 + (Fintype.card (Option State) + Fintype.card OutputSummary)

/-- Number the header bits in turn, state, and output order. -/
@[expose] public noncomputable def headerNumbering [Fintype State] :
    Header State ≃ Fin (HeaderSize State) :=
  let stateOutput :=
    ((Fintype.equivFin (Option State)).sumCongr (Fintype.equivFin OutputSummary)).trans
      finSumFinEquiv
  (finOneEquiv.symm.sumCongr stateOutput).trans finSumFinEquiv

/-- View a header bit as a bit of the full configuration encoding. -/
@[expose] public def headerCoreBit : Header State → CoreBit k r n State
  | .inl _ => .turn
  | .inr (.inl state) => .state state
  | .inr (.inr output) => .output output

/-- Use the configuration bit labels as header, marker, and work-cell variable names. -/
@[expose] public noncomputable def coreFields [Fintype State] (label : CoreBit k r n State → V) :
    Fields V (HeaderSize State) (n + 2) k (2 * r + 1) where
  headerBit i := label (headerCoreBit (headerNumbering.symm i))
  markerBit i := label (.input i)
  workBit t j b := label (.work t j b)

/-- Check the old turn and pin the true bits of the required state and output fields. -/
@[expose] public def requiredHeader [DecidableEq State] (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) : Header State → Option Bool
  | .inl _ => some (G3NativeRows.sourceTurn atm row)
  | .inr (.inl q) => if row.requiredState = q then some true else none
  | .inr (.inr o) => if row.requiredOutput = some o then some true else none

private def headerValue [DecidableEq State] (turn : Bool) (state : Option State)
    (output : OutputSummary) : Header State → Bool
  | .inl _ => turn
  | .inr (.inl q) => decide (state = q)
  | .inr (.inr o) => decide (output = o)

private theorem coreVal_headerCoreBit [DecidableEq State] (turn : Bool)
    (v : FiniteCfg k Bool State) (i : Header State) :
    coreVal (n := n) turn (snapshot r v) (headerCoreBit i) =
      headerValue turn v.state (OutputSummary.ofList v.output) i := by
  rcases i with u | q | o <;> rfl

private theorem requiredHeader_iff [DecidableEq State] (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) (turn : Bool) (state : Option State)
    (output : OutputSummary) :
    (∀ i b, requiredHeader atm row i = some b → headerValue turn state output i = b) ↔
      turn = G3NativeRows.sourceTurn atm row ∧ state = row.requiredState ∧
      (∀ o, row.requiredOutput = some o → output = o) := by
  constructor
  · intro h
    refine ⟨h (.inl ()) _ rfl, ?_, ?_⟩
    · exact of_decide_eq_true (h (.inr (.inl row.requiredState)) true (by simp [requiredHeader]))
    · intro o ho
      exact of_decide_eq_true (h (.inr (.inr o)) true (by simp [requiredHeader, ho]))
  · rintro ⟨ht, hs, ho⟩ (u | q | o) b hb
    · exact ht.trans (Option.some.inj hb)
    · by_cases hq : row.requiredState = q
      · have hp : true = b :=
          Option.some.inj (by simpa only [requiredHeader, ite_eq_left hq] using hb)
        exact (decide_eq_true (hs.trans hq)).trans hp
      · simp [requiredHeader, hq] at hb
    · by_cases hout : row.requiredOutput = some o
      · have hp : true = b :=
          Option.some.inj (by simpa only [requiredHeader, ite_eq_left hout] using hb)
        exact (decide_eq_true (ho o hout)).trans hp
      · simp [requiredHeader, hout] at hb

/-- Toggle the turn, and write new state and output fields only for a native row. -/
@[expose] public def writtenHeader [DecidableEq State] (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) : Header State → Option Bool
  | .inl _ => some (!(G3NativeRows.sourceTurn atm row))
  | .inr (.inl q) => row.instruction.map fun entry => decide (entry.action.state = q)
  | .inr (.inr o) => row.writtenOutput.map fun output => decide (output = o)

/-- An instruction excludes input markers at positions where it would read a different symbol. -/
public def requiredInput (word : List Bool) (row : G3NativeRows.Row k State)
    (pos : ℕ) : Option Bool :=
  row.instruction.bind fun entry => if inputAt word pos = entry.input then none else some false

public theorem requiredInput_eq (word : List Bool) (row : G3NativeRows.Row k State) (pos : ℕ) :
    requiredInput word row pos =
      row.instruction.bind (fun entry =>
        if inputAt word pos = entry.input then none else some false) :=
  (rfl)

private theorem requiredInput_iff (word : List Bool) (row : G3NativeRows.Row k State)
    (p : Fin (word.length + 2)) :
    (∀ (j : Fin (word.length + 2)) b, requiredInput word row j = some b → decide (p = j) = b) ↔
      ∀ entry, row.instruction = some entry → inputAt word p.val = entry.input := by
  constructor
  · intro h entry he
    by_contra hread
    have hb : requiredInput word row p = some false := by simp [requiredInput, he, hread]
    have hp := h p false hb
    simp at hp
  · intro h j b hb
    unfold requiredInput at hb
    generalize he : row.instruction = instruction at hb
    cases instruction with
    | none => cases hb
    | some entry =>
      by_cases hj : inputAt word j.val = entry.input
      · simp [hj] at hb
      · have hfalse : false = b :=
          Option.some.inj (by simpa [hj] using hb)
        have hne : p ≠ j := fun hpj => hj (hpj ▸ h entry he)
        exact (decide_eq_false hne).trans hfalse

private theorem requiredWork_iff (row : G3NativeRows.Row k State)
    (current : Fin k → Option Bool) :
    (∀ t tag b, (row.instruction.map fun entry => workBit (entry.workTapes t) tag) = some b →
      workBit (current t) tag = b) ↔
      ∀ entry, row.instruction = some entry → current = entry.workTapes := by
  constructor
  · intro h entry he
    funext t
    apply workBit_injective
    funext tag
    exact h t tag _ (by simp only [he, Option.map_some])
  · intro h t tag b hb
    generalize he : row.instruction = instruction at hb
    cases instruction with
    | none => cases hb
    | some entry =>
      have hbit := congrFun (h entry he) t
      rw [hbit]
      exact Option.some.inj hb

/-- Select an incoming marker for the input move, or copy the marker on a dummy row. -/
@[expose] public def inputSource (row : G3NativeRows.Row k State) (dst : Fin (n + 2)) (i : Fin 3) :
    Option (Fin (n + 2)) :=
  row.instruction.elim (if i = 0 then some dst else none)
    (fun entry => markerSourceAt entry.action.inputTape dst i)

/-- Compute the constant or old cell used by a work-tape write and shift. -/
@[expose] public def cellSource (row : G3NativeRows.Row k State) (t : Fin k)
    (j : Fin (2 * r + 1)) (tag : Bool) : Bool ⊕ Fin (2 * r + 1) :=
  row.instruction.elim (.inr j) fun entry =>
    let update := entry.action.workTapes t
    match workCellSource r update.1 ((j.val : ℤ) - r + (update.2 : ℤ)) with
    | .constant symbol => .inl (workBit symbol tag)
    | .copy i => .inr i

/-- Compile a machine row into the bit guards and write sources for the fixed input and window. -/
@[expose] public noncomputable def compileRow [Fintype State] [DecidableEq State]
    (atm : MultiTapeATM k Bool State) (word : List Bool) (r : ℕ) (row : G3NativeRows.Row k State) :
    Cslib.Complexity.G3IndexedRow.Row (HeaderSize State) (word.length + 2) k (2 * r + 1) where
  headerGuard i := requiredHeader atm row (headerNumbering.symm i)
  headerSource i := (writtenHeader atm row (headerNumbering.symm i)).elim (.inr i) Sum.inl
  inputGuard i := requiredInput word row i
  markerSource := inputSource row
  headGuard t b := row.instruction.map fun entry => workBit (entry.workTapes t) b
  cellSource := cellSource row

private def inputCursor (word : List Bool) (v : FiniteCfg k Bool State) (hword : v.input = word) :
    Fin (word.length + 2) :=
  Fin.cast (congrArg (fun w : List Bool => w.length + 2) hword) v.inputPos

private theorem input_at_cursor (word : List Bool) (v : FiniteCfg k Bool State)
    (hword : v.input = word) : inputAt word (inputCursor word v hword).val = v.inputSymbol := by
  subst word
  exact (Cfg.inputSymbol_eq_inputAt v.toCfg).symm

/-- The center of a work window, corresponding to the cell under the tape head. -/
public abbrev headSlot (r : ℕ) : Fin (2 * r + 1) :=
  ⟨r, by omega⟩

private theorem capture_head (v : FiniteCfg k Bool State) (r : ℕ) (t : Fin k) :
    capture (v.workTapes t) r (headSlot r) = v.workTapeSymbols t := by
  change (v.workTapes t).read ((r : ℤ) - r) = (v.workTapes t).head
  rw [sub_self]
  rfl

private theorem sourceChecks_iff [Fintype State] [DecidableEq State]
    (atm : MultiTapeATM k Bool State) (word : List Bool) (p : Position k State)
    (hword : p.view.input = word) (r : ℕ) (row : G3NativeRows.Row k State) :
    let c := compileRow atm word r row
    (∀ i b, c.headerGuard i = some b → headerValue p.secondToMove p.view.state
      (OutputSummary.ofList p.view.output) (headerNumbering.symm i) = b) ∧
    (∀ j b, c.inputGuard j = some b → decide (inputCursor word p.view hword = j) = b) ∧
    (∀ t tag b, c.headGuard t tag = some b →
      workBit (capture (p.view.workTapes t) r (headSlot r)) tag = b) ↔
      G3NativeRows.enabled atm p row := by
  dsimp only [compileRow]
  have hheader : ∀ i : Header State, ∃ j, headerNumbering.symm j = i :=
    headerNumbering.symm.surjective
  rw [show (∀ i b, requiredHeader atm row (headerNumbering.symm i) = some b →
        headerValue p.secondToMove p.view.state (OutputSummary.ofList p.view.output)
          (headerNumbering.symm i) = b) ↔
      (∀ j b, requiredHeader atm row j = some b →
        headerValue p.secondToMove p.view.state (OutputSummary.ofList p.view.output) j = b) from
      ⟨fun h j => by obtain ⟨i, rfl⟩ := hheader j; exact h i, fun h i => h _⟩,
    requiredHeader_iff, requiredInput_iff]
  simp only [capture_head, requiredWork_iff, input_at_cursor, G3NativeRows.enabled_iff_required]
  exact ⟨fun ⟨⟨ht, hs, ho⟩, hi, hw⟩ => ⟨ht, hs, fun e he => ⟨hi e he, hw e he⟩, ho⟩,
    fun ⟨ht, hs, hreads, ho⟩ => ⟨⟨ht, hs, ho⟩, fun e he => (hreads e he).1,
      fun e he => (hreads e he).2⟩⟩

private theorem exists_inputSource_iff (row : G3NativeRows.Row k State)
    (p j : Fin (n + 2)) :
    (∃ i, inputSource row j i = some p) ↔
      row.instruction.elim p (fun entry => moveInputPos p entry.action.inputTape) = j := by
  cases he : row.instruction with
  | none =>
    simp only [inputSource, he, Option.elim_none]
    constructor
    · rintro ⟨i, hi⟩
      split at hi
      · exact (Option.some.inj hi).symm
      · cases hi
    · rintro rfl
      exact ⟨0, by simp⟩
  | some entry =>
    simpa only [inputSource, he, Option.elim_some] using
      Cslib.Complexity.G3IndexedRow.exists_markerSourceAt_iff p j entry.action.inputTape

private theorem writtenHeader_spec [DecidableEq State] (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) (v : FiniteCfg k Bool State) (turn : Bool)
    (i : Header State) :
    (writtenHeader atm row i).getD (headerValue turn v.state (OutputSummary.ofList v.output) i) =
      headerValue (!(G3NativeRows.sourceTurn atm row)) (G3NativeRows.target v row).state
        (OutputSummary.ofList (G3NativeRows.target v row).output) i := by
  rcases i with u | q | o
  · rfl
  · rw [G3NativeRows.target_state]
    cases row <;> rfl
  · rw [G3NativeRows.target_outputSummary]
    cases row <;> rfl

private theorem target_cursor_eq (word : List Bool) (v : FiniteCfg k Bool State)
    (hword : v.input = word) (row : G3NativeRows.Row k State) :
    inputCursor word (G3NativeRows.target v row)
      ((G3NativeRows.target_input v row).trans hword) =
        row.instruction.elim (inputCursor word v hword)
          (fun entry => moveInputPos (inputCursor word v hword) entry.action.inputTape) := by
  subst word
  cases row <;> apply Fin.ext <;> rfl

private theorem cellSource_spec (v : FiniteCfg k Bool State) (row : G3NativeRows.Row k State)
    (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) (hsize : (v.workTapes t).spaceUsed ≤ r + 1) :
    (cellSource row t j tag).elim id (fun i => workBit (capture (v.workTapes t) r i) tag) =
      workBit (capture ((G3NativeRows.target v row).workTapes t) r j) tag := by
  cases row with
  | native entry output =>
    have hread := capture_step_source (v.workTapes t) r hsize (entry.action.workTapes t) j
    change capture ((G3NativeRows.target v (.native entry output)).workTapes t) r j = _ at hread
    rw [hread]
    let src := workCellSource r (entry.action.workTapes t).1
      ((j.val : ℤ) - r + ((entry.action.workTapes t).2 : ℤ))
    change (match src with
      | .constant symbol => Sum.inl (workBit symbol tag)
      | .copy i => Sum.inr i).elim id (fun i => workBit (capture (v.workTapes t) r i) tag) =
        workBit (src.eval (capture (v.workTapes t) r)) tag
    cases src <;> rfl
  | dummyRunning _ | dummyHalted _ => rfl

private theorem eval_compiledRow [Fintype State] [DecidableEq State]
    (atm : MultiTapeATM k Bool State) (word : List Bool) (p : Position k State)
    (hword : p.view.input = word) (r : ℕ) (row : G3NativeRows.Row k State)
    (hsize : ∀ t, (p.view.workTapes t).spaceUsed ≤ r + 1)
    (old new : CoreBit k r word.length State → V) (a : V → Bool)
    (hold : ∀ b, a (old b) = coreVal p.secondToMove (snapshot r p.view) b) :
    (Cslib.Complexity.G3IndexedRow.clauses (coreFields old) (coreFields new)
      (headSlot r) (compileRow atm word r row)).eval a = true ↔
      G3NativeRows.enabled atm p row ∧ ∀ b, a (new b) =
        coreVal (!(G3NativeRows.sourceTurn atm row))
          (snapshot r (G3NativeRows.target p.view row)) b := by
  let c := compileRow atm word r row
  let v' := G3NativeRows.target p.view row
  let turn' := !(G3NativeRows.sourceTurn atm row)
  let cursor := inputCursor word p.view hword
  let cursor' := inputCursor word v' ((G3NativeRows.target_input p.view row).trans hword)
  have oldHeader (i : Header State) :
      a (old (headerCoreBit i)) =
        headerValue p.secondToMove p.view.state (OutputSummary.ofList p.view.output) i :=
    (hold _).trans (coreVal_headerCoreBit _ _ _)
  have oldMarker (j : Fin (word.length + 2)) : a (old (.input j)) = decide (cursor = j) := by
    rw [hold]
    change decide (cursor.val = j.val) = decide (cursor = j)
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Fin.ext_iff])
  have oldWork (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) :
      a (old (.work t j tag)) = workBit (capture (p.view.workTapes t) r j) tag :=
    hold _
  have newHeader (i : Fin (HeaderSize State)) :
      ((c.headerSource i).map id (coreFields old).headerBit).elim id a =
        coreVal (n := word.length) turn' (snapshot r v')
          (headerCoreBit (headerNumbering.symm i)) := by
    rw [coreVal_headerCoreBit, ← writtenHeader_spec atm row p.view p.secondToMove, ← oldHeader]
    dsimp only [c, compileRow, coreFields]
    cases writtenHeader atm row (headerNumbering.symm i) <;> rfl
  have newMarker (j : Fin (word.length + 2)) :
      (∃ i v, (c.markerSource j i).map (coreFields old).markerBit = some v ∧ a v = true) ↔
        coreVal (n := word.length) turn' (snapshot r v') (.input j) = true := by
    change (∃ i, ∃ v ∈ (inputSource row j i).map (fun q => old (.input q)), a v = true) ↔ _
    conv_lhs =>
      simp only [Option.exists_mem_map]
      simp only [oldMarker, decide_eq_true_eq, Option.mem_def, exists_eq_right']
    rw [exists_inputSource_iff, ← target_cursor_eq word p.view hword row]
    change cursor' = j ↔ decide (v'.inputPos.val = j.val) = true
    rw [decide_eq_true_eq, Fin.ext_iff]
    rfl
  have newWork (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) :
      ((c.cellSource t j tag).map id (fun i => (coreFields old).workBit t i tag)).elim id a =
        coreVal (n := word.length) turn' (snapshot r v') (.work t j tag) := by
    change ((cellSource row t j tag).map id (fun i => old (.work t i tag))).elim id a =
      workBit (capture ((G3NativeRows.target p.view row).workTapes t) r j) tag
    rw [← cellSource_spec p.view row t j tag (hsize t), ← funext (fun i => oldWork t i tag)]
    cases cellSource row t j tag <;> rfl
  have hguard := sourceChecks_iff atm word p hword r row
  change (Cslib.Complexity.G3IndexedRow.clauses (coreFields old) (coreFields new)
    (headSlot r) c).eval a = true ↔ _
  rw [Cslib.Complexity.G3IndexedRow.eval_clauses]
  simp only [newHeader, newMarker, newWork, ← Bool.eq_iff_iff]
  simp only [coreFields, oldHeader, oldMarker, oldWork]
  constructor
  · rintro ⟨hh, wh, hi, wi, hw, ww⟩
    refine ⟨hguard.mp ⟨hh, hi, hw⟩, ?_⟩
    have hheader (i : Header State) := wh (headerNumbering i)
    simp only [Equiv.symm_apply_apply] at hheader
    intro b
    cases b with
    | turn => exact hheader (.inl ())
    | state q => exact hheader (.inr (.inl q))
    | output o => exact hheader (.inr (.inr o))
    | input j => exact wi j
    | work t j b => exact ww t j b
  · rintro ⟨hen, hnew⟩
    obtain ⟨hh, hi, hw⟩ := hguard.mpr hen
    exact ⟨hh, fun i => hnew _, hi, fun j => hnew _, hw, fun t j b => hnew _⟩

end Turing.MultiTapeATM.G3NativeCompiler

/-!
## Compact banks for successor witnesses

The old bank contributes only core bits. The new bank carries its core, row selectors,
and bounded clause-splitting witnesses. A rectangular clause/offset block gives each
possible witness a name without counting the splits preceding it.
-/

namespace Cslib.Complexity.G3BankLayout

open Cslib.Logic.PL

variable {core selectors count width : ℕ}

/-- Old and new configuration bits, row selectors, and unbounded split names, respectively. -/
public abbrev FormulaBit (core selectors : ℕ) :=
  ((Fin core ⊕ Fin core) ⊕ Fin selectors) ⊕ (ℕ × ℕ)

/-- The number of bits reserved in each bank, including its witness capacity. -/
public abbrev BankSize (core selectors count width : ℕ) :=
  core + (selectors + count * width)

/-- Number a bank's core bits, row selectors, and clause-splitting variables in that order. -/
@[expose] public def bankNumbering :
    (Fin core ⊕ Fin selectors ⊕ (Fin count × Fin width)) ≃
      Fin (BankSize core selectors count width) :=
  let aux := ((Equiv.refl (Fin selectors)).sumCongr finProdFinEquiv).trans finSumFinEquiv
  ((Equiv.refl (Fin core)).sumCongr aux).trans finSumFinEquiv

public theorem bankNumbering_core (i : Fin core) :
    (bankNumbering (selectors := selectors) (count := count) (width := width) (.inl i)).val =
      i.val := rfl

public theorem bankNumbering_selector (i : Fin selectors) :
    (bankNumbering (core := core) (count := count) (width := width) (.inr (.inl i))).val =
      core + i.val := rfl

public theorem bankNumbering_split (j : Fin count) (i : Fin width) :
    (bankNumbering (core := core) (selectors := selectors) (.inr (.inr (j, i)))).val =
      core + (selectors + (i.val + width * j.val)) := rfl

private def coreOf (bank : Fin (BankSize core selectors count width) → Bool) : Fin core → Bool :=
  fun i => bank (bankNumbering (selectors := selectors) (count := count) (width := width) (.inl i))

/-- Map in-range names to their reserved slots, using slot zero for any out-of-range split name. -/
@[expose] public def compactName (positive : 0 < BankSize core selectors count width) :
    FormulaBit core selectors →
      Fin (BankSize core selectors count width) ⊕ Fin (BankSize core selectors count width)
  | .inl (.inl (.inl i)) => .inl (bankNumbering (.inl i))
  | .inl (.inl (.inr i)) => .inr (bankNumbering (.inl i))
  | .inl (.inr i) => .inr (bankNumbering (.inr (.inl i)))
  | .inr (j, i) =>
    if h : j < count ∧ i < width then
      .inr (bankNumbering (.inr (.inr (⟨j, h.1⟩, ⟨i, h.2⟩))))
    else .inr ⟨0, positive⟩

private def witnessBank (s : FormulaBit core selectors → Bool) :
    Fin (BankSize core selectors count width) → Bool := fun i =>
  match bankNumbering.symm i with
  | .inl bit => s (.inl (.inl (.inr bit)))
  | .inr (.inl row) => s (.inl (.inr row))
  | .inr (.inr (j, l)) => s (.inr (j.val, l.val))

private theorem eval_compact_iff (positive : 0 < BankSize core selectors count width)
    (φ : CNF (FormulaBit core selectors))
    (support : ∀ v : ℕ × ℕ, Sum.inr v ∈ φ.vars → v.1 < count ∧ v.2 < width)
    (old : Fin (BankSize core selectors count width) → Bool) (next : Fin core → Bool) :
    (∃ new : Fin (BankSize core selectors count width) → Bool,
        coreOf (selectors := selectors) (count := count) (width := width) new = next ∧
        (φ.relabel (compactName positive)).eval (Sum.elim old new) = true) ↔
      ∃ s : FormulaBit core selectors → Bool,
        (∀ i, s (.inl (.inl (.inl i))) =
          coreOf (selectors := selectors) (count := count) (width := width) old i) ∧
        (∀ i, s (.inl (.inl (.inr i))) = next i) ∧ φ.eval s = true := by
  simp only [CNF.eval_relabel]
  constructor
  · rintro ⟨new, hn, h⟩
    exact ⟨_, fun _ => rfl, fun i => congrFun hn i, h⟩
  · rintro ⟨s, ho, hn, h⟩
    let new := witnessBank (count := count) (width := width) s
    refine ⟨new, funext fun i => ?_, ?_⟩
    · simpa only [coreOf, new, witnessBank, Equiv.symm_apply_apply] using hn i
    · refine (CNF.eval_congr ?_).trans h
      intro v hv
      rcases v with ((i | i) | i) | ⟨j, l⟩
      · exact (ho i).symm
      · simp only [Function.comp_apply, compactName, Sum.elim_inr, new, witnessBank,
          Equiv.symm_apply_apply]
      · simp only [Function.comp_apply, compactName, Sum.elim_inr, new, witnessBank,
          Equiv.symm_apply_apply]
      · have hb := support (j, l) hv
        simp only [Function.comp_apply, compactName, dite_eq_left hb, Sum.elim_inr, new,
          witnessBank,
          Equiv.symm_apply_apply]

end Cslib.Complexity.G3BankLayout

/-!
## Clauses for a shared transition selector

A selected transition entry dictates all of its cell copies and writes. A guarded
copy fits in width three. At a clamped input end, combine the two possible incoming
markers with an unguarded OR gate and then guard the copy from that fresh wire.
-/

namespace Cslib.Complexity.G3SuccessorClause

open Cslib.Logic.PL
open _root_.Turing (inputAt moveInputPos moveInputPosNat val_moveInputPos_eq_moveInputPosNat
  le_add_one_of_moveInputPosNat_eq)
open Turing.MultiTapeTM ComputableInLogSpace

variable {V : Type*}

private structure TransitionRow (V : Type*) where
  selector : V
  checks : CNF V

private def guardedChecks (row : TransitionRow V) : CNF V :=
  row.checks.map fun c => (row.selector, false) :: c

private theorem eval_guardedChecks (s : V → Bool) (row : TransitionRow V) :
    (guardedChecks row).eval s = true ↔ s row.selector = true → row.checks.eval s = true := by
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h hs c hc
    have hv := h _ (List.mem_map_of_mem hc)
    simpa [hs] using hv
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    by_cases hs : s row.selector = true
    · simpa [hs] using h hs d hd
    · simp [Bool.eq_false_iff.mpr hs]

private def selectorTable (rows : List (TransitionRow V)) : CNF V :=
  CNF.atLeastOne (rows.map TransitionRow.selector) ++ rows.flatMap guardedChecks

private theorem eval_selectorTable (s : V → Bool) (rows : List (TransitionRow V)) :
    (selectorTable rows).eval s = true ↔
      (∃ row ∈ rows, s row.selector = true) ∧
        ∀ row ∈ rows, s row.selector = true → row.checks.eval s = true := by
  rw [selectorTable, CNF.eval_append, Bool.and_eq_true, CNF.eval_atLeastOne,
    CNF.eval_flatMap_eq_true_iff]
  exact and_congr
    ⟨fun ⟨_, hs, ht⟩ => by
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hs
      exact ⟨row, hr, ht⟩,
      fun ⟨row, hr, ht⟩ => ⟨row.selector, List.mem_map_of_mem hr, ht⟩⟩
    (forall_congr' fun row => forall_congr' fun _ => eval_guardedChecks s row)

private theorem selectorTable_extend_iff (s : V → Bool) (rows : List (TransitionRow V)) :
    (∃ t : V ⊕ (ℕ × ℕ) → Bool, t ∘ Sum.inl = s ∧ (selectorTable rows).to3CNF.eval t = true) ↔
      (∃ row ∈ rows, s row.selector = true) ∧
        ∀ row ∈ rows, s row.selector = true → row.checks.eval s = true := by
  rw [← eval_selectorTable]
  constructor
  · rintro ⟨t, ht, he⟩
    rw [← ht]
    exact CNF.eval_comp_inl_of_eval_to3CNF he
  · intro hs
    exact ⟨(selectorTable rows).to3CNFAssignment s, rfl, CNF.eval_to3CNF_to3CNFAssignment hs⟩

private def indexedRow {n : ℕ} (checks : Fin n → CNF V) (i : Fin n) : TransitionRow (V ⊕ Fin n) :=
  ⟨.inr i, (checks i).relabel Sum.inl⟩

private theorem indexedRows_extend_iff {n : ℕ} (checks : Fin n → CNF V) (s : V → Bool) :
    (∃ t : (V ⊕ Fin n) ⊕ (ℕ × ℕ) → Bool, (fun v => t (.inl (.inl v))) = s ∧
      (selectorTable (List.ofFn (indexedRow checks))).to3CNF.eval t = true) ↔
      ∃ i, (checks i).eval s = true := by
  constructor
  · rintro ⟨t, hs, hcheck⟩
    let a := t ∘ Sum.inl
    obtain ⟨⟨row, hr, hsel⟩, hrows⟩ :=
      (selectorTable_extend_iff a _).mp ⟨t, rfl, hcheck⟩
    have hrow := hrows row hr hsel
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    change ((checks i).relabel Sum.inl).eval a = true at hrow
    rw [CNF.eval_relabel] at hrow
    change (checks i).eval (fun v => t (.inl (.inl v))) = true at hrow
    rw [hs] at hrow
    exact ⟨i, hrow⟩
  · rintro ⟨i, hi⟩
    let a : V ⊕ Fin n → Bool := Sum.elim s fun j => decide (j = i)
    have hrow : indexedRow checks i ∈ List.ofFn (indexedRow checks) :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    have hall : ∀ row ∈ List.ofFn (indexedRow checks),
        a row.selector = true → row.checks.eval a = true := by
      intro row hr hs
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      have he : j = i := of_decide_eq_true hs
      subst j
      change ((checks i).relabel Sum.inl).eval a = true
      rw [CNF.eval_relabel]
      exact hi
    obtain ⟨t, ht, htcheck⟩ := (selectorTable_extend_iff a _).mpr
      ⟨⟨indexedRow checks i, hrow, decide_eq_true rfl⟩, hall⟩
    exact ⟨t, funext fun v => congrFun ht (.inl v), htcheck⟩

public theorem inputAt_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ => inputAt p.1 p.2)
      (encProd encBits encUnary) (encSilentOption encBool) := by
  have hword := fst encBits encUnary
  have hpos := snd encBits encUnary
  have hread := computableInLogSpace_bitsGetElem?.comp'
    (hword.pair (hpos.unarySub (.const 1)).unaryToBinary)
  refine ((hpos.equal (.const 0)).ite (.const none) hread).congr_fun ?_
  rintro ⟨word, j⟩
  cases j <;> simp

public theorem moveInputPosNat_logSpace (d : SignType) :
    ComputableInLogSpace (fun p : List Bool × ℕ => moveInputPosNat p.1.length p.2 d)
      (encProd encBits encUnary) encUnary := by
  have hlength := (bitsLength.comp' (fst encBits encUnary)).unaryAdd (.const 1)
  have hpos := snd encBits encUnary
  cases d with
  | zero =>
    refine (hlength.unaryMin hpos).congr_fun fun ⟨word, j⟩ => ?_
    simp only [moveInputPosNat, SignType.coe_zero, add_zero]
    omega
  | neg_one =>
    refine (hlength.unaryMin (hpos.unarySub (.const 1))).congr_fun fun ⟨word, j⟩ => ?_
    simp only [moveInputPosNat, SignType.coe_neg_one]
    omega
  | one =>
    refine (hlength.unaryMin (hpos.unaryAdd (.const 1))).congr_fun fun ⟨word, j⟩ => ?_
    simp only [moveInputPosNat, SignType.coe_one]
    omega

private theorem splitAux_supported {A : Type*} (P : A → Prop) (fresh : ℕ → A)
    (j : ℕ) (carry : Literal A) (rest : Clause A) :
    P carry.1 → (∀ l ∈ rest, P l.1) →
      (∀ k, j ≤ k → k < j + rest.length + 1 → P (fresh k)) →
      ∀ c ∈ Clause.splitAux fresh j carry rest, ∀ l ∈ c, P l.1 := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest ih =>
    intro hcarry hrest hfresh emitted he l hl
    rcases List.mem_cons.mp he with rfl | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hcarry
      · exact hrest _ (List.mem_cons.mpr (Or.inl rfl))
      · exact hfresh j le_rfl (by omega)
    · refine ih (hfresh j le_rfl (by omega))
        (fun a ha => hrest a (List.mem_cons_of_mem _ ha)) (fun k hk hbound => ?_) emitted he l hl
      apply hfresh k (by omega)
      simp only [List.length_cons] at hbound ⊢
      omega
  | case2 j carry rest _ =>
    intro hcarry hrest _ emitted he l hl
    obtain rfl := List.mem_singleton.mp he
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hcarry
    · exact hrest l hl

private theorem split3_supported {A : Type*} (P : A → Prop) (fresh : ℕ → A) (raw : Clause A)
    (hraw : ∀ l ∈ raw, P l.1) (hfresh : ∀ k < raw.length, P (fresh k)) :
    ∀ c ∈ Clause.split3 fresh 0 raw, ∀ l ∈ c, P l.1 := by
  cases raw with
  | nil =>
    intro c hc l hl
    obtain rfl := List.mem_singleton.mp hc
    exact (List.not_mem_nil hl).elim
  | cons carry rest =>
    refine splitAux_supported P fresh 0 carry rest (hraw _ (List.mem_cons.mpr (Or.inl rfl)))
      (fun l hl => hraw l (List.mem_cons_of_mem _ hl)) fun k _ hk => ?_
    exact hfresh k (by simpa only [Nat.zero_add, List.length_cons] using hk)

private theorem split_variable_bounds (φ : CNF V) {width : ℕ}
    (hwidth : ∀ c ∈ φ, c.length ≤ width) {c : Clause (V ⊕ (ℕ × ℕ))}
    (hc : c ∈ φ.to3CNF) {q k : ℕ} {sign : Bool} (hl : (.inr (q, k), sign) ∈ c) :
    q < φ.length ∧ k < width := by
  obtain ⟨⟨raw, i⟩, hslot, hc⟩ := List.mem_flatMap.mp hc
  have hiRaw : φ[i]? = some raw := List.mem_zipIdx_iff_getElem?.mp hslot
  obtain ⟨hi, hraw⟩ := List.getElem?_eq_some_iff.mp hiRaw
  have hmem : raw ∈ φ := hraw ▸ List.getElem_mem hi
  let P : V ⊕ (ℕ × ℕ) → Prop := Sum.elim (fun _ => True) fun p => p.1 = i ∧ p.2 < width
  have hleft : ∀ l ∈ raw.relabel Sum.inl, P l.1 := by
    intro l hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    exact True.intro
  have hlength : (raw.relabel (Sum.inl : V → V ⊕ (ℕ × ℕ))).length ≤ width := by
    simpa only [Clause.relabel, List.length_map] using hwidth raw hmem
  have haux : ∀ j < (raw.relabel Sum.inl).length, P (.inr (i, j)) :=
    fun j hj => ⟨rfl, hj.trans_le hlength⟩
  have h := split3_supported P (fun j => .inr (i, j)) _ hleft haux c hc _ hl
  change q = i ∧ k < width at h
  exact ⟨h.1.symm ▸ hi, h.2⟩

end Cslib.Complexity.G3SuccessorClause

/-!
## A successor CNF with fixed clause addresses

The first clause activates a row selector. Read the other clauses as a rectangular
grid of guarded row checks. Width-three splitting reserves a rectangular block of
fresh names, and the new bank supplies all witness values.
-/

namespace Cslib.Complexity.G3SuccessorCompiler

open Cslib.Logic.PL
open G3BankLayout (BankSize compactName coreOf eval_compact_iff)
open G3IndexedRow (guardedGridClause)
open G3SuccessorClause (indexedRow indexedRows_extend_iff selectorTable guardedChecks
  split_variable_bounds)

variable {core rows stride : ℕ}

/-- An indexed table with a fixed number of clauses per row over the old and new cores. -/
public abbrev Table (core rows stride : ℕ) :=
  Fin rows → Fin stride → Clause (Fin core ⊕ Fin core)

/-- Number of clauses before splitting: one selector clause plus all guarded row slots. -/
public abbrev RawCount (rows stride : ℕ) := 1 + rows * stride

/-- Bound the width of the selector clause and of a width-four row clause plus its guard. -/
public abbrev RawWidth (rows : ℕ) := max rows 5

/-- Total bank length after reserving the core, selectors, and clause-splitting slots. -/
public abbrev BankLength (core rows stride : ℕ) :=
  BankSize core rows (RawCount rows stride) (RawWidth rows)

/-- The split allocation reserves slots even if the core and the table are empty. -/
public theorem bankLength_positive : 0 < BankLength core rows stride := by
  have hc : 0 < RawCount rows stride := Nat.add_pos_left Nat.one_pos _
  have hw : 0 < RawWidth rows := lt_of_lt_of_le (by decide : 0 < 5) (le_max_right _ _)
  exact Nat.add_pos_right _ (Nat.add_pos_right _ (Nat.mul_pos hc hw))

private def bankCore (bank : Fin (BankLength core rows stride) → Bool) : Fin core → Bool :=
  coreOf (selectors := rows) (count := RawCount rows stride) (width := RawWidth rows) bank

/-- Require at least one selected row and guard each row's checks by its selector. -/
@[expose] public def rawFormula (table : Table core rows stride) :
    CNF ((Fin core ⊕ Fin core) ⊕ Fin rows) :=
  CNF.atLeastOne (List.ofFn Sum.inr) ++
    List.ofFn (guardedGridClause Sum.inr (fun r s => (table r s).relabel Sum.inl))

private theorem rawFormula_eq_selectorTable (table : Table core rows stride) :
    rawFormula table = selectorTable (List.ofFn (indexedRow (fun r => List.ofFn (table r)))) := by
  rw [rawFormula, selectorTable, guardedGridClause, Cslib.BitString.ofFn_blocksEquiv_symm]
  congr 1
  · simp only [List.map_ofFn, Function.comp_def, indexedRow]
  · rw [List.flatMap_def, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext r
    simp only [Function.comp_apply, guardedChecks, indexedRow, CNF.relabel, List.map_ofFn]
    rfl

public theorem length_rawFormula (table : Table core rows stride) :
    (rawFormula table).length = RawCount rows stride := by
  simp only [rawFormula, CNF.atLeastOne, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, List.length_ofFn]

public theorem length_of_mem_rawFormula (table : Table core rows stride)
    (hwidth : ∀ r s, (table r s).length + 1 ≤ RawWidth rows)
    {c : Clause ((Fin core ⊕ Fin core) ⊕ Fin rows)}
    (hc : c ∈ rawFormula table) : c.length ≤ RawWidth rows := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain rfl := List.mem_singleton.mp hc
    rw [List.length_map, List.length_ofFn]
    exact le_max_left _ _
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    change ((table (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).relabel Sum.inl).length
      + 1 ≤ RawWidth rows
    rw [Clause.length_relabel]
    exact hwidth _ _

/-- Compile a checked successor table, allocating disjoint slots for selectors and split names.
The capacity bound includes the extra selector occurrence in each guarded check. -/
@[expose] public def nextFormula (table : Table core rows stride)
    (_width : ∀ r s, (table r s).length + 1 ≤ RawWidth rows) :
    CNF (Fin (BankLength core rows stride) ⊕ Fin (BankLength core rows stride)) :=
  (rawFormula table).to3CNF.relabel (compactName (count := RawCount rows stride)
    (width := RawWidth rows) bankLength_positive)

private theorem eval_nextFormula_iff (table : Table core rows stride)
    (hwidth : ∀ r s, (table r s).length + 1 ≤ RawWidth rows)
    (old : Fin (BankLength core rows stride) → Bool) (next : Fin core → Bool) :
    (∃ new : Fin (BankLength core rows stride) → Bool, bankCore new = next ∧
      (nextFormula table hwidth).eval (Sum.elim old new) = true) ↔
      ∃ r, CNF.eval (Sum.elim (bankCore old) next) (List.ofFn (table r)) = true := by
  have support : ∀ v : ℕ × ℕ, Sum.inr v ∈ (rawFormula table).to3CNF.vars →
      v.1 < RawCount rows stride ∧ v.2 < RawWidth rows := by
    rintro ⟨q, i⟩ hv
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
    rw [← length_rawFormula table]
    exact split_variable_bounds _ (fun _ => length_of_mem_rawFormula table hwidth) hc hb
  unfold bankCore nextFormula
  rw [eval_compact_iff _ _ support, rawFormula_eq_selectorTable]
  rw [← indexedRows_extend_iff (fun r => List.ofFn (table r))]
  refine exists_congr fun a => ?_
  constructor
  · rintro ⟨ho, hn, he⟩
    refine ⟨?_, he⟩
    funext v
    rcases v with v | v
    · exact ho v
    · exact hn v
  · rintro ⟨h, he⟩
    exact ⟨fun i => congrFun h (.inl i), fun i => congrFun h (.inr i), he⟩

end Cslib.Complexity.G3SuccessorCompiler

/-!
## Exact move correspondence for the native game

A legal new bank represents some successor view. Each successor view, in turn,
has a legal written bank. The old bank may carry arbitrary witness bits.
-/

namespace Turing.MultiTapeATM.G3NativeGame

open Cslib.Complexity
open Cslib.Logic.PL
open G3PacedViews (Position WinsWithin nextViews start winsWithin_succ_move_iff)
open G3NativeCompiler (HeaderSize compileRow coreFields eval_compiledRow headSlot)
open G3TapeWindow (CoreBit coreVal snapshot)
open G3SuccessorCompiler (BankLength RawCount RawWidth Table bankCore bankLength_positive
  eval_nextFormula_iff nextFormula)
open G3BankLayout (bankNumbering coreOf)
open G3IndexedRow (Stride clauseAt clauses length_of_mem_clauses_le slotNumbering)
open G3WriteBlock (bankWinsWithin initialPosition initialPosition_mem_iff relationWinsWithin)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (word : List Bool) (r : ℕ)

/-- The number of bits for a configuration's turn, header fields, marker, and work windows. -/
public abbrev CoreLength (k r n : ℕ) (State : Type) [Fintype State] :=
  1 + (Fintype.card (Option State) +
    (Fintype.card OutputSummary + ((n + 2) + k * ((2 * r + 1) * 2))))

/-- The number of clause slots per machine row at these input and window sizes. -/
public abbrev ChecksPerRow (k r n : ℕ) (State : Type) [Fintype State] :=
  Stride (HeaderSize State) (n + 2) k (2 * r + 1)

/-- The number of native and dummy rows for the machine. -/
public noncomputable abbrev RowCount := (G3NativeRows.rows atm).length

/-- The common size of the two banks for the machine, input, and window radius. -/
public noncomputable abbrev Budget :=
  BankLength (CoreLength k r word.length State) (RowCount atm) (ChecksPerRow k r word.length State)

/-- The machine's transition table with numbered core bits and one clause per row slot. -/
@[expose] public noncomputable def table :
    Table (CoreLength k r word.length State) (RowCount atm) (ChecksPerRow k r word.length State) :=
  let number := CoreBit.numbering k r word.length State
  fun i j => clauseAt (coreFields (Sum.inl ∘ number)) (coreFields (Sum.inr ∘ number))
    (headSlot r) (compileRow atm word r ((G3NativeRows.rows atm)[i.val])) (slotNumbering.symm j)

public theorem table_width (i : Fin (RowCount atm))
    (j : Fin (ChecksPerRow k r word.length State)) :
    (table atm word r i j).length + 1 ≤ RawWidth (RowCount atm) := by
  have h : (table atm word r i j).length ≤ 4 := by
    apply length_of_mem_clauses_le
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  exact (Nat.succ_le_succ h).trans (le_max_right _ _)

/-- The successor CNF after splitting its clauses and allocating the witnesses in the new bank. -/
@[expose] public noncomputable def next : CNF (Fin (Budget atm word r) ⊕ Fin (Budget atm word r)) :=
  nextFormula (table atm word r) (table_width atm word r)

public theorem next_width {c : Clause (Fin (Budget atm word r) ⊕ Fin (Budget atm word r))}
    (hc : c ∈ next atm word r) : c.length ≤ 3 := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  rw [Clause.length_relabel]
  exact CNF.length_le_three_of_mem_to3CNF hd

/-- The numbered bit encoding of a paced machine position's turn and bounded configuration. -/
@[expose] public noncomputable def core (p : Position k State) :
    Fin (CoreLength k r word.length State) → Bool :=
  coreVal p.secondToMove (snapshot r p.view) ∘ (CoreBit.numbering k r word.length State).symm

private theorem eval_table_row (p : Position k State) (hword : p.view.input = word)
    (hsize : ∀ t, (p.view.workTapes t).spaceUsed ≤ r + 1)
    (i : Fin (RowCount atm)) (bits : Fin (CoreLength k r word.length State) → Bool) :
    let row := (G3NativeRows.rows atm)[i.val]
    CNF.eval (Sum.elim (core word r p) bits) (List.ofFn (table atm word r i)) = true ↔
      G3NativeRows.enabled atm p row ∧ bits =
        core word r ⟨!(G3NativeRows.sourceTurn atm row), G3NativeRows.target p.view row⟩ := by
  let number := CoreBit.numbering k r word.length State
  let row := (G3NativeRows.rows atm)[i.val]
  have h := eval_compiledRow atm word p hword r row hsize (Sum.inl ∘ number) (Sum.inr ∘ number)
    (Sum.elim (core word r p) bits) (fun b => by
      simp only [Function.comp_apply, Sum.elim_inl, core, number, Equiv.symm_apply_apply])
  change _ ↔ G3NativeRows.enabled atm p row ∧ _
  rw [show (List.ofFn (table atm word r i) : CNF _) =
    clauses (coreFields (Sum.inl ∘ number)) (coreFields (Sum.inr ∘ number)) (headSlot r)
      (compileRow atm word r row) from rfl, h]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro hb
    funext j
    simpa only [number, Function.comp_apply, Sum.elim_inr, Equiv.apply_symm_apply, core] using
      hb (number.symm j)
  · intro hb b
    simpa only [number, Function.comp_apply, Sum.elim_inr, core, Equiv.symm_apply_apply] using
      congrFun hb (number b)

private noncomputable def project (bank : Fin (Budget atm word r) → Bool) :
    Fin (CoreLength k r word.length State) → Bool :=
  bankCore (rows := RowCount atm) (stride := ChecksPerRow k r word.length State) bank

private theorem successor_banks (p : Position k State) (hword : p.view.input = word)
    (hsize : ∀ t, (p.view.workTapes t).spaceUsed ≤ r + 1)
    (old : Fin (Budget atm word r) → Bool) (hold : project atm word r old = core word r p)
    (bits : Fin (CoreLength k r word.length State) → Bool) :
    (∃ new : Fin (Budget atm word r) → Bool, project atm word r new = bits ∧
      (next atm word r).eval (Sum.elim old new) = true) ↔
      ∃ w ∈ nextViews atm p, bits = core word r (p.after w) := by
  unfold next project
  rw [eval_nextFormula_iff _ (table_width atm word r)]
  change (∃ i, CNF.eval (Sum.elim (project atm word r old) bits)
    (List.ofFn (table atm word r i)) = true) ↔ _
  simp only [hold, eval_table_row atm word r p hword hsize]
  constructor
  · rintro ⟨i, he, hb⟩
    let row := (G3NativeRows.rows atm)[i.val]
    have hm : row ∈ G3NativeRows.rows atm := List.getElem_mem i.isLt
    have hw := (G3NativeRows.mem_nextViews_iff_exists_row atm).mpr ⟨row, hm, he, rfl⟩
    refine ⟨G3NativeRows.target p.view row, hw, ?_⟩
    simpa only [G3PacedViews.Position.after, G3NativeRows.enabled_sourceTurn atm he] using hb
  · rintro ⟨w, hw, hb⟩
    obtain ⟨row, hm, he, rfl⟩ := (G3NativeRows.mem_nextViews_iff_exists_row atm).mp hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i, hi⟩, he, by simpa only [G3PacedViews.Position.after,
      G3NativeRows.enabled_sourceTurn atm he] using hb⟩

private abbrev Reachable (p : Position k State) :=
  Relation.ReflTransGen atm.toPTM.toNTM.ViewStep (atm.toPTM.toNTM.initView word) p.view

private theorem bank_stages_iff (s : ℕ) (hspace : atm.toPTM.toNTM.RunsInSpace word s)
    (n : ℕ) (p : Position k State) (hp : Reachable atm word p)
    (old : Fin (Budget atm word (4 * s)) → Bool)
    (hold : project atm word (4 * s) old = core word (4 * s) p) :
    bankWinsWithin (next atm word (4 * s)) n p.secondToMove old ↔ WinsWithin atm n p := by
  let step := next atm word (4 * s)
  let represents := fun (bank : Fin (Budget atm word (4 * s)) → Bool) (p : Position k State) =>
    project atm word (4 * s) bank = core word (4 * s) p
  have pairs {p : Position k State} {old} (hp : Reachable atm word p)
      (hold : represents old p) (bits : Fin (CoreLength k (4 * s) word.length State) → Bool) :
      (∃ new, project atm word (4 * s) new = bits ∧ step.eval (Sum.elim old new) = true) ↔
        ∃ w ∈ nextViews atm p, bits = core word (4 * s) (p.after w) := by
    obtain ⟨_, hrep⟩ := MultiTapeNTM.exists_computationPath_of_viewStep hp
    exact successor_banks atm word (4 * s) p hrep.input
      (MultiTapeNTM.spaceUsed_workTapes_le hspace hp) old hold bits
  have sound {p : Position k State} {old new} (hp : Reachable atm word p)
      (hold : represents old p) (he : step.eval (Sum.elim old new) = true) :
      ∃ w ∈ nextViews atm p, represents new (p.after w) :=
    (pairs hp hold _).mp ⟨new, rfl, he⟩
  have complete {p : Position k State} {old} (hp : Reachable atm word p)
      (hold : represents old p) (w : FiniteCfg k Bool State) (hw : w ∈ nextViews atm p) :
      ∃ new, represents new (p.after w) ∧ step.eval (Sum.elim old new) = true :=
    (pairs hp hold _).mpr ⟨w, hw, rfl⟩
  change bankWinsWithin step n p.secondToMove old ↔ _
  change represents old p at hold
  induction n generalizing p old with
  | zero =>
    change bankWinsWithin step 0 p.secondToMove old ↔
      p.secondToMove = true ∧ nextViews atm p = []
    cases p.secondToMove
    · simp [relationWinsWithin]
    · simp only [relationWinsWithin, ite_true, eq_self, true_and, List.eq_nil_iff_forall_not_mem]
      refine ⟨fun h w hw => ?_, fun h new he => ?_⟩
      · obtain ⟨new, _, he⟩ := complete hp hold w hw
        exact h new he
      · obtain ⟨w, hw, _⟩ := sound hp hold he
        exact h w hw
  | succ n ih =>
    rw [winsWithin_succ_move_iff]
    generalize ht : p.secondToMove = second
    have stage {w new} (hw : w ∈ nextViews atm p) (hrep : represents new (p.after w)) :
        bankWinsWithin step n (!second) new ↔ WinsWithin atm n (p.after w) := by
      have hnext : Reachable atm word (p.after w) :=
        G3NativeRows.reachable_of_mem_nextViews atm hp hw
      simpa only [G3PacedViews.Position.after, ht] using ih _ hnext _ hrep
    cases second
    · simp only [relationWinsWithin, Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨new, he, hwin⟩
        obtain ⟨w, hw, hrep⟩ := sound hp hold he
        exact ⟨w, hw, (stage hw hrep).mp hwin⟩
      · rintro ⟨w, hw, hwin⟩
        obtain ⟨new, hrep, he⟩ := complete hp hold w hw
        exact ⟨new, he, (stage hw hrep).mpr hwin⟩
    · simp only [relationWinsWithin, ite_true]
      constructor
      · intro h w hw
        obtain ⟨new, hrep, he⟩ := complete hp hold w hw
        exact (stage hw hrep).mp (h new he)
      · intro h new he
        obtain ⟨w, hw, hrep⟩ := sound hp hold he
        exact (stage hw hrep).mpr (h w hw)

/-- The starting machine core, with all row selectors and split variables set to `false`. -/
@[expose] public noncomputable def initialBank (i : Fin (Budget atm word r)) : Bool :=
  let number := bankNumbering (core := CoreLength k r word.length State) (selectors := RowCount atm)
    (count := RawCount (RowCount atm) (ChecksPerRow k r word.length State))
    (width := RawWidth (RowCount atm))
  match number.symm i with
  | .inl j => core word r (start atm word) j
  | .inr _ => false

private theorem project_initialBank : project atm word r (initialBank atm word r) =
    core word r (start atm word) := by
  funext i
  simp only [project, bankCore, coreOf, initialBank, Equiv.symm_apply_apply]

/-- Start the write-block game from a bank whose size is known to be positive. -/
@[expose] public noncomputable def initialPositionOfPositive {n : ℕ} (h : 0 < n)
    (step : CNF (Fin n ⊕ Fin n)) (bank : Fin n → Bool) : G3Instance :=
  match n with
  | 0 => (Nat.not_lt_zero _ h).elim
  | _ + 1 => initialPosition step bank

private theorem initialPositionOfPositive_mem_iff {n : ℕ} (h : 0 < n)
    (step : CNF (Fin n ⊕ Fin n)) (bank : Fin n → Bool)
    (hwidth : ∀ c ∈ step, c.length ≤ 8) :
    initialPositionOfPositive h step bank ∈ G3 ↔ ∃ k, bankWinsWithin step k false bank := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n => exact initialPosition_mem_iff step bank hwidth

/-- Build the initial G₃ instance for the machine and input using work windows of radius `4 * s`. -/
@[expose] public noncomputable def instanceFromView (s : ℕ) : G3Instance :=
  initialPositionOfPositive bankLength_positive (next atm word (4 * s))
    (initialBank atm word (4 * s))

public theorem instanceFromView_mem_iff (s : ℕ) (hspace : atm.toPTM.toNTM.RunsInSpace word s) :
    instanceFromView atm word s ∈ G3 ↔ atm.Accepts word := by
  rw [instanceFromView,
    initialPositionOfPositive_mem_iff _ _ _
      (fun _ hc => (next_width atm word (4 * s) hc).trans (by decide)),
    G3PacedViews.accepts_iff_exists_winsWithin]
  exact exists_congr fun n => bank_stages_iff atm word s hspace n (start atm word) .refl
    (initialBank atm word (4 * s)) (project_initialBank atm word (4 * s))

end Turing.MultiTapeATM.G3NativeGame
