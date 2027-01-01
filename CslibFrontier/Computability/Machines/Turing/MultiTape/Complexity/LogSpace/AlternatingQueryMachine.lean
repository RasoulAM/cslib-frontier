/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine

/-!
# Alternating query machines

An alternating query machine is a nondeterministic query machine
(`Turing.NondeterministicQueryMachine`) whose states also name the player of the binary choice made
at them: the existential player or the universal player. As there, the abstract state is data to be
kept on work tapes rather than native finite control, the input is read by position, with `none`
past its end, and halted states self-loop.

Acceptance (`Turing.AlternatingQueryMachine.AcceptsFrom`) is the least fixed point of the usual
labelling [Chandra, Kozen and Stockmeyer, Section 2][ChandraKozenStockmeyer1981]: a halted
accepting state accepts, a live existential state accepts when some choice leads to an accepting
state, and a live universal state when every choice does. As for
`Turing.MultiTapeATM.Accepts` and `Turing.MultiTapeATM.WordGame.Wins`, an infinite play never
helps a state accept. When no state is universal, this is the existential acceptance of the
underlying nondeterministic query machine
(`Turing.AlternatingQueryMachine.accepts_iff_of_universal_eq_false`).

This model is the abstract side of the inclusion `DTIME(2 ^ O(s)) ⊆ ASPACE(s)` of
[Chandra, Kozen and Stockmeyer, Theorem 3.4][ChandraKozenStockmeyer1981]: the circuit-value game on
the tableau of a machine is an alternating query machine with states of `O(log n + log T)` bits
(`Cslib.Circuits.Boolean.Tableau.ValueGame.localMachine`). An alternating query machine is compiled
into an alternating Turing machine that keeps the state on its work tapes by
`Turing.AlternatingQueryMachine.exists_decidesInSpace`.

## Main definitions

* `Turing.AlternatingQueryMachine`: the binary-choice alternating query model.
* `Turing.AlternatingQueryMachine.AcceptsFrom`: the states from which the machine accepts.
* `Turing.AlternatingQueryMachine.Accepts`: acceptance from the initial state.
* `Turing.AlternatingQueryMachine.restrict`: a proof-only restriction on the selected states.

## Main results

* `Turing.AlternatingQueryMachine.acceptsFrom_iff`: the labelling equation at one state.
* `Turing.AlternatingQueryMachine.acceptsFrom_restrict_iff`: the labelling equation with a
  state predicate, keeping both original children of every universal node.
* `Turing.AlternatingQueryMachine.AcceptsFrom.restrict_of_replay`: restrict an accepting proof
  from a state whose replays satisfy the predicate.
* `Turing.AlternatingQueryMachine.AcceptsFrom.exists_restrict`: bound the size of the states
  selected by an accepting proof.
* `Turing.AlternatingQueryMachine.accepts_iff_of_universal_eq_false`: with no universal state,
  acceptance is existential acceptance of the underlying nondeterministic query machine.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

@[expose] public section

namespace Turing

/-- **An alternating query machine**: a nondeterministic query machine whose states also name the
player of the binary choice made at them, the universal player when `universal s = true` and the
existential player otherwise. -/
structure AlternatingQueryMachine (σ : Type*) extends NondeterministicQueryMachine σ where
  /-- Whether the choice at a state is made by the universal player. -/
  universal : σ → Bool

namespace AlternatingQueryMachine

variable {σ : Type*} (M : AlternatingQueryMachine σ) (input : List Bool)

/-- **The states from which the machine accepts**, as a least fixed point: a halted accepting
state; a live existential state some choice of which leads to an accepting state; and a live
universal state every choice of which does. -/
inductive AcceptsFrom : σ → Prop
  | halt {s : σ} : M.halted s = true → M.accept s = true → AcceptsFrom s
  | existsChoice {s : σ} (b : Bool) : M.halted s = false → M.universal s = false →
      AcceptsFrom (M.step input s b) → AcceptsFrom s
  | forallChoice {s : σ} : M.halted s = false → M.universal s = true →
      (∀ b, AcceptsFrom (M.step input s b)) → AcceptsFrom s

/-- The machine accepts the input when it accepts from its initial state. -/
def Accepts : Prop := M.AcceptsFrom input M.init

/-- **The labelling equation**: a halted state accepts when it is accepting; a live state accepts
when some choice (existential state) or every choice (universal state) leads to an accepting
state. -/
theorem acceptsFrom_iff {s : σ} : M.AcceptsFrom input s ↔
    if M.halted s then M.accept s = true
    else if M.universal s then ∀ b, M.AcceptsFrom input (M.step input s b)
    else ∃ b, M.AcceptsFrom input (M.step input s b) := by
  constructor
  · rintro (⟨hh, ha⟩ | ⟨b, hh, hu, h⟩ | ⟨hh, hu, h⟩)
    · simp [hh, ha]
    · simp only [hh, hu, Bool.false_eq_true, ↓reduceIte]
      exact ⟨b, h⟩
    · simp [hh, hu, h]
  · cases hh : M.halted s
    · cases hu : M.universal s <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact fun ⟨b, hb⟩ => .existsChoice b hh hu hb
      · exact .forallChoice hh hu
    · simp only [↓reduceIte]
      exact .halt hh

/-! ### Restricting the states of an accepting proof -/

/-- Reject immediately at states outside `p`. At states in `p`, keep the original moves and
players: a move to a state outside `p` is not deleted. This construction is for reasoning about
accepting proofs and supplies no resource bound for testing `p`. -/
def restrict (p : σ → Prop) [DecidablePred p] : AlternatingQueryMachine σ :=
  { M with
    halted := fun s => if p s then M.halted s else true
    accept := fun s => if p s then M.accept s else false }

/-- A step from an allowed state is unchanged, even if its destination is forbidden. -/
theorem step_restrict_of_allowed {p : σ → Prop} [DecidablePred p] {s : σ}
    (hs : p s) (b : Bool) :
    (M.restrict p).step input s b = M.step input s b := by
  simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
    restrict, hs, ↓reduceIte]

/-- An accepting node of the restriction satisfies `p`. It then either halts and accepts in the
original machine, has one restricted accepting child at an existential node, or has a restricted
accepting child at every original move of a universal node. -/
theorem acceptsFrom_restrict_iff (p : σ → Prop) [DecidablePred p] {s : σ} :
    (M.restrict p).AcceptsFrom input s ↔ p s ∧
      (if M.halted s then M.accept s = true
       else if M.universal s then ∀ b, (M.restrict p).AcceptsFrom input (M.step input s b)
       else ∃ b, (M.restrict p).AcceptsFrom input (M.step input s b)) := by
  rw [acceptsFrom_iff]
  by_cases hs : p s
  · have hh : (M.restrict p).halted s = M.halted s := by simp only [restrict, hs, ↓reduceIte]
    have ha : (M.restrict p).accept s = M.accept s := by simp only [restrict, hs, ↓reduceIte]
    have hu : (M.restrict p).universal s = M.universal s := rfl
    simp only [hh, ha, hu, M.step_restrict_of_allowed input hs, hs, true_and]
  · simp [restrict, hs]

variable {M input} in
/-- An original accepting proof from `s` gives a restricted one if every replay from `s`
stays in `p`. This can be used after committing to particular existential choices, without
requiring the other branches from the initial state to stay in `p`. -/
theorem AcceptsFrom.restrict_of_replay {s : σ} (h : M.AcceptsFrom input s)
    {p : σ → Prop} [DecidablePred p] (hp : ∀ choices, p (M.replay input choices s)) :
    (M.restrict p).AcceptsFrom input s := by
  revert hp
  induction h with
  | halt hh ha =>
    intro hp
    refine (M.acceptsFrom_restrict_iff input p).mpr ⟨hp [], ?_⟩
    simpa only [hh, ↓reduceIte] using ha
  | existsChoice b hh hu _ ih =>
    intro hp
    refine (M.acceptsFrom_restrict_iff input p).mpr ⟨hp [], ?_⟩
    simp only [hh, hu, Bool.false_eq_true, ↓reduceIte]
    exact ⟨b, ih fun choices => hp (b :: choices)⟩
  | forallChoice hh hu _ ih =>
    intro hp
    refine (M.acceptsFrom_restrict_iff input p).mpr ⟨hp [], ?_⟩
    simp only [hh, hu, Bool.false_eq_true, ↓reduceIte]
    exact fun b => ih b fun choices => hp (b :: choices)

variable {M input} in
/-- Any finite accepting proof has a bound for the sizes of its selected states. The bound need
not cover states in other branches of the machine. -/
theorem AcceptsFrom.exists_restrict {s : σ} (h : M.AcceptsFrom input s) (size : σ → ℕ) :
    ∃ B, (M.restrict fun s => size s ≤ B).AcceptsFrom input s := by
  suffices ∃ B, ∀ C ≥ B, (M.restrict fun s => size s ≤ C).AcceptsFrom input s by
    obtain ⟨B, hB⟩ := this
    exact ⟨B, hB B le_rfl⟩
  induction h with
  | @halt s hh ha =>
    refine ⟨size s, fun C hC => (M.acceptsFrom_restrict_iff input _).mpr ⟨hC, ?_⟩⟩
    simpa only [hh, ↓reduceIte] using ha
  | @existsChoice s b hh hu _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max (size s) B, fun C hC =>
      (M.acceptsFrom_restrict_iff input _).mpr ⟨(le_max_left _ _).trans hC, ?_⟩⟩
    simp only [hh, hu, Bool.false_eq_true, ↓reduceIte]
    exact ⟨b, hB C ((le_max_right _ _).trans hC)⟩
  | @forallChoice s hh hu _ ih =>
    choose B hB using ih
    refine ⟨max (size s) (max (B false) (B true)), fun C hC =>
      (M.acceptsFrom_restrict_iff input _).mpr ⟨(le_max_left _ _).trans hC, ?_⟩⟩
    simp only [hh, hu, ↓reduceIte]
    intro b
    have hb : B b ≤ max (B false) (B true) := b.rec (le_max_left _ _) (le_max_right _ _)
    exact hB b C (hb.trans ((le_max_right _ _).trans hC))

/-- **With no universal state, alternating acceptance is nondeterministic acceptance**: if every
state is existential, the machine accepts exactly when some finite sequence of choices reaches a
halted accepting state (`Turing.NondeterministicQueryMachine.Accepts`). -/
theorem accepts_iff_of_universal_eq_false (h : ∀ s, M.universal s = false) :
    M.Accepts input ↔ M.toNondeterministicQueryMachine.Accepts input := by
  have hto : ∀ s, M.AcceptsFrom input s → ∃ choices : List Bool,
      M.halted (M.replay input choices s) = true ∧ M.accept (M.replay input choices s) = true := by
    intro s hs
    induction hs with
    | halt hh ha => exact ⟨[], hh, ha⟩
    | existsChoice b _ _ _ ih =>
      obtain ⟨choices, hc⟩ := ih
      exact ⟨b :: choices, hc⟩
    | @forallChoice s _ hu _ _ => exact absurd hu (by simp [h s])
  have hof : ∀ (choices : List Bool) (s : σ), M.halted (M.replay input choices s) = true →
      M.accept (M.replay input choices s) = true → M.AcceptsFrom input s := by
    intro choices
    induction choices with
    | nil => exact fun s hh ha => .halt hh ha
    | cons b choices ih =>
      intro s hh ha
      cases hs : M.halted s
      · exact .existsChoice b hs (h s) (ih _ hh ha)
      · rw [M.replay_of_halted input hs] at hh ha
        exact .halt hh ha
  exact ⟨fun hs => hto _ hs, fun ⟨choices, hh, ha⟩ => hof choices _ hh ha⟩

end AlternatingQueryMachine

end Turing
