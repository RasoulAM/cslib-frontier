/-
Copyright (c) 2026 Sparsa Roychowdhury. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sparsa Roychowdhury
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.NNReal.Basic
import CslibFrontier.Foundations.Semantics.LTS.TransitionSpec

/-! # Timed automata

A timed safety automaton consists of a set of control locations, a finite set of real-valued
clocks, arbitrary continuously-checked location invariants, initial locations, and discrete edges
carrying an action label, a guard, and a finite set of clocks to reset. Guards and invariants are
positive conjunctions of diagonal-free comparisons (`<`, `≤`, `=`, `≥`, `>`) against
natural-number constants (no negation or rational constants). This follows the timed safety
automaton formulation of [Alur1999] (Section 2), and setting every location invariant to
`ClockConstraint.tt` recovers the finite-run invariant-free transition semantics of [AlurDill1994]
(Section 3.2), without Büchi acceptance or non-Zeno progress conditions.

Clock valuations map each clock to a nonnegative real (`NNReal`). The concrete operational
semantics is given as a `Cslib.LTS` (`TimedAutomaton.toLTS`) whose transitions are either
continuous time delays `StepLabel.delay d` (requiring the current location's invariant to hold at
every intermediate instant `d' ≤ d`) or discrete edge transitions `StepLabel.action a` (checking
the source invariant, edge guard, clock resets, and destination invariant). Abstracting delay
durations yields the time-abstract transition system `TimedAutomaton.toAbstractLTS`.

## Main definitions

- `Valuation`: nonnegative real clock valuations (`Clock → NNReal`), with `Valuation.zero`,
  `Valuation.delay`, and `Valuation.reset`.
- `ClockOp`, `ClockConstraint`, `ClockConstraint.sat`: diagonal-free clock constraints against
  natural-number constants and their satisfaction predicate.
- `ClockConstraint.BoundedBy`, `ClockConstraint.maxBound`: clock ceiling bounds.
- `TimedAutomaton`, `TimedAutomaton.Edge`, `TimedAutomaton.Config`: timed safety automata,
  edges, and configurations.
- `TimedAutomaton.toLTS`, `TimedAutomaton.toAbstractLTS`: concrete and time-abstract `Cslib.LTS`
  operational semantics.
- `TimedAutomaton.ReachableConfig`, `TimedAutomaton.ReachableLoc`: configuration and location
  reachability from valid initial configurations.

## Main results

- `TimedAutomaton.toLTS_delay_trans`: consecutive delay transitions compose additively.
- `TimedAutomaton.reachableLoc_iff_abstract`: location reachability coincides in the concrete and
  time-abstract transition systems.
- `TimedAutomaton.reachableConfig_inv`: every reachable configuration satisfies its location
  invariant.

## References

* [R. Alur and D. L. Dill, *A theory of timed automata*][AlurDill1994]
* [R. Alur, *Timed Automata*][Alur1999]
-/

public section

namespace Cslib.Automata

/-- A clock valuation assigns a nonnegative real value to each clock. -/
abbrev Valuation (Clock : Type*) := Clock → NNReal

namespace Valuation

variable {Clock : Type*}

/-- The all-zero clock valuation. -/
@[expose] def zero : Valuation Clock := fun _ => 0

/-- Advance every clock in `v` by a nonnegative delay `d`. -/
@[expose] def delay (v : Valuation Clock) (d : NNReal) : Valuation Clock :=
  fun c => v c + d

/-- Reset every clock in `resets` to `0`, leaving all other clocks unchanged. -/
@[expose] def reset [DecidableEq Clock] (v : Valuation Clock) (resets : Finset Clock) :
    Valuation Clock :=
  fun c => if c ∈ resets then 0 else v c

@[simp]
theorem zero_apply (c : Clock) : (zero : Valuation Clock) c = 0 := rfl

@[simp]
theorem delay_apply (v : Valuation Clock) (d : NNReal) (c : Clock) :
    v.delay d c = v c + d := rfl

@[simp]
theorem delay_zero (v : Valuation Clock) : v.delay 0 = v := by
  funext c
  simp

@[simp]
theorem delay_add (v : Valuation Clock) (d₁ d₂ : NNReal) :
    (v.delay d₁).delay d₂ = v.delay (d₁ + d₂) := by
  funext c
  simp [add_assoc]

@[simp]
theorem reset_apply [DecidableEq Clock] (v : Valuation Clock) (resets : Finset Clock) (c : Clock) :
    v.reset resets c = if c ∈ resets then 0 else v c := rfl

@[simp]
theorem reset_empty [DecidableEq Clock] (v : Valuation Clock) : v.reset ∅ = v := by
  funext c
  simp

end Valuation

/-- Comparison operators for diagonal-free clock constraints. -/
inductive ClockOp where
  /-- Strict less-than (`x < k`). -/
  | lt
  /-- Less-than-or-equal (`x ≤ k`). -/
  | le
  /-- Equality (`x = k`). -/
  | eq
  /-- Greater-than-or-equal (`x ≥ k`). -/
  | ge
  /-- Strict greater-than (`x > k`). -/
  | gt
  deriving DecidableEq, Repr

namespace ClockOp

/-- Evaluate a comparison operator between a clock value `x` and a natural-number constant `k`. -/
@[expose] def eval : ClockOp → NNReal → ℕ → Prop
  | .lt, x, k => x < (k : NNReal)
  | .le, x, k => x ≤ (k : NNReal)
  | .eq, x, k => x = (k : NNReal)
  | .ge, x, k => (k : NNReal) ≤ x
  | .gt, x, k => (k : NNReal) < x

end ClockOp

/-- Positive diagonal-free clock constraints built as conjunctions of atomic comparisons `c ⋈ k`
with `k : ℕ` (Sections 3.2–3.3 of [AlurDill1994] and Section 2 of [Alur1999], without negation or
rational constants). -/
inductive ClockConstraint (Clock : Type*) where
  /-- The trivially true constraint. -/
  | tt
  /-- An atomic comparison between a clock and a natural-number constant. -/
  | atom (clock : Clock) (op : ClockOp) (bound : ℕ)
  /-- Conjunction of two clock constraints. -/
  | and (φ ψ : ClockConstraint Clock)
  deriving DecidableEq, Repr

namespace ClockConstraint

variable {Clock : Type*}

/-- Satisfaction of a clock constraint by a clock valuation `v`. -/
@[expose] def sat (v : Valuation Clock) : ClockConstraint Clock → Prop
  | .tt => True
  | .atom c op k => op.eval (v c) k
  | .and φ ψ => φ.sat v ∧ ψ.sat v

@[simp]
theorem sat_tt (v : Valuation Clock) : (ClockConstraint.tt : ClockConstraint Clock).sat v := trivial

@[simp]
theorem sat_atom (v : Valuation Clock) (c : Clock) (op : ClockOp) (k : ℕ) :
    (ClockConstraint.atom c op k).sat v ↔ op.eval (v c) k := Iff.rfl

@[simp]
theorem sat_and (v : Valuation Clock) (φ ψ : ClockConstraint Clock) :
    (ClockConstraint.and φ ψ).sat v ↔ φ.sat v ∧ ψ.sat v := Iff.rfl

/-- A constraint `φ` is bounded by clock ceilings `M` if every atomic comparison on clock `c`
uses a constant at most `M c`. -/
@[expose] def BoundedBy (M : Clock → ℕ) : ClockConstraint Clock → Prop
  | .tt => True
  | .atom c _ k => k ≤ M c
  | .and φ ψ => φ.BoundedBy M ∧ ψ.BoundedBy M

theorem BoundedBy.mono {M₁ M₂ : Clock → ℕ} {φ : ClockConstraint Clock}
    (h : φ.BoundedBy M₁) (hle : ∀ c, M₁ c ≤ M₂ c) : φ.BoundedBy M₂ := by
  induction φ with
  | tt => trivial
  | atom c op k => exact le_trans h (hle c)
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩

/-- The largest constant compared against clock `c` inside a constraint `φ` (`0` if `c` does not
occur in `φ`). -/
@[expose] def maxBound [DecidableEq Clock] : ClockConstraint Clock → Clock → ℕ
  | .tt, _ => 0
  | .atom c' _ k, c => if c' = c then k else 0
  | .and φ ψ, c => max (φ.maxBound c) (ψ.maxBound c)

theorem boundedBy_maxBound [DecidableEq Clock] (φ : ClockConstraint Clock) :
    φ.BoundedBy φ.maxBound := by
  induction φ with
  | tt => trivial
  | atom c op k => simp [BoundedBy, maxBound]
  | and φ ψ ihφ ihψ =>
    exact ⟨ihφ.mono (fun _ => le_max_left _ _), ihψ.mono (fun _ => le_max_right _ _)⟩

end ClockConstraint

/-- A discrete edge of a timed automaton. -/
structure TimedAutomaton.Edge (Loc Act Clock : Type*) where
  /-- Source control location. -/
  src : Loc
  /-- Action label. -/
  act : Act
  /-- Clock guard that must hold before taking the edge. -/
  guard : ClockConstraint Clock
  /-- Set of clocks reset to `0` upon taking the edge. -/
  resets : Finset Clock
  /-- Destination control location. -/
  dst : Loc

/-- A timed safety automaton with locations `Loc`, action labels `Act`, and clocks `Clock`,
following [Alur1999] (Section 2). Setting `inv _ := .tt` recovers invariant-free timed automata
as in [AlurDill1994]. -/
structure TimedAutomaton (Loc Act Clock : Type*) where
  /-- Initial control locations. -/
  init : List Loc
  /-- Location invariants that must hold continuously while residing in a location. -/
  inv : Loc → ClockConstraint Clock
  /-- Discrete guarded edges with clock resets. -/
  edges : List (TimedAutomaton.Edge Loc Act Clock)

namespace TimedAutomaton

variable {Loc Act Clock : Type*}

/-- A runtime configuration of a timed automaton: current location and clock valuation. -/
structure Config (Loc Clock : Type*) where
  /-- Current control location. -/
  loc : Loc
  /-- Current clock valuation. -/
  val : Valuation Clock

/-- Concrete transition labels of a timed automaton: either a delay of duration `d` or a discrete
action `a`. -/
inductive StepLabel (Act : Type*) where
  /-- A continuous time delay of duration `d : NNReal`. -/
  | delay (d : NNReal)
  /-- A discrete edge transition labelled by `a : Act`. -/
  | action (a : Act)

/-- Time-abstract transition labels, forgetting concrete delay durations. -/
inductive AbstractLabel (Act : Type*) where
  /-- An arbitrary valid time delay. -/
  | delay
  /-- A discrete edge transition labelled by `a : Act`. -/
  | action (a : Act)
  deriving DecidableEq, Repr

/-- A timed automaton is bounded by clock ceilings `M` if every location invariant and every edge
guard is bounded by `M`. -/
@[expose] def BoundedBy (A : TimedAutomaton Loc Act Clock) (M : Clock → ℕ) : Prop :=
  (∀ ℓ, (A.inv ℓ).BoundedBy M) ∧ (∀ e ∈ A.edges, e.guard.BoundedBy M)

/-- Concrete operational semantics of a timed automaton as a `Cslib.LTS`:
- A delay step `StepLabel.delay d` keeps the location fixed, advances all clocks by `d`, and
  requires the location invariant to hold at every intermediate instant `d' ≤ d`.
- An action step `StepLabel.action a` fires an edge `e ∈ A.edges` whose source invariant, guard,
  and post-reset destination invariant all hold. -/
@[expose] def toLTS [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock) :
    LTS (Config Loc Clock) (StepLabel Act) where
  Tr c μ c' :=
    match μ with
    | .delay d =>
        c'.loc = c.loc ∧
        c'.val = c.val.delay d ∧
        ∀ d' : NNReal, d' ≤ d → (A.inv c.loc).sat (c.val.delay d')
    | .action a =>
        ∃ e ∈ A.edges,
          e.src = c.loc ∧
          e.act = a ∧
          e.dst = c'.loc ∧
          (A.inv c.loc).sat c.val ∧
          e.guard.sat c.val ∧
          c'.val = c.val.reset e.resets ∧
          (A.inv c'.loc).sat c'.val

/-- Time-abstract operational semantics of a timed automaton, collapsing all concrete delay
durations into a single `AbstractLabel.delay` label. -/
@[expose] def toAbstractLTS [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock) :
    LTS (Config Loc Clock) (AbstractLabel Act) where
  Tr c μ c' :=
    match μ with
    | .delay => ∃ d : NNReal, A.toLTS.Tr c (.delay d) c'
    | .action a => A.toLTS.Tr c (.action a) c'

/-- A configuration `c` is reachable if some valid initial configuration `(ℓ₀, 0)` (with
`ℓ₀ ∈ A.init` and `(A.inv ℓ₀).sat Valuation.zero`) reaches `c` in `A.toLTS`. -/
@[expose] def ReachableConfig [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (c : Config Loc Clock) : Prop :=
  ∃ ℓ₀ ∈ A.init, (A.inv ℓ₀).sat Valuation.zero ∧
    A.toLTS.CanReach ⟨ℓ₀, Valuation.zero⟩ c

/-- A control location `target` is reachable if some configuration at `target` is reachable. -/
@[expose] def ReachableLoc [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (target : Loc) : Prop :=
  ∃ v, A.ReachableConfig ⟨target, v⟩

/-- Zero-duration delay is valid whenever the current location invariant holds. -/
theorem toLTS_delay_zero [DecidableEq Clock] {A : TimedAutomaton Loc Act Clock}
    {c : Config Loc Clock} (hinv : (A.inv c.loc).sat c.val) :
    A.toLTS.Tr c (.delay 0) c := by
  refine ⟨rfl, (Valuation.delay_zero c.val).symm, fun d' hd' => ?_⟩
  have h0 : d' = 0 := le_antisymm hd' zero_le
  simpa [h0] using hinv

/-- Consecutive delay transitions in the same location compose additively. -/
theorem toLTS_delay_trans [DecidableEq Clock] {A : TimedAutomaton Loc Act Clock}
    {c₁ c₂ c₃ : Config Loc Clock} {d₁ d₂ : NNReal}
    (h₁ : A.toLTS.Tr c₁ (.delay d₁) c₂) (h₂ : A.toLTS.Tr c₂ (.delay d₂) c₃) :
    A.toLTS.Tr c₁ (.delay (d₁ + d₂)) c₃ := by
  rcases h₁ with ⟨hloc₁, hval₁, hinv₁⟩
  rcases h₂ with ⟨hloc₂, hval₂, hinv₂⟩
  refine ⟨hloc₂.trans hloc₁, ?_, fun d' hd' => ?_⟩
  · rw [hval₂, hval₁, Valuation.delay_add]
  · by_cases hle : d' ≤ d₁
    · exact hinv₁ d' hle
    · have hlt : d₁ < d' := lt_of_not_ge hle
      have hsub : d' - d₁ ≤ d₂ := tsub_le_iff_left.mpr hd'
      have h2 := hinv₂ (d' - d₁) hsub
      rw [hloc₁, hval₁, Valuation.delay_add, add_tsub_cancel_of_le hlt.le] at h2
      exact h2

/-- Every single concrete transition preserves satisfaction of the location invariant at its
destination. -/
private theorem toLTS_tr_inv_dst [DecidableEq Clock] {A : TimedAutomaton Loc Act Clock}
    {c c' : Config Loc Clock} {μ : StepLabel Act}
    (htr : A.toLTS.Tr c μ c') : (A.inv c'.loc).sat c'.val := by
  cases μ with
  | delay d =>
    rcases htr with ⟨hloc, hval, hinv⟩
    rw [hloc, hval]
    exact hinv d le_rfl
  | action a =>
    rcases htr with ⟨_, _, _, _, _, _, _, _, hinv'⟩
    exact hinv'

/-- Every reachable configuration satisfies its location invariant. -/
theorem reachableConfig_inv [DecidableEq Clock] {A : TimedAutomaton Loc Act Clock}
    {c : Config Loc Clock} (h : A.ReachableConfig c) : (A.inv c.loc).sat c.val := by
  rcases h with ⟨ℓ₀, _, hinv₀, w, hm⟩
  exact LTS.mtrInv_of_trInv (p := fun s => (A.inv s.loc).sat s.val)
    (fun _ _ _ htr _ => toLTS_tr_inv_dst htr) _ _ _ hm hinv₀

/-- Location reachability coincides in the concrete and time-abstract transition systems. -/
theorem reachableLoc_iff_abstract [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (target : Loc) :
    A.ReachableLoc target ↔
      ∃ ℓ₀ ∈ A.init, (A.inv ℓ₀).sat Valuation.zero ∧
        ∃ v w, A.toAbstractLTS.MTr ⟨ℓ₀, Valuation.zero⟩ w ⟨target, v⟩ := by
  let init (c : Config Loc Clock) : Prop :=
    ∃ ℓ₀ ∈ A.init, (A.inv ℓ₀).sat Valuation.zero ∧ c = ⟨ℓ₀, Valuation.zero⟩
  have hfwd : LTS.Refines ⟨init, A.toLTS⟩ ⟨init, A.toAbstractLTS⟩ id :=
    ⟨fun _ => id, fun
      | _, .delay d, _, h => .single ⟨.delay, d, h⟩
      | _, .action a, _, h => .single ⟨.action a, h⟩⟩
  have hbwd : LTS.Refines ⟨init, A.toAbstractLTS⟩ ⟨init, A.toLTS⟩ id :=
    ⟨fun _ => id, fun
      | _, .delay, _, ⟨d, h⟩ => .single ⟨.delay d, h⟩
      | _, .action a, _, h => .single ⟨.action a, h⟩⟩
  constructor
  · rintro ⟨v, ℓ₀, hinit, hinv, hr⟩
    obtain ⟨_, ⟨ℓ₀', hinit', hinv', rfl⟩, w', hm'⟩ :=
      hfwd.preserves_reachable ⟨_, ⟨ℓ₀, hinit, hinv, rfl⟩, hr⟩
    exact ⟨ℓ₀', hinit', hinv', v, w', hm'⟩
  · rintro ⟨ℓ₀, hinit, hinv, v, w, hm⟩
    obtain ⟨_, ⟨ℓ₀', hinit', hinv', rfl⟩, hr⟩ :=
      hbwd.preserves_reachable ⟨_, ⟨ℓ₀, hinit, hinv, rfl⟩, w, hm⟩
    exact ⟨v, ℓ₀', hinit', hinv', hr⟩

end TimedAutomaton

end Cslib.Automata
