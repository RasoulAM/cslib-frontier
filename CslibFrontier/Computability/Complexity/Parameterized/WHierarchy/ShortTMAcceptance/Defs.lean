/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.SingleTape.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BiTape
import Std.Data.HashSet

/-!
# Short single-tape nondeterministic Turing machine acceptance

This module defines the parameterized decision problem `Cslib.Complexity.ShortTMAcceptance`: given
an explicit finite-table single-tape nondeterministic Turing machine `M`, an input word `x`, and a
step bound `k`, does `M` reach an accepting state on `x` in at most `k` steps?

## Model and encoding conventions

* **Tape and configurations.** A machine operates on a single two-way infinite tape
  `Cslib.Turing.BiTape ℕ`, packaged with its control state in the upstream configuration type
  `Cslib.Computability.Turing.SingleTape.Cfg ℕ ℕ`. The cell value `none` is the blank symbol and
  `some a` is the non-blank symbol `a`. An input word `x : List ℕ` of non-blank symbols is loaded
  starting at the initial head position via `Cslib.Computability.Turing.SingleTape.Cfg.mk₁`, with
  blanks everywhere else.
* **States, alphabet, and transitions.** State and non-blank symbol identifiers are arbitrary
  natural numbers encoded in binary (`encNat`). As in `Turing.MultiTapeTM.Universal.Desc`, no
  separate state-count or alphabet-count field is stored: only the finitely many labels occurring in
  `start`, `accept`, and the explicit finite list `transitions` can participate in a rule, so every
  record is well-formed and both the state set and tape alphabet grow freely with the instance.
  Each rule reads a cell (`Option ℕ`), writes a cell (`Option ℕ`), changes state, and moves the
  head by a `SignType` (`.neg` left, `.zero` stay, `.pos` right).
* **Relation to existing machine types.** Upstream
  `Cslib.Computability.Turing.SingleTape.SingleTapeNTM` uses single-action micro-steps
  (`TrLabel`) whose `read` and `write` constructors take `Symbol` rather than `Option Symbol`, so
  it cannot read or write the blank cell `none`. Meanwhile `Turing.MultiTapeTM.Universal.Desc`
  models multi-tape machines with a separate read-only input tape, `tapes` work tapes, a
  write-only output tape, and unary labels. Hence this module defines a standalone explicit
  single-tape transition-table record while reusing `BiTape`, `SingleTape.Cfg`, `SignType`,
  `encSign`, and `Relation.RelatesWithinSteps`.
* **Acceptance and parameter.** `SingleTapeNTMDesc.AcceptsWithin` asks for a run of length at most
  `k` ending in `M.accept`. Allowing or forbidding outgoing transitions from accepting states gives
  the same predicate (`SingleTapeNTMDesc.acceptsWithin_iff_halting`). The step bound `steps` is
  encoded in binary (`encNat`), matching `WCSInstance.weight` and `CliqueInstance.m`.

This is an independent formulation of the classical short Turing machine acceptance problem; see
[DowneyFellows1999] and [FlumGrohe2006] for background (no specific theorem or section locators are
asserted, and the primary texts were not checked against this encoding).

## Main definitions

* `Cslib.Complexity.encTapeSymbol`: binary encoding of optional tape symbols (`none` as `[]`).
* `Cslib.Complexity.SingleTapeNTMTransition`, `Cslib.Complexity.encSingleTapeNTMTransition`: a
  single read-write-move transition rule and its framed binary encoding.
* `Cslib.Complexity.SingleTapeNTMDesc`, `Cslib.Complexity.encSingleTapeNTMDesc`: an explicit
  finite-table single-tape nondeterministic Turing machine and its framed binary encoding.
* `Cslib.Complexity.SingleTapeNTMDesc.Step`, `Cslib.Complexity.SingleTapeNTMDesc.AcceptsWithin`:
  one-step transition relation and acceptance within `k` steps.
* `Cslib.Complexity.SingleTapeNTMDesc.acceptsFromBool`,
  `Cslib.Complexity.SingleTapeNTMDesc.acceptsFromBoolImpl`: executable bounded-depth acceptance
  search and its level-synchronous BFS compiler implementation.
* `Cslib.Complexity.ShortTMAcceptanceInstance`, `Cslib.Complexity.encShortTMAcceptance`,
  `Cslib.Complexity.ShortTMAcceptance`: the problem instances, encoding, and decision set.

## Main results

* `Cslib.Complexity.SingleTapeNTMDesc.acceptsWithin_zero_iff`: acceptance in `0` steps holds
  exactly when the start state is accepting.
* `Cslib.Complexity.SingleTapeNTMDesc.AcceptsWithin.mono`: acceptance is monotone in the step
  bound.
* `Cslib.Complexity.SingleTapeNTMDesc.acceptsWithin_iff_halting`: restricting steps to leave only
  non-accepting states does not change `AcceptsWithin`.
* `Cslib.Complexity.SingleTapeNTMDesc.acceptsFromBool_eq_true_iff`: correctness of the executable
  bounded-depth search, yielding computable `Decidable` instances for `AcceptsWithin` and
  membership in `ShortTMAcceptance`.
* `Cslib.Complexity.SingleTapeNTMDesc.acceptsFromBool_eq_acceptsFromBoolImpl`: proved `@[csimp]`
  replacement of `acceptsFromBool` by `acceptsFromBoolImpl`.

## References

* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
-/

public section

namespace Cslib.Complexity

open Cslib.Computability.Turing.SingleTape (Cfg)
open Relation Turing.MultiTapeTM

/-- Encoding of a single tape cell symbol: the blank `none` as the empty word `[]`, and a non-blank
symbol `some a` as `true` followed by the binary encoding `encNat a`. -/
abbrev encTapeSymbol : Option ℕ ↪ List Bool := encSilentOption encNat

/-- A transition rule `(state, read) → (nextState, write, move)` of an explicit single-tape
nondeterministic Turing machine. `none` represents the blank tape symbol. -/
@[ext]
structure SingleTapeNTMTransition where
  /-- Source control state. -/
  state : ℕ
  /-- Tape symbol required under the head (`none` for blank). -/
  read : Option ℕ
  /-- Target control state. -/
  nextState : ℕ
  /-- Tape symbol written under the head before moving (`none` for blank). -/
  write : Option ℕ
  /-- Head move after writing: `.neg` (left), `.zero` (stay), or `.pos` (right). -/
  move : SignType
  deriving DecidableEq, Inhabited

/-- Framed binary encoding of `SingleTapeNTMTransition`: binary `state`, `encTapeSymbol` `read`,
binary `nextState`, `encTapeSymbol` `write`, and `encSign` `move`. -/
enc_structure encSingleTapeNTMTransition : SingleTapeNTMTransition where
  state : encNat,
  read : encTapeSymbol,
  nextState : encNat,
  write : encTapeSymbol,
  move : encSign

/-- Apply a transition rule's state change, write, and head move to a configuration, ignoring its
`state` and `read` guards. -/
@[expose] def SingleTapeNTMTransition.apply (r : SingleTapeNTMTransition) (c : Cfg ℕ ℕ) :
    Cfg ℕ ℕ :=
  ⟨r.nextState, c.tape.step (some r.write, r.move)⟩

/-- An explicit finite-table description of a single-tape nondeterministic Turing machine over
natural-number state and non-blank symbol labels. -/
@[ext]
structure SingleTapeNTMDesc where
  /-- The initial control state. -/
  start : ℕ
  /-- The accepting control states, possibly with repetitions. -/
  accept : List ℕ
  /-- The finite transition relation as an explicit list of rules, possibly with repetitions. -/
  transitions : List SingleTapeNTMTransition
  deriving DecidableEq, Inhabited

/-- Framed binary encoding of `SingleTapeNTMDesc`: binary `start`, framed list of binary `accept`
states, and framed list of `encSingleTapeNTMTransition` rules. -/
enc_structure encSingleTapeNTMDesc : SingleTapeNTMDesc where
  start : encNat,
  accept : (encList encNat),
  transitions : (encList encSingleTapeNTMTransition)

namespace SingleTapeNTMDesc

/-- One nondeterministic step of `M`: fire any rule in `M.transitions` matching the current state
and the symbol under the tape head. -/
@[expose] def Step (M : SingleTapeNTMDesc) (c c' : Cfg ℕ ℕ) : Prop :=
  ∃ r ∈ M.transitions, r.state = c.state ∧ r.read = c.tape.head ∧ c' = r.apply c

/-- `M` accepts `x` within `k` steps: starting from `Cfg.mk₁ M.start x`, some run of at most `k`
steps reaches a configuration whose state belongs to `M.accept`. -/
@[expose] def AcceptsWithin (M : SingleTapeNTMDesc) (x : List ℕ) (k : ℕ) : Prop :=
  ∃ c', RelatesWithinSteps M.Step (Cfg.mk₁ M.start x) c' k ∧ c'.state ∈ M.accept

/-- `M` accepts `x` in at most `0` steps exactly when `M.start` is accepting. -/
theorem acceptsWithin_zero_iff (M : SingleTapeNTMDesc) (x : List ℕ) :
    M.AcceptsWithin x 0 ↔ M.start ∈ M.accept := by
  simp [AcceptsWithin, Cfg.mk₁]

/-- Acceptance within a step bound is monotone in the bound. -/
theorem AcceptsWithin.mono {M : SingleTapeNTMDesc} {x : List ℕ} {k k' : ℕ}
    (h : M.AcceptsWithin x k) (hk : k ≤ k') : M.AcceptsWithin x k' :=
  let ⟨c', hr, hacc⟩ := h
  ⟨c', hr.mono hk, hacc⟩

private theorem exists_halting_of_relatesInSteps (M : SingleTapeNTMDesc) :
    ∀ {m : ℕ} {c c' : Cfg ℕ ℕ}, RelatesInSteps M.Step c c' m → c'.state ∈ M.accept →
      ∃ c'', RelatesWithinSteps (fun a b => a.state ∉ M.accept ∧ M.Step a b) c c'' m ∧
        c''.state ∈ M.accept
  | 0, c, _, h, hacc => by
    cases h.zero
    exact ⟨c, .refl c, hacc⟩
  | m + 1, c, c', h, hacc => by
    by_cases hc : c.state ∈ M.accept
    · exact ⟨c, (RelatesWithinSteps.refl c).mono (Nat.zero_le _), hc⟩
    · obtain ⟨c₁, hstep, hrest⟩ := h.succ'
      obtain ⟨c'', ⟨j, hj, hrun⟩, hacc''⟩ :=
        exists_halting_of_relatesInSteps M hrest hacc
      exact ⟨c'', ⟨j + 1, Nat.succ_le_succ hj, hrun.head _ _ _ _ ⟨hc, hstep⟩⟩, hacc''⟩

/-- **Halting accepting states give the same acceptance predicate.** Stopping a run as soon as it
enters `M.accept` never increases its length, so outgoing rules from accepting states do not affect
`AcceptsWithin`. -/
theorem acceptsWithin_iff_halting (M : SingleTapeNTMDesc) (x : List ℕ) (k : ℕ) :
    M.AcceptsWithin x k ↔
      ∃ c', RelatesWithinSteps (fun a b => a.state ∉ M.accept ∧ M.Step a b)
        (Cfg.mk₁ M.start x) c' k ∧ c'.state ∈ M.accept := by
  constructor
  · rintro ⟨c', ⟨m, hm, hrun⟩, hacc⟩
    obtain ⟨c'', hhalt, hacc''⟩ := exists_halting_of_relatesInSteps M hrun hacc
    exact ⟨c'', hhalt.mono hm, hacc''⟩
  · rintro ⟨c', hhalt, hacc⟩
    exact ⟨c', hhalt.map id fun _ _ h => h.2, hacc⟩

/-- Executable bounded-depth search testing whether `M` can reach a state in `M.accept` from `c`
within at most `k` steps. -/
@[expose] def acceptsFromBool (M : SingleTapeNTMDesc) : ℕ → Cfg ℕ ℕ → Bool
  | 0, c => decide (c.state ∈ M.accept)
  | k + 1, c =>
    decide (c.state ∈ M.accept) ||
      M.transitions.any fun r =>
        decide (r.state = c.state ∧ r.read = c.tape.head) &&
          acceptsFromBool M k (r.apply c)

/-- `acceptsFromBool` decides reachability of an accepting state within `k` steps. -/
theorem acceptsFromBool_eq_true_iff (M : SingleTapeNTMDesc) (k : ℕ) (c : Cfg ℕ ℕ) :
    M.acceptsFromBool k c = true ↔
      ∃ c', RelatesWithinSteps M.Step c c' k ∧ c'.state ∈ M.accept := by
  induction k generalizing c with
  | zero => simp [acceptsFromBool]
  | succ k ih =>
    simp only [acceptsFromBool, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq, ih]
    constructor
    · rintro (hc | ⟨r, hr, ⟨hs, hread⟩, c', ⟨m, hm, hrun⟩, hacc⟩)
      · exact ⟨c, (RelatesWithinSteps.refl c).mono (Nat.zero_le _), hc⟩
      · exact ⟨c', ⟨m + 1, Nat.succ_le_succ hm,
          hrun.head _ _ _ _ ⟨r, hr, hs, hread, rfl⟩⟩, hacc⟩
    · rintro ⟨c', ⟨m, hm, hrun⟩, hacc⟩
      cases m with
      | zero => exact .inl (hrun.zero ▸ hacc)
      | succ m =>
        obtain ⟨c₁, ⟨r, hr, hs, hread, rfl⟩, hrest⟩ := hrun.succ'
        exact .inr ⟨r, hr, ⟨hs, hread⟩, c', ⟨m, Nat.le_of_succ_le_succ hm, hrest⟩, hacc⟩

private abbrev CfgKey := ℕ × Option ℕ × List (Option ℕ) × List (Option ℕ)

private def cfgKey (c : Cfg ℕ ℕ) : CfgKey :=
  (c.state, c.tape.head, c.tape.left.toList, c.tape.right.toList)

private theorem cfgKey_injective : Function.Injective cfgKey := by
  intro a b h
  rcases a with ⟨sa, ⟨ha, la, ra⟩⟩
  rcases b with ⟨sb, ⟨hb, lb, rb⟩⟩
  simp only [cfgKey, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, hl, hr⟩
  rw [Cslib.Turing.StackTape.ext hl, Cslib.Turing.StackTape.ext hr]

private def indexTransitionsAux :
    List SingleTapeNTMTransition →
      Std.HashMap (ℕ × Option ℕ) (List SingleTapeNTMTransition) →
      Std.HashMap (ℕ × Option ℕ) (List SingleTapeNTMTransition)
  | [], m => m
  | r :: rs, m =>
    let k := (r.state, r.read)
    indexTransitionsAux rs (m.insert k (r :: m.getD k []))

private theorem mem_indexTransitionsAux (rs : List SingleTapeNTMTransition)
    (m : Std.HashMap (ℕ × Option ℕ) (List SingleTapeNTMTransition))
    (k : ℕ × Option ℕ) (r : SingleTapeNTMTransition) :
    r ∈ (indexTransitionsAux rs m).getD k [] ↔
      r ∈ m.getD k [] ∨ (r ∈ rs ∧ (r.state, r.read) = k) := by
  induction rs generalizing m with
  | nil => simp only [indexTransitionsAux, List.not_mem_nil, false_and, or_false]
  | cons r₀ rs ih =>
    simp only [indexTransitionsAux, ih, List.mem_cons]
    by_cases hk : (r₀.state, r₀.read) = k
    · subst hk
      simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert_self,
        Option.getD_some, List.mem_cons]
      constructor
      · rintro ((rfl | hm) | ⟨hrs, heq⟩)
        · exact .inr ⟨.inl rfl, rfl⟩
        · exact .inl hm
        · exact .inr ⟨.inr hrs, heq⟩
      · rintro (hm | ⟨rfl | hrs, heq⟩)
        · exact .inl (.inr hm)
        · exact .inl (.inl rfl)
        · exact .inr ⟨hrs, heq⟩
    · simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert,
        beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hm | ⟨hrs, heq⟩)
        · exact .inl hm
        · exact .inr ⟨.inr hrs, heq⟩
      · rintro (hm | ⟨rfl | hrs, heq⟩)
        · exact .inl hm
        · exact absurd heq hk
        · exact .inr ⟨hrs, heq⟩

private def expandRules (acc : Std.HashSet ℕ) (c : Cfg ℕ ℕ) :
    List SingleTapeNTMTransition → List (Cfg ℕ ℕ) → Std.HashSet CfgKey →
      Option (List (Cfg ℕ ℕ) × Std.HashSet CfgKey)
  | [], next, visited => some (next, visited)
  | r :: rs, next, visited =>
    let c' := r.apply c
    if acc.contains c'.state then none
    else
      let k := cfgKey c'
      if visited.contains k then
        expandRules acc c rs next visited
      else
        expandRules acc c rs (c' :: next) (visited.insert k)

private theorem expandRules_eq_none_iff (acc : Std.HashSet ℕ) (c : Cfg ℕ ℕ) :
    ∀ (rs : List SingleTapeNTMTransition) (next : List (Cfg ℕ ℕ)) (visited : Std.HashSet CfgKey),
      expandRules acc c rs next visited = none ↔ ∃ r ∈ rs, acc.contains (r.apply c).state = true
  | [], _, _ => by simp [expandRules]
  | r :: rs, next, visited => by
    simp only [expandRules, List.mem_cons, exists_eq_or_imp]
    split_ifs with hacc hvis
    · simp [hacc]
    · rw [expandRules_eq_none_iff acc c rs next visited]
      simp [hacc]
    · rw [expandRules_eq_none_iff acc c rs (r.apply c :: next)
        (visited.insert (cfgKey (r.apply c)))]
      simp [hacc]

private theorem expandRules_eq_some (acc : Std.HashSet ℕ) (c : Cfg ℕ ℕ) :
    ∀ (rs : List SingleTapeNTMTransition) (next : List (Cfg ℕ ℕ)) (visited : Std.HashSet CfgKey)
      {next' : List (Cfg ℕ ℕ)} {visited' : Std.HashSet CfgKey},
      expandRules acc c rs next visited = some (next', visited') →
      (∀ r ∈ rs, acc.contains (r.apply c).state = false) ∧
      (∀ y, visited'.contains (cfgKey y) = true ↔
        visited.contains (cfgKey y) = true ∨ ∃ r ∈ rs, r.apply c = y) ∧
      (∀ y, y ∈ next' ↔
        y ∈ next ∨ (visited.contains (cfgKey y) = false ∧ ∃ r ∈ rs, r.apply c = y))
  | [], next, visited, _, _, h => by
    simp only [expandRules, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | r :: rs, next, visited, next', visited', h => by
    simp only [expandRules] at h
    by_cases hacc : acc.contains (r.apply c).state = true
    · simp only [hacc, ↓reduceIte, reduceCtorEq] at h
    · have haccF : acc.contains (r.apply c).state = false := Bool.eq_false_iff.mpr hacc
      simp only [hacc, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hvis : visited.contains (cfgKey (r.apply c)) = true
      · simp only [hvis, ↓reduceIte] at h
        obtain ⟨hno, hvis', hnext'⟩ := expandRules_eq_some acc c rs next visited h
        refine ⟨fun r' hr' => (List.mem_cons.mp hr').elim (· ▸ haccF) (hno r'),
          fun y => ?_, fun y => ?_⟩
        · rw [hvis' y]
          simp only [List.mem_cons, exists_eq_or_imp]
          exact ⟨fun h => h.elim .inl (fun ⟨r', hr', hy⟩ => .inr (.inr ⟨r', hr', hy⟩)),
            fun h => h.elim .inl fun h' => h'.elim (fun hy => .inl (hy ▸ hvis)) .inr⟩
        · rw [hnext' y]
          simp only [List.mem_cons, exists_eq_or_imp]
          refine ⟨fun h => h.elim .inl (fun ⟨hv, hr'⟩ => .inr ⟨hv, .inr hr'⟩),
            fun h => h.elim .inl fun ⟨hv, h'⟩ => h'.elim
              (fun hy => absurd (hy ▸ hvis) (by simp [hv])) (fun hr' => .inr ⟨hv, hr'⟩)⟩
      · have hvisF : visited.contains (cfgKey (r.apply c)) = false := Bool.eq_false_iff.mpr hvis
        simp only [hvis, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hno, hvis', hnext'⟩ := expandRules_eq_some acc c rs (r.apply c :: next)
          (visited.insert (cfgKey (r.apply c))) h
        refine ⟨fun r' hr' => (List.mem_cons.mp hr').elim (· ▸ haccF) (hno r'),
          fun y => ?_, fun y => ?_⟩
        · rw [hvis' y, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
            cfgKey_injective.eq_iff]
          simp only [List.mem_cons, exists_eq_or_imp]
          tauto
        · rw [hnext' y, List.mem_cons, Std.HashSet.contains_insert, Bool.or_eq_false_iff,
            beq_eq_false_iff_ne, cfgKey_injective.ne_iff]
          simp only [List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro ((rfl | hn) | ⟨⟨_, hv⟩, hr'⟩)
            · exact .inr ⟨hvisF, .inl rfl⟩
            · exact .inl hn
            · exact .inr ⟨hv, .inr hr'⟩
          · rintro (hn | ⟨hv, rfl | hr'⟩)
            · exact .inl (.inr hn)
            · exact .inl (.inl rfl)
            · by_cases heq : r.apply c = y
              · exact .inl (.inl heq.symm)
              · exact .inr ⟨⟨heq, hv⟩, hr'⟩

private def expandFrontier (acc : Std.HashSet ℕ)
    (tmap : Std.HashMap (ℕ × Option ℕ) (List SingleTapeNTMTransition)) :
    List (Cfg ℕ ℕ) → List (Cfg ℕ ℕ) → Std.HashSet CfgKey →
      Option (List (Cfg ℕ ℕ) × Std.HashSet CfgKey)
  | [], next, visited => some (next, visited)
  | c :: cs, next, visited =>
    match expandRules acc c (tmap.getD (c.state, c.tape.head) []) next visited with
    | none => none
    | some (next', visited') => expandFrontier acc tmap cs next' visited'

private theorem expandFrontier_eq_none_iff (M : SingleTapeNTMDesc) (acc : Std.HashSet ℕ)
    (tmap : Std.HashMap (ℕ × Option ℕ) (List SingleTapeNTMTransition))
    (htmap : ∀ (c : Cfg ℕ ℕ) r, r ∈ tmap.getD (c.state, c.tape.head) [] ↔
      r ∈ M.transitions ∧ r.state = c.state ∧ r.read = c.tape.head) :
    ∀ (cs next : List (Cfg ℕ ℕ)) (visited : Std.HashSet CfgKey),
      expandFrontier acc tmap cs next visited = none ↔
        ∃ c ∈ cs, ∃ y, M.Step c y ∧ acc.contains y.state = true
  | [], _, _ => by simp [expandFrontier]
  | c :: cs, next, visited => by
    simp only [expandFrontier, List.mem_cons, exists_eq_or_imp]
    cases h : expandRules acc c (tmap.getD (c.state, c.tape.head) []) next visited with
    | none =>
      obtain ⟨r, hr, hacc⟩ := (expandRules_eq_none_iff acc c _ next visited).mp h
      obtain ⟨hm, hs, hread⟩ := (htmap c r).mp hr
      exact iff_of_true rfl (.inl ⟨r.apply c, ⟨r, hm, hs, hread, rfl⟩, hacc⟩)
    | some p =>
      rw [expandFrontier_eq_none_iff M acc tmap htmap cs p.1 p.2]
      have hno := (expandRules_eq_some acc c _ next visited h).1
      constructor
      · exact .inr
      · rintro (⟨y, ⟨r, hm, hs, hread, rfl⟩, hacc⟩ | hrest)
        · exact absurd hacc (by simp [hno r ((htmap c r).mpr ⟨hm, hs, hread⟩)])
        · exact hrest

private theorem expandFrontier_eq_some (M : SingleTapeNTMDesc) (acc : Std.HashSet ℕ)
    (tmap : Std.HashMap (ℕ × Option ℕ) (List SingleTapeNTMTransition))
    (htmap : ∀ (c : Cfg ℕ ℕ) r, r ∈ tmap.getD (c.state, c.tape.head) [] ↔
      r ∈ M.transitions ∧ r.state = c.state ∧ r.read = c.tape.head) :
    ∀ (cs next : List (Cfg ℕ ℕ)) (visited : Std.HashSet CfgKey)
      {next' : List (Cfg ℕ ℕ)} {visited' : Std.HashSet CfgKey},
      expandFrontier acc tmap cs next visited = some (next', visited') →
      (∀ c ∈ cs, ∀ y, M.Step c y → acc.contains y.state = false) ∧
      (∀ y, visited'.contains (cfgKey y) = true ↔
        visited.contains (cfgKey y) = true ∨ ∃ c ∈ cs, M.Step c y) ∧
      (∀ y, y ∈ next' ↔
        y ∈ next ∨ (visited.contains (cfgKey y) = false ∧ ∃ c ∈ cs, M.Step c y))
  | [], next, visited, _, _, h => by
    simp only [expandFrontier, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | c :: cs, next, visited, next', visited', h => by
    simp only [expandFrontier] at h
    cases h1 : expandRules acc c (tmap.getD (c.state, c.tape.head) []) next visited with
    | none => simp [h1] at h
    | some p =>
      rw [h1] at h
      obtain ⟨hno1, hvis1, hnext1⟩ := expandRules_eq_some acc c _ next visited h1
      obtain ⟨hno2, hvis2, hnext2⟩ := expandFrontier_eq_some M acc tmap htmap cs p.1 p.2 h
      have hstep (y : Cfg ℕ ℕ) :
          (∃ r ∈ tmap.getD (c.state, c.tape.head) [], r.apply c = y) ↔ M.Step c y := by
        simp only [htmap, Step]
        exact ⟨fun ⟨r, ⟨hm, hs, hread⟩, hy⟩ => ⟨r, hm, hs, hread, hy.symm⟩,
          fun ⟨r, hm, hs, hread, hy⟩ => ⟨r, ⟨hm, hs, hread⟩, hy.symm⟩⟩
      refine ⟨fun c' hc' y hst => ?_, fun y => ?_, fun y => ?_⟩
      · rcases List.mem_cons.mp hc' with rfl | hc'
        · obtain ⟨r, hm, hs, hread, rfl⟩ := hst
          exact hno1 r ((htmap c' r).mpr ⟨hm, hs, hread⟩)
        · exact hno2 c' hc' y hst
      · rw [hvis2 y, hvis1 y, hstep y]
        simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
      · rw [hnext2 y, hnext1 y, hstep y]
        simp only [List.mem_cons, exists_eq_or_imp]
        have hfalse : p.2.contains (cfgKey y) = false ↔
            visited.contains (cfgKey y) = false ∧ ¬M.Step c y := by
          simp only [Bool.eq_false_iff, ne_eq, hvis1 y, hstep y, not_or]
        rw [hfalse]
        tauto

private def acceptsBfs (acc : Std.HashSet ℕ)
    (tmap : Std.HashMap (ℕ × Option ℕ) (List SingleTapeNTMTransition)) :
    ℕ → List (Cfg ℕ ℕ) → Std.HashSet CfgKey → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | k + 1, frontier, visited =>
    match expandFrontier acc tmap frontier [] visited with
    | none => true
    | some (next, visited') => acceptsBfs acc tmap k next visited'

private theorem not_reaches_of_closed (M : SingleTapeNTMDesc) (visited : Std.HashSet CfgKey)
    (hno : ∀ x, visited.contains (cfgKey x) = true → x.state ∉ M.accept)
    (hclosed : ∀ x y, visited.contains (cfgKey x) = true → M.Step x y →
      visited.contains (cfgKey y) = true) :
    ∀ {m : ℕ} {x y : Cfg ℕ ℕ},
      RelatesInSteps M.Step x y m → visited.contains (cfgKey x) = true → y.state ∉ M.accept
  | 0, x, _, hrun, hx => hrun.zero ▸ hno x hx
  | _ + 1, x, _, hrun, hx => by
    obtain ⟨z, hstep, hrest⟩ := hrun.succ'
    exact not_reaches_of_closed M visited hno hclosed hrest (hclosed x z hx hstep)

private theorem acceptsBfs_eq_true_iff (M : SingleTapeNTMDesc) (acc : Std.HashSet ℕ)
    (tmap : Std.HashMap (ℕ × Option ℕ) (List SingleTapeNTMTransition))
    (hacc : ∀ s, acc.contains s = decide (s ∈ M.accept))
    (htmap : ∀ (c : Cfg ℕ ℕ) r, r ∈ tmap.getD (c.state, c.tape.head) [] ↔
      r ∈ M.transitions ∧ r.state = c.state ∧ r.read = c.tape.head) :
    ∀ (k : ℕ) (frontier : List (Cfg ℕ ℕ)) (visited : Std.HashSet CfgKey),
      (∀ x, visited.contains (cfgKey x) = true → x.state ∉ M.accept) →
      (∀ x ∈ frontier, visited.contains (cfgKey x) = true) →
      (∀ x y, visited.contains (cfgKey x) = true → M.Step x y → x ∉ frontier →
        visited.contains (cfgKey y) = true) →
      (acceptsBfs acc tmap k frontier visited = true ↔
        ∃ x, visited.contains (cfgKey x) = true ∧
          ∃ y, RelatesWithinSteps M.Step x y k ∧ y.state ∈ M.accept)
  | 0, frontier, visited, hno, _, _ => by
    simp only [acceptsBfs, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro x hx y ⟨m, hm, hrun⟩ hy
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact hno x hx (hrun.zero ▸ hy)
  | k + 1, [], visited, hno, _, hclosed => by
    simp only [acceptsBfs, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro x hx y ⟨_, _, hrun⟩ hy
    exact not_reaches_of_closed M visited hno (fun a b ha hst => hclosed a b ha hst (by simp))
      hrun hx hy
  | k + 1, c :: cs, visited, hno, hsub, hclosed => by
    simp only [acceptsBfs]
    cases hexp : expandFrontier acc tmap (c :: cs) [] visited with
    | none =>
      obtain ⟨x, hx, y, hstep, hy⟩ :=
        (expandFrontier_eq_none_iff M acc tmap htmap _ [] visited).mp hexp
      exact iff_of_true rfl ⟨x, hsub x hx, y, ⟨1, Nat.succ_le_succ (Nat.zero_le k), .single hstep⟩,
        by simpa [hacc] using hy⟩
    | some p =>
      obtain ⟨hno', hvis', hnext'⟩ := expandFrontier_eq_some M acc tmap htmap _ [] visited hexp
      have hstep' : ∀ x y, visited.contains (cfgKey x) = true → M.Step x y →
          p.2.contains (cfgKey y) = true := by
        intro x y hx hst
        by_cases hxf : x ∈ c :: cs
        · exact (hvis' y).mpr (.inr ⟨x, hxf, hst⟩)
        · exact (hvis' y).mpr (.inl (hclosed x y hx hst hxf))
      have hH1 : ∀ x, p.2.contains (cfgKey x) = true → x.state ∉ M.accept := fun x hx =>
        ((hvis' x).mp hx).elim (hno x) fun ⟨u, hu, hst⟩ => by simpa [hacc] using hno' u hu x hst
      have hH2 : ∀ x ∈ p.1, p.2.contains (cfgKey x) = true := fun x hx =>
        ((hnext' x).mp hx).elim (False.elim ∘ List.not_mem_nil)
          fun ⟨_, u, hu, hst⟩ => (hvis' x).mpr (.inr ⟨u, hu, hst⟩)
      have hH3 : ∀ x y, p.2.contains (cfgKey x) = true → M.Step x y → x ∉ p.1 →
          p.2.contains (cfgKey y) = true := by
        intro x y hx hst hxnot
        refine hstep' x y ?_ hst
        rcases (hvis' x).mp hx with hx' | ⟨u, hu, hux⟩
        · exact hx'
        · by_contra hv
          exact hxnot ((hnext' x).mpr (.inr ⟨Bool.eq_false_iff.mpr hv, u, hu, hux⟩))
      rw [acceptsBfs_eq_true_iff M acc tmap hacc htmap k p.1 p.2 hH1 hH2 hH3]
      constructor
      · rintro ⟨z, hz, w, ⟨m, hm, hrun⟩, hw⟩
        rcases (hvis' z).mp hz with hz' | ⟨x, hx, hxz⟩
        · exact ⟨z, hz', w, ⟨m, hm.trans (Nat.le_succ k), hrun⟩, hw⟩
        · exact ⟨x, hsub x hx, w, ⟨m + 1, Nat.succ_le_succ hm, hrun.head _ _ _ _ hxz⟩, hw⟩
      · rintro ⟨x, hx, w, ⟨m, hm, hrun⟩, hw⟩
        cases m with
        | zero => exact False.elim (hno x hx (hrun.zero ▸ hw))
        | succ m =>
          obtain ⟨z, hxz, hrest⟩ := hrun.succ'
          exact ⟨z, hstep' x z hx hxz, w, ⟨m, Nat.le_of_succ_le_succ hm, hrest⟩, hw⟩

/-- Compiled level-synchronous BFS implementation of `acceptsFromBool`, deduplicating visited
configurations in a `Std.HashSet` and indexing transitions by `(state, read)`. -/
def acceptsFromBoolImpl (M : SingleTapeNTMDesc) (k : ℕ) (c : Cfg ℕ ℕ) : Bool :=
  let acc := Std.HashSet.ofList M.accept
  if acc.contains c.state then true
  else if k == 0 then false
  else
    let tmap := indexTransitionsAux M.transitions ∅
    acceptsBfs acc tmap k [c] ((∅ : Std.HashSet CfgKey).insert (cfgKey c))

/-- Proved compiler replacement of `acceptsFromBool` by `acceptsFromBoolImpl`. -/
@[csimp]
theorem acceptsFromBool_eq_acceptsFromBoolImpl :
    @acceptsFromBool = @acceptsFromBoolImpl := by
  funext M k c
  rw [Bool.eq_iff_iff, acceptsFromBool_eq_true_iff]
  dsimp only [acceptsFromBoolImpl]
  have hacc (s : ℕ) : (Std.HashSet.ofList M.accept).contains s = decide (s ∈ M.accept) := by
    rw [Bool.eq_iff_iff, Std.HashSet.contains_ofList, List.contains_iff_mem, decide_eq_true_eq]
  split_ifs with hc hk
  · refine iff_of_true ⟨c, (RelatesWithinSteps.refl c).mono (Nat.zero_le k), ?_⟩ rfl
    simpa [hacc] using hc
  · obtain rfl : k = 0 := beq_iff_eq.mp hk
    refine iff_of_false ?_ not_false
    rintro ⟨c', ⟨m, hm, hrun⟩, hmem⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    have hcf : c.state ∉ M.accept := by simpa [hacc] using hc
    exact hcf (hrun.zero ▸ hmem)
  · have htmap (x : Cfg ℕ ℕ) (r : SingleTapeNTMTransition) :
        r ∈ (indexTransitionsAux M.transitions ∅).getD (x.state, x.tape.head) [] ↔
          r ∈ M.transitions ∧ r.state = x.state ∧ r.read = x.tape.head := by
      rw [mem_indexTransitionsAux]
      simp only [Std.HashMap.getD_empty, List.not_mem_nil, false_or, Prod.mk.injEq]
    have hmem0 (x : Cfg ℕ ℕ) :
        ((∅ : Std.HashSet CfgKey).insert (cfgKey c)).contains (cfgKey x) = true ↔ x = c := by
      rw [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false, beq_iff_eq,
        cfgKey_injective.eq_iff, eq_comm]
    have hcf : c.state ∉ M.accept := by simpa [hacc] using hc
    rw [acceptsBfs_eq_true_iff M _ _ hacc htmap k [c] _
      (fun x hx => (hmem0 x).mp hx ▸ hcf)
      (fun x hx => (hmem0 x).mpr (List.mem_singleton.mp hx))
      (fun x _ hx _ hnot => False.elim (hnot (List.mem_singleton.mpr ((hmem0 x).mp hx))))]
    simp only [hmem0, exists_eq_left]

/-- Computable decidability of `SingleTapeNTMDesc.AcceptsWithin` via `acceptsFromBool`. -/
instance instDecidableAcceptsWithin (M : SingleTapeNTMDesc) (x : List ℕ) (k : ℕ) :
    Decidable (M.AcceptsWithin x k) :=
  decidable_of_iff (M.acceptsFromBool k (Cfg.mk₁ M.start x) = true)
    (M.acceptsFromBool_eq_true_iff k (Cfg.mk₁ M.start x))

end SingleTapeNTMDesc

/-- An instance `(machine, input, steps)` of **Short Turing Machine Acceptance**. -/
@[ext]
structure ShortTMAcceptanceInstance where
  /-- The explicit single-tape nondeterministic Turing machine. -/
  machine : SingleTapeNTMDesc
  /-- The input word of non-blank symbols placed starting at the initial head position. -/
  input : List ℕ
  /-- The step bound `k`, which serves as the parameter. -/
  steps : ℕ
  deriving DecidableEq, Inhabited

/-- Framed binary encoding of `ShortTMAcceptanceInstance`: `encSingleTapeNTMDesc` `machine`, framed
list of binary `input` symbols, and `steps` in binary (`encNat`). -/
enc_structure encShortTMAcceptance : ShortTMAcceptanceInstance where
  machine : encSingleTapeNTMDesc,
  input : (encList encNat),
  steps : encNat

/-- **Short Turing Machine Acceptance**: the instances `(M, x, k)` such that the explicit
single-tape nondeterministic Turing machine `M` accepts `x` within at most `k` steps. -/
def ShortTMAcceptance : Set ShortTMAcceptanceInstance :=
  {a | a.machine.AcceptsWithin a.input a.steps}

/-- Membership in `ShortTMAcceptance`. -/
@[simp] theorem mem_ShortTMAcceptance {a : ShortTMAcceptanceInstance} :
    a ∈ ShortTMAcceptance ↔ a.machine.AcceptsWithin a.input a.steps :=
  Iff.rfl

/-- Computable decidability of membership in `ShortTMAcceptance`. -/
instance instDecidableMemShortTMAcceptance : DecidablePred (· ∈ ShortTMAcceptance) :=
  fun a => decidable_of_iff (a.machine.AcceptsWithin a.input a.steps) mem_ShortTMAcceptance.symm

end Cslib.Complexity
