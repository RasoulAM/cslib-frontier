/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: `spaceUsed` is `space` since cslib #1133

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence

/-!
# Branching on a work tape

`branch i tm₁ tm₂` reads the cell under the head of work tape `i` and then runs `tm₁` if that cell
is not blank and `tm₂` if it is. On a `Turing.wordsCfg` configuration the head of tape
`i` is on the first cell of its word, so the machine runs `tm₂` exactly when the word on tape `i`
is empty.

## Main definitions

* `Turing.MultiTapeTM.branch`: the branching machine.
* `Turing.MultiTapeMachine.branch`: its choice-free explicit transition table.

## Main results

* `Turing.MultiTapeTM.transformsTapes_branch`: a specification of `branch i tm₁ tm₂` from
  specifications of `tm₁` for a non-empty word on tape `i` and of `tm₂` for an empty one.
* `Turing.MultiTapeMachine.toTM_branch`: forgetting the explicit table recovers the legacy
  branching machine.
-/

namespace Turing

private def branchTransition {k : ℕ} {Symbol S₁ S₂ : Type*} (i : Fin k) (q₁ : S₁) (q₂ : S₂)
    (first : S₁ → Option Symbol → (Fin k → Option Symbol) → Action k Symbol S₁)
    (second : S₂ → Option Symbol → (Fin k → Option Symbol) → Action k Symbol S₂)
    (state : Option (S₁ ⊕ S₂)) (input : Option Symbol) (work : Fin k → Option Symbol) :
    Action k Symbol (Option (S₁ ⊕ S₂)) :=
  match state with
  | none => Action.idle (some (some ((work i).elim (.inr q₂) fun _ => .inl q₁)))
  | some (.inl q) =>
    let action := first q input work
    { action with state := action.state.map (some ∘ .inl) }
  | some (.inr q) =>
    let action := second q input work
    { action with state := action.state.map (some ∘ .inr) }

end Turing

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol S₁ S₂ : Type*}

/-- Reads the cell under the head of work tape `i`, moving no head and writing nothing, then runs
`tm₁` if the cell is not blank and `tm₂` if it is. -/
public noncomputable def branch (i : Fin k) (tm₁ : MultiTapeTM k Symbol S₁)
    (tm₂ : MultiTapeTM k Symbol S₂) : MultiTapeTM k Symbol (Option (S₁ ⊕ S₂)) :=
  ofTr none (branchTransition i tm₁.q₀ tm₂.q₀
    (fun state input work => tm₁.tr state input work)
    (fun state input work => tm₂.tr state input work))

end Turing.MultiTapeTM

namespace Turing.MultiTapeMachine

variable {k : ℕ} {Symbol S₁ S₂ : Type*}

/-- Choice-free branching between two explicit tables according to whether work tape `i` is
blank. -/
public def branch (i : Fin k) (first : MultiTapeMachine k Symbol S₁ Empty Id)
    (second : MultiTapeMachine k Symbol S₂ Empty Id) :
    MultiTapeMachine k Symbol (Option (S₁ ⊕ S₂)) Empty Id :=
  ofTr none (branchTransition i first.initial second.initial
    (fun state input work => Action.emptyOracleEquiv (first.tr state input work Empty.elim))
    (fun state input work => Action.emptyOracleEquiv (second.tr state input work Empty.elim)))

/-- Forgetting explicit branching recovers the legacy deterministic branching machine. -/
public theorem toTM_branch (i : Fin k) (first : MultiTapeMachine k Symbol S₁ Empty Id)
    (second : MultiTapeMachine k Symbol S₂ Empty Id) :
    (branch i first second).toTM = MultiTapeTM.branch i first.toTM second.toTM := by
  rw [branch, toTM_ofTr, MultiTapeTM.branch]
  simp only [toTM, MultiTapeTM.q₀_ofTr, MultiTapeTM.tr_ofTr]

end Turing.MultiTapeMachine

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol S₁ S₂ : Type*} {input : List Symbol}

namespace Branch

variable {i : Fin k} {tm₁ : MultiTapeTM k Symbol S₁} {tm₂ : MultiTapeTM k Symbol S₂}

/-- If `branch i tm₁ tm₂` acts in the state `f q` as `tm` acts in `q`, its runs from such states
follow the runs of `tm`. -/
lemma runFrom_mapState {S : Type*} {tm : MultiTapeTM k Symbol S} {f : S → Option (S₁ ⊕ S₂)}
    (htr : ∀ q inp work, (branch i tm₁ tm₂).tr (f q) inp work =
      { tm.tr q inp work with state := (tm.tr q inp work).state.map f })
    (cfg : Cfg k Symbol S input) (n : ℕ) :
    (branch i tm₁ tm₂).runFrom (cfg.mapState (Option.map f)) n =
      (tm.runFrom cfg n).mapState (Option.map f) := by
  refine (Function.Semiconj.iterate_right (fun c => ?_) n cfg).symm
  cases hq : c.state with
  | none => rw [step_of_halt hq, step_of_halt (by simp [hq])]
  | some q => rw [step_of_state hq, step_of_state (q := f q) (by simp [hq]), htr]; rfl

/-- Branch selection changes only the state, even when the heads are away from the origins. -/
lemma step_check_cfg (c : Cfg k Symbol Unit input) :
    (branch i tm₁ tm₂).step (c.withState (some none)) =
      if c.workTapeSymbols i = none then c.withState (some (some (.inr tm₂.q₀)))
      else c.withState (some (some (.inl tm₁.q₀))) := by
  have hsym : (c.withState (some (none : Option (S₁ ⊕ S₂)))).workTapeSymbols i =
      c.workTapeSymbols i := rfl
  rw [step_of_state rfl]
  simp only [branch, tr_ofTr, branchTransition, hsym, Action.apply_idle]
  cases c.workTapeSymbols i <;> rfl

/-- The first step reads tape `i` and starts `tm₁` or `tm₂`. -/
lemma step_check (ws : Fin k → List Symbol) (out : List Symbol) :
    (branch i tm₁ tm₂).step (wordsCfg input (some none) ws out) =
      if ws i = [] then (wordsCfg input (some tm₂.q₀) ws out).mapState (Option.map (some ∘ .inr))
      else (wordsCfg input (some tm₁.q₀) ws out).mapState (Option.map (some ∘ .inl)) := by
  have h := step_check_cfg (i := i) (tm₁ := tm₁) (tm₂ := tm₂)
    (wordsCfg input (none : Option Unit) ws out)
  simpa only [Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero, List.head?_eq_none_iff,
    Cfg.withState, Cfg.mapState, Option.map_some, Function.comp_apply] using h

/-- If the first step starts `tm`, with its states mapped by `f`, then a specification of `tm`
gives one of `branch i tm₁ tm₂`, with one more step and at most `k` more cells. -/
lemma transformsTapes_of_step {S : Type*} {tm : MultiTapeTM k Symbol S}
    {f : S → Option (S₁ ⊕ S₂)}
    (htr : ∀ q inp work, (branch i tm₁ tm₂).tr (f q) inp work =
      { tm.tr q inp work with state := (tm.tr q inp work).state.map f })
    {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t s : ℕ}
    (hstep : ∀ input ws out, P input ws →
      (branch i tm₁ tm₂).step (wordsCfg input (some none) ws out) =
        (wordsCfg input (some tm.q₀) ws out).mapState (Option.map f))
    (h : TransformsInSpace tm P Q t s) :
    TransformsInSpace (branch i tm₁ tm₂) P Q (1 + t) (k + s) := by
  -- vendored: cslib #1117 put the original `TransformsTapes` on run paths
  refine transformsTapes_iff_runFrom.mpr fun input ws out hP => ?_
  obtain ⟨ws', e, hrun', hQ, hsp⟩ := transformsTapes_iff_runFrom.mp h input ws out hP
  rw [show (branch i tm₁ tm₂).q₀ = none from rfl]
  refine ⟨ws', e, ?_, hQ, (space_add_le _ _ _).trans (Nat.add_le_add ?_ ?_)⟩
  · rw [runFrom_add, runFrom_one, hstep _ _ _ hP, runFrom_mapState htr, hrun']; rfl
  · -- the first step does not move any head
    refine space_le_of_workTapePos_const _ _ fun m hm => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · rfl
    · rw [runFrom_one, hstep _ _ _ hP]; rfl
  · rw [runFrom_one, hstep _ _ _ hP, space_eq_of_workTapePos (tm' := tm) _
      (wordsCfg input (some tm.q₀) ws out) t fun m _ => by rw [runFrom_mapState htr]; rfl]
    exact hsp

end Branch

open Branch in
/-- After one step to read the selected work cell, `branch` follows the corresponding
machine for the remaining steps. -/
public theorem runFrom_branch (i : Fin k) (tm₁ : MultiTapeTM k Symbol S₁)
    (tm₂ : MultiTapeTM k Symbol S₂) (c : Cfg k Symbol Unit input) (t : ℕ) :
    (branch i tm₁ tm₂).runFrom (c.withState (some (branch i tm₁ tm₂).q₀)) (1 + t) =
      if c.workTapeSymbols i = none then
        (tm₂.runFrom (c.withState (some tm₂.q₀)) t).mapState (Option.map (some ∘ .inr))
      else (tm₁.runFrom (c.withState (some tm₁.q₀)) t).mapState (Option.map (some ∘ .inl)) := by
  rw [runFrom_add, runFrom_one]
  change (branch i tm₁ tm₂).runFrom ((branch i tm₁ tm₂).step (c.withState (some none))) t = _
  rw [step_check_cfg]
  split_ifs
  · exact runFrom_mapState (i := i) (tm₁ := tm₁) (tm₂ := tm₂) (tm := tm₂)
      (f := some ∘ .inr) (fun _ _ _ => by simp [branch, branchTransition])
      (c.withState (some tm₂.q₀)) t
  · exact runFrom_mapState (i := i) (tm₁ := tm₁) (tm₂ := tm₂) (tm := tm₁)
      (f := some ∘ .inl) (fun _ _ _ => by simp [branch, branchTransition])
      (c.withState (some tm₁.q₀)) t

/-- When the guard tape is blank, a no-op fallback leaves all data and heads in place
and halts within the branch's two steps. -/
public theorem runFrom_branch_nop (i : Fin k) (tm : MultiTapeTM k Symbol S₁)
    (c : Cfg k Symbol Unit input) {t : ℕ} (ht : 1 ≤ t)
    (hblank : c.workTapeSymbols i = none) :
    let guard := branch i tm (nop k Symbol)
    guard.runFrom (c.withState (some guard.q₀)) (1 + t) = c.withState none := by
  have hnop := (RunsBetween.of_runFrom (runFrom_nop_withState c)).mono ht le_rfl
  dsimp only
  rw [runFrom_branch, ite_eq_left hblank, hnop.1]
  rfl

open Branch in
/-- Branch on the selected cell and run the chosen continuation from the same configuration. -/
public theorem RunsBetween.branch (i : Fin k) {first : MultiTapeTM k Symbol S₁}
    {second : MultiTapeTM k Symbol S₂} {c c' : Cfg k Symbol Unit input} {t s₁ s₂ : ℕ}
    (hfirst : c.workTapeSymbols i ≠ none → RunsBetween first c c' t s₁)
    (hsecond : c.workTapeSymbols i = none → RunsBetween second c c' t s₂) :
    RunsBetween (MultiTapeTM.branch i first second) c c' (1 + t) (k + max s₁ s₂) := by
  let tm := MultiTapeTM.branch i first second
  let start := c.withState (some tm.q₀)
  constructor
  · rw [runFrom_branch]
    split_ifs with h
    · rw [(hsecond h).1]
      rfl
    · rw [(hfirst h).1]
      rfl
  · refine (space_add_le start 1 t).trans (Nat.add_le_add ?_ ?_)
    · refine space_le_of_workTapePos_const _ _ fun n hn => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · rfl
      · change (tm.step (c.withState (some none))).workTapePos = c.workTapePos
        rw [step_check_cfg]
        split_ifs <;> rfl
    · by_cases h : c.workTapeSymbols i = none
      · rw [space_eq_of_workTapePos (tm' := second) _ (c.withState (some second.q₀)) t]
        · exact (hsecond h).2.trans (le_max_right _ _)
        · intro n _
          rw [← runFrom_add, runFrom_branch, ite_eq_left h]
          rfl
      · rw [space_eq_of_workTapePos (tm' := first) _ (c.withState (some first.q₀)) t]
        · exact (hfirst h).2.trans (le_max_left _ _)
        · intro n _
          rw [← runFrom_add, runFrom_branch, ite_eq_right h]
          rfl

open Branch in
/-- If `tm₁` performs the transformation `Q` within `t₁` steps and `s₁` cells whenever the word on
tape `i` is non-empty, and `tm₂` within `t₂` steps and `s₂` cells whenever it is empty, then
`branch i tm₁ tm₂` performs `Q` with one more step and at most `k` more cells. -/
public theorem transformsTapes_branch (i : Fin k)
    -- vendored: `tm₁` and `tm₂` are bound here, as `autoImplicit` is off
    {tm₁ : MultiTapeTM k Symbol S₁} {tm₂ : MultiTapeTM k Symbol S₂}
    {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t₁ s₁ t₂ s₂ : ℕ}
    (h₁ : TransformsInSpace tm₁ (fun inp ws => P inp ws ∧ ws i ≠ []) Q t₁ s₁)
    (h₂ : TransformsInSpace tm₂ (fun inp ws => P inp ws ∧ ws i = []) Q t₂ s₂) :
    TransformsInSpace (branch i tm₁ tm₂) P Q (max t₁ t₂ + 1) (max s₁ s₂ + k) := by
  intro input ws out hP
  by_cases hi : ws i = []
  · exact ((transformsTapes_of_step (f := some ∘ .inr)
      (fun _ _ _ => by simp [branch, branchTransition])
      (fun _ _ _ h => by rw [step_check, ite_eq_left h.2]) h₂).mono (by omega) (by omega))
      input ws out ⟨hP, hi⟩
  · exact ((transformsTapes_of_step (f := some ∘ .inl)
      (fun _ _ _ => by simp [branch, branchTransition])
      (fun _ _ _ h => by rw [step_check, ite_eq_right h.2]) h₁).mono (by omega) (by omega))
      input ws out ⟨hP, hi⟩

end Turing.MultiTapeTM
