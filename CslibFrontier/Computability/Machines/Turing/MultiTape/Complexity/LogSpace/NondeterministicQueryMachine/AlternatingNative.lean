/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Compiler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.AcceptingSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.GuessVerify

/-!
# Native alternating control for binary-choice query passes

The native machine of `Turing.NondeterministicQueryMachine.Native` runs an initializer, then
rounds of one binary choice followed by a deterministic pass, then a finalizer. Its alternating
counterpart `Turing.NondeterministicQueryMachine.Native.altMachine` has the same instructions and
one more finite register, the *guess register* `Option Bool`. A choice made with an empty register
is recorded in it (a guess); a choice made with a recorded guess is a move, and empties the
register. The choice state is universal exactly when the recorded guess is `true`. No abstract
state is put in native control: the register holds one bit.

This is the native side of the compilation of alternating query machines
(`Turing.AlternatingQueryMachine`): there the abstract machine checks each guess against the player
of its state and rejects a wrong guess, so the move that follows a right guess is made by the
player of the state.

Erasing the guess register sends each move of `altMachine` to the native step under the same
choice, so space and time bounds transfer directly from the native machine. Inside a deterministic
routine the two moves agree and the guess register is unchanged, so acceptance is read round by
round at `Turing.NondeterministicQueryMachine.RoutineTables.boundaryCfg`.

## Main results

* `Turing.NondeterministicQueryMachine.Native.mapState_next_altMachine`: erasing the guess
  register after a move is the native step under the same choice.
* `Turing.NondeterministicQueryMachine.Native.runsInSpace_altMachine`,
  `Turing.NondeterministicQueryMachine.Native.runsInTime_altMachine`: space and time bounds
  transfer from the native machine to the alternating native machine.
* `Turing.NondeterministicQueryMachine.Routines.runsInSpace_atm`,
  `Turing.NondeterministicQueryMachine.Routines.exists_runsInTime_atm`: the compiled alternating
  native machine runs in the space of the compiled native machine, and halts on every branch under
  a common abstract clock.
* `Turing.NondeterministicQueryMachine.RoutineTables.accepts_atm_iff`: acceptance is acceptance from
  the first round boundary.
* `Turing.NondeterministicQueryMachine.RoutineTables.exists_acceptsWithin_boundaryCfg_of_halted`:
  at a halted abstract state, the boundary accepts after the finalizer exactly when the state
  accepts.
* `Turing.NondeterministicQueryMachine.RoutineTables.exists_acceptsWithin_boundaryCfg_of_live`: at a
  live abstract state, the boundary accepts when both (recorded guess `true`) or one (otherwise)
  of the moves lead, after the selected pass, to an accepting boundary.
-/

@[expose] public section

namespace Turing.NondeterministicQueryMachine

namespace Native

/-- The guess register after a choice `b`: an empty register records `b` (a guess); a recorded
guess is cleared (the choice was a move). -/
def nextGuess : Option Bool → Bool → Option Bool
  | none, b => some b
  | some _, _ => none

variable {SI SF : Type} {SP : Bool → Type}

/-- The guess register after an instruction at native state `q` under the choice `b`: only the
choice state updates it. -/
def trackGuess : State SI SP SF → Option Bool → Bool → Option Bool
  | .choose, g, b => nextGuess g b
  | _, g, _ => g

/-- The universal states of the alternating native machine: the choice state with the recorded
guess `true`. -/
def isUniversal : State SI SP SF × Option Bool → Bool
  | (.choose, some true) => true
  | _ => false

variable {k : ℕ} (I : MultiTapeTM k Bool SI) (P : (b : Bool) → MultiTapeTM k Bool (SP b))
  (F : MultiTapeTM k Bool SF) (C : Fin k)

/-- The deterministic machine of the move `b` of the alternating native machine: the native
instruction under the choice `b`, with the guess register updated by `trackGuess`. -/
noncomputable def guessTM (b : Bool) : MultiTapeTM k Bool (State SI SP SF × Option Bool) :=
  MultiTapeTM.ofTr (.init I.q₀, none) fun p input work =>
    relabelAction (Option.map (·, trackGuess p.1 p.2 b)) (instruction I P F C p.1 input work b)

/-- **The alternating native machine**: the native machine with a guess register, whose choice
state is universal exactly when the recorded guess is `true`. -/
noncomputable def altMachine : MultiTapeATM k Bool (State SI SP SF × Option Bool) :=
  MultiTapeATM.ofTMs (guessTM I P F C) isUniversal

/-- Erasing a relabelling that a state map undoes, after applying the relabelled action, is
applying the original action to the erased configuration. -/
private theorem mapState_apply_relabelAction {S S' : Type} {input : List Bool}
    (φ : Option S → Option S') (ψ : Option S' → Option S) (hψφ : ∀ q, ψ (φ q) = q)
    (a : Turing.Action k Bool S) (c : Cfg k Bool S' input) :
    ((relabelAction φ a).apply c).mapState ψ = a.apply (c.mapState ψ) := by
  have ha : relabelAction ψ (relabelAction φ a) = a := by
    cases a
    simp only [relabelAction, hψφ]
  rw [← apply_relabelAction ψ ψ, ha]

/-- **Erasing the guess register is the native step.** Each move `b` of the alternating native
machine, with the guess register erased, is the native step under the choice `b`. -/
theorem mapState_next_altMachine (b : Bool) {input : List Bool}
    (c : Cfg k Bool (State SI SP SF × Option Bool) input) :
    ((altMachine I P F C).next b c).mapState (Option.map Prod.fst) =
      ((table I P F C).withCoin b).toTM.step (c.mapState (Option.map Prod.fst)) := by
  rw [altMachine, MultiTapeATM.next_ofTMs]
  rcases hs : c.state with _ | ⟨q, g⟩
  · rw [MultiTapeTM.step_of_halt hs, MultiTapeTM.step_of_halt (by simp [hs])]
  · have hs' : (c.mapState (Option.map Prod.fst)).state = some q := by simp [hs]
    rw [MultiTapeTM.step_of_state hs, MultiTapeTM.step_of_state hs', tr_withCoin, guessTM,
      MultiTapeTM.tr_ofTr]
    exact mapState_apply_relabelAction _ _ (fun o => by cases o <;> rfl) _ _

/-- Erase the guess register: steps of the alternating native machine are native steps, with the
same tapes and heads. -/
@[simps! apply]
def eraseGuessHom {input : List Bool} :
    ((altMachine I P F C).toPTM.toNTM.stepRel input).Hom ((machine I P F C).stepRel input) where
  toFun := Cfg.mapState (Option.map Prod.fst)
  map_rel' {c _} hc := by
    obtain ⟨b, hb⟩ := (altMachine I P F C).toPTM.step_toNTM_iff.mp hc
    exact (step_iff I P F C).mpr
      ⟨b, (mapState_next_altMachine I P F C b c).symm.trans (congrArg _ hb)⟩

/-- A computation path of the alternating native machine, with the guess register erased: a
native computation path of the same length visiting the same cells. -/
noncomputable def eraseGuessPath {input : List Bool}
    (p : (altMachine I P F C).toPTM.toNTM.ComputationPath input) :
    (machine I P F C).ComputationPath input where
  toRunPath := p.toRunPath.map (eraseGuessHom I P F C)
  head_eq := by
    rw [RelSeries.head_map, p.head_eq]
    rfl

/-- **Space bounds transfer to the alternating native machine.** -/
theorem runsInSpace_altMachine {input : List Bool} {s : ℕ}
    (h : (machine I P F C).RunsInSpace input s) :
    (altMachine I P F C).toPTM.toNTM.RunsInSpace input s := fun p =>
  h (eraseGuessPath I P F C p)

/-- **Time bounds transfer to the alternating native machine.** -/
theorem runsInTime_altMachine {input : List Bool} {t : ℕ}
    (h : (machine I P F C).RunsInTime input t) :
    (altMachine I P F C).toPTM.toNTM.RunsInTime input t := fun p hp =>
  Option.map_eq_none_iff.mp (h (eraseGuessPath I P F C p) hp)

end Native

private structure PhaseAcceptance {k : ℕ} {S : Type} {input : List Bool}
    (atm : MultiTapeATM k Bool S) (r : ℕ) (c d : Cfg k Bool S input) : Prop where
  depth : ∃ τ, ∀ n, atm.AcceptsWithin n c ↔ τ ≤ n ∧ atm.AcceptsWithin (n - τ) d
  inWindow : atm.AcceptsInWindow r d → atm.AcceptsInWindow r c

private theorem PhaseAcceptance.trans {k : ℕ} {S : Type} {input : List Bool}
    {atm : MultiTapeATM k Bool S} {r : ℕ} {c d e : Cfg k Bool S input}
    (h₁ : PhaseAcceptance atm r c d) (h₂ : PhaseAcceptance atm r d e) :
    PhaseAcceptance atm r c e := by
  obtain ⟨τ₁, ht₁⟩ := h₁.depth
  obtain ⟨τ₂, ht₂⟩ := h₂.depth
  exact ⟨⟨τ₁ + τ₂, MultiTapeATM.acceptsWithin_iff_of_phase_trans ht₁ ht₂⟩,
    h₁.inWindow ∘ h₂.inWindow⟩

private theorem PhaseAcceptance.of_lift {k : ℕ} {S T : Type} {input : List Bool}
    {D : MultiTapeTM k Bool T} {atm : MultiTapeATM k Bool S} {r : ℕ}
    (L : Cfg k Bool T input → Cfg k Bool S input)
    (hstep : ∀ b (d : Cfg k Bool T input), d.state ≠ none → atm.next b (L d) = L (D.step d))
    (hpos : ∀ d i, (L d).workTapePos i = d.workTapePos i)
    {d d' : Cfg k Bool T input} {t : ℕ} (hzero : ∀ i, d.workTapePos i = 0)
    (hspace : (MultiTapeNTM.RunPath.ofDeterministic D d t).space ≤ r)
    (hd : D.runFrom d t = d') : PhaseAcceptance atm r (L d) (L d') := by
  obtain ⟨τ, hτ, hnext, hrun, hend, htrace⟩ := MultiTapeATM.exists_traced_phase_of_lift L hstep d t
  rw [hd] at hend
  refine ⟨⟨τ, MultiTapeATM.acceptsWithin_iff_of_phase hnext hrun hend⟩, fun h => ?_⟩
  exact MultiTapeATM.AcceptsInWindow.of_phase (fun j => (atm.next false)^[j] (L d)) hnext hrun
    (fun j hj i => by
      rw [htrace j hj.le, hpos]
      exact D.workTapePos_runFrom_mem_window (hzero i) (hj.le.trans hτ) hspace)
    (by rwa [hend])

namespace RoutineTables

variable {σ : Type} (R : RoutineTables σ)

/-- The alternating machine whose rounds run these routine tables. -/
noncomputable abbrev atm : MultiTapeATM R.k Bool (Native.State R.SI R.SP R.SF × Option Bool) :=
  Native.altMachine R.I R.P R.F R.C

/-- The configuration at a round boundary, holding the encoded state and guess register. -/
def boundaryCfg (M : NondeterministicQueryMachine σ) (input : List Bool) (s : σ) (g : Option Bool) :
    Cfg R.k Bool (Native.State R.SI R.SP R.SF × Option Bool) input :=
  wordsCfg input (some (if M.halted s then .finish R.F.q₀ else .choose, g))
    (R.boundary s (!M.halted s)) []

end RoutineTables

namespace Routines

variable {α σ : Type} {M : NondeterministicQueryMachine σ} {start : α → σ}
  {enc : α ↪ List Bool} {S : α → ℕ} (R : Routines M start enc S)

/-- The compiled alternating native machine of the routines. -/
noncomputable abbrev atm : MultiTapeATM R.k Bool (Native.State R.SI R.SP R.SF × Option Bool) :=
  R.toRoutineTables.atm

/-- All prefixes of the compiled alternating native machine remain in the shared workspace
window. -/
theorem runsInSpace_atm (a : α) :
    R.atm.toPTM.toNTM.RunsInSpace (enc a) (R.k * (2 * (R.c * S a) + 1)) :=
  Native.runsInSpace_altMachine R.I R.P R.F R.C (R.runsInSpace a)

/-- A common abstract clock yields an all-branches clock for the compiled alternating native
machine. -/
theorem exists_runsInTime_atm (a : α) {time : ℕ}
    (hhalt : (M.withInit (start a)).HaltsWithin (enc a) time) :
    ∃ t, R.atm.toPTM.toNTM.RunsInTime (enc a) t :=
  (R.exists_runsInTime a hhalt).imp fun _ => Native.runsInTime_altMachine R.I R.P R.F R.C

end Routines

end Turing.NondeterministicQueryMachine

end

public section

namespace Turing.NondeterministicQueryMachine

open MultiTapeTM

namespace Native

variable {k : ℕ} {SI SF : Type} {SP : Bool → Type}
  (I : MultiTapeTM k Bool SI) (P : (b : Bool) → MultiTapeTM k Bool (SP b))
  (F : MultiTapeTM k Bool SF) (C : Fin k)

/-- A move of the alternating native machine is the native instruction under the same choice,
with the guess register updated by `trackGuess`. -/
private theorem next_altMachine_mapState (b : Bool) {input : List Bool}
    (c : Cfg k Bool (State SI SP SF) input) {st : State SI SP SF} (h : c.state = some st)
    (g : Option Bool) :
    (altMachine I P F C).next b (c.mapState (Option.map (·, g))) =
      (((table I P F C).withCoin b).toTM.step c).mapState
        (Option.map (·, trackGuess st g b)) := by
  have hs : (c.mapState (Option.map (·, g))).state = some (st, g) := by
    simp [Cfg.mapState, h]
  rw [altMachine, MultiTapeATM.next_ofTMs, MultiTapeTM.step_of_state hs,
    MultiTapeTM.step_of_state h, tr_withCoin]
  simp only [guessTM, MultiTapeTM.tr_ofTr]
  rfl

private theorem next_init (b : Bool) {input : List Bool} (g : Option Bool)
    (c : Cfg k Bool SI input) (h : c.state ≠ none) :
    (altMachine I P F C).next b ((c.mapState initState).mapState (Option.map (·, g))) =
      ((I.step c).mapState initState).mapState (Option.map (·, g)) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  rw [next_altMachine_mapState I P F C b (c.mapState initState) (st := .init q)
    (by simp [Cfg.mapState, initState, hq]), step_init I P F C b c h]
  rfl

private theorem next_pass (b' b : Bool) {input : List Bool} (g : Option Bool)
    (c : Cfg k Bool (SP b) input) (h : c.state ≠ none) :
    (altMachine I P F C).next b' ((c.mapState (passState b)).mapState (Option.map (·, g))) =
      (((P b).step c).mapState (passState b)).mapState (Option.map (·, g)) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  rw [next_altMachine_mapState I P F C b' (c.mapState (passState b)) (st := .pass b q)
    (by simp [Cfg.mapState, passState, hq]), step_pass I P F C b' b c h]
  rfl

private theorem next_finish (b : Bool) {input : List Bool} (g : Option Bool)
    (c : Cfg k Bool SF input) (h : c.state ≠ none) :
    (altMachine I P F C).next b ((c.mapState finishState).mapState (Option.map (·, g))) =
      ((F.step c).mapState finishState).mapState (Option.map (·, g)) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  rw [next_altMachine_mapState I P F C b (c.mapState finishState) (st := .finish q)
    (by simp [Cfg.mapState, finishState, hq]), step_finish I P F C b c h]
  rfl

end Native

namespace RoutineTables

variable {σ : Type} (R : RoutineTables σ) (M : NondeterministicQueryMachine σ)
  (input : List Bool)

private theorem next_check (s : σ) (g : Option Bool) (b : Bool) :
    R.atm.next b (wordsCfg input (some (.check, g)) (R.boundary s (!M.halted s)) []) =
      R.boundaryCfg M input s g := by
  refine (Native.next_altMachine_mapState R.I R.P R.F R.C b
    (wordsCfg input (some .check) (R.boundary s (!M.halted s)) []) rfl g).trans ?_
  rw [Native.step_check_words, R.boundary_flag, boundaryCfg]
  cases M.halted s <;> rfl

private theorem checkPhase (s : σ) (g : Option Bool) (r : ℕ) :
    PhaseAcceptance R.atm r
      (wordsCfg input (some (.check, g)) (R.boundary s (!M.halted s)) [])
      (R.boundaryCfg M input s g) := by
  refine ⟨⟨1, fun n => ?_⟩, fun h => ?_⟩
  · cases n with
    | zero => exact iff_of_false (MultiTapeATM.not_acceptsWithin_zero _ rfl) (by simp)
    | succ n =>
      rw [MultiTapeATM.acceptsWithin_succ_of_next_eq (R.next_check M input s g)]
      simp
  · refine .existsChoice false (by simp [wordsCfg, mem_window]) rfl rfl ?_
    rwa [R.next_check M input s g]

/-- A pass from the boundary of `s`, followed by its continuation check, leads to the boundary of
the successor of `s` under the choice of the pass. -/
private theorem passPhase (s : σ) (b flag : Bool) (g : Option Bool) {t r : ℕ}
    (ht : TransformsInSpace (R.P b)
      (fun inp ws => inp = input ∧ ws = R.boundary s flag)
      (fun _ _ ws' e => ws' = R.boundary (M.step input s b) (!M.halted (M.step input s b)) ∧ e = [])
      t r) :
    PhaseAcceptance R.atm r
      (wordsCfg input (some (.pass b (R.P b).q₀, g)) (R.boundary s flag) [])
      (R.boundaryCfg M input (M.step input s b) g) := by
  obtain ⟨ws', e, hrun, ⟨rfl, rfl⟩, hspace⟩ :=
    transformsTapes_iff_runFrom.mp ht input _ [] ⟨rfl, rfl⟩
  have h := PhaseAcceptance.of_lift (atm := R.atm)
    (fun c : Cfg R.k Bool (R.SP b) input =>
      (c.mapState (Native.passState b)).mapState (Option.map (·, g)))
    (fun b' c hc => Native.next_pass R.I R.P R.F R.C b' b g c hc)
    (fun _ _ => rfl) (fun _ => rfl) hspace hrun
  exact h.trans (R.checkPhase M input _ g r)

/-- The initializer, followed by its continuation check, leads to the boundary of the start. -/
private theorem initPhase (s : σ) {t r : ℕ}
    (ht : TransformsInSpace R.I (fun inp ws => inp = input ∧ ws = fun _ => [])
      (fun _ _ ws' e => ws' = R.boundary s (!M.halted s) ∧ e = []) t r) :
    PhaseAcceptance R.atm r (R.atm.toPTM.toNTM.initCfg input)
      (R.boundaryCfg M input s none) := by
  obtain ⟨ws', e, hrun, ⟨rfl, rfl⟩, hspace⟩ :=
    transformsTapes_iff_runFrom.mp ht input _ [] ⟨rfl, rfl⟩
  have h := PhaseAcceptance.of_lift (atm := R.atm)
    (fun c : Cfg R.k Bool R.SI input =>
      (c.mapState Native.initState).mapState (Option.map (·, (none : Option Bool))))
    (fun b c hc => Native.next_init R.I R.P R.F R.C b none c hc)
    (fun _ _ => rfl) (fun _ => rfl) hspace hrun
  have hinit : R.atm.toPTM.toNTM.initCfg input =
      wordsCfg input (some (.init R.I.q₀, none)) (fun _ => []) [] :=
    Cfg.init_eq_wordsCfg _ _
  rw [hinit]
  exact h.trans (R.checkPhase M input s none r)

/-- The initializer's specification transfers acceptance to the first round boundary. -/
theorem accepts_atm_iff (s : σ) {t r : ℕ}
    (ht : TransformsInSpace R.I (fun inp ws => inp = input ∧ ws = fun _ => [])
      (fun _ _ ws' e => ws' = R.boundary s (!M.halted s) ∧ e = []) t r) :
    R.atm.Accepts input ↔ ∃ n, R.atm.AcceptsWithin n (R.boundaryCfg M input s none) := by
  obtain ⟨τ, hτ⟩ := (R.initPhase M input s ht).depth
  exact ⟨fun ⟨n, hn⟩ => ⟨n - τ, ((hτ n).mp hn).2⟩,
    fun ⟨n, hn⟩ => ⟨n + τ, (hτ (n + τ)).mpr ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩⟩⟩

private theorem finishPhase (s : σ)
    (hh : M.halted s = true) (g : Option Bool) {t r : ℕ}
    (ht : TransformsInSpace R.F (fun inp ws => inp = input ∧ ws = R.boundary s false)
      (fun _ _ _ e => e = [M.accept s]) t r) :
    ∃ ws, PhaseAcceptance R.atm r (R.boundaryCfg M input s g)
      (wordsCfg input none ws [M.accept s]) := by
  obtain ⟨ws', e, hrun, rfl, hspace⟩ := transformsTapes_iff_runFrom.mp ht input _ [] ⟨rfl, rfl⟩
  have hb : R.boundaryCfg M input s g =
      wordsCfg input (some (.finish R.F.q₀, g)) (R.boundary s false) [] := by
    simp [boundaryCfg, hh]
  rw [hb]
  exact ⟨ws', PhaseAcceptance.of_lift (atm := R.atm)
    (fun c : Cfg R.k Bool R.SF input =>
      (c.mapState Native.finishState).mapState (Option.map (·, g)))
    (fun b c hc => Native.next_finish R.I R.P R.F R.C b g c hc)
    (fun _ _ => rfl) (fun _ => rfl) hspace hrun⟩

/-- A correct finalizer transfers acceptance to the verdict of the halted abstract state. -/
theorem exists_acceptsWithin_boundaryCfg_of_halted (s : σ)
    (hh : M.halted s = true) (g : Option Bool) {t r : ℕ}
    (ht : TransformsInSpace R.F (fun inp ws => inp = input ∧ ws = R.boundary s false)
      (fun _ _ _ e => e = [M.accept s]) t r) :
    ∃ τ, ∀ n, R.atm.AcceptsWithin n (R.boundaryCfg M input s g) ↔ τ ≤ n ∧ M.accept s = true := by
  obtain ⟨_, h⟩ := R.finishPhase M input s hh g ht
  obtain ⟨τ, hτ⟩ := h.depth
  refine ⟨τ, fun n => ?_⟩
  refine (hτ n).trans (and_congr_right fun _ => ?_)
  rw [MultiTapeATM.acceptsWithin_of_halted _ (by rfl)]
  simp

private theorem next_choose (s : σ) (hh : M.halted s = false) (g : Option Bool) (b : Bool) :
    R.atm.next b (R.boundaryCfg M input s g) =
      wordsCfg input (some (.pass b (R.P b).q₀, Native.nextGuess g b)) (R.boundary s true) [] := by
  have hb : R.boundaryCfg M input s g =
      wordsCfg input (some (.choose, g)) (R.boundary s true) [] := by simp [boundaryCfg, hh]
  rw [hb]
  exact (Native.next_altMachine_mapState R.I R.P R.F R.C b
    (wordsCfg input (some .choose) (R.boundary s true) []) rfl g).trans
    (by rw [Native.step_choose R.I R.P R.F R.C b _ rfl]; rfl)

/-- Correct pass routines transfer acceptance to the chosen successors of a live abstract round,
preserving a universal choice when the recorded guess is `true`. -/
theorem exists_acceptsWithin_boundaryCfg_of_live (s : σ) (hh : M.halted s = false) (g : Option Bool)
    (hP : ∀ b, ∃ t r, TransformsInSpace (R.P b)
      (fun inp ws => inp = input ∧ ws = R.boundary s true)
      (fun _ _ ws' e => ws' = R.boundary (M.step input s b) (!M.halted (M.step input s b)) ∧ e = [])
      t r) :
    ∃ τ : Bool → ℕ, ∀ n, R.atm.AcceptsWithin (n + 1) (R.boundaryCfg M input s g) ↔
      if g = some true then
        ∀ b, τ b ≤ n ∧ R.atm.AcceptsWithin (n - τ b)
          (R.boundaryCfg M input (M.step input s b) (Native.nextGuess g b))
      else
        ∃ b, τ b ≤ n ∧ R.atm.AcceptsWithin (n - τ b)
          (R.boundaryCfg M input (M.step input s b) (Native.nextGuess g b)) := by
  choose t r ht using hP
  choose τ hτ using fun b => (R.passPhase M input s b true (Native.nextGuess g b) (ht b)).depth
  have hstate : (R.boundaryCfg M input s g).state = some (.choose, g) := by simp [boundaryCfg, hh]
  refine ⟨τ, fun n => ?_⟩
  by_cases hg : g = some true
  · subst hg
    rw [ite_eq_left rfl, MultiTapeATM.acceptsWithin_succ_of_universal _ hstate rfl]
    exact forall_congr' fun b => by rw [R.next_choose M input s hh]; exact hτ b n
  · have hu : R.atm.universal (.choose, g) = false := by
      rcases g with _ | _ | _ <;> first | rfl | exact absurd rfl hg
    rw [ite_eq_right hg, MultiTapeATM.acceptsWithin_succ_of_existential _ hstate hu]
    exact exists_congr fun b => by rw [R.next_choose M input s hh]; exact hτ b n

/-- Inserting the initializer and its continuation check preserves the accepting window
when the initializer fits that window. -/
theorem acceptsInWindow_init (s : σ) {t r : ℕ}
    (ht : TransformsInSpace R.I (fun inp ws => inp = input ∧ ws = fun _ => [])
      (fun _ _ ws' e => ws' = R.boundary s (!M.halted s) ∧ e = []) t r)
    (h : R.atm.AcceptsInWindow r (R.boundaryCfg M input s none)) :
    R.atm.AcceptsInWindow r (R.atm.toPTM.toNTM.initCfg input) :=
  (R.initPhase M input s ht).inWindow h

/-- A halted accepting round has an accepting tree in the window if its finalizer fits. -/
theorem acceptsInWindow_boundaryCfg_of_halted (s : σ) (hh : M.halted s = true)
    (ha : M.accept s = true) (g : Option Bool) {t r : ℕ}
    (ht : TransformsInSpace R.F (fun inp ws => inp = input ∧ ws = R.boundary s false)
      (fun _ _ _ e => e = [M.accept s]) t r) :
    R.atm.AcceptsInWindow r (R.boundaryCfg M input s g) := by
  obtain ⟨_, h⟩ := R.finishPhase M input s hh g ht
  exact h.inWindow (.halt (by simp [wordsCfg, mem_window]) rfl (by simpa [wordsCfg] using ha))

/-- A selected move preserves the accepting window if its pass and the successor's accepting
tree fit. This lemma does not drop the other move at a universal state: the caller must use it
for both choices there. -/
theorem acceptsInWindow_next_boundaryCfg (s : σ) (hh : M.halted s = false)
    (g : Option Bool) (b : Bool) {t r : ℕ}
    (ht : TransformsInSpace (R.P b) (fun inp ws => inp = input ∧ ws = R.boundary s true)
      (fun _ _ ws' e => ws' = R.boundary (M.step input s b) (!M.halted (M.step input s b)) ∧ e = [])
      t r)
    (h : R.atm.AcceptsInWindow r
      (R.boundaryCfg M input (M.step input s b) (Native.nextGuess g b))) :
    R.atm.AcceptsInWindow r (R.atm.next b (R.boundaryCfg M input s g)) := by
  rw [R.next_choose M input s hh]
  exact (R.passPhase M input s b true (Native.nextGuess g b) ht).inWindow h

/-- The boundary of a live round has the player recorded in the guess register. Every child
that player requires must have its own accepting tree in the same window. -/
theorem acceptsInWindow_boundaryCfg_of_live (s : σ) (hh : M.halted s = false)
    (g : Option Bool) {r : ℕ}
    (h : if g = some true then
      ∀ b, R.atm.AcceptsInWindow r (R.atm.next b (R.boundaryCfg M input s g))
      else ∃ b, R.atm.AcceptsInWindow r (R.atm.next b (R.boundaryCfg M input s g))) :
    R.atm.AcceptsInWindow r (R.boundaryCfg M input s g) := by
  have hs : (R.boundaryCfg M input s g).state = some (.choose, g) := by simp [boundaryCfg, hh]
  have hw (i : Fin R.k) : (R.boundaryCfg M input s g).workTapePos i ∈ window r := by
    simp [boundaryCfg, wordsCfg, mem_window]
  by_cases hg : g = some true
  · subst g
    exact .forallChoice hw hs rfl (by simpa only [↓reduceIte] using h)
  · rw [ite_eq_right hg] at h
    obtain ⟨b, hb⟩ := h
    have hu : R.atm.universal (.choose, g) = false := by
      rcases g with _ | _ | _ <;> first | rfl | exact absurd rfl hg
    exact .existsChoice b hw hs hu hb

end RoutineTables

end Turing.NondeterministicQueryMachine

end
