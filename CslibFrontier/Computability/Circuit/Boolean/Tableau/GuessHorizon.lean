/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Tableau.LocalValueGame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Tactic.EncLen

/-!
# Guessing the horizon of the local tableau game

This is the abstract query-machine step of
[Chandra, Kozen and Stockmeyer, Theorem 3.4][ChandraKozenStockmeyer1981], not the native
alternating-space simulation. Instead of computing a time bound, the existential player starts
a binary counter at `n + 1`, where `n` is the input length, and chooses when to stop incrementing.
On stopping at `T` the machine plays the ordinary local tableau game for the claim that the
deterministic machine has output `[true]` by step `T`. The initial offset ensures the tableau's
condition `n < 2 * T`, including for the empty input.

The deterministic machine's output at every horizon is a prefix of its final singleton verdict,
so stopping early cannot turn a rejection into acceptance. On a positive input the existential
player can stop at the larger of `n + 1` and the deterministic deadline. The resulting accepting
proof fits an encoding-size bound at every selected node, including both children of universal
nodes. `Turing.AlternatingQueryMachine.restrict` rejects oversized states in the proof; the
original machine does not compute the bound. The native compiler
(`Turing.AlternatingQueryMachine.exists_acceptingWindowCompiler`) transports this proof to a
bounded accepting tree of the compiled machine. A branch of the original machine can keep
incrementing forever, so there is no all-path space or halting assertion.

## Main definitions

* `Cslib.Circuits.Boolean.Tableau.ValueGame.HorizonState`: a counter or a local game state.
* `Cslib.Circuits.Boolean.Tableau.ValueGame.horizonStart`: the starting state for a given input
  length.
* `Cslib.Circuits.Boolean.Tableau.ValueGame.horizonMachine`: guesses a horizon and plays the game.

## Main results

* `Cslib.Circuits.Boolean.Tableau.ValueGame.accepts_horizonMachine_iff`: exact acceptance for a
  deterministic machine computing a singleton verdict.
* `Cslib.Circuits.Boolean.Tableau.ValueGame.exists_accepts_horizonMachineWithin`: a positive
  input has a bounded accepting proof.
* `Cslib.Circuits.Boolean.Tableau.ValueGame.horizonInit_inSpace`: the initializer in logarithmic
  space.
* `Cslib.Circuits.Boolean.Tableau.ValueGame.horizonNext_inSpace` and its neighbours: the callbacks
  in space linear in their encoded arguments.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

public section

namespace Cslib.Circuits.Boolean.Tableau.ValueGame

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeATM WordGame

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  {tm : MultiTapeTM k Bool State}

/-- The two phases of the horizon-guessing game. -/
inductive HorizonState where
  /-- The input length and the current candidate horizon. -/
  | guess (length horizon : ℕ)
  /-- A local tableau claim, with its truth value if already decided. -/
  | check (game : LocalClaim × Option Bool)

/-- A phase tag followed by either the two binary naturals or the ordinary local game state. -/
enc_inductive encHorizonState : HorizonState where
  | guess : encNat, encNat
  | check : encLocalState

attribute [nolint defsWithUnderscore] encHorizonState_toSum encHorizonState_elim

private noncomputable abbrev checkGame (tm : MultiTapeTM k Bool State) :=
  localMachine tm ⟨0, 0, 0, true⟩

private noncomputable def outputClaim (k : ℕ) (State : Type) [Fintype State] (n T : ℕ) :
    LocalClaim :=
  ⟨n, T, outWire k State n T, true⟩

/-- Start the binary counter at one more than the input length. -/
def horizonStart (n : ℕ) : HorizonState := .guess n (n + 1)

/-- In the counter phase, the existential player chooses `true` to increment or `false` to
start the output-true claim, ignoring the query answer. The check phase uses the ordinary
local-game callbacks. The machine has a fixed placeholder `init`; start on input `x` explicitly
at `horizonStart x.length`. -/
noncomputable def horizonMachine (tm : MultiTapeTM k Bool State) :
    AlternatingQueryMachine HorizonState where
  init := .guess 0 1
  query
    | .guess length _ => length
    | .check s => (checkGame tm).query s
  next
    | (.guess length T, _, true) => .guess length (T + 1)
    | (.guess length T, _, false) => .check (outputClaim k State length T, none)
    | (.check s, r, b) => .check ((checkGame tm).next (s, r, b))
  halted
    | .guess .. => false
    | .check s => (checkGame tm).halted s
  accept
    | .guess .. => false
    | .check s => (checkGame tm).accept s
  universal
    | .guess .. => false
    | .check s => (checkGame tm).universal s

private theorem step_horizonMachine_check (x : List Bool) (s : LocalClaim × Option Bool)
    (b : Bool) :
    (horizonMachine tm).step x (.check s) b = .check ((checkGame tm).step x s b) := by
  change (if (checkGame tm).halted s then HorizonState.check s
    else HorizonState.check ((checkGame tm).next (s, (checkGame tm).read x s, b))) =
      HorizonState.check ((checkGame tm).step x s b)
  cases h : (checkGame tm).halted s <;>
    simp only [NondeterministicQueryMachine.step, h, Bool.false_eq_true, ↓reduceIte]

private def horizonAcceptance (tm : MultiTapeTM k Bool State) (x : List Bool) :
    HorizonState → Prop
  | .guess length T => ∃ U ≥ T, (checkGame tm).AcceptsFrom x (outputClaim k State length U, none)
  | .check s => (checkGame tm).AcceptsFrom x s

private theorem acceptsFrom_horizonMachine_forward (x : List Bool) {s : HorizonState}
    (h : (horizonMachine tm).AcceptsFrom x s) : horizonAcceptance tm x s := by
  induction h with
  | @halt s hh ha =>
    cases s with
    | guess => simp only [horizonMachine, Bool.false_eq_true] at hh
    | check s => exact .halt hh ha
  | @existsChoice s b hh hu _ ih =>
    cases s with
    | guess length T =>
      cases b with
      | false => exact ⟨T, le_rfl, ih⟩
      | true =>
        change ∃ U ≥ T + 1,
          (checkGame tm).AcceptsFrom x (outputClaim k State length U, none) at ih
        obtain ⟨U, hU, h⟩ := ih
        exact ⟨U, (Nat.le_succ T).trans hU, h⟩
    | check s =>
      refine .existsChoice b hh hu ?_
      simpa only [step_horizonMachine_check, horizonAcceptance] using ih
  | @forallChoice s hh hu _ ih =>
    cases s with
    | guess => simp only [horizonMachine, Bool.false_eq_true] at hu
    | check s =>
      refine .forallChoice hh hu fun b => ?_
      simpa only [step_horizonMachine_check, horizonAcceptance] using ih b

private theorem acceptsFrom_horizonMachine_check (x : List Bool)
    {s : LocalClaim × Option Bool} (h : (checkGame tm).AcceptsFrom x s) :
    (horizonMachine tm).AcceptsFrom x (.check s) := by
  induction h with
  | halt hh ha => exact .halt hh ha
  | existsChoice b hh hu _ ih =>
    refine .existsChoice b hh hu ?_
    rwa [step_horizonMachine_check]
  | forallChoice hh hu _ ih =>
    refine .forallChoice hh hu fun b => ?_
    rw [step_horizonMachine_check]
    exact ih b

private theorem acceptsFrom_horizonMachine_guess_add (n : ℕ) (x : List Bool) (T d : ℕ)
    (h : (checkGame tm).AcceptsFrom x (outputClaim k State n (T + d), none)) :
    (horizonMachine tm).AcceptsFrom x (.guess n T) := by
  induction d generalizing T with
  | zero => exact .existsChoice false rfl rfl (acceptsFrom_horizonMachine_check x h)
  | succ d ih =>
    refine .existsChoice true rfl rfl ?_
    change (horizonMachine tm).AcceptsFrom x (.guess n (T + 1))
    exact ih (T + 1) (by rwa [show T + 1 + d = T + (d + 1) by omega])

private theorem acceptsFrom_checkGame_output_iff {x : List Bool} {T : ℕ} (hn : x.length < 2 * T) :
    (checkGame tm).AcceptsFrom x (outputClaim k State x.length T, none) ↔
      (tm.runFrom (tm.initCfg x) T).output = [true] :=
  (acceptsFrom_localMachine_iff (tm := tm) ⟨0, 0, 0, true⟩ x T _ (outWire_lt _ _) true).trans
    ((wins_position_outWire_iff (encLocal x) hn).trans OutView.ofList_eq_one_iff)

/-- From `horizonStart x.length`, the guessing machine accepts exactly when some horizon at
least `x.length + 1` sees the deterministic machine's output equal to `[true]`. -/
private theorem accepts_horizonMachine_iff_exists (x : List Bool) :
    (horizonMachine tm).AcceptsFrom x (horizonStart x.length) ↔
      ∃ T ≥ x.length + 1, (tm.runFrom (tm.initCfg x) T).output = [true] := by
  change (horizonMachine tm).AcceptsFrom x (.guess x.length (x.length + 1)) ↔ _
  constructor
  · intro h
    obtain ⟨T, hT, hwin⟩ := acceptsFrom_horizonMachine_forward x h
    have hn : x.length < 2 * T := by omega
    exact ⟨T, hT, (acceptsFrom_checkGame_output_iff hn).mp hwin⟩
  · rintro ⟨T, hT, hout⟩
    have hn : x.length < 2 * T := by omega
    have hwin := (acceptsFrom_checkGame_output_iff (tm := tm) hn).mpr hout
    apply acceptsFrom_horizonMachine_guess_add (d := T - (x.length + 1))
    rwa [Nat.add_sub_cancel' hT]

/-- For a deterministic machine computing a singleton verdict by `deadline`, the query machine
accepts from `horizonStart x.length` exactly when that verdict is `true`. This does not compile
a native alternating machine or impose a bound on all branches. -/
theorem accepts_horizonMachine_iff {x : List Bool} {verdict : Bool} {deadline work : ℕ}
    (h : tm.ComputesInTimeAndSpace x [verdict] deadline work) :
    (horizonMachine tm).AcceptsFrom x (horizonStart x.length) ↔ verdict = true := by
  rw [accepts_horizonMachine_iff_exists]
  constructor
  · rintro ⟨T, _, hout⟩
    have hp := h.output_runFrom_prefix T
    rw [hout] at hp
    exact (List.singleton_inj.mp (hp.eq_of_length rfl)).symm
  · rintro rfl
    exact ⟨max (x.length + 1) deadline, le_max_left _ _, (h.runFrom_of_le (le_max_right _ _)).2⟩

private theorem replay_horizonMachine_check (x : List Bool) (choices : List Bool)
    (s : LocalClaim × Option Bool) :
    (horizonMachine tm).replay x choices (.check s) =
      .check ((checkGame tm).replay x choices s) := by
  induction choices generalizing s with
  | nil => rfl
  | cons b choices ih =>
    rw [NondeterministicQueryMachine.replay_cons, step_horizonMachine_check, ih,
      NondeterministicQueryMachine.replay_cons]

/-- If the counter starts at `n + 1` and stays at most `H` up to the first stop choice (or the
end of the replay), the reached state has at most `8 * Nat.size n + 12 * Nat.size H + c` bits.
After the stop, the remaining choices are unrestricted: they only replay the local tableau game
at the chosen horizon. -/
private theorem exists_length_le_of_replay_horizonMachine :
    ∃ c, ∀ (x : List Bool) (H : ℕ) (choices : List Bool),
      x.length + 1 + (choices.takeWhile id).length ≤ H →
      (encHorizonState ((horizonMachine tm).replay x choices (horizonStart x.length))).length ≤
        8 * Nat.size x.length + 12 * Nat.size H + c := by
  obtain ⟨c, hc⟩ := exists_length_le_of_replay_localMachine (tm := tm)
  refine ⟨c + 3, fun x H choices => ?_⟩
  suffices h : ∀ T, T + (choices.takeWhile id).length ≤ H →
      (encHorizonState
        ((horizonMachine tm).replay x choices (.guess x.length T))).length ≤
          8 * Nat.size x.length + 12 * Nat.size H + (c + 3) by
    exact h (x.length + 1)
  have hlen (n : ℕ) : (encNat n).length = Nat.size n := by
    rw [encNat_apply, Nat.size_eq_bits_len]
  induction choices with
  | nil =>
    intro T hT
    have hs := Nat.size_le_size (show T ≤ H from by simpa using hT)
    rw [NondeterministicQueryMachine.replay_nil]
    enc_len [encHorizonState_apply, encHorizonState_toSum, hlen x.length, hlen T]
  | cons b choices ih =>
    intro T hT
    rw [NondeterministicQueryMachine.replay_cons]
    cases b with
    | false =>
      change (encHorizonState ((horizonMachine tm).replay x choices
        (.check (outputClaim k State x.length T, none)))).length ≤ _
      rw [replay_horizonMachine_check]
      have hs := Nat.size_le_size (show T ≤ H from by simpa using hT)
      have hlocal := hc ⟨0, 0, 0, true⟩ x T _ true choices (outWire_lt _ _)
      change (encLocalState ((checkGame tm).replay x choices
        (outputClaim k State x.length T, none))).length ≤ _ at hlocal
      simp only [encHorizonState_apply, encHorizonState_toSum, encSum_inr, List.length_cons]
      omega
    | true =>
      apply ih (T + 1)
      simp only [List.takeWhile_cons, id_eq, ↓reduceIte, List.length_cons] at hT
      omega

section BoundedAcceptance

private theorem replay_horizonMachine_increment (n : ℕ) (x : List Bool) (T d : ℕ) :
    (horizonMachine tm).replay x (List.replicate d true) (.guess n T) = .guess n (T + d) := by
  induction d generalizing T with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ, NondeterministicQueryMachine.replay_cons]
    change (horizonMachine tm).replay x (List.replicate d true) (.guess n (T + 1)) = _
    rw [ih, show T + 1 + d = T + (d + 1) by omega]

private theorem length_takeWhile_horizon_prefix (d : ℕ) (choices : List Bool) :
    ((List.replicate d true ++ choices).takeWhile id).length =
      d + (choices.takeWhile id).length := by
  have hp : ∀ b ∈ List.replicate d true, id b = true :=
    fun _ hb => List.eq_of_mem_replicate hb
  rw [List.takeWhile_append_of_pos hp, List.length_append, List.length_replicate]

/-- A positive native input has an accepting proof with every selected query state bounded by
`8 * Nat.size n + 12 * Nat.size (max (n + 1) deadline) + c` encoded bits. The existential prefix
stops at that maximum; both children of every universal local-game node are retained. The
deadline and budget are proof parameters, not quantities computed by the original query machine. -/
theorem exists_accepts_horizonMachineWithin :
    ∃ c, ∀ {x : List Bool} {deadline work : ℕ},
      tm.ComputesInTimeAndSpace x [true] deadline work →
      ((horizonMachine tm).restrict (fun s => (encHorizonState s).length ≤
        8 * Nat.size x.length + 12 * Nat.size (max (x.length + 1) deadline) + c)).AcceptsFrom
        x (horizonStart x.length) := by
  obtain ⟨c, hc⟩ := exists_length_le_of_replay_horizonMachine (tm := tm)
  refine ⟨c, ?_⟩
  intro x deadline work h
  let n := x.length
  let H := max (n + 1) deadline
  let B := 8 * Nat.size n + 12 * Nat.size H + c
  let d := H - (n + 1)
  let cs : LocalClaim × Option Bool := (outputClaim k State n H, none)
  let M := horizonMachine tm
  let fits (s : HorizonState) := (encHorizonState s).length ≤ B
  let W := M.restrict fits
  have hnH : n + 1 ≤ H := le_max_left _ _
  have hd : n + 1 + d = H := Nat.add_sub_cancel' hnH
  have hprefix (j : ℕ) :
      M.replay x (List.replicate j true) (horizonStart n) = .guess n (n + 1 + j) :=
    replay_horizonMachine_increment n x (n + 1) j
  have hguess (j : ℕ) (hj : j ≤ d) :
      (encHorizonState (.guess n (n + 1 + j))).length ≤ B := by
    rw [← hprefix j]
    apply hc x H
    rw [← List.append_nil (List.replicate j true), length_takeWhile_horizon_prefix]
    change n + 1 + (j + 0) ≤ H
    omega
  have hstop (choices : List Bool) :
      M.replay x (List.replicate d true ++ false :: choices) (horizonStart n) =
        M.replay x choices (.check cs) := by
    change M.replay x (List.replicate d true ++ false :: choices) (.guess n (n + 1)) = _
    rw [NondeterministicQueryMachine.replay_append, replay_horizonMachine_increment, hd,
      NondeterministicQueryMachine.replay_cons]
    rfl
  have hn : x.length < 2 * H := by
    change n < 2 * H
    omega
  have hgame : (checkGame tm).AcceptsFrom x cs :=
    (acceptsFrom_checkGame_output_iff (tm := tm) hn).mpr (h.runFrom_of_le (le_max_right _ _)).2
  have hcheck : W.AcceptsFrom x (.check cs) := by
    apply (acceptsFrom_horizonMachine_check x hgame).restrict_of_replay (p := fits)
    intro choices
    change (encHorizonState (M.replay x choices (.check cs))).length ≤ B
    rw [← hstop choices]
    apply hc x H
    rw [length_takeWhile_horizon_prefix]
    change n + 1 + (d + 0) ≤ H
    omega
  refine Nat.decreasingInduction (motive := fun j _ => W.AcceptsFrom x (.guess n (n + 1 + j)))
    (fun j hj ih => ?_) ?_ (Nat.zero_le d)
  · refine (M.acceptsFrom_restrict_iff x fits).mpr ⟨hguess j hj.le, true, ?_⟩
    change W.AcceptsFrom x (.guess n (n + 1 + j + 1))
    rwa [Nat.add_assoc]
  · refine (M.acceptsFrom_restrict_iff x fits).mpr ⟨hguess d le_rfl, false, ?_⟩
    change W.AcceptsFrom x (.check (outputClaim k State n (n + 1 + d), none))
    rwa [hd]

end BoundedAcceptance

section CallbackSpace

open ComputableInSpaceWithOutput
open NondeterministicQueryMachine (encReadChoice)

private theorem horizonCases_inSpace {β : Type} {encB : β ↪ List Bool} {f : HorizonState → β}
    (hg : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => f (.guess p.1 p.2))
      (encProd encNat encNat) encB fun p => (encProd encNat encNat p).length)
    (hc : ComputableInSpaceWithOutput (fun s => f (.check s)) encLocalState encB
      fun s => (encLocalState s).length) :
    ComputableInSpaceWithOutput f encHorizonState encB fun s => (encHorizonState s).length :=
  ((sumElim hg hc).of_encIn_eq encHorizonState_toSum encHorizonState_apply).of_enc_eq fun s => by
    cases s <;> rfl

/-- Reading the input length and initializing the binary counter takes logarithmic space, including
on the empty input. -/
theorem horizonInit_inSpace {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput (fun a => horizonStart (enc a).length)
      enc encHorizonState fun a => Nat.log2 (enc a).length + 1 := by
  have hn := inputLength_inSpace enc
  exact (encHorizonState_guess_inSpace hn (budget_natSucc hn)).weaken (.add (.refl _) (.refl _))

/-- The horizon machine's query index is computed in space linear in its encoded state. -/
theorem horizonQuery_inSpace :
    ComputableInSpaceWithOutput (horizonMachine tm).query encHorizonState encNat
      fun s => (encHorizonState s).length :=
  horizonCases_inSpace (f := (horizonMachine tm).query) (fst encNat encNat)
    (localQuery_inSpace (tm := tm) (lc₀ := ⟨0, 0, 0, true⟩))

/-- The horizon machine's halting test is computed in space linear in its encoded state. -/
theorem horizonHalted_inSpace :
    ComputableInSpaceWithOutput (horizonMachine tm).halted encHorizonState encBool
      fun s => (encHorizonState s).length :=
  horizonCases_inSpace (f := (horizonMachine tm).halted) (budget_const false)
    (localHalted_inSpace (tm := tm) (lc₀ := ⟨0, 0, 0, true⟩))

/-- The horizon machine's terminal verdict is computed in space linear in its encoded state. -/
theorem horizonAccept_inSpace :
    ComputableInSpaceWithOutput (horizonMachine tm).accept encHorizonState encBool
      fun s => (encHorizonState s).length :=
  horizonCases_inSpace (f := (horizonMachine tm).accept) (budget_const false)
    (localAccept_inSpace (tm := tm) (lc₀ := ⟨0, 0, 0, true⟩))

/-- The horizon machine's player bit is computed in space linear in its encoded state. -/
theorem horizonUniversal_inSpace :
    ComputableInSpaceWithOutput (horizonMachine tm).universal encHorizonState encBool
      fun s => (encHorizonState s).length :=
  horizonCases_inSpace (f := (horizonMachine tm).universal) (budget_const false)
    (localUniversal_inSpace (tm := tm) (lc₀ := ⟨0, 0, 0, true⟩))

/-- Incrementing the counter, opening a tableau claim, or forwarding the local game's move takes
space linear in the encoded state, read answer and choice. -/
theorem horizonNext_inSpace :
    ComputableInSpaceWithOutput (horizonMachine tm).next
      (encProd encHorizonState encReadChoice) encHorizonState
      fun p => (encProd encHorizonState encReadChoice p).length := by
  let encCounter := encProd encNat encNat
  have hp := fst encCounter encReadChoice
  have hn := fst' hp
  have hT := snd' hp
  have hb := snd' (snd encCounter encReadChoice)
  have hw := outWire_inSpace (k := k) (State := State) hT hn
  have hclaim := encLocalClaim_mk_budget hn hT hw (budget_const true)
  have hinc := (encHorizonState_guess_inSpace hn (budget_natSucc hT)).weaken
    (.add (.refl _) (.refl _))
  have hstop := encHorizonState_check_inSpace
    (budget_prod hclaim (budget_const (encB := encSilentOption encBool) none))
  have hcheck := encHorizonState_check_inSpace (localNext_inSpace (tm := tm)
    (lc₀ := ⟨0, 0, 0, true⟩))
  refine ((sumElimFst (budget_ite hb hinc hstop) hcheck).of_encIn_eq
    (encIn' := encProd encHorizonState encReadChoice)
    (fun p : HorizonState × Option Bool × Bool => (encHorizonState_toSum p.1, p.2))
    fun _ => rfl).of_enc_eq ?_
  rintro ⟨s, r, b⟩
  cases s with
  | guess => cases b <;> rfl
  | check => rfl

end CallbackSpace

end Cslib.Circuits.Boolean.Tableau.ValueGame
