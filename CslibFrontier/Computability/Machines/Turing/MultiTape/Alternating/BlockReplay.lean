/-
Copyright (c) 2026 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.GuessVerify
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict

/-!
# Whole-phase replay of alternating machines

A replay word supplies moves for just one polarity. Once the source machine halts or reaches
the other polarity, the rest of that word is ignored. The next word is for the other polarity.
To realize this on a deterministic machine, frame each word. The frame markers tell a fixed
finite transition table which coins are data and where to change polarity. Deterministic
saved-coin replay of this table then computes the verdict.

## Main definitions

* `Turing.MultiTapeATM.switchCount`: label changes along a branch prefix, optionally including
  the change from an incoming polarity.
* `Turing.MultiTapeATM.replayPhase`, `Turing.MultiTapeATM.replayBlocks`: replay one word or a
  sequence of equally wide words.
* `Turing.MultiTapeATM.blockGameVerifier`: the Boolean verdict of block replay.

## Main results

* `Turing.MultiTapeATM.replayPhase_spec`: a sufficiently long word reaches a halt or a switch,
  preserving a bound on all continuations.
* `Turing.MultiTapeATM.computableInPolyTime_blockGameVerifier`: the block replay verdict is
  computable in native polynomial time for a fixed number of blocks of computable unary width.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, January 2007
  draft, Claim 5.11][AroraBarak07]
-/

public section

namespace Turing.MultiTapeATM

open Cslib.Encoding MultiTapeTM

variable {k : ℕ} {Symbol State : Type} {input : List Symbol}
  (atm : MultiTapeATM k Symbol State)

/-- Count switches along a prefix starting at `c`, including a switch from the incoming polarity
`u` to the label at `c` if they differ. Start with the initial state's own label to count just
changes of label along a branch. A halted state adds no switch. A transition counts even when
both moves would take it. As in `universal`, `true` is the universal polarity. -/
@[expose] noncomputable def switchCount (atm : MultiTapeATM k Symbol State) :
    Bool → List Bool → Cfg k Symbol State input → ℕ
  | u, [], c =>
    match c.state with
    | none => 0
    | some q => if atm.universal q = u then 0 else 1
  | u, b :: w, c =>
    match c.state with
    | none => 0
    | some q => (if atm.universal q = u then 0 else 1) +
      switchCount atm (atm.universal q) w (atm.next b c)

/-- Replay the moves in `coins` up to the first halt or transition to a state of the other
polarity. Subsequent moves in this word do not change the configuration. -/
@[expose] noncomputable def replayPhase (atm : MultiTapeATM k Symbol State) (u : Bool) :
    List Bool → Cfg k Symbol State input → Cfg k Symbol State input
  | [], c => c
  | b :: w, c =>
    replayPhase atm u w (if c.state.map atm.universal = some u then atm.next b c else c)

/-- A word addressed to the wrong polarity (or to a halted configuration) takes no steps. -/
theorem replayPhase_of_stopped (u : Bool) {c : Cfg k Symbol State input}
    (h : c.state.map atm.universal ≠ some u) (w : List Bool) :
    atm.replayPhase u w c = c := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [replayPhase, ite_eq_right h, ih]

/-- A long enough word runs to the next change of polarity or halt. At that endpoint, every
continuation still halts within the original time bound, and the same switch bound holds when
counted from the incoming polarity `u` (so a change at the endpoint is included). -/
theorem replayPhase_spec (u : Bool) {t r : ℕ} {c : Cfg k Symbol State input} {w : List Bool}
    (ht : atm.HaltsWithin t c) (hs : ∀ coins, atm.switchCount u coins c ≤ r)
    (hw : t ≤ w.length) :
    let d := atm.replayPhase u w c
    d.state.map atm.universal ≠ some u ∧ atm.HaltsWithin t d ∧
      ∀ coins, atm.switchCount u coins d ≤ r := by
  induction t generalizing c w with
  | zero =>
    have h : c.state.map atm.universal ≠ some u := by
      rw [haltsWithin_zero.mp ht]
      simp
    rw [atm.replayPhase_of_stopped u h w]
    exact ⟨h, ht, hs⟩
  | succ t ih =>
    by_cases h : c.state.map atm.universal = some u
    · have hne : c.state ≠ none := by
        intro hz
        simp [hz] at h
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
      have hu : atm.universal q = u := by
        simpa only [hq, Option.map_some, Option.some.injEq] using h
      cases w with
      | nil => simp at hw
      | cons b w =>
        have hs' (coins : List Bool) : atm.switchCount u coins (atm.next b c) ≤ r := by
          simpa only [switchCount, hq, hu, ↓reduceIte, Nat.zero_add] using hs (b :: coins)
        have hw' : t ≤ w.length :=
          Nat.le_of_succ_le_succ (by simpa only [List.length_cons] using hw)
        obtain ⟨hstop, htime, hsw⟩ := ih (w := w) (haltsWithin_succ.mp ht b) hs' hw'
        simp only [replayPhase, ite_eq_left h]
        exact ⟨hstop, htime.mono (Nat.le_succ t), hsw⟩
    · rw [atm.replayPhase_of_stopped u h w]
      exact ⟨h, ht, hs⟩

/-- Replay `blocks` consecutive words of length `width`, alternating the expected polarity
starting at `u`. -/
@[expose] noncomputable def replayBlocks (atm : MultiTapeATM k Symbol State) (width : ℕ) :
    ℕ → Bool → List Bool → Cfg k Symbol State input → Cfg k Symbol State input
  | 0, _, _, c => c
  | i + 1, u, w, c =>
    replayBlocks atm width i (!u) (w.drop width) (atm.replayPhase u (w.take width) c)

/-- A halted configuration ignores all later words, regardless of their polarity. -/
theorem replayBlocks_of_halted (width blocks : ℕ) (u : Bool) (w : List Bool)
    {c : Cfg k Symbol State input} (h : c.state = none) :
    atm.replayBlocks width blocks u w c = c := by
  induction blocks generalizing u w with
  | zero => rfl
  | succ i ih =>
    rw [replayBlocks, atm.replayPhase_of_stopped u (by simp [h]), ih]

section Verifier

variable (source : MultiTapeATM k Bool State)

private structure ReplayState (State : Type) where
  machineState : State
  universal : Bool
  dataCell : Bool

private instance [Finite State] : Finite (ReplayState State) :=
  Finite.of_injective (fun s : ReplayState State => (s.machineState, s.universal, s.dataCell))
    (by
      intro s t h
      exact congrArg (fun p : State × Bool × Bool => ReplayState.mk p.1 p.2.1 p.2.2) h)

private def idle (s : ReplayState State) : Action k Bool (ReplayState State) :=
  ⟨0, fun _ => (none, 0), none, some s⟩

private def replayAction (s : ReplayState State) (x : Option Bool)
    (work : Fin k → Option Bool) (b : Bool) : Action k Bool (ReplayState State) :=
  if s.dataCell then
    if source.universal s.machineState = s.universal then
      let a := source.action s.machineState x work b
      ⟨a.inputTape, a.workTapes, a.output, a.state.map (fun q => ⟨q, s.universal, false⟩)⟩
    else idle { s with dataCell := false }
  else if b then idle { s with dataCell := true }
  else idle { s with universal := !s.universal }

private def replayTable : MultiTapePTM k Bool (ReplayState State) where
  initial := ⟨source.toPTM.initial, source.universal source.toPTM.initial, false⟩
  tr s x work _ b := MultiTapeMachine.Action.emptyOracleEquiv.symm (replayAction source s x work b)

variable {x : List Bool}

private def replayCfg (u dataCell : Bool) (c : Cfg k Bool State x) :
    Cfg k Bool (ReplayState State) x :=
  c.mapState (Option.map fun q => ⟨q, u, dataCell⟩)

private theorem step_replayTable {c : Cfg k Bool (ReplayState State) x}
    {s : ReplayState State} (h : c.state = some s) (b : Bool) :
    ((replayTable source).withCoin b).toTM.step c =
      (replayAction source s c.inputSymbol c.workTapeSymbols b).apply c := by
  rw [MultiTapeTM.step_of_state h, MultiTapeMachine.toTM, MultiTapeTM.tr_ofTr]
  rfl

private theorem step_replayMarker (u marker : Bool) (c : Cfg k Bool State x) :
    ((replayTable source).withCoin marker).toTM.step (replayCfg u false c) =
      replayCfg (if marker then u else !u) marker c := by
  cases h : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt (by simp [replayCfg, h])]
    simp [replayCfg, Cfg.mapState, h]
  | some q =>
    rw [step_replayTable source (s := ⟨q, u, false⟩) (by simp [replayCfg, h])]
    cases marker <;>
      simp [replayAction, idle, Action.apply, replayCfg, Cfg.mapState, h, moveInputPos_zero]

private theorem step_replayData (u b : Bool) (c : Cfg k Bool State x) :
    ((replayTable source).withCoin b).toTM.step (replayCfg u true c) =
      replayCfg u false (if c.state.map source.universal = some u then source.next b c else c) := by
  cases h : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt (by simp [replayCfg, h])]
    simp [replayCfg, Cfg.mapState, h]
  | some q =>
    rw [step_replayTable source (s := ⟨q, u, true⟩) (by simp [replayCfg, h])]
    by_cases hu : source.universal q = u
    · rw [ite_eq_left (by simp [hu]), source.next_of_state h]
      simp only [replayAction, hu, ↓reduceIte]
      rfl
    · simp [replayAction, idle, Action.apply, replayCfg, Cfg.mapState, h, hu, moveInputPos_zero]

private theorem stepCoins_delimit (u : Bool) (w more : List Bool) (c : Cfg k Bool State x) :
    (replayTable source).stepCoins (delimit w ++ more) (replayCfg u false c) =
      (replayTable source).stepCoins more (replayCfg (!u) false (source.replayPhase u w c)) := by
  induction w generalizing c with
  | nil =>
    simp only [delimit_nil, List.singleton_append, MultiTapePTM.stepCoins_cons,
      step_replayMarker, replayPhase]
    rfl
  | cons b w ih =>
    simp only [delimit_cons, List.cons_append, MultiTapePTM.stepCoins_cons,
      step_replayMarker, step_replayData, replayPhase, ↓reduceIte]
    exact ih _

private def framedBlocks (width : ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | i + 1, w => delimit (w.take width) ++ framedBlocks width i (w.drop width)

private theorem replayTable_output (width blocks : ℕ) (u : Bool) (w : List Bool)
    (c : Cfg k Bool State x) :
    ((replayTable source).stepCoins (framedBlocks width blocks w) (replayCfg u false c)).output =
      (source.replayBlocks width blocks u w c).output := by
  induction blocks generalizing u w c with
  | zero => rfl
  | succ i ih =>
    rw [framedBlocks, stepCoins_delimit, ih, replayBlocks]

private theorem computableInPolyTime_framedBlocks {γ : Type} {enc : γ ↪ List Bool}
    {width : γ → ℕ} (hwidth : ComputableInPolyTime width enc encUnary)
    (blocks : ℕ) {W : γ → List Bool} (hW : ComputableInPolyTime W enc encBits) :
    ComputableInPolyTime (fun a => framedBlocks (width a) blocks (W a)) enc encBits := by
  induction blocks generalizing W with
  | zero => exact .const []
  | succ i ih =>
    have htake := hW.bitsTakeWithInput hwidth
    have hdel : ComputableInPolyTime (fun a => delimit ((W a).take (width a))) enc encBits :=
      (htake.prod (ComputableInPolyTime.const ([] : List Bool) (encOut := encBits))).of_enc_eq
        (fun _ => by simp only [MultiTapeTM.encProd_apply, MultiTapeTM.encBits_apply,
          List.append_nil])
    exact hdel.bitsAppend (ih (hW.bitsDropWithInput hwidth))

/-- Replay the specified blocks starting at the initial configuration and return whether the
resulting output is `[true]`. The acceptance theorem concerns transcripts under a time and switch
bound, not arbitrary short transcripts. -/
@[expose] noncomputable def blockGameVerifier {α : Type} (enc : α ↪ List Bool)
    (blocks : ℕ) (width : α → ℕ) (z : α × List Bool) : Bool :=
  decide ((source.replayBlocks (width z.1) blocks (source.universal source.toPTM.initial)
    z.2 (source.toPTM.toNTM.initCfg (enc z.1))).output = [true])

/-- The native deterministic polynomial-time verifier uses a fixed table with frame markers,
then applies the saved-coin replay certificate. The block width is computed in unary. -/
theorem computableInPolyTime_blockGameVerifier [Finite State] {α : Type} (enc : α ↪ List Bool)
    (blocks : ℕ) {width : α → ℕ} (hwidth : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (source.blockGameVerifier enc blocks width) (encProd enc encBits)
      encBool := by
  have hfst := ComputableInPolyTime.fst enc encBits
  have hsnd := ComputableInPolyTime.snd enc encBits
  have hframe := computableInPolyTime_framedBlocks (hwidth.comp hfst) blocks hsnd
  have hV := (MultiTapePTM.computableInPolyTime_decide_runClosedCoins (enc := enc)
    (replayTable source)).comp (hfst.prod hframe)
  convert hV using 1
  funext z
  have hinit : ((replayTable source).initialConfig (enc z.1)).tapes =
      replayCfg (source.universal source.toPTM.initial) false
        (source.toPTM.toNTM.initCfg (enc z.1)) := rfl
  simp only [Function.comp_apply, blockGameVerifier, MultiTapePTM.runClosedCoins,
    MultiTapePTM.tapes_runClosedConfigFromCoins, hinit, replayTable_output]

end Verifier

end Turing.MultiTapeATM
