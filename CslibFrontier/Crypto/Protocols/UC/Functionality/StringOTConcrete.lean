/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransferConcrete
public import CslibFrontier.Probability.BitString
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security and sharpness for fixed-length string oblivious transfer

Original library characterizations (no cited quantitative theorem) of the ideal fixed-length string
1-out-of-2 oblivious transfer functionality `fotFixedLen len`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/StringOT.lean`), stated over
`Game.IndistinguishableWithin` and `Game.SuccWithin`.

All experiments run the functionality itself against the dummy adversary, so one program drives
both the honest party ports and the corrupted-party and backdoor ports. By `exec_eq_exec_dummy`
this loses no generality over adversaries. The challenge wrappers of
`CslibFrontier/Crypto/Protocols/UC/ObliviousTransferConcrete.lean` instead restrict the interface
of `fot`; here the corrupted receiver may submit any later choice, and write-once locking of the
first choice is what protects the other message.

* **Call budgets.** The functionality adds no oracle calls: a run costs only the private samples
  of the driving program (`runStringOT_isQueryBounded`).
* **Unselected-message secrecy.** Once a corrupted receiver has chosen `c`, runs with different
  equal-length strings in slot `!c` coincide (`runStringOT_unselected_eq`), giving error `0`
  (`fotFixedLen_unselected_indistinguishableWithin`) and guessing probability at most
  `(2 ^ len κ)⁻¹` (`fotFixedLen_unselected_guess_succWithin`).
* **Choice privacy.** Without an honest-receiver poll after the choice, the two choice bits give
  error `0` for every corruption set (`fotFixedLen_choice_indistinguishableWithin`).
* **Delivery.** Honest completion returns exactly the selected message when both strings have
  length `len κ` and nothing otherwise (`runStringOT_honest`), and no adversary makes the receiver
  accept another message from an honest sender (`fotFixedLen_deliverySound_succWithin`).
* **Sharpness.** One four-call reader attains guessing probability exactly `(2 ^ len κ)⁻¹` on the
  unselected slot and `1` on the selected slot, and advantage `1` on the selected slot; a four-call
  poller attains advantage `1` against choice privacy when polling is allowed.

## Scope and model conventions

All bounds hold in the statistical, static-corruption, pull-port typed UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. They count oracle calls and private samples and
leave local computation unbounded (`#6043`, `#11047`).

The equal-length convention in `stringOTChallenge` is needed: an off-length pair is rejected, and
the backdoor status shows whether the sender's pair was accepted.

## Main definitions

* `Cslib.Crypto.Protocols.UC.StringOTProg`, `Cslib.Crypto.Protocols.UC.runStringOT`: programs
  driving `fotFixedLen len`, and their closed runs.
* `Cslib.Crypto.Protocols.UC.StringOTSenderAdv`, `Cslib.Crypto.Protocols.UC.stringOTSenderProgram`:
  corrupted-receiver experiment with a challenge string in either slot.
* `Cslib.Crypto.Protocols.UC.stringOTSenderGame`, `Cslib.Crypto.Protocols.UC.stringOTGuessGame`:
  left-or-right and uniform-guessing games built on that experiment.
* `Cslib.Crypto.Protocols.UC.StringOTReceiverAdv`,
  `Cslib.Crypto.Protocols.UC.stringOTReceiverGame`: choice-privacy experiment.
* `Cslib.Crypto.Protocols.UC.stringOTReadAdv`, `Cslib.Crypto.Protocols.UC.stringOTPollAdv`:
  explicit sharpness witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.runStringOT_isQueryBounded`: closed runs cost only the driving
  program's private samples.
* `Cslib.Crypto.Protocols.UC.runStringOT_unselected_eq`,
  `Cslib.Crypto.Protocols.UC.fotFixedLen_unselected_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fotFixedLen_unselected_guess_succWithin`: error-`0` unselected-message
  secrecy and `(2 ^ len κ)⁻¹` guessing bound against a corrupted receiver.
* `Cslib.Crypto.Protocols.UC.runStringOT_choice_eq`,
  `Cslib.Crypto.Protocols.UC.fotFixedLen_choice_indistinguishableWithin`: error-`0` choice privacy
  without polling the receiver's honest port.
* `Cslib.Crypto.Protocols.UC.runStringOT_honest`,
  `Cslib.Crypto.Protocols.UC.fotFixedLen_deliverySound_succWithin`: exact honest delivery and
  error-`0` delivery soundness for an honest sender.
* `Cslib.Crypto.Protocols.UC.succProbability_stringOTReadAdv_unselected`,
  `Cslib.Crypto.Protocols.UC.succProbability_stringOTReadAdv_selected`,
  `Cslib.Crypto.Protocols.UC.advantage_stringOTReadDistinguisher_selected`,
  `Cslib.Crypto.Protocols.UC.not_fotFixedLen_selected_indistinguishableWithin`: tightness of the
  guessing bound and necessity of restricting to the unselected slot.
* `Cslib.Crypto.Protocols.UC.advantage_stringOTPollAdv`,
  `Cslib.Crypto.Protocols.UC.not_fotFixedLen_choice_indistinguishableWithin_of_poll`: necessity of
  the no-poll condition for choice privacy.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7:
  ideal 1-out-of-2 oblivious transfer background.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Programs, closed runs, and call budgets -/

/-- Programs driving `fotFixedLen` through the honest party ports and, via the dummy adversary, the
corrupted-party and backdoor ports. -/
abbrev StringOTProg (α : Type) : Type :=
  ProbOracleComp (execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
    (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) α

/-- Closed run of `prog` against `fotFixedLen len` with the dummy adversary and corruption set
`C`. For Boolean programs this is `exec` on the corresponding environment. -/
@[expose] def runStringOT {α : Type} (len : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (prog : StringOTProg α) : ProbComp α :=
  (execMachine (fotFixedLen len).toProtocol (dummyAdversary 2 _ _) κ C).run prog

private def runOT {α : Type} (len : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ) (prog : StringOTProg α)
    (s : FixedLenOTState) : ProbOracleComp OracleSpec.empty (α × FixedLenOTState) :=
  (corruptRouter C ((fotFixedLen len).toProtocol κ C)).runFrom prog s

private theorem runStringOT_eq {α : Type} (len : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (prog : StringOTProg α) :
    runStringOT len C κ prog =
      Machine.closeProgram (runOT len C κ prog { msgLen := len κ } >>= fun p => pure p.1) := by
  have hcomp : runStringOT len C κ prog =
      (corruptRouter C ((fotFixedLen len).toProtocol κ C)).run prog := by
    simp only [runStringOT, execMachine, dummyAdversary, Machine.run_comp, Machine.liftRight_id,
      Machine.link_id]
  rw [hcomp]
  change Machine.closeProgram (ProbOracleComp.sample
    (pure ({ msgLen := len κ } : FixedLenOTState)) >>= fun s =>
      Prod.fst <$> runOT len C κ prog s) = _
  rw [ProbOracleComp.sample_pure, pure_bind, bind_pure_comp]

private theorem runOT_pure {α : Type} (len : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ) (a : α)
    (s : FixedLenOTState) : runOT len C κ (pure a) s = pure (a, s) :=
  Machine.runFrom_pure (corruptRouter C ((fotFixedLen len).toProtocol κ C)) a s

private theorem runOT_bind {α β : Type} (len : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (prog : StringOTProg α) (k : α → StringOTProg β) (s : FixedLenOTState) :
    runOT len C κ (prog >>= k) s =
      runOT len C κ prog s >>= fun p => runOT len C κ (k p.1) p.2 :=
  Machine.runFrom_bind (corruptRouter C ((fotFixedLen len).toProtocol κ C)) prog k s

private theorem runOT_queryParty (len : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ) (i : Fin 2)
    (x : OTInput (List Bool)) (s : FixedLenOTState) :
    runOT len C κ (queryParty i x) s =
      pure (if i ∈ C then (none, s) else fotFixedLenInput i x s) :=
  (Machine.runFrom_query (corruptRouter C ((fotFixedLen len).toProtocol κ C)) _ s).trans
    ((fotFixedLen len).corruptRouter_handle_inl_run_pure κ C (fun _ _ _ => rfl) i x s)

private theorem runOT_party {α : Type} (len : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (i : Fin 2) (x : OTInput (List Bool)) (s : FixedLenOTState)
    (k : Option (OTOutput (List Bool)) → StringOTProg α) :
    runOT len C κ (queryParty i x >>= k) s =
      let p := if i ∈ C then (none, s) else fotFixedLenInput i x s
      runOT len C κ (k p.1) p.2 := by
  rw [runOT_bind, runOT_queryParty, pure_bind]

private theorem runOT_adv {α : Type} (len : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (q : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : FixedLenOTState)
    (k : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply → StringOTProg α) :
    runOT len C κ (queryAdv q >>= k) s =
      let p := routedPure C fotFixedLenInput fotFixedLenBackdoor q s
      runOT len C κ (k p.1) p.2 := by
  have hstep : runOT len C κ (queryAdv q) s =
      pure (routedPure C fotFixedLenInput fotFixedLenBackdoor q s) :=
    (Machine.runFrom_query (corruptRouter C ((fotFixedLen len).toProtocol κ C)) _ s).trans
      ((fotFixedLen len).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl)
        (fun _ _ => rfl) q s)
  rw [runOT_bind, hstep, pure_bind]

/-- A closed run makes at most as many random draws as `prog` makes private samples: party and
adversary queries to `fotFixedLen` are free. -/
theorem runStringOT_isQueryBounded {α : Type} (len : ℕ → ℕ) (C : Finset (Fin 2)) {κ q : ℕ}
    {prog : StringOTProg α}
    (h : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog q) :
    (runStringOT len C κ prog).IsQueryBounded q := by
  have hM := isBounded_routeCorrupt C (fotFixedLen_isBounded len κ C)
  rw [runStringOT_eq]
  refine Machine.isQueryBounded_closeProgram ?_
  rw [bind_pure_comp]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.run_interpret (fun q s' => ?_) h _)
  cases q with
  | inl k =>
    change OracleComp.IsQueryBounded
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s') _
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k))
  | inr j => exact hM.2 j s'

/-! ### Unselected-message secrecy against a corrupted receiver -/

/-- Message pair with `u` in slot `c` and `v` in slot `!c`. -/
@[expose] def otPairAt (c : Bool) (u v : List Bool) : OTMessages (List Bool) :=
  if c then ⟨v, u⟩ else ⟨u, v⟩

@[simp] theorem otPairAt_select (c : Bool) (u v : List Bool) : (otPairAt c u v).select c = u := by
  cases c <;> rfl

@[simp] theorem otPairAt_select_not (c : Bool) (u v : List Bool) :
    (otPairAt c u v).select (!c) = v := by
  cases c <;> rfl

/-- Adversary corrupting the receiver. It fixes a first choice bit, picks the string placed in the
non-challenge slot together with a state, and finishes with arbitrary access to all ports. -/
structure StringOTSenderAdv (σ α : Type) : Type where
  /-- First choice bit submitted by the corrupted receiver. -/
  choice : ℕ → Bool
  /-- Pick the non-challenge string and a state, with access to all ports. -/
  offer : ℕ → StringOTProg (List Bool × σ)
  /-- Produce the output after the honest sender has submitted its pair. -/
  finish : ℕ → σ → StringOTProg α

/-- Corrupted-receiver experiment: submit the choice `c`, run `adv.offer`, let sender `0` submit the
offered string and `challenge st`, and run `adv.finish`. The challenge occupies the unselected slot
`!c` when `hidden = true` and the selected slot `c` otherwise. -/
@[expose] def stringOTSenderProgram {σ α : Type} (hidden : Bool) (adv : StringOTSenderAdv σ α)
    (challenge : σ → List Bool) (κ : ℕ) : StringOTProg α := do
  let _ ← queryAdv (.inl (1, .choose (adv.choice κ)))
  let (known, st) ← adv.offer κ
  let _ ← queryParty 0
    (.send (otPairAt (if hidden then adv.choice κ else !adv.choice κ) known (challenge st)))
  adv.finish κ st

private theorem runOT_intertwine {α β : Type} (len : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (qH : Fin 2 × OTInput (List Bool) → Prop) (R : FixedLenOTState → FixedLenOTState → Prop)
    (hH : ∀ i x s₁ s₂, qH (i, x) → R s₁ s₂ →
      (fotFixedLenInput i x s₁).1 = (fotFixedLenInput i x s₂).1 ∧
        R (fotFixedLenInput i x s₁).2 (fotFixedLenInput i x s₂).2)
    (hC : ∀ i x s₁ s₂, i ∈ C → R s₁ s₂ →
      (fotFixedLenInput i x s₁).1 = (fotFixedLenInput i x s₂).1 ∧
        R (fotFixedLenInput i x s₁).2 (fotFixedLenInput i x s₂).2)
    (hB : ∀ q s₁ s₂, R s₁ s₂ →
      (fotFixedLenBackdoor q s₁).1 = (fotFixedLenBackdoor q s₂).1 ∧
        R (fotFixedLenBackdoor q s₁).2 (fotFixedLenBackdoor q s₂).2)
    (prog : StringOTProg α)
    (hprog : ProbOracleComp.QueriesSatisfy (Sum.elim qH (fun _ => True)) prog)
    {s₁ s₂ : FixedLenOTState} (hs : R s₁ s₂)
    (f g : α × FixedLenOTState → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a t₁ t₂, R t₁ t₂ → f (a, t₁) = g (a, t₂)) :
    (runOT len C κ prog s₁ >>= f) = (runOT len C κ prog s₂ >>= g) :=
  corruptRouter_ideal_runFrom_intertwine_of_pure (fotFixedLen len) (fotFixedLen len) κ C
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    qH (fun _ => True) R (fun i x _ _ _ hq hs => hH i x _ _ hq hs)
    (fun i x _ _ hi _ hs => hC i x _ _ hi hs) (fun q _ _ _ hs => hB q _ _ hs) prog
    (hprog.mono fun q hq => by rcases q with _ | _ <;> exact hq) s₁ s₂ hs f g hfg

private structure OTSlotRel (c : Bool) (s₁ s₂ : FixedLenOTState) : Prop where
  msgLen : s₁.msgLen = s₂.msgLen
  choice : s₁.ot.receiverChoice = some c ∧ s₂.ot.receiverChoice = some c
  delivered : s₁.ot.delivered = s₂.ot.delivered
  aborted : s₁.ot.aborted = s₂.ot.aborted
  selected : s₁.ot.senderMsgs.map (·.select c) = s₂.ot.senderMsgs.map (·.select c)

private theorem OTSlotRel.send {c : Bool} {s₁ s₂ : FixedLenOTState} (h : OTSlotRel c s₁ s₂)
    {m₁ m₂ : OTMessages (List Bool)} (hsel : m₁.select c = m₂.select c)
    (h₀ : m₁.m₀.length = m₂.m₀.length) (h₁ : m₁.m₁.length = m₂.m₁.length) :
    (fotFixedLenInput 0 (.send m₁) s₁).1 = (fotFixedLenInput 0 (.send m₂) s₂).1 ∧
      OTSlotRel c (fotFixedLenInput 0 (.send m₁) s₁).2 (fotFixedLenInput 0 (.send m₂) s₂).2 := by
  have hn : s₁.ot.senderMsgs.isNone = s₂.ot.senderMsgs.isNone := by
    simpa only [Option.isNone_map] using congrArg Option.isNone h.selected
  simp only [fotFixedLenInput, ↓reduceIte, hn, h₀, h₁, h.msgLen]
  split_ifs
  · exact ⟨rfl, { h with msgLen := rfl, selected := congrArg some hsel }⟩
  · exact ⟨rfl, h⟩

private theorem OTSlotRel.input {c : Bool} {s₁ s₂ : FixedLenOTState} (h : OTSlotRel c s₁ s₂)
    (i : Fin 2) (x : OTInput (List Bool)) :
    (fotFixedLenInput i x s₁).1 = (fotFixedLenInput i x s₂).1 ∧
      OTSlotRel c (fotFixedLenInput i x s₁).2 (fotFixedLenInput i x s₂).2 := by
  by_cases hi : i = 0
  · subst hi
    cases x with
    | send _ => exact h.send rfl rfl rfl
    | _ => exact ⟨rfl, h⟩
  · cases x with
    | send _ => simpa [fotFixedLenInput, hi] using h
    | choose _ => simpa [fotFixedLenInput, hi, h.choice.1, h.choice.2] using h
    | query =>
      have hout : s₁.ot.receiverOutput = s₂.ot.receiverOutput := by
        have hsel := h.selected
        simp only [OTState.receiverOutput, h.choice.1, h.choice.2, h.delivered, h.aborted]
        cases h₁ : s₁.ot.senderMsgs <;> cases h₂ : s₂.ot.senderMsgs <;> simp_all
      simpa [fotFixedLenInput, hi, hout] using h

private theorem OTSlotRel.backdoor {c : Bool} {s₁ s₂ : FixedLenOTState} (h : OTSlotRel c s₁ s₂)
    (q : OTBackdoor) :
    (fotFixedLenBackdoor q s₁).1 = (fotFixedLenBackdoor q s₂).1 ∧
      OTSlotRel c (fotFixedLenBackdoor q s₁).2 (fotFixedLenBackdoor q s₂).2 := by
  have hi : s₁.ot.senderMsgs.isSome = s₂.ot.senderMsgs.isSome := by
    simpa using congrArg Option.isSome h.selected
  cases q with
  | query =>
    exact ⟨by simp [fotFixedLenBackdoor, OTState.status, hi, h.choice.1, h.choice.2,
      h.delivered, h.aborted], h⟩
  | deliver =>
    simp only [fotFixedLenBackdoor, hi, h.choice.1, h.choice.2, h.aborted]
    split_ifs
    · exact ⟨rfl, { h with choice := ⟨rfl, rfl⟩, delivered := rfl, aborted := rfl }⟩
    · exact ⟨rfl, h⟩
  | abort =>
    simp only [fotFixedLenBackdoor, h.delivered]
    split_ifs
    · exact ⟨rfl, { h with delivered := rfl, aborted := rfl }⟩
    · exact ⟨rfl, h⟩

/-- **Unselected-message secrecy.** With a corrupted receiver, the experiment's output does not
depend on the challenge in the unselected slot, beyond its length. The adversary may submit further
choices, poll, and use the backdoor, but the first choice stays locked. -/
theorem runStringOT_unselected_eq {σ α : Type} (len : ℕ → ℕ) {C : Finset (Fin 2)}
    (hC : (1 : Fin 2) ∈ C) (adv : StringOTSenderAdv σ α) {challenge₁ challenge₂ : σ → List Bool}
    (hlen : ∀ st, (challenge₁ st).length = (challenge₂ st).length) (κ : ℕ) :
    runStringOT len C κ (stringOTSenderProgram true adv challenge₁ κ) =
      runStringOT len C κ (stringOTSenderProgram true adv challenge₂ κ) := by
  rw [runStringOT_eq, runStringOT_eq]
  refine congrArg Machine.closeProgram ?_
  dsimp only [stringOTSenderProgram]
  rw [runOT_adv, runOT_adv]
  simp only [routedPure_inl, hC, ↓reduceIte, runOT_bind len C κ (adv.offer κ), bind_assoc]
  have hstep {β γ : Type} (prog : StringOTProg β) {s₁ s₂ : FixedLenOTState}
      (hs : OTSlotRel (adv.choice κ) s₁ s₂)
      (f g : β × FixedLenOTState → ProbOracleComp OracleSpec.empty γ)
      (hfg : ∀ a t₁ t₂, OTSlotRel (adv.choice κ) t₁ t₂ → f (a, t₁) = g (a, t₂)) :=
    runOT_intertwine len C κ (fun _ => True) (OTSlotRel (adv.choice κ))
      (fun i x _ _ _ hr => hr.input i x) (fun i x _ _ _ hr => hr.input i x)
      (fun q _ _ hr => hr.backdoor q) prog
      (.of_forall (fun q => by rcases q with _ | _ <;> trivial) _) hs f g hfg
  refine hstep (adv.offer κ) ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ _ _ fun ⟨known, st⟩ t₁ t₂ ht => ?_
  rw [runOT_party, runOT_party]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    exact hstep _ ht _ _ fun _ _ _ _ => rfl
  · simp only [h0, ↓reduceIte]
    refine hstep _ (ht.send ?_ ?_ ?_).2 _ _ fun _ _ _ _ => rfl
    · simp
    · cases adv.choice κ <;> simp [otPairAt, hlen st]
    · cases adv.choice κ <;> simp [otPairAt, hlen st]

/-- Left-or-right challenge on a state `(left, right, aux)`: world `b = true` uses `right` when the
two strings have equal length, and `left` is used otherwise. -/
@[expose] def stringOTChallenge (b : Bool) : List Bool × List Bool × List Bool → List Bool
  | (left, right, _) => if b = true ∧ left.length = right.length then right else left

/-- Left-or-right game on the unselected (`hidden = true`) or selected (`hidden = false`) slot. -/
@[expose] noncomputable def stringOTSenderGame (len : ℕ → ℕ) (C : Finset (Fin 2)) (hidden b : Bool)
    (adv : StringOTSenderAdv (List Bool × List Bool × List Bool) Bool) (κ : ℕ) : Game :=
  (runStringOT len C κ (stringOTSenderProgram hidden adv (stringOTChallenge b) κ)).eval

/-- **Sender privacy with error `0`:** a corrupted receiver has no advantage in distinguishing two
equal-length strings in the slot it did not choose. -/
theorem fotFixedLen_unselected_indistinguishableWithin {Resource : Type*} (len : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : (1 : Fin 2) ∈ C)
    (Within : ℕ → Resource → StringOTSenderAdv (List Bool × List Bool × List Bool) Bool → Prop) :
    Game.IndistinguishableWithin (stringOTSenderGame len C true false)
      (stringOTSenderGame len C true true) Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ _ adv _ =>
    congrArg ProbComp.eval (runStringOT_unselected_eq len hC adv (fun ⟨left, right, _⟩ => by
      by_cases h : left.length = right.length <;> simp [stringOTChallenge, h]) κ)

/-- Guessing game: the challenge is a uniform `len κ`-bit string, and the adversary wins by
outputting it. -/
@[expose] noncomputable def stringOTGuessGame {σ : Type} (len : ℕ → ℕ) (C : Finset (Fin 2))
    (hidden : Bool) (adv : StringOTSenderAdv σ (List Bool)) (κ : ℕ) : Game :=
  (BitString.uniformList (len κ)).bind fun u =>
    (runStringOT len C κ (stringOTSenderProgram hidden adv (fun _ => u) κ)).eval.map
      fun guess => decide (guess = u)

/-- **Guessing bound for the unselected message:** a corrupted receiver outputs a uniform
unselected string with probability at most `(2 ^ len κ)⁻¹`. -/
theorem fotFixedLen_unselected_guess_succWithin {σ : Type} {Resource : Type*} (len : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : (1 : Fin 2) ∈ C)
    (Within : ℕ → Resource → StringOTSenderAdv σ (List Bool) → Prop) :
    Game.SuccWithin (stringOTGuessGame len C true) Within
      (fun κ _ => ((2 : ℝ≥0) ^ len κ)⁻¹) := fun κ _ adv _ => by
  let E := (runStringOT len C κ (stringOTSenderProgram true adv
    (fun _ => List.replicate (len κ) false) κ)).eval
  have hgame : stringOTGuessGame len C true adv κ =
      E.bind fun guess => (BitString.uniformList (len κ)).bind fun u =>
        PMF.pure (decide (guess = u)) := by
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    have hE : (runStringOT len C κ (stringOTSenderProgram true adv (fun _ => u) κ)).eval = E :=
      congrArg ProbComp.eval (runStringOT_unselected_eq len hC adv (fun _ => by
        simp [BitString.length_of_mem_support_uniformList hu]) κ)
    rw [hE, ← PMF.bind_pure_comp]
    rfl
  have hle : stringOTGuessGame len C true adv κ true ≤ (1 : ℝ≥0∞) / 2 ^ len κ := by
    rw [hgame]
    exact PMF.bind_uniformList_apply_true_le_of_unique E (len κ) _ _root_.id
      fun guess _ u _ hne => by simpa using Ne.symm hne
  refine (ENNReal.toNNReal_mono (by simp) hle).trans_eq ?_
  simp [ENNReal.toNNReal_ofNat]

/-! ### Choice privacy against a corrupted sender -/

/-- Port predicate excluding polls of the receiver's honest port. -/
@[expose] def StringOTNoPollQuery :
    (Fin 2 × OTInput (List Bool)) ⊕ RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor → Prop
  | .inl (i, .query) => i ≠ 1
  | _ => True

/-- Adversary against choice privacy: it picks two candidate choice bits and an auxiliary string,
and outputs a bit after the receiver has submitted one of them. -/
structure StringOTReceiverAdv : Type where
  /-- Pick candidate choice bits `(c₀, c₁)` and an auxiliary string. -/
  offer : ℕ → StringOTProg (Bool × Bool × List Bool)
  /-- Output a bit after the receiver's choice has been submitted. -/
  finish : ℕ → Bool × Bool × List Bool → StringOTProg Bool

/-- `adv.finish` never polls the receiver's honest port at security parameter `κ`. -/
@[expose] def StringOTReceiverAdv.NoPoll (adv : StringOTReceiverAdv) (κ : ℕ) : Prop :=
  ∀ o, ProbOracleComp.QueriesSatisfy StringOTNoPollQuery (adv.finish κ o)

/-- Choice-privacy experiment: receiver `1` submits `c₁` in world `b = true` and `c₀` otherwise. -/
@[expose] def stringOTReceiverProgram (b : Bool) (adv : StringOTReceiverAdv) (κ : ℕ) :
    StringOTProg Bool := do
  let (c₀, c₁, aux) ← adv.offer κ
  let _ ← queryParty 1 (.choose (if b then c₁ else c₀))
  adv.finish κ (c₀, c₁, aux)

/-- Evaluated choice-privacy game. -/
@[expose] noncomputable def stringOTReceiverGame (len : ℕ → ℕ) (C : Finset (Fin 2)) (b : Bool)
    (adv : StringOTReceiverAdv) (κ : ℕ) : Game :=
  (runStringOT len C κ (stringOTReceiverProgram b adv κ)).eval

private structure OTChoiceRel (s₁ s₂ : FixedLenOTState) : Prop where
  msgLen : s₁.msgLen = s₂.msgLen
  msgs : s₁.ot.senderMsgs = s₂.ot.senderMsgs
  choice : s₁.ot.receiverChoice.isSome = s₂.ot.receiverChoice.isSome
  delivered : s₁.ot.delivered = s₂.ot.delivered
  aborted : s₁.ot.aborted = s₂.ot.aborted

private theorem OTChoiceRel.choose {s₁ s₂ : FixedLenOTState} (h : OTChoiceRel s₁ s₂)
    (c₁ c₂ : Bool) :
    (fotFixedLenInput 1 (.choose c₁) s₁).1 = (fotFixedLenInput 1 (.choose c₂) s₂).1 ∧
      OTChoiceRel (fotFixedLenInput 1 (.choose c₁) s₁).2
        (fotFixedLenInput 1 (.choose c₂) s₂).2 := by
  have hnone : s₁.ot.receiverChoice.isNone = s₂.ot.receiverChoice.isNone := by
    simpa only [Option.not_isSome] using congrArg (!·) h.choice
  simp only [fotFixedLenInput, Fin.isValue, one_ne_zero, ↓reduceIte, hnone]
  split_ifs
  · exact ⟨rfl, { h with choice := rfl }⟩
  · exact ⟨rfl, h⟩

private theorem OTChoiceRel.input {s₁ s₂ : FixedLenOTState} (h : OTChoiceRel s₁ s₂) (i : Fin 2)
    (x : OTInput (List Bool)) (hx : x = .query → i ≠ 1) :
    (fotFixedLenInput i x s₁).1 = (fotFixedLenInput i x s₂).1 ∧
      OTChoiceRel (fotFixedLenInput i x s₁).2 (fotFixedLenInput i x s₂).2 := by
  by_cases hi : i = 0
  · subst hi
    cases x with
    | send m =>
      simp only [fotFixedLenInput, ↓reduceIte, h.msgs, h.msgLen]
      split_ifs
      · exact ⟨rfl, { h with msgLen := rfl, msgs := rfl }⟩
      · exact ⟨rfl, h⟩
    | choose _ => exact ⟨rfl, h⟩
    | query => exact ⟨rfl, h⟩
  · obtain rfl : i = 1 := by omega
    cases x with
    | send _ => exact ⟨rfl, h⟩
    | choose c => exact h.choose c c
    | query => exact absurd rfl (hx rfl)

private theorem OTChoiceRel.backdoor {s₁ s₂ : FixedLenOTState} (h : OTChoiceRel s₁ s₂)
    (q : OTBackdoor) :
    (fotFixedLenBackdoor q s₁).1 = (fotFixedLenBackdoor q s₂).1 ∧
      OTChoiceRel (fotFixedLenBackdoor q s₁).2 (fotFixedLenBackdoor q s₂).2 := by
  cases q with
  | query =>
    exact ⟨by simp [fotFixedLenBackdoor, OTState.status, h.msgs, h.choice, h.delivered,
      h.aborted], h⟩
  | deliver =>
    simp only [fotFixedLenBackdoor, h.msgs, h.choice, h.aborted]
    split_ifs
    · exact ⟨rfl, { h with msgs := rfl, delivered := rfl, aborted := rfl }⟩
    · exact ⟨rfl, h⟩
  | abort =>
    simp only [fotFixedLenBackdoor, h.delivered]
    split_ifs
    · exact ⟨rfl, { h with delivered := rfl, aborted := rfl }⟩
    · exact ⟨rfl, h⟩

/-- **Choice privacy.** For every corruption set, the experiment's output does not depend on which
candidate bit the receiver submits, provided the receiver's honest port is not polled afterwards.
When the receiver is corrupted its honest submission is discarded. -/
theorem runStringOT_choice_eq (len : ℕ → ℕ) (C : Finset (Fin 2)) {adv : StringOTReceiverAdv}
    {κ : ℕ} (hadv : adv.NoPoll κ) :
    runStringOT len C κ (stringOTReceiverProgram false adv κ) =
      runStringOT len C κ (stringOTReceiverProgram true adv κ) := by
  rw [runStringOT_eq, runStringOT_eq]
  refine congrArg Machine.closeProgram ?_
  dsimp only [stringOTReceiverProgram]
  rw [runOT_bind, runOT_bind, bind_assoc, bind_assoc]
  refine bind_congr fun ⟨⟨c₀, c₁, aux⟩, s⟩ => ?_
  rw [runOT_party, runOT_party]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    exact runOT_intertwine len C κ (fun q => StringOTNoPollQuery (.inl q)) OTChoiceRel
      (fun i x _ _ hq hs => hs.input i x fun hx =>
        (hx ▸ hq : StringOTNoPollQuery (.inl (i, .query))))
      (fun i x _ _ hi hs => hs.input i x fun _ h => h1 (h ▸ hi))
      (fun q _ _ hs => hs.backdoor q) (adv.finish κ (c₀, c₁, aux))
      ((hadv _).mono fun q hq => by rcases q with _ | _ <;> exact hq)
      (OTChoiceRel.choose ⟨rfl, rfl, rfl, rfl, rfl⟩ _ _).2 _ _ (fun _ _ _ _ => rfl)

/-- **Receiver privacy with error `0`:** no adversary that leaves the receiver's honest port
unpolled after the choice, in particular no corrupted sender, distinguishes the choice bits. -/
theorem fotFixedLen_choice_indistinguishableWithin {Resource : Type*} (len : ℕ → ℕ)
    (C : Finset (Fin 2)) (Within : ℕ → Resource → StringOTReceiverAdv → Prop) :
    Game.IndistinguishableWithin (stringOTReceiverGame len C false)
      (stringOTReceiverGame len C true) (fun κ r adv => Within κ r adv ∧ adv.NoPoll κ)
      (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun _ _ _ ⟨_, hadv⟩ =>
    congrArg ProbComp.eval (runStringOT_choice_eq len C hadv)

/-! ### Delivery correctness -/

/-- Honest run: the sender submits `msgs`, the receiver chooses `b`, the backdoor delivers, and the
receiver polls. -/
@[expose] def stringOTHonestProgram (msgs : OTMessages (List Bool)) (b : Bool) :
    StringOTProg (Option (OTOutput (List Bool))) := do
  let _ ← queryParty 0 (.send msgs)
  let _ ← queryParty 1 (.choose b)
  let _ ← queryAdv (.inr .deliver)
  queryParty 1 .query

/-- **Exact delivery.** The honest run returns the selected message when both strings have length
`len κ`, and returns `none` when either length is wrong. -/
theorem runStringOT_honest (len : ℕ → ℕ) (κ : ℕ) (msgs : OTMessages (List Bool)) (b : Bool) :
    runStringOT len ∅ κ (stringOTHonestProgram msgs b) =
      pure (if msgs.m₀.length = len κ ∧ msgs.m₁.length = len κ then
        some (.delivered (msgs.select b)) else none) := by
  rw [runStringOT_eq]
  dsimp only [stringOTHonestProgram]
  rw [runOT_party, runOT_party, runOT_adv, runOT_queryParty, pure_bind]
  simp only [Finset.notMem_empty, ↓reduceIte, routedPure_inr, fotFixedLenInput, Fin.isValue,
    one_ne_zero, Option.isNone_none, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> simp_all [fotFixedLenBackdoor, OTState.receiverOutput]

private abbrev OTSubmitted (C : Finset (Fin 2)) (msgs : Option (OTMessages (List Bool)))
    (b : Option Bool) (s : FixedLenOTState) : Prop :=
  (∀ m ∈ s.ot.senderMsgs, msgs = some m) ∧ ((1 : Fin 2) ∉ C → s.ot.receiverChoice = b)

/-- **Delivery soundness with error `0`:** for an honest sender and any adversary, the receiver
never outputs a string other than the selected one, including when the submitted pair is rejected
for its length. Boundary note: when `1 ∈ C`, `corruptRouter` discards honest party-`1` `.query`
calls (`none`), so `otDeliveryGame` evaluates to `PMF.pure false` trivially (matching
`fot_deliverySound_succWithin`). -/
theorem fotFixedLen_deliverySound_succWithin {AdvQ AdvR : Type} {Resource : Type*} (len : ℕ → ℕ)
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTBackdoor OTBackdoorReply
      AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Within : ℕ → Resource → OTDeliveryAdv (List Bool) AdvQ AdvR → Prop) (z : List Bool) :
    Game.SuccWithin (otDeliveryGame (fotFixedLen len).toProtocol A C z) Within
      (fun _ _ => 0) := by
  refine Game.succWithin_zero_of_support_false fun κ _ adv _ r hr => ?_
  obtain ⟨st₀, _, hst₀, _, hrun⟩ :=
    mem_support_execMachine_run_ideal_of_init_pure (F := fotFixedLen len) rfl hr
  let M := execMachine (fotFixedLen len).toProtocol A κ C
  have hnet {α msgs b} {prog : ProbOracleComp (netSpec AdvQ AdvR) α} {st st' : M.State} {a : α}
      (h : OTSubmitted C msgs b st.2)
      (hx : (a, st') ∈ (Machine.closeEval (M.runFrom (liftNet prog) st)).support) :
      OTSubmitted C msgs b st'.2 := by
    refine execMachine_ideal_invariant_of_mem_support_runFrom (fotFixedLen len) A κ C
      (Sum.elim (fun _ => False) (fun _ => True)) (OTSubmitted C msgs b) (fun _ _ _ => False.elim)
      (fun i x s hi hs _ hr => ?_) (fun q s hs _ hr => ?_) (liftNet prog)
      (queriesSatisfy_liftNet (.of_forall (fun _ => trivial) prog)) h hx
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure _ ▸ hr)
      fin_cases i
      · exact absurd hi h0
      cases x <;> simp only [fotFixedLenInput, Fin.mk_one, one_ne_zero, ↓reduceIte]
        <;> (try split_ifs) <;> exact ⟨hs.1, fun h1 => absurd hi h1⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure _ ▸ hr)
      cases q <;> simp only [fotFixedLenBackdoor] <;> (try split_ifs) <;> exact hs
  have hinit : OTSubmitted C none none st₀.2 :=
    hst₀.symm ▸ ⟨fun _ hm => (Option.not_mem_none _ hm).elim, fun _ => rfl⟩
  dsimp only [otDeliveryProgram] at hrun
  supp_cases hrun [Machine.runFrom_bind, Machine.closeEval_bind]
    with ⟨⟨msgs, st₁⟩, h₁, ⟨_, st₂⟩, h₂, ⟨b, st₃⟩, h₃, ⟨_, st₄⟩, h₄, ⟨_, st₅⟩, h₅, ⟨out, st₆⟩, h₆,
      hret⟩
  by_cases h1 : (1 : Fin 2) ∈ C
  · obtain ⟨rfl, _⟩ := mem_support_execMachine_queryParty_of_mem h1 h₆
    supp_cases hret [Machine.runFrom_pure, Machine.closeEval_pure]
    rfl
  have hquery {i : Fin 2} (hi : i ∉ C) {x : OTInput (List Bool)} {st st' : M.State} {o}
      (h : (o, st') ∈ (Machine.closeEval (M.runFrom (queryParty i x) st)).support) :=
    let ⟨ho, _, hs⟩ := mem_support_execMachine_ideal_queryParty_of_pure (F := fotFixedLen len) hi
      (r := (fotFixedLenInput i x st.2).1) (s' := (fotFixedLenInput i x st.2).2) rfl h
    And.intro ho hs
  have hs₁ := hnet hinit h₁
  have hs₂ : OTSubmitted C (some msgs) none st₂.2 := by
    rw [(hquery h0 h₂).2]
    simp only [fotFixedLenInput, ↓reduceIte]
    split_ifs
    · exact ⟨fun _ hm => hm, hs₁.2⟩
    · exact ⟨fun m hm => (Option.some_ne_none m (hs₁.1 m hm).symm).elim, hs₁.2⟩
  have hs₄ : OTSubmitted C (some msgs) (some b) st₄.2 := by
    rw [(hquery h1 h₄).2]
    have hs₃ := hnet hs₂ h₃
    simp only [fotFixedLenInput, Fin.isValue, one_ne_zero, ↓reduceIte, hs₃.2 h1, Option.isNone_none]
    exact ⟨hs₃.1, fun _ => rfl⟩
  have hs₅ := hnet hs₄ h₅
  have hout : out = st₅.2.ot.receiverOutput := (hquery h1 h₆).1
  rcases out with _ | (m | _) <;>
    supp_cases hret [Machine.runFrom_pure, Machine.closeEval_pure]
  · rfl
  · cases hm : st₅.2.ot.senderMsgs with
    | none => simp [OTState.receiverOutput, hm] at hout
    | some m' =>
      obtain rfl := Option.some.inj (hs₅.1 m' hm)
      simp only [OTState.receiverOutput, hm, hs₅.2 h1] at hout
      split_ifs at hout <;> simp_all
  · rfl

/-! ### Sharpness witnesses -/

/-- `adv` drives the corrupted-receiver experiment with at most `q` calls. -/
@[expose] def StringOTSenderAdv.WithinCalls {σ α : Type} (κ q : ℕ) (adv : StringOTSenderAdv σ α) :
    Prop :=
  ∀ hidden challenge,
    OracleComp.IsQueryBounded (stringOTSenderProgram hidden adv challenge κ) q

/-- `adv` drives the choice-privacy experiment with at most `q` calls. -/
@[expose] def StringOTReceiverAdv.WithinCalls (κ q : ℕ) (adv : StringOTReceiverAdv) : Prop :=
  ∀ b, OracleComp.IsQueryBounded (stringOTReceiverProgram b adv κ) q

/-- Corrupted receiver that chooses slot `false`, offers the zero string, releases the output, polls
it on the corrupted port, and applies `post` to the string it reads. -/
@[expose] def stringOTReadAdv {σ α : Type} (len : ℕ → ℕ) (st : ℕ → σ)
    (post : ℕ → List Bool → α) : StringOTSenderAdv σ α where
  choice _ := false
  offer κ := pure (List.replicate (len κ) false, st κ)
  finish κ _ := do
    let _ ← queryAdv (.inr .deliver)
    let r ← queryAdv (.inl (1, .query))
    pure <| post κ <| match r with
      | .inl (some (.delivered m)) => m
      | _ => []

/-- `stringOTReadAdv` uses `4` calls. -/
theorem stringOTReadAdv_withinCalls {σ α : Type} (len : ℕ → ℕ) (st : ℕ → σ)
    (post : ℕ → List Bool → α) (κ : ℕ) :
    (stringOTReadAdv len st post).WithinCalls κ 4 := fun _ _ => by
  dsimp only [stringOTSenderProgram, stringOTReadAdv]
  simp only [pure_bind]
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- The reader outputs `post` of the string in the selected slot: the zero string when the challenge
is hidden, and the challenge otherwise. -/
theorem runStringOT_stringOTReadAdv {σ α : Type} {len : ℕ → ℕ} (st : ℕ → σ)
    (post : ℕ → List Bool → α) (hidden : Bool) {challenge : σ → List Bool} {κ : ℕ}
    (hlen : (challenge (st κ)).length = len κ) :
    runStringOT len {1} κ (stringOTSenderProgram hidden (stringOTReadAdv len st post) challenge κ) =
      pure (post κ (if hidden then List.replicate (len κ) false else challenge (st κ))) := by
  rw [runStringOT_eq]
  dsimp only [stringOTSenderProgram, stringOTReadAdv]
  rw [runOT_adv, pure_bind, runOT_party, runOT_adv, runOT_adv]
  cases hidden <;>
    simp [runOT_pure, otPairAt, hlen, fotFixedLenInput, fotFixedLenBackdoor, routedPure_inl,
      routedPure_inr, OTState.receiverOutput, OTMessages.select]

/-- The reader guesses a uniform unselected string with probability exactly `(2 ^ len κ)⁻¹`, so
`fotFixedLen_unselected_guess_succWithin` is tight. -/
theorem succProbability_stringOTReadAdv_unselected (len : ℕ → ℕ) (κ : ℕ) :
    Game.succProbability (stringOTGuessGame len {1} true
      (stringOTReadAdv len (fun _ => ()) fun _ m => m) κ) = ((2 : ℝ≥0) ^ len κ)⁻¹ := by
  have hgame : stringOTGuessGame len {1} true (stringOTReadAdv len (fun _ => ()) fun _ m => m) κ =
      (BitString.uniformList (len κ)).bind fun u =>
        PMF.pure (decide (List.replicate (len κ) false = u)) := by
    refine PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    rw [runStringOT_stringOTReadAdv _ _ true (BitString.length_of_mem_support_uniformList hu),
      ProbComp.eval_pure, PMF.pure_map]
    rfl
  rw [Game.succProbability, hgame, PMF.bind_pure_decide_eq_apply_true, BitString.uniformList_apply]
  simp [ENNReal.toNNReal_ofNat]

/-- The reader outputs a uniform string in the selected slot with probability `1`. -/
theorem succProbability_stringOTReadAdv_selected (len : ℕ → ℕ) (κ : ℕ) :
    Game.succProbability (stringOTGuessGame len {1} false
      (stringOTReadAdv len (fun _ => ()) fun _ m => m) κ) = 1 := by
  have hgame : stringOTGuessGame len {1} false (stringOTReadAdv len (fun _ => ()) fun _ m => m) κ =
      (BitString.uniformList (len κ)).bind fun _ => PMF.pure true := by
    refine PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    rw [runStringOT_stringOTReadAdv _ _ false (BitString.length_of_mem_support_uniformList hu),
      ProbComp.eval_pure, PMF.pure_map]
    simp
  rw [Game.succProbability, hgame, PMF.bind_const]
  simp

/-- Left-or-right reader: it offers the zero and one strings and accepts on the one string. -/
@[expose] def stringOTReadDistinguisher (len : ℕ → ℕ) :
    StringOTSenderAdv (List Bool × List Bool × List Bool) Bool :=
  stringOTReadAdv len
    (fun κ => (List.replicate (len κ) false, List.replicate (len κ) true, []))
    fun κ m => decide (m = List.replicate (len κ) true)

private theorem replicate_false_ne_true {n : ℕ} (hn : 0 < n) :
    List.replicate n false ≠ List.replicate n true := by
  simp [List.replicate_inj, Nat.ne_of_gt hn]

/-- For nonempty strings, `stringOTReadDistinguisher` has advantage `1` on the selected slot. -/
theorem advantage_stringOTReadDistinguisher_selected {len : ℕ → ℕ} {κ : ℕ} (hlen : 0 < len κ) :
    Game.advantage (stringOTSenderGame len {1} false false (stringOTReadDistinguisher len) κ)
      (stringOTSenderGame len {1} false true (stringOTReadDistinguisher len) κ) = 1 := by
  have hgame (b : Bool) :
      stringOTSenderGame len {1} false b (stringOTReadDistinguisher len) κ = PMF.pure b := by
    rw [stringOTSenderGame, stringOTReadDistinguisher,
      runStringOT_stringOTReadAdv _ _ false (by cases b <;> simp [stringOTChallenge]),
      ProbComp.eval_pure]
    cases b <;> simp [stringOTChallenge, replicate_false_ne_true hlen]
  rw [hgame, hgame]
  simp [Game.advantage, Game.succProbability]

/-- The restriction to the unselected slot is necessary: no error below `1` at `4` calls holds for
the selected slot. -/
theorem not_fotFixedLen_selected_indistinguishableWithin {len : ℕ → ℕ} {κ : ℕ} (hlen : 0 < len κ)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 4 < 1) :
    ¬ Game.IndistinguishableWithin (stringOTSenderGame len {1} false false)
      (stringOTSenderGame len {1} false true) StringOTSenderAdv.WithinCalls ε :=
  Game.IndistinguishableWithin.not_of_lt κ 4 (stringOTReadDistinguisher len)
    (stringOTReadAdv_withinCalls len _ _ κ)
    (by rwa [advantage_stringOTReadDistinguisher_selected hlen])

/-- Corrupted sender that submits the zero and one strings, releases the output, and reads the
choice bit off the receiver's honest port. -/
@[expose] def stringOTPollAdv (len : ℕ → ℕ) : StringOTReceiverAdv where
  offer _ := pure (false, true, [])
  finish κ _ := do
    let _ ← queryAdv
      (.inl (0, .send ⟨List.replicate (len κ) false, List.replicate (len κ) true⟩))
    let _ ← queryAdv (.inr .deliver)
    let out ← queryParty 1 .query
    pure (decide (out = some (.delivered (List.replicate (len κ) true))))

/-- `stringOTPollAdv` uses `4` calls. -/
theorem stringOTPollAdv_withinCalls (len : ℕ → ℕ) (κ : ℕ) :
    (stringOTPollAdv len).WithinCalls κ 4 := fun _ => by
  dsimp only [stringOTReceiverProgram, stringOTPollAdv]
  rw [pure_bind]
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- For nonempty strings, `stringOTPollAdv` recovers the choice bit with advantage `1`. -/
theorem advantage_stringOTPollAdv {len : ℕ → ℕ} {κ : ℕ} (hlen : 0 < len κ) :
    Game.advantage (stringOTReceiverGame len {0} false (stringOTPollAdv len) κ)
      (stringOTReceiverGame len {0} true (stringOTPollAdv len) κ) = 1 := by
  have hgame (b : Bool) :
      stringOTReceiverGame len {0} b (stringOTPollAdv len) κ = PMF.pure b := by
    rw [stringOTReceiverGame, runStringOT_eq]
    dsimp only [stringOTReceiverProgram, stringOTPollAdv]
    rw [pure_bind, runOT_party, runOT_adv, runOT_adv, runOT_party]
    cases b <;>
      simp [runOT_pure, fotFixedLenInput, fotFixedLenBackdoor, routedPure_inl, routedPure_inr,
        OTState.receiverOutput, OTMessages.select, replicate_false_ne_true hlen]
  rw [hgame, hgame]
  simp [Game.advantage, Game.succProbability]

/-- The no-poll condition of `fotFixedLen_choice_indistinguishableWithin` is necessary: without it
no error below `1` holds at `4` calls. -/
theorem not_fotFixedLen_choice_indistinguishableWithin_of_poll {len : ℕ → ℕ} {κ : ℕ}
    (hlen : 0 < len κ) {ε : ℕ → ℕ → ℝ≥0} (hε : ε κ 4 < 1) :
    ¬ Game.IndistinguishableWithin (stringOTReceiverGame len {0} false)
      (stringOTReceiverGame len {0} true) StringOTReceiverAdv.WithinCalls ε :=
  Game.IndistinguishableWithin.not_of_lt κ 4 (stringOTPollAdv len)
    (stringOTPollAdv_withinCalls len κ) (by rwa [advantage_stringOTPollAdv hlen])

/-! ### Boundary and separation witnesses -/

-- Both choices deliver their own string, and a pair with one off-length string delivers nothing.
private example :
    runStringOT (fun _ => 2) ∅ 0 (stringOTHonestProgram ⟨[true, false], [false, true]⟩ false) =
        pure (some (.delivered [true, false])) ∧
      runStringOT (fun _ => 2) ∅ 0 (stringOTHonestProgram ⟨[true, false], [false, true]⟩ true) =
        pure (some (.delivered [false, true])) ∧
      runStringOT (fun _ => 2) ∅ 0 (stringOTHonestProgram ⟨[true, false], [false]⟩ false) =
        pure none := by
  simp [runStringOT_honest, OTMessages.select]

-- The challenge swaps equal-length strings only.
private example :
    stringOTChallenge false ([true], [false], []) = [true] ∧
      stringOTChallenge true ([true], [false], []) = [false] ∧
      stringOTChallenge true ([true], [], []) = [true] := by
  decide

/-- Corrupted receiver that, after the sender's submission, tries to switch its choice to the other
slot and then reads. -/
private def switchAdv : StringOTSenderAdv Unit (List Bool) where
  choice _ := false
  offer _ := pure ([true, true], ())
  finish _ _ := do
    let _ ← queryAdv (.inl (1, .choose true))
    let _ ← queryAdv (.inr .deliver)
    let r ← queryAdv (.inl (1, .query))
    pure <| match r with
      | .inl (some (.delivered m)) => m
      | _ => []

-- Switching the choice does not help: the run is the same for two challenges of equal length.
private example (κ : ℕ) :
    runStringOT (fun _ => 2) {1} κ
        (stringOTSenderProgram true switchAdv (fun _ => [false, false]) κ) =
      runStringOT (fun _ => 2) {1} κ
        (stringOTSenderProgram true switchAdv (fun _ => [false, true]) κ) :=
  runStringOT_unselected_eq _ (by simp) _ (fun _ => rfl) κ

-- The equal-length convention is needed: an off-length unselected string is rejected, and the
-- backdoor status reveals it.
private example :
    let s : FixedLenOTState := { msgLen := 1, ot := { receiverChoice := some false } }
    (fotFixedLenBackdoor .query (fotFixedLenInput 0 (.send (otPairAt false [true] [true])) s).2).1 =
        .status ⟨true, true, false, false⟩ ∧
      (fotFixedLenBackdoor .query (fotFixedLenInput 0 (.send (otPairAt false [true] [])) s).2).1 =
        .status ⟨false, true, false, false⟩ :=
  ⟨rfl, rfl⟩

-- The same distinguisher has advantage `0` on the unselected slot and `1` on the selected slot, so
-- error `1 / 2` at four calls holds for the former and fails for the latter.
private example :
    Game.advantage (stringOTSenderGame (fun _ => 3) {1} true false
          (stringOTReadDistinguisher fun _ => 3) 0)
        (stringOTSenderGame (fun _ => 3) {1} true true
          (stringOTReadDistinguisher fun _ => 3) 0) = 0 ∧
      Game.advantage (stringOTSenderGame (fun _ => 3) {1} false false
          (stringOTReadDistinguisher fun _ => 3) 0)
        (stringOTSenderGame (fun _ => 3) {1} false true
          (stringOTReadDistinguisher fun _ => 3) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin (stringOTSenderGame (fun _ => 3) {1} false false)
        (stringOTSenderGame (fun _ => 3) {1} false true) StringOTSenderAdv.WithinCalls
        (fun _ _ => 1 / 2) :=
  ⟨nonpos_iff_eq_zero.mp (fotFixedLen_unselected_indistinguishableWithin _ (by simp)
      StringOTSenderAdv.WithinCalls 0 4 _ (stringOTReadAdv_withinCalls _ _ _ 0)),
    advantage_stringOTReadDistinguisher_selected (by decide),
    not_fotFixedLen_selected_indistinguishableWithin (κ := 0) (by decide) (by norm_num)⟩

-- For three-bit strings the guessing bound is `1 / 8`; the reader attains it on the unselected slot
-- and guesses the selected string with certainty.
private example (adv : StringOTSenderAdv Unit (List Bool)) :
    Game.succProbability (stringOTGuessGame (fun _ => 3) {1} true adv 0) ≤ 1 / 8 ∧
      Game.succProbability (stringOTGuessGame (fun _ => 3) {1} true
        (stringOTReadAdv (fun _ => 3) (fun _ => ()) fun _ m => m) 0) = 1 / 8 ∧
      Game.succProbability (stringOTGuessGame (fun _ => 3) {1} false
        (stringOTReadAdv (fun _ => 3) (fun _ => ()) fun _ m => m) 0) = 1 := by
  have h8 : ((2 : ℝ≥0) ^ 3)⁻¹ = 1 / 8 := by norm_num
  refine ⟨?_, ?_, succProbability_stringOTReadAdv_selected _ 0⟩
  · exact (fotFixedLen_unselected_guess_succWithin (Resource := Unit) _ (by simp)
      (fun _ _ _ => True) 0 () adv trivial).trans_eq h8
  · exact (succProbability_stringOTReadAdv_unselected _ 0).trans h8

/-- Corrupted sender that submits a pair, releases the output, and reads the backdoor status. -/
private def statusAdv : StringOTReceiverAdv where
  offer _ := pure (false, true, [])
  finish _ _ := do
    let _ ← queryAdv (.inl (0, .send ⟨[false], [true]⟩))
    let _ ← queryAdv (.inr .deliver)
    let r ← queryAdv (.inr .query)
    pure (decide (r = .inr (.status ⟨true, true, true, false⟩)))

private theorem statusAdv_noPoll (κ : ℕ) : statusAdv.NoPoll κ := fun _ =>
  (OracleComp.QueriesSatisfy.query trivial).bind fun _ =>
    (OracleComp.QueriesSatisfy.query trivial).bind fun _ =>
      (OracleComp.QueriesSatisfy.query trivial).bind fun _ => .pure _

-- Port-predicate cases for `StringOTNoPollQuery`.
private example :
    ¬ StringOTNoPollQuery (.inl (1, .query)) ∧ StringOTNoPollQuery (.inl (0, .query)) ∧
      StringOTNoPollQuery (.inl (1, .choose true)) ∧
      StringOTNoPollQuery (.inr (.inl (1, .query))) :=
  ⟨fun h => h rfl, by simp [StringOTNoPollQuery], trivial, trivial⟩

-- A corrupted sender reading the status learns nothing, while the polling witness has advantage
-- `1`; hence error `1 / 2` at four calls fails without the no-poll condition.
private example :
    runStringOT (fun _ => 1) {0} 0 (stringOTReceiverProgram false statusAdv 0) =
        runStringOT (fun _ => 1) {0} 0 (stringOTReceiverProgram true statusAdv 0) ∧
      Game.advantage (stringOTReceiverGame (fun _ => 1) {0} false statusAdv 0)
        (stringOTReceiverGame (fun _ => 1) {0} true statusAdv 0) = 0 ∧
      Game.advantage (stringOTReceiverGame (fun _ => 1) {0} false (stringOTPollAdv fun _ => 1) 0)
        (stringOTReceiverGame (fun _ => 1) {0} true (stringOTPollAdv fun _ => 1) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin (stringOTReceiverGame (fun _ => 1) {0} false)
        (stringOTReceiverGame (fun _ => 1) {0} true) StringOTReceiverAdv.WithinCalls
        (fun _ _ => 1 / 2) :=
  ⟨runStringOT_choice_eq _ _ (statusAdv_noPoll 0),
    nonpos_iff_eq_zero.mp (fotFixedLen_choice_indistinguishableWithin (Resource := Unit) _ _
      (fun _ _ _ => True) 0 () statusAdv ⟨trivial, statusAdv_noPoll 0⟩),
    advantage_stringOTPollAdv (by decide),
    not_fotFixedLen_choice_indistinguishableWithin_of_poll (κ := 0) (by decide) (by norm_num)⟩

-- The polling witness violates the no-poll condition whenever strings are nonempty, although it
-- stays within four calls.
private example :
    (stringOTPollAdv fun _ => 1).WithinCalls 0 4 ∧ ¬ (stringOTPollAdv fun _ => 1).NoPoll 0 := by
  refine ⟨stringOTPollAdv_withinCalls _ 0, fun h => ?_⟩
  have hzero := (fotFixedLen_choice_indistinguishableWithin (Resource := Unit) (fun _ => 1) {0}
    (fun _ _ _ => True)) 0 () (stringOTPollAdv fun _ => 1) ⟨trivial, h⟩
  rw [advantage_stringOTPollAdv (by decide)] at hzero
  exact absurd hzero (by norm_num)

end Cslib.Crypto.Protocols.UC
