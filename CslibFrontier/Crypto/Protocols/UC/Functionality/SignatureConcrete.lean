/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete zero-error bounds for the ideal UC signature functionality `fsig`

This module gives **original library characterizations** (no cited theorem) over `Game.SuccWithin`
and distribution equality for the ideal signature functionality `fsig`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.Signature`), instantiated in the **statistical,
unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; `Protocol.PolyBounded`,
`Adversary.PolyBounded`, and `Environment.PolyBounded` count oracle and private-coin calls only,
with unbounded local computation and no running-time guarantees, `#6043`).

* **Non-interfering event monitor (`fsigMonitor`, `exec_fsigMonitor_eq`).**
  `fsigMonitor` instruments `fsig` with sticky ghost flags tracking three bad events upon
  verifier `1` polling (`pollVerify`): accepting an unsigned message under the registered key
  (`SigSecurityEvent.forgery`), returning conflicting verdicts on the same `(pk, msg, sig)`
  triple (`SigSecurityEvent.inconsistency`), or rejecting a previously delivered `(sig, msg)` under
  the registered key (`SigSecurityEvent.incompleteness`). Its observable party and backdoor
  execution is identical to `fsig` for every adversary, corruption set, and environment.
* **Concrete `0`-error unforgeability, consistency, and completeness (`Game.SuccWithin`).**
  `fsig_unforgeable_succWithin` lifts `SigState.Inv` and `SigState.verdict_of_unsigned` to
  unconditional `0`-error `Game.SuccWithin` unforgeability whenever signer `0 ∉ C`.
  `fsig_consistent_succWithin` and `fsig_complete_succWithin` lift
  `SigState.Inv.settled_onBackdoor`, `SigState.Inv.verdict_of_settled`, and `SigState.Inv.rejected`
  to unconditional `0`-error `Game.SuccWithin` consistency and completeness for every corruption set
  `C`. All three bounds hold over arbitrary `{Resource : Type*}` predicates `Within`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigSecurityEvent`, `Cslib.Crypto.Protocols.UC.SigMonitorState`,
  `Cslib.Crypto.Protocols.UC.SigMonitorState.event`,
  `Cslib.Crypto.Protocols.UC.SigMonitorState.input`,
  `Cslib.Crypto.Protocols.UC.SigMonitorState.backdoor`,
  `Cslib.Crypto.Protocols.UC.fsigMonitor`: event-monitored `fsig` wrapper.
* `Cslib.Crypto.Protocols.UC.sigEventGame`: concrete game running `execMachine` on `fsigMonitor` and
  evaluating the chosen `SigSecurityEvent` flag.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fsigMonitor_eq`: `fsigMonitor` has the exact same `exec`
  distribution as `fsig` for every adversary, corruption set, and environment.
* `Cslib.Crypto.Protocols.UC.sigEventGame_dummyAdversary`: simplifies `sigEventGame` under
  `dummyAdversary` to running the environment directly against `corruptRouter`.
* `Cslib.Crypto.Protocols.UC.sigEventGame_eq_pure_false`: every monitored security event has exact
  distribution `PMF.pure false` against `fsigMonitor` (assuming `0 ∉ C` for `.forgery`).
* `Cslib.Crypto.Protocols.UC.fsig_unforgeable_succWithin`: unconditional `0`-error concrete
  unforgeability whenever `0 ∉ C`, over arbitrary `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.fsig_consistent_succWithin` and
  `Cslib.Crypto.Protocols.UC.fsig_complete_succWithin`: unconditional `0`-error concrete verdict
  consistency and honest-signature completeness for arbitrary `C`, `{Resource : Type*}`, and
  `Within`.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239), Section 3: ideal signature functionality.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions; the concrete UC characterizations here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Monitored ideal functionality and concrete security games -/

/-- Security failure events monitored on `fsigMonitor`: accepting a signature on an unsigned message
under the registered key (`forgery`), returning conflicting verdicts on a `(pk, msg, sig)` triple
(`inconsistency`), or rejecting a previously delivered signature under the registered key
(`incompleteness`). -/
inductive SigSecurityEvent : Type
  | forgery
  | inconsistency
  | incompleteness
  deriving DecidableEq, Repr

/-- State of `fsigMonitor`: the underlying `SigState` together with the most recently answered
verification request, all verdicts observed by verifier `1` via `pollVerify`, and sticky flags for
the three monitored events. -/
structure SigMonitorState : Type where
  /-- The underlying `fsig` ledger and slot state. -/
  sig : SigState
  /-- Request `(pk, msg, sig)` whose verdict currently sits in `sig.verifyOut`, if any. -/
  lastVerify : Option (List Bool × List Bool × List Bool) := none
  /-- Verdicts `(pk, msg, sig, b)` already observed via `pollVerify`. -/
  seenVerdicts : List (List Bool × List Bool × List Bool × Bool) := []
  /-- Whether verifier `1` accepted an unsigned message under `sig.vk`. -/
  forged : Bool := false
  /-- Whether verifier `1` observed two conflicting verdicts for one `(pk, msg, sig)`. -/
  inconsistent : Bool := false
  /-- Whether verifier `1` rejected a pair `(sig, msg)` recorded under `sig.vk`. -/
  incomplete : Bool := false
  deriving DecidableEq, Repr

/-- Read the Boolean failure flag selected by `ev` from `SigMonitorState`. -/
@[expose] def SigMonitorState.event (s : SigMonitorState) : SigSecurityEvent → Bool
  | .forgery => s.forged
  | .inconsistency => s.inconsistent
  | .incompleteness => s.incomplete

/-- Party-port transition of `fsigMonitor`: replies match `fsigOnInput`, `verify` clears
`lastVerify` when accepted into `pendingVerify`, and `pollVerify` updates the ghost failure flags
when `sig.verifyOut` and `lastVerify` hold an answered request. -/
@[expose] def SigMonitorState.input (i : Fin 2) (x : SigInput) (s : SigMonitorState) :
    Option SigOutput × SigMonitorState :=
  let step := fsigOnInput i x s.sig
  if i = 1 then
    match x with
    | .verify _ _ _ =>
      if s.sig.pendingVerify.isNone then
        (step.1, { s with sig := step.2, lastVerify := none })
      else
        (step.1, { s with sig := step.2 })
    | .pollVerify =>
      match s.sig.verifyOut, s.lastVerify with
      | some b, some (pk, msg, sig) =>
        let forged' := s.forged || (b && (s.sig.vk == some pk) &&
          !hasSignedMsg s.sig.signedPairs msg)
        let inconsistent' := s.inconsistent ||
          s.seenVerdicts.any fun (pk₀, msg₀, sig₀, b₀) =>
            pk₀ == pk && msg₀ == msg && sig₀ == sig && b₀ != b
        let incomplete' := s.incomplete ||
          (!b && (s.sig.vk == some pk) && hasSignedPair s.sig.signedPairs msg sig)
        (step.1, { s with
          sig := step.2
          seenVerdicts := (pk, msg, sig, b) :: s.seenVerdicts
          forged := forged'
          inconsistent := inconsistent'
          incomplete := incomplete' })
      | _, _ => (step.1, { s with sig := step.2 })
    | _ => (step.1, { s with sig := step.2 })
  else
    (step.1, { s with sig := step.2 })

/-- Backdoor transition of `fsigMonitor`: runs `fsigOnBackdoor` and records the answered request
`(pk, msg, sig)` into `lastVerify` on `deliverVerify`. -/
@[expose] def SigMonitorState.backdoor (q : SigBackQ) (s : SigMonitorState) :
    SigBackR × SigMonitorState :=
  let step := fsigOnBackdoor q s.sig
  let last' := match q with
    | .deliverVerify _ =>
      match s.sig.pendingVerify with
      | some req => some req
      | none => s.lastVerify
    | _ => s.lastVerify
  (step.1, { s with sig := step.2, lastVerify := last' })

/-- Instrumented version of `fsig` whose replies and ledger updates are identical to `fsig`. -/
@[expose] def fsigMonitor :
    IdealFunctionality 2 SigInput SigOutput SigBackQ SigBackR where
  State := SigMonitorState
  init _ C := pure { sig := { signerCorrupt := decide ((0 : Fin 2) ∈ C) } }
  onInput i x s := pure (SigMonitorState.input i x s)
  onBackdoor q s := pure (SigMonitorState.backdoor q s)

/-- Concrete security game running `execMachine fsigMonitor.toProtocol A κ C` on environment `Z`
and evaluating the Boolean flag `ev`. -/
@[expose] noncomputable def sigEventGame {AdvQ AdvR : Type} (ev : SigSecurityEvent)
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 SigInput SigOutput AdvQ AdvR) (κ : ℕ) : Game :=
  ((ProbComp.eval (execMachine fsigMonitor.toProtocol A κ C).init).bind fun st₀ =>
    (Machine.closeEval
      ((execMachine fsigMonitor.toProtocol A κ C).runFrom (Z κ z) st₀)).map
      fun (_, (_, s)) => s.event ev)

/-! ### Observational equivalence with `fsig` -/

/-- `fsigMonitor` has the exact same `exec` distribution as `fsig` for every adversary `A`,
corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem exec_fsigMonitor_eq {AdvQ AdvR : Type}
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 SigInput SigOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec fsigMonitor.toProtocol A C Z κ z = exec fsig.toProtocol A C Z κ z := by
  refine exec_eq_of_protocol_map_state _ _ A C Z κ z SigMonitorState.sig
    (by simp [IdealFunctionality.toProtocol, fsig, fsigMonitor]) fun q s => ?_
  rcases q with ⟨i, x⟩ | qb <;>
    simp only [IdealFunctionality.toProtocol, fsig, fsigMonitor, StateT.run,
      ProbOracleComp.sample_pure, map_pure]
  · fin_cases i <;> cases x <;> dsimp only [SigMonitorState.input] <;>
      cases s.sig.verifyOut <;> cases s.lastVerify <;>
      first | rfl | (split_ifs <;> rfl)
  · cases qb <;> rfl

/-! ### Invariant lifting and unconditional zero-error bounds -/

private structure SigMonitorInv (checkSigner : Bool) (s : SigMonitorState) : Prop where
  sig : s.sig.Inv
  corrupt : checkSigner = true → s.sig.signerCorrupt = false
  last : ∀ ⦃pk msg sig b⦄, s.lastVerify = some (pk, msg, sig) → s.sig.verifyOut = some b →
    s.sig.Settled pk msg sig b
  seen : ∀ ⦃pk msg sig b⦄, (pk, msg, sig, b) ∈ s.seenVerdicts → s.sig.Settled pk msg sig b
  forged : checkSigner = true → s.forged = false
  inconsistent : s.inconsistent = false
  incomplete : s.incomplete = false

private theorem sigMonitorInv_keep {checkSigner : Bool} {s : SigMonitorState}
    (hs : SigMonitorInv checkSigner s) {sig' : SigState}
    (hInv' : sig'.Inv) (hcor' : checkSigner = true → sig'.signerCorrupt = false)
    (hvo : sig'.verifyOut = s.sig.verifyOut)
    (hSet : ∀ ⦃pk msg sig b⦄, s.sig.Settled pk msg sig b → sig'.Settled pk msg sig b := by
      exact fun _ _ _ _ h => h) :
    SigMonitorInv checkSigner { s with sig := sig' } :=
  ⟨hInv', hcor', fun _ _ _ _ hL hV => hSet (hs.last hL (hvo.symm.trans hV)),
    fun _ _ _ _ hm => hSet (hs.seen hm), hs.forged, hs.inconsistent, hs.incomplete⟩

private theorem pollVerify_flags_false {checkSigner : Bool} {s : SigMonitorState}
    (hs : SigMonitorInv checkSigner s) {pk msg sig : List Bool} {b : Bool}
    (hSet : s.sig.Settled pk msg sig b) :
    (checkSigner = true → (s.forged || (b && (s.sig.vk == some pk) &&
      !hasSignedMsg s.sig.signedPairs msg)) = false) ∧
    (s.inconsistent || s.seenVerdicts.any fun (pk₀, msg₀, sig₀, b₀) =>
      pk₀ == pk && msg₀ == msg && sig₀ == sig && b₀ != b) = false ∧
    (s.incomplete || (!b && (s.sig.vk == some pk) &&
      hasSignedPair s.sig.signedPairs msg sig)) = false := by
  refine ⟨fun hc1 => ?_, ?_, ?_⟩
  · cases hb : b <;> by_cases hvk : s.sig.vk = some pk <;> simp [hs.forged hc1, hvk]
    obtain ⟨sig', hmem⟩ : ∃ sig', (sig', msg) ∈ s.sig.signedPairs := (hb ▸ hSet).elim
      (fun h => ⟨sig, h.2.2⟩) (fun h => hs.sig.accepted pk msg sig (hs.corrupt hc1) hvk h)
    simpa [hasSignedMsg] using ⟨sig', hmem⟩
  · rw [hs.inconsistent, Bool.false_or, Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨⟨pk₀, msg₀, sig₀, b₀⟩, hm, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hp
    rcases hp with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩
    exact hne ((hs.sig.verdict_of_settled (hs.seen hm) true).symm.trans
      (hs.sig.verdict_of_settled hSet true))
  · cases hb : b <;> by_cases hvk : s.sig.vk = some pk <;> simp [hs.incomplete, hvk]
    simpa [hasSignedPair, Bool.eq_false_iff] using
      (hb ▸ hSet).elim (fun h => nomatch h.1) (fun h => hs.sig.rejected pk msg sig hvk h)

private theorem sigMonitorInv_onInput {checkSigner : Bool} (i : Fin 2) (x : SigInput)
    {s : SigMonitorState} (hs : SigMonitorInv checkSigner s) :
    SigMonitorInv checkSigner (SigMonitorState.input i x s).2 := by
  by_cases hi : i = 0
  · subst hi
    exact sigMonitorInv_keep hs (hs.sig.onInput 0 x) hs.corrupt (by
      cases x <;> dsimp only [fsigOnInput, SigSlots.onInput, SigSlots.onSigner] <;>
        first | rfl | (split_ifs <;> rfl))
  · obtain rfl : i = 1 := Fin.ext (by omega)
    cases x with
    | pollVerify =>
      have hk := sigMonitorInv_keep hs (hs.sig.onInput 1 .pollVerify) hs.corrupt rfl
      simp only [SigMonitorState.input, ↓reduceIte]
      cases hv : s.sig.verifyOut with
      | none => exact hk
      | some b => cases hl : s.lastVerify with
        | none => simpa [hl] using hk
        | some req =>
          obtain ⟨pk, msg, sig⟩ := req
          obtain ⟨hf', hi', hc'⟩ := pollVerify_flags_false hs (hs.last hl hv)
          refine ⟨hs.sig.onInput 1 _, hs.corrupt, fun _ _ _ _ hL hV =>
            hs.last (hl.trans (by simpa using hL)) hV, fun _ _ _ _ hm => ?_, hf', hi', hc'⟩
          rcases List.mem_cons.1 hm with ⟨rfl, rfl, rfl, rfl⟩ | hold
          · exact hs.last hl hv
          · exact hs.seen hold
    | verify pk' msg' sig' =>
      simp only [SigMonitorState.input, ↓reduceIte]
      split_ifs with hp
      · exact ⟨hs.sig.onInput 1 _, hs.corrupt, fun _ _ _ _ hL => by simp at hL,
          hs.seen, hs.forged, hs.inconsistent, hs.incomplete⟩
      · exact sigMonitorInv_keep hs (hs.sig.onInput 1 _) hs.corrupt
          (by simp [fsigOnInput, SigSlots.onInput, SigSlots.onVerifier,
            show s.sig.pendingVerify ≠ none by simpa using hp])
    | _ => exact sigMonitorInv_keep hs (hs.sig.onInput 1 _) hs.corrupt rfl

private theorem sigMonitorInv_onBackdoor {checkSigner : Bool} (q : SigBackQ)
    {s : SigMonitorState} (hs : SigMonitorInv checkSigner s) :
    SigMonitorInv checkSigner (SigMonitorState.backdoor q s).2 := by
  have hcor : checkSigner = true → (fsigOnBackdoor q s.sig).2.signerCorrupt = false := fun hc1 =>
    (fsigOnBackdoor_signerCorrupt q s.sig).trans (hs.corrupt hc1)
  cases q with
  | deliverVerify ok =>
    cases hp : s.sig.pendingVerify with
    | none => simpa [SigMonitorState.backdoor, fsigOnBackdoor, hp] using hs
    | some req =>
      obtain ⟨pk', msg', sig'⟩ := req
      refine ⟨hs.sig.onBackdoor _, hcor, fun pk msg sig b hL hV => ?_,
        fun _ _ _ _ hm => hs.sig.settled_onBackdoor (hs.seen hm) _,
        hs.forged, hs.inconsistent, hs.incomplete⟩
      simp only [SigMonitorState.backdoor, Option.some.injEq, Prod.mk.injEq,
        fsigOnBackdoor, hp] at hL hV
      rcases hL with ⟨rfl, rfl, rfl⟩
      exact hV ▸ SigState.settled_deliverVerify hp ok
  | _ =>
    refine sigMonitorInv_keep hs (hs.sig.onBackdoor _) hcor ?_
      fun _ _ _ _ hm => hs.sig.settled_onBackdoor hm _
    first
    | rfl
    | (dsimp only [fsigOnBackdoor]
       cases s.sig.pendingSign <;> try dsimp only
       all_goals split_ifs
       all_goals rfl)

/-- Every monitored failure event under `fsigMonitor` has exact distribution `PMF.pure false`
(assuming honest signer `0 ∉ C` for `.forgery`). -/
theorem sigEventGame_eq_pure_false {AdvQ AdvR : Type} (ev : SigSecurityEvent)
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hev : ev = .forgery → (0 : Fin 2) ∉ C)
    (z : List Bool) (Z : Environment 2 SigInput SigOutput AdvQ AdvR) (κ : ℕ) :
    sigEventGame ev A C z Z κ = PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    dsimp only [sigEventGame] at hb
    supp_cases hb with ⟨st₀, hst₀, ⟨out, ⟨stA₁, s₁⟩⟩, hrun, rfl⟩
    have hP₀ : st₀.2 = { sig := { signerCorrupt := decide ((0 : Fin 2) ∈ C) } } := by
      have hmem := (mem_support_execMachine_init hst₀).2
      simp only [corruptRouter, IdealFunctionality.toProtocol, fsigMonitor,
        ProbComp.eval_pure, PMF.support_pure] at hmem
      exact Set.mem_singleton_iff.mp hmem
    have hInit : SigMonitorInv (decide (ev = .forgery)) st₀.2 := hP₀ ▸
      ⟨SigState.inv_init _, fun hcs => by simp [hev (of_decide_eq_true hcs)],
        by simp, by simp, by simp, rfl, rfl⟩
    have hFin : SigMonitorInv (decide (ev = .forgery)) s₁ := by
      refine execMachine_invariant_of_mem_support_runFrom fsigMonitor.toProtocol A κ C
        (fun a b => SigMonitorInv _ a → SigMonitorInv _ b) (fun _ h => h)
        (fun hab hbc h => hbc (hab h)) (fun q₀ s₀ r hr => ?_) (Z κ z) st₀ hrun hInit
      rcases q₀ with ⟨i, x⟩ | q₀ <;>
        simp only [IdealFunctionality.toProtocol, fsigMonitor, StateT.run,
          ProbOracleComp.sample_pure, Machine.closeEval_pure] at hr
      · exact fun h => (PMF.mem_support_pure_iff _ _).mp hr ▸ sigMonitorInv_onInput i x h
      · exact fun h => (PMF.mem_support_pure_iff _ _).mp hr ▸ sigMonitorInv_onBackdoor q₀ h
    cases ev <;>
      first | exact hFin.forged rfl | exact hFin.inconsistent | exact hFin.incomplete

/-- **Concrete `0`-error unforgeability of `fsig`.** Whenever signer `0 ∉ C`, verifier `1` never
accepts an unsigned message under `fsig`'s registered key, for every adversary `A`, environment `Z`,
and resource predicate `Within`. -/
theorem fsig_unforgeable_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 SigInput SigOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (sigEventGame .forgery A C z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => (Game.succProbability_eq_zero_iff.mpr
    (sigEventGame_eq_pure_false .forgery A (fun _ => h0) z Z κ)).le

/-- **Concrete `0`-error verdict consistency of `fsig`.** For every adversary `A`, corruption set
`C`, environment `Z`, and resource predicate `Within`, two `pollVerify` observations on the same
`(pk, msg, sig)` triple never disagree. -/
theorem fsig_consistent_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 SigInput SigOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (sigEventGame .inconsistency A C z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => (Game.succProbability_eq_zero_iff.mpr
    (sigEventGame_eq_pure_false .inconsistency A (fun h => by cases h) z Z κ)).le

/-- **Concrete `0`-error completeness of `fsig`.** For every adversary `A`, corruption set `C`,
environment `Z`, and resource predicate `Within`, verifier `1` never rejects a delivered signature
`(sig, msg)` under the registered key. -/
theorem fsig_complete_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 SigInput SigOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (sigEventGame .incompleteness A C z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => (Game.succProbability_eq_zero_iff.mpr
    (sigEventGame_eq_pure_false .incompleteness A (fun h => by cases h) z Z κ)).le

/-- Evaluating `sigEventGame` against the dummy adversary collapses `execMachine` directly to
running `Z` against `corruptRouter C (fsigMonitor.toProtocol κ C)`. -/
theorem sigEventGame_dummyAdversary (ev : SigSecurityEvent)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR)) (κ : ℕ) :
    sigEventGame ev (dummyAdversary 2 _ _) C z Z κ =
      (Machine.closeEval ((corruptRouter C (fsigMonitor.toProtocol κ C)).runFrom
        (Z κ z) { sig := { signerCorrupt := decide ((0 : Fin 2) ∈ C) } })).map
        fun res => res.2.event ev := by
  refine (eval_execMachine_dummyAdversary_runFrom fsigMonitor.toProtocol κ C (Z κ z)
    (fun res => res.2.event ev)).trans ?_
  simp only [IdealFunctionality.toProtocol, fsigMonitor, ProbComp.eval_pure, PMF.pure_bind]
  rfl

end Cslib.Crypto.Protocols.UC
