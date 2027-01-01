/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW.Defs
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Plain-Model Unauthenticated-Network Impossibility for `fAuthGMW`

This module proves original concrete quantitative trade-offs and sharp asymptotic statistical
call-bounded UC impossibility theorems at `C = empty` (all `n` parties honest) for any plain-model
unauthenticated-network protocol `PlainAuthGMWProtocol` (`Defs.lean`) targeting `fAuthGMW n cap`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW.lean`), built on the polymorphic
plain-model engine (`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain.lean`).

## Attacks and quantitative trade-offs

1. **Single-session wire/opening impersonation (`forgeEnv`):** for any peer `peer != (sc k).target`,
   any final poll `(sc k).poll : AuthGMWInput n`, and any predicate satisfying
   `(sc k).pred none = false` (covering `queryWire` with `hasWireReady`, `queryOpen` with
   `hasOpenedBit b`, and `aborted` across all input and gate wires), `forgeEnv` keeps only
   `(sc k).target` active and simulates every other party locally over unauthenticated
   `step`/`deliver` queries. Real probability equals `P.acceptProb` (matching `honestEnv`). Ideal
   probability against `fAuthGMW n cap` at `C = empty` is `0` (`PMF.pure false`) for every
   unbounded simulator `Sim`, giving exact advantage `P.acceptProb`.
2. **Two-session MITM wire-bit equivocation (`mitmEnv`):** for any `owner != target`, wire `w`,
   and bits `b1 != b0`, Session A runs honest `owner` committing wire `w` only to `(owner, b0)`
   while Session B runs honest `target` polling `queryOpen w` for `hasOpenedBit b1`. Even when
   `n = 2` so both parties participate across the two sessions, real joint probability is
   `acceptProb (scA k) * acceptProb (scB k)` while ideal probability against `fAuthGMW n cap` at
   `C = empty` is `0` (`PMF.pure false`) for every unbounded `Sim`, giving exact advantage
   `acceptProb (scA k) * acceptProb (scB k)`.

## Contrast with `fAuthGMW`'s hybrid guarantees

`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMWConcrete.lean` proves unconditional
`0`-error unanimous wire/opening consensus (`fAuthGMW_consensus_succWithin`) and pre-opening
privacy (`fAuthGMW_preOpen_indistinguishableWithin`), while `UC/Constructions/` realizes
`fAuthGMW` from committed OT and broadcast hybrids. Without setup over an unauthenticated network,
even a multi-phase random-mask handshake protocol cannot prevent impersonation or MITM bit
equivocation.

## Honest scope and model boundaries

- `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are statistical, call-bounded notions:
  local computation is unbounded, `Environment.PolyBounded` counts private samples plus external
  queries (`isQueryBounded_forgeEnv`, `isQueryBounded_mitmEnv`), and `TypedPush` counts only
  external queries (`isExtQueryBounded_forgeEnv`, `isExtQueryBounded_mitmEnv`).
- Asymptotic impossibility theorems require only non-negligible completeness and eventual
  (`Filter.atTop`) call/scenario bounds, with no constant completeness floor and no bounds on
  unused parties or empty schedules.
- Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
- `PlainNetProtocol.toProtocol` never overwrites an honest party's local I/O output.
- Closed non-vacuous `private example` witnesses cover deterministic forwarding (`acceptProb = 1`
  for `n = 2` and `n = 3`, refuting `Realizes` via both `forgeEnv` and `mitmEnv`), fractional
  half-forwarding (`0 < acceptProb = 1/2 < 1`, MITM advantage `1/4`), a rejecting protocol
  (`acceptProb = 0`), and a two-phase random-mask handshake protocol (`acceptProb = 1`). Ideal-side
  non-degeneracy (`PMF.pure true` on honest two-party runs of `fAuthGMW 2 (fun _ => 1)`) is
  witnessed in `CslibFrontier/Crypto/Protocols/UC/Impossibility/AuthGMW/Ideal.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.advantage_forgeEnv_eq_acceptProb`,
  `advantage_mitmEnv_equiv_eq_mul`: exact quantitative advantage identities.
* `Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.not_emulatesDummyWithin_fAuthGMW_forge`,
  `not_realizesWithin_fAuthGMW_forge`, `not_realizes_fAuthGMW_forge`,
  `not_emulatesDummyWithin_fAuthGMW_equiv`, `not_realizesWithin_fAuthGMW_equiv`,
  `not_realizes_fAuthGMW_equiv`: concrete single-`k` and sharp asymptotic statistical UC
  impossibility theorems against `fAuthGMW n cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework, static
  corruptions, and unauthenticated-network setup limitations.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (background context for multi-party Boolean circuit evaluation).
-/

namespace Cslib.Crypto.Protocols.UC.AuthGMWImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Quantitative advantage identities -/

/-- Exact single-session wire/opening impersonation advantage at `C = empty` equals
`P.acceptProb` for every simulator `Sim` (even computationally unbounded). -/
public theorem advantage_forgeEnv_eq_acceptProb {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (sc : ℕ → AuthGMWScenario n) (peer : Fin n)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : peer ≠ (sc κ).target) (hpred : (sc κ).pred none = false) :
    advantage P.toProtocol (fAuthGMW n cap).toProtocol (dummyAdversary n _ _) Sim ∅
        (forgeEnv P sc) κ z = P.acceptProb κ (sc κ) :=
  advantage_forgeEnv_eq_acceptProb_of_ideal_false (fAuthGMW n cap) P sc Sim κ z
    (eval_exec_fAuthGMW_forgeEnv_eq_pure_false cap P sc peer Sim κ z hne hpred)

/-- Exact two-session MITM wire-bit equivocation advantage at `C = empty` equals
`P.acceptProb (scA k) * P.acceptProb (scB k)` for every simulator `Sim` (even unbounded). -/
public theorem advantage_mitmEnv_equiv_eq_mul {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (owner target : Fin n)
    (scA scB : ℕ → AuthGMWScenario n) (w : ℕ) (b₀ b₁ : Bool)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : owner ≠ target) (hb : b₁ ≠ b₀)
    (htB : (scB κ).target = target) (hpollB : (scB κ).poll = .queryOpen w)
    (hpredB : (scB κ).pred = hasOpenedBit b₁)
    (hA : ∀ q ∈ (scA κ).inputs, q.1 = owner → WireCommittedTo w owner b₀ q.2)
    (hPollA : (scA κ).target = owner → WireCommittedTo w owner b₀ (scA κ).poll) :
    advantage P.toProtocol (fAuthGMW n cap).toProtocol (dummyAdversary n _ _) Sim ∅
        (mitmEnv P owner target scA scB) κ z =
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ) :=
  advantage_mitmEnv_eq_mul_of_ideal_false (fAuthGMW n cap) P hne scA scB Sim κ z
    (eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false cap P owner target scA scB w b₀ b₁ Sim κ z
      hne hb htB hpollB hpredB hA hPollA)

/-! ### Concrete single-`k` and sharp asymptotic UC impossibility -/

/-- Concrete single-`k` statistical impossibility against `dummyAdversary` via wire/opening
impersonation (`forgeEnv`). Requires pointwise call bounds only at `k` and only on locally
simulated peers/steps. -/
public theorem not_emulatesDummyWithin_fAuthGMW_forge {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (sc : AuthGMWScenario n) (peer : Fin n)
    (pD q : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hInit : ∀ i, i ≠ sc.target → (P.init κ i).IsQueryBounded tInit)
    (hStep : SessionStepBounded P κ sc.target sc tStep)
    (hq : (n - 1) * tInit + sc.queryBound * (tStep + 1) ≤ q.eval κ)
    (hne : peer ≠ sc.target) (hpred : sc.pred none = false)
    (hgap : err q κ < P.acceptProb κ sc) :
    ¬ EmulatesDummyWithin P.toProtocol (fAuthGMW n cap).toProtocol pD err :=
  not_emulatesDummyWithin_forgeEnv (fAuthGMW n cap) P sc pD q err κ hInit hStep hq
    (fun Sim => eval_exec_fAuthGMW_forgeEnv_eq_pure_false cap P (fun _ => sc) peer Sim κ []
      hne hpred) hgap

/-- Concrete single-`k` statistical UC impossibility (`RealizesWithin`) via wire/opening
impersonation (`forgeEnv`). -/
public theorem not_realizesWithin_fAuthGMW_forge {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (sc : AuthGMWScenario n) (peer : Fin n)
    (g q : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hInit : ∀ i, i ≠ sc.target → (P.init κ i).IsQueryBounded tInit)
    (hStep : SessionStepBounded P κ sc.target sc tStep)
    (hq : (n - 1) * tInit + sc.queryBound * (tStep + 1) ≤ q.eval κ)
    (hne : peer ≠ sc.target) (hpred : sc.pred none = false)
    (hgap : err 1 q κ < P.acceptProb κ sc) :
    ¬ RealizesWithin P.toProtocol (fAuthGMW n cap) g err :=
  not_realizesWithin_forgeEnv (fAuthGMW n cap) P sc g q err κ hInit hStep hq
    (fun Sim => eval_exec_fAuthGMW_forgeEnv_eq_pure_false cap P (fun _ => sc) peer Sim κ []
      hne hpred) hgap

/-- Sharp asymptotic statistical UC impossibility (`Realizes`) via wire/opening impersonation
(`forgeEnv`): requires only non-negligible completeness and eventual call/scenario bounds. -/
public theorem not_realizes_fAuthGMW_forge {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (sc : ℕ → AuthGMWScenario n) (peer : ℕ → Fin n)
    (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ᶠ κ in Filter.atTop,
      ∀ i, i ≠ (sc κ).target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStep : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ (sc κ).target (sc κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (sc κ).queryBound ≤ pB.eval κ)
    (hne : ∀ᶠ κ in Filter.atTop, peer κ ≠ (sc κ).target)
    (hpred : ∀ᶠ κ in Filter.atTop, (sc κ).pred none = false)
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (sc κ)) :
    ¬ Realizes P.toProtocol (fAuthGMW n cap) :=
  not_realizes_forgeEnv (fAuthGMW n cap) P sc pInit pStep pB hInit hStep hpB
    (fun Sim => by
      filter_upwards [hne, hpred] with κ h1 h2
      exact eval_exec_fAuthGMW_forgeEnv_eq_pure_false cap P sc (peer κ) Sim κ [] h1 h2) hacc

/-- Concrete single-`k` statistical impossibility against `dummyAdversary` via two-session MITM
wire-bit equivocation (`mitmEnv`). -/
public theorem not_emulatesDummyWithin_fAuthGMW_equiv {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (owner target : Fin n)
    (scA scB : AuthGMWScenario n) (w : ℕ) (b₀ b₁ : Bool)
    (pD q : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hne : owner ≠ target) (hb : b₁ ≠ b₀) (htB : scB.target = target)
    (hpollB : scB.poll = .queryOpen w) (hpredB : scB.pred = hasOpenedBit b₁)
    (hA : ∀ x ∈ scA.inputs, x.1 = owner → WireCommittedTo w owner b₀ x.2)
    (hPollA : scA.target = owner → WireCommittedTo w owner b₀ scA.poll)
    (hInitA : ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded tInit)
    (hInitB : ∀ i, i ≠ target → (P.init κ i).IsQueryBounded tInit)
    (hStepA : SessionStepBounded P κ owner scA tStep)
    (hStepB : SessionStepBounded P κ target scB tStep)
    (hq : 2 * ((n - 1) * tInit) + (scA.queryBound + scB.queryBound) * (tStep + 1) ≤ q.eval κ)
    (hgap : err q κ < P.acceptProb κ scA * P.acceptProb κ scB) :
    ¬ EmulatesDummyWithin P.toProtocol (fAuthGMW n cap).toProtocol pD err :=
  not_emulatesDummyWithin_mitmEnv (fAuthGMW n cap) P hne scA scB pD q err κ
    hInitA hInitB hStepA hStepB hq
    (fun Sim => eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false cap P owner target
      (fun _ => scA) (fun _ => scB) w b₀ b₁ Sim κ [] hne hb htB hpollB hpredB hA hPollA) hgap

/-- Concrete single-`k` statistical UC impossibility (`RealizesWithin`) via two-session MITM
wire-bit equivocation (`mitmEnv`). -/
public theorem not_realizesWithin_fAuthGMW_equiv {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (owner target : Fin n)
    (scA scB : AuthGMWScenario n) (w : ℕ) (b₀ b₁ : Bool)
    (g q : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hne : owner ≠ target) (hb : b₁ ≠ b₀) (htB : scB.target = target)
    (hpollB : scB.poll = .queryOpen w) (hpredB : scB.pred = hasOpenedBit b₁)
    (hA : ∀ x ∈ scA.inputs, x.1 = owner → WireCommittedTo w owner b₀ x.2)
    (hPollA : scA.target = owner → WireCommittedTo w owner b₀ scA.poll)
    (hInitA : ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded tInit)
    (hInitB : ∀ i, i ≠ target → (P.init κ i).IsQueryBounded tInit)
    (hStepA : SessionStepBounded P κ owner scA tStep)
    (hStepB : SessionStepBounded P κ target scB tStep)
    (hq : 2 * ((n - 1) * tInit) + (scA.queryBound + scB.queryBound) * (tStep + 1) ≤ q.eval κ)
    (hgap : err 1 q κ < P.acceptProb κ scA * P.acceptProb κ scB) :
    ¬ RealizesWithin P.toProtocol (fAuthGMW n cap) g err :=
  not_realizesWithin_mitmEnv (fAuthGMW n cap) P hne scA scB g q err κ
    hInitA hInitB hStepA hStepB hq
    (fun Sim => eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false cap P owner target
      (fun _ => scA) (fun _ => scB) w b₀ b₁ Sim κ [] hne hb htB hpollB hpredB hA hPollA) hgap

/-- Sharp asymptotic statistical UC impossibility (`Realizes`) via two-session MITM wire-bit
equivocation (`mitmEnv`): requires only non-negligible product completeness and eventual
call/scenario bounds. -/
public theorem not_realizes_fAuthGMW_equiv {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (owner target : Fin n)
    (scA scB : ℕ → AuthGMWScenario n) (w : ℕ → ℕ) (b₀ b₁ : ℕ → Bool)
    (pInit pStep pB : Polynomial ℕ) (hne : owner ≠ target)
    (hInitA : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hInitB : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStepA : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ owner (scA κ) (pStep.eval κ))
    (hStepB : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ target (scB κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (scA κ).queryBound + (scB κ).queryBound ≤ pB.eval κ)
    (hb : ∀ᶠ κ in Filter.atTop, b₁ κ ≠ b₀ κ)
    (htB : ∀ᶠ κ in Filter.atTop, (scB κ).target = target)
    (hpollB : ∀ᶠ κ in Filter.atTop, (scB κ).poll = .queryOpen (w κ))
    (hpredB : ∀ᶠ κ in Filter.atTop, (scB κ).pred = hasOpenedBit (b₁ κ))
    (hA : ∀ᶠ κ in Filter.atTop,
      ∀ q ∈ (scA κ).inputs, q.1 = owner → WireCommittedTo (w κ) owner (b₀ κ) q.2)
    (hPollA : ∀ᶠ κ in Filter.atTop,
      (scA κ).target = owner → WireCommittedTo (w κ) owner (b₀ κ) (scA κ).poll)
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ Realizes P.toProtocol (fAuthGMW n cap) :=
  not_realizes_mitmEnv (fAuthGMW n cap) P hne scA scB pInit pStep pB
    hInitA hInitB hStepA hStepB hpB
    (fun Sim => by
      filter_upwards [hb, htB, hpollB, hpredB, hA, hPollA] with κ h1 h2 h3 h4 h5 h6
      exact eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false cap P owner target scA scB (w κ)
        (b₀ κ) (b₁ κ) Sim κ [] hne h1 h2 h3 h4 h5 h6) hacc

/-! ### Concrete witness protocols and closed non-vacuous examples -/

private structure ForwardAuthGMWState : Type where
  wireBit : Option Bool := none
  opened : Bool := false

private def plainForwardAuthGMW (n : ℕ) :
    PlainAuthGMWProtocol n ForwardAuthGMWState (Option Bool × Bool) where
  init _ _ := pure {}
  onInput _ i x s :=
    match x with
    | .commitInput _ owner b =>
      if i = owner then pure (none, { s with wireBit := some b }) else pure (none, s)
    | .openTo _ _ => pure (none, { s with opened := true })
    | .queryWire _ => pure (if s.wireBit.isSome then some .wireReady else none, s)
    | .queryOpen _ =>
      pure (if s.opened then s.wireBit.map .opened else none, s)
    | .gate _ _ => pure (none, s)
  send _ _ _ s := pure (some (s.wireBit, s.opened), s)
  recv _ _ _ m d :=
    pure { wireBit := m.1.or d.wireBit, opened := d.opened || m.2 }

private noncomputable def halfAuthGMW (n : ℕ) :
    PlainAuthGMWProtocol n ForwardAuthGMWState (Option Bool × Bool) where
  init _ _ := pure {}
  onInput := (plainForwardAuthGMW n).onInput
  send _ _ _ s := do
    let coin ← ProbComp.uniform Bool
    pure (if coin then some (s.wireBit, s.opened) else none, s)
  recv := (plainForwardAuthGMW n).recv

private def openSc {n : ℕ} (owner target : Fin n) (b : Bool) : AuthGMWScenario n :=
  { preSched := []
    inputs := [(owner, .commitInput 0 owner b), (owner, .openTo 0 target)]
    postSched := [(owner, target)]
    target := target
    poll := .queryOpen 0
    pred := hasOpenedBit b }

private theorem plainForwardAuthGMW_acceptProb {n : ℕ} {owner target : Fin n}
    (hne : owner ≠ target) (κ : ℕ) (b : Bool) :
    (plainForwardAuthGMW n).acceptProb κ (openSc owner target b) = 1 := by
  rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  simp only [openSc, runDirectSched, directSchedStep, directDeliverStep, runDirectInputs, pure_bind]
  rw [initMap_pure_eq _ κ {} (fun _ => rfl)]
  simp [plainForwardAuthGMW, hasOpenedBit, List.mem_finRange,
    Function.update_of_ne (Ne.symm hne), Game.succProbability_pure_true]

private theorem halfAuthGMW_acceptProb {n : ℕ} {owner target : Fin n}
    (hne : owner ≠ target) (κ : ℕ) (b : Bool) :
    (halfAuthGMW n).acceptProb κ (openSc owner target b) = (1 / 2 : ℝ≥0) := by
  rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  refine (congrArg Game.succProbability (?_ : _ = (ProbComp.uniform Bool).eval)).trans ?_
  · simp only [openSc, runDirectSched, directSchedStep, directDeliverStep, runDirectInputs,
      pure_bind]
    rw [initMap_pure_eq _ κ {} (fun _ => rfl)]
    simp only [halfAuthGMW, plainForwardAuthGMW, List.mem_finRange, ↓reduceIte,
      Function.update_self, pure_bind, bind_assoc, ProbComp.eval_bind]
    refine (congrArg (PMF.bind _) (funext fun coin => ?_)).trans (PMF.bind_pure _)
    cases coin <;> simp [hasOpenedBit, Function.update_of_ne (Ne.symm hne)]
  · simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

private def rejectAuthGMW : PlainAuthGMWProtocol 2 Unit Unit where
  init _ _ := pure ()
  onInput _ _ _ s := pure (none, s)
  send _ _ _ s := pure (none, s)
  recv _ _ _ _ s := pure s

private noncomputable def handshakeAuthGMW :
    PlainAuthGMWProtocol 2 (Option Bool × Option Bool) (Bool × Bool) where
  init _ _ := pure (none, none)
  onInput _ i x s :=
    match x with
    | .commitInput _ owner b =>
      if i = owner then pure (none, (s.1, some b)) else pure (none, s)
    | .queryOpen _ => pure (s.2.map .opened, s)
    | _ => pure (none, s)
  send _ src _ s :=
    if src = 0 then
      match s.1, s.2 with
      | none, _ => do
        let k ← ProbComp.uniform Bool
        pure (some (false, k), (some k, s.2))
      | some k, some b => pure (some (true, xor k b), (some k, none))
      | some _, none => pure (none, s)
    else
      match s.1 with
      | some k => pure (some (false, k), s)
      | none => pure (none, s)
  recv _ _ _ m s :=
    match m.1 with
    | false => pure (some m.2, s.2)
    | true => pure (s.1, some (xor (s.1.getD false) m.2))

private theorem plainForwardAuthGMW_stepBounded (n κ : ℕ) (active : Fin n)
    (sc : AuthGMWScenario n) :
    SessionStepBounded (plainForwardAuthGMW n) κ active sc 0 :=
  SessionStepBounded.of_forall
    (fun _ x _ => by
      cases x <;> dsimp only [plainForwardAuthGMW]
      · split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
      all_goals exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ => OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ => OracleComp.IsCostBounded.pure _ 0)

-- Closed `n = 2` and `n = 3` asymptotic witnesses against `fAuthGMW _ (fun _ => 1)` via both
-- single-session impersonation (`forgeEnv`) and two-session MITM bit equivocation (`mitmEnv`).
private example :
    ¬ Realizes (plainForwardAuthGMW 2).toProtocol (fAuthGMW 2 fun _ => 1) ∧
      ¬ Realizes (plainForwardAuthGMW 3).toProtocol (fAuthGMW 3 fun _ => 1) := by
  refine ⟨not_realizes_fAuthGMW_equiv (fun _ => 1) (plainForwardAuthGMW 2) 0 1
      (fun _ => openSc 0 1 false) (fun _ => openSc 0 1 true) (fun _ => 0) (fun _ => false)
      (fun _ => true) 0 0 10 (by decide)
      (Filter.Eventually.of_forall fun _ _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (Filter.Eventually.of_forall fun _ _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (Filter.Eventually.of_forall fun κ => by
        rw [Polynomial.eval_zero]
        exact plainForwardAuthGMW_stepBounded 2 κ 0 _)
      (Filter.Eventually.of_forall fun κ => by
        rw [Polynomial.eval_zero]
        exact plainForwardAuthGMW_stepBounded 2 κ 1 _)
      (Filter.Eventually.of_forall fun _ => by simp [openSc, PlainNetScenario.queryBound])
      (Filter.Eventually.of_forall fun _ => by decide)
      (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ q hq _ => by
        simp only [openSc, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [WireCommittedTo])
      (Filter.Eventually.of_forall fun _ _ => trivial)
      (by
        simp_rw [plainForwardAuthGMW_acceptProb (by decide : (0 : Fin 2) ≠ 1), mul_one]
        exact not_negligible_const one_ne_zero),
    not_realizes_fAuthGMW_forge (fun _ => 1) (plainForwardAuthGMW 3)
      (fun _ => openSc 0 2 true) (fun _ => 0) 0 0 5
      (Filter.Eventually.of_forall fun _ _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (Filter.Eventually.of_forall fun κ => by
        rw [Polynomial.eval_zero]
        exact plainForwardAuthGMW_stepBounded 3 κ 2 _)
      (Filter.Eventually.of_forall fun _ => by simp [openSc, PlainNetScenario.queryBound])
      (Filter.Eventually.of_forall fun _ => by decide)
      (Filter.Eventually.of_forall fun _ => rfl)
      (by
        simp_rw [plainForwardAuthGMW_acceptProb (by decide : (0 : Fin 3) ≠ 2)]
        exact not_negligible_const one_ne_zero)⟩

-- Closed fractional witness (`0 < 1/2 < 1`, refuting `EmulatesDummyWithin` via `forgeEnv` at
-- `1/4` and via two-session MITM bit equivocation `mitmEnv` at `1/8`).
private example :
    0 < (halfAuthGMW 2).acceptProb 0 (openSc 0 1 true) ∧
      (halfAuthGMW 2).acceptProb 0 (openSc 0 1 true) < 1 ∧
      ¬ EmulatesDummyWithin (halfAuthGMW 2).toProtocol (fAuthGMW 2 fun _ => 1).toProtocol
          0 (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (halfAuthGMW 2).toProtocol (fAuthGMW 2 fun _ => 1).toProtocol
          0 (fun _ _ => (1 / 8 : ℝ≥0)) := by
  have hhalf : ∀ b, (halfAuthGMW 2).acceptProb 0 (openSc 0 1 b) = (1 / 2 : ℝ≥0) :=
    fun b => halfAuthGMW_acceptProb (by decide : (0 : Fin 2) ≠ 1) 0 b
  have hStep (active : Fin 2) (b : Bool) : SessionStepBounded (halfAuthGMW 2) 0 active
      (openSc 0 1 b) 1 :=
    SessionStepBounded.of_forall
      (fun _ x _ => by
        cases x <;> dsimp only [halfAuthGMW, plainForwardAuthGMW]
        · split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1
        all_goals exact OracleComp.IsCostBounded.pure _ 1)
      (fun _ _ _ => (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ _ _ => OracleComp.IsCostBounded.pure _ 1)
  refine ⟨by norm_num [hhalf], by norm_num [hhalf],
    not_emulatesDummyWithin_fAuthGMW_forge (fun _ => 1) (halfAuthGMW 2) (openSc 0 1 true) 0
      0 10 (fun _ _ => (1 / 4 : ℝ≥0)) 0
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0) (hStep 1 true)
      (by simp [openSc, PlainNetScenario.queryBound]) (by decide) rfl
      (by norm_num [hhalf]),
    not_emulatesDummyWithin_fAuthGMW_equiv (fun _ => 1) (halfAuthGMW 2) 0 1
      (openSc 0 1 false) (openSc 0 1 true) 0 false true 0 20 (fun _ _ => (1 / 8 : ℝ≥0)) 0
      (by decide) (by decide) rfl rfl rfl
      (fun x hx _ => by
        simp only [openSc, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [WireCommittedTo])
      (fun _ => trivial)
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
      (hStep 0 false) (hStep 1 true)
      (by simp [openSc, PlainNetScenario.queryBound])
      (by norm_num [hhalf])⟩

-- Closed zero-baseline witness (`acceptProb = 0`, matching `fAuthGMW`'s exact `0` baseline).
private example :
    rejectAuthGMW.acceptProb 0 (openSc 0 1 true) = 0 := by
  rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  simp only [openSc, runDirectSched, directSchedStep, runDirectInputs, pure_bind]
  rw [initMap_pure_eq _ 0 () (fun _ => rfl)]
  simp [rejectAuthGMW, hasOpenedBit, List.mem_finRange, Game.succProbability_pure_false]

-- Closed multi-phase random-mask handshake witness (`preSched = [(0, 1), (1, 0)]`,
-- `postSched = [(0, 1)]`, `acceptProb = 1`, refuting `Realizes`).
private example :
    ¬ Realizes handshakeAuthGMW.toProtocol (fAuthGMW 2 fun _ => 1) := by
  let sc : AuthGMWScenario 2 :=
    { preSched := [(0, 1), (1, 0)]
      inputs := [(0, .commitInput 0 0 true)]
      postSched := [(0, 1)]
      target := 1
      poll := .queryOpen 0
      pred := hasOpenedBit true }
  refine not_realizes_fAuthGMW_forge (fun _ => 1) handshakeAuthGMW (fun _ => sc) (fun _ => 0)
    0 1 8
    (Filter.Eventually.of_forall fun _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (Filter.Eventually.of_forall fun κ =>
      ⟨fun p _ _ _ => by
          simp only [Polynomial.eval_one]
          cases p.2 <;> dsimp only [handshakeAuthGMW]
          · split_ifs <;> exact OracleComp.IsCostBounded.pure _ 1
          all_goals exact OracleComp.IsCostBounded.pure _ 1,
       fun h => absurd rfl h,
       fun p _ _ s => by
          simp only [Polynomial.eval_one]
          by_cases hs : p.1 = 0
          · simp only [handshakeAuthGMW, hs, ↓reduceIte]
            rcases s with ⟨_ | k, _ | b⟩
            · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
            · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
            · exact OracleComp.IsCostBounded.pure _ 1
            · exact OracleComp.IsCostBounded.pure _ 1
          · simp only [handshakeAuthGMW, hs, ↓reduceIte]
            rcases s with ⟨_ | k, _⟩ <;> exact OracleComp.IsCostBounded.pure _ 1,
       fun _ _ _ m _ => by
          simp only [Polynomial.eval_one, handshakeAuthGMW]
          cases m.1 <;> exact OracleComp.IsCostBounded.pure _ 1⟩)
    (Filter.Eventually.of_forall fun _ => by simp [sc, PlainNetScenario.queryBound])
    (Filter.Eventually.of_forall fun _ => by decide)
    (Filter.Eventually.of_forall fun _ => rfl) ?_
  have h1 : ∀ κ, handshakeAuthGMW.acceptProb κ sc = 1 := fun κ => by
    rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
    refine (congrArg Game.succProbability ?_).trans Game.succProbability_pure_true
    simp only [sc, runDirectSched, directSchedStep, directDeliverStep, runDirectInputs]
    rw [initMap_pure_eq _ κ (none, none) (fun _ => rfl)]
    simp only [handshakeAuthGMW, List.mem_finRange, ↓reduceIte,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), pure_bind, bind_assoc,
      ProbComp.eval_bind]
    refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
    cases k <;> simp [hasOpenedBit]
  simp_rw [h1]
  exact not_negligible_const one_ne_zero

end Cslib.Crypto.Protocols.UC.AuthGMWImpossibility
