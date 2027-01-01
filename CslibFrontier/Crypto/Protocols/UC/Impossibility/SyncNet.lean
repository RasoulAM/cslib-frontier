/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Defs
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Ideal
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Plain-Model Unauthenticated-Network Impossibility for `fSyncNet`

This module proves original concrete quantitative MITM trade-offs and statistical call-bounded UC
impossibility theorems at `C = empty` (all `n` parties honest) for any plain-model
unauthenticated-network protocol `PlainSyncNetProtocol` (`Defs.lean`) targeting `fSyncNet n rounds
W` (`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncNet.lean`), built on the polymorphic
plain-model engine (`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain.lean`).

## Attacks and quantitative trade-offs

1. **Active sender impersonation (`forgeEnv`, packet delivery):** for any `sender != (sc k).target`,
   `forgeEnv` never activates `sender` (nor any peer `p != target`), simulating them locally
   against honest `target` over unauthenticated `step`/`deliver` queries. Real probability equals
   `P.acceptProb` (matching `honestEnv`). Ideal probability against `fSyncNet` at `C = empty` is
   `0` (`PMF.pure false`) for every unbounded simulator `Sim`, giving exact advantage
   `P.acceptProb`.
2. **Active PKI impersonation (`forgeEnv`, key registration):** the same `forgeEnv` never activates
   `sender`, so `pks sender = none` holds identically in `fSyncNet` at `C = empty` (`PMF.pure false`
   for every unbounded simulator `Sim`), giving exact advantage `P.acceptProb`.
3. **Active two-session MITM packet substitution (`mitmEnv`, `pkt1` absent from honest inputs):**
   with `sender != target`, Session A runs honest `sender` against local peers and Session B runs
   local peers against honest `target`. Real joint probability is
   `acceptProb (scA k) * acceptProb (scB k)`; ideal probability against `fSyncNet` at `C = empty`
   is `0` (`PMF.pure false`) for every unbounded `Sim`, giving exact advantage
   `acceptProb (scA k) * acceptProb (scB k)`.
4. **Active two-session MITM PKI equivocation (`mitmEnv`, `pk1 != pk0`):** Session A registers at
   most `pk0` at honest `sender`, and Session B checks `pks sender = some pk1` at honest `target`.
   First-write-wins round-`0` registration forces `pks sender` to stay `none` or `some pk0`, giving
   ideal `PMF.pure false` and exact advantage `acceptProb (scA k) * acceptProb (scB k)`.

## Contrast with `fSyncNet`'s hybrid guarantees

`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncNetConcrete.lean` proves unconditional
`0`-error PKI consistency and round consistency for all `C`, and `0`-error honest-origin delivery at
`C = empty`. Over a plain unauthenticated network without setup, even a multi-phase random-mask
handshake protocol cannot achieve any of these guarantees.

## Honest scope and model boundaries

- `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are statistical, call-bounded notions:
  local computation is unbounded, `Environment.PolyBounded` counts private samples plus external
  queries (`isQueryBounded_forgeEnv`, `isQueryBounded_mitmEnv`), and `TypedPush` counts only
  external queries (`isExtQueryBounded_forgeEnv`, `isExtQueryBounded_mitmEnv`).
- Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
- `PlainSyncNetProtocol.toProtocol` never overwrites an honest party's local I/O output.
- Closed non-vacuous `private example` witnesses instantiate a deterministic forwarding protocol
  (`acceptProb = 1` for `n = 2` and `n = 3`), a half-forwarding protocol
  (`0 < acceptProb = 1/2 < 1`, two-session MITM advantage `1/4`), a rejecting protocol
  (`acceptProb = 0`, matching `fSyncNet`'s exact `0` baseline), and a two-phase random-mask
  handshake protocol (`acceptProb = 1`).

## Main results

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.advantage_forgeEnv_pkt_eq_acceptProb`,
  `advantage_forgeEnv_pki_eq_acceptProb`, `advantage_mitmEnv_subst_eq_mul`,
  `advantage_mitmEnv_pki_eq_mul`: exact quantitative advantage identities.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.not_emulatesDummyWithin_fSyncNet_pkt`,
  `not_realizesWithin_fSyncNet_pkt`, `not_realizes_fSyncNet_pkt`,
  `not_emulatesDummyWithin_fSyncNet_pki`, `not_realizes_fSyncNet_pki`,
  `not_emulatesDummyWithin_fSyncNet_subst`, `not_emulatesDummyWithin_fSyncNet_pki_equiv`: concrete
  and asymptotic statistical UC impossibility theorems against `fSyncNet`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework, static
  corruptions, and unauthenticated-network setup limitations.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  Section 4 (background context for synchronous authenticated-round communication).
-/

namespace Cslib.Crypto.Protocols.UC.SyncNetImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Quantitative advantage identities and UC impossibility -/

/-- Exact single-session packet-impersonation advantage at `C = empty` equals `P.acceptProb`. -/
public theorem advantage_forgeEnv_pkt_eq_acceptProb {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pkt : W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ (sc κ).target)
    (hpred : (sc κ).pred = hasDeliveredPkt pkt) :
    advantage P.toProtocol (fSyncNet n rounds W).toProtocol (dummyAdversary n _ _) Sim ∅
        (forgeEnv P sc) κ z = P.acceptProb κ (sc κ) :=
  advantage_forgeEnv_eq_acceptProb_of_ideal_false (fSyncNet n rounds W) P
    (fun κ => (sc κ).toPlain) Sim κ z
    (eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false P sc sender pkt Sim κ z hne hpred)

/-- Exact single-session PKI-impersonation advantage at `C = empty` equals `P.acceptProb`. -/
public theorem advantage_forgeEnv_pki_eq_acceptProb {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pk : List Bool)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ (sc κ).target)
    (hpred : (sc κ).pred = hasRegisteredKey sender pk) :
    advantage P.toProtocol (fSyncNet n rounds W).toProtocol (dummyAdversary n _ _) Sim ∅
        (forgeEnv P sc) κ z = P.acceptProb κ (sc κ) :=
  advantage_forgeEnv_eq_acceptProb_of_ideal_false (fSyncNet n rounds W) P
    (fun κ => (sc κ).toPlain) Sim κ z
    (eval_exec_fSyncNet_forgeEnv_pki_eq_pure_false P sc sender pk Sim κ z hne hpred)

/-- Exact two-session MITM packet-substitution advantage at `C = empty` equals
`P.acceptProb (scA k) * P.acceptProb (scB k)`. -/
public theorem advantage_mitmEnv_subst_eq_mul {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pkt1 : W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ target) (htB : (scB κ).target = target)
    (hpredB : (scB κ).pred = hasDeliveredPkt pkt1)
    (hnoA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True)
    (hnoB : ∀ q ∈ (scB κ).inputs, q.1 = target →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True) :
    advantage P.toProtocol (fSyncNet n rounds W).toProtocol (dummyAdversary n _ _) Sim ∅
        (mitmEnv P sender target scA scB) κ z =
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ) :=
  advantage_mitmEnv_eq_mul_of_ideal_false (fSyncNet n rounds W) P hne
    (fun κ => (scA κ).toPlain) (fun κ => (scB κ).toPlain) Sim κ z
    (eval_exec_fSyncNet_mitmEnv_subst_eq_pure_false P sender target scA scB pkt1 Sim κ z
      htB hpredB hnoA hnoB)

/-- Exact two-session MITM PKI-equivocation advantage at `C = empty` equals
`P.acceptProb (scA k) * P.acceptProb (scB k)`. -/
public theorem advantage_mitmEnv_pki_eq_mul {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pk0 pk1 : List Bool)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ target) (hpk : pk1 ≠ pk0)
    (htB : (scB κ).target = target) (hpredB : (scB κ).pred = hasRegisteredKey sender pk1)
    (hkeyA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .registerKey pk => pk = pk0 | _ => True) :
    advantage P.toProtocol (fSyncNet n rounds W).toProtocol (dummyAdversary n _ _) Sim ∅
        (mitmEnv P sender target scA scB) κ z =
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ) :=
  advantage_mitmEnv_eq_mul_of_ideal_false (fSyncNet n rounds W) P hne
    (fun κ => (scA κ).toPlain) (fun κ => (scB κ).toPlain) Sim κ z
    (eval_exec_fSyncNet_mitmEnv_pki_eq_pure_false P sender target scA scB pk0 pk1 Sim κ z
      hne hpk htB hpredB hkeyA)

/-- Concrete statistical impossibility against `dummyAdversary` via packet impersonation. -/
public theorem not_emulatesDummyWithin_fSyncNet_pkt {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pkt : W) (pInit pStep pB pD : Polynomial ℕ)
    (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hInit : ∀ κ' i, (P.init κ' i).IsQueryBounded (pInit.eval κ'))
    (hIn : ∀ κ' i x s, (P.onInput κ' i x s).IsQueryBounded (pStep.eval κ'))
    (hS : ∀ κ' src dst s, (P.send κ' src dst s).IsQueryBounded (pStep.eval κ'))
    (hR : ∀ κ' dst src m s, (P.recv κ' dst src m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (sc κ').queryBound ≤ pB.eval κ')
    (hne : sender ≠ (sc κ).target) (hpred : (sc κ).pred = hasDeliveredPkt pkt)
    (hgap : err (Polynomial.C n * pInit + pB * (pStep + 1)) κ < P.acceptProb κ (sc κ)) :
    ¬ EmulatesDummyWithin P.toProtocol (fSyncNet n rounds W).toProtocol pD err :=
  not_emulatesDummyWithin_forgeEnv (fSyncNet n rounds W) P (sc κ).toPlain pD
    (Polynomial.C n * pInit + pB * (pStep + 1)) err κ
    (fun i _ => hInit κ i) (SessionStepBounded.of_forall (hIn κ) (hS κ) (hR κ))
    (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le n 1))
        (Nat.mul_le_mul_right _ (hpB κ)))
    (fun Sim => eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false P (fun _ => sc κ) sender pkt Sim
      κ [] hne hpred) hgap

/-- Concrete statistical UC impossibility (`RealizesWithin`) via packet impersonation. -/
public theorem not_realizesWithin_fSyncNet_pkt {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pkt : W) (pInit pStep pB g : Polynomial ℕ)
    (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hInit : ∀ κ' i, (P.init κ' i).IsQueryBounded (pInit.eval κ'))
    (hIn : ∀ κ' i x s, (P.onInput κ' i x s).IsQueryBounded (pStep.eval κ'))
    (hS : ∀ κ' src dst s, (P.send κ' src dst s).IsQueryBounded (pStep.eval κ'))
    (hR : ∀ κ' dst src m s, (P.recv κ' dst src m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (sc κ').queryBound ≤ pB.eval κ')
    (hne : sender ≠ (sc κ).target) (hpred : (sc κ).pred = hasDeliveredPkt pkt)
    (hgap : err 1 (Polynomial.C n * pInit + pB * (pStep + 1)) κ < P.acceptProb κ (sc κ)) :
    ¬ RealizesWithin P.toProtocol (fSyncNet n rounds W) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fSyncNet_pkt P sc sender pkt pInit pStep pB pD (err 1) κ
      hInit hIn hS hR hpB hne hpred hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) via packet impersonation. -/
public theorem not_realizes_fSyncNet_pkt {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pkt : W) (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ κ i, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ i x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hS : ∀ κ src dst s, (P.send κ src dst s).IsQueryBounded (pStep.eval κ))
    (hR : ∀ κ dst src m s, (P.recv κ dst src m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (sc κ).queryBound ≤ pB.eval κ)
    (hne : ∀ κ, sender ≠ (sc κ).target) (hpred : ∀ κ, (sc κ).pred = hasDeliveredPkt pkt)
    {c : ℝ≥0} (hc : 0 < c) (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (sc κ)) :
    ¬ Realizes P.toProtocol (fSyncNet n rounds W) :=
  not_realizes_forgeEnv (fSyncNet n rounds W) P (fun κ => (sc κ).toPlain) pInit pStep pB
    (Filter.Eventually.of_forall fun κ i _ => hInit κ i)
    (Filter.Eventually.of_forall fun κ => SessionStepBounded.of_forall (hIn κ) (hS κ) (hR κ))
    (Filter.Eventually.of_forall hpB)
    (fun Sim => Filter.Eventually.of_forall fun κ =>
      eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false P sc sender pkt Sim κ [] (hne κ) (hpred κ))
    (fun h => not_negligible_const hc.ne' (negligible_of_eventually_le h hacc))

/-- Concrete statistical impossibility against `dummyAdversary` via PKI impersonation. -/
public theorem not_emulatesDummyWithin_fSyncNet_pki {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pk : List Bool) (pInit pStep pB pD : Polynomial ℕ)
    (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hInit : ∀ κ' i, (P.init κ' i).IsQueryBounded (pInit.eval κ'))
    (hIn : ∀ κ' i x s, (P.onInput κ' i x s).IsQueryBounded (pStep.eval κ'))
    (hS : ∀ κ' src dst s, (P.send κ' src dst s).IsQueryBounded (pStep.eval κ'))
    (hR : ∀ κ' dst src m s, (P.recv κ' dst src m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (sc κ').queryBound ≤ pB.eval κ')
    (hne : sender ≠ (sc κ).target) (hpred : (sc κ).pred = hasRegisteredKey sender pk)
    (hgap : err (Polynomial.C n * pInit + pB * (pStep + 1)) κ < P.acceptProb κ (sc κ)) :
    ¬ EmulatesDummyWithin P.toProtocol (fSyncNet n rounds W).toProtocol pD err :=
  not_emulatesDummyWithin_forgeEnv (fSyncNet n rounds W) P (sc κ).toPlain pD
    (Polynomial.C n * pInit + pB * (pStep + 1)) err κ
    (fun i _ => hInit κ i) (SessionStepBounded.of_forall (hIn κ) (hS κ) (hR κ))
    (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le n 1))
        (Nat.mul_le_mul_right _ (hpB κ)))
    (fun Sim => eval_exec_fSyncNet_forgeEnv_pki_eq_pure_false P (fun _ => sc κ) sender pk Sim
      κ [] hne hpred) hgap

/-- Asymptotic statistical UC impossibility (`Realizes`) via PKI impersonation. -/
public theorem not_realizes_fSyncNet_pki {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pk : List Bool) (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ κ i, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ i x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hS : ∀ κ src dst s, (P.send κ src dst s).IsQueryBounded (pStep.eval κ))
    (hR : ∀ κ dst src m s, (P.recv κ dst src m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (sc κ).queryBound ≤ pB.eval κ)
    (hne : ∀ κ, sender ≠ (sc κ).target) (hpred : ∀ κ, (sc κ).pred = hasRegisteredKey sender pk)
    {c : ℝ≥0} (hc : 0 < c) (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (sc κ)) :
    ¬ Realizes P.toProtocol (fSyncNet n rounds W) :=
  not_realizes_forgeEnv (fSyncNet n rounds W) P (fun κ => (sc κ).toPlain) pInit pStep pB
    (Filter.Eventually.of_forall fun κ i _ => hInit κ i)
    (Filter.Eventually.of_forall fun κ => SessionStepBounded.of_forall (hIn κ) (hS κ) (hR κ))
    (Filter.Eventually.of_forall hpB)
    (fun Sim => Filter.Eventually.of_forall fun κ =>
      eval_exec_fSyncNet_forgeEnv_pki_eq_pure_false P sc sender pk Sim κ [] (hne κ) (hpred κ))
    (fun h => not_negligible_const hc.ne' (negligible_of_eventually_le h hacc))

/-- Concrete statistical impossibility against `dummyAdversary` via two-session MITM packet
substitution: rules out error `< P.acceptProb (scA k) * P.acceptProb (scB k)`. -/
public theorem not_emulatesDummyWithin_fSyncNet_subst {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pkt1 : W) (pInit pStep pB pD : Polynomial ℕ)
    (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) (hne : sender ≠ target)
    (hInit : ∀ κ' i, (P.init κ' i).IsQueryBounded (pInit.eval κ'))
    (hIn : ∀ κ' i x s, (P.onInput κ' i x s).IsQueryBounded (pStep.eval κ'))
    (hS : ∀ κ' src dst s, (P.send κ' src dst s).IsQueryBounded (pStep.eval κ'))
    (hR : ∀ κ' dst src m s, (P.recv κ' dst src m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (scA κ').queryBound + (scB κ').queryBound ≤ pB.eval κ')
    (htB : (scB κ).target = target) (hpredB : (scB κ).pred = hasDeliveredPkt pkt1)
    (hnoA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True)
    (hnoB : ∀ q ∈ (scB κ).inputs, q.1 = target →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True)
    (hgap : err (2 * (Polynomial.C n * pInit) + pB * (pStep + 1)) κ <
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ EmulatesDummyWithin P.toProtocol (fSyncNet n rounds W).toProtocol pD err :=
  not_emulatesDummyWithin_mitmEnv (fSyncNet n rounds W) P hne (scA κ).toPlain (scB κ).toPlain pD
    (2 * (Polynomial.C n * pInit) + pB * (pStep + 1)) err κ
    (fun i _ => hInit κ i) (fun i _ => hInit κ i)
    (SessionStepBounded.of_forall (hIn κ) (hS κ) (hR κ))
    (SessionStepBounded.of_forall (hIn κ) (hS κ) (hR κ))
    (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_C, Polynomial.eval_one]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.sub_le n 1)))
        (Nat.mul_le_mul_right _ (hpB κ)))
    (fun Sim => eval_exec_fSyncNet_mitmEnv_subst_eq_pure_false P sender target
      (fun _ => scA κ) (fun _ => scB κ) pkt1 Sim κ [] htB hpredB hnoA hnoB) hgap

/-- Concrete statistical impossibility against `dummyAdversary` via two-session MITM PKI
equivocation: rules out error `< P.acceptProb (scA k) * P.acceptProb (scB k)`. -/
public theorem not_emulatesDummyWithin_fSyncNet_pki_equiv {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pk0 pk1 : List Bool) (pInit pStep pB pD : Polynomial ℕ)
    (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) (hne : sender ≠ target) (hpk : pk1 ≠ pk0)
    (hInit : ∀ κ' i, (P.init κ' i).IsQueryBounded (pInit.eval κ'))
    (hIn : ∀ κ' i x s, (P.onInput κ' i x s).IsQueryBounded (pStep.eval κ'))
    (hS : ∀ κ' src dst s, (P.send κ' src dst s).IsQueryBounded (pStep.eval κ'))
    (hR : ∀ κ' dst src m s, (P.recv κ' dst src m s).IsQueryBounded (pStep.eval κ'))
    (hpB : ∀ κ', (scA κ').queryBound + (scB κ').queryBound ≤ pB.eval κ')
    (htB : (scB κ).target = target) (hpredB : (scB κ).pred = hasRegisteredKey sender pk1)
    (hkeyA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .registerKey pk => pk = pk0 | _ => True)
    (hgap : err (2 * (Polynomial.C n * pInit) + pB * (pStep + 1)) κ <
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ EmulatesDummyWithin P.toProtocol (fSyncNet n rounds W).toProtocol pD err :=
  not_emulatesDummyWithin_mitmEnv (fSyncNet n rounds W) P hne (scA κ).toPlain (scB κ).toPlain pD
    (2 * (Polynomial.C n * pInit) + pB * (pStep + 1)) err κ
    (fun i _ => hInit κ i) (fun i _ => hInit κ i)
    (SessionStepBounded.of_forall (hIn κ) (hS κ) (hR κ))
    (SessionStepBounded.of_forall (hIn κ) (hS κ) (hR κ))
    (by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_C, Polynomial.eval_one]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.sub_le n 1)))
        (Nat.mul_le_mul_right _ (hpB κ)))
    (fun Sim => eval_exec_fSyncNet_mitmEnv_pki_eq_pure_false P sender target
      (fun _ => scA κ) (fun _ => scB κ) pk0 pk1 Sim κ [] hne hpk htB hpredB hkeyA) hgap

/-! ### Concrete witness protocols and closed non-vacuous examples -/

private structure ForwardSyncNetState (n : ℕ) (W : Type) : Type where
  round : ℕ := 0
  pks : Fin n → Option (List Bool) := fun _ => none
  pkts : Finset W := ∅
  pendingKey : Option (List Bool) := none
  pendingPkts : Finset W := ∅

private def plainForwardSyncNetProtocol (n : ℕ) (W : Type) [DecidableEq W] :
    PlainSyncNetProtocol n W (ForwardSyncNetState n W) (Option (List Bool) × Finset W) where
  init _ _ := pure {}
  onInput _ i x s :=
    match x with
    | .registerKey pk =>
      pure (some .ack, { s with pks := Function.update s.pks i (some pk), pendingKey := some pk })
    | .readInbox => pure (some (.inbox s.round true s.pks s.pkts), s)
    | .sendRound r ps =>
      pure (some .ack, { s with round := max s.round (r + 1), pendingPkts := ps })
  send _ _ _ s := pure (some (s.pendingKey, s.pendingPkts), s)
  recv _ _ src m d :=
    let pks' := match m.1 with | some pk => Function.update d.pks src (some pk) | none => d.pks
    pure { d with round := max d.round 1, pks := pks', pkts := d.pkts ∪ m.2 }

private noncomputable def halfSyncNetProtocol (n : ℕ) (W : Type) [DecidableEq W] :
    PlainSyncNetProtocol n W (ForwardSyncNetState n W) (Option (List Bool) × Finset W) where
  init _ _ := pure {}
  onInput _ i x s :=
    match x with
    | .registerKey pk =>
      pure (some .ack, { s with pks := Function.update s.pks i (some pk), pendingKey := some pk })
    | .readInbox => pure (some (.inbox s.round true s.pks s.pkts), s)
    | .sendRound r ps =>
      pure (some .ack, { s with round := max s.round (r + 1), pendingPkts := ps })
  send _ _ _ s := do
    let b ← ProbComp.uniform Bool
    pure (if b then some (s.pendingKey, s.pendingPkts) else none, s)
  recv _ _ src m d :=
    let pks' := match m.1 with | some pk => Function.update d.pks src (some pk) | none => d.pks
    pure { d with round := max d.round 1, pks := pks', pkts := d.pkts ∪ m.2 }

private theorem plainForwardSyncNetProtocol_pkt_acceptGame {n : ℕ} {W : Type} [DecidableEq W]
    {sender target : Fin n} (hne : sender ≠ target) (κ : ℕ) (pkt : W) :
    (plainForwardSyncNetProtocol n W).acceptGame κ
        { preSched := [], inputs := [(sender, .sendRound 0 {pkt})],
          postSched := [(sender, target)], target := target, pred := hasDeliveredPkt pkt } =
      PMF.pure true := by
  simp only [PlainSyncNetProtocol.acceptGame, PlainNetProtocol.acceptGame, SyncNetScenario.toPlain,
    MultiPartyPlain.runDirectSched, directSchedStep, directDeliverStep,
    MultiPartyPlain.runDirectInputs, pure_bind]
  rw [MultiPartyPlain.initMap_pure_eq _ κ {} (fun _ => rfl)]
  simp [plainForwardSyncNetProtocol, hasDeliveredPkt, List.mem_finRange,
    Function.update_of_ne (Ne.symm hne)]

private theorem plainForwardSyncNetProtocol_pkt_acceptProb {n : ℕ} {W : Type} [DecidableEq W]
    {sender target : Fin n} (hne : sender ≠ target) (κ : ℕ) (pkt : W) :
    (plainForwardSyncNetProtocol n W).acceptProb κ
        { preSched := [], inputs := [(sender, .sendRound 0 {pkt})],
          postSched := [(sender, target)], target := target, pred := hasDeliveredPkt pkt } = 1 := by
  rw [PlainSyncNetProtocol.acceptProb, PlainNetProtocol.acceptProb,
    show PlainNetProtocol.acceptGame (plainForwardSyncNetProtocol n W) κ _ = PMF.pure true from
      plainForwardSyncNetProtocol_pkt_acceptGame hne κ pkt]
  exact Game.succProbability_pure_true

private theorem plainForwardSyncNetProtocol_pki_acceptProb {n : ℕ} {W : Type} [DecidableEq W]
    {sender target : Fin n} (hne : sender ≠ target) (κ : ℕ) (pk : List Bool) :
    (plainForwardSyncNetProtocol n W).acceptProb κ
        { preSched := [], inputs := [(sender, .registerKey pk)],
          postSched := [(sender, target)], target := target,
          pred := hasRegisteredKey sender pk } = 1 := by
  rw [PlainSyncNetProtocol.acceptProb, PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  simp only [SyncNetScenario.toPlain, MultiPartyPlain.runDirectSched, directSchedStep,
    directDeliverStep, MultiPartyPlain.runDirectInputs, pure_bind]
  rw [MultiPartyPlain.initMap_pure_eq _ κ {} (fun _ => rfl)]
  simp [plainForwardSyncNetProtocol, hasRegisteredKey, List.mem_finRange,
    Function.update_of_ne (Ne.symm hne), Game.succProbability_pure_true]

private theorem halfSyncNetProtocol_pkt_acceptProb {n : ℕ} {W : Type} [DecidableEq W]
    {sender target : Fin n} (hne : sender ≠ target) (κ : ℕ) (pkt : W) :
    (halfSyncNetProtocol n W).acceptProb κ
        { preSched := [], inputs := [(sender, .sendRound 0 {pkt})],
          postSched := [(sender, target)], target := target, pred := hasDeliveredPkt pkt } =
      (1 / 2 : ℝ≥0) := by
  rw [PlainSyncNetProtocol.acceptProb, PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  refine (congrArg Game.succProbability (?_ : _ = (ProbComp.uniform Bool).eval)).trans ?_
  · simp only [SyncNetScenario.toPlain, MultiPartyPlain.runDirectSched, directSchedStep,
      directDeliverStep, MultiPartyPlain.runDirectInputs, pure_bind]
    rw [MultiPartyPlain.initMap_pure_eq _ κ {} (fun _ => rfl)]
    simp only [halfSyncNetProtocol, List.mem_finRange, ↓reduceIte, Function.update_self,
      Function.update_of_ne (Ne.symm hne), pure_bind, bind_assoc, ProbComp.eval_bind,
      Finset.empty_union, max_eq_right (Nat.zero_le 1)]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp [hasDeliveredPkt, Function.update_of_ne (Ne.symm hne)]
  · simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

private theorem halfSyncNetProtocol_pki_acceptProb {n : ℕ} {W : Type} [DecidableEq W]
    {sender target : Fin n} (hne : sender ≠ target) (κ : ℕ) (pk : List Bool) :
    (halfSyncNetProtocol n W).acceptProb κ
        { preSched := [], inputs := [(sender, .registerKey pk)],
          postSched := [(sender, target)], target := target,
          pred := hasRegisteredKey sender pk } = (1 / 2 : ℝ≥0) := by
  rw [PlainSyncNetProtocol.acceptProb, PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  refine (congrArg Game.succProbability (?_ : _ = (ProbComp.uniform Bool).eval)).trans ?_
  · simp only [SyncNetScenario.toPlain, MultiPartyPlain.runDirectSched, directSchedStep,
      directDeliverStep, MultiPartyPlain.runDirectInputs, pure_bind]
    rw [MultiPartyPlain.initMap_pure_eq _ κ {} (fun _ => rfl)]
    simp only [halfSyncNetProtocol, List.mem_finRange, ↓reduceIte, Function.update_self,
      Function.update_of_ne (Ne.symm hne), pure_bind, bind_assoc, ProbComp.eval_bind,
      Finset.empty_union, max_eq_right (Nat.zero_le 1)]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp [hasRegisteredKey, Function.update_of_ne (Ne.symm hne)]
  · simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

private def rejectSyncNetProtocol : PlainSyncNetProtocol 2 Bool Unit Unit where
  init _ _ := pure ()
  onInput _ _ _ s := pure (some (.inbox 0 false (fun _ => none) ∅), s)
  send _ _ _ s := pure (none, s)
  recv _ _ _ _ s := pure s

private noncomputable def handshakeSyncNetProtocol :
    PlainSyncNetProtocol 2 Bool (Option Bool × Option Bool × Finset Bool) (Bool × Bool) where
  init _ _ := pure (none, none, ∅)
  onInput _ _ x s :=
    match x with
    | .sendRound _ ps => pure (some .ack, (s.1, if true ∈ ps then some true else none, s.2.2))
    | .readInbox => pure (some (.inbox 1 true (fun _ => none) s.2.2), s)
    | .registerKey _ => pure (some .ack, s)
  send _ src _ s :=
    if src = 0 then
      match s.1, s.2.1 with
      | none, _ => do
        let k ← ProbComp.uniform Bool
        pure (some (false, k), (some k, s.2.1, s.2.2))
      | some k, some b => pure (some (true, xor k b), (some k, none, s.2.2))
      | some _, none => pure (none, s)
    else
      match s.1 with
      | some k => pure (some (false, k), s)
      | none => pure (none, s)
  recv _ _ _ m s :=
    match m.1 with
    | false => pure (some m.2, s.2.1, s.2.2)
    | true => pure (s.1, s.2.1, insert (xor (s.1.getD false) m.2) s.2.2)

-- Closed asymptotic packet-impersonation witness against `fSyncNet 2 1 Bool`.
private example :
    ¬ Realizes (plainForwardSyncNetProtocol 2 Bool).toProtocol (fSyncNet 2 1 Bool) :=
  not_realizes_fSyncNet_pkt (plainForwardSyncNetProtocol 2 Bool)
    (fun _ => { preSched := [], inputs := [(0, .sendRound 0 {true})], postSched := [(0, 1)],
                target := 1, pred := hasDeliveredPkt true })
    0 true 0 0 4
    (fun _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ x _ => by
      simp only [Polynomial.eval_zero, plainForwardSyncNetProtocol]
      cases x <;> exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ => by simp [SyncNetScenario.queryBound, PlainNetScenario.queryBound,
      SyncNetScenario.toPlain])
    (fun _ => by decide) (fun _ => rfl) (c := 1) one_pos
    (Filter.Eventually.of_forall fun κ => by
      rw [plainForwardSyncNetProtocol_pkt_acceptProb (by decide : (0 : Fin 2) ≠ 1)])

-- Closed `n = 3` multi-party PKI-impersonation witness against `fSyncNet 3 1 Bool`.
private example :
    ¬ Realizes (plainForwardSyncNetProtocol 3 Bool).toProtocol (fSyncNet 3 1 Bool) :=
  not_realizes_fSyncNet_pki (plainForwardSyncNetProtocol 3 Bool)
    (fun _ => { preSched := [], inputs := [(0, .registerKey [true])], postSched := [(0, 2)],
                target := 2, pred := hasRegisteredKey 0 [true] })
    0 [true] 0 0 4
    (fun _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ x _ => by
      simp only [Polynomial.eval_zero, plainForwardSyncNetProtocol]
      cases x <;> exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ => by simp [SyncNetScenario.queryBound, PlainNetScenario.queryBound,
      SyncNetScenario.toPlain])
    (fun _ => by decide) (fun _ => rfl) (c := 1) one_pos
    (Filter.Eventually.of_forall fun κ => by
      rw [plainForwardSyncNetProtocol_pki_acceptProb (by decide : (0 : Fin 3) ≠ 2)])

-- Closed fractional witness (`0 < 1/2 < 1`, refuting `EmulatesDummyWithin` via `forgeEnv` at
-- `1/4` and via two-session MITM packet substitution and PKI equivocation at `1/8`).
private example :
    let scPkt (b : Bool) : SyncNetScenario 2 Bool :=
      { preSched := [], inputs := [(0, .sendRound 0 {b})], postSched := [(0, 1)],
        target := 1, pred := hasDeliveredPkt b }
    0 < (halfSyncNetProtocol 2 Bool).acceptProb 0 (scPkt true) ∧
      (halfSyncNetProtocol 2 Bool).acceptProb 0 (scPkt true) < 1 ∧
      ¬ EmulatesDummyWithin (halfSyncNetProtocol 2 Bool).toProtocol (fSyncNet 2 1 Bool).toProtocol
          0 (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (halfSyncNetProtocol 2 Bool).toProtocol (fSyncNet 2 1 Bool).toProtocol
          0 (fun _ _ => (1 / 8 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (halfSyncNetProtocol 2 Bool).toProtocol (fSyncNet 2 1 Bool).toProtocol
          0 (fun _ _ => (1 / 8 : ℝ≥0)) := by
  intro scPkt
  let scPki (pk : List Bool) : SyncNetScenario 2 Bool :=
    { preSched := [], inputs := [(0, .registerKey pk)], postSched := [(0, 1)],
      target := 1, pred := hasRegisteredKey 0 pk }
  have hhalf : ∀ b, (halfSyncNetProtocol 2 Bool).acceptProb 0 (scPkt b) = (1 / 2 : ℝ≥0) :=
    fun b => halfSyncNetProtocol_pkt_acceptProb (by decide : (0 : Fin 2) ≠ 1) 0 b
  have hhalfK : ∀ pk, (halfSyncNetProtocol 2 Bool).acceptProb 0 (scPki pk) = (1 / 2 : ℝ≥0) :=
    fun pk => halfSyncNetProtocol_pki_acceptProb (by decide : (0 : Fin 2) ≠ 1) 0 pk
  have hIn : ∀ κ i x s, ((halfSyncNetProtocol 2 Bool).onInput κ i x s).IsQueryBounded
      ((1 : Polynomial ℕ).eval κ) := fun _ _ x _ => by
    simp only [Polynomial.eval_one, halfSyncNetProtocol]
    cases x <;> exact OracleComp.IsCostBounded.pure _ 1
  have hS : ∀ κ src dst s, ((halfSyncNetProtocol 2 Bool).send κ src dst s).IsQueryBounded
      ((1 : Polynomial ℕ).eval κ) := fun _ _ _ _ => by
    simp only [Polynomial.eval_one]
    exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  have hR : ∀ κ dst src m s, ((halfSyncNetProtocol 2 Bool).recv κ dst src m s).IsQueryBounded
      ((1 : Polynomial ℕ).eval κ) := fun _ _ _ _ _ => by
    simp only [Polynomial.eval_one, halfSyncNetProtocol]
    exact OracleComp.IsCostBounded.pure _ 1
  have h0 : ∀ κ i, ((halfSyncNetProtocol 2 Bool).init κ i).IsQueryBounded
      ((0 : Polynomial ℕ).eval κ) := fun _ _ => by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  refine ⟨by norm_num [hhalf], by norm_num [hhalf],
    not_emulatesDummyWithin_fSyncNet_pkt (halfSyncNetProtocol 2 Bool) (fun _ => scPkt true)
      0 true 0 1 4 0 (fun _ _ => (1 / 4 : ℝ≥0)) 0 h0 hIn hS hR
      (fun _ => by simp [scPkt, SyncNetScenario.queryBound, PlainNetScenario.queryBound,
        SyncNetScenario.toPlain])
      (by decide) rfl (by norm_num [hhalf]),
    not_emulatesDummyWithin_fSyncNet_subst (halfSyncNetProtocol 2 Bool) 0 1
      (fun _ => scPkt true) (fun _ => scPkt false) false 0 1 8 0 (fun _ _ => (1 / 8 : ℝ≥0)) 0
      (by decide) h0 hIn hS hR
      (fun _ => by simp [scPkt, SyncNetScenario.queryBound, PlainNetScenario.queryBound,
        SyncNetScenario.toPlain])
      rfl rfl
      (fun q hq _ => by
        simp only [scPkt, List.mem_singleton] at hq
        simp [hq])
      (fun q hq hi => by
        simp only [scPkt, List.mem_singleton] at hq
        rw [hq] at hi
        exact absurd hi (by decide))
      (by norm_num [hhalf]),
    not_emulatesDummyWithin_fSyncNet_pki_equiv (halfSyncNetProtocol 2 Bool) 0 1
      (fun _ => scPki [true]) (fun _ => scPki [false]) [true] [false] 0 1 8 0
      (fun _ _ => (1 / 8 : ℝ≥0)) 0 (by decide) (by decide) h0 hIn hS hR
      (fun _ => by simp [scPki, SyncNetScenario.queryBound, PlainNetScenario.queryBound,
        SyncNetScenario.toPlain])
      rfl rfl
      (fun q hq _ => by
        simp only [scPki, List.mem_singleton] at hq
        simp [hq])
      (by norm_num [hhalfK])⟩

-- Closed zero-baseline witness (`acceptProb = 0`, matching `fSyncNet`'s exact `0` baseline).
private example :
    rejectSyncNetProtocol.acceptProb 0
      { preSched := [], inputs := [(0, .sendRound 0 {true})], postSched := [(0, 1)],
        target := 1, pred := hasDeliveredPkt true } = 0 := by
  rw [PlainSyncNetProtocol.acceptProb, PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  simp only [SyncNetScenario.toPlain, MultiPartyPlain.runDirectSched, directSchedStep,
    MultiPartyPlain.runDirectInputs, pure_bind]
  rw [MultiPartyPlain.initMap_pure_eq _ 0 () (fun _ => rfl)]
  simp [rejectSyncNetProtocol, hasDeliveredPkt, List.mem_finRange, Game.succProbability_pure_false]

-- Closed multi-phase random-mask handshake witness (`preSched = [(0, 1), (1, 0)]`,
-- `postSched = [(0, 1)]`, `acceptProb = 1`, refuting `Realizes`).
private example :
    ¬ Realizes handshakeSyncNetProtocol.toProtocol (fSyncNet 2 1 Bool) :=
  not_realizes_fSyncNet_pkt handshakeSyncNetProtocol
    (fun _ => { preSched := [(0, 1), (1, 0)], inputs := [(0, .sendRound 0 {true})],
                postSched := [(0, 1)], target := 1, pred := hasDeliveredPkt true })
    0 true 0 1 8
    (fun _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ x _ => by
      simp only [Polynomial.eval_one]
      cases x <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ src _ s => by
      simp only [Polynomial.eval_one]
      by_cases hs : src = 0
      · simp only [handshakeSyncNetProtocol, hs, ↓reduceIte]
        rcases s with ⟨_ | k, _ | b, ps⟩
        · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
        · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
        · exact OracleComp.IsCostBounded.pure _ 1
        · exact OracleComp.IsCostBounded.pure _ 1
      · simp only [handshakeSyncNetProtocol, hs, ↓reduceIte]
        rcases s with ⟨_ | k, _, _⟩ <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ _ _ m _ => by
      simp only [Polynomial.eval_one, handshakeSyncNetProtocol]
      cases m.1 <;> exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ => by simp [SyncNetScenario.queryBound, PlainNetScenario.queryBound,
      SyncNetScenario.toPlain])
    (fun _ => by decide) (fun _ => rfl) (c := 1) one_pos
    (Filter.Eventually.of_forall fun κ => by
      rw [PlainSyncNetProtocol.acceptProb, PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
      refine le_of_eq ((congrArg Game.succProbability ?_).trans Game.succProbability_pure_true).symm
      simp only [SyncNetScenario.toPlain, MultiPartyPlain.runDirectSched, directSchedStep,
        directDeliverStep, MultiPartyPlain.runDirectInputs]
      rw [MultiPartyPlain.initMap_pure_eq _ κ (none, none, ∅) (fun _ => rfl)]
      simp only [handshakeSyncNetProtocol, List.mem_finRange, ↓reduceIte,
        Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), pure_bind, bind_assoc,
        ProbComp.eval_bind]
      refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
      cases k <;> simp [hasDeliveredPkt])

end Cslib.Crypto.Protocols.UC.SyncNetImpossibility
