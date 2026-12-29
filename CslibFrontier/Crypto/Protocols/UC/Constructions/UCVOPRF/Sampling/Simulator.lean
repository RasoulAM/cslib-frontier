/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.WordPorts
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnifiedRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sampling.Internal
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.SuppCases

/-!
# Fair-Coin Dyadic Verifiable `2HashDH` UC VOPRF Simulator and Sampling Bridge

Replaces every exact, non-dyadic `ProbComp.uniform` draw in `voprfSim`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVOPRF/Sim.lean`) with the fair-coin approximate
samplers `PrimeOrderGroupFamily.sampleExp`, `PrimeOrderGroupFamily.sampleNonzeroExp`, and
`OPRF.sampleUnitElemSampled`, reusing `voprfSimQueryStatus`, `voprfSimSampleH2`, `VOPRFSimCore`,
`VOPRFSimState`, and the five non-sampling branches of `voprfSimHandleNet` verbatim. Part of
`#8377`, `#11047`, `#10521`, and `#17987`.

Initialization performs no draws, and each activation of `voprfSimSampled` against `fvoprf` makes
at most `2` external queries (`voprfSimSampledHandle_isQueryBounded`) and stays within a
per-activation budget of `4` approximate draws (`1` for `voprfSimInitCoreSampled`, `1` for
`voprfSimSyncBlindedSampled`, and at most `2` for the body: `voprfSimHandleNetSampled` on
`deliverToServer` draws a nonzero DLEQ nonce and `H_chal`, while `voprfSimHandleROSampled` draws at
most `1`), yielding `CloseTo` distance at most `(4 * q) / 2 ^ κ` between
`compSim (voprfSimSampled F outBits) A` and `compSim (voprfSim F outBits) A` against `fvoprf` over
any `q`-query-bounded or `voprfReplyCap`-lowered `q`-query-bounded (`VOPRFElemBoundedAt`) absorbed
execution.

## Design for strict-PPT certification (not proved here)

Four off-invariant sanitization guards prepare `voprfSimSampled` for a separate `Adversary.IsPPT`
certificate (`PPTCertificate.preserve` over arbitrary stored states and truncated oracle replies)
without changing its behavior on reachable states against `fvoprf`:

1. `voprfSimSampledHandle` takes `κ` directly as a parameter instead of reading `s.secParam`, so
   unreachable states with oversized `s.secParam` cannot inflate `dyadicSample` or exponent
   sampling.
2. `voprfSimWithCoreSampled` checks `F.encDesc c₀.desc == F.encDesc st.param` after
   `voprfSimQueryStatus`, returning `(fallback, s)` unchanged on a mismatch (always `true` against
   `fvoprf`, whose `param` never changes; bounds `c₀.desc` by the truncated `status` reply).
3. `voprfSimEnsureHChalSampled` reduces cached challenges modulo `F.order c.desc` on lookup hits
   (a no-op on reachable states, where every cached challenge satisfies `ch < F.order c.desc`;
   prevents an unreachable oversized `hChalCache` entry from being copied into
   `simResp.proof.chal` on `deliverToServer`).
4. `voprfSimHandleNetSampled` checks `F.isElem (c.desc, pk)` on `deliverToServer` and
   `F.isElem (c.desc, pk) && F.isElem (c.desc, aSim)` on `deliverToClient` (always `true` on
   reachable states against `fvoprf`; prevents an unreachable oversized `simBlinded` word `aSim`
   from being copied into `hChalCache` via `dleqVerifyTranscript` and bounds every inserted
   transcript by `F.elemLenBound c.desc`).

## Model boundary

This module proves only the fair-coin simulator definitions, per-activation external query bound,
and `CloseTo` closeness to `voprfSim` in this library's two-party, single-session,
static-corruption, pull-based, local programmable-RO UC model (not ITM UC [Canetti2020]).
`Adversary.IsPPT` for `voprfSimSampled` and packaged `Computational.Witness` /
`Computational.EmulatesOn` are **not** proved here. All declarations are original formalizations
for this library.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimInitCoreSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimSyncBlindedSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimEnsureH1Sampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimEnsureHChalSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimHandleROSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimHandleNetSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimWithCoreSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimSampledHandle`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimSampled`: fair-coin unified dummy-adversary simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimEnsureHChalSampled_isQueryBounded`: external query bound
  `0` for `voprfSimEnsureHChalSampled` (private coin draws uncharged).
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfSimSampledHandle_isQueryBounded`: per-activation external
  query bound `2` for `voprfSimSampledHandle` (private coin draws uncharged).
* `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_eval_exec_voprfSimSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_eval_exec_voprfSimSampled_of_lowered`:
  `(4 * q) / 2 ^ κ` closeness between `voprfSimSampled` and `voprfSim` against `fvoprf`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  verifiable `2HashDH` VOPRF simulation.
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992] (locator not
  verified): DLEQ proof of equality of discrete logarithms.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3, pp. 454–456 (`2HashDH` / `OPRF1`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open Cslib.Crypto.Protocols.UC.OPRF.SamplingInternal
open Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal
open scoped NNReal

/-! ### Fair-coin dyadic unified simulator `voprfSimSampled` -/

/-- Initialize `VOPRFSimCore` from `st.param` using fair-coin `sampleNonzeroExp κ st.param` when
`0 ∉ C` (and no coin draw when `0 ∈ C` or already initialized). -/
@[expose] noncomputable def voprfSimInitCoreSampled (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool)) (s : VOPRFSimState F) :
    VSimProg F (VOPRFSimCore F) :=
  match s.core with
  | some c => pure c
  | none =>
    if (0 : Fin 2) ∈ C then pure { desc := st.param }
    else do
      let k ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ st.param)
      return { desc := st.param, simKey := k }

/-- Synchronize `simBlinded` with `st.pending` for an honest client (`1 ∉ C`) using
`OPRF.sampleUnitElemSampled`. -/
@[expose] noncomputable def voprfSimSyncBlindedSampled (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool)) (c : VOPRFSimCore F) :
    VSimProg F (VOPRFSimCore F) :=
  if (1 : Fin 2) ∈ C then pure c
  else if st.pending then
    match c.simBlinded with
    | some _ => pure c
    | none => do
      let p ← ProbOracleComp.sample (sampleUnitElemSampled F κ c.desc)
      return { c with simBlinded := some p }
  else pure { c with simBlinded := none }

/-- Look up or lazily sample the trapdoor `UnitScalar` for `H₁(c.desc, x)` using
`OPRF.sampleUnitElemSampled`. -/
@[expose] noncomputable def voprfSimEnsureH1Sampled (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (x : List Bool) (c : VOPRFSimCore F) : VSimProg F (UnitScalar × VOPRFSimCore F) :=
  match c.h1Trapdoor.lookup x with
  | some sc => pure (sc, c)
  | none => do
    let (sc, _) ← ProbOracleComp.sample (sampleUnitElemSampled F κ c.desc)
    return (sc, { c with h1Trapdoor := (x, sc) :: c.h1Trapdoor })

/-- Look up or lazily sample `H_chal(c.desc, tr)` using `PrimeOrderGroupFamily.sampleExp`. Cache
hits are reduced modulo `F.order c.desc` (a no-op on reachable states, where every cached challenge
is `< F.order c.desc`, and guarding additive state growth against unreachable oversized cache
entries). -/
@[expose] noncomputable def voprfSimEnsureHChalSampled (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (tr : DLEQTranscript) (c : VOPRFSimCore F) : VSimProg F (ℕ × VOPRFSimCore F) :=
  match c.hChalCache.lookup tr with
  | some ch => pure (ch % F.order c.desc, c)
  | none => do
    let ch ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp κ c.desc)
    return (ch, { c with hChalCache := (tr, ch) :: c.hChalCache })

/-- Simulate one `voprfROSampled` query inside `voprfSimSampled`, replacing `voprfSimEnsureH1`,
`voprfSimEnsureHChal`, `sampleUnitElem`, and uniform `ZMod` draws with their fair-coin counterparts
and reusing `voprfSimSampleH2`. -/
@[expose] noncomputable def voprfSimHandleROSampled (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : VOPRFROQuery F) (c : VOPRFSimCore F) :
    VSimProg F (VOPRFROValue × VOPRFSimCore F) :=
  match q with
  | .hashGroup d x =>
    if F.encDesc d == F.encDesc c.desc then do
      let (sc, c₁) ← voprfSimEnsureH1Sampled F κ x c
      return (.groupElem (blindWord F c.desc sc (F.encode c.desc (F.generator c.desc))), c₁)
    else
      let key := VOPRFROQuery.hashGroup d x
      match c.roOther.lookup key with
      | some v => pure (v, c)
      | none => do
        let (_, w) ← ProbOracleComp.sample (sampleUnitElemSampled F κ d)
        return (.groupElem w, { c with roOther := (key, .groupElem w) :: c.roOther })
  | .hashOut x u =>
    match c.h2Cache.lookup (x, u) with
    | some y => pure (.digest y, c)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (c.desc, u) then do
          let (sc, c₁) ← voprfSimEnsureH1Sampled F κ x c
          match ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F)
              (.inr (.offlineEval (unblindWord F c.desc sc u) x)) with
          | .inr (.evalResult (some y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => voprfSimSampleH2 F outBits κ x u c₁
        else voprfSimSampleH2 F outBits κ x u c
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then do
        let (sc, c₁) ← voprfSimEnsureH1Sampled F κ x c
        let pk := F.smul (c.desc, c.simKey, F.encode c.desc (F.generator c.desc))
        if u == blindWord F c.desc sc pk then
          match ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F)
              (.inl (1, .eval x)) with
          | .inl (some (.value y)) =>
            return (.digest y, { c₁ with h2Cache := ((x, u), y) :: c₁.h2Cache })
          | _ => voprfSimSampleH2 F outBits κ x u c₁
        else voprfSimSampleH2 F outBits κ x u c₁
      else voprfSimSampleH2 F outBits κ x u c
  | .hashChal d tr =>
    if F.encDesc d == F.encDesc c.desc then do
      let (ch, c₁) ← voprfSimEnsureHChalSampled F κ tr c
      return (.chal ch, c₁)
    else
      let key := VOPRFROQuery.hashChal d tr
      match c.roOther.lookup key with
      | some v => pure (v, c)
      | none => do
        let ch ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp κ d)
        return (.chal ch, { c with roOther := (key, .chal ch) :: c.roOther })

/-- Simulate one `voprfHybridSampled` network query against `fvoprf`, replacing the DLEQ nonce draw
and `voprfSimEnsureHChal` in `deliverToServer` and `deliverToClient` with `sampleNonzeroExp` and
`voprfSimEnsureHChalSampled`, guarding `pk` (and `aSim` on `deliverToClient`) with `F.isElem` for
additive state-growth safety on unreachable states, and delegating the remaining five non-sampling
branches directly to `voprfSimHandleNet`. -/
@[expose] noncomputable def voprfSimHandleNetSampled (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (st : VOPRFStatus F.Desc (List Bool)) (netQ : VOPRFNetQ)
    (c : VOPRFSimCore F) : VSimProg F (VOPRFNetR F.Desc × VOPRFSimCore F) :=
  match netQ with
  | .deliverToServer a => match st.committedKey with
    | none => pure (.ack, c)
    | some pk =>
      if F.isElem (c.desc, pk) && allowVDeliverToServer F C c.desc c.serverUsed st.allowed c.simResp
          (c.simBlinded.map Prod.snd) a then do
        let b := F.smul (c.desc, c.simKey, a)
        let r ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ c.desc)
        let tr := dleqCommitTranscript F c.desc pk a b (r : ZMod (F.order c.desc))
        let (ch, c₁) ← voprfSimEnsureHChalSampled F κ tr c
        let sResp := dleqRespond F c.desc (r : ZMod (F.order c.desc))
          (ch : ZMod (F.order c.desc)) (c.simKey : ZMod (F.order c.desc))
        return (.ack, { c₁ with
          simResp := some { evalElem := b, proof := { chal := ch, resp := sResp } }
          serverUsed := c₁.serverUsed + 1 })
      else pure (.ack, c)
  | .deliverToClient resp => match st.committedKey, c.simBlinded with
    | some pk, some (sc, aSim) =>
      if F.isElem (c.desc, pk) && F.isElem (c.desc, aSim) &&
          allowVDeliverToClient F C c.desc c.simResp resp then do
        let tr := dleqVerifyTranscript F c.desc pk aSim resp.evalElem resp.proof
        let (ch, c₁) ← voprfSimEnsureHChalSampled F κ tr c
        if ch == resp.proof.chal then
          if (0 : Fin 2) ∈ C then
            if unblindWord F c.desc sc resp.evalElem == pk then do
              let _ ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F) (.inr .deliver)
              return (.ack, { c₁ with simBlinded := none })
            else pure (.ack, c₁)
          else do
            let _ ← queryNet (NetQ := VOPRFIdealNetQ) (NetR := VOPRFIdealNetR F) (.inr .deliver)
            return (.ack, { c₁ with simResp := none, simBlinded := none })
        else pure (.ack, c₁)
      else pure (.ack, c)
    | _, _ => pure (.ack, c)
  | netQ' => voprfSimHandleNet F C st netQ' c

/-- Query `fvoprf.status`, initialize `VOPRFSimCore` via `voprfSimInitCoreSampled`, verify
`F.encDesc c₀.desc == F.encDesc st.param` (always `true` against `fvoprf`, and guarding additive
state growth against unreachable stored descriptors), synchronize `simBlinded`, and run
`k st c₁`. -/
@[expose] noncomputable def voprfSimWithCoreSampled {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (C : Finset (Fin 2)) (fallback : α)
    (k : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (α × VOPRFSimCore F))
    (s : VOPRFSimState F) : VSimProg F (α × VOPRFSimState F) := do
  let some st ← voprfSimQueryStatus F | return (fallback, s)
  let c₀ ← voprfSimInitCoreSampled F κ C st s
  if F.encDesc c₀.desc == F.encDesc st.param then
    let c₁ ← voprfSimSyncBlindedSampled F κ C st c₀
    let (r, c₂) ← k st c₁
    return (r, { s with core := some c₂ })
  else
    return (fallback, s)

/-- Explicit transition handler of `voprfSimSampled`, taking `κ` directly as a parameter rather
than reading `s.secParam`. -/
@[expose] noncomputable def voprfSimSampledHandle (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (s : VOPRFSimState F) :
    VSimProg F (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F) × VOPRFSimState F) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.inl netQ) =>
    voprfSimWithCoreSampled F κ C (.inr (.inl .ack)) (fun st c => do
      let (r, c') ← voprfSimHandleNetSampled F κ C st netQ c
      return (.inr (.inl r), c')) s
  | .inr (.inr (.inl (i, roQ))) =>
    if i ∈ C then
      voprfSimWithCoreSampled F κ C (.inr (.inr (.inl none))) (fun _ c => do
        let (v, c') ← voprfSimHandleROSampled F outBits κ C roQ c
        return (.inr (.inr (.inl (some v))), c')) s
    else pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr roQ)) =>
    voprfSimWithCoreSampled F κ C (.inr (.inr (.inr (.digest 0)))) (fun _ c => do
      let (v, c') ← voprfSimHandleROSampled F outBits κ C roQ c
      return (.inr (.inr (.inr v)), c')) s

/-- Fair-coin unified dummy-adversary simulator `voprfSimSampled F outBits` for `voprfRealSampled`
against `fvoprf` across all static corruption sets `C : Finset (Fin 2)`. -/
@[expose] noncomputable def voprfSimSampled (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) :
    ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFBackQ (List Bool)) (VOPRFBackR F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) := fun κ C => {
  State := VOPRFSimState F
  init := pure { secParam := κ }
  handle q s := voprfSimSampledHandle F outBits κ C q s }

/-! ### Per-activation external query bound -/

/-- `voprfSimEnsureHChalSampled` makes no external queries (private coin draws are uncharged). -/
theorem voprfSimEnsureHChalSampled_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (tr : DLEQTranscript) (c : VOPRFSimCore F) :
    (voprfSimEnsureHChalSampled F κ tr c).IsQueryBounded 0 := by
  unfold voprfSimEnsureHChalSampled
  cases c.hChalCache.lookup tr <;>
    first | exact .pure _ 0 | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0

private theorem qb_handleRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (roQ : VOPRFROQuery F) (c : VOPRFSimCore F) :
    (voprfSimHandleROSampled F outBits κ C roQ c).IsQueryBounded 1 := by
  have hh1 : ∀ x, (voprfSimEnsureH1Sampled F κ x c).IsQueryBounded 0 := fun x => by
    unfold voprfSimEnsureH1Sampled
    cases c.h1Trapdoor.lookup x <;>
      first | exact .pure _ 0 | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  have hh2 : ∀ x u c', (voprfSimSampleH2 F outBits κ x u c').IsQueryBounded 0 :=
    fun _ _ _ => ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  cases roQ with
  | hashGroup d x =>
    dsimp only [voprfSimHandleROSampled]
    split_ifs
    · exact (hh1 x).bind_pure.mono (Nat.zero_le 1)
    · cases c.roOther.lookup (.hashGroup d x) <;>
        first | exact .pure _ 1 | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 1
  | hashChal d tr =>
    dsimp only [voprfSimHandleROSampled]
    split_ifs
    · exact (voprfSimEnsureHChalSampled_isQueryBounded F κ tr c).bind_pure.mono (Nat.zero_le 1)
    · cases c.roOther.lookup (.hashChal d tr) <;>
        first | exact .pure _ 1 | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 1
  | hashOut x u =>
    dsimp only [voprfSimHandleROSampled]
    cases c.h2Cache.lookup (x, u) <;> try exact .pure _ 1
    dsimp only
    split_ifs
    all_goals try exact (hh2 x u c).mono (Nat.zero_le 1)
    all_goals
      refine ((hh1 x).bind (m := 1) fun (_, c₁) => ?_).mono (by omega)
      dsimp only
      try split_ifs
      all_goals try exact (hh2 x u c₁).mono (Nat.zero_le 1)
      exact ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => by
        rcases r with (_ | (_ | _)) | (_ | (_ | _)) <;>
          first | exact .pure _ 0 | exact hh2 x u c₁).mono (by omega)

/-- Every activation of `voprfSimSampledHandle` makes at most `2` external queries to `fvoprf`
(`voprfSimQueryStatus` plus at most one `registerKey`, `deliver`, `offlineEval`, or corrupted-client
`eval` query); private coin samples are uncharged. -/
theorem voprfSimSampledHandle_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) (s : VOPRFSimState F) :
    (voprfSimSampledHandle F outBits κ C q s).IsQueryBounded 2 := by
  have hwc : ∀ {α : Type} (fb : α)
      (k : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (α × VOPRFSimCore F)),
      (∀ st c, (k st c).IsQueryBounded 1) →
      (voprfSimWithCoreSampled F κ C fb k s).IsQueryBounded 2 := fun fb k hk => by
    have hst : (voprfSimQueryStatus F).IsQueryBounded 1 :=
      ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => by
        rcases r with _ | (_ | _) <;> exact .pure _ 0).mono (by omega)
    refine (hst.bind (m := 1) fun opt => ?_).mono (by omega)
    cases opt with
    | none => exact .pure _ 1
    | some st =>
      have hi : (voprfSimInitCoreSampled F κ C st s).IsQueryBounded 0 := by
        unfold voprfSimInitCoreSampled
        cases s.core <;> try exact .pure _ 0
        dsimp only
        split_ifs <;> try exact .pure _ 0
        exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
      refine (hi.bind (m := 1) fun c₀ => ?_).mono (by omega)
      dsimp only
      split_ifs <;> try exact .pure _ 1
      have hsy : (voprfSimSyncBlindedSampled F κ C st c₀).IsQueryBounded 0 := by
        unfold voprfSimSyncBlindedSampled
        split_ifs <;> try exact .pure _ 0
        cases c₀.simBlinded <;> try exact .pure _ 0
        exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
      exact (hsy.bind fun c₁ => (hk st c₁).bind_pure).mono (by omega)
  rcases q with _ | (netQ | (⟨_, roQ⟩ | roQ))
  · exact .pure _ 2
  · refine hwc _ _ fun st c => .bind_pure ?_
    cases netQ with
    | publishPK | registerPK _ =>
      dsimp only [voprfSimHandleNetSampled, voprfSimHandleNet]
      split_ifs <;> first | exact .bind_pure (.query _) | exact .pure _ 1
    | deliverToServer _ =>
      dsimp only [voprfSimHandleNetSampled]
      cases st.committedKey <;> try exact .pure _ 1
      dsimp only
      split_ifs <;> try exact .pure _ 1
      exact ((ProbOracleComp.isCostBounded_sample (fun _ => 1) _).bind (m := 0) fun _ =>
        (voprfSimEnsureHChalSampled_isQueryBounded F κ _ c).bind_pure).mono (by omega)
    | deliverToClient _ =>
      dsimp only [voprfSimHandleNetSampled]
      cases st.committedKey <;> cases c.simBlinded <;> try exact .pure _ 1
      dsimp only
      split_ifs <;> try exact .pure _ 1
      all_goals exact ((voprfSimEnsureHChalSampled_isQueryBounded F κ _ c).bind (m := 1) fun _ => by
        split_ifs <;> first | exact .bind_pure (.query _) | exact .pure _ 1).mono (by omega)
    | _ => exact .pure _ 1
  · dsimp only [voprfSimSampledHandle]
    split_ifs
    · exact hwc _ _ fun _ c => (qb_handleRO F outBits κ C roQ c).bind_pure
    · exact .pure _ 2
  · exact hwc _ _ fun _ c => (qb_handleRO F outBits κ C roQ c).bind_pure

/-! ### Simulator closeness bridge: `voprfSimSampled` vs `voprfSim` -/

private noncomputable abbrev fvoprfNetStep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : VOPRFIdealNetQ) → StateT (VOPRFState F.Desc (List Bool)) PMF (VOPRFIdealNetR F) :=
  fun q f => Machine.closeEval
    (((corruptRouter C ((fvoprf gen outBits).toProtocol κ C)).handle (.inr q)).run f)

private noncomputable def simStepOf (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (h : RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) → VOPRFSimState F →
      VSimProg F (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F) ×
        VOPRFSimState F)) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VOPRFSimState F × VOPRFState F.Desc (List Bool)) PMF (VOPRFExecSpec F q)
  | .inl (i, x), (sim, f) =>
    if i ∈ C then PMF.pure (none, (sim, f))
    else (fvoprfOnInput outBits i x f).eval.map fun p => (p.1, (sim, p.2))
  | .inr nq, (sim, f) =>
    (ProbOracleComp.runWith (fvoprfNetStep F gen outBits κ C) (h nq sim) f).map
      (Equiv.prodAssoc _ _ _)

private abbrev FvoprfFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (f : VOPRFState F.Desc (List Bool)) : Prop :=
  FvoprfStateFits outBits κ d (fun pk => F.isElem (d, pk) = true) f

private structure SimCoreFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (c : VOPRFSimCore F) : Prop where
  desc : c.desc = d
  blinded : ∀ p, c.simBlinded = some p → F.isElem (d, p.2) = true
  resp : ∀ r, c.simResp = some r → r.evalElem.length ≤ F.elemLenBound d ∧
    (encNat r.proof.chal).length ≤ (encNat (F.order d)).length ∧
    (encNat r.proof.resp).length ≤ (encNat (F.order d)).length
  hChal : ∀ e ∈ c.hChalCache, e.2 < F.order d
  roOther : ∀ e ∈ c.roOther, VOPRFROReplyFits F (outBits κ) e.1 e.2
  h2 : ∀ e ∈ c.h2Cache, (encNat e.2).length ≤ outBits κ

private structure SimFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc)
    (st : VOPRFSimState F × VOPRFState F.Desc (List Bool)) : Prop where
  secParam : st.1.secParam = κ
  fstate : FvoprfFits F outBits κ d st.2
  cc : st.2.clientCorrupt = decide ((1 : Fin 2) ∈ C)
  core : ∀ c, st.1.core = some c → SimCoreFits F outBits κ d c

private abbrev SimPost {β : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (cc : Bool) (P : β → Prop)
    (rc : β × VOPRFSimCore F) (f' : VOPRFState F.Desc (List Bool)) : Prop :=
  P rc.1 ∧ SimCoreFits F outBits κ d rc.2 ∧ FvoprfFits F outBits κ d f' ∧ f'.clientCorrupt = cc

/-- Joint `SubClose` and exact-side postcondition judgment for `ProbOracleComp.runWith`, avoiding
duplicate case splits between the closeness and reply-fit proofs. -/
private def RunOK {Q S α : Type} {spec : Q → Type} (κ k : ℕ)
    (o : (q : Q) → StateT S PMF (spec q)) (s : S) (p₁ p₂ : ProbOracleComp spec α)
    (P : α → S → Prop) : Prop :=
  SubClose κ (ProbOracleComp.runWith o p₁ s) (ProbOracleComp.runWith o p₂ s) k ∧
    ∀ y ∈ (ProbOracleComp.runWith o p₂ s).support, P y.1 y.2

section RunOKRules

variable {Q S : Type} {spec : Q → Type} {κ : ℕ} {o : (q : Q) → StateT S PMF (spec q)} {s : S}

private theorem RunOK.pure {α : Type} {k : ℕ} {a : α} {P : α → S → Prop} (h : P a s) :
    RunOK κ k o s (pure a) (pure a) P :=
  ⟨SubClose.refl _, fun _ hy => by
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hy
    exact hy ▸ h⟩

private theorem RunOK.mono {α : Type} {k₁ k₂ : ℕ} {p₁ p₂ : ProbOracleComp spec α}
    {P : α → S → Prop} (h : RunOK κ k₁ o s p₁ p₂ P) (hle : k₁ ≤ k₂) :
    RunOK κ k₂ o s p₁ p₂ P :=
  ⟨h.1.mono hle, h.2⟩

private theorem RunOK.bind {α β : Type} {k₁ k₂ : ℕ} {p₁ p₂ : ProbOracleComp spec α}
    {q₁ q₂ : α → ProbOracleComp spec β} {P : α → S → Prop} {R : β → S → Prop}
    (hp : RunOK κ k₁ o s p₁ p₂ P)
    (hq : ∀ a s', P a s' → RunOK κ k₂ o s' (q₁ a) (q₂ a) R) :
    RunOK κ (k₁ + k₂) o s (p₁ >>= q₁) (p₂ >>= q₂) R := by
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [ProbOracleComp.runWith_bind]
    exact hp.1.bind fun ⟨a, s'⟩ ha => (hq a s' (hp.2 _ ha)).1
  · rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨⟨a, s'⟩, ha, hya⟩ := hy
    exact (hq a s' (hp.2 _ ha)).2 y hya

private theorem RunOK.bind_pure {α β : Type} {k : ℕ} {p₁ p₂ : ProbOracleComp spec α}
    {g : α → β} {P : α → S → Prop} {R : β → S → Prop}
    (hp : RunOK κ k o s p₁ p₂ P) (hg : ∀ a s', P a s' → R (g a) s') :
    RunOK κ k o s (p₁ >>= fun a => Pure.pure (g a)) (p₂ >>= fun a => Pure.pure (g a)) R :=
  (hp.bind (k₂ := 0) fun a s' h => .pure (hg a s' h)).mono (Nat.add_zero k).le

private theorem RunOK.sample_bind {α β γ : Type} {k₁ k₂ : ℕ} {c₁ : ProbComp α} {c₂ : ProbComp β}
    {g : β → α} {q₁ q₂ : α → ProbOracleComp spec γ} {P : γ → S → Prop}
    (hc : SubClose κ c₁.eval (c₂.eval.map g) k₁)
    (hq : ∀ b ∈ c₂.eval.support, RunOK κ k₂ o s (q₁ (g b)) (q₂ (g b)) P) :
    RunOK κ (k₁ + k₂) o s (ProbOracleComp.sample c₁ >>= q₁)
      (ProbOracleComp.sample c₂ >>= fun b => q₂ (g b)) P := by
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      Function.comp_def]
    have hb : SubClose κ (c₁.eval.bind fun a => ProbOracleComp.runWith o (q₁ a) s)
        ((c₂.eval.map g).bind fun a => ProbOracleComp.runWith o (q₂ a) s) (k₁ + k₂) :=
      hc.bind fun _ ha => by
        obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
        exact (hq b hb).1
    simpa only [PMF.bind_map, Function.comp_def] using hb
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      Function.comp_def, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, hb, hyb⟩ := hy
    exact (hq b hb).2 y hyb

private theorem RunOK.sample_pure {α β γ : Type} {k : ℕ} {c₁ : ProbComp α} {c₂ : ProbComp β}
    {g : β → α} {h : α → γ} {P : γ → S → Prop}
    (hc : SubClose κ c₁.eval (c₂.eval.map g) k) (hP : ∀ b ∈ c₂.eval.support, P (h (g b)) s) :
    RunOK κ k o s (ProbOracleComp.sample c₁ >>= fun a => Pure.pure (h a))
      (ProbOracleComp.sample c₂ >>= fun b => Pure.pure (h (g b))) P :=
  (RunOK.sample_bind (k₂ := 0) (q₁ := fun a => Pure.pure (h a)) (q₂ := fun a => Pure.pure (h a))
    hc fun b hb => .pure (hP b hb)).mono (Nat.add_zero k).le

end RunOKRules

private theorem len_of_isElem {F : DecodablePrimeOrderGroupFamily} {d : F.Desc} {w : List Bool}
    (h : F.isElem (d, w) = true) : w.length ≤ F.elemLenBound d := by
  obtain ⟨x, -, rfl⟩ := F.exists_decode_eq_some_of_isElem h
  exact F.length_encode_le_elemLenBound d x

private theorem isElem_of_mem_sampleUnitElem {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {p : (ZMod (F.order d))ˣ × List Bool} (h : p ∈ (sampleUnitElem F d).eval.support) :
    F.isElem (d, p.2) = true := by
  supp_cases h [sampleUnitElem] with ⟨u, -, rfl⟩
  exact F.isElem_encode d (u • F.generator d)

section SimBridge

variable {F : DecodablePrimeOrderGroupFamily} {gen : ℕ → ProbComp F.Desc} {outBits : ℕ → ℕ}
  {κ : ℕ} {C : Finset (Fin 2)} {d : F.Desc}

private theorem fvoprfNetStep_fits (q : VOPRFIdealNetQ) {f f' : VOPRFState F.Desc (List Bool)}
    {r : VOPRFIdealNetR F} (hf : FvoprfFits F outBits κ d f)
    (hreg : ∀ pk, q = .inr (.registerKey pk) → F.isElem (d, pk) = true)
    (hm : (r, f') ∈ (fvoprfNetStep F gen outBits κ C q f).support) :
    FvoprfFits F outBits κ d f' ∧ f'.clientCorrupt = f.clientCorrupt ∧
      (∀ y, r = .inl (some (.value y)) ∨ r = .inr (.evalResult (some y)) →
        (encNat y).length ≤ outBits κ) := by
  let P := (fvoprf (Key := List Bool) gen outBits).toProtocol κ C
  change (r, f') ∈ (Machine.closeEval (((corruptRouter C P).handle (.inr q)).run f)).support at hm
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · rw [(closeEval_corruptRouter_inr_inl_mem C P hi x f).trans
        (congrArg (PMF.map _) (Machine.closeEval_sample _))] at hm
      obtain ⟨⟨o, _⟩, ho, hmk⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      cases hmk
      obtain ⟨hf₁, -, hcc, hof⟩ := fvoprfOnInput_stateFits i x hf ho
      refine ⟨hf₁, hcc, fun _ hy => ?_⟩
      rcases hy with h | h <;> cases h
      cases x <;> first | exact hof | exact hof.2.2 | exact hof.elim
    · rw [closeEval_corruptRouter_inr_inl_notMem C P hi x f] at hm
      rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm) with ⟨rfl, rfl⟩
      exact ⟨hf, rfl, fun _ h => by rcases h with h | h <;> cases h⟩
  · rw [(closeEval_corruptRouter_inr_inr C P bq f).trans
      (congrArg (PMF.map _) (Machine.closeEval_sample _))] at hm
    obtain ⟨⟨o, _⟩, ho, hmk⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    cases hmk
    obtain ⟨hf₁, -, hcc, hof⟩ := fvoprfOnBackdoor_stateFits bq hf
      (fun pk hq _ => hreg pk (congrArg Sum.inr hq)) ho
    refine ⟨hf₁, hcc, fun _ hy => ?_⟩
    rcases hy with h | h <;> cases h
    exact hof

private theorem runOK_query {α : Type} {k : ℕ} {f : VOPRFState F.Desc (List Bool)}
    (hf : FvoprfFits F outBits κ d f) (nq : VOPRFIdealNetQ)
    (hreg : ∀ pk, nq = .inr (.registerKey pk) → F.isElem (d, pk) = true)
    {q : VOPRFIdealNetR F → VSimProg F α} {P : α → VOPRFState F.Desc (List Bool) → Prop}
    (hq : ∀ r f', FvoprfFits F outBits κ d f' → f'.clientCorrupt = f.clientCorrupt →
      (∀ y, r = .inl (some (.value y)) ∨ r = .inr (.evalResult (some y)) →
        (encNat y).length ≤ outBits κ) →
      RunOK κ k (fvoprfNetStep F gen outBits κ C) f' (q r) (q r) P) :
    RunOK κ k (fvoprfNetStep F gen outBits κ C) f (queryNet nq >>= q) (queryNet nq >>= q) P := by
  refine ⟨SubClose.refl _, fun y hy => ?_⟩
  rw [ProbOracleComp.runWith_bind, queryNet, ProbOracleComp.runWith_query,
    PMF.mem_support_bind_iff] at hy
  obtain ⟨⟨r, f'⟩, hr, hyr⟩ := hy
  obtain ⟨hf', hcc, hry⟩ := fvoprfNetStep_fits nq hf hreg hr
  exact (hq r f' hf' hcc hry).2 y hyr

private theorem simEnsureHChal_ok (tr : DLEQTranscript) {c} (hc : SimCoreFits F outBits κ d c)
    (f : VOPRFState F.Desc (List Bool)) :
    RunOK κ 1 (fvoprfNetStep F gen outBits κ C) f
      (voprfSimEnsureHChalSampled F κ tr c) (voprfSimEnsureHChal F tr c)
      (fun p f' => p.1 < F.order d ∧ SimCoreFits F outBits κ d p.2 ∧ f' = f) := by
  dsimp only [voprfSimEnsureHChalSampled, voprfSimEnsureHChal]
  cases hlk : c.hChalCache.lookup tr with
  | some ch =>
    have hlt := hc.hChal _ (mem_of_lookup_eq_some hlk)
    dsimp only
    rw [Nat.mod_eq_of_lt (hc.desc.symm ▸ hlt)]
    exact .pure ⟨hlt, hc, rfl⟩
  | none =>
    exact .sample_pure (subClose_sampleExp F κ c.desc) fun cz _ =>
      have hlt : cz.val < F.order d := hc.desc ▸ cz.val_lt
      ⟨hlt, { hc with hChal := fun e he =>
        (List.mem_cons.mp he).elim (fun h => h ▸ hlt) (hc.hChal e) }, rfl⟩

private theorem simEnsureH1_ok (x : List Bool) {c} (hc : SimCoreFits F outBits κ d c)
    (f : VOPRFState F.Desc (List Bool)) :
    RunOK κ 1 (fvoprfNetStep F gen outBits κ C) f
      (voprfSimEnsureH1Sampled F κ x c) (voprfSimEnsureH1 F x c)
      (fun p f' => SimCoreFits F outBits κ d p.2 ∧ f' = f) := by
  dsimp only [voprfSimEnsureH1Sampled, voprfSimEnsureH1]
  cases c.h1Trapdoor.lookup x with
  | some _ => exact .pure ⟨hc, rfl⟩
  | none => exact .sample_pure (subClose_sampleUnitElemSampled F κ c.desc) fun _ _ =>
      ⟨{ hc with }, rfl⟩

private theorem SimCoreFits.consH2 {c : VOPRFSimCore F} (hc : SimCoreFits F outBits κ d c)
    (x u : List Bool) {n : ℕ} (hn : (encNat n).length ≤ outBits κ) :
    SimCoreFits F outBits κ d { c with h2Cache := ((x, u), n) :: c.h2Cache } :=
  { hc with h2 := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hn) (hc.h2 e) }

private theorem simSampleH2_ok {k x u c f cc} (hc : SimCoreFits F outBits κ d c)
    (hf : FvoprfFits F outBits κ d f) (hcc : f.clientCorrupt = cc) :
    RunOK κ k (fvoprfNetStep F gen outBits κ C) f
      (voprfSimSampleH2 F outBits κ x u c) (voprfSimSampleH2 F outBits κ x u c)
      (SimPost F outBits κ d cc (VOPRFROReplyFits F (outBits κ) (.hashOut x u))) :=
  RunOK.sample_pure (g := id) (by simpa only [PMF.map_id] using SubClose.refl _) fun _ hn =>
    ⟨mem_support_dyadicSample_length outBits κ hn,
      hc.consH2 x u (mem_support_dyadicSample_length outBits κ hn), hf, hcc⟩

private theorem simROOther_ok {α β : Type} (q : VOPRFROQuery F) {c f}
    (hc : SimCoreFits F outBits κ d c) (hf : FvoprfFits F outBits κ d f)
    {c₁ : ProbComp α} {c₂ : ProbComp β} {g : β → α} (tag : α → VOPRFROValue)
    (hsc : SubClose κ c₁.eval (c₂.eval.map g) 1)
    (hv : ∀ b ∈ c₂.eval.support, VOPRFROReplyFits F (outBits κ) q (tag (g b))) :
    let m (a : α) := (tag a, { c with roOther := (q, tag a) :: c.roOther })
    RunOK κ 1 (fvoprfNetStep F gen outBits κ C) f
      (match c.roOther.lookup q with
        | some v => pure (v, c) | none => ProbOracleComp.sample c₁ >>= fun a => pure (m a))
      (match c.roOther.lookup q with
        | some v => pure (v, c) | none => ProbOracleComp.sample c₂ >>= fun b => pure (m (g b)))
      (SimPost F outBits κ d f.clientCorrupt (VOPRFROReplyFits F (outBits κ) q)) := by
  cases hlk : c.roOther.lookup q with
  | some _ => exact .pure ⟨hc.roOther _ (mem_of_lookup_eq_some hlk), hc, hf, rfl⟩
  | none => exact .sample_pure hsc fun b hb => ⟨hv b hb, ⟨hc.desc, hc.blinded, hc.resp, hc.hChal,
      fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hv b hb) (hc.roOther e), hc.h2⟩,
      hf, rfl⟩

private theorem simHandleRO_ok (roQ : VOPRFROQuery F) {c f}
    (hc : SimCoreFits F outBits κ d c) (hf : FvoprfFits F outBits κ d f) :
    RunOK κ 1 (fvoprfNetStep F gen outBits κ C) f
      (voprfSimHandleROSampled F outBits κ C roQ c)
      (voprfSimHandleRO F outBits κ C f.toStatus roQ c)
      (SimPost F outBits κ d f.clientCorrupt (VOPRFROReplyFits F (outBits κ) roQ)) := by
  cases roQ with
  | hashGroup d' x =>
    simp only [voprfSimHandleRO_hashGroup, voprfSimHandleROSampled]
    split_ifs with hdd
    · exact (simEnsureH1_ok x hc f).bind_pure fun ⟨sc, _⟩ _ ⟨hc₁, hf₁⟩ =>
        ⟨F.encDesc.injective (beq_iff_eq.mp hdd) ▸
          F.length_smul_encode_le_elemLenBound c.desc sc.fwd (F.generator c.desc),
          hc₁, hf₁.symm ▸ hf, congrArg VOPRFState.clientCorrupt hf₁⟩
    · exact simROOther_ok (.hashGroup d' x) hc hf (fun p => .groupElem p.2)
        (subClose_sampleUnitElemSampled F κ d') fun _ hp =>
          len_of_isElem (isElem_of_mem_sampleUnitElem hp)
  | hashChal d' tr =>
    simp only [voprfSimHandleRO_hashChal, voprfSimHandleROSampled]
    split_ifs with hdd
    · exact (simEnsureHChal_ok tr hc f).bind_pure fun _ _ ⟨hlt, hc₁, hf₁⟩ =>
        ⟨(F.encDesc.injective (beq_iff_eq.mp hdd)).symm ▸ hc.desc.symm ▸ length_encNat_mono hlt.le,
          hc₁, hf₁.symm ▸ hf, congrArg VOPRFState.clientCorrupt hf₁⟩
    · exact simROOther_ok (.hashChal d' tr) hc hf .chal (subClose_sampleExp F κ d') fun cz _ =>
        length_encNat_mono cz.val_lt.le
  | hashOut x u =>
    cases hlk : c.h2Cache.lookup (x, u) with
    | some _ =>
      simp only [voprfSimHandleRO_hashOut_of_some F outBits κ C f.toStatus hlk,
        voprfSimHandleROSampled, hlk]
      exact .pure ⟨hc.h2 _ (mem_of_lookup_eq_some hlk), hc, hf, rfl⟩
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · cases hu : F.isElem (c.desc, u)
        · simpa only [voprfSimHandleRO_hashOut_corruptServer_notElem F outBits κ h01 f.toStatus
            hlk hu, voprfSimHandleROSampled, hlk, ite_eq_left h01, hu, Bool.false_eq_true,
            ↓reduceIte] using simSampleH2_ok hc hf rfl
        · simp only [voprfSimHandleRO_hashOut_corruptServer F outBits κ h01 f.toStatus hlk hu,
            voprfSimHandleROSampled, hlk, ite_eq_left h01, hu, ↓reduceIte]
          refine (simEnsureH1_ok x hc f).bind (k₂ := 0) ?_
          rintro ⟨sc, _⟩ _ ⟨hc₁, rfl⟩
          refine runOK_query hf (.inr (.offlineEval (unblindWord F c.desc sc u) x))
            (fun _ h => nomatch h) fun r _ hf₂ hcc hry => ?_
          rcases r with _ | (_ | (_ | n)) <;> try exact simSampleH2_ok hc₁ hf₂ hcc
          exact .pure ⟨hry n (Or.inr rfl), hc₁.consH2 x u (hry n (Or.inr rfl)), hf₂, hcc⟩
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · simp only [voprfSimHandleRO_hashOut_corruptClient F outBits κ h10 f.toStatus hlk,
            voprfSimHandleROSampled, hlk, ite_eq_right h01, ite_eq_left h10, F.smul_encode]
          refine (simEnsureH1_ok x hc f).bind (k₂ := 0) ?_
          rintro ⟨_, _⟩ _ ⟨hc₁, rfl⟩
          dsimp only
          split_ifs <;> try exact simSampleH2_ok hc₁ hf rfl
          refine runOK_query hf (.inl (1, .eval x)) (fun _ h => nomatch h)
            fun r _ hf₂ hcc hry => ?_
          rcases r with (_ | (_ | n)) | _ <;> try exact simSampleH2_ok hc₁ hf₂ hcc
          exact .pure ⟨hry n (Or.inl rfl), hc₁.consH2 x u (hry n (Or.inl rfl)), hf₂, hcc⟩
        · simpa only [voprfSimHandleRO_hashOut_fresh F outBits κ h01 h10 f.toStatus hlk,
            voprfSimHandleROSampled, hlk, ite_eq_right h01, ite_eq_right h10] using
            simSampleH2_ok hc hf rfl

private theorem simHandleNet_ok (netQ : VOPRFNetQ) {c : VOPRFSimCore F}
    {f : VOPRFState F.Desc (List Bool)} (hc : SimCoreFits F outBits κ d c)
    (hf : FvoprfFits F outBits κ d f) :
    RunOK κ 2 (fvoprfNetStep F gen outBits κ C) f
      (voprfSimHandleNetSampled F κ C f.toStatus netQ c)
      (voprfSimHandleNet F C f.toStatus netQ c)
      (SimPost F outBits κ d f.clientCorrupt
        (fun r => VOPRFReplyFits F d (outBits κ) (.inr (.inr (.inl netQ))) (.inr (.inl r)))) := by
  cases netQ with
  | readParams => exact .pure ⟨⟨hc.desc, fun pk h => len_of_isElem (hf.committedKey pk h)⟩,
      hc, hf, rfl⟩
  | readResponse => exact .pure ⟨hc.resp, hc, hf, rfl⟩
  | readBlinded => exact .pure ⟨match hb : c.simBlinded with
      | none => nofun | some p => fun _ h => Option.some.inj h ▸ len_of_isElem (hc.blinded p hb),
      hc, hf, rfl⟩
  | publishPK =>
    dsimp only [voprfSimHandleNetSampled, voprfSimHandleNet]
    split_ifs <;> try exact .pure ⟨trivial, hc, hf, rfl⟩
    exact runOK_query hf _ (fun _ h => VOPRFBackQ.registerKey.inj (Sum.inr.inj h) ▸
      hc.desc ▸ F.isElem_encode c.desc _) fun _ _ hf₂ hcc _ => .pure ⟨trivial, hc, hf₂, hcc⟩
  | registerPK _ =>
    dsimp only [voprfSimHandleNetSampled, voprfSimHandleNet]
    split_ifs with hcond <;> try exact .pure ⟨trivial, hc, hf, rfl⟩
    exact runOK_query hf _ (fun _ h => VOPRFBackQ.registerKey.inj (Sum.inr.inj h) ▸
      hc.desc ▸ hcond.2.2.1) fun _ _ hf₂ hcc _ => .pure ⟨trivial, hc, hf₂, hcc⟩
  | deliverToServer a =>
    dsimp only [voprfSimHandleNetSampled, voprfSimHandleNet]
    cases hck : f.toStatus.committedKey with
    | none => exact .pure ⟨trivial, hc, hf, rfl⟩
    | some pk =>
      simp only [show F.isElem (c.desc, pk) = true from hc.desc.symm ▸ hf.committedKey pk hck,
        Bool.true_and]
      split_ifs with hall <;> try exact .pure ⟨trivial, hc, hf, rfl⟩
      let b := F.smul (c.desc, c.simKey, a)
      let body (ens : DLEQTranscript → VSimProg F (ℕ × VOPRFSimCore F)) (r : ℕ) :=
        ens (dleqCommitTranscript F c.desc pk a b (r : ZMod (F.order c.desc))) >>= fun p =>
          pure ((VOPRFNetR.ack : VOPRFNetR F.Desc), { p.2 with
            serverUsed := p.2.serverUsed + 1
            simResp := some ⟨b, ⟨p.1, dleqRespond F c.desc (r : ZMod (F.order c.desc))
              (p.1 : ZMod (F.order c.desc)) (c.simKey : ZMod (F.order c.desc))⟩⟩ })
      simpa only [body, b, ZMod.natCast_zmod_val] using
        RunOK.sample_bind (q₁ := body fun tr => voprfSimEnsureHChalSampled F κ tr c)
          (q₂ := body fun tr => voprfSimEnsureHChal F tr c)
          (subClose_sampleNonzeroExp F κ c.desc) fun _ _ =>
            (simEnsureHChal_ok _ hc f).bind_pure fun _ _ ⟨hlt, hc₁, hf₁⟩ =>
              ⟨trivial, { hc₁ with resp := fun _ h => (Option.some.inj h ▸
                ⟨hc.desc ▸ length_smul_le_elemLenBound_of_isElem F
                    (allowVDeliverToServer_honest hall).2,
                  length_encNat_mono hlt.le, hc.desc ▸ length_encNat_mono (ZMod.val_lt _).le⟩) },
                hf₁.symm ▸ hf, congrArg VOPRFState.clientCorrupt hf₁⟩
  | deliverToClient resp =>
    dsimp only [voprfSimHandleNetSampled, voprfSimHandleNet]
    cases hck : f.toStatus.committedKey <;> cases hsb : c.simBlinded <;>
      try exact .pure ⟨trivial, hc, hf, rfl⟩
    simp only [show F.isElem (c.desc, _) = true from hc.desc.symm ▸ hf.committedKey _ hck,
      show F.isElem (c.desc, _) = true from hc.desc.symm ▸ hc.blinded _ hsb, Bool.true_and]
    by_cases hall : allowVDeliverToClient F C c.desc c.simResp resp = true <;>
      simp only [hall, Bool.false_eq_true, ↓reduceIte]
    · refine (simEnsureHChal_ok _ hc f).bind (k₂ := 1) ?_
      rintro ⟨_, _⟩ _ ⟨-, hc₁, rfl⟩
      dsimp only
      split_ifs <;> try exact .pure ⟨trivial, hc₁, hf, rfl⟩
      · exact runOK_query hf (.inr .deliver) (fun _ h => nomatch h) fun _ _ hf₂ hcc _ =>
          .pure ⟨trivial, { hc₁ with blinded := nofun }, hf₂, hcc⟩
      · exact runOK_query hf (.inr .deliver) (fun _ h => nomatch h) fun _ _ hf₂ hcc _ =>
          .pure ⟨trivial, { hc₁ with blinded := nofun, resp := nofun }, hf₂, hcc⟩
    · exact .pure ⟨trivial, hc, hf, rfl⟩

private theorem simWithCore_ok {α β : Type} {P : α → Prop} {sim : VOPRFSimState F}
    {f : VOPRFState F.Desc (List Bool)} (hs : SimFits F outBits κ C d (sim, f))
    (fb : α) (g : β → α)
    (k₁ k₂ : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (β × VOPRFSimCore F))
    (hk : ∀ c, SimCoreFits F outBits κ d c →
      RunOK κ 2 (fvoprfNetStep F gen outBits κ C) f (k₁ f.toStatus c) (k₂ f.toStatus c)
        (SimPost F outBits κ d f.clientCorrupt fun r => P (g r))) :
    RunOK κ 4 (fvoprfNetStep F gen outBits κ C) f
      (voprfSimWithCoreSampled F κ C fb (fun st c => k₁ st c >>= fun p => pure (g p.1, p.2)) sim)
      (voprfSimWithCore F C fb (fun st c => k₂ st c >>= fun p => pure (g p.1, p.2)) sim)
      (fun rs f' => P rs.1 ∧ SimFits F outBits κ C d (rs.2, f')) := by
  let o := fvoprfNetStep F gen outBits κ C
  have hq : RunOK κ 0 o f (voprfSimQueryStatus F) (voprfSimQueryStatus F)
      (fun r f' => r = some f.toStatus ∧ f' = f) :=
    ⟨SubClose.refl _, fun _ hy => by
      rw [show o = fvoprfNetStep F gen outBits κ C from rfl,
        runWith_voprfSimQueryStatus_fvoprf, PMF.mem_support_pure_iff] at hy
      exact hy ▸ ⟨rfl, rfl⟩⟩
  rw [voprfSimWithCoreSampled, voprfSimWithCore_eq]
  refine (hq.bind (k₂ := 4) ?_).mono (by omega)
  rintro _ f₀ ⟨rfl, hf₀⟩
  subst f₀
  dsimp only
  have hi : RunOK κ 1 o f (voprfSimInitCoreSampled F κ C f.toStatus sim)
      (voprfSimInitCore F C f.toStatus sim)
      (fun c₀ f' => SimCoreFits F outBits κ d c₀ ∧ f' = f) :=
    match hsc : sim.core with
    | some c => by
      simp only [voprfSimInitCoreSampled, voprfSimInitCore, hsc]
      exact .pure ⟨hs.core c hsc, rfl⟩
    | none => by
      simp only [voprfSimInitCoreSampled, voprfSimInitCore, hsc]
      split_ifs
      · exact .pure ⟨⟨hs.fstate.param, nofun, nofun, nofun, nofun, nofun⟩, rfl⟩
      · exact .sample_pure (subClose_sampleNonzeroExp F κ f.toStatus.param) fun _ _ =>
          ⟨⟨hs.fstate.param, nofun, nofun, nofun, nofun, nofun⟩, rfl⟩
  refine hi.bind (k₂ := 3) ?_
  rintro c₀ f₁ ⟨hc₀, hf₁⟩
  subst f₁
  simp only [show c₀.desc = f.toStatus.param from hc₀.desc.trans hs.fstate.param.symm,
    beq_self_eq_true, ↓reduceIte]
  have hsy : RunOK κ 1 o f (voprfSimSyncBlindedSampled F κ C f.toStatus c₀)
      (voprfSimSyncBlinded F C f.toStatus c₀)
      (fun c₁ f' => SimCoreFits F outBits κ d c₁ ∧ f' = f) := by
    dsimp only [voprfSimSyncBlindedSampled, voprfSimSyncBlinded]
    split_ifs
    · exact .pure ⟨hc₀, rfl⟩
    · cases c₀.simBlinded with
      | some _ => exact .pure ⟨hc₀, rfl⟩
      | none => exact .sample_pure (subClose_sampleUnitElemSampled F κ c₀.desc) fun _ hp =>
          ⟨⟨hc₀.desc, fun _ h => Option.some.inj h ▸ hc₀.desc ▸ isElem_of_mem_sampleUnitElem hp,
            hc₀.resp, hc₀.hChal, hc₀.roOther, hc₀.h2⟩, rfl⟩
    · exact .pure ⟨{ hc₀ with blinded := nofun }, rfl⟩
  refine hsy.bind (k₂ := 2) ?_
  rintro c₁ f₂ ⟨hc₁, hf₂⟩
  subst f₂
  exact ((hk c₁ hc₁).bind_pure (g := fun p => (g p.1, p.2))
    (R := fun rc f' => P rc.1 ∧ SimCoreFits F outBits κ d rc.2 ∧
      FvoprfFits F outBits κ d f' ∧ f'.clientCorrupt = f.clientCorrupt)
    fun _ _ h => h).bind_pure (g := fun rc => (rc.1, { sim with core := some rc.2 }))
    (R := fun rs f' => P rs.1 ∧ SimFits F outBits κ C d (rs.2, f'))
    fun _ _ ⟨hp, hc₂, hf', hcc⟩ =>
      ⟨hp, ⟨hs.secParam, hf', hcc.trans hs.cc, fun _ h => Option.some.inj h ▸ hc₂⟩⟩

private theorem subClose_idealStep
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (st : VOPRFSimState F × VOPRFState F.Desc (List Bool)) (hs : SimFits F outBits κ C d st) :
    SubClose κ (simStepOf F gen outBits κ C (voprfSimSampledHandle F outBits κ C) q st)
      (simStepOf F gen outBits κ C (voprfSimHandle F outBits C) q st) 4 := by
  rcases st with ⟨sim, f⟩
  have hκ : sim.secParam = κ := hs.secParam
  rcases q with ⟨_, _⟩ | (_ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact SubClose.refl _
  · exact SubClose.refl _
  · exact (simWithCore_ok (P := VOPRFReplyFits F d (outBits κ) (.inr (.inr (.inl netQ))))
      hs _ (fun r => .inr (.inl r)) _ _ fun _ hc => simHandleNet_ok netQ hc hs.fstate).1.map _
  · dsimp only [simStepOf, voprfSimSampledHandle, voprfSimHandle]
    split_ifs
    · rw [hκ]
      exact (simWithCore_ok
        (P := VOPRFReplyFits F d (outBits κ) (.inr (.inr (.inr (.inl (i, roQ))))))
        hs _ (fun v => .inr (.inr (.inl (some v)))) _ _ fun _ hc =>
          (simHandleRO_ok roQ hc hs.fstate).mono (Nat.le_succ 1)).1.map _
    · exact SubClose.refl _
  · dsimp only [simStepOf, voprfSimSampledHandle, voprfSimHandle]
    rw [hκ]
    exact (simWithCore_ok (P := VOPRFReplyFits F d (outBits κ) (.inr (.inr (.inr (.inr roQ)))))
      hs _ (fun v => .inr (.inr (.inr v))) _ _ fun _ hc =>
        (simHandleRO_ok roQ hc hs.fstate).mono (Nat.le_succ 1)).1.map _

private theorem idealStep_replyFits
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (st : VOPRFSimState F × VOPRFState F.Desc (List Bool)) (hs : SimFits F outBits κ C d st) (x)
    (hx : x ∈ (simStepOf F gen outBits κ C (voprfSimHandle F outBits C) q st).support) :
    VOPRFReplyFits F d (outBits κ) q x.1 ∧ SimFits F outBits κ C d x.2 := by
  rcases st with ⟨sim, f⟩
  rcases q with ⟨i, inp⟩ | nq
  · dsimp only [simStepOf] at hx
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hx
    · exact (PMF.mem_support_pure_iff _ _).mp hx ▸ ⟨trivial, hs⟩
    · obtain ⟨⟨out, _⟩, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      obtain ⟨hf', -, hcc, hof⟩ := fvoprfOnInput_stateFits i inp hs.fstate ho
      refine ⟨?_, ⟨hs.secParam, hf', hcc.trans hs.cc, hs.core⟩⟩
      cases inp <;> rcases out with _ | (_ | _) <;> try exact hof
      · exact ⟨hof.1, len_of_isElem hof.2⟩
      · exact hi (hof.1 ▸ of_decide_eq_true (hs.cc.symm.trans hof.2.1))
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have hκ : sim.secParam = κ := hs.secParam
    rcases nq with _ | (netQ | (⟨i, roQ⟩ | roQ)) <;> dsimp only [voprfSimHandle] at hy
    · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hy
      exact hy ▸ ⟨trivial, hs⟩
    · exact (simWithCore_ok (P := VOPRFReplyFits F d (outBits κ) (.inr (.inr (.inl netQ))))
        hs (.inr (.inl .ack)) (fun r => .inr (.inl r))
        (fun st c => voprfSimHandleNetSampled F κ C st netQ c) _ fun _ hc =>
          simHandleNet_ok netQ hc hs.fstate).2 y hy
    · split_ifs at hy
      · rw [hκ] at hy
        exact (simWithCore_ok
          (P := VOPRFReplyFits F d (outBits κ) (.inr (.inr (.inr (.inl (i, roQ))))))
          hs (.inr (.inr (.inl none))) (fun v => .inr (.inr (.inl (some v))))
          (fun _ c => voprfSimHandleROSampled F outBits κ C roQ c) _ fun _ hc =>
            (simHandleRO_ok roQ hc hs.fstate).mono (Nat.le_succ 1)).2 y hy
      · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hy
        exact hy ▸ ⟨trivial, hs⟩
    · rw [hκ] at hy
      exact (simWithCore_ok (P := VOPRFReplyFits F d (outBits κ) (.inr (.inr (.inr (.inr roQ)))))
        hs (.inr (.inr (.inr (.digest 0)))) (fun v => .inr (.inr (.inr v)))
        (fun _ c => voprfSimHandleROSampled F outBits κ C roQ c) _ fun _ hc =>
          (simHandleRO_ok roQ hc hs.fstate).mono (Nat.le_succ 1)).2 y hy

end SimBridge

private theorem closeTo_voprfSimSampled_of_run (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (q : ℕ)
    (hrun : ∀ d ∈ (gen κ).eval.support,
      let s₀ : VOPRFSimState F × VOPRFState F.Desc (List Bool) :=
        ({ secParam := κ },
          { secParam := κ
            param := d
            committedKey := none
            serverCorrupt := decide ((0 : Fin 2) ∈ C)
            clientCorrupt := decide ((1 : Fin 2) ∈ C) })
      CloseTo
        (ProbOracleComp.runWith
          (simStepOf F gen outBits κ C (voprfSimSampledHandle F outBits κ C))
          (absorbAdversary C A Z κ z) s₀)
        (ProbOracleComp.runWith
          (simStepOf F gen outBits κ C (voprfSimHandle F outBits C))
          (absorbAdversary C A Z κ z) s₀)
        (((4 * q : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0)) :
    CloseTo
      (exec (fvoprf gen outBits).toProtocol (compSim (voprfSimSampled F outBits) A) C Z κ z).eval
      (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) C Z κ z).eval
      ((4 * q : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  let mkS (h : ℕ → Finset (Fin 2) → RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) → VOPRFSimState F →
      VSimProg F (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F) ×
        VOPRFSimState F)) :
      ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
        (VOPRFBackQ (List Bool)) (VOPRFBackR F.Desc (List Bool))
        (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
        (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) := fun k C' =>
    { State := VOPRFSimState F, init := pure { secParam := k }, handle := fun q s => h k C' q s }
  have heval : ∀ h,
      (exec (fvoprf gen outBits).toProtocol (compSim (mkS h) A) C Z κ z).eval =
        (gen κ).eval.bind fun d =>
          (ProbOracleComp.runWith (simStepOf F gen outBits κ C (h κ C))
            (absorbAdversary C A Z κ z)
            ({ secParam := κ },
              { secParam := κ, param := d, committedKey := none
                serverCorrupt := decide ((0 : Fin 2) ∈ C)
                clientCorrupt := decide ((1 : Fin 2) ∈ C) })).map Prod.fst := fun h => by
    rw [exec_compSim, exec, Machine.eval_run_eq_bind_closeEval]
    have hstep : (fun q (st : VOPRFSimState F × VOPRFState F.Desc (List Bool)) =>
          Machine.closeEval
            (((execMachine (fvoprf gen outBits).toProtocol (mkS h) κ C).handle q).run st)) =
        simStepOf F gen outBits κ C (h κ C) := by
      funext q ⟨sim, f⟩
      rcases q with ⟨i, inp⟩ | nq
      · dsimp only [simStepOf]
        by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
        · exact (congrArg (fun m => Machine.closeEval (m.run (sim, f)))
            (execMachine_handle_inl_of_mem (fvoprf gen outBits).toProtocol (mkS h) κ C hi
              inp)).trans (Machine.closeEval_pure _)
        · exact (congrArg Machine.closeEval
            (execMachine_handle_inl_of_notMem (fvoprf gen outBits).toProtocol (mkS h) κ C hi inp
              (sim, f))).trans ((Machine.closeEval_map _ _).trans
              (congrArg (PMF.map _) (Machine.closeEval_sample _)))
      · exact (congrArg Machine.closeEval
          (execMachine_handle_inr (fvoprf gen outBits).toProtocol (mkS h) κ C nq (sim, f))).trans
          ((Machine.closeEval_map _ _).trans (congrArg (PMF.map _)
            (closeEval_runFrom_liftNet (corruptRouter C ((fvoprf gen outBits).toProtocol κ C))
              _ f)))
    simp only [Machine.closeEval_runFrom]
    refine (congrArg (fun o =>
      (execMachine (fvoprf gen outBits).toProtocol (mkS h) κ C).init.eval.bind fun st =>
        (ProbOracleComp.runWith o (absorbAdversary C A Z κ z) st).map Prod.fst) hstep).trans ?_
    simp only [execMachine, mkS, fvoprf, IdealFunctionality.toProtocol, corruptRouter,
      liftAdversary, Machine.liftRight, Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_bind]
  change CloseTo
    (exec (fvoprf gen outBits).toProtocol
      (compSim (mkS fun k C' => voprfSimSampledHandle F outBits k C') A) C Z κ z).eval
    (exec (fvoprf gen outBits).toProtocol
      (compSim (mkS fun _ C' => voprfSimHandle F outBits C') A) C Z κ z).eval _
  rw [heval, heval]
  refine CloseTo.bind_right (gen κ).eval fun d hd => ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hrun d hd).map Prod.fst

/-- **Simulator sampling bridge (query-bounded):** for every `q`-query-bounded absorbed execution
`absorbAdversary C A Z κ z`, running `fvoprf` with `compSim (voprfSimSampled F outBits) A` is within
statistical distance `(4 * q) / 2 ^ κ` of running `fvoprf` with `compSim (voprfSim F outBits) A`
(per-activation budget `4`: `1` for `voprfSimInitCoreSampled`, `1` for `voprfSimSyncBlindedSampled`,
and at most `2` for `voprfSimHandleNetSampled` or `voprfSimHandleROSampled`). -/
theorem closeTo_eval_exec_voprfSimSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q) :
    CloseTo
      (exec (fvoprf gen outBits).toProtocol (compSim (voprfSimSampled F outBits) A) C Z κ z).eval
      (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) C Z κ z).eval
      ((4 * q : ℝ≥0) / 2 ^ κ : ℝ≥0) :=
  closeTo_voprfSimSampled_of_run F gen outBits A C Z κ z q fun d _ =>
    closeTo_runWith_of_subClose _ _ (SimFits F outBits κ C d) subClose_idealStep
      (fun x s hs y hy => (idealStep_replyFits x s hs y hy).2)
      hQ ⟨rfl, ⟨rfl, rfl, nofun, nofun, nofun⟩, rfl, nofun⟩

/-- **Simulator sampling bridge (reply-windowed / lowered):** when `absorbAdversary C A Z κ z`
satisfies `VOPRFElemBoundedAt` and its `voprfReplyCap`-lowered program is `q`-query-bounded on every
supported descriptor `d ∈ (gen κ).eval.support`, `compSim (voprfSimSampled F outBits) A` and
`compSim (voprfSim F outBits) A` against `fvoprf` are within statistical distance
`(4 * q) / 2 ^ κ`. -/
theorem closeTo_eval_exec_voprfSimSampled_of_lowered (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ}
    (helem : ∀ d ∈ (gen κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support,
      ((absorbAdversary C A Z κ z).lowerWith (voprfExecWire F descDecoder)
        (voprfReplyCap F outBits elemCap κ d)).IsQueryBounded q) :
    CloseTo
      (exec (fvoprf gen outBits).toProtocol (compSim (voprfSimSampled F outBits) A) C Z κ z).eval
      (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) C Z κ z).eval
      ((4 * q : ℝ≥0) / 2 ^ κ : ℝ≥0) :=
  closeTo_voprfSimSampled_of_run F gen outBits A C Z κ z q fun d hd =>
    closeTo_runWith_of_voprfLowered_subClose descDecoder outBits elemCap κ d _ _
      (SimFits F outBits κ C d) subClose_idealStep idealStep_replyFits (helem d hd) (hQ d hd)
      ⟨rfl, ⟨rfl, rfl, nofun, nofun, nofun⟩, rfl, nofun⟩

end Cslib.Crypto.Protocols.UC.VOPRF

end
