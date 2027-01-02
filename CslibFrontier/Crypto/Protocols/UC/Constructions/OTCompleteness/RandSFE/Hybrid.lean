/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.FullCorruption
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.XorCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized SFE from Deterministic SFE: Protocol and Simulator

Every party adds a uniform share `rᵢ` of the random tape to its input and calls the deterministic
functionality `fsfeCircuitFamily` once, for the circuit family `xorRandCircuit` that evaluates the
randomized circuit on the XOR of all shares. This file defines that protocol, `randSFEHybrid`, its
composition `randSFEProtocol` with the ideal deterministic functionality, and the straight-line
simulator `randSFESim`, and certifies all of them uniform strict PPT. The emulation theorems are in
the `Simulation` and `Realize` modules of this directory.

The coin-sharing idea is the reduction from randomized to deterministic functionalities in
[Goldreich2004], Section 7.3.1; the UC protocol with abort and its simulator are original library
constructions.

## The simulator

* If some party is honest, `randSFEHonestSim` forwards every backdoor activation, strips the share
  from every input of a corrupted party, and relays outputs. It has no state and draws no coins: the
  tape of the ideal functionality takes the place of the share of an honest party.
* If every party is corrupted, the corrupted shares determine the tape, and stripping them would be
  wrong. There `randSFESim` runs the real protocol by itself (`fullCorruptionSim`), so it covers
  every corruption set.

The outer party port of a corrupted party is inert in a composed protocol
(`Cslib.Crypto.Protocols.UC.compose`): the inner corruption router answers `none`. The simulator
answers it in the same way.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFEHybrid`, `Cslib.Crypto.Protocols.UC.randSFEProtocol`: the
  protocol over any deterministic SFE subroutine, and over the ideal one.
* `Cslib.Crypto.Protocols.UC.stripTape`, `Cslib.Crypto.Protocols.UC.randSFESimQuery`,
  `Cslib.Crypto.Protocols.UC.randSFESimReply`, `Cslib.Crypto.Protocols.UC.randSFEHonestSim`,
  `Cslib.Crypto.Protocols.UC.randSFESim`: the simulators.
* `Cslib.Crypto.Protocols.UC.randSFERealNetPort`: the word port of the real network.

## Main results

* `Cslib.Crypto.Protocols.UC.isBounded_randSFEHybrid`: at most two calls per activation.
* `Cslib.Crypto.Protocols.UC.randSFEHybrid_isPPT`,
  `Cslib.Crypto.Protocols.UC.randSFEHybrid_isCostBounded`: strict PPT and per-activation
  request-cost bound of `randSFEHybrid`.
* `Cslib.Crypto.Protocols.UC.randSFEHybrid_isPPT_compose`,
  `Cslib.Crypto.Protocols.UC.randSFEProtocol_isPPT`: strict PPT of the protocol over any strict-PPT
  subroutine, and over ideal deterministic SFE.
* `Cslib.Crypto.Protocols.UC.randSFEHonestSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.randSFEHonestSim_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.randSFESim_isPPT`: strict PPT of the simulators.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares, for private (semi-honest) computation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-- The coin-sharing protocol: a party that receives `input x` draws a uniform share `r` of
`wRand κ` bits and submits `x ++ r` to the subroutine; polls are forwarded. The protocol has no
state and no network of its own. -/
@[expose] def randSFEHybrid (n : ℕ) (wRand : ℕ → ℕ) :
    HybridProtocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) Unit Unit
      (SFEInput (List Bool)) (SFEOutput (List Bool)) := fun κ _ => {
  State := PUnit
  init := pure PUnit.unit
  handle
    | .inl (i, .input x) => StateT.lift do
        let r ← ProbOracleComp.sample (BitString.uniformBits (wRand κ))
        ProbOracleComp.query (spec := partySpec n _ _) (i, .input (x ++ r))
    | .inl (i, .query) => StateT.lift (ProbOracleComp.query (spec := partySpec n _ _) (i, .query))
    | .inr () => pure () }

/-- Network queries of `randSFEProtocol`. -/
abbrev RandSFERealQ (n : ℕ) : Type :=
  RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))

/-- Network replies of `randSFEProtocol`. -/
abbrev RandSFERealR (n : ℕ) : Type :=
  RoutedNetR (SFEOutput (List Bool))
    (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n))

/-- The coin-sharing protocol over ideal deterministic SFE for `xorRandCircuit`. -/
@[expose] def randSFEProtocol (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  compose (randSFEHybrid n wRand)
    (fsfeCircuitFamily n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C)).toProtocol

/-- Remove the tape share from a corrupted party's input of the expected length `a + b`. An input
of any other length would be rejected by the real functionality and becomes a poll, which has no
effect. -/
@[expose] def stripTape (a b : ℕ) : SFEInput (List Bool) → SFEInput (List Bool)
  | .input y => if y.length = a + b then .input (y.take a) else .query
  | .query => .query

/-- The ideal activation that simulates a real network query. Queries without effect become a
status request, whose reply is dropped by `randSFESimReply`. -/
@[expose] def randSFESimQuery {n : ℕ} (a b : ℕ) :
    RandSFERealQ n → RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n)
  | .inl _ => .inr .query
  | .inr (.inl ()) => .inr .query
  | .inr (.inr (.inl (i, x))) => .inl (i, stripTape a b x)
  | .inr (.inr (.inr q)) => .inr q

/-- The real network reply to a query, computed from the reply to its simulated activation. -/
@[expose] def randSFESimReply {n : ℕ} :
    RandSFERealQ n → RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) → RandSFERealR n
  | .inl _, _ => .inl none
  | .inr (.inl ()), _ => .inr (.inl ())
  | .inr (.inr (.inl (_, .input _))), _ => .inr (.inr (.inl none))
  | .inr (.inr (.inl (_, .query))), r => .inr (.inr (.inl (r.elim _root_.id fun _ => none)))
  | .inr (.inr (.inr _)), r => .inr (.inr r)

/-- Stateless simulator for a corruption set with an honest party: strip the shares of corrupted
inputs and forward everything else. -/
@[expose] def randSFEHonestSim (n : ℕ) (wIn wRand : ℕ → ℕ) :
    Adversary n (RandSFERealQ n) (RandSFERealR n)
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) := fun κ _ => {
  State := PUnit
  init := pure PUnit.unit
  handle := fun q => StateT.lift
    (randSFESimReply q <$> queryNet (randSFESimQuery (wIn κ) (wRand κ) q)) }

/-- One activation of `randSFEHonestSim` makes one ideal query and translates its reply. -/
theorem randSFEHonestSim_handle_run (n : ℕ) (wIn wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (q : RandSFERealQ n) (s : PUnit) :
    ((randSFEHonestSim n wIn wRand κ Cset).handle q).run s =
      (fun r => (randSFESimReply q r, s)) <$>
        queryNet (randSFESimQuery (wIn κ) (wRand κ) q) :=
  (StateT.run_lift _ _).trans ((bind_map_left _ _ _).trans (bind_pure_comp _ _))

/-- The simulator for every corruption set: `randSFEHonestSim` if some party is honest, and
otherwise the real protocol run locally. It does not depend on the environment. -/
@[expose] def randSFESim (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :
    Adversary n (RandSFERealQ n) (RandSFERealR n)
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fullCorruptionSim (randSFEProtocol n wIn wRand wOut C) (randSFEHonestSim n wIn wRand)

/-- Word port of the network of `randSFEProtocol`. -/
abbrev randSFERealNetPort (n : ℕ) [NeZero n] : WordPort (RandSFERealQ n) (RandSFERealR n) :=
  WordPort.sum (sfeFamilyPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (sfeFamilyIdealNetPort n))

/-- An activation of `randSFEHybrid` makes at most two calls: its coins and the subroutine. -/
theorem isBounded_randSFEHybrid (n : ℕ) (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFEHybrid n wRand κ Cset).IsBounded 2 := by
  have h (q : (Fin n × SFEInput (List Bool)) ⊕ Unit) (s : PUnit) :
      OracleComp.IsQueryBounded (((randSFEHybrid n wRand κ Cset).handle q).run s) 2 := by
    rcases q with ⟨i, x | _⟩ | ⟨⟩
    · have hsub (r : List Bool) : OracleComp.IsQueryBounded (ProbOracleComp.query
          (spec := partySpec n (SFEInput (List Bool)) (SFEOutput (List Bool)))
          (i, .input (x ++ r))) 1 := .query _
      dsimp only [randSFEHybrid]
      rw [StateT.run_lift]
      exact ((Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded _)).bind
        hsub).bind fun _ => .pure _ 0
    · dsimp only [randSFEHybrid]
      rw [StateT.run_lift]
      exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ _
  exact ⟨.pure _ _, h⟩

section PPT

open ComputableInPolyTime

private theorem isOraclePPTOn_randSFEHybrid_handle (n : ℕ) [NeZero n] {wRand : ℕ → ℕ}
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite (Unit ⊕ Unit)) encBits)
      (encProd encBits encBits) (fun x : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool =>
        wordHandle (randSFEHybrid n wRand) (WordInterface.net (sfeFamilyPartyPort n))
          (WordInterface.protocol (sfeFamilyPartyPort n)
            (WordPort.ofDecoder Decoder.unit Decoder.unit))
          (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) := by
  let eH := encHandlerCall (encPPTParam n) (encFinite (Unit ⊕ Unit)) encBits
  let port := sfeFamilyPartyPort n
  let q (x : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool) :=
    port.queryDecoder.decode x.2.1.2
  have hκ : ComputableInPolyTime (fun x => x.1.secParam) eH encUnary := by realize_ppt [eH]
  have hlim : ComputableInPolyTime (fun x => x.1.replyBound) eH encUnary := by realize_ppt [eH]
  have hq : ComputableInPolyTime q eH (encProd (encFinEnum (Fin n)) sfeFamilyInputPort.query) :=
    by have := port.queryDecoder.computableInPolyTime
       realize_ppt [eH]
  have hopt := hq.snd'.of_enc_eq (encD := encSilentOption encBits) fun _ => rfl
  have hval : ComputableInPolyTime (fun x => (sfeInputEquiv _ (q x).2).getD []) eH encBits := by
    realize_ppt [eH]
  have hreq := ((hq.fst'.comp (fst eH encBits)).prod ((optionSome encBits).comp
    ((hval.comp (fst eH encBits)).bitsAppend (snd eH encBits)))).of_enc_eq
    (g := fun p : _ × List Bool =>
      ((q p.1).1, .input ((sfeInputEquiv _ (q p.1).2).getD [] ++ p.2))) (encD := port.query)
    fun _ => rfl
  have hparty := ((IsOraclePPTOn.cond hopt.optionIsSome
    (port.lowerWith_sampleBind (k := fun x r => queryNet
      ((q x).1, SFEInput.input ((sfeInputEquiv _ (q x).2).getD [] ++ r)))
      (ComputableInPolyTime.uniformBits (hwRand.comp hκ))
      (port.isOraclePPTOn_netCall hreq (hlim.comp (fst eH encBits))))
    (port.isOraclePPTOn_netCall hq hlim)).of_eq (g := fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) a.1.replyBound (match q a with
        | (i, .input x) => ProbOracleComp.sample (BitString.uniformBits (wRand a.1.secParam))
            >>= fun r => queryNet (i, .input (x ++ r))
        | (i, .query) => queryNet (i, .query))) fun a => by rcases q a with ⟨_, _ | _⟩ <;> rfl).map
    ((ComputableInPolyTime.of_eq (f := port.reply) (encOut := encBits) fun _ => rfl).prod
      (.const (encOut := encBits) ([] : List Bool)))
  refine (IsOraclePPTOn.cond (show ComputableInPolyTime (fun x : PPTParam n × ((Unit ⊕ Unit) ×
      List Bool) × List Bool => decide (x.2.1.1 = Sum.inl ())) eH encBool by realize_ppt [eH])
    hparty (show IsOraclePPTOn _ _ (fun _ => pure ([], [])) by realize_ppt [eH])).of_eq ?_
  rintro ⟨p, ⟨u | u, req⟩, sw⟩ <;> cases u
  · rw [ite_eq_left (by simp)]
    dsimp only [wordHandle, randSFEHybrid, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, q]
    rcases (sfeFamilyPartyPort n).queryDecoder.decode req with ⟨_, _ | _⟩ <;>
      simp only [StateT.run_lift, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
        map_eq_pure_bind, bind_assoc, pure_bind, punitWordCodec] <;> rfl
  · rw [ite_eq_right (by simp)]
    simp only [wordHandle, randSFEHybrid, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, WordPort.ofDecoder, punitWordCodec]
    rfl

/-- Strict-PPT certificate of `randSFEHybrid`, whose state is trivial. -/
private def randSFEHybridCert (n : ℕ) [NeZero n] {wRand : ℕ → ℕ}
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    PPTCertificate (randSFEHybrid n wRand) (WordInterface.net (sfeFamilyPartyPort n))
      (WordInterface.protocol (sfeFamilyPartyPort n)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) where
  codec _ _ := punitWordCodec
  init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  handle := isOraclePPTOn_randSFEHybrid_handle n hwRand
  normalize := ComputableInPolyTime.const ([] : List Bool)
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve _ _ _ _ h :=
    match OracleComp.mem_supportWith_map_iff.mp h with | ⟨_, _, e⟩ => e ▸ Nat.zero_le _

/-- `randSFEHybrid` is uniform strict PPT for every fixed `n ≥ 1` and unary polynomial-time tape
width `wRand` (definitionally `HybridProtocol.IsPPT`). -/
theorem randSFEHybrid_isPPT (n : ℕ) [NeZero n] {wRand : ℕ → ℕ}
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    Machine.IsPPTFamily (randSFEHybrid n wRand) (WordInterface.net (sfeFamilyPartyPort n))
      (WordInterface.protocol (sfeFamilyPartyPort n)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) :=
  ⟨randSFEHybridCert n hwRand⟩

/-- Each activation of `randSFEHybrid` sends at most one subroutine query, whose encoded length plus
one is at most the incoming party request length plus `wRand κ + 1` (and `0` on the `Unit` network
port), with private coins uncharged. -/
theorem randSFEHybrid_isCostBounded (n : ℕ) [NeZero n] (wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : (Fin n × SFEInput (List Bool)) ⊕ Unit) (s : PUnit) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun pq => ((sfeFamilyPartyPort n).query pq).length + 1)
      (((randSFEHybrid n wRand κ Cset).handle q).run s)
      (q.elim (fun pq => ((sfeFamilyPartyPort n).query pq).length + wRand κ + 1) fun _ => 0) := by
  let pf := sfeFamilyPartyPort n
  rcases q with ⟨i, x | _⟩ | ⟨⟩
  · have hlen (r : List Bool) :
        (pf.query (i, .input (x ++ r))).length = (pf.query (i, .input x)).length + r.length := by
      have hv (w) : (sfeFamilyInputPort.query (.input w)).length = w.length + 1 := rfl
      change (encProd (encFinEnum (Fin n)) sfeFamilyInputPort.query (i, .input (x ++ r))).length =
        (encProd (encFinEnum (Fin n)) sfeFamilyInputPort.query (i, .input x)).length + r.length
      enc_len [hv]
    rw [show (((randSFEHybrid n wRand κ Cset).handle (.inl (i, .input x))).run s) = _ from
      StateT.run_lift _ _, bind_assoc]
    refine (OracleComp.IsCostBounded.bind_on_support (n := 0)
      (m := (pf.query (i, .input x)).length + wRand κ + 1)
      (ProbOracleComp.isCostBounded_sample _ _) fun r hr => ?_).mono (le_of_eq (Nat.zero_add _))
    refine ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (le_of_eq ?_)
    change (pf.query (i, .input (x ++ r))).length + 1 + 0 = _
    rw [hlen, (BitString.length_of_mem_support_uniformList (by
      rwa [ProbOracleComp.support_sample, BitString.eval_uniformBits] at hr) : r.length = _)]
  · rw [show (((randSFEHybrid n wRand κ Cset).handle (.inl (i, .query))).run s) = _ from
      StateT.run_lift _ _]
    exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono
      ((Nat.add_zero _).trans_le (Nat.add_le_add_right (Nat.le_add_right _ _) 1))
  · exact .pure _ 0

/-- The coin-sharing protocol is uniform strict PPT over every strict-PPT subroutine `π`. An
activation costs the length of the input plus one tape share. -/
theorem randSFEHybrid_isPPT_compose (n : ℕ) [NeZero n] {wRand : ℕ → ℕ}
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    {NQ NR : Type} {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {net : WordPort NQ NR} (hπ : π.IsPPT (sfeFamilyPartyPort n) net) :
    (compose (randSFEHybrid n wRand) π).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (WordPort.sum (sfeFamilyPartyPort n) net)) := by
  let nq := WordPort.sum (sfeFamilyPartyPort n) net
  let cn := WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) nq
  let pf := sfeFamilyPartyPort n
  refine ((randSFEHybridCert n hwRand).hybridWrap (nq := nq)).isPPT_comp_of_steady_cost
    (hπ.corruptRouter (WordPort.computable_partyIndex sfeFamilyInputPort))
    (fun _ _ _ => by simp [PPTCertificate.hybridWrap, PPTCertificate.hybridWrapWith,
      PPTCertificate.hybridWrapWithEquiv, randSFEHybridCert])
    (fun p w => (pf.query (pf.queryDecoder.decode w)).length +
      (cn.query (cn.queryDecoder.decode w)).length + wRand p.secParam + 1)
    (by have := cn.queryDecoder.computableInPolyTime.encoding_comp
        have := pf.queryDecoder.computableInPolyTime.encoding_comp
        realize_ppt) fun p req st => ?_
  cases st
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · change OracleComp.IsCostBounded _ (liftParty (((randSFEHybrid n wRand p.secParam
      p.corrupted).handle (.inl (pf.queryDecoder.decode w))).run PUnit.unit)) _
    exact (isCostBounded_liftParty nq (randSFEHybrid_isCostBounded n wRand p.secParam p.corrupted
      (.inl (pf.queryDecoder.decode w)) PUnit.unit)).mono
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) 1)
  · change OracleComp.IsCostBounded _ (((hybridWrap (randSFEHybrid n wRand p.secParam
      p.corrupted)).handle (.inr (cn.queryDecoder.decode w))).run PUnit.unit) _
    rcases cn.queryDecoder.decode w with ⟨⟩ | sq
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inl _ () _)).mpr <|
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inr _ sq _)).mpr <|
        (OracleComp.isCostBounded_map_iff _ _ _).mpr <| (OracleComp.IsCostBounded.query _).mono <|
          Nat.le_add_right_of_le <| Nat.le_add_right_of_le (Nat.le_add_left _ _)

/-- `randSFEProtocol` is uniform strict PPT for every fixed `n ≥ 1` and every uniform circuit
family with polynomial-time computable input and tape widths. -/
theorem randSFEProtocol_isPPT (n : ℕ) [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (randSFEProtocol n wIn wRand wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (sfeFamilyIdealNetPort n)) :=
  randSFEHybrid_isPPT_compose n hwRand (fsfeCircuitFamily_isPPT n _ (by realize_ppt)
    (computableInPolyTime_xorRandCircuit n hwIn hwRand hC)).toProtocol

/-- Branch on the second factor of a product using `ComputableInPolyTime.sumElimSnd`. -/
theorem computable_sumSnd {γ α β δ : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {eb : β ↪ List Bool} {ed : δ ↪ List Bool} {f : γ × (α ⊕ β) → δ}
    (hl : ComputableInPolyTime (fun p : γ × α => f (p.1, .inl p.2)) (encProd eg ea) ed)
    (hr : ComputableInPolyTime (fun p : γ × β => f (p.1, .inr p.2)) (encProd eg eb) ed) :
    ComputableInPolyTime f (encProd eg (encSum ea eb)) ed :=
  (sumElimSnd (left := fun g a => f (g, .inl a)) (right := fun g b => f (g, .inr b))
    hl hr).of_enc_eq fun | ⟨_, .inl _⟩ | ⟨_, .inr _⟩ => rfl

private theorem computable_randSFESimQuery (n : ℕ) [NeZero n] {wIn wRand : ℕ → ℕ}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × RandSFERealQ n => randSFESimQuery (wIn p.1) (wRand p.1) p.2)
      (encProd encUnary (randSFERealNetPort n).query) (sfeFamilyIdealNetPort n).query := by
  let eP := (sfeFamilyPartyPort n).query
  let eB := (sfeBackPort n).query
  refine computable_sumSnd (const (Sum.inr SFEBackdoor.query))
    (computable_sumSnd (const (Sum.inr SFEBackdoor.query))
      (computable_sumSnd ?_ ((sumInr eP eB).comp (snd encUnary eB))))
  have hq : ComputableInPolyTime Prod.snd (encProd encUnary eP)
      (encProd (encFinEnum (Fin n)) sfeFamilyInputPort.query) := snd _ _
  have hopt : ComputableInPolyTime (fun p : ℕ × (Fin n × SFEInput (List Bool)) =>
      sfeInputEquiv (List Bool) p.2.2) (encProd encUnary eP) (encSilentOption encBits) :=
    hq.snd'.of_enc_eq fun _ => rfl
  refine (sumInl eP eB).comp ((hq.fst'.prod (optionElimWithInput (body := fun p y =>
    if y.length = wIn p.1 + wRand p.1 then some (y.take (wIn p.1)) else none)
    hopt (const none) (by realize_ppt))).of_enc_eq fun ⟨_, _, x⟩ => ?_)
  cases x with
  | query => rfl
  | input _ =>
    dsimp only [stripTape, sfeInputEquiv, Equiv.coe_fn_mk, Option.elim_some]
    split_ifs <;> rfl

private theorem computable_randSFESimReply (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun p : RandSFERealQ n ×
        RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) => randSFESimReply p.1 p.2)
      (encProd (randSFERealNetPort n).query (sfeFamilyIdealNetPort n).reply)
      (randSFERealNetPort n).reply := by
  let eP := (sfeFamilyPartyPort n).reply
  let eU := (WordPort.ofDecoder Decoder.unit Decoder.unit).reply
  let eI := (sfeFamilyIdealNetPort n).reply
  let Out := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)
  have hwrap : ComputableInPolyTime (fun r : Out => (Sum.inr (Sum.inr r) : RandSFERealR n))
      eI (randSFERealNetPort n).reply := (sumInr eP (encSum eU eI)).comp (sumInr eU eI)
  refine ComputableInPolyTime.comp (f := fun p : Out × RandSFERealQ n => randSFESimReply p.2 p.1)
    ?_ ((snd (randSFERealNetPort n).query eI).prod (fst _ _))
  refine computable_sumSnd (const (Sum.inl none))
    (computable_sumSnd (const (Sum.inr (Sum.inl ())))
      (computable_sumSnd ?_ (hwrap.comp (fst eI (sfeBackPort n).query))))
  have hq : ComputableInPolyTime Prod.snd (encProd eI (sfeFamilyPartyPort n).query)
      (encProd (encFinEnum (Fin n)) sfeFamilyInputPort.query) := snd _ _
  have hopt : ComputableInPolyTime (fun p : Out × (Fin n × SFEInput (List Bool)) =>
      sfeInputEquiv (List Bool) p.2.2) (encProd eI (sfeFamilyPartyPort n).query)
      (encSilentOption encBits) := hq.snd'.of_enc_eq fun _ => rfl
  have hout : ComputableInPolyTime (fun r : Out => r.elim _root_.id fun _ => none) eI eP :=
    sumElim .id' (const none)
  refine (hwrap.comp ((sumInl eP (sfeBackPort n).reply).comp
    (hopt.optionIsSome.ite' (const none) (hout.comp (fst _ _))))).of_enc_eq fun ⟨_, _, x⟩ => ?_
  cases x <;> rfl

private theorem isOraclePPTOn_randSFEHonestSim_handle (n : ℕ) [NeZero n] {wIn wRand : ℕ → ℕ}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite Unit) encBits)
      (encProd encBits encBits) (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
        wordHandle (randSFEHonestSim n wIn wRand) (WordInterface.net (sfeFamilyIdealNetPort n))
          (WordInterface.net (randSFERealNetPort n))
          (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) := by
  let real := randSFERealNetPort n
  let ideal := sfeFamilyIdealNetPort n
  let eH := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hq : ComputableInPolyTime (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
      real.queryDecoder.decode x.2.1.2) eH real.query := by
    have hd := real.queryDecoder.computableInPolyTime
    realize_ppt [eH]
  have hκ : ComputableInPolyTime (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
      x.1.secParam) eH encUnary := by realize_ppt [eH]
  have hcall := ideal.isOraclePPTOn_netCall ((computable_randSFESimQuery n hwIn hwRand).comp
    (hκ.prod hq)) (limit := fun x => x.1.replyBound) (by realize_ppt [eH])
  have hrep : ComputableInPolyTime (fun p : (PPTParam n × (Unit × List Bool) × List Bool) ×
      RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) =>
        real.reply (randSFESimReply (real.queryDecoder.decode p.1.2.1.2) p.2))
      (encProd eH ideal.reply) encBits :=
    ((computable_randSFESimReply n).comp ((hq.comp (fst _ _)).prod (snd _ _))).of_enc_eq
      fun _ => rfl
  refine (hcall.map_with (f := fun x r => (real.reply (randSFESimReply
    (real.queryDecoder.decode x.2.1.2) r), ([] : List Bool)))
    (hrep.prod (const (encOut := encBits) []))).of_eq fun x => ?_
  dsimp only [wordHandle]
  rw [randSFEHonestSim_handle_run]
  simp only [ProbOracleComp.lowerWith]
  rfl

/-- `randSFEHonestSim` is uniform strict PPT. It does not evaluate the circuit. -/
theorem randSFEHonestSim_isPPT (n : ℕ) [NeZero n] {wIn wRand : ℕ → ℕ}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    (randSFEHonestSim n wIn wRand).IsPPT (sfeFamilyIdealNetPort n) (randSFERealNetPort n) :=
  ⟨{ codec := fun _ _ => punitWordCodec
     init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
     handle := isOraclePPTOn_randSFEHonestSim_handle n hwIn hwRand
     normalize := ComputableInPolyTime.const ([] : List Bool)
     growth := fun _ _ => 0
     growth_poly := PolyBounded.const 0
     preserve := fun _ _ _ _ h => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
      exact Nat.zero_le _ }⟩

/-- The replies of `randSFEHonestSim` are polynomially bounded, relative to the bound on the
replies it receives. -/
theorem randSFEHonestSim_isReplyBounded (n : ℕ) [NeZero n] (wIn wRand : ℕ → ℕ) :
    Machine.IsReplyBounded (randSFEHonestSim n wIn wRand)
      (WordInterface.net (sfeFamilyIdealNetPort n)) (WordInterface.net (randSFERealNetPort n)) := by
  obtain ⟨bound, hpoly, hle⟩ :=
    (WordInterface.net (sfeFamilyIdealNetPort n)).exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bound p + 3, by growth_poly,
    fun p q (s : PUnit) (x : RandSFERealR n × PUnit) hx => ?_⟩
  let iI := WordInterface.net (sfeFamilyIdealNetPort n)
  have hx' : x ∈ OracleComp.support (ProbOracleComp.simulate (iI.lowerQuery p.replyBound)
      ((fun r => (randSFESimReply q r, s)) <$>
        queryNet (randSFESimQuery (wIn p.secParam) (wRand p.secParam) q))) :=
    (congrArg (fun c : ProbOracleComp _ (RandSFERealR n × PUnit) =>
        x ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound c))
      (randSFEHonestSim_handle_run n wIn wRand p.secParam p.corrupted q s)).mp hx
  rw [ProbOracleComp.simulate_map] at hx'
  obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx'
  obtain ⟨u, hu, hdec⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query _ _ _ hr
  have hb := hle p (randSFESimQuery (wIn p.secParam) (wRand p.secParam) q) u
  rw [List.take_of_length_le hu, hdec] at hb
  refine le_trans ?_ (Nat.add_le_add_right hb 3)
  change ((randSFERealNetPort n).reply (randSFESimReply q r)).length ≤
    ((sfeFamilyIdealNetPort n).reply r).length + 3
  have hinl (o : Option (SFEOutput (List Bool))) :
    ((sfeFamilyIdealNetPort n).reply (.inl o)).length =
    ((sfeFamilyPartyPort n).reply o).length + 1 := rfl
  have h1 (o : Option (SFEOutput (List Bool))) : ((randSFERealNetPort n).reply (.inl o)).length =
    ((sfeFamilyPartyPort n).reply o).length + 1 := rfl
  have h2 : ((randSFERealNetPort n).reply (.inr (.inl ()))).length = 2 := rfl
  have h3 (r) : ((randSFERealNetPort n).reply (.inr (.inr r))).length =
    ((sfeFamilyIdealNetPort n).reply r).length + 2 := rfl
  have h0 : ((sfeFamilyPartyPort n).reply none).length = 0 := rfl
  rcases q with _ | (_ | (⟨_, _ | _⟩ | _)) <;> rcases r with o | b <;>
    simp only [randSFESimReply, Sum.elim_inl, Sum.elim_inr, id_eq, h1, h2, h3, hinl, h0] <;> omega

/-- `randSFESim` is uniform strict PPT under the hypotheses of `randSFEProtocol_isPPT`. -/
theorem randSFESim_isPPT (n : ℕ) [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (randSFESim n wIn wRand wOut C).IsPPT (sfeFamilyIdealNetPort n) (randSFERealNetPort n) :=
  (randSFEHonestSim_isPPT n hwIn hwRand).fullCorruptionSim
    (WordPort.computable_partyIndex sfeFamilyInputPort)
    (randSFEProtocol_isPPT n C hwIn hwRand hC)

end PPT

end Cslib.Crypto.Protocols.UC
