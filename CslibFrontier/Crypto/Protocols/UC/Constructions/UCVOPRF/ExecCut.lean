/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.OneMoreGapDH
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.ExecCut.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sampling.Protocol
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerReduction
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.HonestServerReduction
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sampling
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sampling.Internal
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.Set.Finite.List

/-!
# Execution-capped emulation for the fair-coin two-party VOPRF

The simulator `voprfSimSampled` is fixed before the tester and the static corruption set. In the
single-session, two-party, pull-based, local programmable-RO model of `UCVOPRF.Sampling`, testers
have polynomial total request cost, bounding both off-group descriptors submitted to
`VOPRFROQuery.hashGroup` and `VOPRFROQuery.hashChal` and the accumulated ideal ticket count.

Unlike `foprf`, `fvoprf` also echoes a write-once `committedKey` registered through
`VOPRFBackQ.registerKey`, so query count alone does not cap ideal replies for an arbitrary
simulator (witnessed by an inline negative-separation example below). Against `fvoprf`,
`voprfSimSampled` checks `F.encDesc c₀.desc == F.encDesc st.param` and
`DecodablePrimeOrderGroupFamily.isElem` before every `registerKey`, bounding `committedKey` by
`F.elemLenBound d` without bounding the caller's request lengths
(`protocolCap_fvoprf_voprfSimSampled`).

`voprfExecCutSource` requires steady adversaries for strict-PPT composition. Both
`execCap_voprfSimSampled` and `close_voprfSampled_of_gapCDH_of_oneMoreGapDH_of_cost` hold under the
weaker per-activation request-cost condition without steadiness. Neither a global reply bound nor a
request-cost bound on the simulator is assumed.

## Assumptions across static corruption sets

* `C = {0, 1}`: unconditional (statistical dyadic-sampling error `(6 * q + 1) / 2 ^ κ`).
* `C = {0}`: negligible expected inverse group order (Fiat–Shamir DLEQ soundness, no DH hardness).
* `C = ∅`: `DecodablePrimeOrderGroupFamily.GapCDH` (also implies negligible expected inverse group
  order, so `voprfSampled_emulatesOn_execCut_of_gapCDH` covers every `scope` with `¬ scope {1}`).
* `C = {1}`: `DecodablePrimeOrderGroupFamily.OneMoreGapDH` (novel to this library; implies both
  `GapCDH` and negligible expected inverse group order, so
  `voprfSampled_emulatesOn_execCut_of_oneMoreGapDH` covers every `scope`).

## Model boundary

This is `Computational.EmulatesOn` in this library's static-corruption, pull-based, local
programmable-RO UC word model (not ITM UC, inheriting the implicit setup/channel assumptions and
RFC 9497 mode `0x01` deviations of `UCVOPRF.Protocol`), not unprofiled realization or a closed
running-time result. `Protocol.IsPPT` for `voprfRealSampled`, `voprfROSampled`, and
`(fvoprf gen out).toProtocol`, as well as `Computational.BoundedEmulation`, require a separate
bridge for unreachable states with oversized stored parameters (`#8377`, `#10521`). All declarations
are original formalizations for this library.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfExecCutSource`: source profile admitting steady adversaries
  and request-cost-bounded testers under a chosen static corruption policy.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.protocolCap_fvoprf_voprfSimSampled`: ideal-side `ProtocolCap`
  for `voprfSimSampled` against any query-bounded absorbed environment.
* `Cslib.Crypto.Protocols.UC.VOPRF.execCap_voprfSimSampled`: both ideal-side reply caps for
  `compSim (voprfSimSampled F out) A` without requiring a steady caller.
* `Cslib.Crypto.Protocols.UC.VOPRF.close_voprfSampled_of_gapCDH_of_oneMoreGapDH_of_cost`: sampled
  distinguishing closeness under request-cost bounds, without steadiness, with exact per-corruption
  assumptions.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfSampled_execCut_witness_of_gapCDH_of_oneMoreGapDH`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfSampled_emulatesOn_execCut_of_gapCDH_of_oneMoreGapDH`:
  profiled witness and emulation into `Computational.Profile.execCut` with exact per-corruption
  assumptions.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfSampled_emulatesOn_execCut_of_gapCDH`: profiled emulation
  under `GapCDH` for any corruption policy excluding `{1}`.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfSampled_emulatesOn_execCut_of_oneMoreGapDH`: profiled
  emulation under `OneMoreGapDH` for any corruption policy.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open Cslib.Crypto.Protocols.UC.VOPRF.SamplingInternal
open scoped ENNReal NNReal

section Main

variable (F : DecodablePrimeOrderGroupFamily) (dd : Decoder F.encDesc)
  {gen : ℕ → ProbComp F.Desc} {out : ℕ → ℕ}

private abbrev FvoprfFits (out : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (s : VOPRFState F.Desc (List Bool)) : Prop :=
  FvoprfStateFits out κ d (fun pk => F.isElem (d, pk) = true) s

private abbrev idealWire := WordInterface.exec (voprfPartyPort F dd) (voprfIdealNetPort F dd)

private abbrev idealMachine (gen : ℕ → ProbComp F.Desc) (out : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) :=
  corruptRouter C ((fvoprf (Key := List Bool) gen out).toProtocol κ C)

private abbrev VPartySpec := partySpec 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))

private abbrev IdealPost (gen : ℕ → ProbComp F.Desc) (out : ℕ → ℕ) (κ b L : ℕ)
    (C : Finset (Fin 2)) {α : Type}
    (p : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      VOPRFIdealNetQ (VOPRFIdealNetR F)) α)
    (s : VOPRFState F.Desc (List Bool)) (post : α → VOPRFState F.Desc (List Bool) → Prop) : Prop :=
  RepliesFitPost (idealMachine F gen out κ C) WordInterface.empty (idealWire F dd) b L p s post

private theorem party_step {κ : ℕ} {d : F.Desc} {s t : VOPRFState F.Desc (List Bool)}
    {i : Fin 2} {x : VOPRFInput} {r : Option (VOPRFOutput F.Desc (List Bool))}
    (hs : FvoprfFits F out κ d s) (h : (r, t) ∈ (fvoprfOnInput out i x s).eval.support) :
    FvoprfFits F out κ d t ∧ t.allowed ≤ s.allowed + 1 ∧
      ((voprfPartyPort F dd).reply r).length ≤
        2 * (F.encDesc d).length + F.elemLenBound d + out κ + 4 := by
  obtain ⟨ht, ha, _, hr⟩ := fvoprfOnInput_stateFits i x hs h
  refine ⟨ht, ha, ?_⟩
  rcases r with _ | (⟨d', pk⟩ | y)
  · exact Nat.zero_le _
  · obtain ⟨rfl, hpk⟩ : d' = d ∧ F.isElem (d, pk) = true := by cases x <;> simp_all
    obtain ⟨g, -, hge⟩ := F.exists_decode_eq_some_of_isElem hpk
    have _ : pk.length ≤ F.elemLenBound d' := hge ▸ F.length_encode_le_elemLenBound d' g
    change (encSilentOption (encSum (encProd F.encDesc encBits) encNat)
      (some (.inl (d', pk)))).length ≤ _
    enc_len
  · have _ : (encNat y).length ≤ out κ := by cases x <;> simp_all
    change (encSilentOption (encSum (encProd F.encDesc encBits) encNat)
      (some (.inr y))).length ≤ _
    enc_len

private theorem ideal_step {κ b : ℕ} {d : F.Desc} {s t : VOPRFState F.Desc (List Bool)}
    (C : Finset (Fin 2)) (q : (Fin 2 × VOPRFInput) ⊕ VOPRFIdealNetQ)
    (r : execSpec 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) VOPRFIdealNetQ
      (VOPRFIdealNetR F) q)
    (hs : FvoprfFits F out κ d s)
    (hreg : ∀ pk, q = .inr (.inr (.registerKey pk)) → F.isElem (d, pk) = true)
    (h : (r, t) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((idealMachine F gen out κ C).handle q).run s))) :
    FvoprfFits F out κ d t ∧ t.allowed ≤ s.allowed + 1 ∧
      ((idealWire F dd).reply q r).length ≤
        2 * (F.encDesc d).length + 2 * F.elemLenBound d + 2 * s.allowed + out κ + 10 := by
  dsimp only [idealMachine, corruptRouter, fvoprf, IdealFunctionality.toProtocol, routeNet,
    StateT.run, Functor.map, StateT.map, Pure.pure, StateT.pure] at h
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
      exact ⟨hs, Nat.le_succ _, Nat.zero_le _⟩
    · rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at h
      obtain ⟨ht, ha, hr⟩ := party_step F dd hs h
      exact ⟨ht, ha, hr.trans (by omega)⟩
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at h
    · obtain ⟨⟨v, _⟩, hv, heq⟩ := WordInterface.mem_lowerWith_bind_iff.mp
        (show (r, t) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
          (ProbOracleComp.sample (fvoprfOnInput out i x s) >>= fun p => pure (Sum.inl p.1, p.2)))
          from h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure heq)
      rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hv
      obtain ⟨ht, ha, _⟩ := party_step F dd hs hv
      exact ⟨ht, ha, by
        enc_len [idealWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
          voprfIdealNetPort, WordPort.sum]⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h)
      exact ⟨hs, Nat.le_succ _, show 1 ≤ _ by omega⟩
  · obtain ⟨⟨v, _⟩, hv, heq⟩ := WordInterface.mem_lowerWith_bind_iff.mp
      (show (r, t) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (ProbOracleComp.sample (fvoprfOnBackdoor out bq s) >>= fun p => pure (Sum.inr p.1, p.2)))
        from h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure heq)
    rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hv
    obtain ⟨ht, ha, _, hr⟩ := fvoprfOnBackdoor_stateFits bq hs
      (fun pk hq _ => hreg pk (by rw [hq])) hv
    refine ⟨ht, by omega, ?_⟩
    have _ := length_encNat_le_self s.allowed
    rcases v with st | (_ | y) <;> dsimp only at hr
    · subst st
      have _ : (encOption encBits t.committedKey).length ≤ F.elemLenBound d + 1 := by
        cases hck : t.committedKey with
        | none => enc_len
        | some pk =>
          obtain ⟨g, -, hge⟩ := F.exists_decode_eq_some_of_isElem (ht.committedKey pk hck)
          have _ : pk.length ≤ F.elemLenBound d := hge ▸ F.length_encode_le_elemLenBound d g
          enc_len
      enc_len [idealWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        voprfIdealNetPort, WordPort.sum, length_voprfBackPort_status, VOPRFState.toStatus,
        ht.param, ha]
    all_goals enc_len [idealWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
      voprfIdealNetPort, WordPort.sum, length_voprfBackPort_evalResult]

private theorem ideal_query_post {κ b B L : ℕ} {d : F.Desc} {C : Finset (Fin 2)}
    {s : VOPRFState F.Desc (List Bool)}
    (hlen : 2 * (F.encDesc d).length + 2 * F.elemLenBound d + 2 * B + out κ + 10 ≤ L)
    (hs : FvoprfFits F out κ d s) (ha : s.allowed ≤ B)
    (q : (Fin 2 × VOPRFInput) ⊕ VOPRFIdealNetQ)
    (hreg : ∀ pk, q = .inr (.inr (.registerKey pk)) → F.isElem (d, pk) = true) :
    IdealPost F dd gen out κ b L C (ProbOracleComp.query q) s
      (fun _ t => FvoprfFits F out κ d t ∧ t.allowed ≤ s.allowed + 1) :=
  .query fun ⟨r, _⟩ hr => by
    obtain ⟨ht, hta, hrl⟩ := ideal_step F dd C q r hs hreg hr
    exact ⟨hrl.trans (by omega), ht, hta⟩

private theorem lift_post_of_qb {κ b B L : ℕ} {d : F.Desc} {C : Finset (Fin 2)} {α : Type}
    (hlen : 2 * (F.encDesc d).length + 2 * F.elemLenBound d + 2 * B + out κ + 10 ≤ L)
    (p : VSimProg F α) (k : ℕ) (s : VOPRFState F.Desc (List Bool))
    (hs : FvoprfFits F out κ d s) (ha : s.allowed + k ≤ B)
    (hqb : p.IsQueryBounded k)
    (hreg : p.QueriesSatisfy fun nq => ∀ pk, nq = .inr (.registerKey pk) →
      F.isElem (d, pk) = true) :
    IdealPost F dd gen out κ b L C (Machine.liftRightProgram (VPartySpec F) p) s
      (fun _ t => FvoprfFits F out κ d t ∧ t.allowed ≤ s.allowed + k) := by
  induction p generalizing k s with
  | pure a => exact .pure ⟨hs, Nat.le_add_right _ _⟩
  | liftBind op cont ih =>
    obtain ⟨hle, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hqb
    obtain ⟨hq, hrc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hreg
    cases op with
    | inl j =>
      change IdealPost F dd gen out κ b L C
        (Machine.liftRightProgram (VPartySpec F)
          (ProbOracleComp.sample (ProbComp.unifFin j) >>= cont)) s _
      rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
      exact .sample_bind fun a _ => ih a k s hs ha (by simpa using hc a) (hrc a)
    | inr nq =>
      change 1 ≤ k at hle
      change IdealPost F dd gen out κ b L C
        (Machine.liftRightProgram (VPartySpec F) (ProbOracleComp.query nq >>= cont)) s _
      rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
      refine (ideal_query_post F dd hlen hs (by omega) (.inr nq)
        (fun pk hp => hq pk (Sum.inr.inj hp))).bind fun r t ⟨ht, hta⟩ => ?_
      exact (ih r (k - 1) t ht (by omega) (hc r) (hrc r)).mono fun _ _ ⟨ht', hta'⟩ =>
        ⟨ht', by omega⟩

private abbrev RegOk (d : F.Desc) (nq : VOPRFIdealNetQ) : Prop :=
  ∀ pk, nq = .inr (.registerKey pk) → F.isElem (d, pk) = true

private abbrev SimBodyOk (d : F.Desc) {α : Type} (p : VSimProg F α) : Prop :=
  p.IsQueryBounded 1 ∧ p.QueriesSatisfy (RegOk F d)

private theorem simBodyOk_zero {d : F.Desc} {α : Type} {p : VSimProg F α}
    (hp : p.IsQueryBounded 0) : SimBodyOk F d p := by
  classical
  refine ⟨hp.mono (Nat.zero_le 1), hp.of_le fun op => ?_⟩
  cases op with
  | inl _ => simp
  | inr q =>
    dsimp only [Sum.elim_inr]
    by_cases h : RegOk F d q
    · exact (ite_eq_left h).trans_le (Nat.zero_le 1)
    · exact (ite_eq_right h).le

private theorem simBodyOk_bind0 {d : F.Desc} {α β : Type} {p : VSimProg F α}
    {k : α → VSimProg F β} (hp : p.IsQueryBounded 0) (hk : ∀ a, SimBodyOk F d (k a)) :
    SimBodyOk F d (p >>= k) :=
  ⟨(hp.bind fun a => (hk a).1).mono (by omega), (simBodyOk_zero F hp).2.bind fun a => (hk a).2⟩

private theorem simBodyOk_query {d : F.Desc} {α : Type} (nq : VOPRFIdealNetQ) (hnq : RegOk F d nq)
    {k : VOPRFIdealNetR F → VSimProg F α} (hk : ∀ r, (k r).IsQueryBounded 0) :
    SimBodyOk F d (queryNet nq >>= k) :=
  ⟨((ProbOracleComp.IsQueryBounded.query nq).bind hk).mono (by omega),
    (ProbOracleComp.QueriesSatisfy.query hnq).bind fun r => (simBodyOk_zero F (hk r)).2⟩

private theorem sim_ro_ok {κ : ℕ} {d : F.Desc} {C : Finset (Fin 2)} (c : VOPRFSimCore F)
    (roQ : VOPRFROQuery F) : SimBodyOk F d (voprfSimHandleROSampled F out κ C roQ c) := by
  have hh1 (x : List Bool) : (voprfSimEnsureH1Sampled F κ x c).IsQueryBounded 0 := by
    unfold voprfSimEnsureH1Sampled
    cases c.h1Trapdoor.lookup x <;>
      first | exact .pure _ 0 | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  have hh2 (x u : List Bool) (c' : VOPRFSimCore F) :
      (voprfSimSampleH2 F out κ x u c').IsQueryBounded 0 :=
    ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  cases roQ with
  | hashGroup d' x =>
    dsimp only [voprfSimHandleROSampled]
    split_ifs
    · exact simBodyOk_zero F (hh1 x).bind_pure
    · cases c.roOther.lookup (.hashGroup d' x) <;>
        first | exact simBodyOk_zero F (.pure _ 0)
              | exact simBodyOk_zero F (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0)
  | hashChal d' tr =>
    dsimp only [voprfSimHandleROSampled]
    split_ifs
    · exact simBodyOk_zero F (voprfSimEnsureHChalSampled_isQueryBounded F κ tr c).bind_pure
    · cases c.roOther.lookup (.hashChal d' tr) <;>
        first | exact simBodyOk_zero F (.pure _ 0)
              | exact simBodyOk_zero F (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0)
  | hashOut x u =>
    dsimp only [voprfSimHandleROSampled]
    cases c.h2Cache.lookup (x, u) <;> try exact simBodyOk_zero F (.pure _ 0)
    dsimp only
    split_ifs <;> try exact simBodyOk_zero F (hh2 x u c)
    all_goals
      refine simBodyOk_bind0 F (hh1 x) fun ⟨_, c₁⟩ => ?_
      dsimp only
      try split_ifs
      all_goals try exact simBodyOk_zero F (hh2 x u c₁)
      exact simBodyOk_query F _ (fun _ h => by cases h) fun r => by
        rcases r with (_ | (_ | _)) | (_ | (_ | _)) <;>
          first | exact .pure _ 0 | exact hh2 x u c₁

private theorem sim_net_ok {κ : ℕ} {d : F.Desc} {C : Finset (Fin 2)}
    (st : VOPRFStatus F.Desc (List Bool)) {c : VOPRFSimCore F} (hcd : c.desc = d)
    (netQ : VOPRFNetQ) : SimBodyOk F d (voprfSimHandleNetSampled F κ C st netQ c) := by
  cases netQ with
  | publishPK =>
    dsimp only [voprfSimHandleNetSampled, voprfSimHandleNet]
    split_ifs <;> try exact simBodyOk_zero F (.pure _ 0)
    exact simBodyOk_query F _ (fun _ h => VOPRFBackQ.registerKey.inj (Sum.inr.inj h) ▸
      hcd ▸ F.isElem_encode c.desc _) fun _ => .pure _ 0
  | registerPK _ =>
    dsimp only [voprfSimHandleNetSampled, voprfSimHandleNet]
    split_ifs with hg <;> try exact simBodyOk_zero F (.pure _ 0)
    exact simBodyOk_query F _ (fun _ h => VOPRFBackQ.registerKey.inj (Sum.inr.inj h) ▸
      hcd ▸ hg.2.2.1) fun _ => .pure _ 0
  | deliverToServer _ =>
    dsimp only [voprfSimHandleNetSampled]
    cases st.committedKey <;> try exact simBodyOk_zero F (.pure _ 0)
    dsimp only
    split_ifs <;> try exact simBodyOk_zero F (.pure _ 0)
    exact simBodyOk_zero F (ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (voprfSimEnsureHChalSampled_isQueryBounded F κ _ c).bind_pure)
  | deliverToClient _ =>
    dsimp only [voprfSimHandleNetSampled]
    cases st.committedKey <;> cases c.simBlinded <;> try exact simBodyOk_zero F (.pure _ 0)
    dsimp only
    split
    · refine simBodyOk_bind0 F (voprfSimEnsureHChalSampled_isQueryBounded F κ _ c) fun _ => ?_
      split_ifs <;> first | exact simBodyOk_query F _ (fun _ h => by cases h) fun _ => .pure _ 0
                          | exact simBodyOk_zero F (.pure _ 0)
    · exact simBodyOk_zero F (.pure _ 0)
  | _ => exact simBodyOk_zero F (.pure _ 0)

private theorem withCore_post {κ b B L : ℕ} {d : F.Desc} {C : Finset (Fin 2)} {α β : Type}
    (hlen : 2 * (F.encDesc d).length + 2 * F.elemLenBound d + 2 * B + out κ + 10 ≤ L)
    {s : VOPRFState F.Desc (List Bool)} (hs : FvoprfFits F out κ d s) (ha : s.allowed + 1 ≤ B)
    (sim : VOPRFSimState F) (fb : α) (wrap : β → α)
    (body : VOPRFStatus F.Desc (List Bool) → VOPRFSimCore F → VSimProg F (β × VOPRFSimCore F))
    (hbody : ∀ st c, c.desc = d → (body st c).IsQueryBounded 1 ∧
      (body st c).QueriesSatisfy fun nq => ∀ pk, nq = .inr (.registerKey pk) →
        F.isElem (d, pk) = true) :
    IdealPost F dd gen out κ b L C
      (Machine.liftRightProgram (VPartySpec F)
        (voprfSimWithCoreSampled F κ C fb (fun st c => do
          let (r, c') ← body st c
          return (wrap r, c')) sim)) s
      (fun _ t => FvoprfFits F out κ d t ∧ t.allowed ≤ s.allowed + 1) := by
  simp only [voprfSimWithCoreSampled, voprfSimQueryStatus, queryNet,
    Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
  have hst : IdealPost F dd gen out κ b L C
      (ProbOracleComp.query (spec := execSpec 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
        VOPRFIdealNetQ (VOPRFIdealNetR F)) (.inr (.inr .status))) s
      (fun r t => r = Sum.inr (VOPRFBackR.status s.toStatus) ∧ t = s) :=
    .query fun ⟨r, t⟩ hr => by
      have hrl := (ideal_step F dd C (.inr (.inr .status)) r hs (fun _ h => by cases h) hr).2.2
      have hmem : (r, t) ∈ (Machine.closeEval
          (ProbOracleComp.sample (pure (VOPRFBackR.status s.toStatus, s)) >>=
            fun p => pure (Sum.inr p.1, p.2))).support :=
        mem_closeEval_of_mem_lowerWith_empty hr
      simp only [ProbOracleComp.sample_pure, pure_bind] at hmem
      exact ⟨hrl.trans (by omega), Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hmem)⟩
  refine (hst.bind (post := fun opt t => opt = some s.toStatus ∧ t = s)
      fun r t ⟨hr, ht⟩ => ?_).bind fun opt t ⟨hopt, ht⟩ => ?_
  · subst r t
    simpa only [Machine.liftRightProgram_pure] using .pure ⟨rfl, rfl⟩
  subst opt t
  simp only [Machine.liftRightProgram_bind]
  have hinit : IdealPost F dd gen out κ b L C
      (Machine.liftRightProgram (VPartySpec F) (voprfSimInitCoreSampled F κ C s.toStatus sim)) s
      (fun _ t => t = s) := by
    unfold voprfSimInitCoreSampled
    cases sim.core <;> dsimp only
    · split_ifs
      · simpa only [Machine.liftRightProgram_pure] using .pure rfl
      · simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
          Machine.liftRightProgram_pure]
        exact .sample_bind fun _ _ => .pure rfl
    · simpa only [Machine.liftRightProgram_pure] using .pure rfl
  refine hinit.bind fun c₀ t ht => ?_
  subst t
  split_ifs with hg
  · have hcd : c₀.desc = d := (F.encDesc.injective (beq_iff_eq.mp hg)).trans hs.param
    simp only [Machine.liftRightProgram_bind]
    have hsync : IdealPost F dd gen out κ b L C
        (Machine.liftRightProgram (VPartySpec F) (voprfSimSyncBlindedSampled F κ C s.toStatus c₀)) s
        (fun c₁ t => c₁.desc = d ∧ t = s) := by
      unfold voprfSimSyncBlindedSampled
      split_ifs
      · simpa only [Machine.liftRightProgram_pure] using .pure ⟨hcd, rfl⟩
      · cases c₀.simBlinded <;> dsimp only
        · simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
            Machine.liftRightProgram_pure]
          exact .sample_bind fun _ _ => .pure ⟨hcd, rfl⟩
        · simpa only [Machine.liftRightProgram_pure] using .pure ⟨hcd, rfl⟩
      · simpa only [Machine.liftRightProgram_pure] using .pure ⟨hcd, rfl⟩
    refine hsync.bind fun c₁ t ⟨hcd₁, ht⟩ => ?_
    subst t
    obtain ⟨hqb, hreg⟩ := hbody s.toStatus c₁ hcd₁
    refine ((lift_post_of_qb F dd hlen _ 1 s hs ha hqb hreg).bind fun _ _ h => ?_).bind
      fun _ _ h => by simpa only [Machine.liftRightProgram_pure] using .pure h
    simpa only [Machine.liftRightProgram_pure] using .pure h
  · simpa only [Machine.liftRightProgram_pure] using .pure ⟨hs, Nat.le_succ _⟩

private theorem sim_runFrom_post {κ b B L : ℕ} {d : F.Desc} (C : Finset (Fin 2))
    (hlen : 2 * (F.encDesc d).length + 2 * F.elemLenBound d + 2 * B + out κ + 10 ≤ L)
    (prog : ProbOracleComp (VOPRFExecSpec F) Bool) (n : ℕ)
    (sim : VOPRFSimState F) (s : VOPRFState F.Desc (List Bool))
    (hs : FvoprfFits F out κ d s) (ha : s.allowed + n ≤ B) (hp : prog.IsQueryBounded n) :
    IdealPost F dd gen out κ b L C
      ((liftAdversary (n := 2) (In := VOPRFInput) (Out := VOPRFOutput F.Desc (List Bool))
        (voprfSimSampled F out κ C)).runFrom prog sim) s (fun _ _ => True) := by
  let W := liftAdversary (n := 2) (In := VOPRFInput) (Out := VOPRFOutput F.Desc (List Bool))
    (voprfSimSampled F out κ C)
  induction prog generalizing n sim s with
  | pure _ => exact .pure trivial
  | liftBind op cont ih =>
    obtain ⟨hle, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    cases op with
    | inl j =>
      have hrun : W.runFrom (PFunctor.FreeM.liftBind (Sum.inl j) cont) sim =
          ProbOracleComp.sample (ProbComp.unifFin j) >>= fun a => W.runFrom (cont a) sim :=
        (Machine.runFrom_bind W (ProbOracleComp.sample (ProbComp.unifFin j)) cont sim).trans
          ((congrArg (· >>= _) (Machine.runFrom_sample W _ sim)).trans (bind_map_left _ _ _))
      exact (congrArg (fun p => IdealPost F dd gen out κ b L C p s _) hrun).mpr
        (.sample_bind fun a _ => ih a n sim s hs ha (by simpa using hc a))
    | inr q =>
      change 1 ≤ n at hle
      have hrun : W.runFrom (PFunctor.FreeM.liftBind (Sum.inr q) cont) sim =
          (W.handle q).run sim >>= fun y => W.runFrom (cont y.1) y.2 :=
        (Machine.runFrom_bind W (ProbOracleComp.query q) cont sim).trans
          (congrArg (· >>= _) (Machine.runFrom_query W q sim))
      refine (congrArg (fun p => IdealPost F dd gen out κ b L C p s _) hrun).mpr ?_
      have hstep : IdealPost F dd gen out κ b L C ((W.handle q).run sim) s
          (fun _ t => FvoprfFits F out κ d t ∧ t.allowed ≤ s.allowed + 1) := by
        rcases q with pq | (_ | (nq | (⟨_, rq⟩ | rq)))
        · change IdealPost F dd gen out κ b L C
            ((fun r => (r, sim)) <$> ProbOracleComp.query (.inl pq)) s _
          exact (ideal_query_post F dd hlen hs (by omega) (.inl pq) (fun _ h => nomatch h)).map
        · exact .pure ⟨hs, Nat.le_succ _⟩
        all_goals dsimp only [W, liftAdversary, Machine.liftRight, voprfSimSampled,
          voprfSimSampledHandle, StateT.run]
        · exact withCore_post F dd (gen := gen) (out := out) (κ := κ) (b := b) (B := B) (L := L)
            (d := d) (C := C) (α := RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))
            (β := VOPRFNetR F.Desc) hlen hs (by omega) sim (.inr (.inl .ack))
            (fun r => .inr (.inl r)) (fun st c => voprfSimHandleNetSampled F κ C st nq c)
            (fun st _ hcd => sim_net_ok F st hcd nq)
        · split_ifs
          · exact withCore_post F dd (gen := gen) (out := out) (κ := κ) (b := b) (B := B) (L := L)
              (d := d) (C := C)
              (α := RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))
              (β := VOPRFROValue) hlen hs (by omega) sim (.inr (.inr (.inl none)))
              (fun v => .inr (.inr (.inl (some v))))
              (fun _ c => voprfSimHandleROSampled F out κ C rq c) (fun _ c _ => sim_ro_ok F c rq)
          · simpa only [Machine.liftRightProgram_pure] using .pure ⟨hs, Nat.le_succ _⟩
        · exact withCore_post F dd (gen := gen) (out := out) (κ := κ) (b := b) (B := B) (L := L)
            (d := d) (C := C) (α := RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))
            (β := VOPRFROValue) hlen hs (by omega) sim (.inr (.inr (.inr (.digest 0))))
            (fun v => .inr (.inr (.inr v)))
            (fun _ c => voprfSimHandleROSampled F out κ C rq c) (fun _ c _ => sim_ro_ok F c rq)
      exact hstep.bind fun ⟨r, sim'⟩ t ⟨ht, hta⟩ => ih r (n - 1) sim' t ht (by omega) (hc r)

/-- A polynomial bound on the number of queries sent to `voprfSimSampled` suffices to cap the ideal
`fvoprf` protocol's replies, without bounding the caller's request lengths. Unlike
`OPRF.protocolCap_foprf`, `fvoprf` echoes its write-once `committedKey`, so this relies on
`voprfSimSampled` verifying `F.encDesc c₀.desc == F.encDesc st.param` and
`DecodablePrimeOrderGroupFamily.isElem` before every `VOPRFBackQ.registerKey` call. -/
theorem protocolCap_fvoprf_voprfSimSampled (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary) (C : Finset (Fin 2))
    {Y : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))}
    {B : ℕ × List Bool → ℕ}
    (hB : PolyBounded (fun p : ℕ × List Bool => (encProd encUnary encBits p).length) B)
    (hb : ∀ κ z, (Y κ z).IsQueryBounded (B (κ, z))) :
    Computational.ProtocolCap (voprfPartyPort F dd) (voprfBackPort F dd)
      (fvoprf gen out).toProtocol (voprfSimSampled F out) C Y := by
  obtain ⟨c, d, h⟩ := hgen.length_le
  obtain ⟨a, b, ha⟩ := hB.exists_le
  obtain ⟨u, v, hu⟩ := (F.computableInPolyTime_elemLenBound
    (show ComputableInPolyTime (fun x => x) F.encDesc F.encDesc from .id')).polyBounded.exists_le
  have _ := ComputableInPolyTime.length_bits.comp
    (show ComputableInPolyTime EnvParam.aux encEnvParam encBits by fun_prop)
  refine ⟨fun e => 2 * (c * (e.secParam + 1) ^ d) +
      2 * (u * (c * (e.secParam + 1) ^ d + 1) ^ v) +
      2 * (a * (2 * e.secParam + e.aux.length + 3) ^ b) + out e.secParam + 10,
    by realize_ppt, fun e σ oracle st s hs => ?_⟩
  supp_cases hs [corruptRouter, fvoprf, IdealFunctionality.toProtocol] with ⟨x, hx, rfl⟩
  have hlen : (F.encDesc x).length ≤ c * (e.secParam + 1) ^ d := by
    simpa only [encUnary_apply, List.length_replicate] using h e.secParam x hx
  have _ := (hu x).trans (Nat.mul_le_mul_left u (Nat.pow_le_pow_left
    (Nat.add_le_add_right hlen 1) v))
  have _ : B (e.secParam, e.aux) ≤ a * (2 * e.secParam + e.aux.length + 3) ^ b :=
    (ha (e.secParam, e.aux)).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by enc_len) b))
  let s₀ : VOPRFState F.Desc (List Bool) :=
    { secParam := e.secParam, param := x, committedKey := none,
      serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C) }
  have hpost := sim_runFrom_post F dd (gen := gen) (out := out) (κ := e.secParam) (d := x)
    (b := e.replyBound) (B := B (e.secParam, e.aux))
    (L := 2 * (c * (e.secParam + 1) ^ d) + 2 * (u * (c * (e.secParam + 1) ^ d + 1) ^ v) +
      2 * (a * (2 * e.secParam + e.aux.length + 3) ^ b) + out e.secParam + 10)
    C (by omega) (Y e.secParam e.aux) (B (e.secParam, e.aux))
    { secParam := e.secParam } s₀ ⟨rfl, rfl, nofun, nofun, nofun⟩ (by simp [s₀])
    (hb e.secParam e.aux)
  dsimp only [absorbAdversary, Machine.link]
  refine RepliesFitOn.bind_sample_iff.mpr fun sim hsim => ?_
  dsimp only [liftAdversary, Machine.liftRight, voprfSimSampled] at hsim
  rw [ProbComp.eval_pure] at hsim
  have hsim' : sim = ({ secParam := e.secParam } : VOPRFSimState F) :=
    (PMF.mem_support_pure_iff (α := VOPRFSimState F) _ _).mp hsim
  subst sim
  exact (hpost.map (f := Prod.fst) (post := fun _ _ => True)).1 σ oracle st

variable {Q R : Type} {control : WordPort Q R}
  {A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
    (VOPRFRealNetQ F) (VOPRFRealNetR F) Q R}
  {Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) Q R}

/-- Both reachable reply caps for the composed VOPRF simulator, including for nonsteady strict-PPT
adversaries satisfying the request-cost bound. This is a cap, not a certificate for composition. -/
theorem execCap_voprfSimSampled (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary)
    (hA : A.IsPPT (voprfRealNetPort F dd) control)
    (ha : AdversaryRequestCostBounded (voprfRealNetPort F dd) control A)
    (C : Finset (Fin 2)) (hz : HasPolyRequestCost (voprfPartyPort F dd) control Z) :
    Computational.ExecCap (voprfPartyPort F dd) (voprfBackPort F dd) control
      (fvoprf gen out).toProtocol (compSim (voprfSimSampled F out) A) C Z := by
  obtain ⟨B, hB, hb⟩ := hasPolyRequestCost_absorbAdversary _ _ _ ha C Z hz
  refine ⟨Computational.adversaryCap_compSim_of_cost _ _ _ _
      (isPPT_voprfSimSampled F dd hout) hA ha C Z hz, ?_⟩
  unfold Computational.ProtocolCap
  rw [absorbAdversary_compSim]
  exact protocolCap_fvoprf_voprfSimSampled F dd hgen hout C hB.polyBounded fun κ z =>
    (hb κ z).of_le fun q => by cases q <;> simp [WordInterface.requestCost]

/-! ### Off-group queries and sampled closeness -/

private theorem sampled_elem_cap {draw : Computational.Sampler}
    (hdraw : IsPPTOn encUnary encBits draw)
    {Y : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))}
    (hy : HasPolyRequestCost (voprfPartyPort F dd) (voprfRealNetPort F dd) Y) :
    ∃ L : ℕ → ℕ, ComputableInPolyTime L encUnary encUnary ∧
      ∀ κ, ∀ z ∈ (draw κ).eval.support, ∀ d m, VOPRFElemBoundedAt F d (L κ) m (Y κ z) := by
  obtain ⟨B, hB, hb⟩ := hy
  obtain ⟨c, e, hc⟩ := hB.polyBounded.exists_le
  obtain ⟨a, b, ha⟩ := hdraw.length_le
  obtain ⟨u, v, hu⟩ := (polyBounded_voprfReqPayloadBound F dd).exists_le
  refine ⟨fun κ => u * (c * (2 * κ + a * (κ + 1) ^ b + 3) ^ e + 1) ^ v,
    by realize_ppt, fun κ z hz _ _ => VOPRFElemBoundedAt.of_queriesSatisfy
      (ProbOracleComp.QueriesSatisfy.mono (queriesSatisfy_of_cost _ (hb κ z)) fun q hq => ?_)⟩
  let I := voprfExecWire F dd
  have hdec : voprfExecPayloadLen F (I.decodeQuery (I.channel q) (I.request q)) ≤
      voprfReqPayloadBound F dd (I.request q) := by
    rcases I.channel q with ⟨⟩ | ⟨⟩ <;>
      first | exact Nat.le_add_right _ _ | exact Nat.le_add_left _ _
  rw [I.decodeQuery_request] at hdec
  have hz' := ha κ z hz
  have hB' : (I.request q).length ≤ c * (2 * κ + a * (κ + 1) ^ b + 3) ^ e :=
    hq.trans ((hc (κ, z)).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (by enc_len at hz' ⊢) e)))
  have hlen := hdec.trans ((hu (I.request q)).trans (Nat.mul_le_mul_left u
    (Nat.pow_le_pow_left (Nat.add_le_add_right hB' 1) v)))
  rcases q with _ | (_ | (_ | (⟨_, rq⟩ | rq))) <;> try trivial
  all_goals
    cases rq <;> simp only [VOPRFQueryElemBound, voprfExecPayloadLen, voprfROPayloadLen] at hlen ⊢
      <;> omega

private theorem negligible_sampled_of_exact {draw : Computational.Sampler} {C : Finset (Fin 2)}
    {q : ℕ → ℕ} (hq : PolynomiallyBounded q)
    (hcalls : ∀ κ, ∀ z ∈ (draw κ).eval.support, (absorbAdversary C A Z κ z).IsQueryBounded (q κ))
    (hmid : Negligible fun κ => Game.advantage
      (Computational.sampled (exec (voprfReal F gen out) A C Z) draw κ)
      (Computational.sampled
        (exec (fvoprf gen out).toProtocol (compSim (voprfSim F out) A) C Z) draw κ)) :
    Negligible fun κ => Game.advantage
      (Computational.sampled (exec (voprfRealSampled F gen out) A C Z) draw κ)
      (Computational.sampled
        (exec (fvoprf gen out).toProtocol (compSim (voprfSimSampled F out) A) C Z) draw κ) := by
  have hnegL : Negligible fun κ => (2 * q κ + 1 : ℝ≥0) / 2 ^ κ := by
    have hp : PolynomiallyBounded (fun κ => 2 * q κ + 1) := by fun_prop
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hp.negligible_div_two_pow
  have hnegR : Negligible fun κ => (4 * q κ : ℝ≥0) / 2 ^ κ := by
    have hp : PolynomiallyBounded (fun κ => 4 * q κ) := by fun_prop
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp.negligible_div_two_pow
  have hle : ∀ κ, Game.advantage
        (Computational.sampled (exec (voprfRealSampled F gen out) A C Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen out).toProtocol (compSim (voprfSimSampled F out) A) C Z) draw κ) ≤
      (2 * q κ + 1 : ℝ≥0) / 2 ^ κ +
        Game.advantage (Computational.sampled (exec (voprfReal F gen out) A C Z) draw κ)
          (Computational.sampled
            (exec (fvoprf gen out).toProtocol (compSim (voprfSim F out) A) C Z) draw κ) +
        (4 * q κ : ℝ≥0) / 2 ^ κ := fun κ => by
    have hL : Game.advantage
        (Computational.sampled (exec (voprfRealSampled F gen out) A C Z) draw κ)
        (Computational.sampled (exec (voprfReal F gen out) A C Z) draw κ) ≤
        (2 * q κ + 1 : ℝ≥0) / 2 ^ κ :=
      Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z hz =>
        closeTo_eval_exec_voprfRealSampled F gen out A C Z κ z (hcalls κ z hz)
    have hR : Game.advantage
        (Computational.sampled
          (exec (fvoprf gen out).toProtocol (compSim (voprfSim F out) A) C Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen out).toProtocol (compSim (voprfSimSampled F out) A) C Z) draw κ) ≤
        (4 * q κ : ℝ≥0) / 2 ^ κ :=
      Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z hz =>
        (closeTo_eval_exec_voprfSimSampled F gen out A C Z κ z (hcalls κ z hz)).symm
    game_trans [Computational.sampled (exec (voprfReal F gen out) A C Z) draw κ,
      Computational.sampled
        (exec (fvoprf gen out).toProtocol (compSim (voprfSim F out) A) C Z) draw κ]
      using [hL, le_rfl, hR]
  negligible using hle

/-- Sampled distinguishing closeness under request-cost bounds, without steadiness. Both-corrupt
`{0, 1}` is unconditional, `{0}` uses only negligible expected inverse group order for Fiat–Shamir
DLEQ soundness, `∅` uses `GapCDH`, and `{1}` uses `OneMoreGapDH`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem close_voprfSampled_of_gapCDH_of_oneMoreGapDH_of_cost
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary)
    (hA : A.IsPPT (voprfRealNetPort F dd) control)
    (ha : AdversaryRequestCostBounded (voprfRealNetPort F dd) control A)
    (C : Finset (Fin 2))
    (hInv : C = {0} →
      Negligible fun κ => (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)
    (hGap : C = ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (hOM : C = {1} → F.OneMoreGapDH (fun κ => (gen κ).eval))
    (hZ : Z.IsPPT (voprfPartyPort F dd) control)
    (hz : HasPolyRequestCost (voprfPartyPort F dd) control Z) :
    Computational.Close (exec (voprfRealSampled F gen out) A C Z)
      (exec (fvoprf gen out).toProtocol (compSim (voprfSimSampled F out) A) C Z) := by
  intro draw hdraw
  have hy := hasPolyRequestCost_absorbAdversary _ _ _ ha C Z hz
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost hy hdraw
  obtain ⟨L, hL, hle⟩ := sampled_elem_cap F dd hdraw hy
  have hcap := (hA.liftAdversary (party := voprfPartyPort F dd)).replyCapOn_of_cost C Z hz
  have hZ' := hZ.absorbAdversary_of_reachable hA C hcap
  rcases fin2_corruption_cases C with rfl | rfl | h0
  · exact negligible_sampled_of_exact F hq hcalls
      (negligible_sampled_advantage_voprf_empty_of_gapCDH F dd gen out (fun κ _ => L κ)
        A Z draw (hGap rfl) hgen hdraw hout (by realize_ppt) hZ'
        (fun κ d _ z hm => hle κ z hm d _))
  · exact negligible_sampled_advantage_voprfSampled_of_oneMoreGapDH F dd gen out
      (fun κ _ => L κ) A {1} Z draw (hOM rfl) hgen hdraw hout (by realize_ppt) hZ'
      (fun κ d _ z hm => hle κ z hm d _)
  · by_cases h1 : (1 : Fin 2) ∈ C
    · have hp : PolynomiallyBounded (fun κ => 6 * q κ + 1) := by fun_prop
      have hn : Negligible fun κ => (6 * q κ + 1 : ℝ≥0) / 2 ^ κ := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          hp.negligible_div_two_pow
      refine negligible_of_le hn fun κ => Game.closeTo_iff_advantage_le.mp
        (CloseTo.bind_right (draw κ).eval fun z hm => Game.closeTo_iff_advantage_le.mpr ?_)
      simpa only [advantage, ite_eq_left h0, ite_eq_left h1] using
        advantage_voprfSampled_all_corruptions F gen out A C Z κ z Nat.one_pos
          (fun d _ => (F.prime_order d).one_le) (hcalls κ z hm)
    · have hC0 : C = {0} := by
        ext i
        fin_cases i <;> simp [h0, h1]
      obtain ⟨Q', hQ'poly, hQ'⟩ := exists_poly_queryBound_voprfLowerWith F dd gen out
        (fun κ _ => L κ) A Z draw C hgen hdraw hout (by realize_ppt) hZ'
      have hinv := hInv hC0
      have hcs := fun κ => advantage_voprf_sampled_corruptServer_le F dd gen out
        (fun κ _ => L κ) A h0 Z draw κ (Q' κ) (fun d _ z hm => hle κ z hm d _)
        (fun d hd z hm => hQ' κ d z hd hm)
      exact negligible_sampled_of_exact F hq hcalls (by negligible using hcs)

/-! ### Profiled emulation -/

/-- Source profile for execution-capped VOPRF emulation: steady real adversaries with polynomial
per-activation request cost, and testers satisfying `scope` with polynomial total request cost in
`(κ, z)`. -/
@[expose] def voprfExecCutSource (control : WordPort Q R) (scope : Finset (Fin 2) → Prop) :
    Computational.Profile 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) Q R where
  network := voprfRealNetPort F dd
  adversary := SteadyAdversaryAdmissible (voprfRealNetPort F dd) control
  tester _ C Z := scope C ∧ HasPolyRequestCost (voprfPartyPort F dd) control Z

/-- The same composed simulator works for all admitted static corruption sets, testers, and
samplers, carrying each test into `Profile.execCut` (both reachable reply caps, not global response
bounds). Each non-trivial corruption set requires only its own premise: negligible expected inverse
group order for `{0}`, `GapCDH` for `∅`, and `OneMoreGapDH` for `{1}`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem voprfSampled_execCut_witness_of_gapCDH_of_oneMoreGapDH
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary) (control : WordPort Q R)
    (scope : Finset (Fin 2) → Prop)
    (hInv : scope {0} →
      Negligible fun κ => (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)
    (hGap : scope ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (hOM : scope {1} → F.OneMoreGapDH (fun κ => (gen κ).eval))
    (ha : SteadyAdversaryAdmissible (voprfRealNetPort F dd) control A) :
    Computational.Witness (voprfPartyPort F dd) control (voprfExecCutSource F dd control scope)
      (Computational.Profile.execCut (voprfPartyPort F dd) (voprfBackPort F dd) control
        (fvoprf gen out).toProtocol)
      (voprfRealSampled F gen out) (fvoprf gen out).toProtocol A
      (compSim (voprfSimSampled F out) A) := by
  obtain ⟨cert, _⟩ := ha.steady
  have hA : A.IsPPT (voprfRealNetPort F dd) control := ⟨cert⟩
  refine ⟨⟨ha.isPPT_compSim (isPPT_voprfSimSampled F dd hout), trivial⟩, ?_, ?_⟩
  · rintro C Z ⟨hZ, _, hz⟩
    exact ⟨hZ, execCap_voprfSimSampled F dd hgen hout hA ha.requestCostBounded C hz⟩
  · rintro C Z ⟨hZ, hc, hz⟩
    exact close_voprfSampled_of_gapCDH_of_oneMoreGapDH_of_cost F dd hgen hout hA
      ha.requestCostBounded C (fun h => hInv (h ▸ hc)) (fun h => hGap (h ▸ hc))
      (fun h => hOM (h ▸ hc)) hZ hz

/-- The fair-coin VOPRF protocol emulates `fvoprf` into `Profile.execCut` against steady adversaries
and request-cost-bounded testers under the exact per-corruption-set premises (`{0, 1}`
unconditional, `{0}` negligible expected inverse group order, `∅` `GapCDH`, `{1}` `OneMoreGapDH`).
-/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem voprfSampled_emulatesOn_execCut_of_gapCDH_of_oneMoreGapDH
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary) (control : WordPort Q R)
    (scope : Finset (Fin 2) → Prop)
    (hInv : scope {0} →
      Negligible fun κ => (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)
    (hGap : scope ∅ → F.GapCDH (fun κ => (gen κ).eval))
    (hOM : scope {1} → F.OneMoreGapDH (fun κ => (gen κ).eval)) :
    Computational.EmulatesOn (voprfPartyPort F dd) control (voprfExecCutSource F dd control scope)
      (Computational.Profile.execCut (voprfPartyPort F dd) (voprfBackPort F dd) control
        (fvoprf gen out).toProtocol)
      (voprfRealSampled F gen out) (fvoprf gen out).toProtocol :=
  fun A ha => ⟨compSim (voprfSimSampled F out) A,
    voprfSampled_execCut_witness_of_gapCDH_of_oneMoreGapDH F dd hgen hout control scope
      hInv hGap hOM ha.2⟩

/-- Execution-capped emulation of `fvoprf` by `voprfRealSampled` under `GapCDH` alone for any
static corruption policy excluding `{1}` (covering `∅`, `{0}`, and `{0, 1}`), deriving negligible
expected inverse group order for `{0}` from `GapCDH.cdh`. -/
theorem voprfSampled_emulatesOn_execCut_of_gapCDH
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary) (control : WordPort Q R)
    (scope : Finset (Fin 2) → Prop) (hscope : ¬ scope {1})
    (hGap : F.GapCDH (fun κ => (gen κ).eval)) :
    Computational.EmulatesOn (voprfPartyPort F dd) control (voprfExecCutSource F dd control scope)
      (Computational.Profile.execCut (voprfPartyPort F dd) (voprfBackPort F dd) control
        (fvoprf gen out).toProtocol)
      (voprfRealSampled F gen out) (fvoprf gen out).toProtocol :=
  voprfSampled_emulatesOn_execCut_of_gapCDH_of_oneMoreGapDH F dd hgen hout control scope
    (fun _ => hGap.cdh.negligible_expected_inv_order) (fun _ => hGap) (fun h => (hscope h).elim)

/-- Execution-capped emulation of `fvoprf` by `voprfRealSampled` under `OneMoreGapDH` for any
static corruption policy (including all four subsets `fun _ => True`), deriving both `GapCDH` and
negligible expected inverse group order from `OneMoreGapDH`. -/
theorem voprfSampled_emulatesOn_execCut_of_oneMoreGapDH
    (hgen : IsPPTOn encUnary F.encDesc gen)
    (hout : ComputableInPolyTime out encUnary encUnary) (control : WordPort Q R)
    (scope : Finset (Fin 2) → Prop)
    (hOM : F.OneMoreGapDH (fun κ => (gen κ).eval)) :
    Computational.EmulatesOn (voprfPartyPort F dd) control (voprfExecCutSource F dd control scope)
      (Computational.Profile.execCut (voprfPartyPort F dd) (voprfBackPort F dd) control
        (fvoprf gen out).toProtocol)
      (voprfRealSampled F gen out) (fvoprf gen out).toProtocol :=
  voprfSampled_emulatesOn_execCut_of_gapCDH_of_oneMoreGapDH F dd hgen hout control scope
    (fun _ => hOM.negligible_expected_inv_order) (fun _ => hOM.gapCDH) (fun _ => hOM)

end Main

/-! ### Inline boundary, non-vacuity, and separation witnesses -/

section BoundaryWitnesses

private noncomputable def zmod2Pair : DecodablePrimeOrderGroupFamily where
  Desc := Bool
  encDesc := encBool
  order _ := 2
  prime_order _ := Nat.prime_two
  Carrier _ := ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  generator _ := 1
  card_carrier _ := by simp
  generator_ne_zero _ := by decide
  encode _ x := [decide (x = 1)]
  encode_injective _ x y h := by
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)
  add p := [xor (p.2.1 == [true]) (p.2.2 == [true])]
  add_encode _ x y := by
    dsimp only
    fin_cases x <;> fin_cases y <;> decide
  smul p := [(p.2.1 % 2 == 1) && (p.2.2 == [true])]
  smul_encode _ n x := by
    dsimp only
    have hn : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod n 2).symm
    have hlt : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rw [hn]
    rcases hlt with h | h <;> rw [h] <;> fin_cases x <;> decide
  computableInPolyTime_order := .const 2
  computableInPolyTime_generator := .const [true]
  computableInPolyTime_add := by realize_ppt
  computableInPolyTime_smul := by
    have _ := @ComputableInPolyTime.binary_mod'
    realize_ppt
  decode _ w := if w == [false] then some 0 else if w == [true] then some 1 else none
  decode_encode _ x := by fin_cases x <;> decide
  encode_eq_of_decode_eq_some {_ _ _} h := by
    split_ifs at h with h0 h1
    · obtain rfl := Option.some.inj h
      exact beq_iff_eq.mp h0
    · obtain rfl := Option.some.inj h
      exact beq_iff_eq.mp h1
  computableInPolyTime_isElem :=
    (show ComputableInPolyTime (fun p : Bool × List Bool => (p.2 == [false]) || (p.2 == [true]))
        (encProd encBool encBits) encBool by realize_ppt).of_enc_eq fun ⟨_, w⟩ => by
      by_cases h0 : w = [false] <;> by_cases h1 : w = [true] <;> simp [h0, h1]

private noncomputable abbrev exParty := voprfPartyPort zmod2Pair Decoder.bool
private noncomputable abbrev exReal := voprfRealNetPort zmod2Pair Decoder.bool
private noncomputable abbrev exBack := voprfBackPort zmod2Pair Decoder.bool
private noncomputable abbrev exIdeal := voprfIdealNetPort zmod2Pair Decoder.bool
private abbrev exRQ := RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ zmod2Pair)
private abbrev exRR :=
  RoutedNetR (VOPRFOutput zmod2Pair.Desc (List Bool)) (VOPRFRealNetR zmod2Pair)
private noncomputable abbrev exSetup : ℕ → ProbComp zmod2Pair.Desc := fun _ => pure false
private abbrev exWidth : ℕ → ℕ := fun κ => κ + 2
private noncomputable abbrev exSim := voprfSimSampled zmod2Pair exWidth
private noncomputable abbrev exFunc := (fvoprf (Key := List Bool) exSetup exWidth).toProtocol
private noncomputable abbrev exSrc :=
  voprfExecCutSource zmod2Pair Decoder.bool exReal (fun C => C = {0, 1})
private noncomputable abbrev exTgt := Computational.Profile.execCut exParty exBack exReal exFunc

private theorem exSetup_ppt : IsPPTOn encUnary zmod2Pair.encDesc exSetup :=
  (ComputableInPolyTime.const false).isPPTOn

private theorem exWidth_pt : ComputableInPolyTime exWidth encUnary encUnary := by
  realize_ppt [exWidth]

private noncomputable def exProbe (κ : ℕ) (z : List Bool) : exRQ :=
  .inr (.inr (.inr (.hashGroup true (encUnary κ ++ z))))

private noncomputable def exTester :
    Environment 2 VOPRFInput (VOPRFOutput zmod2Pair.Desc (List Bool)) exRQ exRR :=
  fun κ z => do
    let r ← ProbOracleComp.query (.inr (exProbe κ z))
    return exReal.reply r == []

private theorem exProbe_pt {α : Type} {e : α ↪ List Bool} {k : α → ℕ} {z : α → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hz : ComputableInPolyTime z e encBits) :
    ComputableInPolyTime (fun a => exProbe (k a) (z a)) e exReal.query := by
  have _ : ComputableInPolyTime (fun a => VOPRFROQuery.hashGroup (F := zmod2Pair)
      true (encUnary (k a) ++ z a)) e (voprfROPort zmod2Pair Decoder.bool).query :=
    (show ComputableInPolyTime (fun a => Sum.inl (true, encUnary (k a) ++ z a)) e
        (encSum (encProd encBool encBits)
          (encSum (encProd encBits encBits) (encProd encBool encDLEQTranscript))) from
      (ComputableInPolyTime.sumInl _ _).comp
        ((ComputableInPolyTime.const true).prod (hk.encoding_comp.bitsAppend hz))).of_enc_eq
      fun _ => rfl
  realize_ppt [exProbe, exReal, voprfRealNetPort, WordPort.sum]

private theorem exTester_ppt : exTester.IsPPT exParty exReal := by
  let I := WordInterface.exec exParty exReal
  have h := I.isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun e => .inr (exProbe e.secParam e.aux)) (limit := EnvParam.replyBound)
    (.const (Sum.inr () : I.Channel))
    ((exProbe_pt (e := encEnvParam) (k := EnvParam.secParam) (z := EnvParam.aux)
      (by fun_prop) (by fun_prop)).encoding_comp) (by fun_prop)
  refine (h.map (f := fun w => w == []) (by fun_prop)).of_eq fun e => ?_
  simp only [exTester, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
    map_eq_pure_bind]
  rfl

private theorem exTester_cost : HasPolyRequestCost exParty exReal exTester := by
  have hh := exProbe_pt (ComputableInPolyTime.fst encUnary encBits)
    (ComputableInPolyTime.snd encUnary encBits)
  refine ⟨fun x => (exReal.query (exProbe x.1 x.2)).length + 1, ?_, fun κ z =>
    (OracleComp.IsCostBounded.query (cost := (WordInterface.exec exParty exReal).requestCost)
      (.inr (.inr (exProbe κ z)))).bind fun _ => .pure _ 0⟩
  have _ := ComputableInPolyTime.length_bits.comp hh.encoding_comp
  realize_ppt

-- Closed non-vacuity and scope-boundary witness: on a concrete two-descriptor group family with a
-- scaling foreign-group tester (`true ≠ false`), `voprfExecCutSource` admits `{0, 1}`
-- unconditionally (carrying into `Profile.execCut`) and rejects `∅`, `{0}`, and `{1}`.
private example :
    let A := dummyAdversary 2 exRQ exRR
    exSrc.Eligible exReal A ∧
      exTgt.Tests exParty exReal (compSim exSim A) {0, 1} exTester ∧
      ¬ exSrc.Tests exParty exReal A ∅ exTester ∧
      ¬ exSrc.Tests exParty exReal A {0} exTester ∧
      ¬ exSrc.Tests exParty exReal A {1} exTester := by
  have hw := voprfSampled_execCut_witness_of_gapCDH_of_oneMoreGapDH zmod2Pair Decoder.bool
    exSetup_ppt exWidth_pt exReal (fun C => C = {0, 1})
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (steadyAdversaryAdmissible_dummy 2 exReal)
  exact ⟨⟨Adversary.isPPT_dummyAdversary 2 exReal, steadyAdversaryAdmissible_dummy 2 exReal⟩,
    hw.carry _ _ ⟨exTester_ppt, rfl, exTester_cost⟩,
    fun h => absurd h.2.1 (by decide), fun h => absurd h.2.1 (by decide),
    fun h => absurd h.2.1 (by decide)⟩

private noncomputable def exDelay : Adversary 2 exRQ exRR exRQ exRR := fun _ _ => {
  State := exRR
  init := pure (.inl none)
  handle q s := (fun r => (s, r)) <$> queryNet q }

private theorem exDelay_ppt : exDelay.IsPPT exReal exReal := by
  let I := WordInterface.net exReal
  obtain ⟨B, hB, h⟩ := I.exists_polyBounded_reply_take (n := 2)
  have hp : IsOraclePPTOn (encProd (encProd (encPPTParam 2) exReal.reply) exReal.query)
      (encProd exReal.reply exReal.reply) fun p => ProbOracleComp.lowerWith I p.1.1.replyBound
        (((exDelay p.1.1.secParam p.1.1.corrupted).handle p.2).run p.1.2) := by
    simp only [exDelay, StateT.run]
    exact (exReal.isOraclePPTOn_netCall (limit := fun p => p.1.1.replyBound)
      (.snd (encProd (encPPTParam 2) exReal.reply) _) (by fun_prop)).map_with
      (f := fun p r => (p.1.2, r)) (by fun_prop)
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder exReal.replyDecoder
    init := (ComputableInPolyTime.const (exReal.reply (.inl none))).isPPTOn
    handle := (PPTCertificate.ofDecoder_branch exReal.replyDecoder exReal hp).congr
      fun _ _ _ _ => rfl
    normalize := WordCodec.computable_normalize_ofDecoder exReal.replyDecoder
    growth := fun p _ => B p
    growth_poly := hB.comp (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
    preserve := fun p req _ _ hres => ?_ }⟩
  dsimp only [wordHandle, exDelay, StateT.run] at hres
  rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hres
  obtain ⟨_, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  obtain ⟨w, hw, rfl⟩ := I.exists_word_of_mem_support_lowerWith_query p.replyBound _ hr
  have hb := h p (I.decodeQuery req.1 req.2) w
  rw [List.take_of_length_le hw] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem exDelay_cost : AdversaryRequestCostBounded exReal exReal exDelay :=
  ⟨fun _ w => (exReal.query (exReal.queryDecoder.decode w)).length + 1,
    (show ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      (exReal.query (exReal.queryDecoder.decode x.2)).length + 1)
      (encProd (encPPTParam 2) encBits) encUnary by realize_ppt).polyBounded,
    fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩

-- Non-steady separation: a one-activation delay adversary is rejected by `voprfExecCutSource`
-- (not steady), yet still satisfies `execCap_voprfSimSampled` and unconditional `{0, 1}` closeness.
private example (C : Finset (Fin 2)) :
    ¬ exSrc.Eligible exReal exDelay ∧
      Computational.ExecCap exParty exBack exReal exFunc (compSim exSim exDelay) C exTester ∧
      Computational.Close
        (exec (voprfRealSampled zmod2Pair exSetup exWidth) exDelay {0, 1} exTester)
        (exec exFunc (compSim exSim exDelay) {0, 1} exTester) := by
  refine ⟨?_, execCap_voprfSimSampled zmod2Pair Decoder.bool exSetup_ppt exWidth_pt
      exDelay_ppt exDelay_cost C exTester_cost,
    close_voprfSampled_of_gapCDH_of_oneMoreGapDH_of_cost zmod2Pair Decoder.bool exSetup_ppt
      exWidth_pt exDelay_ppt exDelay_cost {0, 1} (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) exTester_ppt exTester_cost⟩
  rintro ⟨_, ⟨cert, hsteady⟩, _⟩
  let I := WordInterface.net exReal
  let r (n : ℕ) : exRR := .inr (.inr (.inr (.digest n)))
  let q := exProbe 0 []
  let s₀ : exRR := .inl none
  have inj : Function.Injective (fun n => (cert.codec 0 ∅).enc (r n)) := fun _ _ h =>
    VOPRFROValue.digest.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj
      ((cert.codec 0 ∅).enc.injective h))))
  refine Set.infinite_of_injective_forall_mem inj (fun n => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length +
      cert.growth ⟨0, 0, ∅⟩ (exReal.query q)))
  let L := (exReal.reply (r n)).length
  have hmem : (exReal.reply s₀, (cert.codec 0 ∅).enc (r n)) ∈ OracleComp.support
      (wordHandle exDelay I I cert.codec ⟨0, L, ∅⟩ (I.channel q, I.request q)
        ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle_canonical exDelay I I cert.codec ⟨0, L, ∅⟩ q s₀]
    dsimp only [exDelay, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr
      ⟨r n, I.mem_support_lowerWith_query q (r n) L le_rfl, rfl⟩
  exact (cert.preserve ⟨0, L, ∅⟩ ((), exReal.query q) s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ L (exReal.query q)) _)

private theorem exists_cap_lt_two_pow {cap : EnvParam → ℕ}
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    ∃ κ, cap ⟨κ, 0, []⟩ < 2 ^ κ := by
  have he : ComputableInPolyTime (fun κ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    realize_ppt
  obtain ⟨a, b, hab⟩ := (hcap.comp he).polyBounded.exists_le
  obtain ⟨κ, hκ⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (a : ℝ) b (by norm_num : (1 : ℝ) < 2))
  have hlt : a * (κ + 1) ^ b < 2 ^ κ := by exact_mod_cast hκ κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ a * (κ + 1) ^ b := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hab κ
  exact ⟨κ, lt_of_le_of_lt hle hlt⟩

private noncomputable def exBigSim :
    ExecAdversary 2 VOPRFInput (VOPRFOutput zmod2Pair.Desc (List Bool))
      (VOPRFBackQ (List Bool)) (VOPRFBackR zmod2Pair.Desc (List Bool)) exRQ exRR := fun κ _ =>
  { State := Unit, init := pure (),
    handle := fun _ _ => do
      let _ ← queryNet (.inr (.registerKey (List.replicate (2 ^ κ) true)))
      return (.inl none, ()) }

private noncomputable def exBigY :
    Environment 2 VOPRFInput (VOPRFOutput zmod2Pair.Desc (List Bool)) exRQ exRR :=
  fun κ _ => do
    let _ ← ProbOracleComp.query (.inr (.inr (.inl (.registerPK (List.replicate (2 ^ κ) true)))))
    return true

private theorem exBigSim_absorb (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    absorbAdversary C exBigSim exBigY κ z =
      (ProbOracleComp.query (.inr (.inr (.registerKey (List.replicate (2 ^ κ) true)))) >>=
        fun _ => pure true) := by
  simp only [absorbAdversary, Machine.link, exBigY, exBigSim, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_pure, liftAdversary, Machine.liftRight, StateT.run,
    Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.liftRightProgram_pure,
    queryNet, ProbOracleComp.sample_pure, bind_assoc, pure_bind, map_eq_pure_bind]

-- VOPRF-specific `ProtocolCap` separation: unlike `foprf`, a 1-query simulator calling
-- `VOPRFBackQ.registerKey` with a `2 ^ κ`-bit key violates `ProtocolCap` on `fvoprf`, whereas
-- `voprfSimSampled` stays capped even when a 1-query tester sends `registerPK` of length `2 ^ κ`.
private example (C : Finset (Fin 2)) :
    (∀ κ z, (absorbAdversary C exBigSim exBigY κ z).IsQueryBounded 1) ∧
      ¬ Computational.ProtocolCap exParty exBack exFunc exBigSim C exBigY ∧
      Computational.ProtocolCap exParty exBack exFunc exSim C exBigY := by
  refine ⟨fun κ z => exBigSim_absorb C κ z ▸ (ProbOracleComp.IsQueryBounded.query _).bind
      fun _ => .pure _ 0, ?_, protocolCap_fvoprf_voprfSimSampled zmod2Pair Decoder.bool
      exSetup_ppt exWidth_pt C (B := fun _ => 1) (PolyBounded.const 1) fun _ _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0⟩
  rintro ⟨cap, hcap, reach⟩
  obtain ⟨κ, hlt⟩ := exists_cap_lt_two_pow hcap
  let s₀ : VOPRFState zmod2Pair.Desc (List Bool) :=
    { secParam := κ, param := false, serverCorrupt := decide ((0 : Fin 2) ∈ C),
      clientCorrupt := decide ((1 : Fin 2) ∈ C) }
  have hf := reach ⟨κ, 0, []⟩ Unit (fun _ => pure []) () s₀
    ((PMF.mem_support_pure_iff (α := VOPRFState zmod2Pair.Desc (List Bool)) s₀ s₀).mpr rfl)
  dsimp only at hf
  rw [exBigSim_absorb] at hf
  refine RepliesFitOn.casesOn (motive := fun prog s u _ =>
      prog = PFunctor.FreeM.liftBind
        (Sum.inr (.inr (.inr (.registerKey (List.replicate (2 ^ κ) true)))))
        (fun _ => pure true) → s = s₀ → u = () → False) hf
    (fun _ _ _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun fits _ hp hs hu => ?_) rfl rfl rfl
  cases hp
  rw [hs, hu] at fits
  let s₁ : VOPRFState zmod2Pair.Desc (List Bool) :=
    { s₀ with committedKey := some (List.replicate (2 ^ κ) true) }
  have hle := fits ((Sum.inr (VOPRFBackR.status s₁.toStatus), s₁), ()) (by
    rw [runWith_lowerWith_empty]
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨(Sum.inr (VOPRFBackR.status s₁.toStatus), s₁), (PMF.mem_support_pure_iff _ _).mpr rfl, rfl⟩)
  have hlen := length_voprfBackPort_status zmod2Pair Decoder.bool s₁.toStatus
  enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, WordPort.sum,
    exBack, VOPRFState.toStatus, s₁] at hle hlen

private noncomputable abbrev exBits : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private abbrev exBitsSpec :=
  execSpec 2 VOPRFInput (VOPRFOutput zmod2Pair.Desc (List Bool)) (List Bool) (List Bool)

private noncomputable def exEcho : Adversary 2 (List Bool) (List Bool) exRQ exRR := fun _ _ => {
  State := Unit, init := pure (), handle := fun w s => pure (w ++ w, s) }

private noncomputable def exAsk (w : List Bool) : ProbOracleComp exBitsSpec (List Bool) :=
  ProbOracleComp.query (spec := exBitsSpec) (.inr w)

private noncomputable def exFeedback :
    Environment 2 VOPRFInput (VOPRFOutput zmod2Pair.Desc (List Bool)) (List Bool) (List Bool) :=
  fun κ z => do
    let r ← OracleComp.iterate (κ + 1) exAsk (true :: z)
    return r == []

private theorem exFeedback_ppt : exFeedback.IsPPT exParty exBits := by
  let I := WordInterface.exec exParty exBits
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp I.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : I.Channel × List Bool => List Bool) (.inr (), w)
  have hs : IsOraclePPTOn (encProd encEnvParam encBits) encBits (fun z => step z.1 z.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : I.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop)
    (initial := fun e => true :: e.aux) (by realize_ppt) hs (growth := EnvParam.replyBound)
    (show ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary by fun_prop).polyBounded
    (fun _ _ _ h => by
      obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
      exact (List.length_take_le _ w).trans (Nat.le_add_left _ _))
  refine (hloop.map (f := fun r => r == []) (by fun_prop)).of_eq fun e => ?_
  have hit (n : ℕ) : ProbOracleComp.lowerWith I e.replyBound
      (OracleComp.iterate n exAsk (true :: e.aux)) =
      OracleComp.iterate n (step e) (true :: e.aux) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [OracleComp.iterate, ProbOracleComp.lowerWith_bind, ih]
      rfl
  rw [exFeedback, ProbOracleComp.lowerWith_bind, hit]
  simp only [ProbOracleComp.lowerWith_pure, map_eq_pure_bind]

private theorem exFeedback_limit (κ : ℕ) (C : Finset (Fin 2)) (L k : ℕ) (w : List Bool)
    (s : (liftAdversary (n := 2) (In := VOPRFInput) (Out := VOPRFOutput zmod2Pair.Desc (List Bool))
      ((compSim exSim exEcho) κ C)).State)
    (hf : RepliesFitOn (liftAdversary ((compSim exSim exEcho) κ C))
      (WordInterface.exec exParty exIdeal) (WordInterface.exec exParty exBits) 0 L
      (fun _ => (pure [] : StateT Unit PMF (List Bool)))
      (OracleComp.iterate (k + 1) exAsk w >>= fun r => pure (r == [])) s ()) :
    2 ^ k * w.length ≤ L := by
  have hstep {u : List Bool} {cont : List Bool → ProbOracleComp exBitsSpec Bool}
      (h : RepliesFitOn (liftAdversary ((compSim exSim exEcho) κ C))
        (WordInterface.exec exParty exIdeal) (WordInterface.exec exParty exBits) 0 L
        (fun _ => (pure [] : StateT Unit PMF (List Bool))) (exAsk u >>= cont) s ()) :
      (u ++ u).length ≤ L ∧ RepliesFitOn (liftAdversary ((compSim exSim exEcho) κ C))
        (WordInterface.exec exParty exIdeal) (WordInterface.exec exParty exBits) 0 L
        (fun _ => (pure [] : StateT Unit PMF (List Bool))) (cont (u ++ u)) s () := by
    clear hf
    generalize hp : (exAsk u >>= cont) = prog at h
    generalize hu : () = u₀ at h ⊢
    cases h with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      subst u₀
      have hm : ((u ++ u, s), ()) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT Unit PMF (List Bool)))
          (ProbOracleComp.lowerWith (WordInterface.exec exParty exIdeal) 0
            (((liftAdversary (n := 2) (In := VOPRFInput)
              (Out := VOPRFOutput zmod2Pair.Desc (List Bool))
              ((compSim exSim exEcho) κ C)).handle (.inr u)).run s)) ()).support :=
        (PMF.mem_support_pure_iff _ _).mpr rfl
      exact ⟨fits _ hm, next _ hm⟩
  induction k generalizing w with
  | zero =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hf
    exact (by simp : 2 ^ 0 * w.length ≤ (w ++ w).length).trans (hstep hf).1
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hf
    have hr := ih (w ++ w) (hstep hf).2
    rwa [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at hr

-- Echo-doubling separation: `exEcho` is an eligible steady adversary and `exFeedback` is a
-- strict-PPT tester, yet `exFeedback` fails both `HasPolyRequestCost` and `Profile.execCut`.
private example (C : Finset (Fin 2)) :
    (voprfExecCutSource zmod2Pair Decoder.bool exBits (fun _ => True)).Eligible exBits exEcho ∧
      exFeedback.IsPPT exParty exBits ∧ ¬ HasPolyRequestCost exParty exBits exFeedback ∧
      ¬ (Computational.Profile.execCut exParty exBack exBits exFunc).Tests exParty exBits
        (compSim exSim exEcho) C exFeedback := by
  have hsteady : SteadyAdversaryAdmissible exReal exBits exEcho := by
    refine SteadyAdversaryAdmissible.of_decoder Decoder.unit (s₀ := fun _ _ => ())
      (handle := fun _ _ w s => pure (w ++ w, s)) (.const _) ?_ 0 0
      (fun _ _ _ _ _ hy => by
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact Nat.le_add_right _ _) (fun _ _ _ _ => .pure _ _)
    simp only [StateT.run, ProbOracleComp.lowerWith_pure]
    realize_ppt
  obtain ⟨cert, _⟩ := hsteady.steady
  have hrej : ¬ Computational.AdversaryCap exParty exIdeal exBits
      (compSim exSim exEcho) C exFeedback := by
    rintro ⟨cap, hcap, reach⟩
    obtain ⟨κ, hlt⟩ := exists_cap_lt_two_pow hcap
    obtain ⟨s, hs⟩ := ((compSim exSim exEcho) κ C).init.eval.support_nonempty
    have h := exFeedback_limit κ C (cap ⟨κ, 0, []⟩) κ [true] s
      (reach ⟨κ, 0, []⟩ Unit (fun _ => pure []) () s hs)
    simp only [List.length_singleton, mul_one] at h
    omega
  exact ⟨⟨⟨cert⟩, hsteady⟩, exFeedback_ppt,
    fun hc => hrej (execCap_voprfSimSampled zmod2Pair Decoder.bool exSetup_ppt exWidth_pt
      ⟨cert⟩ hsteady.requestCostBounded C hc).1,
    fun h => hrej h.2.1⟩

end BoundaryWitnesses

end Cslib.Crypto.Protocols.UC.VOPRF

end
