/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableROExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate -- shake: keep (inline examples)
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Separations for the Observable Random Oracle under `Profile.execCut`

Two strict-PPT environments delimit the results of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCGlobalSetup/ObservableROExecCut.lean`. Both run
with the dummy adversary and an honest logged party.

* **Transcript doubling (`#10521`).** An environment that hashes once more than the number of
  transcript entries it has just read doubles the transcript in every round. It is strict PPT, since
  each round is efficient in the reply it receives, but it violates `Computational.ProtocolCap`.
  The exponential growth comes from the protocol itself, not from a self-echoing adversary. The same
  environment is admitted when no party is logged, so `Profile.execCut` separates the two logging
  policies `crossSessionLog` and `nonFuncLog` of `obsResource` on a single test.
* **Transcript replay.** An environment that compares the digest a party received with the newest
  transcript entry forces every simulator without access to the transcript to guess that digest.
  The least achievable error is exactly `1 - (card Val)⁻¹`, dyadic or not. Hiding a logged party is
  refuted for every digest type, including a single digest, and for every target profile.

## Model and scope

Original library infrastructure for `#10521`; no cited theorem is formalized. The model is that of
the imported file. The replay bound covers one environment at the corruption set `∅`; it is not an
upper bound on the error against all environments.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROLogDoublingEnv`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROReplayEnv`: the two environments.

## Main results

* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROLogDoublingEnv_isPPT`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.not_protocolCap_obsROLogDoubling`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsRO_logDoubling_execCut_separation`: a strict-PPT test
  with unbounded protocol replies, rejected or admitted depending on the logging policy.
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROReplayEnv_isPPT`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROReplayEnv_hasPolyRequestCost`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.isLeast_advantage_obsROReplay`: the replay environment and
  its exact least error over all simulators.
* `Cslib.Crypto.Protocols.UC.ObservableRO.exists_budget_not_concreteEmulates_obsRO_unlogged`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.not_emulatesOn_obsRO_unlogged`: concrete and asymptotic
  refutations of emulating a functionality that hides a logged party.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ObservableRO

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Transcript-doubling separation (`#10521`) -/

section LogDoubling

variable {n : ℕ} {X Val : Type}

/-- Environment that, for `κ + 1` rounds, reads the transcript through the adversary port and then
hashes `x₀` as party `p₀` once more than the number of transcript entries it has just seen. Every
round is efficient in the reply it receives, yet a logged transcript roughly doubles per round. -/
@[expose] def obsROLogDoublingEnv (p₀ : Fin n) (x₀ : X) :
    Environment n X Val (RoutedNetQ n X Unit) (RoutedNetR Val (List (X × Val))) := fun κ _ =>
  (fun _ => true) <$> OracleComp.iterate (κ + 1) (fun _ : Unit => do
    let r ← queryAdv (n := n) (In := X) (Out := Val) (.inr ())
    OracleComp.iterate (r.elim (fun _ => 0) List.length + 1)
      (fun _ : Unit => (fun _ => ()) <$> queryParty p₀ x₀) ()) ()

section EnvPPT

variable [NeZero n] {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}

/-- `obsROLogDoublingEnv` is uniform strict oracle PPT on the transcript ports, for arbitrary
domains and ranges. -/
theorem obsROLogDoublingEnv_isPPT (decX : Decoder encX) (decVal : Decoder encVal) (p₀ : Fin n)
    (x₀ : X) :
    (obsROLogDoublingEnv (Val := Val) p₀ x₀).IsPPT (obsROPartyPort n decX decVal)
      (WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)) := by
  let net := WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)
  let iE := WordInterface.exec (obsROPartyPort n decX decVal) net
  let hash : ProbOracleComp (execSpec n X Val (RoutedNetQ n X Unit)
    (RoutedNetR Val (List (X × Val)))) Unit := (fun _ => ()) <$> queryParty p₀ x₀
  let count : List Bool → ℕ := fun w =>
    (net.replyDecoder.decode w).elim (fun _ => 0) List.length + 1
  have hloop : ∀ {α : Type} {enc : α ↪ List Bool} {lim cnt : α → ℕ}
      {step : α → ProbOracleComp (execSpec n X Val (RoutedNetQ n X Unit)
        (RoutedNetR Val (List (X × Val)))) Unit},
      ComputableInPolyTime cnt enc encUnary →
      IsOraclePPTOn (Operation := iE.Channel) enc encUnit
        (fun a => ProbOracleComp.lowerWith iE (lim a) (step a)) →
      IsOraclePPTOn (Operation := iE.Channel) enc encUnit (fun a =>
        ProbOracleComp.lowerWith iE (lim a) (OracleComp.iterate (cnt a) (fun _ => step a) ())) :=
    fun {α enc lim cnt step} hcnt hstep => by
      have hiter : ∀ (a : α) (k : ℕ),
          ProbOracleComp.lowerWith iE (lim a) (OracleComp.iterate k (fun _ => step a) ()) =
            OracleComp.iterate k (fun _ => ProbOracleComp.lowerWith iE (lim a) (step a)) () :=
        fun a k => by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [OracleComp.iterate_succ, ProbOracleComp.lowerWith_bind, ih,
              OracleComp.iterate_succ]
      simp only [hiter]
      exact (IsOraclePPTOn.iterateWith_spec (initial := fun _ => ()) (count := cnt)
        (step := fun a _ => ProbOracleComp.lowerWith iE (lim a) (step a)) hcnt (.const ())
        (hstep.preprocess (.fst _ _)) (fun _ _ _ => True) (fun _ => trivial)
        (fun _ _ _ _ _ _ _ => trivial) (size := fun _ => 0) (.const 0)
        (fun _ _ _ _ _ => le_rfl)).1
  have hhash : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encUnit
      (fun p => ProbOracleComp.lowerWith iE p.1.replyBound hash) :=
    (iE.isOraclePPTOn_lowerWith_queryIgnore (q := fun _ => .inl (p₀, x₀))
      (k := fun _ => pure ()) (.const _) (.const _) (by realize_ppt)
      (iE.isOraclePPTOn_lowerWith_pure (.const ()))).congr fun _ _ _ _ => rfl
  have hcount : ComputableInPolyTime count encBits encUnary :=
    (by realize_ppt : ComputableInPolyTime (fun r : Option Val ⊕ List (X × Val) =>
      r.elim (fun _ => 0) List.length + 1) (encSum (encSilentOption encVal)
        (encList (encProd encX encVal))) encUnary).comp net.replyDecoder.computableInPolyTime
  have hround : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encUnit (fun e =>
      ProbOracleComp.lowerWith iE e.replyBound
        (queryAdv (n := n) (In := X) (Out := Val) (.inr ()) >>= fun r =>
          OracleComp.iterate (r.elim (fun _ => 0) List.length + 1) (fun _ => hash) ())) :=
    (iE.isOraclePPTOn_lowerWith_queryBind (q := fun _ : EnvParam => .inr (.inr ()))
      (k := fun _ w => OracleComp.iterate (count w) (fun _ => hash) ()) (.const _) (.const _)
      (by realize_ppt) (hloop (lim := fun p => p.1.replyBound) (step := fun _ => hash)
        (hcount.comp (.snd _ _)) hhash)).congr fun _ _ _ _ => by
      refine congrArg (fun k => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _
        (ProbOracleComp.query _ >>= k)) _) (funext fun r => ?_)
      change OracleComp.iterate ((net.replyDecoder.decode (net.reply r)).elim _ _ + 1) _ _ = _
      rw [net.replyDecoder.decode_enc]
  refine ((hloop (cnt := fun e : EnvParam => e.secParam + 1) (by realize_ppt) hround).map
    (.const true)).congr fun _ _ _ _ => ?_
  rw [obsROLogDoublingEnv, ProbOracleComp.lowerWith_map]

end EnvPPT

variable [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- Inversion of `RepliesFitOn` at a query of the routed transcript functionality. -/
private theorem fits_of_query_bind {logged : Fin n → Bool} {κ : ℕ} {C : Finset (Fin n)}
    {iE : WordInterface (execSpec n X Val (RoutedNetQ n X Unit)
      (RoutedNetR Val (List (X × Val))))} {b L : ℕ} {α State : Type}
    {o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)} {sO : State}
    {q : (Fin n × X) ⊕ RoutedNetQ n X Unit} {k : _ → ProbOracleComp _ α}
    {s : (corruptRouter C ((obsROTranscriptFunc n X Val logged).toProtocol κ C)).State}
    (h : RepliesFitOn (corruptRouter C ((obsROTranscriptFunc n X Val logged).toProtocol κ C))
      WordInterface.empty iE b L o (ProbOracleComp.query q >>= k) s sO)
    {y : _ × (corruptRouter C ((obsROTranscriptFunc n X Val logged).toProtocol κ C)).State}
    (hy : y ∈ (Machine.closeEval (((corruptRouter C ((obsROTranscriptFunc n X Val logged).toProtocol
      κ C)).handle q).run s)).support) :
    (iE.reply q y.1).length ≤ L ∧ RepliesFitOn (corruptRouter C ((obsROTranscriptFunc n X Val
      logged).toProtocol κ C)) WordInterface.empty iE b L o (k y.1) y.2 sO := by
  have hmem : (y, sO) ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((obsROTranscriptFunc n X Val logged).toProtocol κ C)).handle q).run s))
        sO).support :=
    runWith_lowerWith_empty b o _ sO ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
  cases h with
  | query fits next => exact ⟨fits _ hmem, next _ hmem⟩

private theorem exists_repliesFitOn_after_hashes {logged : Fin n → Bool} {p₀ : Fin n}
    (hlog : logged p₀ = true) {κ : ℕ} {C : Finset (Fin n)} (hp₀ : p₀ ∉ C) (x₀ : X)
    {iE : WordInterface (execSpec n X Val (RoutedNetQ n X Unit)
      (RoutedNetR Val (List (X × Val))))} {b L : ℕ} {State : Type}
    {o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)} {sO : State}
    {k : Unit → ProbOracleComp (execSpec n X Val (RoutedNetQ n X Unit)
      (RoutedNetR Val (List (X × Val)))) Bool} (m : ℕ)
    (s : ObsROTranscriptState X Val)
    (h : RepliesFitOn (corruptRouter C ((obsROTranscriptFunc n X Val logged).toProtocol κ C))
      WordInterface.empty iE b L o
      (OracleComp.iterate m (fun _ : Unit => (fun _ => ()) <$> queryParty p₀ x₀) () >>= k) s sO) :
    ∃ s' : ObsROTranscriptState X Val,
      s'.transcript.length = s.transcript.length + m ∧
      RepliesFitOn (corruptRouter C ((obsROTranscriptFunc n X Val logged).toProtocol κ C))
        WordInterface.empty iE b L o (k ()) s' sO := by
  induction m generalizing s with
  | zero => exact ⟨s, rfl, h⟩
  | succ m ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_map_left] at h
    obtain ⟨y, hy⟩ := (Machine.closeEval (((corruptRouter C
      ((obsROTranscriptFunc n X Val logged).toProtocol κ C)).handle
        (.inl (p₀, x₀))).run s)).support_nonempty
    have hnext := (fits_of_query_bind h hy).2
    rw [corruptRouter_handle_inl_of_notMem _ _ hp₀] at hy
    obtain ⟨v, -, hv⟩ := mem_support_obsROTranscriptFunc_onInput
      ((Machine.closeEval_sample _).symm ▸ hy)
    obtain ⟨s', hs', hfit⟩ := ih y.2 hnext
    refine ⟨s', hs'.trans ?_, hfit⟩
    rw [hv, hlog]
    simp only [↓reduceIte, List.length_cons]
    omega

private theorem mem_support_transcript_read {logged : Fin n → Bool} {κ : ℕ} {C : Finset (Fin n)}
    (s : ObsROTranscriptState X Val) :
    (.inr s.transcript, s) ∈ (Machine.closeEval (((corruptRouter C ((obsROTranscriptFunc n X Val
      logged).toProtocol κ C)).handle (.inr (.inr ()))).run s)).support := by
  rw [corruptRouter_handle_inr_inr]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

variable [NeZero n] {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}

private theorem succ_length_mul_two_pow_le_of_fits (decX : Decoder encX) (decVal : Decoder encVal)
    {logged : Fin n → Bool} {p₀ : Fin n} (hlog : logged p₀ = true) {κ : ℕ} {C : Finset (Fin n)}
    (hp₀ : p₀ ∉ C) (x₀ : X) {b L : ℕ} {State : Type}
    {o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)} {sO : State}
    (k : ℕ) (s : ObsROTranscriptState X Val)
    (h : RepliesFitOn (corruptRouter C ((obsROTranscriptFunc n X Val logged).toProtocol κ C))
      WordInterface.empty (WordInterface.exec (obsROPartyPort n decX decVal)
        (WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal))) b L o
      (obsROLogDoublingEnv (Val := Val) p₀ x₀ k []) s sO) :
    (s.transcript.length + 1) * 2 ^ k ≤ L + 1 := by
  rw [obsROLogDoublingEnv, map_eq_bind_pure_comp] at h
  induction k generalizing s with
  | zero =>
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_assoc] at h
    have hfit : (encList (encProd encX encVal) s.transcript).length + 1 ≤ L :=
      (fits_of_query_bind h (mem_support_transcript_read s)).1
    rw [Encoding.length_encList] at hfit
    omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_assoc] at h
    obtain ⟨s', hs', h'⟩ := exists_repliesFitOn_after_hashes hlog hp₀ x₀ (s.transcript.length + 1) s
      (fits_of_query_bind h (mem_support_transcript_read s)).2
    have := ih s' h'
    rw [hs'] at this
    calc (s.transcript.length + 1) * 2 ^ (k + 1) =
          (s.transcript.length + (s.transcript.length + 1) + 1) * 2 ^ k := by ring
      _ ≤ L + 1 := this

/-- Transcript doubling (`#10521`): when an honest party `p₀` is logged, the strict-PPT environment
`obsROLogDoublingEnv p₀ x₀` with the (strict-PPT, request-cost-bounded) dummy adversary violates
`Computational.ProtocolCap` of the transcript protocol. Hence the request-cost hypothesis on the
environment in `execCap_obsROTranscriptProto_of_cost` cannot be weakened to strict PPT. -/
theorem not_protocolCap_obsROLogDoubling (decX : Decoder encX) (decVal : Decoder encVal)
    {shouldLog : Caller (Position Unit n) → Unit → Bool} {p₀ : Fin n}
    (hlog : shouldLog (.component ⟨(), some p₀⟩) () = true) {C : Finset (Fin n)} (hp₀ : p₀ ∉ C)
    (x₀ : X) :
    ¬ Computational.ProtocolCap (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)
      (obsROTranscriptProto n X Val shouldLog) (dummyAdversary n _ _) C
      (obsROLogDoublingEnv p₀ x₀) := by
  rw [protocolCap_obsROTranscriptProto_iff]
  rintro ⟨cap, hcap, hfit⟩
  obtain ⟨c, d, hbound⟩ := hcap.polyBounded.exists_le
  have hpow : ∀ κ : ℕ, 2 ^ κ ≤ c * (2 * κ + 12) ^ d + 1 := fun κ => by
    have hf := hfit ⟨κ, 0, []⟩ Unit (fun q => q.1.elim) () ⟨ProgrammableRO.empty, []⟩
      ((PMF.mem_support_pure_iff _ _).mpr rfl)
    rw [absorbAdversary_dummy] at hf
    have hle := succ_length_mul_two_pow_le_of_fits decX decVal
      (logged := fun i => shouldLog (.component ⟨(), some i⟩) ()) hlog hp₀ x₀ κ _ hf
    have henc : (encEnvParam ⟨κ, 0, []⟩).length + 1 ≤ 2 * κ + 12 := by enc_len [encEnvParam_apply]
    have hc := (hbound ⟨κ, 0, []⟩).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left henc d))
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul] at hle
    omega
  obtain ⟨t, ht⟩ := (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow
    ((c * 12 ^ d + 1 : ℕ) : ℝ) d (by norm_num : (1 : ℝ) < 2)).exists
  have ht' : (c * 12 ^ d + 1) * (t + 1) ^ d < 2 ^ t := by exact_mod_cast ht
  refine absurd (hpow t) (not_le.mpr (lt_of_le_of_lt ?_ ht'))
  calc c * (2 * t + 12) ^ d + 1 ≤ c * (12 * (t + 1)) ^ d + (t + 1) ^ d :=
        Nat.add_le_add (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
          (Nat.one_le_pow _ _ (Nat.succ_pos t))
    _ = (c * 12 ^ d + 1) * (t + 1) ^ d := by
      rw [Nat.mul_pow]
      ring

/-- `Profile.execCut` separates the two canonical logging policies on one strict-PPT test: with the
dummy adversary and any honest party `p₀`, `obsROLogDoublingEnv p₀ x₀` is admitted under
`crossSessionLog` (which never logs same-session parties) and rejected under `nonFuncLog`. -/
theorem obsRO_logDoubling_execCut_separation (decX : Decoder encX) (decVal : Decoder encVal)
    {p₀ : Fin n} {C : Finset (Fin n)} (hp₀ : p₀ ∉ C) (x₀ : X) :
    let net := WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)
    (obsROExecCutSource decX decVal crossSessionLog net).Tests (obsROPartyPort n decX decVal) net
        (dummyAdversary n _ _) C (obsROLogDoublingEnv p₀ x₀) ∧
      ¬ (obsROExecCutSource decX decVal nonFuncLog net).Tests (obsROPartyPort n decX decVal) net
        (dummyAdversary n _ _) C (obsROLogDoublingEnv p₀ x₀) :=
  ⟨⟨obsROLogDoublingEnv_isPPT decX decVal p₀ x₀, Computational.adversaryCap_dummy _ _ C _,
    protocolCap_obsROTranscriptProto_of_unlogged decX decVal
      (fun _ => crossSessionLog_component_same _ _) _ C _⟩,
    fun h => not_protocolCap_obsROLogDoubling decX decVal
      (nonFuncLog_component_some _ _ _) hp₀ x₀ h.2.2⟩

end LogDoubling

/-! ### Transcript-replay separation with exact error `1 - (card Val)⁻¹` -/

section Replay

variable {n : ℕ} {X Val : Type}

/-- Digest of the newest transcript entry in an adversary-port reply, if there is one. -/
private def newestDigest (r : RoutedNetR Val (List (X × Val))) : Option Val :=
  r.elim (fun _ => none) fun log => log.head?.map Prod.snd

/-- Environment that hashes `x₀` as party `p₀` and accepts when the newest transcript entry shown by
the adversary carries the digest that `p₀` received. -/
@[expose] def obsROReplayEnv [DecidableEq Val] (p₀ : Fin n) (x₀ : X) :
    Environment n X Val (RoutedNetQ n X Unit) (RoutedNetR Val (List (X × Val))) := fun _ _ => do
  let v ← queryParty p₀ x₀
  let r ← queryAdv (.inr ())
  return decide (r.elim (fun _ => none) (fun log => log.head?.map Prod.snd) = v)

/-- Law of the reply of `S` to a transcript request when every network query `q` of `S` is answered
by `ans q`. -/
private noncomputable def replyLaw
    (S : ExecAdversary n X Val Unit (List (X × Val)) (RoutedNetQ n X Unit)
      (RoutedNetR Val (List (X × Val)))) (κ : ℕ) (C : Finset (Fin n))
    (ans : RoutedNetQ n X Unit → RoutedNetR Val (List (X × Val))) :
    PMF (RoutedNetR Val (List (X × Val))) :=
  (S κ C).init.eval.bind fun sA => (Machine.closeEval (ProbOracleComp.simulate
    (fun q => pure (ans q)) (((S κ C).handle (.inr ())).run sA))).map Prod.fst

private theorem replyLaw_dummy (κ : ℕ) (C : Finset (Fin n))
    (ans : RoutedNetQ n X Unit → RoutedNetR Val (List (X × Val))) :
    replyLaw (dummyAdversary n _ _) κ C ans = PMF.pure (ans (.inr ())) := by
  uc_norm [replyLaw, dummyAdversary, Machine.id, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]

section Law

variable {M : Machine OracleSpec.empty (protocolSpec n X Val (RoutedNetQ n X Unit)
    (RoutedNetR Val (List (X × Val))))}
  {S : ExecAdversary n X Val Unit (List (X × Val)) (RoutedNetQ n X Unit)
    (RoutedNetR Val (List (X × Val)))} {κ : ℕ} {C : Finset (Fin n)}

private theorem closeEval_runFrom_read {st : M.State}
    {ans : RoutedNetQ n X Unit → RoutedNetR Val (List (X × Val))}
    (hroute : ∀ q, (M.handle (.inr q)).run st = pure (ans q, st))
    (sA : (liftAdversary (n := n) (In := X) (Out := Val) (S κ C)).State) :
    Machine.closeEval (M.runFrom (((liftAdversary (n := n) (In := X) (Out := Val)
      (S κ C)).handle (.inr (.inr ()))).run sA) st) =
        (Machine.closeEval (ProbOracleComp.simulate (fun q => pure (ans q))
          (((S κ C).handle (.inr ())).run sA))).map fun y => (y, st) :=
  (congrArg (fun p => Machine.closeEval (M.runFrom p st))
    (Machine.liftRightProgram_eq_simulate (partySpec n X Val) _)).trans
      ((congrArg Machine.closeEval (Machine.runFrom_simulate_of_forward M st _ _
        (fun q => by rw [Machine.runFrom_query, hroute, map_pure]) _)).trans
          (Machine.closeEval_map _ _))

private theorem eval_run_absorb_replay [Fintype Val] [Nonempty Val] [DecidableEq Val]
    {s₀ : M.State} {st : Val → M.State} {p₀ : Fin n} {x₀ : X}
    {ans : Val → RoutedNetQ n X Unit → RoutedNetR Val (List (X × Val))}
    (hinit : M.init.eval = PMF.pure s₀)
    (hin : Machine.closeEval ((M.handle (.inl (p₀, x₀))).run s₀) =
      (PMF.uniformOfFintype Val).map fun v => (some v, st v))
    (hroute : ∀ q v, (M.handle (.inr q)).run (st v) = pure (ans v q, st v)) (z : List Bool) :
    (M.run (absorbAdversary C S (obsROReplayEnv p₀ x₀) κ z)).eval =
      (PMF.uniformOfFintype Val).bind fun v =>
        (replyLaw S κ C (ans v)).map fun r => decide (newestDigest r = some v) := by
  have hrun := fun v => closeEval_runFrom_read (S := S) (κ := κ) (C := C) (hroute · v)
  have hinl : ∀ sA, ((liftAdversary (n := n) (In := X) (Out := Val) (S κ C)).handle
      (.inl (p₀, x₀))).run sA = (fun a => (a, sA)) <$> ProbOracleComp.query (Sum.inl (p₀, x₀)) :=
    fun sA => liftAdversary_handle_inl (S κ C) (p₀, x₀) sA
  rw [Machine.eval_run_of_init_pure M _ hinit]
  uc_norm [absorbAdversary, Machine.link, obsROReplayEnv, hinl, hin, hrun, replyLaw]
  exact PMF.bind_comm _ _ _

/-- Environment that reads the transcript before any party has been called and accepts when it is
empty. -/
private def idleEnv :
    Environment n X Val (RoutedNetQ n X Unit) (RoutedNetR Val (List (X × Val))) := fun _ _ => do
  let r ← queryAdv (.inr ())
  return (newestDigest r).isNone

private theorem eval_run_absorb_idle {s₀ : M.State}
    {ans : RoutedNetQ n X Unit → RoutedNetR Val (List (X × Val))}
    (hinit : M.init.eval = PMF.pure s₀)
    (hroute : ∀ q, (M.handle (.inr q)).run s₀ = pure (ans q, s₀)) (z : List Bool) :
    (M.run (absorbAdversary C S idleEnv κ z)).eval =
      (replyLaw S κ C ans).map fun r => (newestDigest r).isNone := by
  have hrun := closeEval_runFrom_read (S := S) (κ := κ) (C := C) hroute
  rw [Machine.eval_run_of_init_pure M _ hinit]
  uc_norm [absorbAdversary, Machine.link, idleEnv, hrun, replyLaw]

end Law

section Exec

variable [DecidableEq X] [Fintype Val] [Nonempty Val]

private theorem transcriptFunc_route (logged : Fin n → Bool) (κ : ℕ)
    (s : ObsROTranscriptState X Val) (q : RoutedNetQ n X Unit) :
    ((corruptRouter ∅ ((obsROTranscriptFunc n X Val logged).toProtocol κ ∅)).handle
      (.inr q)).run s = pure (q.elim (fun _ => .inl none) fun _ => .inr s.transcript, s) := by
  rcases q with ⟨i, x⟩ | ⟨⟩
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]
    rfl
  · rw [corruptRouter_handle_inr_inr]
    rfl

private theorem eval_exec_replay [DecidableEq Val] (logged : Fin n → Bool) (p₀ : Fin n) (x₀ : X)
    (S : ExecAdversary n X Val Unit (List (X × Val)) (RoutedNetQ n X Unit)
      (RoutedNetR Val (List (X × Val)))) (κ : ℕ) (z : List Bool) :
    (exec (obsROTranscriptFunc n X Val logged).toProtocol S ∅ (obsROReplayEnv p₀ x₀) κ z).eval =
      (PMF.uniformOfFintype Val).bind fun v =>
        (replyLaw S κ ∅ (Sum.elim (fun _ => .inl none) fun _ =>
          .inr (if logged p₀ then [(x₀, v)] else []))).map fun r =>
            decide (newestDigest r = some v) := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  refine eval_run_absorb_replay
    (M := corruptRouter ∅ ((obsROTranscriptFunc n X Val logged).toProtocol κ ∅))
    (s₀ := (⟨ProgrammableRO.empty, []⟩ : ObsROTranscriptState X Val))
    (st := fun v => (⟨ProgrammableRO.commit () [⟨x₀, v⟩] ProgrammableRO.empty,
      if logged p₀ then [(x₀, v)] else []⟩ : ObsROTranscriptState X Val)) rfl ?_
    (fun q v => transcriptFunc_route logged κ _ q) z
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty p₀)]
  exact (Machine.closeEval_sample _).trans (eval_obsROTranscriptFunc_onInput_empty logged p₀ x₀)

private theorem eval_exec_replay_logged [DecidableEq Val] {logged : Fin n → Bool} {p₀ : Fin n}
    (hlog : logged p₀ = true) (x₀ : X) (κ : ℕ) (z : List Bool) :
    (exec (obsROTranscriptFunc n X Val logged).toProtocol (dummyAdversary n _ _) ∅
      (obsROReplayEnv p₀ x₀) κ z).eval = PMF.pure true := by
  rw [eval_exec_replay, hlog]
  simp [replyLaw_dummy, newestDigest, PMF.pure_map]

private theorem eval_exec_replay_unlogged [DecidableEq Val] {logged : Fin n → Bool} {p₀ : Fin n}
    (hlog : logged p₀ = false) (x₀ : X)
    (S : ExecAdversary n X Val Unit (List (X × Val)) (RoutedNetQ n X Unit)
      (RoutedNetR Val (List (X × Val)))) (κ : ℕ) (z : List Bool) :
    (exec (obsROTranscriptFunc n X Val logged).toProtocol S ∅ (obsROReplayEnv p₀ x₀) κ z).eval =
      (replyLaw S κ ∅ (Sum.elim (fun _ => .inl none) fun _ => .inr [])).bind fun r =>
        (PMF.uniformOfFintype Val).map fun v => decide (newestDigest r = some v) := by
  rw [eval_exec_replay, hlog]
  simp only [Bool.false_eq_true, ↓reduceIte, ← PMF.bind_pure_comp]
  exact PMF.bind_comm _ _ _

private theorem eval_exec_idle (logged : Fin n → Bool)
    (S : ExecAdversary n X Val Unit (List (X × Val)) (RoutedNetQ n X Unit)
      (RoutedNetR Val (List (X × Val)))) (κ : ℕ) (z : List Bool) :
    (exec (obsROTranscriptFunc n X Val logged).toProtocol S ∅ idleEnv κ z).eval =
      (replyLaw S κ ∅ (Sum.elim (fun _ => .inl none) fun _ => .inr [])).map fun r =>
        (newestDigest r).isNone := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  exact eval_run_absorb_idle
    (M := corruptRouter ∅ ((obsROTranscriptFunc n X Val logged).toProtocol κ ∅))
    (s₀ := (⟨ProgrammableRO.empty, []⟩ : ObsROTranscriptState X Val)) rfl
    (transcriptFunc_route logged κ _) z

end Exec

/-- A reply whose newest digest matches a fresh uniform digest is not empty. -/
private theorem replay_succ_le_idle_fail [Fintype Val] [Nonempty Val] [DecidableEq Val]
    (law : PMF (RoutedNetR Val (List (X × Val)))) :
    Game.succProbability (law.bind fun r =>
        (PMF.uniformOfFintype Val).map fun v => decide (newestDigest r = some v)) ≤
      Game.failProbability (law.map fun r => (newestDigest r).isNone) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← PMF.bind_pure_comp, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun r => mul_le_mul_right ?_ _
  cases h : newestDigest r with
  | none => simp [h]
  | some w => exact (PMF.coe_le_one _ _).trans_eq (by simp [h])

section Advantage

variable [DecidableEq X] [Fintype Val] [Nonempty Val] [DecidableEq Val]

/-- Exact replay error: when `p₀` is logged by `logged` and not by `logged'`, every simulator loses
at least `1 - (card Val)⁻¹` against `obsROReplayEnv p₀ x₀`, and some simulator loses exactly that
much. The error is non-dyadic whenever `card Val` is, for example `2 / 3` for three digests. -/
theorem isLeast_advantage_obsROReplay {logged logged' : Fin n → Bool} {p₀ : Fin n}
    (hlog : logged p₀ = true) (hlog' : logged' p₀ = false) (x₀ : X) (κ : ℕ) (z : List Bool) :
    IsLeast (Set.range fun S => advantage (obsROTranscriptFunc n X Val logged).toProtocol
      (obsROTranscriptFunc n X Val logged').toProtocol (dummyAdversary n _ _) S ∅
        (obsROReplayEnv p₀ x₀) κ z) (1 - (Fintype.card Val : ℝ≥0)⁻¹) := by
  have hinv : ((Fintype.card Val : ℝ≥0∞)⁻¹).toNNReal = (Fintype.card Val : ℝ≥0)⁻¹ := by
    rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have hguess : ∀ w : Val, ((PMF.uniformOfFintype Val).map fun v => decide (w = v)) true =
      (Fintype.card Val : ℝ≥0∞)⁻¹ := fun w => by
    simp only [@eq_comm _ w]
    rw [Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply]
  refine ⟨⟨fun _ _ => ⟨PUnit, pure PUnit.unit, fun _ _ =>
    pure (.inr [(x₀, Classical.arbitrary Val)], PUnit.unit)⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [advantage, eval_exec_replay_logged hlog, Game.advantage_pure_true_left,
      Game.failProbability_eq, Game.succProbability, eval_exec_replay_unlogged hlog', replyLaw]
    simp only [StateT.run, ProbOracleComp.simulate_pure, Machine.closeEval_pure, PMF.bind_const,
      PMF.pure_map, PMF.pure_bind, newestDigest, Sum.elim_inr, List.head?_cons, Option.map_some,
      Option.some.injEq, hguess, hinv]
  · rintro _ ⟨S, rfl⟩
    dsimp only
    rw [advantage, eval_exec_replay_logged hlog, Game.advantage_pure_true_left,
      Game.failProbability_eq, Game.succProbability, eval_exec_replay_unlogged hlog', ← hinv]
    refine tsub_le_tsub_left (ENNReal.toNNReal_mono (by simp)
      (Probability.PMF.bind_apply_le_on_support _ fun r _ => ?_)) 1
    cases newestDigest r with
    | none => simp
    | some w => simpa only [Option.some.injEq] using (hguess w).le

end Advantage

section Refutation

variable [NeZero n] {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}

private theorem computable_newestDigest (decX : Decoder encX) (decVal : Decoder encVal) :
    ComputableInPolyTime newestDigest (encSum (encSilentOption encVal)
      (encList (encProd encX encVal))) (encSilentOption encVal) := by
  have _ : Inhabited (X × Val) := ⟨(decX.pair decVal).decode []⟩
  have hhead : ComputableInPolyTime (List.head? : List (X × Val) → Option (X × Val))
      (encList (encProd encX encVal)) (encSilentOption (encProd encX encVal)) :=
    (ComputableInDegree.head?_one).computableInPolyTime
  unfold newestDigest
  realize_ppt

private theorem idleEnv_isPPT (decX : Decoder encX) (decVal : Decoder encVal) :
    (idleEnv (X := X) (Val := Val)).IsPPT (obsROPartyPort n decX decVal)
      (WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)) := by
  let net := WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)
  let iE := WordInterface.exec (obsROPartyPort n decX decVal) net
  refine (iE.isOraclePPTOn_lowerWith_queryBind (lim := EnvParam.replyBound)
    (q := fun _ => .inr (.inr ()))
    (k := fun _ w => pure (newestDigest (net.replyDecoder.decode w)).isNone) (.const _) (.const _)
    (by realize_ppt) (iE.isOraclePPTOn_lowerWith_pure (lim := fun p => p.1.replyBound)
      ((by realize_ppt : ComputableInPolyTime (Option.isNone (α := Val)) (encSilentOption encVal)
        encBool).comp ((computable_newestDigest decX decVal).comp
          (net.replyDecoder.computableInPolyTime.comp (.snd _ _)))))).congr fun _ _ _ _ => ?_
  refine congrArg (fun k => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _
    (ProbOracleComp.query _ >>= k)) _) (funext fun r => ?_)
  change pure (newestDigest (net.replyDecoder.decode (net.reply r))).isNone = _
  rw [net.replyDecoder.decode_enc]

/-- `obsROReplayEnv p₀ x₀` is uniform strict oracle PPT on the transcript ports. -/
theorem obsROReplayEnv_isPPT [DecidableEq Val] (decX : Decoder encX)
    (decVal : Decoder encVal) (p₀ : Fin n) (x₀ : X) :
    (obsROReplayEnv (Val := Val) p₀ x₀).IsPPT (obsROPartyPort n decX decVal)
      (WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)) := by
  let party := obsROPartyPort n decX decVal
  let net := WordPort.sum party (obsROLogPort decX decVal)
  let iE := WordInterface.exec party net
  have hpost : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool =>
      decide (newestDigest (net.replyDecoder.decode p.2) = party.replyDecoder.decode p.1.2))
      (encProd (encProd encEnvParam encBits) encBits) encBool :=
    ((computable_newestDigest decX decVal).comp
      (net.replyDecoder.computableInPolyTime.comp (.snd _ _))).decide_eq'
      (party.replyDecoder.computableInPolyTime.comp ((ComputableInPolyTime.snd _ _).comp
        (.fst _ _)))
  refine (iE.isOraclePPTOn_lowerWith_queryBind (q := fun _ : EnvParam => .inl (p₀, x₀))
    (k := fun _ w₁ => ProbOracleComp.query (.inr (.inr ())) >>= fun r => pure (decide
      (newestDigest (net.replyDecoder.decode (net.reply r)) = party.replyDecoder.decode w₁)))
    (.const _) (.const _) (by realize_ppt) ((iE.isOraclePPTOn_lowerWith_queryBind
      (q := fun _ : EnvParam × List Bool => .inr (.inr ()))
      (k := fun p w₂ => pure (decide
        (newestDigest (net.replyDecoder.decode w₂) = party.replyDecoder.decode p.2)))
      (lim := fun p => p.1.replyBound) (.const _) (.const _) (by realize_ppt)
      (iE.isOraclePPTOn_lowerWith_pure (lim := fun p => p.1.1.replyBound) hpost)).congr
        fun _ _ _ _ => rfl)).congr fun _ _ _ _ => ?_
  refine congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _ m) _)
    (congrArg (ProbOracleComp.query _ >>= ·) (funext fun v =>
      congrArg (ProbOracleComp.query _ >>= ·) (funext fun r => ?_)))
  change pure (decide (newestDigest (net.replyDecoder.decode (net.reply r)) =
    party.replyDecoder.decode (party.reply v))) = _
  rw [net.replyDecoder.decode_enc, party.replyDecoder.decode_enc]
  rfl

/-- `obsROReplayEnv p₀ x₀` makes two calls of constant encoded length. -/
theorem obsROReplayEnv_hasPolyRequestCost [DecidableEq Val] (decX : Decoder encX)
    (decVal : Decoder encVal) (p₀ : Fin n) (x₀ : X) :
    HasPolyRequestCost (obsROPartyPort n decX decVal)
      (WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal))
      (obsROReplayEnv p₀ x₀) :=
  let iE := WordInterface.exec (obsROPartyPort n decX decVal)
    (WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal))
  ⟨fun _ => iE.requestCost (.inr (.inl (p₀, x₀))) + (iE.requestCost (.inr (.inr (.inr ()))) + 0),
    .const _, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

variable [DecidableEq X] [Fintype Val]

private theorem obsROReplayEnv_execCap [Nonempty Val] [DecidableEq Val] (decX : Decoder encX)
    (decVal : Decoder encVal) (shouldLog : Caller (Position Unit n) → Unit → Bool) (p₀ : Fin n)
    (x₀ : X) :
    let net := WordPort.sum (obsROPartyPort n decX decVal) (obsROLogPort decX decVal)
    Computational.ExecCap (obsROPartyPort n decX decVal) (obsROLogPort decX decVal) net
      (obsROTranscriptProto n X Val shouldLog) (dummyAdversary n _ _) ∅ (obsROReplayEnv p₀ x₀) :=
  execCap_obsROTranscriptProto_of_cost decX decVal shouldLog _
    (Adversary.isPPT_dummyAdversary n _) (adversaryRequestCostBounded_dummyAdversary n _) ∅
    (obsROReplayEnv_hasPolyRequestCost decX decVal p₀ x₀)

variable [Nonempty Val]

/-- Concrete refutation: along one polynomial `RuntimeBudget` schedule, the transcript protocol with
a logged party `p₀` does not emulate a functionality that hides the queries of `p₀` within any error
below `1 - (card Val)⁻¹`, for any target profile and any budget map. -/
theorem exists_budget_not_concreteEmulates_obsRO_unlogged (decX : Decoder encX)
    (decVal : Decoder encVal) {shouldLog : Caller (Position Unit n) → Unit → Bool}
    {logged' : Fin n → Bool} {p₀ : Fin n}
    (hlog : shouldLog (.component ⟨(), some p₀⟩) () = true) (hlog' : logged' p₀ = false)
    {minCap : ℕ → ℕ} (hcap : PolynomiallyBounded minCap) :
    let party := obsROPartyPort n decX decVal
    let net := WordPort.sum party (obsROLogPort decX decVal)
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ {Res : Type*} (tgt : Computational.ConcreteProfile n X Val Unit (List (X × Val))
          (RoutedNetQ n X Unit) (RoutedNetR Val (List (X × Val))) Res)
        (Φ : ℕ → Computational.RuntimeBudget → Res) (ε : ℕ → Computational.RuntimeBudget → ℝ≥0)
        (κ : ℕ), ε κ (budget κ) < 1 - (Fintype.card Val : ℝ≥0)⁻¹ →
        ¬ Computational.ConcreteEmulates (Computational.ConcreteProfile.ofRuntime party net
            (obsROExecCutSource decX decVal shouldLog net) minCap) tgt
          (obsROTranscriptProto n X Val shouldLog) (obsROTranscriptFunc n X Val logged').toProtocol
          Φ ε := by
  classical
  intro party net
  let x₀ := decX.decode []
  obtain ⟨budget, hpoly, hmin, hrt⟩ := Computational.exists_polyRuntimeSchedule
    (obsROReplayEnv_isPPT decX decVal p₀ x₀) (draw := fun _ => pure [])
    (ComputableInPolyTime.const []).isPPTOn minCap hcap
  refine ⟨budget, hpoly, fun _ _ _ κ hlt hem => ?_⟩
  obtain ⟨S, w⟩ := hem (dummyAdversary n _ _) ⟨Adversary.isPPT_dummyAdversary n net, trivial⟩
  revert w
  refine Computational.ConcreteWitness.not_of_lt κ (budget κ) ∅ (obsROReplayEnv p₀ x₀)
    (fun _ => pure []) ⟨obsROReplayEnv_execCap decX decVal shouldLog p₀ x₀, hmin κ, hrt κ⟩
    (hlt.trans_le ?_)
  have hle := (isLeast_advantage_obsROReplay (X := X) (Val := Val)
    (logged := fun i => shouldLog (.component ⟨(), some i⟩) ()) hlog hlog' x₀ κ []).2 ⟨S, rfl⟩
  dsimp only [advantage] at hle
  simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    eval_exec_obsROTranscriptProto] using hle

/-- Asymptotic refutation: when party `p₀` is logged, the transcript protocol does not emulate a
functionality that hides the queries of `p₀`, for any target profile and any digest type. In
particular `nonFuncLog` does not emulate the `crossSessionLog` functionality. For a single digest
the replay error is `0`, so the proof also uses an environment that expects an empty transcript
before any query: no simulator does well in both cases, since it does not learn whether `p₀` has
been called. -/
theorem not_emulatesOn_obsRO_unlogged (decX : Decoder encX) (decVal : Decoder encVal)
    {shouldLog : Caller (Position Unit n) → Unit → Bool} {logged' : Fin n → Bool} {p₀ : Fin n}
    (hlog : shouldLog (.component ⟨(), some p₀⟩) () = true) (hlog' : logged' p₀ = false) :
    let party := obsROPartyPort n decX decVal
    let net := WordPort.sum party (obsROLogPort decX decVal)
    ∀ tgt : Computational.Profile n X Val Unit (List (X × Val)) (RoutedNetQ n X Unit)
        (RoutedNetR Val (List (X × Val))),
      ¬ Computational.EmulatesOn party net (obsROExecCutSource decX decVal shouldLog net) tgt
        (obsROTranscriptProto n X Val shouldLog)
        (obsROTranscriptFunc n X Val logged').toProtocol := by
  classical
  intro party net tgt hem
  let x₀ := decX.decode []
  obtain ⟨S, w⟩ := hem (dummyAdversary n _ _) ⟨Adversary.isPPT_dummyAdversary n net, trivial⟩
  have hreplay := (negligible_iff _).mp (w.close ∅ (obsROReplayEnv p₀ x₀)
    ⟨obsROReplayEnv_isPPT decX decVal p₀ x₀, obsROReplayEnv_execCap decX decVal shouldLog p₀ x₀⟩
    (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn) 0 (1 / 2) (by norm_num)
  have hidle := (negligible_iff _).mp (w.close ∅ idleEnv ⟨idleEnv_isPPT decX decVal,
    execCap_obsROTranscriptProto_of_cost decX decVal shouldLog _
      (Adversary.isPPT_dummyAdversary n _) (adversaryRequestCostBounded_dummyAdversary n _) ∅
      ⟨fun _ => _, .const _, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
        .pure _ 0⟩⟩ (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn) 0 (1 / 2)
    (by norm_num)
  obtain ⟨κ₁, h₁⟩ := hreplay
  obtain ⟨κ₂, h₂⟩ := hidle
  have hr := h₁ (max κ₁ κ₂) (le_max_left _ _)
  have hi := h₂ (max κ₁ κ₂) (le_max_right _ _)
  simp only [pow_zero, one_mul, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    eval_exec_obsROTranscriptProto, eval_exec_idle, replyLaw_dummy, PMF.pure_map,
    eval_exec_replay_unlogged hlog'] at hr hi
  rw [eval_exec_replay_logged (logged := fun i => shouldLog (.component ⟨(), some i⟩) ()) hlog,
    Game.advantage_pure_true_left, Game.failProbability_eq] at hr
  change Game.advantage (PMF.pure true) _ < _ at hi
  rw [Game.advantage_pure_true_left] at hi
  have hsum := (add_lt_add hr (lt_of_le_of_lt (replay_succ_le_idle_fail _) hi))
  rw [tsub_add_cancel_of_le (Game.succProbability_le_one _)] at hsum
  norm_num at hsum

end Refutation

end Replay

/-! ### Boundary witnesses -/

section Boundary

variable {encTrit : Fin 3 ↪ List Bool}

/-- Boundary of strict PPT: one-bit inputs and digests qualify under every logging policy, three
digests and bitstring inputs do not. -/
private example (decTrit : Decoder encTrit) (shouldLog : Caller (Position Unit 2) → Unit → Bool) :
    (obsROTranscriptProto 2 Bool Bool shouldLog).IsPPT (obsROPartyPort 2 Decoder.bool Decoder.bool)
        (obsROLogPort Decoder.bool Decoder.bool) ∧
      ¬ (obsROTranscriptProto 2 Bool (Fin 3) shouldLog).IsPPT
        (obsROPartyPort 2 Decoder.bool decTrit) (obsROLogPort Decoder.bool decTrit) ∧
      ¬ (obsROTranscriptProto 2 (List Bool) Bool shouldLog).IsPPT
        (obsROPartyPort 2 Decoder.bits Decoder.bool) (obsROLogPort Decoder.bits Decoder.bool) := by
  refine ⟨(obsROTranscriptProto_isPPT_iff _ _ _).mpr ⟨inferInstance, 1, by decide⟩, fun h => ?_,
    fun h => not_finite_iff_infinite.mpr inferInstance
      ((obsROTranscriptProto_isPPT_iff _ _ _).mp h).1⟩
  obtain ⟨k, hk⟩ := ((obsROTranscriptProto_isPPT_iff _ _ _).mp h).2
  have hdvd : 3 ∣ 2 ^ k := ⟨1, hk.symm⟩
  exact absurd (Nat.prime_three.dvd_of_dvd_pow hdvd) (by decide)

/-- The `Profile.execCut` source class with a logged party is inhabited: it admits the replay
environment, and the closed real execution is strict PPT on that test. The inputs are bitstrings, so
the domain is infinite and the protocol itself is not strict PPT. -/
private example (C : Finset (Fin 2)) :
    let party := obsROPartyPort 2 Decoder.bits Decoder.bool
    let net := WordPort.sum party (obsROLogPort Decoder.bits Decoder.bool)
    (obsROExecCutSource Decoder.bits Decoder.bool nonFuncLog net).Tests party net
        (dummyAdversary 2 _ _) C (obsROReplayEnv 0 [true]) ∧
      IsPPT encBool fun κ z => exec (obsROTranscriptProto 2 (List Bool) Bool nonFuncLog)
        (dummyAdversary 2 _ _) C (obsROReplayEnv 0 [true]) κ z := by
  intro party net
  have htests : (obsROExecCutSource Decoder.bits Decoder.bool nonFuncLog net).Tests party net
      (dummyAdversary 2 _ _) C (obsROReplayEnv 0 [true]) :=
    ⟨obsROReplayEnv_isPPT _ _ 0 [true], execCap_obsROTranscriptProto_of_cost _ _ _ net
      (Adversary.isPPT_dummyAdversary 2 net) (adversaryRequestCostBounded_dummyAdversary 2 net) C
      (obsROReplayEnv_hasPolyRequestCost _ _ 0 [true])⟩
  exact ⟨htests, isPPT_exec_obsROTranscriptProto _ _ ⟨1, by decide⟩
    ⟨Adversary.isPPT_dummyAdversary 2 net, trivial⟩ htests⟩

/-- Only logged queries count: with every party logged, an environment that reads the transcript
`2 ^ κ` times satisfies the cap, for bitstring inputs and three digests. -/
private example (decTrit : Decoder encTrit) (C : Finset (Fin 2)) :
    Computational.ProtocolCap (obsROPartyPort 2 Decoder.bits decTrit)
      (obsROLogPort Decoder.bits decTrit)
      (obsROTranscriptFunc 2 (List Bool) (Fin 3) fun _ => true).toProtocol (dummyAdversary 2 _ _) C
      (fun κ _ => (fun _ => true) <$> OracleComp.iterate (2 ^ κ)
        (fun _ : Unit => (fun _ => ()) <$> queryAdv (.inr ())) ()) := by
  refine protocolCap_obsROTranscriptFunc_of_logCost _ _ _ _ C _ (B := fun _ => 0) (.const 0)
    fun κ z => ?_
  rw [absorbAdversary_dummy]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.iterate (c := 0)
    (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (.query (Sum.inr (Sum.inr (Sum.inr ()))))) _ _).mono (Nat.mul_zero _).le)

/-- Contrast within one logging policy: if only party `0` is logged, the doubling environment
breaks the cap through party `0` and satisfies it through party `1`. -/
private example :
    let party := obsROPartyPort 2 Decoder.bool Decoder.bool
    let onlyZero : Caller (Position Unit 2) → Unit → Bool :=
      fun c _ => decide (c = .component ⟨(), some 0⟩)
    ¬ Computational.ProtocolCap party (obsROLogPort Decoder.bool Decoder.bool)
        (obsROTranscriptProto 2 Bool Bool onlyZero) (dummyAdversary 2 _ _) ∅
        (obsROLogDoublingEnv 0 false) ∧
      Computational.ProtocolCap party (obsROLogPort Decoder.bool Decoder.bool)
        (obsROTranscriptProto 2 Bool Bool onlyZero) (dummyAdversary 2 _ _) ∅
        (obsROLogDoublingEnv 1 false) := by
  intro party onlyZero
  refine ⟨not_protocolCap_obsROLogDoubling _ _ (by simp [onlyZero]) (Finset.notMem_empty _) false,
    (protocolCap_obsROTranscriptProto_iff _ _ _ _ _ _).mpr
      (protocolCap_obsROTranscriptFunc_of_logCost _ _ _ _ _ _ (B := fun _ => 0) (.const 0)
        fun κ z => ?_)⟩
  rw [absorbAdversary_dummy]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.iterate (c := 0)
    (fun _ => ?_) _ _).mono (Nat.mul_zero _).le)
  refine .bind (n := 0) (m := 0) (.query (Sum.inr (Sum.inr (Sum.inr ())))) fun _ =>
    (OracleComp.IsCostBounded.iterate (c := 0) (fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_) _ _).mono (Nat.mul_zero _).le
  exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (1, false)))).mono
    (by simp [obsROLogCost, onlyZero])

/-- The replay error is sharp off the dyadic ranges: exactly `2 / 3` for three digests. -/
private example (κ : ℕ) (z : List Bool) :
    IsLeast (Set.range fun S =>
      advantage (obsROTranscriptFunc 2 (List Bool) (Fin 3) fun _ => true).toProtocol
        (obsROTranscriptFunc 2 (List Bool) (Fin 3) fun _ => false).toProtocol
        (dummyAdversary 2 _ _) S ∅ (obsROReplayEnv 1 []) κ z) (2 / 3) := by
  have h := isLeast_advantage_obsROReplay (n := 2) (X := List Bool) (Val := Fin 3)
    (logged := fun _ => true) (logged' := fun _ => false) (p₀ := 1) rfl rfl [] κ z
  have hval : (1 : ℝ≥0) - (Fintype.card (Fin 3) : ℝ≥0)⁻¹ = 2 / 3 := by
    rw [Fintype.card_fin]
    exact (eq_tsub_of_add_eq (by norm_num)).symm
  rwa [hval] at h

/-- Degenerate digest type: with a single digest the replay error is `0`, yet hiding a logged party
is still refuted for every target profile. -/
private example (κ : ℕ) (z : List Bool) :
    let party := obsROPartyPort 1 Decoder.bool Decoder.unit
    let net := WordPort.sum party (obsROLogPort Decoder.bool Decoder.unit)
    IsLeast (Set.range fun S =>
      advantage (obsROTranscriptFunc 1 Bool Unit fun _ => true).toProtocol
        (obsROTranscriptFunc 1 Bool Unit fun _ => false).toProtocol
        (dummyAdversary 1 _ _) S ∅ (obsROReplayEnv 0 true) κ z) 0 ∧
      ∀ tgt, ¬ Computational.EmulatesOn party net
        (obsROExecCutSource Decoder.bool Decoder.unit nonFuncLog net) tgt
        (obsROTranscriptProto 1 Bool Unit nonFuncLog)
        (obsROTranscriptFunc 1 Bool Unit fun _ => false).toProtocol := by
  refine ⟨?_, not_emulatesOn_obsRO_unlogged _ _ (p₀ := 0) rfl rfl⟩
  simpa using isLeast_advantage_obsROReplay (n := 1) (X := Bool) (Val := Unit)
    (logged := fun _ => true) (logged' := fun _ => false) (p₀ := 0) rfl rfl true κ z

end Boundary

end Cslib.Crypto.Protocols.UC.ObservableRO
