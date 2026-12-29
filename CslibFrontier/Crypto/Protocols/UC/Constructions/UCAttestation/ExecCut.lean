/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for Measured Platform Attestation (`Profile.execCut`)

Advancing `#10521` (`#5293`, `#8377`): constructs `attestSimCertificate`, `attestSim_isPPT`,
`isPPT_compSim_attestSim`, `attestExecCutSource`, `Profile.execCut`-hardened
`attestExecCutTarget`, minimal-hypothesis `ProtocolCap` theorems (`protocolCap_fplatQuote`,
`protocolCap_piPlatQuote`, `protocolCap_fplatQuote_compSim_attestSim`),
`piPlatQuote_emulatesOn_execCut`, and closed steadiness-free `IsPPT` output laws.

## Scope and model boundary

When `0 ∈ C`, `attestSim S H` leaks `some keys.sk` from `AttestKeys`, so `compSim (attestSim S H) A`
uses `PPTCertificate.isPPT_comp_of_steady_of_reply_le` (`SteadyAdversaryAdmissible` in
`attestExecCutSource`, dropped in all `ProtocolCap` and closed `IsPPT` laws). Results inherit the
two-party (`Fin 2`), single-session, static-corruption, pull-based uniform strict-PPT word-port UC
model of `fplatQuote` and `piPlatQuote`. No equivalence with ITM UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc mem_upsertAssoc_cases upsertAssoc_length_le)

/-! ### Ideal backdoor encodings and word ports -/

@[expose] section

/-- Right-nested sum encoding and total decoder of `AttestBackQ` in constructor order. -/
dec_inductive encAttestBackQ decAttestBackQ attestBackQEquiv : AttestBackQ where
  | pollKeyGen
  | deliverKeyGen : Decoder.bits, Decoder.bits
  | listEnclaves
  | pollAttest
  | deliverQuote : Decoder.bits
  | pollVerify
  | deliverVerify : Decoder.bool

/-- Right-nested sum encoding and total decoder of `AttestBackR` in constructor order. -/
dec_inductive encAttestBackR decAttestBackR attestBackREquiv : AttestBackR where
  | keyGenPending : Decoder.bool
  | enclaveList : (Decoder.list (Decoder.bits.pair decEnclaveView))
  | attestPending : (Decoder.option decQuoteClaim)
  | verifyPending : (Decoder.option decVerifyRequest)
  | ack

end

/-- Ideal backdoor word port for `fplatQuote` (`AttestBackQ` / `AttestBackR`). -/
@[expose] def attestBackPort : WordPort AttestBackQ AttestBackR :=
  .ofDecoder decAttestBackQ decAttestBackR

/-- Statically routed network word port for `fplatQuote.toProtocol`. -/
@[expose] def attestIdealNetPort : WordPort (RoutedNetQ 2 AttestInput AttestBackQ)
    (RoutedNetR AttestOutput AttestBackR) := WordPort.sum attestPartyPort attestBackPort

/-! ### Execution-capped source and ideal target profiles -/

/-- Execution-capped source profile for `piPlatQuote S H` over control port `control` (`#10521`,
`#5293`): pairs `attestRealNetPort` and `SteadyAdversaryAdmissible` on adversaries with
`HasPolyRequestCost attestPartyPort control` on environments. -/
@[expose] def attestExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 AttestInput AttestOutput AttestNetQ AttestNetR Q R where
  network := attestRealNetPort
  adversary A := SteadyAdversaryAdmissible attestRealNetPort control A
  tester _ _ Z := HasPolyRequestCost attestPartyPort control Z

/-- `Computational.Profile.execCut`-hardened ideal target profile for `fplatQuote.toProtocol` over
control port `control` (`#10521`). -/
@[expose] def attestExecCutTarget {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 AttestInput AttestOutput AttestBackQ AttestBackR Q R :=
  Computational.Profile.execCut attestPartyPort attestBackPort control fplatQuote.toProtocol

/-! ### Simulator PPT certificate and steady composition -/

private abbrev attestExecIface := WordInterface.exec attestPartyPort attestRealNetPort
private abbrev attestIdealIface := WordInterface.exec attestPartyPort attestIdealNetPort
private def attestKeysCodec : WordCodec AttestKeys := .ofDecoder decAttestKeys

private abbrev attestSimCall (limit : ℕ) (q : RoutedNetQ 2 AttestInput AttestBackQ) :
    FunctionOracleComp Unit (RoutedNetR AttestOutput AttestBackR) :=
  ProbOracleComp.lowerWith (WordInterface.net attestIdealNetPort) limit (queryNet q)

private def attestSimPartyReply : RoutedNetR AttestOutput AttestBackR →
    RoutedNetR AttestOutput AttestNetR
  | .inl out => .inl out
  | .inr _ => .inl none

private def attestIsKeyGenReady : RoutedNetR AttestOutput AttestBackR → Bool
  | .inr (.keyGenPending b) => b
  | _ => false

private def attestEnclaveListReply : RoutedNetR AttestOutput AttestBackR → AttestNetR
  | .inr (.enclaveList v) => .enclaveList v
  | _ => .ack

private def attestPendingClaim : RoutedNetR AttestOutput AttestBackR → Option QuoteClaim
  | .inr (.attestPending stmt) => stmt
  | _ => none

private def attestPendingVer : RoutedNetR AttestOutput AttestBackR → Option VerifyRequest
  | .inr (.verifyPending req) => req
  | _ => none

private theorem computable_routed_back {β : Type} {encOut : β ↪ List Bool}
    {f : RoutedNetR AttestOutput AttestBackR → β} (dflt : β) (hf : ∀ o, f (.inl o) = dflt) (h0 :
    ComputableInPolyTime (fun p : Unit × Bool => f (.inr (.keyGenPending p.2))) (encProd encUnit
    encBool) encOut) (h1 : ComputableInPolyTime (fun p : Unit × List (List Bool × EnclaveView) =>
    f (.inr (.enclaveList p.2))) (encProd encUnit (encList (encProd encBits encEnclaveView)))
    encOut) (h2 : ComputableInPolyTime (fun p : Unit × Option QuoteClaim => f (.inr (.attestPending
    p.2))) (encProd encUnit (encSilentOption encQuoteClaim)) encOut) (h3 : ComputableInPolyTime
    (fun p : Unit × Option VerifyRequest => f (.inr (.verifyPending p.2))) (encProd encUnit
    (encSilentOption encVerifyRequest)) encOut) (h4 : ComputableInPolyTime (fun _ : Unit × Unit =>
    f (.inr .ack)) (encProd encUnit encUnit) encOut) : ComputableInPolyTime f
    attestIdealNetPort.reply encOut := by
  have hback := ((encAttestBackR_elim_polyTime h0 h1 h2 h3 h4).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun b => by cases b <;> rfl
  unfold attestIdealNetPort WordPort.sum
  exact (ComputableInPolyTime.sumElim (.const dflt) hback).of_enc_eq fun
    | .inl o => congrArg encOut (hf o)
    | .inr b => by cases b <;> rfl

private def attestSimNetReply (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (limit : ℕ) (C : Finset (Fin 2)) (keys : AttestKeys) :
    AttestNetQ → FunctionOracleComp Unit AttestNetR
  | .tickKeyGen => attestSimCall limit (.inr .pollKeyGen) >>= fun r => if attestIsKeyGenReady r
    then attestSimCall limit (.inr (.deliverKeyGen keys.pk keys.hk)) >>= fun _ => pure .ack else
    pure .ack
  | .getSecretKey => pure (.secretKey (if (0 : Fin 2) ∈ C then some keys.sk else none))
  | .listEnclaves => attestEnclaveListReply <$> attestSimCall limit (.inr .listEnclaves)
  | .tickAttest => attestSimCall limit (.inr .pollAttest) >>= fun r => (attestPendingClaim
    r).elim (pure .ack) fun stmt => ProbOracleComp.sample (attestSign S H keys.hk keys.sk stmt)
    >>= fun sig => attestSimCall limit (.inr (.deliverQuote sig)) >>= fun _ => pure .ack
  | .tickVerify => attestSimCall limit (.inr .pollVerify) >>= fun r => (attestPendingVer
    r).elim (pure .ack) fun req => attestSimCall limit (.inr (.deliverVerify (attestVerify S H
    req.hk req.pk req.stmt req.quote))) >>= fun _ => pure .ack

private def attestSimWord (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (limit : ℕ) (C : Finset (Fin 2)) (keys : AttestKeys) : RoutedNetQ 2 AttestInput AttestNetQ →
    FunctionOracleComp Unit (RoutedNetR AttestOutput AttestNetR)
  | .inl p => attestSimPartyReply <$> attestSimCall limit (.inl p)
  | .inr t => Sum.inr <$> attestSimNetReply S H limit C keys t

private theorem lowerWith_attestSim_handle (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (limit : ℕ)
    (q : RoutedNetQ 2 AttestInput AttestNetQ) (keys : AttestKeys) : ProbOracleComp.lowerWith
    (WordInterface.net attestIdealNetPort) limit (((attestSim S H κ C).handle q).run keys) =
    (fun r => (r, keys)) <$> attestSimWord S H limit C keys q := by
  rcases q with p | (_ | _ | _ | _ | _) <;> simp only [attestSim, attestSimWord,
    attestSimNetReply, attestSimCall, StateT.run, ProbOracleComp.lowerWith, WordInterface.net,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_def] <;> refine bind_congr fun r => ?_
  · rcases r with _ | _ <;> dsimp [attestSimPartyReply]
  · rcases r with _ | ((_ | _) | _ | _ | _ | _) <;>
      simp [attestIsKeyGenReady, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp]
  · rcases r with _ | (_ | _ | _ | _ | _) <;> simp [attestEnclaveListReply]
  · rcases r with _ | (_ | _ | (_ | _) | _ | _) <;> simp [attestPendingClaim,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp]
  · rcases r with _ | (_ | _ | _ | (_ | _) | _) <;> simp [attestPendingVer,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp]

private theorem attestSim_init_ppt (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) :
    IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
      attestKeysCodec.enc <$> (attestSim S H p.secParam p.corrupted).init) := by
  have _ := S.keyGen_ppt
  refine (show IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 => (fun ak : (List Bool ×
      List Bool) × List Bool => encAttestKeys { pk := ak.1.1, hk := ak.2, sk := ak.1.2 }) <$>
      (S.keyGen p.secParam >>= fun keys => BitString.sampleList p.secParam >>= fun hk =>
        pure (keys, hk))) by realize_ppt).congr fun p => by simp only [attestSim,
    attestKeyGen, attestKeysCodec, WordCodec.ofDecoder, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]

private theorem attestSim_handle_ppt (S : WordSignatureScheme) {H : List Bool → List Bool →
    List Bool} (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
    (encProd encBits encBits) encBits) : let iI := WordInterface.net attestIdealNetPort
    let iE := WordInterface.net attestRealNetPort
    IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun x => wordHandle (attestSim S H) iI iE (fun _ _ => attestKeysCodec) x.1 x.2.1 x.2.2)
    := by
  intro iI iE
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have _ := computableInPolyTime_quoteMsg hH
  have _ : Finite AttestNetQ := Finite.of_equiv _ attestNetQEquiv.symm
  have _ : ComputableInPolyTime attestSimPartyReply attestIdealNetPort.reply
      attestRealNetPort.reply := by
    realize_ppt [attestSimPartyReply, attestIdealNetPort, attestRealNetPort, WordPort.sum]
  have _ := computable_routed_back (f := attestIsKeyGenReady) false (fun _ => rfl)
    (.snd encUnit encBool) (.const _) (.const _) (.const _) (.const _)
  have _ : ComputableInPolyTime attestEnclaveListReply attestIdealNetPort.reply
      attestNetPort.reply := computable_routed_back AttestNetR.ack (fun _ => rfl) (.const _)
    (by realize_ppt [attestEnclaveListReply]) (.const _) (.const _) (.const _)
  have _ := computable_routed_back (f := attestPendingClaim) none (fun _ => rfl) (.const _)
    (.const _) (.snd encUnit (encSilentOption encQuoteClaim)) (.const _) (.const _)
  have _ := computable_routed_back (f := attestPendingVer) none (fun _ => rfl) (.const _)
    (.const _) (.const _) (.snd encUnit (encSilentOption encVerifyRequest)) (.const _)
  have _ := IsOraclePPTOn.finite_cases (tagEncoding := attestNetPort.query) (branch := fun t
      (z : (PPTParam 2 × (Unit × List Bool) × List Bool) × AttestNetQ) => attestSimNetReply S H
      z.1.1.replyBound z.1.1.corrupted (attestKeysCodec.decode z.1.2.2) t) (.snd (encHandlerCall
      (encPPTParam 2) (encFinite iE.Channel) encBits) attestNetPort.query) fun t => by cases t <;>
    realize_ppt [attestSimNetReply, attestSimCall, encHandlerCall, attestKeysCodec,
      WordCodec.ofDecoder, attestIdealNetPort, attestBackPort, attestNetPort, WordPort.sum,
      WordPort.ofDecoder, attestSign, attestVerify]
  refine (show IsOraclePPTOn (Operation := iI.Channel) (encHandlerCall (encPPTParam 2)
      (encFinite iE.Channel) encBits) (encProd encBits encBits) (fun x => (fun r =>
        (attestRealNetPort.reply r, attestKeysCodec.enc (attestKeysCodec.decode x.2.2))) <$>
        attestSimWord S H x.1.replyBound x.1.corrupted (attestKeysCodec.decode x.2.2)
        (attestRealNetPort.queryDecoder.decode x.2.1.2)) by realize_ppt [attestSimWord,
      attestSimCall, encHandlerCall, attestKeysCodec, WordCodec.ofDecoder, attestIdealNetPort,
      attestRealNetPort, WordPort.sum]).of_eq fun ⟨p, ⟨_, w⟩, state⟩ => ((congrArg (Functor.map
        (f := FunctionOracleComp Unit) fun y : RoutedNetR AttestOutput AttestNetR × AttestKeys =>
        (attestRealNetPort.reply y.1, attestKeysCodec.enc y.2)) (lowerWith_attestSim_handle S H
        p.secParam p.corrupted p.replyBound (attestRealNetPort.queryDecoder.decode w)
        (attestKeysCodec.decode state))).trans (Functor.map_map _ _ _)).symm

private theorem attestSim_lowerWith_snd_eq (S : WordSignatureScheme) (H : List Bool → List Bool →
    List Bool) (κ : ℕ) (C : Finset (Fin 2)) (limit : ℕ) (q : RoutedNetQ 2 AttestInput AttestNetQ)
    (s : AttestKeys) {y : RoutedNetR AttestOutput AttestNetR × AttestKeys} (hy : y ∈
    OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net attestIdealNetPort) limit
    (((attestSim S H κ C).handle q).run s))) : y.2 = s :=
  let ⟨_, _, hry⟩ := OracleComp.mem_supportWith_map_iff.mp
    (lowerWith_attestSim_handle S H κ C limit q s ▸ hy)
  congrArg Prod.snd hry.symm

/-- Uniform strict-PPT certificate for `attestSim S H` when `H` is polynomial-time computable
(`#10521`, `#5293`). -/
noncomputable def attestSimCertificate (S : WordSignatureScheme) {H : List Bool → List Bool →
    List Bool} (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2) (encProd
    encBits encBits) encBits) : PPTCertificate (attestSim S H) (WordInterface.net
    attestIdealNetPort) (WordInterface.net attestRealNetPort) where
  codec _ _ := attestKeysCodec
  init := attestSim_init_ppt S H
  handle := attestSim_handle_ppt S hH
  normalize := WordCodec.computable_normalize_ofDecoder decAttestKeys
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve p _ state _ hres := by
    supp_cases hres [wordHandle] with ⟨_, hy, rfl⟩
    exact le_of_eq (congrArg (fun k : AttestKeys => (attestKeysCodec.enc k).length)
      ((attestSim_lowerWith_snd_eq S H p.secParam p.corrupted p.replyBound _ _ hy).trans
        (attestKeysCodec.decode_enc state)))

/-- `attestSim S H` is uniform strict PPT over `attestIdealNetPort` and `attestRealNetPort`
whenever `H` is computable in polynomial time (`#10521`). -/
theorem attestSim_isPPT (S : WordSignatureScheme) {H : List Bool → List Bool → List Bool} (hH :
    ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2) (encProd encBits encBits)
    encBits) : (attestSim S H).IsPPT attestIdealNetPort attestRealNetPort :=
  ⟨attestSimCertificate S hH⟩

private theorem attestSimCall_decode_bound {p : PPTParam 2} {c d : ℕ} (hfit : ∀ (_q : RoutedNetQ 2
    AttestInput AttestBackQ) w, (attestIdealNetPort.reply (attestIdealNetPort.replyDecoder.decode
    (List.take p.replyBound w))).length ≤ c * ((encPPTParam 2 p).length + 1) ^ d) {q : RoutedNetQ 2
    AttestInput AttestBackQ} {x : RoutedNetR AttestOutput AttestBackR} (hx : x ∈ OracleComp.support
    (attestSimCall p.replyBound q)) : (attestIdealNetPort.reply x).length ≤
    c * ((encPPTParam 2 p).length + 1) ^ d :=
  let ⟨u, hu, hdec⟩ := (WordInterface.net attestIdealNetPort)
    |>.exists_word_of_mem_support_lowerWith_query p.replyBound q hx
  hdec ▸ (List.take_of_length_le hu ▸ hfit q u)

private theorem attestSimNetReply_ack_of_ne {S : WordSignatureScheme}
    {H : List Bool → List Bool → List Bool} {limit : ℕ} {C : Finset (Fin 2)} {keys : AttestKeys}
    {nq : AttestNetQ} (h1 : nq ≠ .getSecretKey) (h2 : nq ≠ .listEnclaves) {r : AttestNetR}
    (hr : r ∈ OracleComp.support (attestSimNetReply S H limit C keys nq)) : r = .ack := by
  have step {α : Type} {m : FunctionOracleComp Unit α} {f : α → FunctionOracleComp Unit AttestNetR}
      {x : AttestNetR} (hf : ∀ w, ∀ y ∈ OracleComp.support (f w), y = .ack)
      (hx : x ∈ OracleComp.support (m >>= f)) : x = .ack :=
    (OracleComp.mem_supportWith_bind_iff.mp hx).elim fun w hw => hf w x hw.2
  cases nq with
  | getSecretKey | listEnclaves => contradiction
  | tickKeyGen => exact step (fun _ _ hr' => by
      split_ifs at hr'
      exacts [step (fun _ _ => OracleComp.eq_of_mem_supportWith_pure) hr',
        OracleComp.eq_of_mem_supportWith_pure hr']) hr
  | tickAttest => exact step (fun w _ hr' => by
      cases hcl : attestPendingClaim w <;> rw [hcl] at hr'
      exacts [OracleComp.eq_of_mem_supportWith_pure hr',
        step (fun _ _ => step fun _ _ => OracleComp.eq_of_mem_supportWith_pure) hr']) hr
  | tickVerify => exact step (fun w _ hr' => by
      cases hvr : attestPendingVer w <;> rw [hvr] at hr'
      exacts [OracleComp.eq_of_mem_supportWith_pure hr',
        step (fun _ _ => OracleComp.eq_of_mem_supportWith_pure) hr']) hr

private theorem attestRealNet_secretKey_le {L_k : ℕ} (C : Finset (Fin 2)) (sk : List Bool) (hsk :
    sk.length ≤ L_k) : (attestRealNetPort.reply (.inr (.secretKey (if (0 : Fin 2) ∈ C then some sk
    else none)))).length ≤ L_k + 12 := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
  · enc_len [attestRealNetPort, WordPort.sum, attestNetPort, WordPort.ofDecoder,
      encAttestNetR_apply, encAttestNetR_toSum]
  · exact (by decide : (attestRealNetPort.reply (.inr (.secretKey none))).length ≤ 12).trans
      (by omega)

private theorem attestRealNet_enclaveList_le (v : List (List Bool × EnclaveView)) :
    (attestRealNetPort.reply (.inr (.enclaveList v))).length ≤ (encList (encProd encBits
    encEnclaveView) v).length + 12 := by
  enc_len [attestRealNetPort, WordPort.sum, attestNetPort, WordPort.ofDecoder, encAttestNetR_apply,
    encAttestNetR_toSum]

private theorem attestSim_reply_le (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) : ∃ K : PPTParam 2 → ℕ, ComputableInPolyTime K
    (encPPTParam 2) encUnary ∧ ∀ (p : PPTParam 2) q keys (y : RoutedNetR AttestOutput AttestNetR
    × AttestKeys), y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net
    attestIdealNetPort) p.replyBound (((attestSim S H p.secParam p.corrupted).handle q).run keys))
    → (attestRealNetPort.reply y.1).length ≤ (attestKeysCodec.enc keys).length + K p *
    ((attestRealNetPort.query q).length + 1) := by
  obtain ⟨_, hbound, hfit⟩ := WordInterface.exists_polyBounded_reply_take (n := 2)
    (WordInterface.net attestIdealNetPort)
  obtain ⟨c, d, hcd⟩ := hbound.exists_le
  let K (p : PPTParam 2) : ℕ := c * ((encPPTParam 2 p).length + 1) ^ d + 12
  refine ⟨K, by realize_ppt [K], fun p q keys y hy => ?_⟩
  obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
    (lowerWith_attestSim_handle S H p.secParam p.corrupted p.replyBound q keys ▸ hy)
  have hKm : c * ((encPPTParam 2 p).length + 1) ^ d + 12 ≤ K p * ((attestRealNetPort.query
      q).length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h12 : (attestRealNetPort.reply (.inr .ack)).length ≤ 12 := by decide
  have hdec {q' x} (hx : x ∈ OracleComp.support (attestSimCall p.replyBound q')) :=
    attestSimCall_decode_bound (fun q w => (hfit p q w).trans (hcd p)) hx
  rcases q with pq | nq
  · obtain ⟨x, hx, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    have _ := hdec hx
    rcases x with o | _ <;> dsimp only [attestSimPartyReply] at hKm ⊢
    · have _ : (attestRealNetPort.reply (.inl o)).length ≤
          (attestIdealNetPort.reply (.inl o)).length := by
        enc_len [attestRealNetPort, attestIdealNetPort, WordPort.sum]
      omega
    · exact (by decide : (attestRealNetPort.reply (.inl (none : Option AttestOutput))).length ≤
        12).trans (by omega)
  · cases nq with
    | getSecretKey =>
      have hsk : keys.sk.length ≤ (attestKeysCodec.enc keys).length := by
        obtain ⟨_, _, _⟩ := keys
        enc_len [attestKeysCodec, WordCodec.ofDecoder, encAttestKeys_apply, encAttestKeysFields]
      obtain ⟨_, hr', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (OracleComp.eq_of_mem_supportWith_pure hr') ▸
        (attestRealNet_secretKey_le p.corrupted keys.sk hsk).trans (by omega)
    | listEnclaves =>
      obtain ⟨_, hr', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      obtain ⟨x, hx, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr'
      have _ := hdec hx
      rcases x with _ | (_ | v | _ | _ | _)
      all_goals try exact h12.trans (by omega)
      have _ := attestRealNet_enclaveList_le v
      have _ : (encList (encProd encBits encEnclaveView) v).length ≤ (attestIdealNetPort.reply
          (.inr (.enclaveList v))).length := by enc_len [attestIdealNetPort, WordPort.sum,
        attestBackPort, WordPort.ofDecoder, encAttestBackR_apply, encAttestBackR_toSum]
      dsimp only [attestEnclaveListReply]
      omega
    | tickKeyGen | tickAttest | tickVerify =>
      obtain ⟨_, hr', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (attestSimNetReply_ack_of_ne (by decide) (by decide) hr') ▸ h12.trans (by omega)

/-- For every `SteadyAdversaryAdmissible` adversary `A` over `(attestRealNetPort, control)`,
the black-box simulator `compSim (attestSim S H) A` is uniform strict PPT (`#10521`, `#5293`). -/
theorem isPPT_compSim_attestSim (S : WordSignatureScheme) {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2) (encProd encBits
    encBits) encBits) {Q R : Type} {control : WordPort Q R} {A : ExecAdversary 2 AttestInput
    AttestOutput AttestNetQ AttestNetR Q R} (hA : SteadyAdversaryAdmissible attestRealNetPort
    control A) : (compSim (attestSim S H) A).IsPPT attestIdealNetPort control := by
  obtain ⟨certA, hsteady⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  obtain ⟨K, hK, hrep⟩ := attestSim_reply_le S H
  exact certA.isPPT_comp_of_steady_of_reply_le (attestSimCertificate S hH) hsteady
    budget hbudget (fun p req s => hsends p req.2 s) K hK hrep

/-! ### Shared slot invariants and minimal `ProtocolCap` theorems -/

private structure AttestSlotsBound (M k L_sig : ℕ) (p : AttestSlots) : Prop where
  enclaves_len : p.enclaves.length ≤ k
  enclaves : ∀ e ∈ p.enclaves, e.1.length ≤ M ∧ e.2.prog.length ≤ M ∧ e.2.epoch ≤ k
  pendingAttest : ∀ stmt, p.pendingAttest = some stmt →
    stmt.eid.length ≤ M ∧ stmt.prog.length ≤ M ∧ stmt.inp.length ≤ M ∧ stmt.out.length ≤ M
  quoteOut : ∀ sig, p.quoteOut = some sig → sig.length ≤ L_sig
  pendingVerify : ∀ req, p.pendingVerify = some req → (encVerifyRequest req).length ≤ M

private theorem attestSlotsBound_mono {M k k' L_sig : ℕ} {p : AttestSlots} (hk : k ≤ k') (h :
    AttestSlotsBound M k L_sig p) : AttestSlotsBound M k' L_sig p :=
  ⟨h.enclaves_len.trans hk, fun _ he => ⟨(h.enclaves _ he).1, (h.enclaves _ he).2.1,
    (h.enclaves _ he).2.2.trans hk⟩, h.pendingAttest, h.quoteOut, h.pendingVerify⟩

private theorem attestSlotsBound_default (M L_sig : ℕ) : AttestSlotsBound M 0 L_sig {} :=
  ⟨Nat.zero_le _, fun _ h => (List.not_mem_nil h).elim, (fun _ h => by cases h),
    (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem attestSlotsBound_tickAttest {M k L_sig : ℕ} {p : AttestSlots} {sig : List Bool}
    (hinv : AttestSlotsBound M k L_sig p) (hsig : sig.length ≤ L_sig) : AttestSlotsBound M (k +
    1) L_sig { p with pendingAttest := none, quoteOut := some sig } :=
  ⟨hinv.enclaves_len.trans (Nat.le_succ k), (attestSlotsBound_mono (Nat.le_succ k) hinv).enclaves,
    (fun _ h => by cases h), fun _ h => (Option.some.inj h) ▸ hsig, hinv.pendingVerify⟩

private theorem attestSlotsBound_tickVerify {M k L_sig : ℕ} {p : AttestSlots} {ok : Bool} (hinv :
    AttestSlotsBound M k L_sig p) : AttestSlotsBound M (k + 1) L_sig
    { p with pendingVerify := none, verifyOut := some ok } :=
  ⟨hinv.enclaves_len.trans (Nat.le_succ k), (attestSlotsBound_mono (Nat.le_succ k) hinv).enclaves,
    hinv.pendingAttest, hinv.quoteOut, (fun _ h => by cases h)⟩

private theorem length_encAttestSlots (p : AttestSlots) : (encAttestSlots p).length = 2 *
    (encBool p.keyGenPending).length + 2 * (encList (encProd encBits encEnclaveRecord)
    p.enclaves).length + 2 * (encSilentOption encQuoteClaim p.pendingAttest).length + 2 *
    (encSilentOption encBits p.quoteOut).length + 2 * (encSilentOption encVerifyRequest
    p.pendingVerify).length + 2 * (encSilentOption encBool p.verifyOut).length +
    (encList encSealedBlob p.sealedBlobs).length + 6 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := p
  enc_len [encAttestSlots_apply, encAttestSlotsFields]

private theorem length_encAttestSlots_enclaveViews_aux {M : ℕ} {xs : List (List Bool ×
    EnclaveRecord)} (hxs : ∀ e ∈ xs, e.1.length ≤ M ∧ e.2.prog.length ≤ M ∧ e.2.epoch ≤ M) :
    (encList (encProd encBits encEnclaveView) (xs.map fun e => (e.1, e.2.toView))).length ≤
    xs.length * (10 * M + 16) + 1 := by
  induction xs with
  | nil => simp [encList_nil]
  | cons hd _ ih =>
    have hhd := hxs hd List.mem_cons_self
    have htl := ih fun _ he => hxs _ (List.mem_cons_of_mem _ he)
    have _ : (encNat hd.2.epoch).length ≤ M := (length_encNat_le_self _).trans hhd.2.2
    have _ : (encProd encBits encEnclaveView (hd.1, hd.2.toView)).length ≤ 5 * M + 4 := by
      enc_len [encEnclaveView_apply, encEnclaveViewFields, EnclaveRecord.toView]
    rw [List.map_cons, List.length_cons, encList_cons, List.length_append, length_delimit]
    nlinarith

private theorem length_encAttestSlots_enclaveViews_le {M k : ℕ} (hk : k ≤ M) {xs :
    List (List Bool × EnclaveRecord)} (hlen : xs.length ≤ k) (hxs : ∀ e ∈ xs, e.1.length ≤ M
    ∧ e.2.prog.length ≤ M ∧ e.2.epoch ≤ k) : (encList (encProd encBits encEnclaveView) (xs.map
    fun e => (e.1, e.2.toView))).length ≤ k * (10 * M + 16) + 1 :=
  (length_encAttestSlots_enclaveViews_aux fun _ he => ⟨(hxs _ he).1, (hxs _ he).2.1,
    (hxs _ he).2.2.trans hk⟩).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)

section
variable {M k L_pk L_sig : ℕ}

private abbrev SlotsStepOK (M k L_pk L_sig : ℕ) (p : AttestSlots)
    (res : Option AttestOutput × AttestSlots) : Prop := AttestSlotsBound M (k + 1) L_sig res.2 ∧
  (attestPartyPort.reply res.1).length ≤ 8 * L_pk + 4 * L_sig + 24 * M + 64 ∧
  (encAttestSlots res.2).length ≤ (encAttestSlots p).length + (64 * M + 96)

private theorem attestPartyReply_le_of16 {r : Option AttestOutput} {N : ℕ} (hr :
    (attestPartyPort.reply r).length ≤ 16 := by decide) (hN : 16 ≤ N := by omega) :
    (attestPartyPort.reply r).length ≤ N := hr.trans hN

private theorem attestSlots_stay16 {p : AttestSlots} {r : Option AttestOutput} (hinv :
    AttestSlotsBound M k L_sig p) (hr : (attestPartyPort.reply r).length ≤ 16 := by decide) :
    SlotsStepOK M k L_pk L_sig p (r, p) :=
  ⟨attestSlotsBound_mono (Nat.le_succ k) hinv, hr.trans (by omega), Nat.le_add_right _ _⟩

private theorem attestPartyReply_some_len (o : AttestOutput) :
    (attestPartyPort.reply (some o)).length = (encAttestOutput o).length + 1 := by
  enc_len [attestPartyPort, WordPort.party, attestIOPort, WordPort.ofDecoder]

private theorem attestSlots_stay_opt {α : Type} {p : AttestSlots} (o : Option α) (f : α →
    AttestOutput) (hinv : AttestSlotsBound M k L_sig p) (hf : ∀ a, o = some a → (encAttestOutput
    (f a)).length + 1 ≤ 8 * L_pk + 4 * L_sig + 24 * M + 64) : SlotsStepOK M k L_pk L_sig p (o.map f,
    p) := match o with
  | none => attestSlots_stay16 hinv (r := none)
  | some a => ⟨attestSlotsBound_mono (Nat.le_succ k) hinv,
      (attestPartyReply_some_len _).symm ▸ hf a rfl, Nat.le_add_right _ _⟩

private theorem attestSlots_setEnclave_ok {p : AttestSlots} (hinv : AttestSlotsBound M k L_sig p)
    (eid) (r : EnclaveRecord) (sb : Option SealedBlob) (rep) (hr : eid.length ≤ M ∧ r.prog.length
    ≤ M ∧ r.epoch ≤ k + 1) (he : (encProd encBits encEnclaveRecord (eid, r)).length ≤ 8 * M + 16)
    (hsb : ∀ b, sb = some b → (encSealedBlob b).length ≤ 8 * M + 8) (hrep : (attestPartyPort.reply
    rep).length ≤ 8 * L_pk + 4 * L_sig + 24 * M + 64) : SlotsStepOK M k L_pk L_sig p (rep,
    { p.setEnclave eid r with sealedBlobs := sb.toList ++ (p.setEnclave eid r).sealedBlobs }) := by
  have _ := length_encList_upsertAssoc_le (encProd encBits encEnclaveRecord) eid r p.enclaves
  refine ⟨⟨(upsertAssoc_length_le ..).trans (Nat.succ_le_succ hinv.enclaves_len), fun _ h =>
    (mem_upsertAssoc_cases h).elim (· ▸ hr) ((attestSlotsBound_mono (Nat.le_succ k) hinv).enclaves
      _), hinv.pendingAttest, hinv.quoteOut, hinv.pendingVerify⟩, hrep, ?_⟩
  cases sb with
  | none => enc_len [length_encAttestSlots, AttestSlots.setEnclave, Option.toList, List.nil_append]
  | some b =>
    have _ := hsb b rfl
    enc_len [length_encAttestSlots, AttestSlots.setEnclave, Option.toList, List.singleton_append]

section
variable (hk : k < M) (params : Option (List Bool × List Bool))
  (hpar : ∀ pk hk', params = some (pk, hk') → pk.length ≤ L_pk ∧ hk'.length ≤ L_pk)
include hk hpar

private theorem attestSlots_onHost_bounds {p} (x) (hq : (attestIOPort.query x).length ≤ M) (hinv :
    AttestSlotsBound M k L_sig p) : SlotsStepOK M k L_pk L_sig p (p.onHost true params x) := by
  have hm := attestSlotsBound_mono (Nat.le_succ k) hinv
  cases x with
  | keyGen =>
    dsimp only [SlotsStepOK, AttestSlots.onHost]
    split_ifs
    exacts [⟨{ hm with }, attestPartyReply_le_of16,
      by cases p.keyGenPending <;> enc_len [length_encAttestSlots]⟩, attestSlots_stay16 hinv]
  | pollParams => exact attestSlots_stay_opt params (fun q => .params q.1 q.2) hinv fun q hp =>
      (fun _ => by enc_len [encAttestOutput_apply, encAttestOutput_toSum]) (hpar q.1 q.2 hp)
  | install eid prog =>
    obtain ⟨h1, h2⟩ := length_install_query_le hq
    cases hget : p.getEnclave eid with
    | some _ => simpa only [AttestSlots.onHost, hget] using attestSlots_stay16 hinv
    | none => simpa only [AttestSlots.onHost, hget, Option.toList, List.nil_append] using
        (attestSlots_setEnclave_ok hinv eid { prog } none (some (.installed true)) ⟨h1, h2,
        Nat.zero_le _⟩ ((fun (_ : (encNat 0).length ≤ 4) => by enc_len [encEnclaveRecord_apply,
        encEnclaveRecordFields]) (by decide)) (fun _ => by simp) attestPartyReply_le_of16)
  | sealState eid payload =>
    obtain ⟨h1, h2⟩ := length_sealState_query_le hq
    cases hget : p.getEnclave eid with
    | none => simpa only [AttestSlots.onHost, hget] using attestSlots_stay16 hinv
    | some r =>
      have hr : r.prog.length ≤ M ∧ r.epoch ≤ k :=
        (hinv.enclaves _ (List.mem_of_lookup_eq_some hget)).2
      have _ := (length_encNat_le_self (r.epoch + 1)).trans (by omega : r.epoch + 1 ≤ M)
      have hbl : (encSealedBlob ⟨eid, r.prog, r.epoch + 1, payload⟩).length ≤ 8 * M + 8 := by
        enc_len [encSealedBlob_apply, encSealedBlobFields]
      simpa only [AttestSlots.onHost, hget, Option.toList, List.singleton_append] using
        (attestSlots_setEnclave_ok hinv eid { r with epoch := r.epoch + 1, sealed := some payload }
        (some _) _ ⟨h1, hr.1, Nat.succ_le_succ hr.2⟩ (by enc_len [encEnclaveRecord_apply,
        encEnclaveRecordFields]) (fun _ h => Option.some.inj h ▸ hbl) ((attestPartyReply_some_len
        _).symm ▸ by enc_len [encAttestOutput_apply, encAttestOutput_toSum]))
  | attest eid inp out =>
    have hq3 : 2 * eid.length + 2 * inp.length + out.length ≤ M := (by enc_len [attestIOPort,
      WordPort.ofDecoder, encAttestInput_apply, encAttestInput_toSum, encAttestInputPayload] :
      _ ≤ (attestIOPort.query (.attest eid inp out)).length).trans hq
    cases hget : p.getEnclave eid with
    | none => simpa only [AttestSlots.onHost, hget] using attestSlots_stay16 hinv
    | some r =>
      have hrp : r.prog.length ≤ M := (hinv.enclaves _ (List.mem_of_lookup_eq_some hget)).2.1
      have ⟨a, b, c⟩ : eid.length ≤ M ∧ inp.length ≤ M ∧ out.length ≤ M :=
        ⟨by omega, by omega, by omega⟩
      have _ := length_encQuoteClaim_le (stmt := ⟨eid, r.prog, inp, out⟩) a hrp b c
      simp only [AttestSlots.onHost, hget]
      split_ifs
      exacts [⟨⟨hm.enclaves_len, hm.enclaves, fun _ h => Option.some.inj h ▸ ⟨a, hrp, b, c⟩,
        (fun _ h => by cases h), hm.pendingVerify⟩, attestPartyReply_le_of16 (r := none),
        by enc_len [length_encAttestSlots]⟩, attestSlots_stay16 hinv]
  | pollQuote => exact attestSlots_stay_opt p.quoteOut .quote hinv fun _ hqo =>
      (fun _ => by enc_len [encAttestOutput_apply, encAttestOutput_toSum]) (hinv.quoteOut _ hqo)
  | unsealState eid blob =>
    have _ : blob.payload.length ≤ M := (by enc_len [attestIOPort, WordPort.ofDecoder,
      encAttestInput_apply, encAttestInput_toSum, encAttestInputPayload, encSealedBlob_apply,
      encSealedBlobFields] : _ ≤ (attestIOPort.query _).length).trans hq
    exact ⟨AttestSlots.onHost_unsealState_snd .. ▸ hm, by cases h : p.getEnclave eid <;>
      simp only [AttestSlots.onHost, h] <;> (try split_ifs) <;> enc_len [attestPartyPort,
        WordPort.party, attestIOPort, WordPort.ofDecoder, encAttestOutput_apply,
        encAttestOutput_toSum], AttestSlots.onHost_unsealState_snd .. ▸ Nat.le_add_right _ _⟩
  | verify _ _ _ _ | pollVerify => exact attestSlots_stay16 hinv

private theorem attestSlots_onInput_bounds {p} (i x) (hq : (attestIOPort.query x).length ≤ M)
    (hinv : AttestSlotsBound M k L_sig p) :
    SlotsStepOK M k L_pk L_sig p (p.onInput true params i x) := by
  by_cases hi : i = 0
  · simpa only [AttestSlots.onInput, hi, ↓reduceIte] using
      attestSlots_onHost_bounds hk params hpar x hq hinv
  · simp only [AttestSlots.onInput, hi, ↓reduceIte, AttestSlots.onVerifier]
    cases x with
    | verify pk hk' stmt quote =>
      have hvq : (encVerifyRequest ⟨pk, hk', stmt, quote⟩).length ≤ M := (by enc_len [attestIOPort,
        WordPort.ofDecoder, encAttestInput_apply, encAttestInput_toSum, encAttestInputPayload,
        encVerifyRequest_apply, encVerifyRequestFields] : _ ≤ (attestIOPort.query _).length).trans
        hq
      split_ifs
      exacts [⟨⟨(attestSlotsBound_mono (Nat.le_succ k) hinv).enclaves_len,
        (attestSlotsBound_mono (Nat.le_succ k) hinv).enclaves, hinv.pendingAttest, hinv.quoteOut,
        fun _ h => Option.some.inj h ▸ hvq⟩, attestPartyReply_le_of16 (r := none),
        by enc_len [length_encAttestSlots]⟩, attestSlots_stay16 hinv]
    | pollVerify => exact attestSlots_stay16 hinv (by rcases p.verifyOut with _ | _ | _ <;> decide)
    | _ => exact attestSlots_stay16 hinv

end

end

private theorem exists_attestKey_bound (S : WordSignatureScheme) : ∃ keyBound : ℕ → ℕ,
    ComputableInPolyTime keyBound encUnary encUnary ∧ ∀ κ keys, keys ∈ (ProbComp.eval (attestKeyGen
    S κ)).support → keys.pk.length ≤ keyBound κ ∧ keys.hk.length ≤ keyBound κ ∧
    keys.sk.length ≤ keyBound κ := by
  obtain ⟨ck, dk, hlenk⟩ := S.keyGen_ppt.length_le
  refine ⟨fun κ => ck * (κ + 1) ^ dk + κ, by fun_prop, fun κ keys hkeys => ?_⟩
  supp_cases hkeys [attestKeyGen] with ⟨⟨pk, sk⟩, hk0, hk, hhk, rfl⟩
  have h1 := hlenk κ (pk, sk) hk0
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply] at h1
  rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hhk
  dsimp only at h1 ⊢
  exact ⟨by omega, by omega, by omega⟩

private abbrev SigBoundOK (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (sigBound : ℕ → ℕ → ℕ) : Prop := ∀ L_k M (keys : AttestKeys) (stmt : QuoteClaim) sig,
  keys.hk.length ≤ L_k → keys.sk.length ≤ L_k → stmt.eid.length ≤ M → stmt.prog.length ≤ M →
  stmt.inp.length ≤ M → stmt.out.length ≤ M →
  sig ∈ (ProbComp.eval (attestSign S H keys.hk keys.sk stmt)).support → sig.length ≤ sigBound L_k M

private theorem exists_attestSign_bound (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool} (hH : ∃ ℓ : ℕ → ℕ, Cslib.PolynomiallyBounded ℓ ∧
      ∀ hk x, (H hk x).length ≤ ℓ (hk.length + x.length)) : ∃ sigBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) (encProd encUnary encUnary)
        encUnary ∧ (∀ L₁ L₂ M₁ M₂, L₁ ≤ L₂ → M₁ ≤ M₂ → sigBound L₁ M₁ ≤ sigBound L₂ M₂) ∧
      SigBoundOK S H sigBound := by
  obtain ⟨ℓ, hℓ, hHlen⟩ := hH
  obtain ⟨ch, dh, hch⟩ := Cslib.polynomiallyBounded_iff_le.mp hℓ
  obtain ⟨cs, ds, hlens⟩ := S.sign_ppt.length_le
  let sigBound (L_k M : ℕ) := cs * (2 * L_k + 2 * (ch * (L_k + 3 * M + 2) ^ dh) + 3 * M + 4) ^ ds
  refine ⟨sigBound, by realize_ppt [sigBound], fun _ _ _ _ _ _ => ?_,
    fun L_k M keys stmt sig hhk hsk h1 h2 h3 h4 hsig => ?_⟩
  · dsimp only [sigBound]
    gcongr
  have _ : (measure H keys.hk stmt.eid stmt.prog).length ≤ ch * (L_k + 3 * M + 2) ^ dh :=
    (hHlen keys.hk _).trans ((hch _).trans (Nat.mul_le_mul_left ch (Nat.pow_le_pow_left
      (by enc_len) dh)))
  have hm : (quoteMsg H keys.hk stmt).length ≤ 2 * (ch * (L_k + 3 * M + 2) ^ dh) + 3 * M + 2 := by
    enc_len [quoteMsg, encQuotePayload]
  exact (hlens (keys.sk, quoteMsg H keys.hk stmt) sig hsig).trans (Nat.mul_le_mul_left cs
    (Nat.pow_le_pow_left (by
      simp only [length_encProd, encBits_apply]
      omega) ds))

/-! ### Minimal `ProtocolCap` theorems -/

private dec_structure encAttestState decAttestState : AttestState where
  toAttestSlots : attestSlotsDecoder,
  platformCorrupt : Decoder.bool,
  params : (Decoder.option decAttestPubKey),
  quoteLog : (Decoder.list (decQuoteClaim.pair Decoder.bits)),
  verifyTable : (Decoder.list (Decoder.bool.pair decVerifyRequest))

private abbrev PiPlatFull := AttestSlots × AttestKeys × Bool
private abbrev encPiPlatFull : PiPlatFull ↪ List Bool :=
  encProd encAttestSlots (encProd encAttestKeys encBool)
private abbrev decPiPlatFull : Decoder encPiPlatFull :=
  attestSlotsDecoder.pair (decAttestKeys.pair Decoder.bool)

private theorem length_encPiPlatFull (st : PiPlatFull) : (encPiPlatFull st).length = 2 *
    (encAttestSlots st.1).length + 2 * (encAttestKeys st.2.1).length + (encBool st.2.2).length +
    2 := by
  rw [encPiPlatFull, length_encProd, length_encProd]
  omega

private abbrev IdealFull := AttestKeys × AttestState
private abbrev encIdealFull : IdealFull ↪ List Bool := encProd encAttestKeys encAttestState
private abbrev decIdealFull : Decoder encIdealFull := decAttestKeys.pair decAttestState

private theorem length_encAttestState (s : AttestState) : (encAttestState s).length = 2 *
    (encAttestSlots s.toAttestSlots).length + 2 * (encBool s.platformCorrupt).length + 2 *
    (encOption encAttestPubKey s.params).length + 2 * (encList (encProd encQuoteClaim encBits)
    s.quoteLog).length + (encList (encProd encBool encVerifyRequest) s.verifyTable).length +
    4 := by
  obtain ⟨_, _, _, _, _⟩ := s
  enc_len [encAttestState_apply, encAttestStateFields]

private structure AttestStateBound (M k : ℕ) (s : AttestState) : Prop where
  slots : AttestSlotsBound M k M s.toAttestSlots
  params : ∀ pk hk, s.params = some (pk, hk) → pk.length ≤ M ∧ hk.length ≤ M

section
variable {M k : ℕ}

private theorem length_encEnclaveViews_le {M k L_sig : ℕ} (hk : k ≤ M) {p : AttestSlots} (hs :
    AttestSlotsBound M k L_sig p) : (encList (encProd encBits encEnclaveView)
    p.enclaveViews).length ≤ 10 * M ^ 2 + 16 * M + 2 :=
  (length_encAttestSlots_enclaveViews_le hk hs.enclaves_len hs.enclaves).trans (by
    have := (Nat.mul_le_mul_right (10 * M + 16) hk).trans_eq (show M * (10 * M + 16) = 10 * M ^ 2
      + 16 * M by ring)
    omega)

private theorem fplatQuote_backdoor_reply_bounds {M k L_sig : ℕ} (hk : k < M) (b : AttestBackQ)
    (s : AttestState) (hs : AttestSlotsBound M k L_sig s.toAttestSlots) :
    (attestIdealNetPort.reply (.inr (fplatQuoteOnBackdoor b s).1)).length ≤ 20 * M ^ 2 + 64 * M +
    128 := by
  have h16 : (attestIdealNetPort.reply (.inr .ack)).length ≤ 16 := by decide
  cases b with
  | pollKeyGen => simpa only [fplatQuoteOnBackdoor] using
      (by cases s.keyGenPending <;> decide : (attestIdealNetPort.reply
        (.inr (.keyGenPending s.keyGenPending))).length ≤ 16).trans (by omega)
  | deliverKeyGen | deliverQuote | deliverVerify =>
    simpa only [fplatQuoteOnBackdoor] using h16.trans (by omega)
  | listEnclaves =>
    have _ := length_encEnclaveViews_le (Nat.le_of_lt hk) hs
    enc_len [fplatQuoteOnBackdoor, attestIdealNetPort, WordPort.sum, attestBackPort,
      WordPort.ofDecoder, encAttestBackR_apply, encAttestBackR_toSum]
  | pollAttest =>
    dsimp only [fplatQuoteOnBackdoor]
    cases hpa : s.pendingAttest with
    | none => exact (by decide : (attestIdealNetPort.reply (.inr (.attestPending none))).length ≤
        16).trans (by omega)
    | some stmt =>
      obtain ⟨h1, h2, h3, h4⟩ := hs.pendingAttest stmt hpa
      have _ := length_encQuoteClaim_le h1 h2 h3 h4
      enc_len [attestIdealNetPort, WordPort.sum, attestBackPort, WordPort.ofDecoder,
        encAttestBackR_apply, encAttestBackR_toSum]
  | pollVerify =>
    dsimp only [fplatQuoteOnBackdoor]
    cases hpv : s.pendingVerify with
    | none => exact (by decide : (attestIdealNetPort.reply (.inr (.verifyPending none))).length ≤
        16).trans (by omega)
    | some req =>
      have _ := hs.pendingVerify req hpv
      enc_len [fplatQuoteOnBackdoor, hpv, attestIdealNetPort, WordPort.sum, attestBackPort,
        WordPort.ofDecoder, encAttestBackR_apply, encAttestBackR_toSum]

private theorem fplatQuote_backdoor_state_bounds {M k : ℕ} (b : AttestBackQ) (s : AttestState)
    (hs : AttestStateBound M k s) (hq : (attestIdealIface.request (.inr (.inr b))).length ≤ M) :
    AttestStateBound M (k + 1) (fplatQuoteOnBackdoor b s).2 := by
  have hstay : AttestStateBound M (k + 1) s :=
    ⟨attestSlotsBound_mono (Nat.le_succ k) hs.slots, hs.params⟩
  have hqm : (encAttestBackQ b).length + 1 ≤ M := by
    simpa only [attestIdealIface, WordInterface.exec, WordInterface.sum, WordInterface.net,
      attestIdealNetPort, WordPort.sum, attestBackPort, WordPort.ofDecoder, Sum.elim_inr,
      encSum_inr, List.length_cons] using hq
  cases b with
  | pollKeyGen | listEnclaves | pollAttest | pollVerify => exact hstay
  | deliverKeyGen pk hk' =>
    have _ : 2 * pk.length + hk'.length ≤ (encAttestBackQ (.deliverKeyGen pk hk')).length + 1 := by
      enc_len [encAttestBackQ_apply, encAttestBackQ_toSum]
    dsimp only [fplatQuoteOnBackdoor]
    split_ifs
    · exact ⟨⟨hs.slots.enclaves_len.trans (Nat.le_succ k), hstay.slots.enclaves,
        hs.slots.pendingAttest, hs.slots.quoteOut, hs.slots.pendingVerify⟩, fun _ _ h =>
          let ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj h)
          ⟨e1 ▸ by omega, e2 ▸ by omega⟩⟩
    · exact hstay
  | deliverQuote sig =>
    have _ : sig.length ≤ (encAttestBackQ (.deliverQuote sig)).length := by
      enc_len [encAttestBackQ_apply, encAttestBackQ_toSum]
    cases hpa : s.pendingAttest <;> simp only [fplatQuoteOnBackdoor, hpa]
    exacts [hstay, by
      split_ifs
      exacts [⟨attestSlotsBound_tickAttest hs.slots (by omega), hs.params⟩, hstay]]
  | deliverVerify ok =>
    cases hv : s.pendingVerify <;> simp only [fplatQuoteOnBackdoor, hv]
    exacts [hstay, ⟨attestSlotsBound_tickVerify hs.slots, hs.params⟩]

private theorem fplatQuote_handle_party_eq (C : Finset (Fin 2)) (κ : ℕ) (i : Fin 2)
    (x : AttestInput) (s : AttestState) : (i ∈ C → ((corruptRouter C (fplatQuote.toProtocol κ
    C)).handle (.inl (i, x))).run s = Pure.pure (none, s)) ∧ (i ∉ C → ((corruptRouter C
    (fplatQuote.toProtocol κ C)).handle (.inl (i, x))).run s = Pure.pure ((fplatQuoteOnInput i x
    s).1, (fplatQuoteOnInput i x s).2)) ∧ (i ∈ C → ((corruptRouter C (fplatQuote.toProtocol κ
    C)).handle (.inr (.inl (i, x)))).run s = Pure.pure (.inl (fplatQuoteOnInput i x s).1,
    (fplatQuoteOnInput i x s).2)) ∧ (i ∉ C → ((corruptRouter C (fplatQuote.toProtocol κ C)).handle
    (.inr (.inl (i, x)))).run s = Pure.pure (.inl none, s)) ∧ ∀ bq, ((corruptRouter C
    (fplatQuote.toProtocol κ C)).handle (.inr (.inr bq))).run s = Pure.pure (.inr
    (fplatQuoteOnBackdoor bq s).1, (fplatQuoteOnBackdoor bq s).2) := by
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_, fun hi => ?_, fun _ => ?_⟩
  all_goals try uc_norm [corruptRouter, routeNet, hi, ↓reduceIte, IdealFunctionality.toProtocol,
    fplatQuote, fplatQuoteWith, fplatQuoteOnInput, StateT.run]
  uc_norm [corruptRouter, routeNet, IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith,
    StateT.run]

private theorem fplatQuote_party_step_bounds {M k L_k L_sig : ℕ} (hk : k < M) (C : Finset (Fin 2))
    (κ : ℕ) (i : Fin 2) (x : AttestInput) (s : AttestState)
    (hslots : AttestSlotsBound M k L_sig s.toAttestSlots)
    (hpar : ∀ pk hk', s.params = some (pk, hk') → pk.length ≤ L_k ∧ hk'.length ≤ L_k)
    (hq : (attestPartyPort.query (i, x)).length ≤ M) :
    (∃ o s', ((corruptRouter C (fplatQuote.toProtocol κ C)).handle (.inl (i, x))).run s =
      pure (o, s') ∧ (attestPartyPort.reply o).length ≤ 8 * L_k + 4 * L_sig + 24 * M + 64 ∧
      AttestSlotsBound M (k + 1) L_sig s'.toAttestSlots ∧ s'.params = s.params) ∧
    (∃ o s', ((corruptRouter C (fplatQuote.toProtocol κ C)).handle (.inr (.inl (i, x)))).run s =
      pure (.inl o, s') ∧ (attestIdealNetPort.reply (.inl o)).length ≤
      8 * L_k + 4 * L_sig + 24 * M + 65 ∧ AttestSlotsBound M (k + 1) L_sig s'.toAttestSlots ∧
      s'.params = s.params) := by
  have h16 : (attestPartyPort.reply none).length ≤ 16 ∧ (attestIdealNetPort.reply (.inl (none :
      Option AttestOutput))).length ≤ 16 := by decide
  have hstay := attestSlotsBound_mono (Nat.le_succ k) hslots
  have h := attestSlots_onInput_bounds hk s.params hpar i x
    ((length_attestIOPort_le_party (i, x)).trans hq) hslots
  by_cases hi : i ∈ C
  exacts [⟨⟨none, s, (fplatQuote_handle_party_eq C κ i x s).1 hi, h16.1.trans (by omega), hstay,
    rfl⟩, ⟨_, _, (fplatQuote_handle_party_eq C κ i x s).2.2.1 hi,
    (Nat.add_le_add_right h.2.1 1).trans (by omega), h.1, rfl⟩⟩,
    ⟨⟨_, _, (fplatQuote_handle_party_eq C κ i x s).2.1 hi, h.2.1, h.1, rfl⟩,
    ⟨none, s, (fplatQuote_handle_party_eq C κ i x s).2.2.2.1 hi, h16.2.trans (by omega), hstay,
    rfl⟩⟩]

end

/-- Minimal-hypothesis ideal `Computational.ProtocolCap` for `fplatQuote.toProtocol` against any
`AdversaryRequestCostBounded` adversary and `HasPolyRequestCost` environment (requiring no `S`, `H`,
`A.IsPPT`, `Z.IsPPT`, or `SteadyAdversaryAdmissible`; `#10521`). -/
theorem protocolCap_fplatQuote {Q R : Type} (control : WordPort Q R) {A : ExecAdversary 2
    AttestInput AttestOutput AttestBackQ AttestBackR Q R} (hACost : AdversaryRequestCostBounded
    attestIdealNetPort control A) (C : Finset (Fin 2)) (Z : Environment 2 AttestInput AttestOutput
    Q R) (hZ : HasPolyRequestCost attestPartyPort control Z) : Computational.ProtocolCap
    attestPartyPort attestBackPort fplatQuote.toProtocol A C Z := by
  obtain ⟨B, _, hAbs⟩ :=
    hasPolyRequestCost_absorbAdversary attestPartyPort attestIdealNetPort control hACost C Z hZ
  refine ⟨fun e => 20 * (B (e.secParam, e.aux)) ^ 2 + 64 * B (e.secParam, e.aux) + 128,
    by realize_ppt, fun e _ oracle sO s0 hs0 => ?_⟩
  let M := B (e.secParam, e.aux)
  have hrec {α : Type} {prog : ProbOracleComp _ α} {m : ℕ} (hm : OracleComp.IsCostBounded
      attestIdealIface.requestCost prog m) (hmB : m ≤ M) (s : AttestState)
      (hs : AttestStateBound M (M - m) s) : RepliesFitOn (corruptRouter C (fplatQuote.toProtocol
      e.secParam C)) WordInterface.empty attestIdealIface e.replyBound (20 * M ^ 2 + 64 * M + 128)
      oracle prog s sO := by
    induction hm generalizing s with
    | pure a _ => exact .pure a _ _
    | liftBind op cont r _ ih =>
      cases op with
      | inl _ => exact .coin fun u => ih u hmB s hs
      | inr q =>
        change r + ((attestIdealIface.request q).length + 1) ≤ M at hmB
        have hsl := attestSlotsBound_mono (by omega : M - (r + ((attestIdealIface.request
          q).length + 1)) ≤ M - r - ((attestIdealIface.request q).length + 1)) hs.slots
        have hstep {y : _ × AttestState} (hy : ((corruptRouter C (fplatQuote.toProtocol e.secParam
            C)).handle q).run s = pure y) (hrep : (attestIdealIface.reply q y.1).length ≤ 20 *
            M ^ 2 + 64 * M + 128) (hs' : AttestStateBound M (M - r - ((attestIdealIface.request
            q).length + 1) + 1) y.2) :=
          RepliesFitOn.query_of_run_eq_pure (m := corruptRouter C (fplatQuote.toProtocol e.secParam
            C)) (iE := attestIdealIface) q s y.2 hy hrep
            (ih y.1 (by omega) y.2 ⟨attestSlotsBound_mono (by omega) hs'.slots, hs'.params⟩)
        rcases q with ⟨i, x⟩ | (⟨i, x⟩ | b)
        · change r + ((attestPartyPort.query (i, x)).length + 1) ≤ M at hmB
          obtain ⟨_, _, hy, hrep, hs', hp'⟩ := (fplatQuote_party_step_bounds (by omega) C
            e.secParam i x s hsl hs.params (by omega)).1
          exact hstep hy (hrep.trans (by omega)) ⟨hs', hp' ▸ hs.params⟩
        · have : (attestPartyPort.query (i, x)).length ≤
              (attestIdealIface.request (.inr (.inl (i, x)))).length := by
            simp [attestIdealIface, WordInterface.exec, WordInterface.sum, WordInterface.net,
              attestIdealNetPort, WordPort.sum]
          obtain ⟨_, _, hy, hrep, hs', hp'⟩ := (fplatQuote_party_step_bounds (by omega) C
            e.secParam i x s hsl hs.params (by omega)).2
          exact hstep hy (hrep.trans (by omega)) ⟨hs', hp' ▸ hs.params⟩
        · exact hstep ((fplatQuote_handle_party_eq C e.secParam 0 .keyGen s).2.2.2.2 b)
            (fplatQuote_backdoor_reply_bounds (by omega) b s hsl)
            (fplatQuote_backdoor_state_bounds b s ⟨hsl, hs.params⟩ (by omega))
  obtain rfl : s0 = { platformCorrupt := decide ((0 : Fin 2) ∈ C) } :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  exact hrec (hAbs e.secParam e.aux) le_rfl _ ⟨Nat.sub_self _ ▸ attestSlotsBound_default _ _,
    fun _ _ h => by cases h⟩

private abbrev AttestIdealProg := ProbOracleComp (execSpec 2 AttestInput AttestOutput
  (RoutedNetQ 2 AttestInput AttestBackQ) (RoutedNetR AttestOutput AttestBackR))
private abbrev AttestRealProg := ProbOracleComp (execSpec 2 AttestInput AttestOutput
  (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR))
private abbrev AttestExecSpec := execSpec 2 AttestInput AttestOutput
  (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR)
private abbrev AttestExecHandle (St : Type) :=
  ∀ q, StateT St (ProbOracleComp OracleSpec.empty) (AttestExecSpec q)

private structure PiPlatInv (M L_pk L_sig k : ℕ) (st : PiPlatFull) : Prop where
  slots : AttestSlotsBound M k L_sig st.1
  keys : st.2.1.pk.length ≤ L_pk ∧ st.2.1.hk.length ≤ L_pk ∧ st.2.1.sk.length ≤ L_pk

private theorem piPlat_handle_party_eq (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2)) (κ : ℕ) (i : Fin 2)
    (x : AttestInput) (st : PiPlatFull) :
    let r := st.1.onInput true (if st.2.2 then some (st.2.1.pk, st.2.1.hk) else none) i x
    (i ∈ C → ((corruptRouter C (piPlatQuote S H κ C)).handle (.inl (i, x))).run st =
      pure (none, st)) ∧
    (i ∉ C → ((corruptRouter C (piPlatQuote S H κ C)).handle (.inl (i, x))).run st =
      pure (r.1, (r.2, st.2))) ∧
    (i ∈ C → ((corruptRouter C (piPlatQuote S H κ C)).handle (.inr (.inl (i, x)))).run st =
      pure (.inl r.1, (r.2, st.2))) ∧
    (i ∉ C → ((corruptRouter C (piPlatQuote S H κ C)).handle (.inr (.inl (i, x)))).run st =
      pure (.inl none, st)) := by
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_, fun hi => ?_⟩ <;> uc_norm [corruptRouter,
    routeNet, hi, ↓reduceIte, piPlatQuote, HybridFunctionality.close, HybridFunctionality.toMachine,
    Machine.comp, attestHybrid, attestResource, StateT.run]

private def piPlatTick (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (C :
    Finset (Fin 2)) (t : AttestNetQ) (st : PiPlatFull) : ProbComp (AttestNetR × PiPlatFull) :=
  match t with
  | .tickKeyGen => if st.1.keyGenPending then
      pure (.ack, (if !st.2.2 then { st.1 with keyGenPending := false } else st.1, (st.2.1, true)))
    else pure (.ack, st)
  | .getSecretKey => pure (.secretKey (if (0 : Fin 2) ∈ C then some st.2.1.sk else none), st)
  | .listEnclaves => pure (.enclaveList st.1.enclaveViews, st)
  | .tickAttest => match st.1.pendingAttest with
    | some stmt => if st.2.2 then do
        let sig ← attestSign S H st.2.1.hk st.2.1.sk stmt
        return (.ack, ({ st.1 with pendingAttest := none, quoteOut := some sig }, st.2))
      else pure (.ack, st)
    | none => pure (.ack, st)
  | .tickVerify => match st.1.pendingVerify with
    | some req =>
      let v := attestVerify S H req.hk req.pk req.stmt req.quote
      pure (.ack, ({ st.1 with pendingVerify := none, verifyOut := some v }, st.2))
    | none => pure (.ack, st)

private theorem piPlat_handle_inr_inr (S : WordSignatureScheme) (H : List Bool → List Bool → List
    Bool) (C : Finset (Fin 2)) (κ : ℕ) (t : AttestNetQ) (st : PiPlatFull) : ((corruptRouter C
    (piPlatQuote S H κ C)).handle (.inr (.inr t))).run st = (fun p => (.inr p.1, p.2)) <$>
    ProbOracleComp.sample (piPlatTick S H C t st) := by
  rw [show ((corruptRouter C (piPlatQuote S H κ C)).handle (.inr (.inr t))).run st = (fun p =>
    (.inr p.1, p.2)) <$> ((piPlatQuote S H κ C).handle (.inr t)).run st by uc_norm
    [corruptRouter, routeNet]]
  rcases st with ⟨slots, keys, reg⟩
  cases t with
  | tickKeyGen => cases hkg : slots.keyGenPending <;> cases reg <;> uc_norm [piPlatQuote,
      HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, attestHybrid,
      attestResource, piPlatTick, StateT.run, hkg, Bool.false_eq_true, Bool.not_false,
      Bool.not_true, ↓reduceIte, Equiv.prodAssoc_apply]
  | getSecretKey | listEnclaves => uc_norm [piPlatQuote, HybridFunctionality.close,
      HybridFunctionality.toMachine, Machine.comp, attestHybrid, attestResource, piPlatTick,
      StateT.run, Equiv.prodAssoc_apply]
  | tickAttest => cases hpa : slots.pendingAttest <;> cases reg <;> uc_norm [piPlatQuote,
      HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, attestHybrid,
      attestResource, piPlatTick, StateT.run, hpa, Bool.false_eq_true, ↓reduceIte,
      Equiv.prodAssoc_apply]
  | tickVerify => cases hpv : slots.pendingVerify <;> uc_norm [piPlatQuote,
      HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, attestHybrid,
      attestResource, piPlatTick, StateT.run, hpv, Equiv.prodAssoc_apply]

section
variable (S : WordSignatureScheme) {H : List Bool → List Bool → List Bool}
  {sigBound : ℕ → ℕ → ℕ} {M L_pk k : ℕ}

private abbrev ExecStepOK {St : Type} (Inv : ℕ → St → Prop) (encSt : St ↪ List Bool) (M L_k L_sig
    k len : ℕ) (st st' : St) : Prop :=
  len ≤ 20 * M ^ 2 + 8 * L_k + 4 * L_sig + 64 * M + 128 ∧ Inv (k + 1) st' ∧
    (encSt st').length ≤ (encSt st).length + (160 * M + 16 * L_k + 16 * L_sig + 256)

private theorem execStepOK_stay {St : Type} {Inv : ℕ → St → Prop} {encSt : St ↪ List Bool} {M L_k
    L_sig k : ℕ} {st : St} (hinv : Inv (k + 1) st) : ExecStepOK Inv encSt M L_k L_sig k
    (attestRealNetPort.reply (.inr .ack)).length st st :=
  ⟨(by decide : (attestRealNetPort.reply (.inr .ack)).length ≤ 16).trans (by omega), hinv,
    Nat.le_add_right _ _⟩

private theorem piPlat_tickKeyGen_bounds (C : Finset (Fin 2)) (st : PiPlatFull) (hst : PiPlatInv M
    L_pk (sigBound L_pk M) k st) {nr : AttestNetR} {st' : PiPlatFull} (hmem : (nr, st') ∈
    (ProbComp.eval (piPlatTick S H C .tickKeyGen st)).support) : ExecStepOK (PiPlatInv M L_pk
    (sigBound L_pk M)) encPiPlatFull M L_pk (sigBound L_pk M) k (attestRealNetPort.reply
    (.inr nr)).length st st' := by
  have hstay : PiPlatInv M L_pk (sigBound L_pk M) (k + 1) st :=
    ⟨attestSlotsBound_mono (Nat.le_succ k) hst.slots, hst.keys⟩
  dsimp only [piPlatTick] at hmem
  cases hkg : st.1.keyGenPending <;> cases hreg : st.2.2 <;> simp only [hkg, hreg,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem <;> obtain ⟨rfl, rfl⟩ := hmem
  · exact execStepOK_stay hstay
  · exact execStepOK_stay hstay
  · exact ⟨(by decide : (attestRealNetPort.reply (.inr .ack)).length ≤ 16).trans (by omega),
      ⟨⟨hst.slots.enclaves_len.trans (Nat.le_succ k), hstay.slots.enclaves,
        hst.slots.pendingAttest, hst.slots.quoteOut, hst.slots.pendingVerify⟩, hst.keys⟩,
      by enc_len [length_encPiPlatFull, length_encAttestSlots]⟩
  · rw [show (st.1, (st.2.1, true)) = st from Prod.ext rfl (Prod.ext rfl hreg.symm)]
    exact execStepOK_stay hstay

private theorem piPlat_tick_quote_bounds (hsig : SigBoundOK S H sigBound) (C : Finset (Fin 2))
    (t : AttestNetQ) (ht : t = .tickAttest ∨ t = .tickVerify) (st : PiPlatFull) (hst : PiPlatInv M
    L_pk (sigBound L_pk M) k st) {nr : AttestNetR} {st' : PiPlatFull} (hmem : (nr, st') ∈
    (ProbComp.eval (piPlatTick S H C t st)).support) : ExecStepOK (PiPlatInv M L_pk (sigBound L_pk
    M)) encPiPlatFull M L_pk (sigBound L_pk M) k (attestRealNetPort.reply (.inr nr)).length st st'
    := by
  have hack : (attestRealNetPort.reply (.inr .ack)).length ≤ 16 := by decide
  have hstay : PiPlatInv M L_pk (sigBound L_pk M) (k + 1) st :=
    ⟨attestSlotsBound_mono (Nat.le_succ k) hst.slots, hst.keys⟩
  rcases ht with rfl | rfl <;> dsimp only [piPlatTick] at hmem
  · cases hpa : st.1.pendingAttest <;> simp only [hpa] at hmem
    · supp_cases hmem
      exact execStepOK_stay hstay
    · split_ifs at hmem
      · obtain ⟨sig, hsig', rfl, rfl⟩ := by simpa [ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] using hmem
        obtain ⟨h1, h2, h3, h4⟩ := hst.slots.pendingAttest _ hpa
        have hsb := hsig L_pk M st.2.1 _ sig hst.keys.2.1 hst.keys.2.2 h1 h2 h3 h4 hsig'
        have _ := length_encQuoteClaim_le h1 h2 h3 h4
        exact ⟨hack.trans (by omega), ⟨attestSlotsBound_tickAttest hst.slots hsb, hst.keys⟩,
          by enc_len [length_encPiPlatFull, length_encAttestSlots]⟩
      · supp_cases hmem
        exact execStepOK_stay hstay
  · cases hpv : st.1.pendingVerify with
    | none =>
      rcases by simpa [hpv, ProbComp.eval_pure] using hmem with ⟨rfl, rfl⟩
      exact execStepOK_stay hstay
    | some req =>
      rcases by simpa [hpv, ProbComp.eval_pure] using hmem with ⟨rfl, rfl⟩
      have _ := hst.slots.pendingVerify _ hpv
      exact ⟨hack.trans (by omega), ⟨attestSlotsBound_tickVerify hst.slots, hst.keys⟩,
        by enc_len [length_encPiPlatFull, length_encAttestSlots]⟩

private theorem attestExec_partyStepOK {St : Type} {Inv : ℕ → St → Prop} {encSt : St ↪ List Bool}
    {M L_k L_sig k : ℕ} {st st' : St} {r1 : Option AttestOutput} {slots slots' : AttestSlots}
    {res : Option AttestOutput × AttestSlots} (h1 : r1 = res.1) (h2 : slots' = res.2) (hs2 :
    (attestPartyPort.reply res.1).length ≤ 8 * L_k + 4 * L_sig + 24 * M + 64) (hs3 :
    (encAttestSlots res.2).length ≤ (encAttestSlots slots).length + (64 * M + 96)) (hinv :
    Inv (k + 1) st') (hlen : (encSt st').length ≤ (encSt st).length + 2 * ((encAttestSlots
    slots').length - (encAttestSlots slots).length)) (net : Bool) : ExecStepOK Inv encSt M L_k
    L_sig k (if net then (attestRealNetPort.reply (.inl r1)).length else (attestPartyPort.reply
    r1).length) st st' := by
  subst h1 h2
  have hnet : (attestRealNetPort.reply (.inl res.1)).length =
      (attestPartyPort.reply res.1).length + 1 := rfl
  cases net <;> simp only [↓reduceIte, Bool.false_eq_true, hnet] <;>
    exact ⟨by omega, hinv, by omega⟩

private theorem attestExec_step_of_parts {St : Type} {encSt : St ↪ List Bool} (Inv : ℕ → St → Prop)
    (slotsOf : St → AttestSlots) (paramsOf : St → Option (List Bool × List Bool)) (skOf : St →
    List Bool) (onParty : Bool → (Fin 2 × AttestInput) → St → Option AttestOutput × St) (tick :
    AttestNetQ → St → ProbComp (AttestNetR × St)) (handle : ∀ q, StateT St (ProbOracleComp
    OracleSpec.empty) (execSpec 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
    (RoutedNetR AttestOutput AttestNetR) q)) {M L_k L_sig k : ℕ} (hk : k < M) (C : Finset (Fin 2))
    (st : St) (hSlots : AttestSlotsBound M k L_sig (slotsOf st)) (hPar : ∀ pk hk', paramsOf st =
    some (pk, hk') → pk.length ≤ L_k ∧ hk'.length ≤ L_k) (hSk : (skOf st).length ≤ L_k) (hStay :
    Inv (k + 1) st) (hinlMem : ∀ {i x}, i ∈ C → (handle (.inl (i, x))).run st = pure (none, st))
    (hinlNot : ∀ {i x}, i ∉ C → (handle (.inl (i, x))).run st = pure (onParty false (i, x) st))
    (hinrInl : ∀ {i x}, (handle (.inr (.inl (i, x)))).run st = if i ∈ C then (fun r => pure
      (.inl r.1, r.2)) (onParty true (i, x) st) else pure (.inl none, st)) (hinrInr : ∀ t, (handle
      (.inr (.inr t))).run st = (fun p => (.inr p.1, p.2)) <$> ProbOracleComp.sample (tick t st))
    (hParty : ∀ fc i x, let r := onParty fc (i, x) st; r.1 = ((slotsOf st).onInput true
      (paramsOf st) i x).1 ∧ slotsOf r.2 = ((slotsOf st).onInput true (paramsOf st) i x).2 ∧
      (AttestSlotsBound M (k + 1) L_sig (slotsOf r.2) → Inv (k + 1) r.2) ∧ (encSt r.2).length ≤
      (encSt st).length + 2 * ((encAttestSlots (slotsOf r.2)).length - (encAttestSlots
      (slotsOf st)).length)) (hTick : ∀ t nr st', (nr, st') ∈ (ProbComp.eval (tick t st)).support
      → (t = .getSecretKey → nr = .secretKey (if (0 : Fin 2) ∈ C then some (skOf st) else none)
      ∧ st' = st) ∧ (t = .listEnclaves → nr = .enclaveList (slotsOf st).enclaveViews ∧ st' = st)
      ∧ ((t = .tickKeyGen ∨ t = .tickAttest ∨ t = .tickVerify) → ExecStepOK Inv encSt M L_k L_sig
      k (attestRealNetPort.reply (.inr nr)).length st st')) {q} (hq : (attestExecIface.request
      q).length ≤ M) {y} (hy : y ∈ (Machine.closeEval ((handle q).run st)).support) :
    ExecStepOK Inv encSt M L_k L_sig k (attestExecIface.reply q y.1).length st y.2 := by
  dsimp only [attestExecIface, WordInterface.exec, WordInterface.sum, WordInterface.net] at hq ⊢
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | t)
  · by_cases hi : i ∈ C
    · cases Machine.mem_support_closeEval_pure.mp (hinlMem hi ▸ hy)
      exact ⟨(by decide : (attestPartyPort.reply none).length ≤ 16).trans (by omega),
        hStay, Nat.le_add_right _ _⟩
    · cases Machine.mem_support_closeEval_pure.mp (hinlNot hi ▸ hy)
      have hs := attestSlots_onInput_bounds (L_pk := L_k) hk (paramsOf st) hPar i x
        ((length_attestIOPort_le_party (i, x)).trans hq) hSlots
      obtain ⟨hp1, hp2, hpInv, hpLen⟩ := hParty false i x
      exact attestExec_partyStepOK hp1 hp2 hs.2.1 hs.2.2 (hpInv (hp2 ▸ hs.1)) hpLen false
  · have hr := hinrInl (i := i) (x := x)
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hr <;>
      cases Machine.mem_support_closeEval_pure.mp (hr ▸ hy)
    · have hs := attestSlots_onInput_bounds (L_pk := L_k) hk (paramsOf st) hPar i x
        ((length_attestIOPort_le_realNet (i, x)).trans hq) hSlots
      obtain ⟨hp1, hp2, hpInv, hpLen⟩ := hParty true i x
      exact attestExec_partyStepOK hp1 hp2 hs.2.1 hs.2.2 (hpInv (hp2 ▸ hs.1)) hpLen true
    · exact ⟨(by decide : (attestRealNetPort.reply (.inl (none : Option AttestOutput))).length ≤
        16).trans (by omega), hStay, Nat.le_add_right _ _⟩
  · obtain ⟨⟨nr, st'⟩, hmem, hyEq⟩ := (PMF.mem_support_map_iff _ _ _).mp (((congrArg
      Machine.closeEval (hinrInr t)).trans ((Machine.closeEval_map _ _).trans
      (congrArg (PMF.map _) (Machine.closeEval_sample _)))) ▸ hy)
    cases hyEq
    have ht := hTick t nr st' hmem
    cases t with
    | getSecretKey =>
      obtain ⟨hnr, hst'⟩ := ht.1 rfl
      rw [hnr, hst']
      exact ⟨(attestRealNet_secretKey_le C (skOf st) hSk).trans (by omega),
        hStay, Nat.le_add_right _ _⟩
    | listEnclaves =>
      obtain ⟨hnr, hst'⟩ := ht.2.1 rfl
      have _ := length_encEnclaveViews_le (Nat.le_of_lt hk) hSlots
      have _ := attestRealNet_enclaveList_le (slotsOf st).enclaveViews
      rw [hnr, hst']
      exact ⟨by
        dsimp only [attestExecIface, WordInterface.exec, WordInterface.sum, WordInterface.net]
        omega, hStay, Nat.le_add_right _ _⟩
    | tickKeyGen | tickAttest | tickVerify => exact ht.2.2 (by simp)

private theorem piPlat_step_bounds (hsig : SigBoundOK S H sigBound) (hk : k < M) (C : Finset (Fin
    2)) (κ : ℕ) (q : (Fin 2 × AttestInput) ⊕ RoutedNetQ 2 AttestInput AttestNetQ) (st : PiPlatFull)
    (hst : PiPlatInv M L_pk (sigBound L_pk M) k st) (hq : (attestExecIface.request q).length ≤ M) :
    ∀ y ∈ (Machine.closeEval (((corruptRouter C (piPlatQuote S H κ C)).handle q).run st)).support,
      ExecStepOK (PiPlatInv M L_pk (sigBound L_pk M)) encPiPlatFull M L_pk (sigBound L_pk M) k
        (attestExecIface.reply q y.1).length st y.2 :=
  fun _ hy => attestExec_step_of_parts (PiPlatInv M L_pk (sigBound L_pk M)) (·.1) (fun s =>
    if s.2.2 then some (s.2.1.pk, s.2.1.hk) else none) (·.2.1.sk) (fun _ pq s => (fun r => (r.1,
    r.2, s.2)) (s.1.onInput true (if s.2.2 then some (s.2.1.pk, s.2.1.hk) else none) pq.1 pq.2))
    (piPlatTick S H C) (corruptRouter C (piPlatQuote S H κ C)).handle hk C st hst.slots
    (fun _ _ h => by
      split_ifs at h
      have h' := Prod.mk.inj (Option.some.inj h)
      exact ⟨h'.1 ▸ hst.keys.1, h'.2 ▸ hst.keys.2.1⟩)
    hst.keys.2.2 ⟨attestSlotsBound_mono (Nat.le_succ k) hst.slots, hst.keys⟩
    (fun hi => (piPlat_handle_party_eq S H C κ _ _ st).1 hi)
    (fun hi => (piPlat_handle_party_eq S H C κ _ _ st).2.1 hi) (fun {i x} => by
      by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
      exacts [(piPlat_handle_party_eq S H C κ i x st).2.2.1 hi,
        (piPlat_handle_party_eq S H C κ i x st).2.2.2 hi])
    (fun t => piPlat_handle_inr_inr S H C κ t st) (fun _ _ _ => ⟨rfl, rfl, (⟨·, hst.keys⟩),
      by enc_len [length_encPiPlatFull]⟩)
    (fun _ _ _ hmem => ⟨fun ht => by simpa [piPlatTick, ProbComp.eval_pure, ht] using hmem,
      fun ht => by simpa [piPlatTick, ProbComp.eval_pure, ht] using hmem, fun ht => by
        rcases ht with rfl | rfl | rfl
        exacts [piPlat_tickKeyGen_bounds S C st hst hmem,
          piPlat_tick_quote_bounds S hsig C .tickAttest (.inl rfl) st hst hmem,
          piPlat_tick_quote_bounds S hsig C .tickVerify (.inr rfl) st hst hmem]⟩) hq hy

end

private theorem attestExec_repliesFit_of_steps {St State : Type} (init : ProbComp St) (handle : ∀ q,
    StateT St (ProbOracleComp OracleSpec.empty) (execSpec 2 AttestInput AttestOutput (RoutedNetQ 2
    AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR) q)) {b M cut : ℕ} (Inv : ℕ → St
    → Prop) (hInv_mono : ∀ {k₁ k₂ st}, k₁ ≤ k₂ → Inv k₁ st → Inv k₂ st) (hStep : ∀ k q st, k < M
    → (attestExecIface.request q).length ≤ M → Inv k st → ∀ y ∈ (Machine.closeEval ((handle
    q).run st)).support, (attestExecIface.reply q y.1).length ≤ cut ∧ Inv (k + 1) y.2) (oracle :
    WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (sO : State) {α : Type}
    {prog : AttestRealProg α} {m : ℕ} (hm : m ≤ M) (hprog : OracleComp.IsCostBounded
    attestExecIface.requestCost prog m) {st : St} (hst : Inv (M - m) st) : RepliesFitOn
    ({ State := St, init := init, handle := handle } : Machine _ _) WordInterface.empty
    attestExecIface b cut oracle prog st sO := by
  induction hprog generalizing st with
  | pure a _ => exact .pure a _ _
  | liftBind op cont r _ ih =>
    cases op with
    | inl _ => exact .coin fun u => ih u (by omega) hst
    | inr q =>
      rw [show attestExecIface.requestCost (.inr q) = (attestExecIface.request q).length + 1
        from rfl] at hm hst
      have hst' := hStep (M - r - ((attestExecIface.request q).length + 1)) q st
        (Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) (by omega)) (by omega)) (by
          dsimp only [attestExecIface] at hm ⊢
          exact hm.trans' (by omega)) (hInv_mono (by omega) hst)
      refine .query (fun x hx => ?_) fun x hx => ?_ <;>
        (rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx
         obtain ⟨y, hy, hEq⟩ := hx)
      · exact hEq ▸ (hst' y hy).1
      · cases hEq
        exact ih y.1 (by omega) (hInv_mono (by omega) (hst' y hy).2)

private theorem mem_support_piPlatQuote_init (S : WordSignatureScheme) (H : List Bool → List Bool
    → List Bool) (κ : ℕ) (C : Finset (Fin 2)) {s0 : PiPlatFull} (hs0 : s0 ∈ (ProbComp.eval
    (piPlatQuote S H κ C).init).support) : s0.1 = {} ∧ s0.2.1 ∈ (ProbComp.eval (attestKeyGen S
    κ)).support := by
  change s0 ∈ ((attestKeyGen S κ >>= fun ks => pure (ks, false)) >>= fun res =>
    pure (({}, res) : PiPlatFull)).eval.support at hs0
  supp_cases hs0
  exact ⟨rfl, ‹_›⟩

private noncomputable def attestCap (keyBound : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (B : ℕ × List Bool → ℕ) (e : EnvParam) : ℕ := 20 * (B (e.secParam, e.aux)) ^ 2 +
  8 * keyBound e.secParam + 4 * sigBound (keyBound e.secParam) (B (e.secParam, e.aux)) +
  64 * B (e.secParam, e.aux) + 128

/-- Minimal-hypothesis real `Computational.ProtocolCap` for `piPlatQuote S H` assuming only a
`Cslib.PolynomiallyBounded` output-length bound on `H` (dropping `ComputableInPolyTime H`,
`CollisionResistant H`, `S.EUFCMA`, `A.IsPPT`, `Z.IsPPT`, and `SteadyAdversaryAdmissible`;
`#10521`). -/
theorem protocolCap_piPlatQuote (S : WordSignatureScheme) {H : List Bool → List Bool → List Bool}
    (hH : ∃ ℓ : ℕ → ℕ, Cslib.PolynomiallyBounded ℓ ∧ ∀ hk x, (H hk x).length ≤ ℓ (hk.length +
    x.length)) {Q R : Type} (control : WordPort Q R) {A : ExecAdversary 2 AttestInput
    AttestOutput AttestNetQ AttestNetR Q R} (hACost : AdversaryRequestCostBounded
    attestRealNetPort control A) (C : Finset (Fin 2)) (Z : Environment 2 AttestInput AttestOutput
    Q R) (hZ : HasPolyRequestCost attestPartyPort control Z) : Computational.ProtocolCap
    attestPartyPort attestNetPort (piPlatQuote S H) A C Z := by
  obtain ⟨B, _, hAbs⟩ :=
    hasPolyRequestCost_absorbAdversary attestPartyPort attestRealNetPort control hACost C Z hZ
  obtain ⟨keyBound, _, hkey⟩ := exists_attestKey_bound S
  obtain ⟨sigBound, _, _, hsig⟩ := exists_attestSign_bound S hH
  refine ⟨attestCap keyBound sigBound B, by realize_ppt [attestCap], fun e _ oracle sO s0 hs0 => ?_⟩
  have hinit := mem_support_piPlatQuote_init S H e.secParam C hs0
  exact attestExec_repliesFit_of_steps (corruptRouter C (piPlatQuote S H e.secParam C)).init
    (corruptRouter C (piPlatQuote S H e.secParam C)).handle (PiPlatInv (B (e.secParam, e.aux))
    (keyBound e.secParam) (sigBound (keyBound e.secParam) (B (e.secParam, e.aux)))) (fun hk hst
    => ⟨attestSlotsBound_mono hk hst.slots, hst.keys⟩) (fun k q st hk hq hst y hy =>
      ⟨(piPlat_step_bounds S hsig hk C e.secParam q st hst hq y hy).1, (piPlat_step_bounds S
        hsig hk C e.secParam q st hst hq y hy).2.1⟩) oracle sO le_rfl (hAbs e.secParam e.aux)
    ⟨Nat.sub_self _ ▸ hinit.1 ▸ attestSlotsBound_default _ _, hkey e.secParam s0.2.1 hinit.2⟩

private structure AttestStateSimBound (M L_k L_sig k : ℕ) (keys : AttestKeys)
    (s : AttestState) : Prop where
  slots : AttestSlotsBound M k L_sig s.toAttestSlots
  params : s.params = none ∨ s.params = some (keys.pk, keys.hk)

private theorem attestStateSimBound_mono {M L_k L_sig k k' : ℕ} {keys : AttestKeys} {s :
    AttestState} (hk : k ≤ k') (h : AttestStateSimBound M L_k L_sig k keys s) :
    AttestStateSimBound M L_k L_sig k' keys s := ⟨attestSlotsBound_mono hk h.slots, h.params⟩

private theorem attestStateSimBound_toStateBound {M L_k L_sig k : ℕ} {keys : AttestKeys} {s :
    AttestState} (hkeys : keys.pk.length ≤ L_k ∧ keys.hk.length ≤ L_k) (h : AttestStateSimBound M
    L_k L_sig k keys s) : ∀ pk hk, s.params = some (pk, hk) → pk.length ≤ L_k ∧ hk.length ≤ L_k
    := fun pk hk hp => by
  rcases h.params with hnone | hsome
  · simp [hnone] at hp
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hsome.symm.trans hp))
    exact hkeys

private theorem fplatQuote_deliver_bounds {M L_k L_sig k : ℕ} {keys : AttestKeys}
    (hkeys : keys.pk.length ≤ L_k ∧ keys.hk.length ≤ L_k) {s : AttestState}
    (hs : AttestStateSimBound M L_k L_sig k keys s) (q : AttestBackQ)
    (hq : q = .deliverKeyGen keys.pk keys.hk ∨ (∃ sig, q = .deliverQuote sig ∧ sig.length ≤ L_sig)
      ∨ ∃ ok, q = .deliverVerify ok) :
    AttestStateSimBound M L_k L_sig (k + 1) keys (fplatQuoteOnBackdoor q s).2 ∧
    (encAttestState (fplatQuoteOnBackdoor q s).2).length ≤ (encAttestState s).length +
      (64 * M + 6 * L_k + 8 * L_sig + 56) := by
  have hm := attestStateSimBound_mono (Nat.le_succ k) hs
  rcases hq with rfl | ⟨sig, rfl, hsig⟩ | ⟨ok, rfl⟩
  · dsimp only [fplatQuoteOnBackdoor]
    split_ifs with hrun
    · have hpo : (encOption encAttestPubKey s.params).length = 0 := by
        cases hp : s.params <;> simp_all [AttestState.acceptsParams]
      have _ : (encBool false).length = 1 := by decide
      have _ : (encBool s.keyGenPending).length = 1 :=
        (Bool.and_eq_true _ _ |>.mp hrun).1 ▸ by decide
      have _ : (encOption encAttestPubKey (some (keys.pk, keys.hk))).length ≤ 3 * L_k + 2 := by
        enc_len [encAttestPubKey]
      exact ⟨⟨⟨hm.slots.enclaves_len, hm.slots.enclaves, hs.slots.pendingAttest,
        hs.slots.quoteOut, hs.slots.pendingVerify⟩, Or.inr rfl⟩,
        by enc_len [length_encAttestState, length_encAttestSlots]⟩
    · exact ⟨hm, Nat.le_add_right _ _⟩
  · cases hpa : s.pendingAttest <;> simp only [fplatQuoteOnBackdoor, hpa]
    · exact ⟨hm, Nat.le_add_right _ _⟩
    · rename_i stmt
      obtain ⟨h1, h2, h3, h4⟩ := hs.slots.pendingAttest _ hpa
      have _ := length_encQuoteClaim_le h1 h2 h3 h4
      split_ifs
      · have _ : (encList (encProd encQuoteClaim encBits) ((stmt, sig) :: s.quoteLog)).length ≤
            (encList (encProd encQuoteClaim encBits) s.quoteLog).length + 4 * (8 * M + 4) +
            2 * L_sig + 8 := by enc_len
        have _ : (encOption encQuoteClaim none).length = 0 := by decide
        have _ : (encOption encBits (some sig)).length ≤ L_sig + 1 := by enc_len
        refine ⟨⟨attestSlotsBound_tickAttest hs.slots hsig, hs.params⟩, ?_⟩
        rw [length_encAttestState, length_encAttestState, length_encAttestSlots,
          length_encAttestSlots]
        dsimp only [AttestState.toAttestSlots]
        omega
      · exact ⟨hm, Nat.le_add_right _ _⟩
  · cases hpv : s.pendingVerify <;> simp only [fplatQuoteOnBackdoor, hpv]
    · exact ⟨hm, Nat.le_add_right _ _⟩
    · rename_i req
      have _ := hs.slots.pendingVerify req hpv
      refine ⟨⟨attestSlotsBound_tickVerify hs.slots, hs.params⟩, ?_⟩
      dsimp only [AttestState.verdict]
      split_ifs
      · enc_len [length_encAttestState, length_encAttestSlots]
      · have _ : (encList (encProd encBool encVerifyRequest) ((false, req) :: s.verifyTable)).length
            ≤ (encList (encProd encBool encVerifyRequest) s.verifyTable).length + 2 * M + 8 := by
          enc_len
        enc_len [length_encAttestState, length_encAttestSlots]
      · cases lookupAttestVerify s.verifyTable req <;>
          enc_len [length_encAttestState, length_encAttestSlots]

section
variable (S : WordSignatureScheme) {H : List Bool → List Bool → List Bool} {C : Finset (Fin 2)}
  {κ b M L_k k : ℕ} {sigBound : ℕ → ℕ → ℕ} {State α : Type}
  {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}

private abbrev IdealFits (κ b M L_k : ℕ) (sigBound : ℕ → ℕ → ℕ) (C : Finset (Fin 2)) (oracle :
    WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)) (prog :
    AttestIdealProg α) (s : AttestState) (sO : State) : Prop :=
  RepliesFitOn (corruptRouter C (fplatQuote.toProtocol κ C)) WordInterface.empty
    attestIdealIface b (20 * M ^ 2 + 8 * L_k + 4 * sigBound L_k M + 64 * M + 128) oracle prog s sO

local notation "SimInv" => AttestStateSimBound M L_k (sigBound L_k M)
local notation "IFit" => IdealFits κ b M L_k sigBound C oracle
local notation "LSim" => (liftAdversary (n := 2) (In := AttestInput) (Out := AttestOutput)
  (attestSim S H κ C))

private theorem fplatQuote_attestSim_step_fit (hsig : SigBoundOK S H sigBound) {keys : AttestKeys}
    (hkeys : keys.pk.length ≤ L_k ∧ keys.hk.length ≤ L_k ∧ keys.sk.length ≤ L_k) (hk : k < M)
    (q : (Fin 2 × AttestInput) ⊕ RoutedNetQ 2 AttestInput AttestNetQ)
    (hq : (attestExecIface.request q).length ≤ M) {s : AttestState} (hs : SimInv k keys s) (sO :
    State) {cont : AttestExecSpec q × AttestKeys → AttestIdealProg α}
    (hcont : ∀ r s', SimInv (k + 1) keys s' → IFit (cont (r, keys)) s' sO) :
    IFit (((liftAdversary (attestSim S H κ C)).handle q).run keys >>= cont) s sO := by
  let K := 20 * M ^ 2 + 8 * L_k + 4 * sigBound L_k M + 64 * M + 128
  have hm := attestStateSimBound_mono (Nat.le_succ k) hs
  have hpoll bq : (attestIdealNetPort.reply (.inr (fplatQuoteOnBackdoor bq s).1)).length ≤ K :=
    (fplatQuote_backdoor_reply_bounds hk bq s hs.slots).trans (by omega)
  have hq_fit q' {r s'} {c : _ → AttestIdealProg α} (hr : ((corruptRouter C (fplatQuote.toProtocol
      κ C)).handle q').run s = pure (r, s')) (hl : (attestIdealIface.reply q' r).length ≤ K)
      (hc : IFit (c r) s' sO) := RepliesFitOn.query_of_run_eq_pure (m := corruptRouter C
      (fplatQuote.toProtocol κ C)) (iE := attestIdealIface) q' s s' hr hl hc
  have hdel bq {r s'} {c : _ → AttestIdealProg α} (hb : fplatQuoteOnBackdoor bq s = (r, s'))
      (hl : (attestIdealNetPort.reply (.inr r)).length ≤ K) hc := hq_fit (.inr (.inr bq)) (c := c)
    (hb ▸ (fplatQuote_handle_party_eq C κ 0 .keyGen s).2.2.2.2 bq) hl hc
  have hpar i x hqi := fplatQuote_party_step_bounds hk C κ i x s hs.slots
    (attestStateSimBound_toStateBound ⟨hkeys.1, hkeys.2.1⟩ hs) hqi
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | t)
  · obtain ⟨o, s', hy, hrep, hsl, hp'⟩ := (hpar i x hq).1
    exact hq_fit (.inl (i, x)) hy (hrep.trans (by omega)) (hcont o s' ⟨hsl, hp' ▸ hs.params⟩)
  · obtain ⟨o, s', hy, hrep, hsl, hp'⟩ := (hpar i x (Nat.le_trans (Nat.le_succ _) hq)).2
    simp only [liftAdversary, Machine.liftRight, attestSim, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_query, queryNet, StateT.run]
    exact hq_fit (.inr (.inl (i, x))) hy (hrep.trans (by omega)) (hcont (.inl o) s' ⟨hsl, hp' ▸
      hs.params⟩)
  · have htk bq (hb : fplatQuoteOnBackdoor bq s = (.ack, (fplatQuoteOnBackdoor bq s).2)) hbq :=
      hdel bq (c := fun _ => cont (.inr .ack, keys)) hb ((by decide : (attestIdealNetPort.reply
        (.inr .ack)).length ≤ 16).trans (by omega)) (hcont _ _ (fplatQuote_deliver_bounds
          ⟨hkeys.1, hkeys.2.1⟩ hs bq hbq).1)
    simp only [liftAdversary, Machine.liftRight, attestSim, queryNet, StateT.run]
    cases t with
    | getSecretKey => exact hcont _ s hm
    | listEnclaves => exact hdel .listEnclaves rfl (hpoll .listEnclaves) (hcont _ s hm)
    | tickKeyGen => exact hdel .pollKeyGen rfl (hpoll .pollKeyGen) (by
        cases s.keyGenPending
        exacts [hcont (.inr .ack) s hm, htk _ rfl (Or.inl rfl)])
    | tickAttest =>
      simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, bind_assoc]
      refine hdel .pollAttest rfl (hpoll .pollAttest) ?_
      cases hpa : s.pendingAttest
      · exact hcont (.inr .ack) s hm
      · have ⟨h1, h2, h3, h4⟩ := hs.slots.pendingAttest _ hpa
        simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
          Machine.liftRightProgram_query, bind_assoc]
        exact RepliesFitOn.bind_sample_iff.mpr fun sig hsig' => htk _ (by simp only
          [fplatQuoteOnBackdoor, hpa]) (Or.inr (Or.inl ⟨sig, rfl,
            hsig L_k M keys _ sig hkeys.2.1 hkeys.2.2 h1 h2 h3 h4 hsig'⟩))
    | tickVerify => exact hdel .pollVerify rfl (hpoll .pollVerify) (by
        cases hpv : s.pendingVerify
        exacts [hcont _ s hm, htk _ (by simp [fplatQuoteOnBackdoor, hpv]) (.inr (.inr ⟨_, rfl⟩))])

private theorem fplatQuote_attestSim_runFrom_fit {β : Type} (hsig : SigBoundOK S H sigBound)
    {keys : (LSim).State} (hkeys : keys.pk.length ≤ L_k ∧ keys.hk.length ≤ L_k ∧ keys.sk.length ≤
    L_k) {prog : AttestRealProg α} {m : ℕ} (hm : m ≤ M) (hprog : OracleComp.IsCostBounded
    attestExecIface.requestCost prog m) (sO : State) {post : α × (LSim).State → AttestIdealProg β}
    (hpost : ∀ y s, SimInv M keys s → IFit (post y) s sO) {s : AttestState} (hs : SimInv (M - m)
    keys s) : IFit ((LSim).runFrom prog keys >>= post) s sO := by
  induction hprog generalizing s with
  | pure a m0 => exact hpost (a, keys) s (attestStateSimBound_mono (Nat.sub_le M m0) hs)
  | liftBind op cont r _ ih =>
    cases op with
    | inl coin =>
      rw [show OracleComp.query (Sum.inl coin) = ProbOracleComp.sample (.unifFin coin) from rfl,
        Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc]
      exact .coin fun u => ih u (by omega) hs
    | inr q =>
      change r + ((attestExecIface.request q).length + 1) ≤ M at hm
      change SimInv (M - (r + ((attestExecIface.request q).length + 1))) keys s at hs
      change IFit ((LSim).runFrom (ProbOracleComp.query q >>= cont) keys >>= post) s sO
      rw [Machine.runFrom_bind, Machine.runFrom_query, bind_assoc]
      exact fplatQuote_attestSim_step_fit S hsig hkeys (by omega) q (by omega) hs sO
        fun r' _ hs' => ih r' (by omega) (attestStateSimBound_mono (by omega) hs')

end

/-- Minimal-hypothesis ideal `Computational.ProtocolCap` for `fplatQuote.toProtocol` against
`compSim (attestSim S H) A`, assuming only `PolynomiallyBounded` output-length on `H` and
`AdversaryRequestCostBounded` on `A` (no `SteadyAdversaryAdmissible`, `ComputableInPolyTime H`,
`A.IsPPT`, or `Z.IsPPT`; `#10521`). -/
theorem protocolCap_fplatQuote_compSim_attestSim (S : WordSignatureScheme) {H : List Bool →
    List Bool → List Bool} (hH : ∃ ℓ : ℕ → ℕ, Cslib.PolynomiallyBounded ℓ ∧ ∀ hk x,
    (H hk x).length ≤ ℓ (hk.length + x.length)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR Q R} (hACost :
    AdversaryRequestCostBounded attestRealNetPort control A) (C : Finset (Fin 2)) (Z :
    Environment 2 AttestInput AttestOutput Q R) (hZ : HasPolyRequestCost attestPartyPort
    control Z) : Computational.ProtocolCap attestPartyPort attestBackPort fplatQuote.toProtocol
    (compSim (attestSim S H) A) C Z := by
  obtain ⟨B, _, hAbs⟩ :=
    hasPolyRequestCost_absorbAdversary attestPartyPort attestRealNetPort control hACost C Z hZ
  obtain ⟨keyBound, _, hkey⟩ := exists_attestKey_bound S
  obtain ⟨sigBound, _, _, hsig⟩ := exists_attestSign_bound S hH
  refine ⟨attestCap keyBound sigBound B, by realize_ppt [attestCap], fun e _ oracle sO s0 hs0 => ?_⟩
  obtain rfl : s0 = { platformCorrupt := decide ((0 : Fin 2) ∈ C) } := (PMF.mem_support_pure_iff _
    _).mp (by simpa only [corruptRouter, IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith,
      ProbComp.eval_pure] using hs0)
  rw [absorbAdversary_compSim]
  dsimp only [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight, attestSim]
  exact RepliesFitOn.bind_sample_iff.mpr fun keys hkeys => by
    rw [map_eq_bind_pure_comp]
    exact fplatQuote_attestSim_runFrom_fit S hsig (hkey e.secParam keys hkeys) le_rfl (hAbs
      e.secParam e.aux) sO (fun y s _ => RepliesFitOn.pure (m := corruptRouter C
      (fplatQuote.toProtocol e.secParam C)) y.1 s sO) ⟨Nat.sub_self _ ▸ attestSlotsBound_default _
      _, Or.inl rfl⟩

/-! ### `Profile.execCut`-hardened UC witness and emulation theorem -/

private theorem exists_polyBound_of_computable_hash {H : List Bool → List Bool → List Bool} (hH :
    ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2) (encProd encBits encBits)
    encBits) : ∃ ℓ : ℕ → ℕ, Cslib.PolynomiallyBounded ℓ ∧ ∀ hk x, (H hk x).length ≤ ℓ (hk.length
    + x.length) := by
  obtain ⟨c, d, hcd⟩ := hH.polyBounded_length.exists_le
  refine ⟨fun n => c * (2 * n + 2) ^ d, ?_, fun hk x => (hcd (hk, x)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len) d))⟩
  refine Cslib.polynomiallyBounded_iff_le.mpr ⟨c * 2 ^ d, d, fun n => le_of_eq ?_⟩
  rw [show 2 * n + 2 = 2 * (n + 1) by omega, Nat.mul_pow]
  ring

/-- `Computational.Profile.execCut`-hardened UC security witness for `piPlatQuote S H` realizing
`fplatQuote.toProtocol` via `compSim (attestSim S H) A` (`#10521`, `#5293`, `#8377`). -/
theorem piPlatQuote_execCut_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool) (hCR : CollisionResistant H) (hH :
    ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2) (encProd encBits encBits)
    encBits) {Q R : Type} (control : WordPort Q R) {A : ExecAdversary 2 AttestInput AttestOutput
    AttestNetQ AttestNetR Q R} (hA : (attestExecCutSource control).Eligible control A) :
    Computational.Witness attestPartyPort control (attestExecCutSource control)
      (attestExecCutTarget control) (piPlatQuote S H) fplatQuote.toProtocol A
      (compSim (attestSim S H) A) := by
  have hHlen := exists_polyBound_of_computable_hash hH
  have hSim : (compSim (attestSim S H) A).IsPPT attestIdealNetPort control :=
    isPPT_compSim_attestSim S hH hA.2
  refine ⟨⟨hSim, trivial⟩, fun C Z hz => ?_, fun C Z hz => ?_⟩
  · rw [attestExecCutTarget, Computational.Profile.tests_execCut_iff]
    exact ⟨hz.1, (hSim.liftAdversary (party := attestPartyPort)).replyCapOn_of_cost C Z hz.2,
      protocolCap_fplatQuote_compSim_attestSim S hHlen control hA.2.requestCostBounded C Z hz.2⟩
  · exact platQuote_close S hS H hCR hH A C Z (hz.1.absorbAdversary_of_reachable hA.1 C
      ((hA.1.liftAdversary (party := attestPartyPort)).replyCapOn_of_cost C Z hz.2))
      (protocolCap_piPlatQuote S hHlen control hA.2.requestCostBounded C Z hz.2)

/-- `Computational.Profile.execCut`-hardened UC emulation of `fplatQuote.toProtocol` by
`piPlatQuote S H` from `attestExecCutSource control` into `attestExecCutTarget control`
(`#10521`, `#5293`, `#8377`). -/
theorem piPlatQuote_emulatesOn_execCut (S : WordSignatureScheme) (hS : S.EUFCMA) (H : List Bool →
    List Bool → List Bool) (hCR : CollisionResistant H) (hH : ComputableInPolyTime (fun p :
    List Bool × List Bool => H p.1 p.2) (encProd encBits encBits) encBits) {Q R : Type}
    (control : WordPort Q R) : Computational.EmulatesOn attestPartyPort control
    (attestExecCutSource control) (attestExecCutTarget control) (piPlatQuote S H)
    fplatQuote.toProtocol :=
  fun _ hA => ⟨_, piPlatQuote_execCut_witness S hS H hCR hH control hA⟩

/-! ### Closed steadiness-free `IsPPT` ideal and real execution laws -/

private theorem computable_attestSlots_onInput (checkEpoch : Bool) : ComputableInPolyTime (fun
    p : (Option (List Bool × List Bool) × AttestSlots) × (Fin 2 × AttestInput) => p.1.2.onInput
    checkEpoch p.1.1 p.2.1 p.2.2) (encProd (encProd (encSilentOption encAttestPubKey)
    encAttestSlots) attestPartyPort.query) (encProd (encSilentOption attestIOPort.reply)
    encAttestSlots) := by
  have _ := computable_attestSlots_onHost checkEpoch
  have _ := computable_attestSlots_onVerifier
  realize_ppt [AttestSlots.onInput, attestPartyPort, WordPort.party]

private theorem attestExec_slotHelpers_ppt (C : Finset (Fin 2)) : ComputableInPolyTime
    AttestSlots.enclaveViews encAttestSlots (encList (encProd encBits encEnclaveView)) ∧
    ComputableInPolyTime (fun p : (Option (List Bool × List Bool) × AttestSlots) × (Fin 2 ×
    AttestInput) => p.1.2.onInput true p.1.1 p.2.1 p.2.2) (encProd (encProd (encSilentOption
    encAttestPubKey) encAttestSlots) attestPartyPort.query) (encProd (encSilentOption
    attestIOPort.reply) encAttestSlots) ∧ ComputableInPolyTime (fun p : Fin 2 => decide (p ∈ C))
    (encFinEnum (Fin 2)) encBool :=
  ⟨computable_attestSlots_enclaveViews, computable_attestSlots_onInput true,
    ComputableInPolyTime.finite_cases (tagEncoding := encFinEnum (Fin 2)) (tag := id) (branch :=
      fun i _ => decide (i ∈ C)) (.id') fun _ => .const _⟩

private def attestRouteParty {St : Type} (C : Finset (Fin 2))
    (onParty : (Fin 2 × AttestInput) → St → Option AttestOutput × St) (fc : Bool)
    (pq : Fin 2 × AttestInput) (st : St) : Option AttestOutput × St :=
  if decide (pq.1 ∈ C) == fc then onParty pq st else (none, st)

private noncomputable def attestWordStep {St : Type} (codec : WordCodec St)
    (onParty : Bool → (Fin 2 × AttestInput) → St → Option AttestOutput × St)
    (tick : AttestNetQ → St → ProbComp (AttestNetR × St))
    (req : attestExecIface.Channel × List Bool) (state : List Bool) :
    FunctionOracleComp WordInterface.empty.Channel (List Bool × List Bool) :=
  let st := codec.decode state
  match req.1 with
  | .inl ⟨⟩ => pure (attestPartyPort.reply (onParty false (attestPartyPort.queryDecoder.decode
      req.2) st).1, codec.enc (onParty false (attestPartyPort.queryDecoder.decode req.2) st).2)
  | .inr ⟨⟩ =>
    let d := attestRealNetPort.queryDecoder.decode req.2
    if d.isLeft then
      let r := onParty true (d.elim id fun _ => (0, .keyGen)) st
      pure (attestRealNetPort.reply (.inl r.1), codec.enc r.2)
    else ProbOracleComp.sample ((fun p =>
      (attestRealNetPort.reply (.inr p.1), codec.enc p.2)) <$> tick (d.elim (fun _ => .tickKeyGen)
        id) st)

private abbrev AttestAdv (Q R : Type) :=
  ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR Q R

private abbrev AttestEnv (Q R : Type) := Environment 2 AttestInput AttestOutput Q R

private abbrev mkAttestMachine {St : Type} (init : ProbComp St) (handle : AttestExecHandle St) :
    Machine OracleSpec.empty AttestExecSpec :=
  { State := St, init, handle }

private noncomputable abbrev attestExecHandler {St : Type} {encSt : St ↪ List Bool}
    (decSt : Decoder encSt) (C : Finset (Fin 2)) (init : ProbComp St) (handle : AttestExecHandle St)
    (κ : ℕ) :=
  wordHandle (fun _ _ => mkAttestMachine init handle) WordInterface.empty attestExecIface
    (fun _ _ => WordCodec.ofDecoder decSt) ⟨κ, 0, C⟩

section
variable {St : Type} {encSt : St ↪ List Bool} (decSt : Decoder encSt) (C : Finset (Fin 2))
  (onParty : (Fin 2 × AttestInput) → St → Option AttestOutput × St)
  (tick : AttestNetQ → St → ProbComp (AttestNetR × St))
  (init : ℕ → ProbComp St) (handle : ℕ → ∀ q, StateT St (ProbOracleComp OracleSpec.empty)
    (execSpec 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR) q))
  (hinlM : ∀ κ {i x} st, i ∈ C → (handle κ (.inl (i, x))).run st = pure (none, st))
  (hinlN : ∀ κ {i x} st, i ∉ C → (handle κ (.inl (i, x))).run st = pure (onParty (i, x) st))
  (hinrL : ∀ κ {i x} st, (handle κ (.inr (.inl (i, x)))).run st = if i ∈ C then
    pure (.inl (onParty (i, x) st).1, (onParty (i, x) st).2) else pure (.inl none, st))
  (hinrR : ∀ κ t st, (handle κ (.inr (.inr t))).run st =
    (fun p => (.inr p.1, p.2)) <$> ProbOracleComp.sample (tick t st))
  (hP : ComputableInPolyTime (fun p : (Fin 2 × AttestInput) × St => onParty p.1 p.2)
    (encProd attestPartyPort.query encSt) (encProd attestPartyPort.reply encSt))
  (htick : ∀ t, IsOraclePPTOn (Operation := WordInterface.empty.Channel)
    (encProd encSt attestNetPort.query) (encProd encBits encBits) fun p => ProbOracleComp.sample
      ((fun r => (attestRealNetPort.reply (.inr r.1), (WordCodec.ofDecoder decSt).enc r.2)) <$>
        tick t p.1))
include decSt C onParty tick init handle hinlM hinlN hinrL hinrR hP htick

private theorem wordHandle_attestExec_ppt : IsOraclePPTOn (Operation := WordInterface.empty.Channel)
    (encHandlerCall (encProd (encProd encUnary encBits) encAttestKeys)
      (encFinite attestExecIface.Channel) encBits) (encProd encBits encBits) fun x =>
    attestExecHandler decSt C (init x.1.1.1) (handle x.1.1.1) x.1.1.1 x.2.1 x.2.2 := by
  let c := WordCodec.ofDecoder decSt
  let E := encHandlerCall (encProd (encProd encUnary encBits) encAttestKeys)
    (encFinite attestExecIface.Channel) encBits
  have _ := (attestExec_slotHelpers_ppt C).2.2
  have _ : Finite AttestNetQ := Finite.of_equiv _ attestNetQEquiv.symm
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite attestExecIface.Channel)
    (tag := (·.2.1.1)) (branch := fun ch x => attestWordStep c (attestRouteParty C onParty) tick
      (ch, x.2.1.2) x.2.2) (by realize_ppt [E, encHandlerCall]) fun
    | .inl ⟨⟩ => (by realize_ppt [E, encHandlerCall, c, WordCodec.ofDecoder, attestRouteParty,
        attestPartyPort, WordPort.party] : ComputableInPolyTime _ E _).isPPTOn.isOraclePPTOn
    | .inr ⟨⟩ => IsOraclePPTOn.ite (condition := fun x =>
        (attestRealNetPort.queryDecoder.decode x.2.1.2).isLeft)
        (by realize_ppt [E, encHandlerCall, Sum.isLeft]) ((by realize_ppt [E, encHandlerCall,
          attestRealNetPort, WordPort.sum, c, WordCodec.ofDecoder, attestRouteParty,
          attestPartyPort, WordPort.party] : ComputableInPolyTime (fun x => (fun r =>
          (attestRealNetPort.reply (.inl r.1), c.enc r.2)) (attestRouteParty C onParty true
          ((attestRealNetPort.queryDecoder.decode x.2.1.2).elim id fun _ => (0, .keyGen))
          (c.decode x.2.2))) E _).isPPTOn.isOraclePPTOn) ((IsOraclePPTOn.finite_cases
          (tagEncoding := attestNetPort.query) (.snd encSt attestNetPort.query) htick).preprocess
          (by realize_ppt [E, encHandlerCall, attestRealNetPort, WordPort.sum, c,
            WordCodec.ofDecoder] : ComputableInPolyTime (fun x => (c.decode x.2.2,
            (attestRealNetPort.queryDecoder.decode x.2.1.2).elim (fun _ => .tickKeyGen) id)) E _))
    ).of_eq fun ⟨_, ⟨ch, w⟩, _⟩ => by
      symm
      rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> dsimp only [attestExecHandler, wordHandle, mkAttestMachine,
        attestExecIface, WordInterface.exec, WordPort.sum, WordInterface.sum,
        WordInterface.decodeQuery, WordInterface.net, attestWordStep, attestRouteParty, c,
        WordCodec.ofDecoder]
      · rcases attestPartyPort.queryDecoder.decode w with ⟨i, x⟩
        by_cases hi : i ∈ C <;> simp [hi, hinlM, hinlN, ProbOracleComp.lowerWith_pure] <;> rfl
      · rcases attestRealNetPort.queryDecoder.decode w with ⟨i, x⟩ | t
        · by_cases hi : i ∈ C <;> simp [hi, hinrL, ProbOracleComp.lowerWith_pure] <;> rfl
        · simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, Sum.elim_inr, id_eq, hinrR,
            ProbOracleComp.lowerWith_sample, Functor.map_map, ← ProbOracleComp.sample_map]
          rfl

private theorem attestExec_isPPT_of_source (S : WordSignatureScheme) {H} (hH : ComputableInPolyTime
    (fun p : List Bool × List Bool => H p.1 p.2) (encProd encBits encBits) encBits) {Q R} (control :
    WordPort Q R) {A : AttestAdv Q R} (hAPPT : A.IsPPT attestRealNetPort control) (hACost :
    AdversaryRequestCostBounded attestRealNetPort control A) {Z : AttestEnv Q R} (hZ :
    (attestExecCutSource control).Tests attestPartyPort control A C Z) (mkInit) (hmkInit :
    ComputableInPolyTime mkInit encAttestKeys encSt) (hInit : ∀ κ, (init κ).eval =
    (attestKeyGen S κ).eval.map mkInit) (Inv : ℕ → ℕ → ℕ → ℕ → St → Prop) (hInv0 : ∀ M L_k L_sig
    keys, keys.pk.length ≤ L_k ∧ keys.hk.length ≤ L_k ∧ keys.sk.length ≤ L_k → Inv M L_k L_sig 0
    (mkInit keys)) (hInvM : ∀ {M L_k L_sig k₁ k₂ st}, k₁ ≤ k₂ → Inv M L_k L_sig k₁ st → Inv M L_k
    L_sig k₂ st) (hStep : ∀ {sB}, SigBoundOK S H sB → ∀ M L_k k κ q st, k < M →
    (attestExecIface.request q).length ≤ M → Inv M L_k (sB L_k M) k st → ∀ y, y ∈
    (Machine.closeEval ((handle κ q).run st)).support → ExecStepOK (Inv M L_k (sB L_k M)) encSt M
    L_k (sB L_k M) k (attestExecIface.reply q y.1).length st y.2) : IsPPT encBool fun κ z =>
    (mkAttestMachine (init κ) (handle κ)).run (absorbAdversary C A Z κ z) := by
  have hZ₁ := hZ.1.absorbAdversary_of_reachable hAPPT C
    ((hAPPT.liftAdversary (party := attestPartyPort)).replyCapOn_of_cost C Z hZ.2)
  obtain ⟨B, _, hCost⟩ := hasPolyRequestCost_absorbAdversary _ _ _ hACost C Z hZ.2
  obtain ⟨sB, _, _, hsig⟩ := exists_attestSign_bound S (exists_polyBound_of_computable_hash hH)
  have ⟨⟨cQ, dQ, hdec⟩, ⟨cD, dD, hqb⟩⟩ := And.intro exists_attestQuery_poly_bound hZ₁.query_bounds
  obtain ⟨kB, _, hkey⟩ := exists_attestKey_bound S
  let encC := encProd (encProd encUnary encBits) encAttestKeys
  let prep (a : (ℕ × List Bool) × AttestKeys) : EnvParam := ⟨a.1.1, 20 * (B a.1 + 1) ^ 2 +
    8 * kB a.1.1 + 4 * sB (kB a.1.1) (B a.1 + 1) + 64 * (B a.1 + 1) + 128, a.1.2⟩
  let D a := cD * ((encEnvParam (prep a)).length + 1) ^ dD
  let Mx a := max (D a) (cQ * (D a + 1) ^ dQ + 1) + 1
  let Lk (a : (ℕ × List Bool) × AttestKeys) := a.2.pk.length + a.2.hk.length + a.2.sk.length
  let G a := 160 * Mx a + 16 * Lk a + 16 * sB (Lk a) (Mx a) + 256
  have hprep : ComputableInPolyTime prep encC encEnvParam := by realize_ppt [prep, encC]
  have _ := (ComputableInPolyTime.encoding_length encEnvParam).comp hprep
  have hsub := hZ₁.run_interpret_preprocess_open_of_budget (stateEncoding := encBits)
    (initial := fun a => encSt (mkInit a.2)) (handler := fun a => attestExecHandler decSt C
      (init a.1.1) (handle a.1.1) a.1.1) hprep (wordHandle_attestExec_ppt decSt C onParty tick init
      handle hinlM hinlN hinrL hinrR hP htick) (by realize_ppt) (by fun_prop) (fun a => (hqb _).1)
    (fun a => (hqb _).2) (fun a k sw => ∃ st, sw = encSt st ∧ Inv (Mx a) (Lk a) (sB (Lk a) (Mx a))
      k st) (fun a => ⟨mkInit a.2, rfl, hInv0 _ _ _ a.2 ⟨Nat.le_add_right_of_le (Nat.le_add_right
      _ _), Nat.le_add_right_of_le (Nat.le_add_left _ _), Nat.le_add_left _ _⟩⟩) (by realize_ppt
      [G, Mx, D, Lk, encC] : ComputableInPolyTime G encC encUnary).polyBounded_length
    fun a k req sw hk hreq ⟨st, hsw, hinv⟩ res hres => by
      subst hsw
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      have hpow := (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (Nat.add_le_add_right hreq 1) dQ)
        ).trans ((Nat.le_succ _).trans ((le_max_right (D a) _).trans (Nat.le_succ _)))
      simp only [decSt.decode_enc] at hy
      obtain ⟨_, hinv', hlen'⟩ := hStep hsig _ _ k a.1.1 _ st
        (Nat.lt_of_lt_of_le hk ((le_max_left _ _).trans (Nat.le_succ _))) (by
          cases req.1
          exacts [(hdec req.2).1.trans hpow, (hdec req.2).2.trans hpow]) hinv y
        (mem_closeEval_of_mem_lowerWith_empty hy)
      simpa only [G, WordCodec.ofDecoder, encBits_apply, encUnary_apply, List.length_replicate]
        using And.intro ⟨y.2, rfl, hinv'⟩ hlen'
  have _ := S.keyGen_ppt
  refine (((by realize_ppt [attestKeyGen] : IsPPTOn encUnary encAttestKeys (attestKeyGen S)
    ).preprocess (.fst encUnary encBits)).keep_input.bind
    (hsub.isPPTOn_runEmptyOracle.map (.fst encBool encBits))).congr (fun ⟨κ, z⟩ => ?_) |>.isPPT
  rw [Machine.eval_run_eq_bind_closeEval, hInit κ, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hrw := congrArg (PMF.map (·.1.1))
    (runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit (fun _ _ =>
      mkAttestMachine (init κ) (handle κ)) WordInterface.empty attestExecIface (fun _ _ =>
      WordCodec.ofDecoder decSt) ⟨κ, 0, C⟩ _ _ (·.1.elim) (mkInit keys) ()
      (attestExec_repliesFit_of_steps (init κ) (handle κ) (M := B (κ, z) + 1)
        (Inv (B (κ, z) + 1) (kB κ) (sB (kB κ) (B (κ, z) + 1))) hInvM
        (fun _ _ st hk' hq h y hy => ⟨(hStep hsig _ _ _ κ _ st hk' hq h y hy).1,
          (hStep hsig _ _ _ κ _ st hk' hq h y hy).2.1⟩) (·.1.elim) () (Nat.le_succ _) (hCost κ z)
        (hInvM (Nat.zero_le _) (hInv0 _ _ _ keys (hkey κ keys hkeys)))))
  rw [runWith_lowerWith_empty, runWith_empty_eq_map_run] at hrw
  simpa only [PMF.map_comp, Function.comp_def, ProbComp.eval_map] using hrw

end

/-- Under `attestExecCutSource control` (`Tests`), the untruncated real UC execution of
`piPlatQuote S H` with any strict-PPT, request-cost-bounded adversary `A` is closed strict PPT
in `(1^κ, z)` (`#10521`, `#5293`), requiring no `SteadyAdversaryAdmissible`, `S.EUFCMA`, or
`CollisionResistant H`. -/
theorem isPPT_real_exec_piPlatQuote_execCut (S : WordSignatureScheme) (H : List Bool → List Bool →
    List Bool) (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2) (encProd
    encBits encBits) encBits) {Q R : Type} (control : WordPort Q R) {A : ExecAdversary 2 AttestInput
    AttestOutput AttestNetQ AttestNetR Q R} (hAPPT : A.IsPPT attestRealNetPort control)
    (hACost : AdversaryRequestCostBounded attestRealNetPort control A) (C : Finset (Fin 2)) {Z :
    Environment 2 AttestInput AttestOutput Q R} (hZ : (attestExecCutSource control).Tests
    attestPartyPort control A C Z) : IsPPT encBool (fun κ z => exec (piPlatQuote S H) A C Z κ z)
    := by
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have _ := computableInPolyTime_quoteMsg hH
  have ⟨_, _, _⟩ := attestExec_slotHelpers_ppt C
  refine (attestExec_isPPT_of_source decPiPlatFull C (fun pq st =>
    let r := st.1.onInput true (if st.2.2 then some (st.2.1.pk, st.2.1.hk) else none) pq.1 pq.2
    (r.1, r.2, st.2)) (piPlatTick S H C) (fun κ => (corruptRouter C (piPlatQuote S H κ C)).init)
    (fun κ => (corruptRouter C (piPlatQuote S H κ C)).handle)
    (fun κ {i x} st => (piPlat_handle_party_eq S H C κ i x st).1)
    (fun κ {i x} st => (piPlat_handle_party_eq S H C κ i x st).2.1)
    (fun κ {i x} st => by
      by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
      exacts [(piPlat_handle_party_eq S H C κ i x st).2.2.1 hi,
        (piPlat_handle_party_eq S H C κ i x st).2.2.2 hi])
    (fun κ => piPlat_handle_inr_inr S H C κ)
    (by realize_ppt [attestPartyPort, WordPort.party])
    (fun t => by cases t <;> realize_ppt [piPlatTick, WordCodec.ofDecoder, attestRealNetPort,
      attestNetPort, WordPort.sum, WordPort.ofDecoder, attestSign, attestVerify])
    S hH control hAPPT hACost hZ
    (fun keys => ({}, keys, false)) (by realize_ppt) (fun κ => by
      simp only [corruptRouter, piPlatQuote, HybridFunctionality.close, ProbComp.eval_bind,
        HybridFunctionality.toMachine, Machine.comp, attestHybrid, attestResource,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp]
      rfl) PiPlatInv (fun _ _ _ _ h => ⟨attestSlotsBound_default _ _, h⟩)
    (fun hk hst => ⟨attestSlotsBound_mono hk hst.slots, hst.keys⟩) (fun hsig _ _ _ _ _ _ hk hq
      hst y hy => piPlat_step_bounds S hsig hk C _ _ _ hst hq y hy)).congr fun κ z => by
    rw [exec_eq_exec_dummy, exec_dummyAdversary]
    rfl

private def idealTick (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (C :
    Finset (Fin 2)) (t : AttestNetQ) (st : IdealFull) : ProbComp (AttestNetR × IdealFull) :=
  match t with
  | .tickKeyGen => pure (.ack, st.1, if st.2.keyGenPending then
      (fplatQuoteOnBackdoor (.deliverKeyGen st.1.pk st.1.hk) st.2).2 else st.2)
  | .getSecretKey => pure (.secretKey (if (0 : Fin 2) ∈ C then some st.1.sk else none), st)
  | .listEnclaves => pure (.enclaveList st.2.enclaveViews, st)
  | .tickAttest => match st.2.pendingAttest with
    | none => pure (.ack, st)
    | some stmt => do
      let sig ← attestSign S H st.1.hk st.1.sk stmt
      pure (.ack, st.1, (fplatQuoteOnBackdoor (.deliverQuote sig) st.2).2)
  | .tickVerify => match st.2.pendingVerify with
    | none => pure (.ack, st)
    | some req => pure (.ack, st.1, (fplatQuoteOnBackdoor
        (.deliverVerify (attestVerify S H req.hk req.pk req.stmt req.quote)) st.2).2)

private structure IdealExecInv (M L_k L_sig k : ℕ) (st : IdealFull) : Prop where
  keys : st.1.pk.length ≤ L_k ∧ st.1.hk.length ≤ L_k ∧ st.1.sk.length ≤ L_k
  sim : AttestStateSimBound M L_k L_sig k st.1 st.2

private theorem attestExec_idealHelpers_ppt : ComputableInPolyTime (fun p : AttestState × List Bool
    × List Bool => p.1.acceptsParams p.2.1 p.2.2) (encProd encAttestState encAttestPubKey) encBool
    ∧ ComputableInPolyTime (fun p : AttestState × QuoteClaim × List Bool => p.1.acceptsQuote p.2.1
    p.2.2) (encProd encAttestState (encProd encQuoteClaim encBits)) encBool ∧ ComputableInPolyTime
    (fun p : (AttestState × VerifyRequest) × Bool => p.1.1.verdict p.1.2 p.2) (encProd (encProd
    encAttestState encVerifyRequest) encBool) (encProd encBool (encList (encProd encBool
    encVerifyRequest))) := by
  let rec h1 : ∀ t r, lookupAttestVerify t r = (t.find? fun e => decide (e.2 = r)).map Prod.fst
    | [], _ => rfl
    | e :: _, r => by by_cases c : e.2 = r <;> simp [lookupAttestVerify, c, h1]
  have h1e : (fun p : List (Bool × VerifyRequest) × VerifyRequest => lookupAttestVerify p.1 p.2) =
      fun p => Option.map Prod.fst (p.1.find? fun e => decide (e.2 = p.2)) := funext fun p =>
    h1 p.1 p.2
  have _ : ComputableInPolyTime (fun p : List (Bool × VerifyRequest) × VerifyRequest =>
      lookupAttestVerify p.1 p.2) (encProd (encList (encProd encBool encVerifyRequest))
      encVerifyRequest) (encSilentOption encBool) := h1e.symm ▸ by realize_ppt
  exact ⟨by realize_ppt [AttestState.acceptsParams, hasAcceptedParams],
    by realize_ppt [AttestState.acceptsQuote],
    by realize_ppt [AttestState.verdict, hasQuotedPair, hasQuotedStmt]⟩

section
variable (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2))

private theorem ideal_handle_inr_inr (κ : ℕ) (t : AttestNetQ) (st : IdealFull) : ((execMachine
    fplatQuote.toProtocol (attestSim S H) κ C).handle (.inr (.inr t))).run st = (fun p => (.inr p.1,
    p.2)) <$> ProbOracleComp.sample (idealTick S H C t st) := by
  rcases st with ⟨_, ⟨⟨kp, _, pa, _, pv, _, _⟩, _, _, _, _⟩⟩
  cases t
  case' tickKeyGen => cases kp
  case' tickAttest => cases pa
  case' tickVerify => cases pv
  all_goals uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, attestSim,
    corruptRouter, routeNet, IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith,
    fplatQuoteOnBackdoor, idealTick, queryNet, StateT.run]

private theorem ideal_handle_party_eq (κ : ℕ) (i : Fin 2) (x : AttestInput) (st : IdealFull) :
    let h := (execMachine fplatQuote.toProtocol (attestSim S H) κ C).handle
    let r := fplatQuoteOnInputWith true i x st.2
    (i ∈ C → (h (.inl (i, x))).run st = pure (none, st)) ∧ (i ∉ C → (h (.inl (i, x))).run st =
      pure (r.1, st.1, r.2)) ∧ (h (.inr (.inl (i, x)))).run st = if i ∈ C then
      pure (.inl r.1, st.1, r.2) else pure (.inl none, st) :=
  ⟨fun hi => (congrArg (StateT.run · st) (execMachine_handle_inl_of_mem fplatQuote.toProtocol
      (attestSim S H) κ C hi x)).trans (StateT.run_pure _ st), fun hi =>
    (execMachine_handle_inl_of_notMem fplatQuote.toProtocol (attestSim S H) κ C hi x st).trans
      (by uc_norm [IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith, StateT.run]), by
    by_cases hi : i ∈ C <;> uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      attestSim, corruptRouter, routeNet, IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith,
      hi, Bool.false_eq_true, ↓reduceIte, queryNet, StateT.run]⟩

private theorem ideal_tick_bounds {sB} (hsig : SigBoundOK S H sB) {M L_k k} (t)
    (ht : t = .tickKeyGen ∨ t = .tickAttest ∨ t = .tickVerify) (st : IdealFull) (hst : IdealExecInv
    M L_k (sB L_k M) k st) {nr st'} (hmem : (nr, st') ∈ (ProbComp.eval (idealTick S H C t
    st)).support) : ExecStepOK (IdealExecInv M L_k (sB L_k M)) encIdealFull M L_k (sB L_k M) k
    (attestRealNetPort.reply (.inr nr)).length st st' := by
  let I := IdealExecInv M L_k (sB L_k M)
  have hdel (q : AttestBackQ) hq :=
    let ⟨hsim, _⟩ := fplatQuote_deliver_bounds ⟨hst.keys.1, hst.keys.2.1⟩ hst.sim q hq
    (⟨(by decide : (attestRealNetPort.reply (.inr .ack)).length ≤ 16).trans (by omega),
      ⟨hst.keys, hsim⟩, by enc_len [encIdealFull]⟩ : ExecStepOK I encIdealFull M L_k (sB L_k M) k
      (attestRealNetPort.reply (.inr .ack)).length st (st.1, (fplatQuoteOnBackdoor q st.2).2))
  have hstay : I (k + 1) st := ⟨hst.keys, attestStateSimBound_mono (Nat.le_succ k) hst.sim⟩
  rcases ht with rfl | rfl | rfl <;> dsimp only [idealTick] at hmem
  · supp_cases hmem
    cases st.2.keyGenPending <;> simp only [Bool.false_eq_true, ↓reduceIte]
    exacts [execStepOK_stay hstay, hdel _ (Or.inl rfl)]
  · cases hpa : st.2.pendingAttest <;> simp only [hpa] at hmem <;> supp_cases hmem
    · exact execStepOK_stay hstay
    · have ⟨h1, h2, h3, h4⟩ := hst.sim.slots.pendingAttest _ hpa
      exact hdel _ (.inr (.inl ⟨_, rfl, hsig _ _ _ _ _ hst.keys.2.1 hst.keys.2.2 h1 h2 h3 h4 ‹_›⟩))
  · cases hpv : st.2.pendingVerify <;> simp only [hpv] at hmem <;> supp_cases hmem
    exacts [execStepOK_stay hstay, hdel _ (Or.inr (Or.inr ⟨_, rfl⟩))]

end

/-- Under `attestExecCutSource control` (`Tests`), the untruncated ideal UC execution of
`fplatQuote.toProtocol` with `compSim (attestSim S H) A` (for any strict-PPT, request-cost-bounded
adversary `A`) is closed strict PPT in `(1^κ, z)` (`#10521`, `#5293`), requiring no
`SteadyAdversaryAdmissible`, `S.EUFCMA`, or `CollisionResistant H`. -/
theorem isPPT_ideal_exec_piPlatQuote_execCut (S : WordSignatureScheme) (H : List Bool → List Bool →
    List Bool) (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2) (encProd
    encBits encBits) encBits) {Q R : Type} (control : WordPort Q R) {A : ExecAdversary 2 AttestInput
    AttestOutput AttestNetQ AttestNetR Q R} (hAPPT : A.IsPPT attestRealNetPort control) (hACost :
    AdversaryRequestCostBounded attestRealNetPort control A) (C : Finset (Fin 2)) {Z : Environment 2
    AttestInput AttestOutput Q R} (hZ : (attestExecCutSource control).Tests attestPartyPort control
    A C Z) : IsPPT encBool (fun κ z => exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z
    κ z) := by
  have ⟨_, _, _, _, _⟩ := And.intro S.sign_ppt (And.intro S.verify_polyTime
    (And.intro (computableInPolyTime_quoteMsg hH) attestExec_idealHelpers_ppt))
  have ⟨_, _, _⟩ := attestExec_slotHelpers_ppt C
  let em κ := execMachine fplatQuote.toProtocol (attestSim S H) κ C
  let eh := ideal_handle_party_eq S H C
  let onP (pq : Fin 2 × AttestInput) (s : IdealFull) : Option AttestOutput × IdealFull :=
    (fun r => (r.1, s.1, r.2)) (fplatQuoteOnInputWith true pq.1 pq.2 s.2)
  refine (attestExec_isPPT_of_source decIdealFull C onP (idealTick S H C) (fun κ => (em κ).init)
    (fun κ => (em κ).handle) (fun κ {_ _} st => (eh κ _ _ st).1)
    (fun κ {_ _} st => (eh κ _ _ st).2.1) (fun κ {_ _} st => (eh κ _ _ st).2.2)
    (ideal_handle_inr_inr S H C)
    (by realize_ppt [onP, fplatQuoteOnInputWith, attestPartyPort, WordPort.party])
    (fun t => by cases t <;> realize_ppt [idealTick, fplatQuoteOnBackdoor, WordCodec.ofDecoder,
      attestRealNetPort, attestNetPort, WordPort.sum, WordPort.ofDecoder, attestSign, attestVerify])
    S hH control hAPPT hACost hZ (fun k => (k, { platformCorrupt := decide ((0 : Fin 2) ∈ C) }))
    (by realize_ppt) (fun κ => by simp [em, execMachine, Machine.comp, liftAdversary, attestSim,
      corruptRouter, IdealFunctionality.toProtocol, fplatQuote, fplatQuoteWith, Machine.liftRight])
    IdealExecInv (fun _ _ _ _ h => ⟨h, ⟨attestSlotsBound_default _ _, Or.inl rfl⟩⟩)
    (fun hk hst => ⟨hst.keys, attestStateSimBound_mono hk hst.sim⟩)
    fun {sB} hsig M L_k k κ _ st hk hq hst _ hy => attestExec_step_of_parts (encSt := encIdealFull)
      (IdealExecInv M L_k (sB L_k M)) (·.2.toAttestSlots) (·.2.params) (·.1.sk) (fun _ => onP)
      (idealTick S H C) _ hk C st hst.sim.slots (attestStateSimBound_toStateBound
        ⟨hst.keys.1, hst.keys.2.1⟩ hst.sim) hst.keys.2.2 ⟨hst.keys, attestStateSimBound_mono
        (Nat.le_succ k) hst.sim⟩ (eh κ _ _ st).1 (eh κ _ _ st).2.1 (eh κ _ _ st).2.2
      (ideal_handle_inr_inr S H C κ · st) (fun _ _ _ => ⟨rfl, rfl, fun h => ⟨hst.keys,
        ⟨h, hst.sim.params⟩⟩, by enc_len [onP, fplatQuoteOnInputWith, encIdealFull,
          length_encAttestState]⟩) (fun _ _ _ hm => ⟨fun ht => by simpa [idealTick, ht] using hm,
        fun ht => by simpa [idealTick, ht] using hm,
        fun ht => ideal_tick_bounds S H C hsig _ ht st hst hm⟩) hq hy).congr
    fun _ _ => exec_compSim .. ▸ rfl

end Cslib.Crypto.Protocols.UC.Attestation

end
