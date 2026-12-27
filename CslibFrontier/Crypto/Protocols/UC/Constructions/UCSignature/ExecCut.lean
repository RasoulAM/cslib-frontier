/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.StateCodec
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for the UC Signature Realization

Advancing `#10521` (and still subject to `#5293` and `#8377`; see the model boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean`, the signature
protocol `sigProtocol S` emulates the ideal signature functionality `fsig.toProtocol` from
`sigSource S ctl` into the uncapped target profile `sigTarget Q R := Profile.all sigIdealNetPort`.
Because `sigTarget` imposes no `Computational.ExecCap` (`AdversaryCap` or `ProtocolCap`) on the
untruncated ideal execution, it does not exclude environment–simulator echo-doubling loops on
unbounded control ports or self-echoing ideal simulators against `fsig`, and it does not supply
`Computational.Witness.isPPT_ideal_exec` (`#10521`).

This module introduces:

* the scheme-, protocol-, simulator-, adversary- (on `tester`), and corruption-set-independent
  source profile `sigExecCutSource ctl`, requiring `AdversaryRequestCostBounded` on adversaries
  (no `SteadyAdversaryAdmissible` needed because `compSim_sigSim_isPPT` holds for every strict-PPT
  adversary) and a uniform polynomial-time computable unary bound on the environment's total
  per-run `WordInterface.requestCost`;
* the `Computational.Profile.execCut`-hardened ideal target profile `sigExecCutTarget ctl` over
  `fsig.toProtocol` on `(sigPartyPort, sigBackPort)`;
* a uniform strict-PPT certificate `fsig_isPPT` for single-session `fsig` over
  `(sigPartyPort, sigBackPort)`, reusing `UCSignature.StateCodec`;
* general ideal-side `execCap_fsig_of_cost` (for any strict-PPT `AdversaryRequestCostBounded` ideal
  adversary), simulator-specific `execCap_fsig_sigSim_of_cost` and
  `execCap_fsig_compSim_sigSim_of_cost`, and real-side `execCap_sigProtocol_of_cost` (which derives
  `sigSource`'s `ProtocolCap` from `AdversaryRequestCostBounded` and the environment's
  `requestCost` bound, eliminating any protocol- or scheme-dependent condition from
  `sigExecCutSource`);
* `Profile.execCut`-hardened `sig_execCut_dummy_witness`, `sig_execCut_witness`, and
  `sig_emulatesOn_execCut`, together with closed uniform strict-PPT output laws
  `isPPT_ideal_exec_sig_execCut` and `isPPT_real_exec_sig_execCut` for both untruncated executions.

## Why `sigSim S` uses a reachable invariant instead of `AdversaryRequestCostBounded`

`AdversaryRequestCostBounded sigIdealNetPort sigRealNetPort (sigSim S)` is false for every
`S : WordSignatureScheme`, for two independent reasons: (1) `AdversaryRequestCostBounded`
quantifies over arbitrary states `(pk, sk) : List Bool × List Bool`, whereas `.inr .tickKeyGen`
emits `.deliverKeyGen pk` of length `pk.length + 4`; (2) `OracleComp.IsCostBounded` quantifies over
arbitrary oracle replies to `.pollSign`, whereas `.inr .tickSign` signs the returned message and
emits `.deliverSign sig`. Against `corruptRouter C (fsig.toProtocol κ C)` along a
`requestCost`-bounded environment, however, `(pk, sk)` is sampled from `S.keyGen κ`, every message
stored in `pendingSign` and every triple stored in `pendingVerify` comes from a bounded query, and
every signature delivered by `sigSim S` comes from `S.sign sk msg` on such a message. A four-field
reachable invariant (`SigStateBounded`) therefore caps every reply of `fsig` in polynomial time.

## Scope and model boundary

Every result lives in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, and is neither
unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation` nor the interactive
Turing machine UC theorem of [Canetti2004] (Section 2.3, Theorem 2) or [Canetti2020]:

* **Adversaries (`#5293`):** `sigExecCutSource` restricts general adversaries to
  `AdversaryRequestCostBounded sigRealNetPort ctl A` (strictly weaker than
  `SteadyAdversaryAdmissible`; `dummyAdversary` satisfies it via
  `sigExecCutSource_eligible_dummy`).
* **Environments (`#10521`):** admitted environments carry a uniform polynomial-time computable
  unary bound on total per-run `WordInterface.requestCost` over all (possibly untruncated) oracle
  replies, excluding environments whose outgoing query lengths depend on untruncated replies.
* **Corrupted signer sealed-key caveat (`#8377`):** as in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean` and
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean`, a corrupted signer
  (`0 ∈ C`) is controlled only through its party inputs with `(pk, sk)` sealed inside
  `sigResource S`; it neither learns `sk` nor chooses `pk`.
* **Pull-based scheduling and auxiliary input (`#8377`):** all operations are three-step pull
  exchanges scheduled by the adversary (`tickKeyGen`, `tickSign`, `tickVerify`), and
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigExecCutSource`: scheme- and simulator-independent source profile
  with `AdversaryRequestCostBounded` adversaries and polynomial-time `requestCost`-bounded
  environments.
* `Cslib.Crypto.Protocols.UC.sigExecCutTarget`: `Computational.Profile.execCut` ideal target
  profile for `fsig.toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.sigExecCutSource_eligible_dummy`: `dummyAdversary` is eligible in
  `sigExecCutSource sigRealNetPort`.
* `Cslib.Crypto.Protocols.UC.fsig_isPPT`: uniform strict-PPT certificate for `fsig`.
* `Cslib.Crypto.Protocols.UC.execCap_fsig_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fsig_sigSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fsig_compSim_sigSim_of_cost`: ideal-side `ExecCap` bounds.
* `Cslib.Crypto.Protocols.UC.execCap_sigProtocol_of_cost`: real-side `ExecCap` bound deriving
  `sigSource` test admission from `sigExecCutSource`.
* `Cslib.Crypto.Protocols.UC.sig_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.sig_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.sig_emulatesOn_execCut`: `Profile.execCut`-hardened witnesses and
  `Computational.EmulatesOn` for `sigProtocol S` realizing `fsig.toProtocol`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_sig_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_sig_execCut`: closed uniform strict-PPT output laws
  for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision (Cryptology ePrint Archive, Report 2003/239), Sections 2.2 and 2.3,
  Theorem 2.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped profiles -/

/-- Library definition (no cited definition): scheme-, protocol-, simulator-, and
corruption-set-independent source profile for `sigProtocol S` at control port `ctl` (`#10521`,
`#5293`, `#8377`). Adversaries satisfy `AdversaryRequestCostBounded` (no steadiness requirement),
and environments carry a uniform polynomial-time computable unary bound on their total per-run
`WordInterface.requestCost` over all oracle replies; `sigSource`'s `ProtocolCap` is derived from
these conditions by `execCap_sigProtocol_of_cost`. -/
@[expose] def sigExecCutSource {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 SigInput SigOutput SigNetQ Unit Q R where
  network := sigRealNetPort
  adversary A := AdversaryRequestCostBounded sigRealNetPort ctl A
  tester _ _ Z :=
    ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort ctl).requestCost (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `Computational.Profile.execCut`-hardened ideal target
profile for `fsig.toProtocol` at control port `ctl` (`#10521`), on `(sigPartyPort, sigBackPort)`
(whose routed network port is `sigIdealNetPort = (sigTarget Q R).network`). Unlike `sigTarget`, it
enforces full ideal-side `Computational.ExecCap` (`AdversaryCap` and `ProtocolCap`) on every
admitted test and supplies the target premise of `Computational.Witness.isPPT_ideal_exec`. -/
@[expose] def sigExecCutTarget {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 SigInput SigOutput SigBackQ SigBackR Q R :=
  Computational.Profile.execCut sigPartyPort sigBackPort ctl fsig.toProtocol

/-- Library infrastructure (no cited result): `dummyAdversary` is eligible in
`sigExecCutSource sigRealNetPort`. -/
theorem sigExecCutSource_eligible_dummy :
    (sigExecCutSource sigRealNetPort).Eligible sigRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort,
    adversaryRequestCostBounded_dummyAdversary 2 sigRealNetPort⟩

/-! ### 2. Uniform strict-PPT certificate for `fsig` and general `ExecCap` -/

private theorem fsig_preserve_onInput (req : List Bool) (s : SigState)
    (res : Option SigOutput × SigState)
    (hres : res ∈ (ProbComp.eval ((fsig.onInput (sigPartyPort.queryDecoder.decode req).1
      (sigPartyPort.queryDecoder.decode req).2).run s)).support) :
    (encSigState res.2).length ≤ (encSigState s).length +
      (12 * ((sigPartyPort.query (sigPartyPort.queryDecoder.decode req)).length +
        (sigBackPort.query (sigBackPort.queryDecoder.decode req)).length) + 12) := by
  let q := sigPartyPort.queryDecoder.decode req
  dsimp only [fsig, StateT.run] at hres
  supp_cases hres
  have h1 := length_encSigState_fsigOnInput_le q.1 q.2 s
  have h2 := sigInputWordSize_le_query q.2
  have h3 := length_sigIOPort_query_le_party q
  dsimp only [q] at h1 h2 h3 ⊢
  omega

private theorem fsig_preserve_onBackdoor (req : List Bool) (s : SigState)
    (res : SigBackR × SigState)
    (hres : res ∈ (ProbComp.eval
      ((fsig.onBackdoor (sigBackPort.queryDecoder.decode req)).run s)).support) :
    (encSigState res.2).length ≤ (encSigState s).length +
      (12 * ((sigPartyPort.query (sigPartyPort.queryDecoder.decode req)).length +
        (sigBackPort.query (sigBackPort.queryDecoder.decode req)).length) + 12) := by
  let b := sigBackPort.queryDecoder.decode req
  dsimp only [fsig, StateT.run] at hres
  supp_cases hres
  have h1 := length_encSigState_fsigOnBackdoor_le b s
  dsimp only [b] at h1 ⊢
  omega

/-- Library infrastructure (no cited result): single-session `fsig` is uniform strict PPT over
`sigPartyPort` and `sigBackPort` in this library's word model (yielding `fsig.toProtocol.IsPPT`
via `IdealFunctionality.IsPPT.toProtocol`). -/
theorem fsig_isPPT : fsig.IsPPT sigPartyPort sigBackPort := by
  let codec : WordCodec SigState := .ofDecoder sigStateDecoder
  refine ⟨{
    stateCodec := codec
    init := (show ComputableInPolyTime
        (fun p : ℕ × Finset (Fin 2) => encSigState { signerCorrupt := decide ((0 : Fin 2) ∈ p.2) })
        (encProd encUnary (encFinite (Finset (Fin 2)))) encBits from
      (ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Finset (Fin 2)))
        (tag := fun p : ℕ × Finset (Fin 2) => p.2)
        (branch := fun C _ => encSigState { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
        (by fun_prop) fun C => .const _)).isPPTOn.congr fun _ => by
      simp only [fsig, codec, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      rfl
    onInput := (show ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          let q := sigPartyPort.queryDecoder.decode p.1
          let r := fsigOnInput q.1 q.2 (sigStateDecoder.decode p.2)
          (sigPartyPort.reply r.1, encSigState r.2))
        (encProd encBits encBits) (encProd encBits encBits) from by
      have _ := computable_fsigOnInput
      realize_ppt).isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fsig, codec, ProbComp.eval_pure]
      rfl
    onBackdoor := (show ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          let r := fsigOnBackdoor (sigBackPort.queryDecoder.decode p.1) (sigStateDecoder.decode p.2)
          (sigBackPort.reply r.1, encSigState r.2))
        (encProd encBits encBits) (encProd encBits encBits) from by
      have _ := computable_fsigOnBackdoor
      realize_ppt).isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fsig, codec, ProbComp.eval_pure]
      rfl
    normalize := sigStateDecoder.computableInPolyTime.encoding_comp
    growth := fun w =>
      12 * ((sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length +
        (sigBackPort.query (sigBackPort.queryDecoder.decode w)).length) + 12
    growth_poly := by
      simpa only [encBits_apply, encUnary_apply, List.length_replicate] using
        (by realize_ppt : ComputableInPolyTime
          (fun w : List Bool =>
            12 * ((sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length +
              (sigBackPort.query (sigBackPort.queryDecoder.decode w)).length) + 12)
          encBits encUnary).polyBounded_length
    preserve_onInput := fsig_preserve_onInput
    preserve_onBackdoor := fsig_preserve_onBackdoor }⟩

/-- For an environment of polynomially bounded `WordInterface.requestCost`, every strict-PPT
simulator `Sim` satisfying `AdversaryRequestCostBounded` carries full `Computational.ExecCap`
against `fsig.toProtocol` (`#10521`), with no scheme or steadiness assumptions. -/
theorem execCap_fsig_of_cost {Q R : Type} {ctl : WordPort Q R}
    {Sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR Q R}
    (hSim : Sim.IsPPT sigIdealNetPort ctl)
    (hSimCost : AdversaryRequestCostBounded sigIdealNetPort ctl Sim)
    (C : Finset (Fin 2)) (Z : Environment 2 SigInput SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort ctl).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap sigPartyPort sigBackPort ctl fsig.toProtocol Sim C Z :=
  ⟨(hSim.liftAdversary (party := sigPartyPort)).replyCapOn_of_cost C Z hCost,
    (fsig_isPPT.toProtocol.corruptRouter
      (WordPort.computable_partyIndex sigIOPort)).replyCapOn_of_cost C
      (absorbAdversary C Sim Z)
      (hasPolyRequestCost_absorbAdversary sigPartyPort sigIdealNetPort ctl hSimCost C Z hCost)⟩

/-! ### 3. Key/signature length bounds and ideal-side `ExecCap` for `sigSim S` -/

/-- Explicit polynomial-time unary bounds on generated key lengths and signature lengths of `S`,
with the signature bound monotone in the message-length argument. -/
private theorem exists_key_sign_bounds (S : WordSignatureScheme) :
    ∃ (keyBound : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ),
      ComputableInPolyTime keyBound encUnary encUnary ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) (encProd encUnary encUnary)
        encUnary ∧
      (∀ κ L₁ L₂, L₁ ≤ L₂ → sigBound κ L₁ ≤ sigBound κ L₂) ∧
      (∀ κ keys, keys ∈ (ProbComp.eval (S.keyGen κ)).support →
        keys.1.length ≤ keyBound κ ∧
        ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
          sig.length ≤ sigBound κ msg.length) := by
  obtain ⟨ck, dk, hlenk⟩ := S.keyGen_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := S.sign_ppt.length_le
  refine ⟨fun κ => ck * (κ + 1) ^ dk,
    fun κ L => cs * (2 * (ck * (κ + 1) ^ dk) + L + 2) ^ ds, by fun_prop, by fun_prop,
    fun κ L₁ L₂ hL => Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds),
    fun κ keys hkeys => ?_⟩
  have hk := hlenk κ keys hkeys
  rw [length_encProd] at hk
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hk
  have h1 : keys.1.length ≤ ck * (κ + 1) ^ dk := by omega
  have h2 : keys.2.length ≤ ck * (κ + 1) ^ dk := by omega
  refine ⟨h1, fun msg sig hsig => (hlens (keys.2, msg) sig hsig).trans
    (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left ?_ ds))⟩
  rw [length_encProd]
  simp only [encBits_apply]
  omega

/-- Reachable field-length invariant on `SigState` during interaction with `sigSim S`. -/
private structure SigStateBounded (L_msg L_pk L_sig : ℕ) (s : SigState) : Prop where
  vk : ∀ pk, s.vk = some pk → pk.length ≤ L_pk
  pendingSign : ∀ msg, s.pendingSign = some msg → msg.length ≤ L_msg
  sigOut : ∀ sig, s.sigOut = some sig → sig.length ≤ L_sig
  pendingVerify : ∀ pk m sig, s.pendingVerify = some (pk, m, sig) →
    (encSigVerifyTriple (pk, m, sig)).length ≤ L_msg

private theorem sigSlots_onInput_bounded {L_msg L_pk L_sig : ℕ} {i : Fin 2} {x : SigInput}
    {p : SigSlots} {vk : Option (List Bool)}
    (hq : (sigPartyPort.query (i, x)).length ≤ L_msg)
    (hvk : ∀ pk, vk = some pk → pk.length ≤ L_pk)
    (hpSign : ∀ msg, p.pendingSign = some msg → msg.length ≤ L_msg)
    (hSigOut : ∀ sig, p.sigOut = some sig → sig.length ≤ L_sig) :
    (sigPartyPort.reply (p.onInput vk i x).1).length ≤ max L_pk (max L_sig L_msg) + 5 ∧
      (∀ msg, (p.onInput vk i x).2.pendingSign = some msg → msg.length ≤ L_msg) ∧
      (∀ sig, (p.onInput vk i x).2.sigOut = some sig → sig.length ≤ L_sig) := by
  have hx : (sigIOPort.query x).length ≤ L_msg :=
    (length_sigIOPort_query_le_party (i, x)).trans hq
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, ↓reduceIte, SigSlots.onSigner]
    · split_ifs <;> exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · refine ⟨?_, hpSign, hSigOut⟩
      cases h : vk with
      | none => simp [uc_sig_simps]
      | some pk => have := hvk pk h; simp only [Option.map_some, uc_sig_simps]; omega
    · split_ifs
      · refine ⟨by simp [uc_sig_simps], fun m hm => ?_, (fun _ h => by cases h)⟩
        cases hm
        exact (Nat.le_add_right msg.length 3).trans hx
      · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · refine ⟨?_, hpSign, hSigOut⟩
      cases h : p.sigOut with
      | none => simp [uc_sig_simps]
      | some sig => have := hSigOut sig h; simp only [Option.map_some, uc_sig_simps]; omega
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, one_ne_zero, ↓reduceIte, SigSlots.onVerifier]
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · split_ifs <;> exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · refine ⟨?_, hpSign, hSigOut⟩
      cases p.verifyOut <;> simp only [Option.map_none, Option.map_some, uc_sig_simps] <;> omega

private theorem sigSlots_onInput_pendingVerify_bounded {L_msg : ℕ} {i : Fin 2} {x : SigInput}
    {p : SigSlots} {vk : Option (List Bool)}
    (hq : (sigPartyPort.query (i, x)).length ≤ L_msg)
    (hpVer : ∀ pk m sig, p.pendingVerify = some (pk, m, sig) →
      (encSigVerifyTriple (pk, m, sig)).length ≤ L_msg) :
    ∀ pk m sig, (p.onInput vk i x).2.pendingVerify = some (pk, m, sig) →
      (encSigVerifyTriple (pk, m, sig)).length ≤ L_msg := by
  have hx : (sigIOPort.query x).length ≤ L_msg :=
    (length_sigIOPort_query_le_party (i, x)).trans hq
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, ↓reduceIte, SigSlots.onSigner] <;>
      (try split_ifs) <;> exact hpVer
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, one_ne_zero, ↓reduceIte, SigSlots.onVerifier]
    · exact hpVer
    · exact hpVer
    · exact hpVer
    · exact hpVer
    · split_ifs
      · intro pk' m' s' h
        cases h
        exact (Nat.le_add_right (encSigVerifyTriple (pk, msg, sig)).length 5).trans hx
      · exact hpVer
    · exact hpVer

private theorem fsig_sigSim_deliver_fit {C : Finset (Fin 2)} {κ b L : ℕ} {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (sO : State)
    (qDel : SigBackQ) (hL : 4 ≤ L)
    (hrun : ((corruptRouter C (fsig.toProtocol κ C)).handle (.inr (.inr qDel))).run s =
      pure (.inr .ack, (fsigOnBackdoor qDel s).2))
    {cont : RoutedNetR SigOutput SigBackR →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR)) α}
    (hnext : RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b L oracle
      (cont (.inr .ack)) (fsigOnBackdoor qDel s).2 sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b L oracle
      (ProbOracleComp.query (.inr (.inr qDel)) >>= cont) s sO :=
  RepliesFitOn.query_of_run_eq_pure (Sum.inr (.inr qDel)) s (fsigOnBackdoor qDel s).2 hrun
    (by simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      length_sigIdealNetPort_reply_inr]; exact hL)
    hnext

private theorem fsig_sigSim_poll_fit {C : Finset (Fin 2)} {κ b L : ℕ} {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (sO : State)
    (qPoll : SigBackQ) (rPoll : SigBackR)
    (hrun : ((corruptRouter C (fsig.toProtocol κ C)).handle (.inr (.inr qPoll))).run s =
      pure (.inr rPoll, s))
    (hlen : (sigIdealNetPort.reply (.inr rPoll)).length ≤ L)
    {after : RoutedNetR SigOutput SigBackR →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR)) α}
    (hafter : RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b L oracle (after (.inr rPoll)) s sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b L oracle
      (ProbOracleComp.query (.inr (.inr qPoll)) >>= after) s sO :=
  RepliesFitOn.query_of_run_eq_pure (.inr (.inr qPoll)) s s hrun
    (by simpa only [WordInterface.exec, WordInterface.sum, WordInterface.net] using hlen) hafter

private theorem fsig_sigSim_tick_fit (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {keys : List Bool × List Bool} (hpk : keys.1.length ≤ L_pk)
    (hsign : ∀ msg sig, msg.length ≤ L_msg → sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
      sig.length ≤ L_sig)
    (t : SigNetQ) {s : (corruptRouter C (fsig.toProtocol κ C)).State}
    (hs : SigStateBounded L_msg L_pk L_sig s) (sO : State)
    {cont : RoutedNetR SigOutput Unit × (List Bool × List Bool) →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR)) α}
    (hcont : ∀ s' : (corruptRouter C (fsig.toProtocol κ C)).State,
      SigStateBounded L_msg L_pk L_sig s' →
      RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
        oracle (cont (.inr (), keys)) s' sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle (Machine.liftRightProgram (partySpec 2 SigInput SigOutput)
        (((sigSim S κ C).handle (.inr t)).run keys) >>= cont) s sO := by
  let L := max L_pk (max L_sig L_msg) + 6
  cases t with
  | tickKeyGen =>
    simp only [sigSim, StateT.run, Machine.liftRightProgram_bind, Machine.liftRightProgram_pure,
      Machine.liftRightProgram_query, queryNet, bind_assoc, pure_bind]
    refine fsig_sigSim_deliver_fit sO (.deliverKeyGen keys.1) (by omega) rfl (hcont _ ?_)
    rcases fsigOnBackdoor_deliverKeyGen keys.1 s with h | ⟨-, -, h⟩ <;> rw [h]
    · exact hs
    · exact ⟨fun pk' h' => (Option.some.inj h') ▸ hpk, hs.pendingSign, hs.sigOut, hs.pendingVerify⟩
  | tickSign =>
    simp only [sigSim, StateT.run, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      queryNet, bind_assoc]
    refine fsig_sigSim_poll_fit sO .pollSign (.signPending s.pendingSign) rfl (by
      simp only [length_sigIdealNetPort_reply_inr]
      cases hp : s.pendingSign with
      | none => change 2 + 1 ≤ L; omega
      | some msg => have := hs.pendingSign msg hp; change msg.length + 1 + 2 + 1 ≤ L; omega) ?_
    cases hp : s.pendingSign with
    | none =>
      simpa only [Machine.liftRightProgram_pure, pure_bind] using hcont s hs
    | some msg =>
      simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
        Machine.liftRightProgram_query, Machine.liftRightProgram_pure, bind_assoc, pure_bind]
      refine RepliesFitOn.bind_sample_iff.mpr fun sig hsig => ?_
      have hlen := hsign msg sig (hs.pendingSign msg hp) hsig
      refine fsig_sigSim_deliver_fit sO (.deliverSign sig) (by omega) rfl (hcont _ ?_)
      rcases fsigOnBackdoor_deliverSign sig s with h | ⟨_, -, -, h⟩ <;> rw [h]
      · exact hs
      · exact ⟨hs.vk, (fun _ h' => by cases h'),
          fun s' h' => (Option.some.inj h') ▸ hlen, hs.pendingVerify⟩
  | tickVerify =>
    simp only [sigSim, StateT.run, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      queryNet, bind_assoc]
    refine fsig_sigSim_poll_fit sO .pollVerify (.verifyPending s.pendingVerify) rfl (by
      simp only [length_sigIdealNetPort_reply_inr]
      cases hp : s.pendingVerify with
      | none => change 3 + 1 ≤ L; omega
      | some tr =>
        obtain ⟨pk', m', sg'⟩ := tr
        have := hs.pendingVerify pk' m' sg' hp
        change (encSigVerifyTriple (pk', m', sg')).length + 1 + 3 + 1 ≤ L; omega) ?_
    cases hp : s.pendingVerify with
    | none =>
      simpa only [Machine.liftRightProgram_pure, pure_bind] using hcont s hs
    | some tr =>
      obtain ⟨pk', m', sg'⟩ := tr
      simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
        Machine.liftRightProgram_pure, bind_assoc, pure_bind]
      refine fsig_sigSim_deliver_fit sO (.deliverVerify (S.verify pk' m' sg'))
        (by omega) rfl (hcont _ ?_)
      rcases fsigOnBackdoor_deliverVerify (S.verify pk' m' sg') s with ⟨-, h⟩ | ⟨_, _, _, -, h⟩ <;>
        rw [h]
      · exact hs
      · exact ⟨hs.vk, hs.pendingSign, hs.sigOut, (fun _ _ _ h' => by cases h')⟩

private theorem fsig_sigSim_partyStep_fit {C : Finset (Fin 2)} {κ b L_msg L_pk L_sig : ℕ}
    {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {i : Fin 2} {x : SigInput} (hq : (sigPartyPort.query (i, x)).length ≤ L_msg)
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (hs : SigStateBounded L_msg L_pk L_sig s)
    (sO : State) {q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigBackQ}
    {rAct : Option SigOutput → execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR) q}
    {rNoop : execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR) q}
    (hrAct : ∀ o, ((WordInterface.exec sigPartyPort sigIdealNetPort).reply q (rAct o)).length ≤
      (sigPartyPort.reply o).length + 1)
    (hrNoop : ((WordInterface.exec sigPartyPort sigIdealNetPort).reply q rNoop).length ≤ 1)
    (hstep : ((corruptRouter C (fsig.toProtocol κ C)).handle q).run s =
        pure (rAct (fsigOnInput i x s).1, (fsigOnInput i x s).2) ∨
      ((corruptRouter C (fsig.toProtocol κ C)).handle q).run s = pure (rNoop, s))
    {cont : execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR) q →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR)) α}
    (hcont : ∀ r (s' : (corruptRouter C (fsig.toProtocol κ C)).State),
      SigStateBounded L_msg L_pk L_sig s' →
      RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
        oracle (cont r) s' sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle (ProbOracleComp.query q >>= cont) s sO := by
  rcases hstep with hact | hnoop
  · obtain ⟨hlen, hpS, hSO⟩ := sigSlots_onInput_bounded hq hs.vk hs.pendingSign hs.sigOut
    have hpV := sigSlots_onInput_pendingVerify_bounded (vk := s.vk) hq hs.pendingVerify
    exact RepliesFitOn.query_of_run_eq_pure q s (fsigOnInput i x s).2 hact
      ((hrAct _).trans (by dsimp only [fsigOnInput]; omega))
      (hcont _ _ ⟨hs.vk, hpS, hSO, hpV⟩)
  · exact RepliesFitOn.query_of_run_eq_pure q s s hnoop (hrNoop.trans (by omega)) (hcont _ s hs)

private theorem fsig_sigSim_runFrom_fit (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} {State α β : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {keys : (liftAdversary (sigSim S κ C)).State} (hpk : keys.1.length ≤ L_pk)
    (hsign : ∀ msg sig, msg.length ≤ L_msg → sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
      sig.length ≤ L_sig)
    {prog : ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) α} {k : ℕ} (hk : k ≤ L_msg)
    (hprog : OracleComp.IsCostBounded (WordInterface.exec sigPartyPort sigRealNetPort).requestCost
      prog k)
    (sO : State)
    {post : α × (liftAdversary (sigSim S κ C)).State → ProbOracleComp (execSpec 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)) β}
    (hpost : ∀ (y : α × (liftAdversary (sigSim S κ C)).State)
      (s : (corruptRouter C (fsig.toProtocol κ C)).State),
      SigStateBounded L_msg L_pk L_sig s →
      RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
        oracle (post y) s sO)
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (hs : SigStateBounded L_msg L_pk L_sig s) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle ((liftAdversary (sigSim S κ C)).runFrom prog keys >>= post) s sO := by
  induction hprog generalizing s with
  | pure a _ =>
    change RepliesFitOn _ _ _ _ _ _ ((liftAdversary _).runFrom (pure a) keys >>= post) s sO
    rw [Machine.runFrom_pure, pure_bind]
    exact hpost (a, keys) s hs
  | liftBind op cont m _ ih =>
    have hm : m ≤ L_msg := le_trans (Nat.le_add_right m _) hk
    rcases op with coin | (⟨i, x⟩ | (⟨i, x⟩ | t))
    · change RepliesFitOn _ _ _ _ _ _ ((liftAdversary _).runFrom
        (ProbOracleComp.sample (ProbComp.unifFin coin) >>= cont) keys >>= post) s sO
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc]
      exact .coin fun u => ih u hm hs
    · have hq : (sigPartyPort.query (i, x)).length ≤ L_msg :=
        Nat.le_of_succ_le (le_trans (Nat.le_add_left ((sigPartyPort.query (i, x)).length + 1) m) hk)
      change RepliesFitOn _ _ _ _ _ _ ((liftAdversary _).runFrom
        (ProbOracleComp.query (.inl (i, x)) >>= cont) keys >>= post) s sO
      rw [Machine.runFrom_bind, Machine.runFrom_query, bind_assoc,
        show ((liftAdversary (sigSim S κ C)).handle (.inl (i, x))).run keys =
          ProbOracleComp.query (Sum.inl (i, x)) >>= fun r => pure (r, keys) from rfl, bind_assoc]
      simp only [pure_bind]
      refine fsig_sigSim_partyStep_fit hq hs sO (q := .inl (i, x)) (rAct := id) (rNoop := none)
        (fun _ => Nat.le_succ _)
        (by simp [WordInterface.exec, WordInterface.sum, WordInterface.net, uc_sig_simps])
        ?_ fun r _ hs' => ih r hm hs'
      by_cases hi : i ∈ C
      · exact Or.inr
          ((congrArg (StateT.run · s) (corruptRouter_handle_inl_of_mem C _ hi x)).trans rfl)
      · exact Or.inl
          ((congrArg (StateT.run · s) (corruptRouter_handle_inl_of_notMem C _ hi x)).trans rfl)
    · have hq : (sigPartyPort.query (i, x)).length ≤ L_msg := Nat.le_of_succ_le (Nat.le_of_succ_le
        (le_trans (Nat.le_add_left (((sigPartyPort.query (i, x)).length + 1) + 1) m) hk))
      change RepliesFitOn _ _ _ _ _ _ ((liftAdversary _).runFrom
        (ProbOracleComp.query (.inr (.inl (i, x))) >>= cont) keys >>= post) s sO
      rw [Machine.runFrom_bind, Machine.runFrom_query, bind_assoc]
      have hsimp : ((liftAdversary (sigSim S κ C)).handle (.inr (.inl (i, x)))).run keys =
          ProbOracleComp.query (Sum.inr (Sum.inl (i, x))) >>= fun r =>
            pure (match r with | .inl out => .inl out | .inr _ => .inl none, keys) := by
        simp only [liftAdversary, Machine.liftRight, sigSim, StateT.run, queryNet,
          Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
          Machine.liftRightProgram_pure]
        exact congrArg (_ >>= ·) (funext fun r => by rcases r with out | _ <;> rfl)
      rw [hsimp, bind_assoc]
      simp only [pure_bind]
      refine fsig_sigSim_partyStep_fit hq hs sO (q := .inr (.inl (i, x))) (rAct := Sum.inl)
        (rNoop := Sum.inl none) (fun _ => le_rfl) le_rfl ?_ fun r _ hs' =>
        ih (match r with | .inl out => .inl out | .inr _ => .inl none) hm hs'
      by_cases hi : i ∈ C
      · exact Or.inl (by uc_norm [corruptRouter, routeNet, hi, ↓reduceIte,
          IdealFunctionality.toProtocol, fsig, StateT.run, StateT.run_map])
      · exact Or.inr (by uc_norm [corruptRouter, routeNet, hi, ↓reduceIte, StateT.run])
    · change RepliesFitOn _ _ _ _ _ _ ((liftAdversary _).runFrom
        (ProbOracleComp.query (.inr (.inr t)) >>= cont) keys >>= post) s sO
      rw [Machine.runFrom_bind, Machine.runFrom_query, bind_assoc,
        show ((liftAdversary (sigSim S κ C)).handle (.inr (.inr t))).run keys =
          Machine.liftRightProgram (partySpec 2 SigInput SigOutput)
            (((sigSim S κ C).handle (.inr t)).run (keys : List Bool × List Bool)) from rfl]
      exact fsig_sigSim_tick_fit S hpk hsign t hs sO
        (cont := fun p => (liftAdversary (sigSim S κ C)).runFrom (cont p.1) p.2 >>= post)
        fun _ hs' => ih (.inr ()) hm hs'

/-- `fsig.toProtocol` satisfies `Computational.ProtocolCap` against `sigSim S` whenever the
environment has a uniform polynomial-time unary `WordInterface.requestCost` bound, for every
`S : WordSignatureScheme` (no `EUFCMA` assumption). -/
private theorem protocolCap_fsig_sigSim_of_cost (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hCost : HasPolyRequestCost sigPartyPort sigRealNetPort Z) :
    Computational.ProtocolCap sigPartyPort sigBackPort fsig.toProtocol (sigSim S) C Z := by
  obtain ⟨keyBound, sigBound, hkeyPT, hsigPT, hsigMono, hKS⟩ := exists_key_sign_bounds S
  obtain ⟨B, hB, hZ⟩ := hCost
  refine ⟨fun e => max (keyBound e.secParam)
      (max (sigBound e.secParam (B (e.secParam, e.aux))) (B (e.secParam, e.aux))) + 6,
    by realize_ppt, fun e _ oracle sO s0 hs0 => ?_⟩
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs0
  dsimp only [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight, sigSim]
  refine RepliesFitOn.bind_sample_iff.mpr fun keys hkeys => ?_
  obtain ⟨hpk, hsign⟩ := hKS e.secParam keys hkeys
  rw [map_eq_bind_pure_comp]
  exact fsig_sigSim_runFrom_fit S (keys := keys) hpk
    (fun msg sig hm hsig => (hsign msg sig hsig).trans (hsigMono _ _ _ hm))
    le_rfl (hZ e.secParam e.aux) sO
    (fun y (s : (corruptRouter C (fsig.toProtocol e.secParam C)).State) _ => .pure y.1 s sO)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩

/-- For an environment of polynomially bounded `WordInterface.requestCost`, `sigSim S` carries full
`Computational.ExecCap` against `fsig.toProtocol` for every `S : WordSignatureScheme` (`#10521`). -/
theorem execCap_fsig_sigSim_of_cost (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort sigRealNetPort).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap sigPartyPort sigBackPort sigRealNetPort fsig.toProtocol (sigSim S) C Z :=
  ⟨Computational.ReplyCap.of_global Z C
      ((sigSim_isReplyBounded S).liftRight (iL := WordInterface.net sigPartyPort)),
    protocolCap_fsig_sigSim_of_cost S C Z hCost⟩

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and an environment of
polynomially bounded `WordInterface.requestCost`, `compSim (sigSim S) A` carries full
`Computational.ExecCap` against `fsig.toProtocol` for every `S : WordSignatureScheme` (`#10521`). -/
theorem execCap_fsig_compSim_sigSim_of_cost (S : WordSignatureScheme) {Q R : Type}
    {ctl : WordPort Q R} {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : A.IsPPT sigRealNetPort ctl)
    (hAcost : AdversaryRequestCostBounded sigRealNetPort ctl A) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort ctl).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap sigPartyPort sigBackPort ctl fsig.toProtocol
      (compSim (sigSim S) A) C Z := by
  refine ⟨((compSim_sigSim_isPPT S hA).liftAdversary (party := sigPartyPort)).replyCapOn_of_cost
      C Z hCost, ?_⟩
  change Computational.ReplyCap _ _ _ _ _ (absorbAdversary C (compSim (sigSim S) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_fsig_sigSim_of_cost S C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary sigPartyPort sigRealNetPort ctl hAcost C Z hCost)

/-! ### 4. Real-side `ExecCap` for `sigProtocol S` and signature-cut protocol -/

/-- Private resource identical to `sigResource S κ`, optionally truncating signatures to `cut`. -/
private def sigResourceAt (S : WordSignatureScheme) (cut : Option ℕ) (κ : ℕ) :
    Machine OracleSpec.empty sigResSpec where
  State := (List Bool × List Bool) × Bool
  init := do
    let keys ← S.keyGen κ
    return (keys, false)
  handle
    | .getKey => fun ((pk, sk), reg) => pure (if reg then some pk else none, ((pk, sk), reg))
    | .register => fun (keys, reg) => pure (!reg, (keys, true))
    | .sign msg => fun ((pk, sk), reg) =>
      if reg then do
        let sig ← ProbOracleComp.sample
          (match cut with | none => S.sign sk msg | some c => List.take c <$> S.sign sk msg)
        return (some sig, ((pk, sk), reg))
      else pure (none, ((pk, sk), reg))
    | .verify pk msg sig => fun st => pure (S.verify pk msg sig, st)

/-- Parameterized signature protocol: `none` agrees with `sigProtocol S`, `some c` cuts to `c`. -/
private def sigProtocolAt (S : WordSignatureScheme) (cut : Option ℕ) :
    Protocol 2 SigInput SigOutput SigNetQ Unit :=
  sigHybrid.close fun κ _ => sigResourceAt S cut κ

/-- Signature protocol whose internal signing resource truncates signatures to `cut` bits. -/
private abbrev sigProtocolCut (S : WordSignatureScheme) (cut : ℕ) :
    Protocol 2 SigInput SigOutput SigNetQ Unit :=
  sigProtocolAt S (some cut)

/-- Structured view of `(sigProtocol S κ C).State` for binary state encoding. -/
private structure SigProtFull where
  slots : SigSlots
  pk : List Bool
  sk : List Bool
  reg : Bool

private dec_structure encSigProtFull decSigProtFull : SigProtFull where
  slots : sigSlotsDecoder,
  pk : Decoder.bits,
  sk : Decoder.bits,
  reg : Decoder.bool

private def sigProtEquiv : SigSlots × (List Bool × List Bool) × Bool ≃ SigProtFull where
  toFun st := ⟨st.1, st.2.1.1, st.2.1.2, st.2.2⟩
  invFun s := (s.slots, (s.pk, s.sk), s.reg)
  left_inv _ := rfl
  right_inv _ := rfl

private def sigProtCodec : WordCodec (SigSlots × (List Bool × List Bool) × Bool) :=
  .ofDecoder (decSigProtFull.mapEquiv sigProtEquiv)

private theorem length_sigProtCodec (st : SigSlots × (List Bool × List Bool) × Bool) :
    (sigProtCodec.enc st).length =
      4 * (encSilentOption encBits st.1.pendingSign).length +
      4 * (encSilentOption encBits st.1.sigOut).length +
      4 * (encSilentOption encSigVerifyTriple st.1.pendingVerify).length +
      2 * (encSilentOption encBool st.1.verifyOut).length +
      2 * st.2.1.1.length + 2 * st.2.1.2.length + 16 := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, ⟨pk, sk⟩, reg⟩ := st
  have hreg : (encBool reg).length = 1 := by cases reg <;> rfl
  change (encSigProtFull ⟨⟨kp, ps, so, pv, vo⟩, pk, sk, reg⟩).length = _
  enc_len [encSigProtFull_apply, encSigProtFullFields, encSigSlots_apply, encSigSlotsFields,
    encSigVerifyTriple, hreg]

private theorem length_encSigProtFull (st : SigProtFull) :
    (encSigProtFull st).length =
      4 * (encSilentOption encBits st.slots.pendingSign).length +
      4 * (encSilentOption encBits st.slots.sigOut).length +
      4 * (encSilentOption encSigVerifyTriple st.slots.pendingVerify).length +
      2 * (encSilentOption encBool st.slots.verifyOut).length +
      2 * st.pk.length + 2 * st.sk.length + 16 :=
  length_sigProtCodec (sigProtEquiv.symm st)

private def sigProtOnParty (C : Finset (Fin 2)) (forCorrupt : Bool) (q : Fin 2 × SigInput)
    (st : SigProtFull) : Option SigOutput × SigProtFull :=
  if decide (q.1 ∈ C) == forCorrupt then
    let r := st.slots.onInput (if st.reg then some st.pk else none) q.1 q.2
    (r.1, { st with slots := r.2 })
  else (none, st)

private def sigProtTick (S : WordSignatureScheme) (cut : Option ℕ) (t : SigNetQ)
    (st : SigProtFull) : ProbComp SigProtFull :=
  match t with
  | .tickKeyGen =>
    if st.slots.keyGenPending then
      pure { st with
        slots := if !st.reg then { st.slots with keyGenPending := false } else st.slots
        reg := true }
    else pure st
  | .tickSign =>
    match st.slots.pendingSign with
    | some msg =>
      if st.reg then
        (fun sig => { st with
          slots := { st.slots with
            pendingSign := none
            sigOut := some (cut.elim sig (fun c => List.take c sig)) } }) <$> S.sign st.sk msg
      else pure st
    | none => pure st
  | .tickVerify =>
    match st.slots.pendingVerify with
    | some (pk', msg, sig) =>
      pure { st with
        slots := { st.slots with
          pendingVerify := none
          verifyOut := some (S.verify pk' msg sig) } }
    | none => pure st

private theorem sigProtEquiv_apply (st : SigSlots × (List Bool × List Bool) × Bool) :
    sigProtEquiv st = { slots := st.1, pk := st.2.1.1, sk := st.2.1.2, reg := st.2.2 } := rfl

private theorem sigProtEquiv_symm_apply (s : SigProtFull) :
    sigProtEquiv.symm s = (s.slots, (s.pk, s.sk), s.reg) := rfl

/-- Shared step characterization for `corruptRouter C (sigProtocolAt S cut κ C)`, covering both
the untruncated protocol (`cut = none`) and the signature-cut protocol (`cut = some c`). -/
private theorem sigProtocolAt_handle_eq (S : WordSignatureScheme) (cut : Option ℕ)
    (C : Finset (Fin 2)) (κ : ℕ)
    (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
    (st : SigSlots × (List Bool × List Bool) × Bool) :
    ((corruptRouter C (sigProtocolAt S cut κ C)).handle q).run st =
      match q with
      | .inl pq =>
        let r := sigProtOnParty C false pq (sigProtEquiv st)
        pure (r.1, sigProtEquiv.symm r.2)
      | .inr (.inl pq) =>
        let r := sigProtOnParty C true pq (sigProtEquiv st)
        pure (.inl r.1, sigProtEquiv.symm r.2)
      | .inr (.inr t) =>
        ProbOracleComp.sample ((fun st' => (.inr (), sigProtEquiv.symm st')) <$>
          sigProtTick S cut t (sigProtEquiv st)) := by
  have stateT_map : ∀ {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
      (f : α → β) (x : StateT σ m α) (s : σ),
      (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s := StateT.run_map
  obtain ⟨slots, ⟨pk, sk⟩, reg⟩ := st
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (_ | _ | _))
  · by_cases hi : i ∈ C <;>
      uc_norm [sigProtocolAt, corruptRouter, hi, ↓reduceIte,
        HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, sigHybrid,
        sigResourceAt, StateT.run, sigProtOnParty, sigProtEquiv]
  · by_cases hi : i ∈ C <;>
      uc_norm [sigProtocolAt, corruptRouter, routeNet, hi, ↓reduceIte,
        HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, sigHybrid,
        sigResourceAt, StateT.run, stateT_map, sigProtOnParty, sigProtEquiv]
  · cases hkg : slots.keyGenPending <;> cases reg <;>
      (uc_norm [sigProtocolAt, corruptRouter, routeNet, HybridFunctionality.close,
          HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceAt]
       uc_norm [StateT.run, stateT_map, sigProtTick, sigProtEquiv_apply, sigProtEquiv_symm_apply,
          hkg, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_true,
          Bool.and_false, Bool.true_and, Bool.false_and, ProbOracleComp.sample_pure, map_pure])
  · cases hp : slots.pendingSign <;> cases reg <;> cases cut <;>
      (uc_norm [sigProtocolAt, corruptRouter, routeNet, HybridFunctionality.close,
          HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceAt]
       uc_norm [StateT.run, stateT_map, sigProtTick, sigProtEquiv_apply, sigProtEquiv_symm_apply,
          hp, Option.elim, Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp,
          Function.comp_def, ProbOracleComp.sample_pure, map_pure])
  · cases hp : slots.pendingVerify <;>
      (uc_norm [sigProtocolAt, corruptRouter, routeNet, HybridFunctionality.close,
          HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceAt]
       uc_norm [StateT.run, stateT_map, sigProtTick, sigProtEquiv_apply, sigProtEquiv_symm_apply,
          hp, ↓reduceIte, ProbOracleComp.sample_pure, map_pure])

private theorem sigProtocol_handle_eq (S : WordSignatureScheme) (C : Finset (Fin 2)) (κ : ℕ)
    (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
    (st : SigSlots × (List Bool × List Bool) × Bool) :
    ((corruptRouter C (sigProtocol S κ C)).handle q).run st =
      match q with
      | .inl pq =>
        let r := sigProtOnParty C false pq (sigProtEquiv st)
        pure (r.1, sigProtEquiv.symm r.2)
      | .inr (.inl pq) =>
        let r := sigProtOnParty C true pq (sigProtEquiv st)
        pure (.inl r.1, sigProtEquiv.symm r.2)
      | .inr (.inr t) =>
        ProbOracleComp.sample ((fun st' => (.inr (), sigProtEquiv.symm st')) <$>
          sigProtTick S none t (sigProtEquiv st)) :=
  sigProtocolAt_handle_eq S none C κ q st

/-- Reachable field-length invariant on `(sigProtocol S κ C).State` (and `sigProtocolCut`). -/
private structure SigProtStateBounded (S : WordSignatureScheme) (L_msg L_pk L_sig : ℕ)
    (st : SigSlots × (List Bool × List Bool) × Bool) : Prop where
  pk : st.2.1.1.length ≤ L_pk
  sign : ∀ msg sig, msg.length ≤ L_msg → sig ∈ (ProbComp.eval (S.sign st.2.1.2 msg)).support →
    sig.length ≤ L_sig
  pendingSign : ∀ msg, st.1.pendingSign = some msg → msg.length ≤ L_msg
  sigOut : ∀ sig, st.1.sigOut = some sig → sig.length ≤ L_sig

private theorem sigProtocol_init_mem (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    {s0 : (corruptRouter C (sigProtocol S κ C)).State}
    (hs0 : s0 ∈ (corruptRouter C (sigProtocol S κ C)).init.eval.support) :
    s0.1 = {} ∧ s0.2.1 ∈ (ProbComp.eval (S.keyGen κ)).support := by
  simp only [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
    Machine.comp, sigHybrid, sigResource] at hs0
  supp_cases hs0 with ⟨_, ⟨keys, hkeys, rfl⟩, rfl⟩
  exact ⟨rfl, hkeys⟩

private theorem sigProtOnParty_bounded (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {L_msg L_pk L_sig : ℕ} (fc : Bool) {pq : Fin 2 × SigInput}
    (hq : (sigPartyPort.query pq).length ≤ L_msg)
    {st : SigSlots × (List Bool × List Bool) × Bool}
    (hst : SigProtStateBounded S L_msg L_pk L_sig st) :
    (sigPartyPort.reply (sigProtOnParty C fc pq (sigProtEquiv st)).1).length ≤
        max L_pk (max L_sig L_msg) + 5 ∧
      SigProtStateBounded S L_msg L_pk L_sig
        (sigProtEquiv.symm (sigProtOnParty C fc pq (sigProtEquiv st)).2) := by
  obtain ⟨slots, ⟨pk, sk⟩, reg⟩ := st
  dsimp only [sigProtOnParty, sigProtEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  by_cases hfc : (decide (pq.1 ∈ C) == fc) = true <;>
    simp only [hfc, ↓reduceIte, Bool.false_eq_true]
  · have hvk : ∀ p, (if reg then some pk else none) = some p → p.length ≤ L_pk := by
      intro p hp; cases reg <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        Option.some.injEq] at hp; exact hp ▸ hst.pk
    obtain ⟨hlen, hpS, hSO⟩ := sigSlots_onInput_bounded (L_msg := L_msg) hq hvk
      hst.pendingSign hst.sigOut
    exact ⟨hlen, ⟨hst.pk, hst.sign, hpS, hSO⟩⟩
  · exact ⟨by simp [uc_sig_simps], hst⟩

private theorem sigProtocol_handle_bounded (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ}
    {q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ}
    {st : (corruptRouter C (sigProtocol S κ C)).State}
    (hq : ((WordInterface.exec sigPartyPort sigRealNetPort).request q).length ≤ L_msg)
    (hst : SigProtStateBounded S L_msg L_pk L_sig st)
    {y : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) q × (corruptRouter C (sigProtocol S κ C)).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (sigProtocol S κ C)).handle q).run st))) :
    ((WordInterface.exec sigPartyPort sigRealNetPort).reply q y.1).length ≤
        max L_pk (max L_sig L_msg) + 6 ∧
      SigProtStateBounded S L_msg L_pk L_sig y.2 := by
  rw [show ((corruptRouter C (sigProtocol S κ C)).handle q).run st = _ from
    sigProtocol_handle_eq S C κ q st] at hy
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | t)
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    have hb := sigProtOnParty_bounded S (C := C) false hq hst
    exact ⟨hb.1.trans (Nat.le_succ _), hb.2⟩
  · have hq' : (sigPartyPort.query (i, x)).length ≤ L_msg := by
      change (sigPartyPort.query (i, x)).length + 1 ≤ L_msg at hq; omega
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    have hb := sigProtOnParty_bounded S (C := C) true hq' hst
    exact ⟨by simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      length_sigRealNetPort_reply_inl]; omega, hb.2⟩
  · rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hy
    supp_cases hy with ⟨st', hst', rfl⟩
    have hreply : (sigRealNetPort.reply (.inr () : RoutedNetR SigOutput Unit)).length ≤
        max L_pk (max L_sig L_msg) + 6 := by simp only [uc_sig_simps]; omega
    refine ⟨hreply, ?_⟩
    cases t <;> dsimp only [sigProtTick] at hst'
    · split_ifs at hst' <;> supp_cases hst'
      · exact ⟨hst.pk, hst.sign, hst.pendingSign, hst.sigOut⟩
      · exact ⟨hst.pk, hst.sign, hst.pendingSign, hst.sigOut⟩
      · exact hst
    · cases hp : (sigProtEquiv st).slots.pendingSign with
      | none => simp only [hp] at hst'; supp_cases hst'; exact hst
      | some msg =>
        simp only [hp] at hst'
        split_ifs at hst'
        · supp_cases hst' with ⟨sig, hsig, rfl⟩
          exact ⟨hst.pk, hst.sign, (fun _ h => by cases h),
            fun _ h => (Option.some.inj h) ▸ hst.sign _ sig (hst.pendingSign _ hp) hsig⟩
        · supp_cases hst'; exact hst
    · cases hp : (sigProtEquiv st).slots.pendingVerify with
      | none => simp only [hp] at hst'; supp_cases hst'; exact hst
      | some _ =>
        simp only [hp] at hst'; supp_cases hst'
        exact ⟨hst.pk, hst.sign, hst.pendingSign, hst.sigOut⟩

private theorem sigProtocol_repliesFitOn_of_cost (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} {State α : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    {prog : ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) α} {k : ℕ} (hk : k ≤ L_msg)
    (hprog : OracleComp.IsCostBounded (WordInterface.exec sigPartyPort sigRealNetPort).requestCost
      prog k)
    {st : (corruptRouter C (sigProtocol S κ C)).State}
    (hst : SigProtStateBounded S L_msg L_pk L_sig st) (sO : State) :
    RepliesFitOn (corruptRouter C (sigProtocol S κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle prog st sO := by
  induction hprog generalizing st sO with
  | pure a _ => exact .pure a st sO
  | liftBind op cont m _ ih =>
    rcases op with coin | q
    · exact .coin fun u => ih u (by simpa only [WordInterface.requestCost, Sum.elim_inl,
        Nat.add_zero] using hk) hst sO
    · have hq : ((WordInterface.exec sigPartyPort sigRealNetPort).request q).length ≤ L_msg := by
        change m + (((WordInterface.exec sigPartyPort sigRealNetPort).request q).length + 1) ≤
          L_msg at hk; omega
      have hm : m ≤ L_msg := by
        change m + (((WordInterface.exec sigPartyPort sigRealNetPort).request q).length + 1) ≤
          L_msg at hk; omega
      refine .query
        (fun x hx => (sigProtocol_handle_bounded S hq hst
          (ProbOracleComp.mem_support_of_mem oracle hx)).1)
        (fun x hx => ih x.1.1 hm (sigProtocol_handle_bounded S hq hst
          (ProbOracleComp.mem_support_of_mem oracle hx)).2 x.2)

private theorem protocolCap_sigProtocol_of_absCost (S : WordSignatureScheme) {Q R : Type}
    {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R} (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R)
    (hAbs : HasPolyRequestCost sigPartyPort sigRealNetPort (absorbAdversary C A Z)) :
    Computational.ProtocolCap sigPartyPort sigTickPort (sigProtocol S) A C Z := by
  obtain ⟨keyBound, sigBound, hkeyPT, hsigPT, hsigMono, hKS⟩ := exists_key_sign_bounds S
  obtain ⟨B, hB, hZ⟩ := hAbs
  refine ⟨fun e => max (keyBound e.secParam)
      (max (sigBound e.secParam (B (e.secParam, e.aux))) (B (e.secParam, e.aux))) + 6,
    by realize_ppt, fun e _ oracle sO s0 hs0 => ?_⟩
  obtain ⟨h0, hkeys⟩ := sigProtocol_init_mem S e.secParam C hs0
  obtain ⟨hpk, hsign⟩ := hKS e.secParam s0.2.1 hkeys
  exact sigProtocol_repliesFitOn_of_cost S oracle le_rfl (hZ e.secParam e.aux)
    ⟨hpk, fun msg sig hm hsig => (hsign msg sig hsig).trans (hsigMono _ _ _ hm),
      fun _ h => by simp [h0] at h, fun _ h => by simp [h0] at h⟩ sO

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and an environment of
polynomially bounded `WordInterface.requestCost`, the untruncated real execution of
`sigProtocol S` carries full `Computational.ExecCap` (`#10521`), for every
`S : WordSignatureScheme` (deriving `sigSource`'s `ProtocolCap` with no `EUFCMA` assumption). -/
theorem execCap_sigProtocol_of_cost (S : WordSignatureScheme) {Q R : Type} {ctl : WordPort Q R}
    {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : A.IsPPT sigRealNetPort ctl)
    (hAcost : AdversaryRequestCostBounded sigRealNetPort ctl A) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort ctl).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap sigPartyPort sigTickPort ctl (sigProtocol S) A C Z :=
  ⟨(hA.liftAdversary (party := sigPartyPort)).replyCapOn_of_cost C Z hCost,
    protocolCap_sigProtocol_of_absCost S C Z
      (hasPolyRequestCost_absorbAdversary sigPartyPort sigRealNetPort ctl hAcost C Z hCost)⟩

/-! ### 5. `Profile.execCut` witnesses and emulation -/

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2004] Theorem 2 / [Canetti2020]; two-party
static-corruption pull-based word-port model with corrupted signer sealed-key caveat `#8377`,
`dummyAdversary` only, and uniform environment `WordInterface.requestCost` bound): for an
EUF-CMA signature scheme `S`, `sigSim S` simulates `dummyAdversary` against `sigProtocol S` and
carries full ideal-side `Computational.ExecCap` into `sigExecCutTarget`. -/
theorem sig_execCut_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA) :
    Computational.Witness sigPartyPort sigRealNetPort
      (sigExecCutSource sigRealNetPort) (sigExecCutTarget sigRealNetPort)
      (sigProtocol S) fsig.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)) (sigSim S) :=
  (sig_dummy_witness S hS).mono id
    (fun C Z hZ => ⟨hZ.1, execCap_sigProtocol_of_cost S
      sigExecCutSource_eligible_dummy.1 sigExecCutSource_eligible_dummy.2 C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1, execCap_fsig_sigSim_of_cost S C Z hZ.2⟩)

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2004] Theorem 2 / [Canetti2020]; two-party
static-corruption pull-based word-port model with corrupted signer sealed-key caveat `#8377`,
`AdversaryRequestCostBounded` `#5293`, and uniform environment `WordInterface.requestCost` bound):
for an EUF-CMA signature scheme `S` and any `sigExecCutSource`-eligible adversary `A`,
`compSim (sigSim S) A` simulates `A` against `sigProtocol S` and carries full ideal-side
`Computational.ExecCap` into `sigExecCutTarget`. -/
theorem sig_execCut_witness (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (ctl : WordPort Q R) {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : (sigExecCutSource ctl).Eligible ctl A) :
    Computational.Witness sigPartyPort ctl
      (sigExecCutSource ctl) (sigExecCutTarget ctl)
      (sigProtocol S) fsig.toProtocol A (compSim (sigSim S) A) :=
  (sig_witness S hS ctl A ⟨hA.1, trivial⟩).mono id
    (fun C Z hZ => ⟨hZ.1, execCap_sigProtocol_of_cost S hA.1 hA.2 C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1, execCap_fsig_compSim_sigSim_of_cost S hA.1 hA.2 C Z hZ.2⟩)

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2004] Theorem 2 / [Canetti2020]; two-party
static-corruption pull-based word-port model with corrupted signer sealed-key caveat `#8377`,
`AdversaryRequestCostBounded` `#5293`, and uniform environment `WordInterface.requestCost` bound):
for an EUF-CMA signature scheme `S`, `sigProtocol S` emulates `fsig.toProtocol` from the
scheme-independent profile `sigExecCutSource ctl` into the `Profile.execCut`-hardened target
`sigExecCutTarget ctl` at every control port `ctl`. -/
theorem sig_emulatesOn_execCut (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (ctl : WordPort Q R) :
    Computational.EmulatesOn sigPartyPort ctl
      (sigExecCutSource ctl) (sigExecCutTarget ctl)
      (sigProtocol S) fsig.toProtocol :=
  fun _ hA => ⟨_, sig_execCut_witness S hS ctl hA⟩

/-! ### 6. Closed uniform strict-PPT output laws for untruncated executions

Because `.tickSign` emits signatures whose bit-length depends on the state `(sk, pendingSign)`
rather than the constant-size `.tickSign` request, `sigProtocol S` is not globally
`Machine.IsReplyBounded`, so `isPPT_real_exec_sig_execCut` routes through the signature-cut
protocol `sigProtocolCut` instead of `Protocol.IsPPT`. -/

/-- Under `sigExecCutSource ctl`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law (`ProbComp.eval`) of the untruncated ideal execution of `fsig.toProtocol` with
`compSim (sigSim S) A`, for every `S : WordSignatureScheme` (no `EUFCMA` assumption; `#10521`,
`#5293`, `#8377`). -/
theorem isPPT_ideal_exec_sig_execCut (S : WordSignatureScheme) {Q R : Type}
    (ctl : WordPort Q R) {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : (sigExecCutSource ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput Q R}
    (hZ : (sigExecCutSource ctl).Tests sigPartyPort ctl A C Z) :
    IsPPT encBool (fun κ z => exec fsig.toProtocol (compSim (sigSim S) A) C Z κ z) :=
  have hcaps := execCap_fsig_compSim_sigSim_of_cost S hA.1 hA.2 C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sigIOPort) fsig_isPPT.toProtocol
    (compSim_sigSim_isPPT S hA.1) hZ.1 C hcaps.1 hcaps.2

private theorem sigProtCut_handle_word (S : WordSignatureScheme) (C : Finset (Fin 2))
    (e : EnvParam)
    (req : (WordInterface.exec sigPartyPort sigRealNetPort).Channel × List Bool)
    (w : List Bool) :
    wordHandle (fun κ C => corruptRouter C (sigProtocolCut S e.replyBound κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigRealNetPort) (fun _ _ => sigProtCodec)
        ⟨e.secParam, e.replyBound, C⟩ req w =
      let st := sigProtEquiv (sigProtCodec.decode w)
      match req.1 with
      | .inl _ =>
        let r := sigProtOnParty C false (sigPartyPort.queryDecoder.decode req.2) st
        pure (sigPartyPort.reply r.1, encSigProtFull r.2)
      | .inr _ =>
        match sigRealNetPort.queryDecoder.decode req.2 with
        | .inl pq =>
          let r := sigProtOnParty C true pq st
          pure (sigRealNetPort.reply (.inl r.1), encSigProtFull r.2)
        | .inr t =>
          ProbOracleComp.sample ((fun st' => (sigRealNetPort.reply (.inr ()), encSigProtFull st'))
            <$> sigProtTick S (some e.replyBound) t st) := by
  rcases req with ⟨ch, reqW⟩
  dsimp only [wordHandle, WordInterface.exec, WordInterface.sum,
    WordInterface.decodeQuery, WordPort.sum]
  rcases ch with _ | _
  · erw [sigProtocolAt_handle_eq S (some e.replyBound) C e.secParam,
      ProbOracleComp.lowerWith_pure, map_pure]
    rfl
  · rcases hq : sigRealNetPort.queryDecoder.decode reqW with pq | t
    · erw [sigProtocolAt_handle_eq S (some e.replyBound) C e.secParam]
      dsimp only [WordInterface.net]
      rw [hq]
      dsimp only
      erw [ProbOracleComp.lowerWith_pure, map_pure]
      rfl
    · erw [sigProtocolAt_handle_eq S (some e.replyBound) C e.secParam]
      dsimp only [WordInterface.net]
      rw [hq]
      dsimp only
      erw [ProbOracleComp.lowerWith_sample, ← ProbOracleComp.sample_map, Functor.map_map]
      rfl

private theorem sigProtCutTick_ppt (S : WordSignatureScheme) :
    IsOraclePPTOn (Operation := WordInterface.empty.Channel)
      (encProd (encProd encUnary encSigProtFull) sigTickPort.query)
      (encProd encBits encBits)
      (fun p : (ℕ × SigProtFull) × SigNetQ =>
        ProbOracleComp.sample ((fun st' => (sigRealNetPort.reply (.inr ()), encSigProtFull st'))
          <$> sigProtTick S (some p.1.1) p.2 p.1.2)) := by
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have : Finite SigNetQ := Finite.of_equiv _ sigNetQEquiv.symm
  refine IsOraclePPTOn.finite_cases (Operation := WordInterface.empty.Channel)
    (tagEncoding := sigTickPort.query)
    (branch := fun t (p : (ℕ × SigProtFull) × SigNetQ) =>
      ProbOracleComp.sample ((fun st' => (sigRealNetPort.reply (.inr ()), encSigProtFull st'))
        <$> sigProtTick S (some p.1.1) t p.1.2))
    (.snd _ _) fun t => ?_
  cases t with
  | tickKeyGen => realize_ppt [sigProtTick, sigRealNetPort, WordPort.sum]
  | tickSign =>
    have hbody : IsPPTOn (encProd (encProd encUnary encSigProtFull) sigTickPort.query)
        (encProd encBits encBits) (fun p =>
          (fun st' => (sigRealNetPort.reply (.inr ()), encSigProtFull st')) <$>
            if p.1.2.slots.pendingSign.isSome && p.1.2.reg then
              (fun sig => { p.1.2 with
                slots := { p.1.2.slots with
                  pendingSign := none
                  sigOut := some (List.take p.1.1 sig) } }) <$>
                S.sign p.1.2.sk (p.1.2.slots.pendingSign.getD [])
            else pure p.1.2) := by realize_ppt [sigRealNetPort, WordPort.sum]
    exact (hbody.congr fun ⟨⟨cut, st⟩, _⟩ => by
      cases hps : st.slots.pendingSign <;> cases hreg : st.reg <;>
        simp [sigProtTick, hps, hreg]).isOraclePPTOn
  | tickVerify =>
    have hbody : ComputableInPolyTime
        (fun p : (ℕ × SigProtFull) × SigNetQ =>
          let st' := if p.1.2.slots.pendingVerify.isSome then
            let t := p.1.2.slots.pendingVerify.getD ([], [], [])
            { p.1.2 with
              slots := { p.1.2.slots with
                pendingVerify := none
                verifyOut := some (S.verify t.1 t.2.1 t.2.2) } }
          else p.1.2
          (sigRealNetPort.reply (.inr ()), encSigProtFull st'))
        (encProd (encProd encUnary encSigProtFull) sigTickPort.query)
        (encProd encBits encBits) := by realize_ppt [sigRealNetPort, WordPort.sum]
    exact (hbody.isPPTOn.congr fun ⟨⟨cut, st⟩, _⟩ => by
      cases hpv : st.slots.pendingVerify <;> simp [sigProtTick, hpv]).isOraclePPTOn

private theorem sigProtCut_handler_ppt (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    let iE := WordInterface.exec sigPartyPort sigRealNetPort
    IsOraclePPTOn (Operation := WordInterface.empty.Channel)
      (encHandlerCall encEnvParam (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun x => wordHandle (fun κ C => corruptRouter C (sigProtocolCut S x.1.replyBound κ C))
        WordInterface.empty iE (fun _ _ => sigProtCodec) ⟨x.1.secParam, x.1.replyBound, C⟩
        x.2.1 x.2.2) := by
  intro iE
  let EArg := encHandlerCall encEnvParam (encFinite iE.Channel) encBits
  have _ := computable_sigSlots_onSigner
  have _ := computable_sigSlots_onVerifier
  have _ := sigPartyPort.queryDecoder.computableInPolyTime
  have _ := sigRealNetPort.queryDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2)) encBool :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinEnum (Fin 2)) (tag := id)
      (branch := fun i _ => decide (i ∈ C)) (.id') fun _ => .const _
  have hparty (fc : Bool) : ComputableInPolyTime
      (fun p : (Fin 2 × SigInput) × SigProtFull => sigProtOnParty C fc p.1 p.2)
      (encProd sigPartyPort.query encSigProtFull) (encProd sigPartyPort.reply encSigProtFull) := by
    realize_ppt [sigProtOnParty, SigSlots.onInput, sigPartyPort, WordPort.party]
  have hst : ComputableInPolyTime
      (fun x : EnvParam × (iE.Channel × List Bool) × List Bool =>
        sigProtEquiv (sigProtCodec.decode x.2.2)) EArg encSigProtFull :=
    (decSigProtFull.computableInPolyTime.comp (show ComputableInPolyTime (fun x => x.2.2) EArg
      encBits by realize_ppt [EArg, encHandlerCall])).of_enc_eq fun _ => rfl
  refine (IsOraclePPTOn.finite_cases (Operation := WordInterface.empty.Channel)
      (tagEncoding := encFinite iE.Channel)
      (tag := fun x : EnvParam × (iE.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => match ch with
        | .inl () =>
          let r := sigProtOnParty C false (sigPartyPort.queryDecoder.decode x.2.1.2)
            (sigProtEquiv (sigProtCodec.decode x.2.2))
          pure (sigPartyPort.reply r.1, encSigProtFull r.2)
        | .inr () => match sigRealNetPort.queryDecoder.decode x.2.1.2 with
          | .inl pq =>
            let r := sigProtOnParty C true pq (sigProtEquiv (sigProtCodec.decode x.2.2))
            pure (sigRealNetPort.reply (.inl r.1), encSigProtFull r.2)
          | .inr t => ProbOracleComp.sample ((fun st' => (sigRealNetPort.reply (.inr ()),
              encSigProtFull st')) <$>
            sigProtTick S (some x.1.replyBound) t (sigProtEquiv (sigProtCodec.decode x.2.2))))
      (by realize_ppt [encHandlerCall]) ?_).of_eq
    fun x => (sigProtCut_handle_word S C x.1 x.2.1 x.2.2).symm
  rintro (⟨⟩ | ⟨⟩)
  · dsimp only; have _ := hparty false
    exact (show ComputableInPolyTime _ EArg _ by
      realize_ppt [EArg, encHandlerCall]).isPPTOn.isOraclePPTOn
  · dsimp only; have _ := hparty true
    refine (IsOraclePPTOn.ite (Operation := WordInterface.empty.Channel)
      (input := EArg) (output := encProd encBits encBits)
      (condition := fun x => (sigRealNetPort.queryDecoder.decode x.2.1.2).isLeft)
      (by realize_ppt [EArg, encHandlerCall, Sum.isLeft])
      ((show ComputableInPolyTime (fun x =>
          let r := sigProtOnParty C true
            ((sigRealNetPort.queryDecoder.decode x.2.1.2).elim id fun _ => (0, .keyGen))
            (sigProtEquiv (sigProtCodec.decode x.2.2))
          (sigRealNetPort.reply (.inl r.1), encSigProtFull r.2)) EArg (encProd encBits encBits) by
        realize_ppt [EArg, encHandlerCall, sigRealNetPort, WordPort.sum]).isPPTOn.isOraclePPTOn)
      ((sigProtCutTick_ppt S).preprocess (show ComputableInPolyTime (fun x =>
          ((x.1.replyBound, sigProtEquiv (sigProtCodec.decode x.2.2)),
            (sigRealNetPort.queryDecoder.decode x.2.1.2).elim (fun _ => .tickKeyGen) id))
        EArg (encProd (encProd encUnary encSigProtFull) sigTickPort.query) by
        realize_ppt [EArg, encHandlerCall, sigRealNetPort, WordPort.sum]))).of_eq fun x => ?_
    cases sigRealNetPort.queryDecoder.decode x.2.1.2 <;> rfl

private theorem sigProtOnParty_growth (C : Finset (Fin 2)) (fc : Bool) (q : Fin 2 × SigInput)
    (st : SigProtFull) :
    (encSigProtFull (sigProtOnParty C fc q st).2).length ≤
      (encSigProtFull st).length + 8 * (sigPartyPort.query q).length + 12 := by
  have h1 := length_sigIOPort_query_le_party q
  have h2 := sigInputWordSize_le_query q.2
  change (sigProtCodec.enc (sigProtEquiv.symm (sigProtOnParty C fc q st).2)).length ≤
    (sigProtCodec.enc (sigProtEquiv.symm st)).length + 8 * (sigPartyPort.query q).length + 12
  dsimp only [sigProtOnParty]
  by_cases h : (decide (q.1 ∈ C) == fc) = true
  · simp only [h, ↓reduceIte]
    let e0 : SigState :=
      { toSigSlots := st.slots, signerCorrupt := false, vk := if st.reg then some st.pk else none }
    have hfsig := length_encSigState_fsigOnInput_le q.1 q.2 e0
    have hl0 := length_encSigState e0
    have hl1 := length_encSigState (fsigOnInput q.1 q.2 e0).2
    rw [length_sigProtCodec, length_sigProtCodec]
    dsimp only [sigProtEquiv, Equiv.coe_fn_symm_mk, fsigOnInput, e0] at hfsig hl0 hl1 ⊢
    omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem sigProtCutTick_growth (S : WordSignatureScheme) (cut : ℕ) (t : SigNetQ)
    (st st' : SigProtFull) (hst' : st' ∈ (sigProtTick S (some cut) t st).eval.support) :
    (encSigProtFull st').length ≤ (encSigProtFull st).length + 4 * cut + 12 := by
  have hlenOpt : (encOption encBits none).length = 0 := rfl
  have hlenVer : ∀ b, (encOption encBool (some b)).length = 2 := by intro b; cases b <;> rfl
  cases t <;> dsimp only [sigProtTick, Option.elim] at hst'
  · split_ifs at hst' <;> supp_cases hst' <;>
      (try rw [length_encSigProtFull, length_encSigProtFull]) <;> (try dsimp only) <;> omega
  · cases hps : st.slots.pendingSign <;> rw [hps] at hst'
    · supp_cases hst'; omega
    · split_ifs at hst'
      · supp_cases hst' with ⟨sig, -, rfl⟩
        have htk := List.length_take_le cut sig
        have hlen1 : (encOption encBits (some (List.take cut sig))).length =
            (List.take cut sig).length + 1 := rfl
        rw [length_encSigProtFull, length_encSigProtFull]; dsimp only; omega
      · supp_cases hst'; omega
  · rcases hpv : st.slots.pendingVerify with _ | ⟨pk', msg', sig'⟩ <;>
      rw [hpv] at hst' <;> supp_cases hst'
    · omega
    · have hlen0 : (encOption encSigVerifyTriple none).length = 0 := rfl
      have _ := hlenVer (S.verify pk' msg' sig')
      rw [length_encSigProtFull, length_encSigProtFull]; dsimp only; omega

private theorem sigProtCut_preserve (S : WordSignatureScheme) (C : Finset (Fin 2)) (e : EnvParam)
    (req : (WordInterface.exec sigPartyPort sigRealNetPort).Channel × List Bool) (state : List Bool)
    (hstate : state ∈ Set.range sigProtCodec.enc) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle
      (fun κ C => corruptRouter C (sigProtocolCut S e.replyBound κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) (fun _ _ => sigProtCodec)
      ⟨e.secParam, e.replyBound, C⟩ req state)) :
    res.2 ∈ Set.range sigProtCodec.enc ∧
      res.2.length ≤ state.length +
        (8 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode req.2)).length +
          8 * (sigRealNetPort.query (sigRealNetPort.queryDecoder.decode req.2)).length +
          4 * e.replyBound + 12) := by
  obtain ⟨st0, rfl⟩ := hstate
  rw [sigProtCut_handle_word, sigProtCodec.decode_enc] at hres
  rcases req with ⟨ch, reqW⟩
  rcases ch with _ | _
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    refine ⟨⟨sigProtEquiv.symm _, rfl⟩, ?_⟩
    have := sigProtOnParty_growth C false (sigPartyPort.queryDecoder.decode reqW) (sigProtEquiv st0)
    have hstLen : (encSigProtFull (sigProtEquiv st0)).length = (sigProtCodec.enc st0).length := rfl
    dsimp only at this ⊢; omega
  · have hstLen : (encSigProtFull (sigProtEquiv st0)).length = (sigProtCodec.enc st0).length := rfl
    rcases hq : sigRealNetPort.queryDecoder.decode reqW with pq | t <;>
      dsimp only at hres <;> rw [hq] at hres
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      refine ⟨⟨sigProtEquiv.symm _, rfl⟩, ?_⟩
      have h1 := sigProtOnParty_growth C true pq (sigProtEquiv st0)
      have h2 : (sigPartyPort.query pq).length ≤ (sigRealNetPort.query (.inl pq)).length :=
        Nat.le_succ _
      dsimp only at h1 h2 hstLen ⊢; omega
    · rw [ProbOracleComp.support_sample] at hres
      supp_cases hres with ⟨st', hst', rfl⟩
      have htk := sigProtCutTick_growth S e.replyBound t (sigProtEquiv st0) st' hst'
      refine ⟨⟨sigProtEquiv.symm st', rfl⟩, ?_⟩
      dsimp only at htk ⊢; omega

private theorem closeProgram_sigProtocolCut_handle_eq (S : WordSignatureScheme)
    {C : Finset (Fin 2)} {κ L_msg L_pk L_sig cut : ℕ} (hcut : L_sig ≤ cut)
    (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
    (st : SigSlots × (List Bool × List Bool) × Bool)
    (hst : SigProtStateBounded S L_msg L_pk L_sig st) :
    (Machine.closeProgram
      (((corruptRouter C (sigProtocolCut S cut κ C)).handle q).run st)).eval =
    (Machine.closeProgram
      (((corruptRouter C (sigProtocol S κ C)).handle q).run st)).eval := by
  rw [sigProtocolAt_handle_eq S (some cut), sigProtocol_handle_eq]
  rcases q with pq | (pq | t)
  · rfl
  · rfl
  · cases t with
    | tickKeyGen | tickVerify => rfl
    | tickSign =>
      dsimp only
      cases hp : (sigProtEquiv st).slots.pendingSign with
      | none => simp only [sigProtTick, hp]; rfl
      | some msg =>
        cases hreg : (sigProtEquiv st).reg with
        | false => simp only [sigProtTick, hp, hreg, Bool.false_eq_true, ↓reduceIte]; rfl
        | true =>
          simp only [sigProtTick, hp, hreg, ↓reduceIte, Option.elim, Machine.closeProgram_sample,
            ProbComp.eval_map, ← PMF.bind_pure_comp, PMF.bind_bind,
            Function.comp_def, PMF.pure_bind]
          refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
          have htake := List.take_of_length_le
            ((hst.sign msg sig (hst.pendingSign msg hp) hsig).trans hcut)
          rw [htake]; rfl

private theorem sigProtocolCut_runFrom_eq_and_fit (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ L_msg L_pk L_sig cut : ℕ} (hcut : L_sig ≤ cut) (hL : max L_pk (max L_sig L_msg) + 6 ≤ cut)
    {α : Type} {prog : ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) α} {k : ℕ} (hk : k ≤ L_msg)
    (hprog : OracleComp.IsCostBounded (WordInterface.exec sigPartyPort sigRealNetPort).requestCost
      prog k)
    {st : (corruptRouter C (sigProtocolCut S cut κ C)).State}
    (hst : SigProtStateBounded S L_msg L_pk L_sig st) :
    (Machine.closeProgram ((corruptRouter C (sigProtocolCut S cut κ C)).runFrom prog st)).eval =
        (Machine.closeProgram ((corruptRouter C (sigProtocol S κ C)).runFrom prog st)).eval ∧
      RepliesFitOn (corruptRouter C (sigProtocolCut S cut κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigRealNetPort) cut cut
        (fun q => q.1.elim) prog st PUnit.unit := by
  induction hprog generalizing st with
  | pure a _ => exact ⟨rfl, .pure a st PUnit.unit⟩
  | liftBind op cont m _ ih =>
    rcases op with coin | q
    · have hm : m ≤ L_msg := by
        simpa only [WordInterface.requestCost, Sum.elim_inl, Nat.add_zero] using hk
      refine ⟨?_, .coin fun u => (ih u hm hst).2⟩
      exact (Machine.closeEval_runFrom_sample_bind (corruptRouter C (sigProtocolCut S cut κ C))
        (ProbComp.unifFin coin) cont st).trans
          ((congrArg _ (funext fun u => (ih u hm hst).1)).trans
            (Machine.closeEval_runFrom_sample_bind (corruptRouter C (sigProtocol S κ C))
              (ProbComp.unifFin coin) cont st).symm)
    · have ⟨hq, hm⟩ :
          ((WordInterface.exec sigPartyPort sigRealNetPort).request q).length ≤ L_msg ∧
          m ≤ L_msg := by
        change m + (((WordInterface.exec sigPartyPort sigRealNetPort).request q).length + 1) ≤
          L_msg at hk; omega
      have hstep := closeProgram_sigProtocolCut_handle_eq S (C := C) (κ := κ) hcut q st hst
      have hsupp : ∀ y ∈ (Machine.closeProgram
          (((corruptRouter C (sigProtocolCut S cut κ C)).handle q).run st)).eval.support,
          ((WordInterface.exec sigPartyPort sigRealNetPort).reply q y.1).length ≤ cut ∧
            SigProtStateBounded S L_msg L_pk L_sig y.2 := fun y hy => by
        rw [hstep] at hy
        obtain ⟨hl, hb⟩ := sigProtocol_handle_bounded S hq hst
          (mem_support_lowerWith_empty_of_mem_closeProgram cut _ hy)
        exact ⟨hl.trans hL, hb⟩
      have hxe : ∀ x ∈ (ProbOracleComp.runWith (fun q => q.1.elim)
          (ProbOracleComp.lowerWith WordInterface.empty cut
            (((corruptRouter C (sigProtocolCut S cut κ C)).handle q).run st)) PUnit.unit).support,
          x.1 ∈ (Machine.closeProgram
            (((corruptRouter C (sigProtocolCut S cut κ C)).handle q).run st)).eval.support := by
        intro x hx; rw [runWith_lowerWith_empty] at hx
        supp_cases hx with ⟨y, hy, heq⟩
        exact (Prod.mk.inj heq).1 ▸ hy
      refine ⟨?_, .query (fun x hx => (hsupp x.1 (hxe x hx)).1)
        (fun x hx => (ih x.1.1 hm (hsupp x.1 (hxe x hx)).2).2)⟩
      refine (Machine.closeEval_runFrom_query_bind (corruptRouter C (sigProtocolCut S cut κ C))
        q cont st).trans (Eq.trans ?_
          (Machine.closeEval_runFrom_query_bind (corruptRouter C (sigProtocol S κ C))
            q cont st).symm)
      change ((Machine.closeProgram
            (((corruptRouter C (sigProtocolCut S cut κ C)).handle q).run st)).eval.bind fun x =>
          Machine.closeEval ((corruptRouter C (sigProtocolCut S cut κ C)).runFrom (cont x.1) x.2)) =
        ((Machine.closeProgram
            (((corruptRouter C (sigProtocol S κ C)).handle q).run st)).eval.bind fun x =>
          Machine.closeEval ((corruptRouter C (sigProtocol S κ C)).runFrom (cont x.1) x.2))
      rw [hstep]
      refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
      rw [← hstep] at hy; exact (ih y.1 hm (hsupp y hy).2).1

private theorem sigProtocol_init_isPPT (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    IsPPTOn encEnvParam encBits
      (fun e : EnvParam =>
        sigProtCodec.enc <$> (corruptRouter C (sigProtocol S e.secParam C)).init) := by
  have _ := S.keyGen_ppt
  have hcomp : IsPPTOn encEnvParam encBits (fun e : EnvParam =>
      (fun keys => encSigProtFull ⟨{}, keys.1, keys.2, false⟩) <$> S.keyGen e.secParam) := by
    realize_ppt
  exact hcomp.congr fun e => by
    simp only [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, sigHybrid, sigResource, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    rfl

/-- Under `sigExecCutSource ctl`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law (`ProbComp.eval`) of the untruncated real execution of `sigProtocol S` with `A`, for
every `S : WordSignatureScheme` (no `EUFCMA` assumption; `#10521`, `#5293`, `#8377`). -/
theorem isPPT_real_exec_sig_execCut (S : WordSignatureScheme) {Q R : Type}
    (ctl : WordPort Q R) {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : (sigExecCutSource ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput Q R}
    (hZ : (sigExecCutSource ctl).Tests sigPartyPort ctl A C Z) :
    IsPPT encBool (fun κ z => exec (sigProtocol S) A C Z κ z) := by
  let Z' := absorbAdversary C A Z
  have hZ' : Z'.IsPPT sigPartyPort sigRealNetPort := hZ.1.absorbAdversary_of_reachable hA.1 C
    ((hA.1.liftAdversary (party := sigPartyPort)).replyCapOn_of_cost C Z hZ.2)
  obtain ⟨B, hB, hCost⟩ :=
    hasPolyRequestCost_absorbAdversary sigPartyPort sigRealNetPort ctl hA.2 C Z hZ.2
  obtain ⟨keyBound, sigBound, hkeyPT, hsigPT, hsigMono, hKS⟩ := exists_key_sign_bounds S
  let iE := WordInterface.exec sigPartyPort sigRealNetPort
  let cutFn (p : ℕ × List Bool) : ℕ :=
    max (keyBound p.1) (max (sigBound p.1 (B p)) (B p)) + 6
  let g (e : EnvParam) (w : List Bool) : ℕ :=
    8 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length +
    8 * (sigRealNetPort.query (sigRealNetPort.queryDecoder.decode w)).length + 4 * e.replyBound + 12
  have hgrowth :
      PolyBounded (fun x : EnvParam × List Bool => (encProd encEnvParam encBits x).length)
      (fun x => g x.1 x.2) := by
    simpa only [encUnary_apply, List.length_replicate] using (by realize_ppt [g] :
      ComputableInPolyTime (fun x : EnvParam × List Bool => g x.1 x.2)
        (encProd encEnvParam encBits) encUnary).polyBounded_length
  have hrun := WordCodec.isOraclePPTOn_run (Op := iE.Channel) (Ext := Empty)
    (codec := fun _ => sigProtCodec)
    (init := fun e => (corruptRouter C (sigProtocol S e.secParam C)).init)
    (handler := fun e => wordHandle (fun κ C => corruptRouter C (sigProtocolCut S e.replyBound κ C))
      WordInterface.empty iE (fun _ _ => sigProtCodec) ⟨e.secParam, e.replyBound, C⟩)
    (growth := g) hZ' (sigProtocol_init_isPPT S C) (sigProtCut_handler_ppt S C) hgrowth
    (sigProtCut_preserve S C)
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (⟨p.1, cutFn p, p.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by realize_ppt [cutFn]
  refine ((hrun.isPPTOn_runEmptyOracle.preprocess hprep).congr fun ⟨κ, z⟩ => ?_).isPPT
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  dsimp only [Function.comp_def, Machine.run, Machine.link]
  have hinit : (sigProtCodec.enc <$> (corruptRouter C (sigProtocol S κ C)).init).eval =
      (corruptRouter C (sigProtocol S κ C)).init.eval.map sigProtCodec.enc := ProbComp.eval_map _ _
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
    Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
    ProbComp.eval_bind, ProbComp.eval_map, hinit]
  refine (PMF.bind_map ((corruptRouter C (sigProtocol S κ C)).init.eval) sigProtCodec.enc _).trans
    (PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_)
  obtain ⟨h0, hkeys⟩ := sigProtocol_init_mem S κ C hs0
  obtain ⟨hpk, hsign⟩ := hKS κ s0.2.1 hkeys
  have hst0 : SigProtStateBounded S (B (κ, z)) (keyBound κ) (sigBound κ (B (κ, z))) s0 :=
    ⟨hpk, fun msg sig hm hsig => (hsign msg sig hsig).trans (hsigMono _ _ _ hm),
      fun _ h => by simp [h0] at h, fun _ h => by simp [h0] at h⟩
  obtain ⟨heq, hfit⟩ := sigProtocolCut_runFrom_eq_and_fit S (by dsimp only [cutFn]; omega)
    (le_rfl : _ ≤ cutFn (κ, z)) le_rfl (hCost κ z) hst0
  have hrw := runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
    (fun κ C => corruptRouter C (sigProtocolCut S (cutFn (κ, z)) κ C)) WordInterface.empty iE
    (fun _ _ => sigProtCodec) ⟨κ, cutFn (κ, z), C⟩ (cutFn (κ, z)) (Z' κ z)
    (fun q => q.1.elim) s0 PUnit.unit hfit
  rw [runWith_lowerWith_empty, runWith_empty_eq_map_run] at hrw
  have hfst := congrArg (PMF.map fun x => x.1.1) hrw
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp] at hfst
  exact hfst.trans (congrArg (PMF.map Prod.fst) heq)

end Cslib.Crypto.Protocols.UC
