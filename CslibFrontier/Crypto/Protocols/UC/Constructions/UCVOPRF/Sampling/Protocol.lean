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
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Fair-Coin Dyadic Verifiable `2HashDH` UC VOPRF Protocol and Sampling Bridge

Replaces every exact, non-dyadic `ProbComp.uniform` draw over `ZMod (F.order d)` and
`(ZMod (F.order d))ˣ` in `voprfRO`, `voprfHybrid`, and `voprfReal`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVOPRF/Protocol.lean`) with the fair-coin
approximate samplers `PrimeOrderGroupFamily.sampleExp`,
`PrimeOrderGroupFamily.sampleNonzeroExp`, and `OPRF.sampleUnitElemSampled` (reused directly from
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sampling.Protocol`, including Fermat
inversion via `Turing.MultiTapeTM.powMod`). Part of `#8377`, `#11047`, `#10521`, and `#17987`.

Because every outcome of `sampleUnitElemSampled` and `sampleNonzeroExp` corresponds to a genuine
unit of `ZMod (F.order d)`, the sampled hybrid handler's support is contained in the exact
handler's support. Both exact probability-`1` post-state honest-run correctness
(`voprfHonestRunSampled_runWith`) and nonzero honest-server DLEQ commitments
(`voprfHybridSampledHandle_deliverToServer_commit_ne_zero`) follow directly from their exact
counterparts in `UCVOPRF.Protocol`.

Initialization draws at most `1` nonzero server key via `sampleNonzeroExp` (when `0 ∉ C`; `0` draws
when `0 ∈ C`), and each activation of the composed `fro`-hybrid execution makes at most `2`
approximate draws (honest client `eval` samples `H₁` and a blinding unit; honest server
`deliverToServer` samples a nonzero DLEQ nonce and `H_chal`; `H₂` already uses `dyadicSample`),
giving `CloseTo` distance at most `(2 * q + 1) / 2 ^ κ` over any `q`-query-bounded or
`voprfReplyCap`-lowered `q`-query-bounded (`VOPRFElemBoundedAt`) absorbed execution.

## Model boundary

This module covers only the fair-coin protocol definitions, exact honest-run correctness, nonzero
DLEQ commitment support, and `CloseTo` closeness to `voprfReal` in this library's two-party,
single-session, static-corruption, pull-based, local programmable-RO UC model (not ITM UC
[Canetti2020]), inheriting the implicit setup/channel assumptions and RFC 9497 mode `0x01`
deviations of `UCVOPRF.Protocol`. No `Protocol.IsPPT` certificate is proved here: `voprfROSampled`
stores `secParam` inside `RandomOracleState` (via `fro`) and `voprfHybridSampled` stores
`desc : F.Desc` inside `VOPRFProtoState`, so `PPTCertificate.preserve` over unreachable states with
unbounded `outBits` or `PrimeOrderGroupFamily.Desc` requires a separate `κ`-fixed/clamped proxy.
All declarations are original formalizations for this library.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfROSampleDyadic`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfROSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHybridSampledHandle`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHybridSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfRealSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfHonestRunSampled`: fair-coin local random oracle, hybrid
  protocol, composed real protocol, and honest-run sequence.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfHonestRunSampled_runWith`: exact probability-`1` post-state
  honest-run correctness of `voprfHybridSampledHandle` under `C = ∅`.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfHybridSampledHandle_deliverToServer_commit_ne_zero`: honest
  server DLEQ responses in `voprfHybridSampledHandle` never produce zero commitments.
* `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_eval_exec_voprfRealSampled`,
  `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_eval_exec_voprfRealSampled_of_lowered`:
  `(2 * q + 1) / 2 ^ κ` closeness between `voprfRealSampled` and `voprfReal`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  verifiable `2HashDH` VOPRF protocol.
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992] (locator not
  verified): DLEQ proof of equality of discrete logarithms.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems*][FiatShamir1986] (locator not verified): Fiat–Shamir transform.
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
open scoped ENNReal NNReal

/-! ### Fair-coin dyadic verifiable `2HashDH` VOPRF protocol -/

/-- Fair-coin fresh-answer sampler for `voprfROSampled`, replacing `sampleUnitElem` with
`OPRF.sampleUnitElemSampled` on `hashGroup`, keeping `dyadicSample` on `hashOut`, and replacing
uniform `ZMod (F.order d)` with `PrimeOrderGroupFamily.sampleExp` on `hashChal`. -/
@[expose] noncomputable def voprfROSampleDyadic (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) : VOPRFROQuery F → ProbComp VOPRFROValue
  | .hashGroup d _ => do
    let (_, w) ← sampleUnitElemSampled F κ d
    return .groupElem w
  | .hashOut _ _ => do
    let y ← dyadicSample outBits κ
    return .digest y
  | .hashChal d _ => do
    let c ← F.toPrimeOrderGroupFamily.sampleExp κ d
    return .chal c

/-- Fair-coin local random oracle $\mathcal{F}_{\mathrm{ro}}$ instantiating `UC.fro 2` with
`voprfROSampleDyadic`. -/
noncomputable abbrev voprfROSampled (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    IdealFunctionality 2 (VOPRFROQuery F) VOPRFROValue (VOPRFROQuery F) VOPRFROValue :=
  fro 2 (voprfROSampleDyadic F outBits)

/-- Transition handler of `voprfHybridSampled`: replaces the client's exact uniform blinding draw in
`.inl (i, .eval inp)` with `OPRF.sampleUnitElemSampled F κ s.desc` and the server's exact uniform
nonzero DLEQ nonce draw in `.inr (.deliverToServer a)` with
`PrimeOrderGroupFamily.sampleNonzeroExp κ s.desc`, delegating every other branch (none of which
calls `ProbComp.uniform`) directly to `voprfHybridHandle`. -/
@[expose] noncomputable def voprfHybridSampledHandle (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × VOPRFInput) ⊕ VOPRFNetQ) (s : VOPRFProtoState F) :
    ProbOracleComp (partySpec 2 (VOPRFROQuery F) VOPRFROValue)
      (protocolSpec 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) VOPRFNetQ
        (VOPRFNetR F.Desc) q × VOPRFProtoState F) :=
  match q with
  | .inl (i, .eval inp) =>
    if i = 0 then pure (none, s)
    else if (1 : Fin 2) ∈ C then pure (none, s)
    else match s.clientPending with
      | none => do
        let hOpt ← callVRO 1 (.hashGroup s.desc inp)
        let (sc, _) ← ProbOracleComp.sample (sampleUnitElemSampled F κ s.desc)
        let a := blindWord F s.desc sc (extractVGroupElem hOpt)
        return (none, { s with
          clientPending := some { input := inp, blind := sc, blindedMsg := a }
          clientReady := none })
      | some _ => pure (none, s)
  | .inr (.deliverToServer a) => match s.pubKey with
    | none => pure (.ack, s)
    | some pk =>
      if allowVDeliverToServer F C s.desc s.used s.allowed s.serverResp
          (s.clientPending.map (·.blindedMsg)) a then do
        let b := F.smul (s.desc, s.key, a)
        let r ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleNonzeroExp κ s.desc)
        let tr := dleqCommitTranscript F s.desc pk a b (r : ZMod (F.order s.desc))
        let cOpt ← callVRO 0 (.hashChal s.desc tr)
        let c := extractVChal cOpt
        let sResp := dleqRespond F s.desc (r : ZMod (F.order s.desc))
          (c : ZMod (F.order s.desc)) (s.key : ZMod (F.order s.desc))
        return (.ack, { s with
          serverResp := some { evalElem := b, proof := { chal := c, resp := sResp } }
          used := s.used + 1 })
      else pure (.ack, s)
  | q' => voprfHybridHandle F C q' s

/-- Fair-coin two-party verifiable `2HashDH` VOPRF hybrid protocol, sampling the honest server's
nonzero key and DLEQ nonces with `PrimeOrderGroupFamily.sampleNonzeroExp` and client blinding
scalars with `OPRF.sampleUnitElemSampled`. -/
@[expose] noncomputable def voprfHybridSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) :
    HybridProtocol 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) VOPRFNetQ (VOPRFNetR F.Desc)
      (VOPRFROQuery F) VOPRFROValue := fun κ C => {
  State := VOPRFProtoState F
  init := do
    let d ← gen κ
    if (0 : Fin 2) ∈ C then
      return { desc := d, key := 0, pubKey := none }
    else
      let k ← F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d
      return { desc := d, key := k, pubKey := none }
  handle q s := voprfHybridSampledHandle F κ C q s }

/-- Composed fair-coin real-world verifiable `2HashDH` VOPRF protocol
`voprfHybridSampled^voprfROSampled`. -/
@[expose] noncomputable def voprfRealSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) :
    Protocol 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetQ F) (VOPRFRealNetR F) :=
  compose (voprfHybridSampled F gen) (voprfROSampled F outBits).toProtocol

/-- Honest-run sequence of `voprfHybridSampledHandle` under `C = ∅`, mirroring `voprfHonestRun`. -/
@[expose] noncomputable def voprfHonestRunSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (x : List Bool) (s : VOPRFProtoState F) :
    ProbOracleComp (partySpec 2 (VOPRFROQuery F) VOPRFROValue)
      (Option (VOPRFOutput F.Desc (List Bool)) × VOPRFProtoState F) := do
  let (_, s₀) ← voprfHybridSampledHandle F κ ∅ (.inr .publishPK) s
  let (_, s₁) ← voprfHybridSampledHandle F κ ∅ (.inl (0, .allow)) s₀
  let (_, s₂) ← voprfHybridSampledHandle F κ ∅ (.inl (1, .eval x)) s₁
  let (rB, s₃) ← voprfHybridSampledHandle F κ ∅ (.inr .readBlinded) s₂
  match (rB : VOPRFNetR F.Desc) with
  | VOPRFNetR.blinded (some a) =>
    let (_, s₄) ← voprfHybridSampledHandle F κ ∅ (.inr (.deliverToServer a)) s₃
    let (rR, s₅) ← voprfHybridSampledHandle F κ ∅ (.inr .readResponse) s₄
    match (rR : VOPRFNetR F.Desc) with
    | VOPRFNetR.response (some resp) =>
      let (_, s₆) ← voprfHybridSampledHandle F κ ∅ (.inr (.deliverToClient resp)) s₅
      voprfHybridSampledHandle F κ ∅ (.inl (1, .poll)) s₆
    | _ => pure (none, s₅)
  | _ => pure (none, s₃)

/-! ### Generic per-step `SubClose` bounds and exact support consequences -/

private theorem subClose_runWith_pure {Q S α : Type} {spec : Q → Type} {κ k : ℕ}
    (o₁ o₂ : (q : Q) → StateT S PMF (spec q)) (a : α) (s : S) :
    SubClose κ (ProbOracleComp.runWith o₁ (pure a) s) (ProbOracleComp.runWith o₂ (pure a) s) k := by
  simpa only [ProbOracleComp.runWith_pure] using SubClose.refl (PMF.pure (a, s))

section HybridSubClose

variable {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {C : Finset (Fin 2)} {S : Type}
  {o₁ o₂ : (q : Fin 2 × VOPRFROQuery F) → StateT S PMF (Option VOPRFROValue)}

private theorem subClose_hybrid_inl (ho : ∀ q ro, SubClose κ (o₁ q ro) (o₂ q ro) 1)
    {i : Fin 2} (hi : i ∉ C) (x : VOPRFInput) (p : VOPRFProtoState F) (ro : S) :
    SubClose κ (ProbOracleComp.runWith o₁ (voprfHybridSampledHandle F κ C (.inl (i, x)) p) ro)
      (ProbOracleComp.runWith o₂ (voprfHybridHandle F C (.inl (i, x)) p) ro) 2 := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · cases x with
    | serverEval _ =>
      simp only [voprfHybridSampledHandle, voprfHybridHandle, ↓reduceIte, hi, callVRO,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
      exact (ho (0, .hashGroup p.desc _) ro).bind (k₂ := 1) fun ⟨_, ro₁⟩ _ =>
        (ho (0, .hashOut _ _) ro₁).bind_left _
    | _ =>
      simp only [voprfHybridSampledHandle, voprfHybridHandle, ↓reduceIte, hi]
      exact subClose_runWith_pure _ _ _ _
  · cases x with
    | eval inp =>
      simp only [voprfHybridSampledHandle, voprfHybridHandle, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ↓reduceIte, hi, callVRO]
      cases p.clientPending with
      | some _ => exact subClose_runWith_pure _ _ _ _
      | none =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.bind_map,
          Function.comp_def]
        refine (ho (1, .hashGroup p.desc inp) ro).bind (k₂ := 1) fun ⟨hOpt, ro₁⟩ _ => ?_
        have hu := (subClose_sampleUnitElemSampled F κ p.desc).bind_left fun sw =>
          PMF.pure (((none : Option (VOPRFOutput F.Desc (List Bool))), { p with
            clientPending := some {
              input := inp, blind := sw.1
              blindedMsg := blindWord F p.desc sw.1 (extractVGroupElem hOpt) }
            clientReady := none }), ro₁)
        simpa only [sampleUnitElem, pmf_norm, Prod.map] using hu
    | _ =>
      simp only [voprfHybridSampledHandle, voprfHybridHandle, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ↓reduceIte, hi]
      exact subClose_runWith_pure _ _ _ _

private theorem subClose_hybrid_inr (ho : ∀ q ro, SubClose κ (o₁ q ro) (o₂ q ro) 1)
    (netQ : VOPRFNetQ) (p : VOPRFProtoState F) (ro : S) :
    SubClose κ (ProbOracleComp.runWith o₁ (voprfHybridSampledHandle F κ C (.inr netQ) p) ro)
      (ProbOracleComp.runWith o₂ (voprfHybridHandle F C (.inr netQ) p) ro) 2 := by
  cases netQ with
  | publishPK | registerPK _ =>
    dsimp only [voprfHybridSampledHandle, voprfHybridHandle]
    split_ifs <;> exact subClose_runWith_pure _ _ _ _
  | deliverToServer a =>
    dsimp only [voprfHybridSampledHandle, voprfHybridHandle]
    cases hpk : p.pubKey with
    | none => exact subClose_runWith_pure _ _ _ _
    | some pk =>
      dsimp only
      split_ifs <;> try exact subClose_runWith_pure _ _ _ _
      simp only [callVRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def]
      let b := F.smul (p.desc, p.key, a)
      let tail (o : (q : Fin 2 × VOPRFROQuery F) → StateT S PMF (Option VOPRFROValue)) (r : ℕ) :=
        (o (0, .hashChal p.desc
          (dleqCommitTranscript F p.desc pk a b (r : ZMod (F.order p.desc)))) ro).bind fun cr =>
          PMF.pure (((VOPRFNetR.ack : VOPRFNetR F.Desc), { p with
            serverResp := some { evalElem := b, proof := {
              chal := extractVChal cr.1
              resp := dleqRespond F p.desc (r : ZMod (F.order p.desc))
                (extractVChal cr.1 : ZMod (F.order p.desc)) (p.key : ZMod (F.order p.desc)) } }
            used := p.used + 1 }), cr.2)
      have hb : SubClose κ ((F.toPrimeOrderGroupFamily.sampleNonzeroExp κ p.desc).eval.bind
            (tail o₁))
          (((ProbComp.uniform (ZMod (F.order p.desc))ˣ).eval.map
            fun u : (ZMod (F.order p.desc))ˣ => u.val.val).bind (tail o₂)) (1 + 1) :=
        (subClose_sampleNonzeroExp F κ p.desc).bind fun r _ => (ho _ ro).bind_left _
      simpa only [PMF.bind_map, Function.comp_def, tail, b, hpk, ZMod.natCast_zmod_val] using hb
  | deliverToClient resp =>
    dsimp only [voprfHybridSampledHandle, voprfHybridHandle]
    cases p.pubKey <;> cases p.clientPending <;> try exact subClose_runWith_pure _ _ _ _
    dsimp only
    by_cases hall : allowVDeliverToClient F C p.desc p.serverResp resp = true <;>
      simp only [hall, Bool.false_eq_true, ↓reduceIte]
    · simp only [callVRO, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      refine (ho _ ro).bind (k₂ := 1) fun ⟨cOpt, ro₁⟩ _ => ?_
      dsimp only
      by_cases hch : (cOpt == some (.chal resp.proof.chal)) = true <;>
        simp only [hch, Bool.false_eq_true, ↓reduceIte]
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure]
        exact (ho _ ro₁).bind_left _
      · exact subClose_runWith_pure _ _ _ _
    · exact subClose_runWith_pure _ _ _ _
  | _ => exact subClose_runWith_pure _ _ _ _

end HybridSubClose

/-- Exact post-state honest-run correctness of `voprfHybridSampledHandle` under `C = ∅`: because
every draw of `sampleUnitElemSampled` and `sampleNonzeroExp` yields a genuine unit of
`ZMod (F.order s.desc)`, `voprfHonestRunSampled` succeeds with probability `1` and leaves the exact
same idle post-state as `voprfHonestRun_runWith`. -/
theorem voprfHonestRunSampled_runWith (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → DLEQTranscript → ZMod (F.order d))
    (x : List Bool) (s : VOPRFProtoState F)
    (hpk : s.pubKey = none ∨
      s.pubKey = some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)))
    (hkey : (s.key : ZMod (F.order s.desc)) ≠ 0)
    (hH1 : H₁ s.desc x ≠ 0) (hp : s.clientPending = none) (hr : s.serverResp = none)
    (hu : s.used ≤ s.allowed) :
    ProbOracleComp.runWith (fixedVOPRFRO F H₁ H₂ Hchal) (voprfHonestRunSampled F κ x s) () =
      let y := H₂ x (F.smul (s.desc, s.key, F.encode s.desc (H₁ s.desc x)))
      PMF.pure ((some (.value y), { s with
        pubKey := some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc))
        allowed := s.allowed + 1
        used := s.used + 1
        serverResp := none
        clientPending := none
        clientReady := some y }), ()) := by
  let o := fixedVOPRFRO F H₁ H₂ Hchal
  have ho : ∀ q u, SubClose κ (o q u) (o q u) 1 := fun q u => SubClose.refl (o q u)
  have hsub : SubClose κ (ProbOracleComp.runWith o (voprfHonestRunSampled F κ x s) ())
      (ProbOracleComp.runWith o (voprfHonestRun F x s) ()) 16 := by
    unfold voprfHonestRunSampled voprfHonestRun
    simp only [ProbOracleComp.runWith_bind]
    refine (subClose_hybrid_inr ho .publishPK s ()).bind (k₂ := 14) fun ⟨⟨_, s₀⟩, u₀⟩ _ => ?_
    refine (subClose_hybrid_inl ho (Finset.notMem_empty 0) .allow s₀ u₀).bind (k₂ := 12)
      fun ⟨⟨_, s₁⟩, u₁⟩ _ => ?_
    refine (subClose_hybrid_inl ho (Finset.notMem_empty 1) (.eval x) s₁ u₁).bind (k₂ := 10)
      fun ⟨⟨_, s₂⟩, u₂⟩ _ => ?_
    refine (subClose_hybrid_inr ho .readBlinded s₂ u₂).bind (k₂ := 8) fun ⟨⟨rB, s₃⟩, u₃⟩ _ => ?_
    rcases rB with _ | (_ | a) | _ | _ <;> try exact SubClose.refl _
    simp only [ProbOracleComp.runWith_bind]
    refine (subClose_hybrid_inr ho (.deliverToServer a) s₃ u₃).bind (k₂ := 6)
      fun ⟨⟨_, s₄⟩, u₄⟩ _ => ?_
    refine (subClose_hybrid_inr ho .readResponse s₄ u₄).bind (k₂ := 4) fun ⟨⟨rR, s₅⟩, u₅⟩ _ => ?_
    rcases rR with _ | _ | (_ | _) | _ <;> exact SubClose.refl _
  have hsupp := hsub.support_subset
  rw [show ProbOracleComp.runWith o (voprfHonestRun F x s) () = _ from
    voprfHonestRun_runWith F H₁ H₂ Hchal x s hpk hkey hH1 hp hr hu] at hsupp
  dsimp only at hsupp ⊢
  conv_lhs => rw [← PMF.bind_pure (ProbOracleComp.runWith o (voprfHonestRunSampled F κ x s) ())]
  exact (PMF.bind_congr_on_support _ _ _ fun z hz =>
    congrArg PMF.pure ((PMF.mem_support_pure_iff _ _).mp (hsupp hz))).trans (PMF.bind_const _ _)

/-- **Nonzero honest DLEQ commitments (sampled):** because `voprfHybridSampledHandle` draws the
DLEQ nonce from `sampleNonzeroExp`, every supported honest-server `deliverToServer a` response
against `fixedVOPRFRO` has nonzero reconstructed commitments `commitG` and `commitA`. -/
theorem voprfHybridSampledHandle_deliverToServer_commit_ne_zero
    (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (Hchal : (d : F.Desc) → DLEQTranscript → ZMod (F.order d))
    (a : List Bool) (s : VOPRFProtoState F)
    (hpk : s.pubKey =
      some (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc)))
    (hallow : allowVDeliverToServer F C s.desc s.used s.allowed s.serverResp
      (s.clientPending.map (·.blindedMsg)) a = true)
    {out : VOPRFNetR F.Desc} {s' : VOPRFProtoState F}
    (hm : ((out, s'), ()) ∈
      (ProbOracleComp.runWith (fixedVOPRFRO F H₁ H₂ Hchal)
        (voprfHybridSampledHandle F κ C (.inr (.deliverToServer a)) s) ()).support) :
    ∃ resp, s'.serverResp = some resp ∧
      (dleqVerifyTranscript F s.desc
        (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc))
        a resp.evalElem resp.proof).commitG ≠ F.encode s.desc 0 ∧
      (dleqVerifyTranscript F s.desc
        (F.encode s.desc ((s.key : ZMod (F.order s.desc)) • F.generator s.desc))
        a resp.evalElem resp.proof).commitA ≠ F.encode s.desc 0 :=
  voprfHybridHandle_deliverToServer_commit_ne_zero F C H₁ H₂ Hchal a s hpk hallow
    ((subClose_hybrid_inr (fun q u => SubClose.refl (fixedVOPRFRO F H₁ H₂ Hchal q u))
      (.deliverToServer a) s ()).support_subset hm)

/-! ### Protocol closeness bridge: `voprfRealSampled` vs `voprfReal` -/

open Classical in
private noncomputable abbrev realFnSampled (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  froRealFnHandler (voprfHybridSampledHandle F κ C) (voprfROSampleDyadic F outBits) κ C

private def ROValFits (F : DecodablePrimeOrderGroupFamily) (m : ℕ) (q : VOPRFROQuery F) (v) :=
  VOPRFROReplyFits F m q v ∧ match q with
    | .hashGroup d' _ => F.isElem (d', extractVGroupElem (some v)) = true
    | .hashOut _ _ => (encNat (extractVDigest (some v))).length ≤ m
    | .hashChal d' _ => (encNat (extractVChal (some v))).length ≤ (encNat (F.order d')).length

private def RealFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (st : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)) :=
  st.1.desc = d ∧ (∀ w, st.1.pubKey = some w → w.length ≤ F.elemLenBound d) ∧
  VOPRFReplyFits F d (outBits κ) (.inr (.inr (.inl .readResponse))) (.inr (.inl (.response
    st.1.serverResp))) ∧ (∀ s, st.1.clientPending = some s → s.blindedMsg.length ≤ F.elemLenBound d)
  ∧ (∀ y, st.1.clientReady = some y → (encNat y).length ≤ outBits κ) ∧
    ∀ q v, st.2 q = some v → ROValFits F (outBits κ) q v

section RealBridge

variable {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
  {d : F.Desc}

open Classical in
private theorem subClose_stepVRO (roQ : VOPRFROQuery F)
    (ro : VOPRFROQuery F → Option VOPRFROValue) :
    SubClose κ (froStepFn (voprfROSampleDyadic F outBits) κ roQ ro)
      (stepVROFn F outBits κ roQ ro) 1 := by
  dsimp only [froStepFn, stepVROFn]
  cases hlu : ro roQ with
  | some v =>
    rw [RandomOracle.answer_of_some _ ro roQ v hlu, RandomOracle.answer_of_some _ ro roQ v hlu]
    exact SubClose.refl _
  | none =>
    rw [RandomOracle.answer_of_none _ ro roQ hlu, RandomOracle.answer_of_none _ ro roQ hlu]
    refine SubClose.map ?_ (fun v => (v, Function.update ro roQ (some v)))
    cases roQ with
    | hashGroup d' _ =>
      simpa only [voprfROSampleDyadic, voprfROSample, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_map, Function.comp_def, Prod.map, id_eq] using
        (subClose_sampleUnitElemSampled F κ d').bind_left fun p =>
          PMF.pure (VOPRFROValue.groupElem p.2)
    | hashOut _ _ => exact SubClose.refl _
    | hashChal d' _ =>
      simpa only [voprfROSampleDyadic, voprfROSample, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_map, Function.comp_def] using
        (subClose_sampleExp F κ d').bind_left fun c => PMF.pure (VOPRFROValue.chal c)

open Classical in
private theorem subClose_realFnStep
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (st : VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)) :
    SubClose κ (realFnSampled F outBits κ C q st) (voprfRealFnHandler F outBits κ C q st) 2 := by
  have hparty : ∀ (pq : Fin 2 × VOPRFROQuery F) ro,
      SubClose κ (froPartyFn (voprfROSampleDyadic F outBits) κ C pq ro)
        (fnVPartyRO F outBits κ C pq ro) 1 := fun ⟨_, roQ⟩ ro => by
    dsimp only [froPartyFn, fnVPartyRO]
    split_ifs
    · exact SubClose.refl _
    · exact (subClose_stepVRO roQ ro).map _
  rcases st with ⟨p, ro⟩
  rcases q with ⟨i, x⟩ | (_ | (netQ | (⟨i, roQ⟩ | roQ)))
  · dsimp only [realFnSampled, froRealFnHandler, voprfRealFnHandler]
    split_ifs with hi
    · exact SubClose.refl _
    · exact (subClose_hybrid_inl hparty hi x p ro).map _
  · exact SubClose.refl _
  · exact (subClose_hybrid_inr hparty netQ p ro).map _
  · dsimp only [realFnSampled, froRealFnHandler, voprfRealFnHandler]
    split_ifs
    · exact ((subClose_stepVRO roQ ro).map _).mono (Nat.le_succ 1)
    · exact SubClose.refl _
  · exact ((subClose_stepVRO roQ ro).map _).mono (Nat.le_succ 1)

open Classical in
private theorem vro_fits {ro roQ x} (hro : ∀ q v, ro q = some v → ROValFits F (outBits κ) q v)
    (hx : x ∈ (stepVROFn F outBits κ roQ ro).support) :
    ROValFits F (outBits κ) roQ x.1 ∧ ∀ q v, x.2 q = some v → ROValFits F (outBits κ) q v :=
  mem_support_answer_pred hro (fun _ hv => by
    cases roQ <;> supp_cases hv [voprfROSample, sampleUnitElem, pmf_norm]
    · exact ⟨F.length_encode_le_elemLenBound _ _, F.isElem_encode _ _⟩
    · exact (fun h => ⟨h, h⟩) (mem_support_dyadicSample_length outBits κ (by assumption))
    · exact ⟨length_encNat_mono ‹ZMod _›.val_lt.le, length_encNat_mono ‹ZMod _›.val_lt.le⟩) hx

private theorem eq_map_pure {Q S α β : Type} {spec : Q → Type} {o : (q : Q) → StateT S PMF (spec q)}
    {a : α} {s : S} {g : α × S → β} {y} (h : y ∈ ((ProbOracleComp.runWith o (pure a) s).map
    g).support) : y = g (a, s) := by simpa [ProbOracleComp.runWith_pure, PMF.pure_map] using h

open Classical in
private theorem realFnHandler_replyFits (q st) (hs : RealFits F outBits κ d st) (x)
    (hx : x ∈ (voprfRealFnHandler F outBits κ C q st).support) :
    VOPRFReplyFits F d (outBits κ) q x.1 ∧ RealFits F outBits κ d x.2 := by
  have h0 := hs
  rcases st, q, hs with ⟨⟨p, ro⟩, ⟨i, inp⟩ | (_ | (nq | roQ)), rfl, hpk, hr, hp, hy, hro⟩
  · by_cases hi : i ∈ C
    · exact (by simpa [voprfRealFnHandler, hi] using hx : x = (none, (p, ro))) ▸ ⟨trivial, h0⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> cases inp <;>
      simp only [voprfRealFnHandler, voprfHybridHandle, hi, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ↓reduceIte] at hx
    case inl.serverEval _ =>
      supp_cases hx [callVRO, fnVPartyRO, hi, runWith_norm, pmf_norm] with ⟨_, h1, _, h2, rfl⟩
      exact (fun v => ⟨v.1.2, rfl, hpk, hr, hp, hy, v.2⟩) (vro_fits (vro_fits hro h1).2 h2)
    case inr.eval _ =>
      cases hcp : p.clientPending <;> simp only [hcp] at hx <;>
        try exact eq_map_pure hx ▸ ⟨trivial, h0⟩
      supp_cases hx [callVRO, fnVPartyRO, hi, runWith_norm, pmf_norm] with ⟨_, h1, _, -, rfl⟩
      exact ⟨trivial, rfl, hpk, hr, fun _ h => Option.some.inj h ▸
        length_smul_le_elemLenBound_of_isElem F (vro_fits hro h1).1.2, nofun, (vro_fits hro h1).2⟩
    all_goals exact eq_map_pure hx ▸ ⟨by first
      | exact trivial
      | exact match h : p.pubKey with | none => trivial | some _ => ⟨rfl, hpk _ h⟩
      | exact match h : p.clientReady with | none => trivial | some _ => hy _ h, h0⟩
  · exact (PMF.mem_support_pure_iff _ _).mp hx ▸ ⟨trivial, h0⟩
  · cases nq with
    | readParams => exact eq_map_pure hx ▸ ⟨⟨rfl, hpk⟩, h0⟩
    | readResponse => exact eq_map_pure hx ▸ ⟨hr, h0⟩
    | readBlinded => exact eq_map_pure hx ▸
        ⟨by cases h : p.clientPending <;> simp [h, VOPRFReplyFits, hp], h0⟩
    | publishPK | registerPK _ =>
      dsimp only [voprfRealFnHandler, voprfHybridHandle] at hx
      split_ifs at hx with hc <;> try exact eq_map_pure hx ▸ ⟨trivial, h0⟩
      exact eq_map_pure hx ▸ ⟨trivial, rfl, fun _ h => Option.some.inj h ▸ by first
        | exact F.length_encode_le_elemLenBound _ _
        | exact (F.exists_decode_eq_some_of_isElem hc.2.2.1).elim fun P hP =>
            hP.2 ▸ F.length_encode_le_elemLenBound _ P, hr, hp, hy, hro⟩
    | deliverToServer a =>
      cases hpk' : p.pubKey <;> cases hall : allowVDeliverToServer F C p.desc p.used p.allowed
          p.serverResp (p.clientPending.map (·.blindedMsg)) a
      case some.true _ =>
        supp_cases hx [voprfRealFnHandler_net_deliverServer _ _ _ _ a hpk' hall]
          with ⟨_, _, hc, rfl⟩
        exact (fun v => ⟨trivial, rfl, hpk, fun _ h => Option.some.inj h ▸
          ⟨length_smul_le_elemLenBound_of_isElem F (allowVDeliverToServer_honest hall).2,
            v.1.2, length_encNat_mono (ZMod.val_lt _).le⟩, hp, hy, v.2⟩) (vro_fits hro hc)
      all_goals exact (by simpa [voprfRealFnHandler, voprfHybridHandle, hpk', hall] using hx :
        x = (_, (p, ro))) ▸ ⟨trivial, h0⟩
    | deliverToClient resp =>
      cases hpk' : p.pubKey <;> cases hcp : p.clientPending <;>
        cases hall : allowVDeliverToClient F C p.desc p.serverResp resp
      case some.some.true _ _ =>
        supp_cases hx [voprfRealFnHandler_net_deliverClient _ _ _ _ resp hpk' hcp hall]
          with ⟨_, hc, ⟨-, _, hy', rfl⟩ | ⟨-, rfl⟩⟩
        · exact ⟨trivial, rfl, hpk, fun r h => if hc0 : (0 : Fin 2) ∈ C then hr r (by simpa only
            [hc0, ↓reduceIte] using h) else by simp [hc0] at h, nofun, fun _ h => Option.some.inj h
            ▸ (vro_fits (vro_fits hro hc).2 hy').1.2, (vro_fits (vro_fits hro hc).2 hy').2⟩
        · exact ⟨trivial, rfl, hpk, hr, hp, hy, (vro_fits hro hc).2⟩
      all_goals exact (by simpa [voprfRealFnHandler, voprfHybridHandle, hpk', hcp, hall]
        using hx : x = (_, (p, ro))) ▸ ⟨trivial, h0⟩
  · rcases roQ with ⟨_, roQ⟩ | roQ <;> dsimp only [voprfRealFnHandler] at hx <;>
      try (split_ifs at hx <;> try exact (PMF.mem_support_pure_iff _ _).mp hx ▸ ⟨trivial, h0⟩)
    all_goals obtain ⟨⟨_, _⟩, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    all_goals exact ⟨(vro_fits hro hv).1.1, rfl, hpk, hr, hp, hy, (vro_fits hro hv).2⟩

end RealBridge

open Classical in
private theorem closeTo_voprfRealSampled_of_run (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (q : ℕ)
    (hrun : ∀ d ∈ (gen κ).eval.support, ∀ k : ℕ,
      CloseTo
        (ProbOracleComp.runWith (realFnSampled F outBits κ C) (absorbAdversary C A Z κ z)
          ({ desc := d, key := k, pubKey := none }, fun _ => none))
        (ProbOracleComp.runWith (voprfRealFnHandler F outBits κ C) (absorbAdversary C A Z κ z)
          ({ desc := d, key := k, pubKey := none }, fun _ => none))
        (((2 * q : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0)) :
    CloseTo (exec (voprfRealSampled F gen outBits) A C Z κ z).eval
      (exec (voprfReal F gen outBits) A C Z κ z).eval
      ((2 * q + 1 : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  have hcorrupt : ∀ i x (s : VOPRFProtoState F),
      i ∈ C → ((voprfHybridSampled F gen κ C).handle (.inl (i, x))).run s = pure (none, s) := by
    intro i x s hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> cases x <;>
      simp [voprfHybridSampled, voprfHybridSampledHandle, voprfHybridHandle, StateT.run, hi]
  rw [voprfRealSampled, eval_exec_compose_fro_eq_fn (voprfHybridSampled F gen)
    (voprfROSampleDyadic F outBits) A C Z κ z hcorrupt, eval_exec_voprfReal_eq_realFn]
  dsimp only [voprfHybridSampled, StateT.run]
  simp only [ProbComp.eval_bind, PMF.bind_bind]
  refine CloseTo.bind_right (gen κ).eval fun d hd => ?_
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, voprfInitProtoState,
      PMF.bind_const]
    refine ((hrun d hd 0).map Prod.fst).mono (ENNReal.coe_le_coe.mpr
      (div_le_div_of_nonneg_right ?_ zero_le))
    push_cast
    exact le_self_add
  · simp only [h0, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      voprfInitProtoState]
    have hR : ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
          (ProbOracleComp.runWith (voprfRealFnHandler F outBits κ C) (absorbAdversary C A Z κ z)
            ({ desc := d, key := (k : ZMod (F.order d)).val, pubKey := none },
              fun _ => none)).map Prod.fst) =
        ((ProbComp.uniform (ZMod (F.order d))ˣ).eval.map
          fun k : (ZMod (F.order d))ˣ => k.val.val).bind fun k =>
          (ProbOracleComp.runWith (voprfRealFnHandler F outBits κ C) (absorbAdversary C A Z κ z)
            ({ desc := d, key := k, pubKey := none }, fun _ => none)).map Prod.fst := by
      rw [ProbComp.eval_uniform, PMF.bind_map]
      rfl
    rw [hR]
    refine ((subClose_sampleNonzeroExp F κ d).close.bind fun k _ =>
      (hrun d hd k).map Prod.fst).mono (le_of_eq ?_)
    rw [← ENNReal.coe_add, ← add_div]
    push_cast
    ring_nf

/-- **Protocol sampling bridge (query-bounded):** for every `q`-query-bounded absorbed execution
`absorbAdversary C A Z κ z`, `voprfRealSampled` and `voprfReal` are within statistical distance
`(2 * q + 1) / 2 ^ κ` (at most `1` nonzero key draw at initialization plus at most `2` approximate
draws per query). -/
theorem closeTo_eval_exec_voprfRealSampled (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ} (hQ : (absorbAdversary C A Z κ z).IsQueryBounded q) :
    CloseTo (exec (voprfRealSampled F gen outBits) A C Z κ z).eval
      (exec (voprfReal F gen outBits) A C Z κ z).eval
      ((2 * q + 1 : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  classical
  exact closeTo_voprfRealSampled_of_run F gen outBits A C Z κ z q fun _ _ _ =>
    closeTo_runWith_of_subClose _ _ (fun _ => True)
      (fun x st _ => subClose_realFnStep x st) (fun _ _ _ _ _ => trivial) hQ trivial

/-- **Protocol sampling bridge (reply-windowed / lowered):** when `absorbAdversary C A Z κ z`
satisfies `VOPRFElemBoundedAt` and its `voprfReplyCap`-lowered program is `q`-query-bounded on every
supported descriptor `d ∈ (gen κ).eval.support`, `voprfRealSampled` and `voprfReal` are within
statistical distance `(2 * q + 1) / 2 ^ κ`. -/
theorem closeTo_eval_exec_voprfRealSampled_of_lowered (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {q : ℕ}
    (helem : ∀ d ∈ (gen κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support, ((absorbAdversary C A Z κ z).lowerWith
      (voprfExecWire F descDecoder) (voprfReplyCap F outBits elemCap κ d)).IsQueryBounded q) :
    CloseTo (exec (voprfRealSampled F gen outBits) A C Z κ z).eval
      (exec (voprfReal F gen outBits) A C Z κ z).eval ((2 * q + 1 : ℝ≥0) / 2 ^ κ : ℝ≥0) := by
  classical
  exact closeTo_voprfRealSampled_of_run F gen outBits A C Z κ z q fun d hd _ =>
    closeTo_runWith_of_voprfLowered_subClose descDecoder outBits elemCap κ d _ _
      (RealFits F outBits κ d) (fun x st _ => subClose_realFnStep x st) realFnHandler_replyFits
      (helem d hd) (hQ d hd) ⟨rfl, nofun, nofun, nofun, nofun, fun _ _ h => nomatch h⟩

end Cslib.Crypto.Protocols.UC.VOPRF

end
