/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Protocols.OHTTP.RelaySecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Intermediate Coupled RFC 9458 OHTTP Relay-Obliviousness Reduction and Uniform PPT Certificates

This module proves an **intermediate concrete seven-hop active-response coupled RFC 9458
Relay-Obliviousness reduction bound** (`ohttpRelay_adv_le`) for `ohttpRelayExperiment` (defined in
`CslibFrontier.Crypto.Protocols.OHTTP.RelaySecurity`), where the response AEAD key and nonce are
derived from the HPKE Base exporter secret and raw RFC 9458 response salt
`salt = enc ++ response_nonce` via `respKdf` under fixed lengths `(encLen, rnLen)`, and the active
Relay holds adaptive Phase-1 Gateway `OpenBase` plus Phase-2 Gateway `OpenBase`, Gateway
response-encapsulation / request-replay, and Client response-decapsulation oracles (after
M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.3, 4.4,
6, and 7).

The seven-hop reduction composes:
1. KEM `IND-CCA` (`HPKE.kemIndCcaExperiment`) via `ohttpRelayKemRed`;
2. Phase-1 challenge-encapsulation guessing loss `2 * q₁ * γ`;
3. Combined HPKE request key-schedule + exporter KDF `PRF` (`HPKE.kdfPrfExperiment` on
   `ohttpCombinedKs`) via `ohttpRelayHpkeKdfRed`;
4. Domain-restricted fixed-length response HKDF `PRF` keyed by the independent exporter secret on
   raw `salt = enc ++ response_nonce` of length `encLen + rnLen` (`ohttpRespKdfPrfExperiment` on
   `respKdf`) via `ohttpRelayRespKdfRed`;
5. Phase-2 `sampleRN` nonce-collision loss `2 * q₂ * δ` on Gateway response-encapsulation /
   request-replay queries;
6. Request one-time AEAD `IND-CCA2` (`HPKE.aeadIndCcaExperiment`) via `ohttpRelayReqAeadRed`;
7. Response one-time AEAD `IND-CCA2` (`HPKE.aeadIndCcaExperiment`) via `ohttpRelayRespAeadRed`.

## Scope and model boundaries

`ohttpRelay_adv_le` is a fixed-instance concrete advantage inequality (`Experiment.advantage ...
≤ ...`) over word-level `KEM`, KDF, and `NonceCipher` abstractions (matching
`CslibFrontier/Crypto/Protocols/HPKE/BaseSecurity.lean`), not an end-to-end asymptotic `Negligible`
security theorem instantiated from named asymptotic hardness assumptions (which do not yet include
asymptotic versions of `HPKE.kemIndCcaExperiment`, pair-output `HPKE.kdfPrfExperiment`, or
`HPKE.aeadIndCcaExperiment`), and is not bridged directly to byte-level
`OHTTP.Spec.encapsulateRequest`/`encapsulateResponse`. Challenge responses `(resp₀, resp₁)` are
chosen non-adaptively in Phase 1 before observing `(enc*, ctReq*)`. The response HKDF hop uses the
fixed-length domain-restricted game `ohttpRespKdfPrfExperiment (fun salt => salt.length == encLen +
rnLen)` rather than an unrestricted-length PRF (matching RFC 9458 and `OHTTP.Binding`'s
`ohttpSaltValid`, and avoiding HKDF empty-vs-zero-block salt collisions). Moreover, `respKdf` folds
`OHTTP.Spec.deriveResponseKeys`'s `suite.kdf.extract (responseSalt enc responseNonce) secret`
(where raw `salt = enc ++ response_nonce` occupies the HKDF-Extract salt/HMAC-key slot and the
exported `secret` occupies the IKM/HMAC-message slot) together with the two `suite.kdf.expand`
calls (`"key"` and `"nonce"`), while `ohttpCombinedKs` folds `keySchedule` with
`hpkeContextExport`; discharging `ohttpRespKdfPrfExperiment` for RFC 5869 HKDF therefore relies on
the IKM-keyed (dual-PRF) security of `HKDF-Extract` composed with `HKDF-Expand` rather than the
standard salt-keyed extractor direction. Every explicit reduction carries a uniform `n : ℕ`-indexed
strict-PPT / strict oracle-PPT certificate (`IsPPTOn` / `IsOraclePPTOn` / `IsOraclePPT` on unary
`n`, with `ComputableInPolyTime · encUnary encUnary` runtime length/cap schedules), avoiding
`encUnit`-collapsed constant clocks.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.ohttpCombinedKs`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSampleReqAndExp`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSampleRespKN`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRespKdfPrfExperiment`: combined HPKE request+exporter
  schedule, independent samplers, and domain-restricted fixed-length response-KDF PRF game.
* `Cslib.Crypto.Protocols.OHTTP.ohttpRelayKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayHpkeKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayReqAeadRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayRespAeadRed`: explicit concrete reductions for all five
  cryptographic hops of active-response coupled RFC 9458 Relay-Obliviousness.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.ohttpRelay_adv_le`: intermediate seven-hop concrete active-response
  coupled Relay-Obliviousness reduction bound.
* `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayHpkeKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isPPTOn_ohttpRelayReqAeadRed_choose`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayReqAeadRed_guess`,
  `Cslib.Crypto.Protocols.OHTTP.isPPTOn_ohttpRelayRespAeadRed_choose`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayRespAeadRed_guess`: uniform `n`-indexed
  strict-PPT and strict oracle-PPT efficiency certificates for every reduction.

## References

* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.3, 4.4,
  6, and 7.
* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IRTF RFC 9180,
  February 2022, Sections 5.3 (locator not verified) and 6.1.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 9.5 and 12.7.
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.HPKE Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Combined schedule, domain-restricted response KDF PRF, and explicit reductions -/

/-- Combined HPKE request key-schedule and exporter derivation: pairs the framed request
`(key, nonce)` tuple with `expKs ss info` to match `HPKE.kdfPrfExperiment`. -/
@[expose] def ohttpCombinedKs
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (ss info : List Bool) : List Bool × List Bool :=
  (encProd encBits encBits (reqKs ss info), expKs ss info)

/-- Independent combined sampler pairing a fresh request `(key, nonce)` with an independent
exporter secret. -/
@[expose] noncomputable def ohttpSampleReqAndExp
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool)) : ProbComp (List Bool × List Bool) := do
  let rkn ← sampleReqKN
  let es ← sampleExpSec
  return (encProd encBits encBits rkn, es)

/-- Independent response key/nonce pair sampler `sampleRespKey × sampleRespNonce`. -/
@[expose] noncomputable def ohttpSampleRespKN
    (sampleRespKey sampleRespNonce : ProbComp (List Bool)) :
    ProbComp (List Bool × List Bool) := do
  let k ← sampleRespKey
  let n ← sampleRespNonce
  return (k, n)

/-- **Domain-restricted response KDF `PRF` benchmark security game** (not a reduction): restricts
queries to salts satisfying `validSalt` (in RFC 9458, fixed-length raw concatenations
`enc ++ response_nonce` of length `encLen + rnLen`), returning `[]` on invalid salts. In world
`false`, evaluates `encProd encBits encBits (respKdf es q)` for `es ← sampleExpSec`; in world
`true`, answers via a lazy random table over `encProd encBits encBits <$> sampleRespKN`. -/
@[expose] noncomputable def ohttpRespKdfPrfExperiment
    (validSalt : List Bool → Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (sampleExpSec : ProbComp (List Bool)) (sampleRespKN : ProbComp (List Bool × List Bool))
    (D : FunctionOracleComp Unit Bool) (bit : Bool) : Experiment :=
  if bit then
    Prod.fst <$>
      (D.runState fun req =>
        cachedSamplerOracle validSalt (encProd encBits encBits <$> sampleRespKN) req.2).run []
  else do
    let es ← sampleExpSec
    D.run fun req =>
      pure (if validSalt req.2 then encProd encBits encBits (respKdf es req.2) else [])

/-- Helper encapsulating a response under `(expSec, enc)` with a fresh `rn' ← sampleRN` and raw
RFC 9458 salt `enc ++ rn'`. -/
private noncomputable def encapRespSeal
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (expSec enc resp : List Bool) : ProbComp (List Bool) := do
  let rn' ← sampleRN
  let kn := respKdf expSec (enc ++ rn')
  return encSilentOption encBits
    (some (encProd encBits encBits (rn', aead.encrypt kn.1 resp [] kn.2)))

/-- Helper answering a Phase-2 `kind = 1` Gateway response-encapsulation query on `q.enc ≠ encStar`
via `E.decaps sk q.enc`. -/
private noncomputable def gatewayEncapOther
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (sk : List Bool) (q : OHTTPPhase2Query) :
    ProbComp (List Bool) :=
  match E.decaps sk q.enc with
  | none => pure []
  | some ss' =>
    let rkn := reqKs ss' q.info
    if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then
      encapRespSeal respKdf aead sampleRN (expKs ss' q.info) q.enc q.resp
    else
      pure []

/-- Phase-1 stateless KEM-CCA oracle handler simulating `OpenBase` for `ohttpRelayKemRed`. -/
private def relayKemRedPhase1Handler
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (encStar ssChal : List Bool) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let q := decHPKEBaseQuery.decode req.2
  if q.enc == encStar then
    let kn := reqKs ssChal q.info
    pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))
  else do
    let raw ← List.take (ssLen + 1) <$> ProbOracleComp.query ((), q.enc)
    match (Decoder.option Decoder.bits).decode raw with
    | none => pure []
    | some ss =>
      let kn := reqKs ss q.info
      pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))

private structure KemPhase2Ctx where
  encStar : List Bool
  ssChal : List Bool
  infoStar : List Bool
  aadStar : List Bool
  ctReqStar : List Bool
  expSecStar : List Bool
  rnStar : List Bool
  ctRespStar : List Bool
  deriving DecidableEq

private enc_structure encKemPhase2Ctx : KemPhase2Ctx where
  encStar : encBits, ssChal : encBits, infoStar : encBits, aadStar : encBits,
  ctReqStar : encBits, expSecStar : encBits, rnStar : encBits, ctRespStar : encBits

/-- Phase-2 stateless KEM-CCA oracle handler simulating `ohttpRelayPhase2Oracle` for
`ohttpRelayKemRed`. -/
private noncomputable def relayKemRedPhase2Handler
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen ssLen : ℕ) (ctx : KemPhase2Ctx)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decOHTTPPhase2Query.decode req.2
  let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
  let qStar : HPKEBaseQuery := ⟨ctx.encStar, ctx.infoStar, ctx.aadStar, ctx.ctReqStar⟩
  if q.kind == 0 then
    if bq == qStar then pure []
    else if q.enc == ctx.encStar then
      let kn := reqKs ctx.ssChal q.info
      pure (encSilentOption encBits (aead.decrypt kn.1 q.ctReq q.aad kn.2))
    else do
      let raw ← List.take (ssLen + 1) <$> ProbOracleComp.query ((), q.enc)
      match (Decoder.option Decoder.bits).decode raw with
      | none => pure []
      | some ss =>
        let kn := reqKs ss q.info
        pure (encSilentOption encBits (aead.decrypt kn.1 q.ctReq q.aad kn.2))
  else if q.kind == 1 then
    if bq == qStar then
      ProbOracleComp.sample (encapRespSeal respKdf aead sampleRN ctx.expSecStar ctx.encStar q.resp)
    else if q.enc == ctx.encStar then
      let rkn := reqKs ctx.ssChal q.info
      if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then
        ProbOracleComp.sample
          (encapRespSeal respKdf aead sampleRN (expKs ctx.ssChal q.info) ctx.encStar q.resp)
      else pure []
    else do
      let raw ← List.take (ssLen + 1) <$> ProbOracleComp.query ((), q.enc)
      match (Decoder.option Decoder.bits).decode raw with
      | none => pure []
      | some ss =>
        let rkn := reqKs ss q.info
        if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then
          ProbOracleComp.sample
            (encapRespSeal respKdf aead sampleRN (expKs ss q.info) q.enc q.resp)
        else pure []
  else if q.kind == 2 then
    pure (if (q.rn, q.ctResp) == (ctx.rnStar, ctx.ctRespStar) || q.rn.length != rnLen then []
      else
        let kn := respKdf ctx.expSecStar (ctx.encStar ++ q.rn)
        encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2))
  else pure []

/-- **Explicit KEM `IND-CCA` reduction** for active-response coupled RFC 9458 Relay-Obliviousness
(hidden-bit XOR distinguisher): embeds `ch = (pk, enc*, ss_chal)` into both request encapsulation
and exporter derivation, simulating Phase-1 `OpenBase` and Phase-2 `ohttpRelayPhase2Oracle` via the
external KEM decapsulation oracle. -/
noncomputable def ohttpRelayKemRed
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) (ssLen : ℕ)
    (A : OHTTPRelayAdv) (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let choice ← OracleComp.interpret
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (relayKemRedPhase1Handler reqKs aead ssLen ch.ct ch.key))
    (A.choose ch.pk)
  let guess ←
    if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
      let rkn := reqKs ch.key choice.info
      let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
      let expSec := expKs ch.key choice.info
      let rn ← ProbOracleComp.sample sampleRN
      let respKN := respKdf expSec (ch.ct ++ rn)
      let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (relayKemRedPhase2Handler reqKs expKs respKdf aead sampleRN rnLen ssLen
            ⟨ch.ct, ch.key, choice.info, choice.aad, ctReq, expSec, rn, ctResp⟩))
        (A.guess ⟨choice.state, ch.ct, ctReq, rn, ctResp⟩)
    else
      pure false
  return guess ^^ b

private structure HpkeKdfPhase2Ctx where
  sk : List Bool
  encStar : List Bool
  infoStar : List Bool
  aadStar : List Bool
  ctReqStar : List Bool
  rknKey : List Bool
  rknNonce : List Bool
  expSecStar : List Bool
  rnStar : List Bool
  ctRespStar : List Bool
  deriving DecidableEq

private enc_structure encHpkeKdfPhase2Ctx : HpkeKdfPhase2Ctx where
  sk : encBits, encStar : encBits, infoStar : encBits, aadStar : encBits, ctReqStar : encBits,
  rknKey : encBits, rknNonce : encBits, expSecStar : encBits, rnStar : encBits, ctRespStar : encBits

/-- Phase-2 oracle handler for `ohttpRelayHpkeKdfRed`, forwarding `q.enc = encStar ∧ q.info ≠ info*`
queries (for both `OpenBase` and `EncapResp`) to the external combined HPKE KDF-PRF oracle. -/
private noncomputable def relayHpkeKdfPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen combCap : ℕ) (ctx : HpkeKdfPhase2Ctx)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decOHTTPPhase2Query.decode req.2
  let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
  let qStar : HPKEBaseQuery := ⟨ctx.encStar, ctx.infoStar, ctx.aadStar, ctx.ctReqStar⟩
  if q.kind == 0 then
    if bq == qStar then pure []
    else if q.enc == ctx.encStar then
      if q.info == ctx.infoStar then
        pure (encSilentOption encBits (aead.decrypt ctx.rknKey q.ctReq q.aad ctx.rknNonce))
      else do
        let raw ← List.take combCap <$> ProbOracleComp.query ((), q.info)
        let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
        let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
        pure (encSilentOption encBits (aead.decrypt rkn.1 q.ctReq q.aad rkn.2))
    else
      pure (encSilentOption encBits (hpkeBaseOpenFn E reqKs aead ctx.sk bq))
  else if q.kind == 1 then
    if bq == qStar then
      ProbOracleComp.sample (encapRespSeal respKdf aead sampleRN ctx.expSecStar ctx.encStar q.resp)
    else if q.enc == ctx.encStar then
      if q.info == ctx.infoStar then
        if (aead.decrypt ctx.rknKey q.ctReq q.aad ctx.rknNonce).isSome then
          ProbOracleComp.sample
            (encapRespSeal respKdf aead sampleRN ctx.expSecStar ctx.encStar q.resp)
        else pure []
      else do
        let raw ← List.take combCap <$> ProbOracleComp.query ((), q.info)
        let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
        let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
        if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then
          ProbOracleComp.sample (encapRespSeal respKdf aead sampleRN both.2 ctx.encStar q.resp)
        else pure []
    else
      ProbOracleComp.sample (gatewayEncapOther E reqKs expKs respKdf aead sampleRN ctx.sk q)
  else if q.kind == 2 then
    pure (if (q.rn, q.ctResp) == (ctx.rnStar, ctx.ctRespStar) || q.rn.length != rnLen then []
      else
        let kn := respKdf ctx.expSecStar (ctx.encStar ++ q.rn)
        encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2))
  else pure []

/-- **Explicit combined HPKE KDF `PRF` reduction** for active-response coupled RFC 9458
Relay-Obliviousness (hidden-bit XOR distinguisher): queries the external KDF-PRF oracle at
`choice.info` to obtain both `(rkn*, expSec*)`, derives response keys via `respKdf` on raw
`enc* ++ rn*`, and forwards Phase-2 queries on `(enc*, q.info ≠ info*)` to the same KDF-PRF oracle.
-/
noncomputable def ohttpRelayHpkeKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) (combCap : ℕ)
    (A : OHTTPRelayAdv) : FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample ((A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req))
  let guess ←
    if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
      let encOut ← ProbOracleComp.sample (E.encaps keys.1)
      let raw ← List.take combCap <$> ProbOracleComp.query ((), choice.info)
      let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
      let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
      let rn ← ProbOracleComp.sample sampleRN
      let respKN := respKdf both.2 (encOut.1 ++ rn)
      let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (relayHpkeKdfPhase2Handler E reqKs expKs respKdf aead sampleRN rnLen combCap
            ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, both.2, rn, ctResp⟩))
        (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩)
    else
      pure false
  return guess ^^ b

private structure RespKdfPhase2Ctx where
  sk : List Bool
  encStar : List Bool
  infoStar : List Bool
  aadStar : List Bool
  ctReqStar : List Bool
  rknKey : List Bool
  rknNonce : List Bool
  rnStar : List Bool
  ctRespStar : List Bool
  deriving DecidableEq

private enc_structure encRespKdfPhase2Ctx : RespKdfPhase2Ctx where
  sk : encBits, encStar : encBits, infoStar : encBits, aadStar : encBits, ctReqStar : encBits,
  rknKey : encBits, rknNonce : encBits, rnStar : encBits, ctRespStar : encBits

private noncomputable def respKdfChallengeEncap
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (respKnCap : ℕ) (encStar resp : List Bool)
    (cache : List (List Bool × List Bool)) :
    FunctionOracleComp Unit (List Bool × List (List Bool × List Bool)) := do
  let rn' ← ProbOracleComp.sample sampleRN
  let raw ← List.take respKnCap <$> ProbOracleComp.query ((), encStar ++ rn')
  let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
  return (encSilentOption encBits
    (some (encProd encBits encBits (rn', aead.encrypt kn.1 resp [] kn.2))), cache)

/-- Stateful Phase-2 handler for `ohttpRelayRespKdfRed`: caches independent `(rkn', expSec')` for
`q.enc = encStar ∧ q.info ≠ infoStar` locally and queries the external fixed-length response-KDF
PRF oracle on raw `encStar ++ rn'` for challenge-session `EncapResp` and `OpenResp` queries. -/
private noncomputable def relayRespKdfPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen respKnCap : ℕ) (ctx : RespKdfPhase2Ctx)
    (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) (FunctionOracleComp Unit) (List Bool) :=
  fun cache =>
    let q := decOHTTPPhase2Query.decode req.2
    let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
    let qStar : HPKEBaseQuery := ⟨ctx.encStar, ctx.infoStar, ctx.aadStar, ctx.ctReqStar⟩
    let sampComb := encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec
    if q.kind == 0 then
      if bq == qStar then pure ([], cache)
      else if q.enc == ctx.encStar then
        if q.info == ctx.infoStar then
          pure (encSilentOption encBits (aead.decrypt ctx.rknKey q.ctReq q.aad ctx.rknNonce), cache)
        else do
          let (raw, cache') ← ProbOracleComp.sample
            (cachedSamplerOracle (fun _ => true) sampComb q.info cache)
          let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
          let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
          return (encSilentOption encBits (aead.decrypt rkn.1 q.ctReq q.aad rkn.2), cache')
      else
        pure (encSilentOption encBits (hpkeBaseOpenFn E reqKs aead ctx.sk bq), cache)
    else if q.kind == 1 then
      if bq == qStar then
        respKdfChallengeEncap aead sampleRN respKnCap ctx.encStar q.resp cache
      else if q.enc == ctx.encStar then
        if q.info == ctx.infoStar then
          if (aead.decrypt ctx.rknKey q.ctReq q.aad ctx.rknNonce).isSome then
            respKdfChallengeEncap aead sampleRN respKnCap ctx.encStar q.resp cache
          else pure ([], cache)
        else ProbOracleComp.sample do
          let (raw, cache') ← cachedSamplerOracle (fun _ => true) sampComb q.info cache
          let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
          let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
          if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then do
            let ans ← encapRespSeal respKdf aead sampleRN both.2 ctx.encStar q.resp
            return (ans, cache')
          else return ([], cache')
      else do
        let ans ← ProbOracleComp.sample
          (gatewayEncapOther E reqKs expKs respKdf aead sampleRN ctx.sk q)
        return (ans, cache)
    else if q.kind == 2 then
      if (q.rn, q.ctResp) == (ctx.rnStar, ctx.ctRespStar) || q.rn.length != rnLen then
        pure ([], cache)
      else do
        let raw ← List.take respKnCap <$> ProbOracleComp.query ((), ctx.encStar ++ q.rn)
        let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
        return (encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2), cache)
    else pure ([], cache)

/-- **Explicit domain-restricted response HKDF `PRF` reduction** for active-response coupled
RFC 9458 Relay-Obliviousness (hidden-bit XOR distinguisher): simulates Phase 1 and non-challenge
sessions locally and queries the external fixed-length response-KDF PRF oracle strictly on raw
salts `enc* ++ rn` of length `encLen + rnLen` (for the challenge response, challenge-session
`EncapResp` replays, and valid-length Client `OpenResp` queries). -/
noncomputable def ohttpRelayRespKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) (respKnCap : ℕ)
    (A : OHTTPRelayAdv) : FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample ((A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req))
  let guess ←
    if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
      let encOut ← ProbOracleComp.sample (E.encaps keys.1)
      let rkn ← ProbOracleComp.sample sampleReqKN
      let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
      let rn ← ProbOracleComp.sample sampleRN
      let raw ← List.take respKnCap <$> ProbOracleComp.query ((), encOut.1 ++ rn)
      let respKN := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (relayRespKdfPhase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
            rnLen respKnCap
            ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, rn, ctResp⟩))
        (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩)).run []
      pure res.1
    else
      pure false
  return guess ^^ b

private structure RelayAeadState where
  sk : List Bool
  encStar : List Bool
  infoStar : List Bool
  aadStar : List Bool
  advState : List Bool
  rnStar : List Bool
  otherCt : List Bool
  localKey : List Bool
  localNonce : List Bool
  ok : Bool
  deriving DecidableEq

private dec_structure encRelayAeadState decRelayAeadState : RelayAeadState where
  sk : Decoder.bits, encStar : Decoder.bits, infoStar : Decoder.bits, aadStar : Decoder.bits,
  advState : Decoder.bits, rnStar : Decoder.bits, otherCt : Decoder.bits,
  localKey : Decoder.bits, localNonce : Decoder.bits, ok : Decoder.bool

/-- Helper executing a collision-free response-encapsulation step against a single tagged cache
(storing `true :: (encStar ++ rn') ↦ (k', n')` for `rn' ≠ rnStar` and returning `[]` on
`rn' = rnStar`). -/
private noncomputable def taggedRespEncapStep
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (encStar rnStar resp : List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) := do
  let rn' ← sampleRN
  if rn' == rnStar then
    pure ([], cache)
  else do
    let sampResp := encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce
    let (raw, cache') ← cachedSamplerOracle (fun _ => true) sampResp (true :: (encStar ++ rn'))
      cache
    let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    return (encSilentOption encBits
      (some (encProd encBits encBits (rn', aead.encrypt kn.1 resp [] kn.2))), cache')

private noncomputable def relayAeadPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (rnLen pad : ℕ) (isResp : Bool) (st : RelayAeadState) (ct : List Bool)
    (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) (FunctionOracleComp Unit) (List Bool) :=
  fun cache =>
    let q := decOHTTPPhase2Query.decode req.2
    let ctReqStar := if isResp then st.otherCt else ct
    let ctRespStar := if isResp then ct else st.otherCt
    let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
    let qStar : HPKEBaseQuery := ⟨st.encStar, st.infoStar, st.aadStar, ctReqStar⟩
    let sampComb := encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec
    let sampResp := encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce
    if q.kind == 0 then
      if bq == qStar then pure ([], cache)
      else if q.enc == st.encStar then
        if q.info == st.infoStar then
          if isResp then
            pure (encSilentOption encBits (aead.decrypt st.localKey q.ctReq q.aad st.localNonce),
              cache)
          else do
            let raw ← List.take (q.ctReq.length + pad + 1) <$>
              ProbOracleComp.query ((), encProd encBits encBits (q.aad, q.ctReq))
            return (raw, cache)
        else do
          let (raw, cache') ← ProbOracleComp.sample
            (cachedSamplerOracle (fun _ => true) sampComb (false :: q.info) cache)
          let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
          let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
          return (encSilentOption encBits (aead.decrypt rkn.1 q.ctReq q.aad rkn.2), cache')
      else
        pure (encSilentOption encBits (hpkeBaseOpenFn E reqKs aead st.sk bq), cache)
    else if q.kind == 1 then
      if bq == qStar then
        ProbOracleComp.sample
          (taggedRespEncapStep aead sampleRN sampleRespKey sampleRespNonce st.encStar st.rnStar
            q.resp cache)
      else if q.enc == st.encStar then
        if q.info == st.infoStar then
          if isResp then
            if (aead.decrypt st.localKey q.ctReq q.aad st.localNonce).isSome then
              ProbOracleComp.sample
                (taggedRespEncapStep aead sampleRN sampleRespKey sampleRespNonce st.encStar
                  st.rnStar q.resp cache)
            else pure ([], cache)
          else do
            let tag ← List.take 1 <$>
              ProbOracleComp.query ((), encProd encBits encBits (q.aad, q.ctReq))
            if tag == [true] then
              ProbOracleComp.sample
                (taggedRespEncapStep aead sampleRN sampleRespKey sampleRespNonce st.encStar
                  st.rnStar q.resp cache)
            else pure ([], cache)
        else do
          let (raw, cache') ← ProbOracleComp.sample
            (cachedSamplerOracle (fun _ => true) sampComb (false :: q.info) cache)
          let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
          let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
          if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then do
            let ans ← ProbOracleComp.sample
              (encapRespSeal respKdf aead sampleRN both.2 st.encStar q.resp)
            return (ans, cache')
          else return ([], cache')
      else do
        let ans ← ProbOracleComp.sample
          (gatewayEncapOther E reqKs expKs respKdf aead sampleRN st.sk q)
        return (ans, cache)
    else if q.kind == 2 then
      if (q.rn, q.ctResp) == (st.rnStar, ctRespStar) || q.rn.length != rnLen then
        pure ([], cache)
      else if q.rn == st.rnStar then
        if isResp then do
          let raw ← List.take (q.ctResp.length + pad + 1) <$>
            ProbOracleComp.query ((), encProd encBits encBits ([], q.ctResp))
          return (raw, cache)
        else
          pure (encSilentOption encBits (aead.decrypt st.localKey q.ctResp [] st.localNonce), cache)
      else do
        let (raw, cache') ← ProbOracleComp.sample
          (cachedSamplerOracle (fun _ => true) sampResp (true :: (st.encStar ++ q.rn)) cache)
        let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
        return (encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2), cache')
    else pure ([], cache)

private noncomputable def relayAeadPhase2Guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (rnLen pad : ℕ) (isResp : Bool) (A : OHTTPRelayAdv) (state ct : List Bool) :
    FunctionOracleComp Unit Bool :=
  let st := decRelayAeadState.decode state
  if st.ok then do
    let ctReqStar := if isResp then st.otherCt else ct
    let ctRespStar := if isResp then ct else st.otherCt
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (relayAeadPhase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
          sampleRespKey sampleRespNonce rnLen pad isResp st ct))
      (A.guess ⟨st.advState, st.encStar, ctReqStar, st.rnStar, ctRespStar⟩)).run []
    return res.1
  else
    return false

/-- **Explicit request one-time AEAD `IND-CCA2` reduction** for active-response coupled RFC 9458
Relay-Obliviousness: embeds the AEAD challenge into the request ciphertext while sealing `resp₀`
under independent `(sampleRN, sampleRespKey, sampleRespNonce)`, answering `OpenBase` and `EncapResp`
on `(enc*, info*)` via the external request AEAD-CCA oracle, and lazily caching independent keys
for other `info` and `rn ≠ rn*` values in Phase 2. -/
noncomputable def ohttpRelayReqAeadRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (rnLen : ℕ) (validResp : List Bool → List Bool → Bool) (pad : ℕ)
    (A : OHTTPRelayAdv) : AEADCCAAdv where
  choose := do
    let keys ← E.keyGen
    let choice ← (A.choose keys.1).run fun req =>
      pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
    let encOut ← E.encaps keys.1
    let rn ← sampleRN
    let respKey ← sampleRespKey
    let respNonce ← sampleRespNonce
    let ctResp := aead.encrypt respKey choice.resp₀ [] respNonce
    return ⟨choice.req₀, choice.req₁, choice.aad,
      encRelayAeadState ⟨keys.2, encOut.1, choice.info, choice.aad, choice.state, rn, ctResp,
        respKey, respNonce, validResp choice.resp₀ choice.resp₁⟩⟩
  guess := relayAeadPhase2Guess E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
    sampleRespKey sampleRespNonce rnLen pad false A

/-- **Explicit response one-time AEAD `IND-CCA2` reduction** for active-response coupled RFC 9458
Relay-Obliviousness: encrypts `choice.req₁` under independent `sampleReqKN`, embeds the AEAD
challenge into the response ciphertext, forwards Phase-2 Client `OpenResp` queries at `(rn*, ct' ≠
ctResp*)` to the external response AEAD-CCA decryption oracle, and answers all other Phase-2
queries locally with collision-free lazy caches. -/
noncomputable def ohttpRelayRespAeadRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (rnLen : ℕ) (validReq : List Bool → List Bool → Bool) (pad : ℕ)
    (A : OHTTPRelayAdv) : AEADCCAAdv where
  choose := do
    let keys ← E.keyGen
    let choice ← (A.choose keys.1).run fun req =>
      pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
    let encOut ← E.encaps keys.1
    let rkn ← sampleReqKN
    let ctReq := aead.encrypt rkn.1 choice.req₁ choice.aad rkn.2
    let rn ← sampleRN
    return ⟨choice.resp₀, choice.resp₁, [],
      encRelayAeadState ⟨keys.2, encOut.1, choice.info, choice.aad, choice.state, rn, ctReq,
        rkn.1, rkn.2, validReq choice.req₀ choice.req₁⟩⟩
  guess := relayAeadPhase2Guess E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
    sampleRespKey sampleRespNonce rnLen pad true A

/-! ### 2. Intermediate hybrids and per-hop distribution / statistical bounds -/

private def relayH1Phase1Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk encStar ssRand : List Bool) (req : Unit × List Bool) : List Bool :=
  let q := decHPKEBaseQuery.decode req.2
  if q.enc == encStar then
    let kn := reqKs ssRand q.info
    encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2)
  else
    hpkeBasePhase1Oracle E reqKs aead sk req

private noncomputable def relayH1Phase2Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (sk encStar ssRand infoStar aadStar ctReqStar expSecStar rnStar ctRespStar : List Bool)
    (req : Unit × List Bool) : ProbComp (List Bool) :=
  let q := decOHTTPPhase2Query.decode req.2
  let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
  let qStar : HPKEBaseQuery := ⟨encStar, infoStar, aadStar, ctReqStar⟩
  if q.kind == 0 then
    pure (if bq == qStar then []
      else if q.enc == encStar then
        let kn := reqKs ssRand q.info
        encSilentOption encBits (aead.decrypt kn.1 q.ctReq q.aad kn.2)
      else encSilentOption encBits (hpkeBaseOpenFn E reqKs aead sk bq))
  else if q.kind == 1 then
    if bq == qStar then
      encapRespSeal respKdf aead sampleRN expSecStar encStar q.resp
    else if q.enc == encStar then
      let rkn := reqKs ssRand q.info
      if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then
        encapRespSeal respKdf aead sampleRN (expKs ssRand q.info) encStar q.resp
      else pure []
    else gatewayEncapOther E reqKs expKs respKdf aead sampleRN sk q
  else if q.kind == 2 then
    pure (if (q.rn, q.ctResp) == (rnStar, ctRespStar) || q.rn.length != rnLen then []
      else
        let kn := respKdf expSecStar (encStar ++ q.rn)
        encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2))
  else pure []

private noncomputable def relayH1Phase2
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (b : Bool) (sk encStar ssRand : List Bool)
    (choice : OHTTPRelayChoice) : Experiment := do
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let rkn := reqKs ssRand choice.info
    let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
    let expSec := expKs ssRand choice.info
    let rn ← sampleRN
    let respKN := respKdf expSec (encStar ++ rn)
    let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
    (A.guess ⟨choice.state, encStar, ctReq, rn, ctResp⟩).run
      (relayH1Phase2Oracle E reqKs expKs respKdf aead sampleRN rnLen sk encStar ssRand choice.info
        choice.aad ctReq expSec rn ctResp)
  else
    return false

private noncomputable def relayH1All
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let ssRand ← sampleSS
  let encOut ← E.encaps keys.1
  let choice ← (A.choose keys.1).run fun req =>
    pure (relayH1Phase1Oracle E reqKs aead keys.2 encOut.1 ssRand req)
  relayH1Phase2 E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b keys.2 encOut.1
    ssRand choice

private noncomputable def relayH1
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let ssRand ← sampleSS
  let encOut ← E.encaps keys.1
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  relayH1Phase2 E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b keys.2 encOut.1
    ssRand choice

private noncomputable def relayH2Phase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ) (ctx : HpkeKdfPhase2Ctx)
    (req : Unit × List Bool) : StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun cache =>
    let q := decOHTTPPhase2Query.decode req.2
    let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
    let qStar : HPKEBaseQuery := ⟨ctx.encStar, ctx.infoStar, ctx.aadStar, ctx.ctReqStar⟩
    let sampComb := encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec
    if q.kind == 0 then
      if bq == qStar then pure ([], cache)
      else if q.enc == ctx.encStar then
        if q.info == ctx.infoStar then
          pure (encSilentOption encBits (aead.decrypt ctx.rknKey q.ctReq q.aad ctx.rknNonce), cache)
        else do
          let (raw, cache') ← cachedSamplerOracle (fun _ => true) sampComb q.info cache
          let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
          let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
          return (encSilentOption encBits (aead.decrypt rkn.1 q.ctReq q.aad rkn.2), cache')
      else
        pure (encSilentOption encBits (hpkeBaseOpenFn E reqKs aead ctx.sk bq), cache)
    else if q.kind == 1 then
      if bq == qStar then do
        let ans ← encapRespSeal respKdf aead sampleRN ctx.expSecStar ctx.encStar q.resp
        return (ans, cache)
      else if q.enc == ctx.encStar then
        if q.info == ctx.infoStar then
          if (aead.decrypt ctx.rknKey q.ctReq q.aad ctx.rknNonce).isSome then do
            let ans ← encapRespSeal respKdf aead sampleRN ctx.expSecStar ctx.encStar q.resp
            return (ans, cache)
          else pure ([], cache)
        else do
          let (raw, cache') ← cachedSamplerOracle (fun _ => true) sampComb q.info cache
          let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
          let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
          if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then do
            let ans ← encapRespSeal respKdf aead sampleRN both.2 ctx.encStar q.resp
            return (ans, cache')
          else return ([], cache')
      else do
        let ans ← gatewayEncapOther E reqKs expKs respKdf aead sampleRN ctx.sk q
        return (ans, cache)
    else if q.kind == 2 then
      pure (if (q.rn, q.ctResp) == (ctx.rnStar, ctx.ctRespStar) || q.rn.length != rnLen then []
        else
          let kn := respKdf ctx.expSecStar (ctx.encStar ++ q.rn)
          encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2), cache)
    else pure ([], cache)

private noncomputable def relayH2
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn ← sampleReqKN
    let expSec ← sampleExpSec
    let ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
    let rn ← sampleRN
    let respKN := respKdf expSec (encOut.1 ++ rn)
    let ctResp := aead.encrypt respKN.1 (if b then choice.resp₁ else choice.resp₀) [] respKN.2
    Prod.fst <$> ((A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).runState
      (relayH2Phase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen
        ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, expSec, rn, ctResp⟩)).run
      []
  else
    return false

private structure IdealPhase2Ctx where
  sk : List Bool
  encStar : List Bool
  infoStar : List Bool
  aadStar : List Bool
  ctReqStar : List Bool
  rknKey : List Bool
  rknNonce : List Bool
  rnStar : List Bool
  ctRespStar : List Bool
  respKeyStar : List Bool
  respNonceStar : List Bool
  deriving DecidableEq

private noncomputable def idealChallengeEncap
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (abortOnColl : Bool) (ctx : IdealPhase2Ctx) (resp : List Bool)
    (ic rc : List (List Bool × List Bool)) :
    ProbComp (List Bool × (List (List Bool × List Bool) × List (List Bool × List Bool))) := do
  let rn' ← sampleRN
  if rn' == ctx.rnStar then
    if abortOnColl then pure ([], (ic, rc))
    else pure (encSilentOption encBits (some (encProd encBits encBits
      (rn', aead.encrypt ctx.respKeyStar resp [] ctx.respNonceStar))), (ic, rc))
  else do
    let sampResp := encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce
    let (raw, rc') ← cachedSamplerOracle (fun _ => true) sampResp (ctx.encStar ++ rn') rc
    let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    return (encSilentOption encBits
      (some (encProd encBits encBits (rn', aead.encrypt kn.1 resp [] kn.2))), (ic, rc'))

/-- Shared paired-cache Phase-2 handler for `relayH3` (`abortOnColl = false`: colliding `rn' = rn*`
reuses `(respKeyStar, respNonceStar)`, matching the ideal response-KDF PRF world) and `relayH4`
(`abortOnColl = true`: colliding `rn' = rn*` returns `[]`, isolating `(respKeyStar, respNonceStar)`
for the request and response AEAD-CCA hops). -/
private noncomputable def relayIdealPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (rnLen : ℕ) (abortOnColl : Bool) (ctx : IdealPhase2Ctx) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun ⟨ic, rc⟩ =>
    let q := decOHTTPPhase2Query.decode req.2
    let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
    let qStar : HPKEBaseQuery := ⟨ctx.encStar, ctx.infoStar, ctx.aadStar, ctx.ctReqStar⟩
    let sampComb := encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec
    let sampResp := encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce
    if q.kind == 0 then
      if bq == qStar then pure ([], (ic, rc))
      else if q.enc == ctx.encStar then
        if q.info == ctx.infoStar then
          pure (encSilentOption encBits (aead.decrypt ctx.rknKey q.ctReq q.aad ctx.rknNonce),
            (ic, rc))
        else do
          let (raw, ic') ← cachedSamplerOracle (fun _ => true) sampComb q.info ic
          let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
          let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
          return (encSilentOption encBits (aead.decrypt rkn.1 q.ctReq q.aad rkn.2), (ic', rc))
      else
        pure (encSilentOption encBits (hpkeBaseOpenFn E reqKs aead ctx.sk bq), (ic, rc))
    else if q.kind == 1 then
      if bq == qStar then
        idealChallengeEncap aead sampleRN sampleRespKey sampleRespNonce abortOnColl ctx q.resp ic rc
      else if q.enc == ctx.encStar then
        if q.info == ctx.infoStar then
          if (aead.decrypt ctx.rknKey q.ctReq q.aad ctx.rknNonce).isSome then
            idealChallengeEncap aead sampleRN sampleRespKey sampleRespNonce abortOnColl ctx q.resp
              ic rc
          else pure ([], (ic, rc))
        else do
          let (raw, ic') ← cachedSamplerOracle (fun _ => true) sampComb q.info ic
          let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
          let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
          if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then do
            let ans ← encapRespSeal respKdf aead sampleRN both.2 ctx.encStar q.resp
            return (ans, (ic', rc))
          else return ([], (ic', rc))
      else do
        let ans ← gatewayEncapOther E reqKs expKs respKdf aead sampleRN ctx.sk q
        return (ans, (ic, rc))
    else if q.kind == 2 then
      if (q.rn, q.ctResp) == (ctx.rnStar, ctx.ctRespStar) || q.rn.length != rnLen then
        pure ([], (ic, rc))
      else if q.rn == ctx.rnStar then
        pure (encSilentOption encBits
          (aead.decrypt ctx.respKeyStar q.ctResp [] ctx.respNonceStar), (ic, rc))
      else do
        let (raw, rc') ← cachedSamplerOracle (fun _ => true) sampResp (ctx.encStar ++ q.rn) rc
        let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
        return (encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2), (ic, rc'))
    else pure ([], (ic, rc))

private noncomputable def relayIdeal
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) (abortOnColl : Bool)
    (A : OHTTPRelayAdv) (bReq bResp : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn ← sampleReqKN
    let ctReq := aead.encrypt rkn.1 (if bReq then choice.req₁ else choice.req₀) choice.aad rkn.2
    let rn ← sampleRN
    let respKey ← sampleRespKey
    let respNonce ← sampleRespNonce
    let ctResp := aead.encrypt respKey (if bResp then choice.resp₁ else choice.resp₀) [] respNonce
    Prod.fst <$> ((A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).runState
      (relayIdealPhase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
        sampleRespKey sampleRespNonce rnLen abortOnColl
        ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, rn, ctResp, respKey,
          respNonce⟩)).run ([], [])
  else
    return false

private theorem eval_relayKemRedPhase1Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {ssLen : ℕ} (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (sk encStar ssChal : List Bool) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle fun r =>
        if r.2 == encStar then PMF.pure []
        else PMF.pure (encSilentOption encBits (E.decaps sk r.2)))
      (relayKemRedPhase1Handler reqKs aead ssLen encStar ssChal req) =
    PMF.pure (relayH1Phase1Oracle E reqKs aead sk encStar ssChal req) := by
  dsimp only [relayKemRedPhase1Handler, relayH1Phase1Oracle]
  set q := decHPKEBaseQuery.decode req.2
  split_ifs with henc
  · simp [OracleComp.evalWith_pure]
  · simp only [runWith_norm, pmf_norm, henc, Bool.false_eq_true, ↓reduceIte,
      take_encSilentOption_of_le encBits (hSSLen sk q.enc),
      (Decoder.option Decoder.bits).decode_enc]
    cases hdec : E.decaps sk q.enc <;>
      simp [hpkeBasePhase1Oracle, hpkeBaseOpenFn, q, hdec, OracleComp.evalWith_pure]

private theorem eval_relayKemRedPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    {ssLen : ℕ} (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (sk : List Bool) (ctx : KemPhase2Ctx) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle fun r =>
        if r.2 == ctx.encStar then PMF.pure []
        else PMF.pure (encSilentOption encBits (E.decaps sk r.2)))
      (relayKemRedPhase2Handler reqKs expKs respKdf aead sampleRN rnLen ssLen ctx req) =
    ProbComp.eval (relayH1Phase2Oracle E reqKs expKs respKdf aead sampleRN rnLen sk
      ctx.encStar ctx.ssChal ctx.infoStar ctx.aadStar ctx.ctReqStar ctx.expSecStar ctx.rnStar
      ctx.ctRespStar req) := by
  dsimp only [relayKemRedPhase2Handler, relayH1Phase2Oracle]
  set q := decOHTTPPhase2Query.decode req.2
  split_ifs with hk0 hq0 henc0 hk1 hq1 henc1 hdec1 hk2 hq2
  · simp [OracleComp.evalWith_pure]
  · simp [OracleComp.evalWith_pure]
  · simp only [runWith_norm, pmf_norm, henc0, Bool.false_eq_true, ↓reduceIte,
      take_encSilentOption_of_le encBits (hSSLen sk q.enc),
      (Decoder.option Decoder.bits).decode_enc]
    cases hdec : E.decaps sk q.enc <;>
      simp [hpkeBaseOpenFn, q, hdec, OracleComp.evalWith_pure]
  · simp [runWith_norm]
  · simp [runWith_norm]
  · simp [OracleComp.evalWith_pure]
  · simp only [runWith_norm, pmf_norm, henc1, Bool.false_eq_true, ↓reduceIte,
      take_encSilentOption_of_le encBits (hSSLen sk q.enc),
      (Decoder.option Decoder.bits).decode_enc, gatewayEncapOther]
    cases hdec : E.decaps sk q.enc with
    | none => simp [OracleComp.evalWith_pure]
    | some ss =>
      dsimp only
      split_ifs <;> simp [runWith_norm, OracleComp.evalWith_pure]
  · simp [OracleComp.evalWith_pure]
  · simp [OracleComp.evalWith_pure]
  · simp [OracleComp.evalWith_pure]

private theorem eval_relayKemRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool)
    {ssLen : ℕ} (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (kemIndCcaExperiment E sampleSS
        (ohttpRelayKemRed reqKs expKs respKdf aead sampleRN rnLen validReq validResp ssLen A) bit) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (if bit then
            relayH1All E sampleSS reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b
          else
            ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A
              b)).map fun g => g ^^ b := by
  cases bit <;>
    simp only [kemIndCcaExperiment, ohttpRelayKemRed, relayH1All, ohttpRelayExperiment,
      relayH1Phase2, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform,
      apply_ite (OracleComp.evalWith _), apply_ite ProbComp.eval, runWith_norm, pmf_norm]
  · pmf_swap with b
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    have hite {α β : Type} (p : PMF α) (c : Bool) (f : α → PMF β) (d : PMF β) :
        (if c then p.bind f else d) = p.bind fun a => if c then f a else d := by
      cases c <;> simp [PMF.bind_const]
    conv_rhs => simp only [hite, PMF.map_bind]
    rw [PMF.bind_comm (OracleComp.evalWith _ (A.choose keys.1))]
    refine PMF.bind_congr_on_support _ _ _ fun encOut henc => ?_
    congr 1
    · refine congrArg (fun f => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle f) _)
        (funext fun req => ?_)
      rw [eval_relayKemRedPhase1Handler E reqKs aead hSSLen]
      dsimp only [relayH1Phase1Oracle]
      split_ifs with hq
      · simp [eq_of_beq hq, hpkeBasePhase1Oracle, hpkeBaseOpenFn, hCorr keys hkeys encOut henc]
      · rfl
    · funext choice
      cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
      · simp [PMF.map]
      · simp only [↓reduceIte, PMF.map, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun rn =>
          congrArg (PMF.bind · (fun a => PMF.pure (a ^^ b)))
            (congrArg (fun f => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle f) _)
              (funext fun req => ?_)))
        rw [eval_relayKemRedPhase2Handler E reqKs expKs respKdf aead sampleRN rnLen hSSLen
          keys.2 ⟨encOut.1, encOut.2, choice.info, choice.aad, _, expKs encOut.2 choice.info, rn,
            _⟩ req]
        refine congrArg ProbComp.eval ?_
        dsimp only [relayH1Phase2Oracle, ohttpRelayPhase2Oracle, gatewayEncapOther, encapRespSeal]
        by_cases hencEq : (decOHTTPPhase2Query.decode req.2).enc == encOut.1
        · simp only [eq_of_beq hencEq, beq_self_eq_true, ↓reduceIte, hpkeBaseOpenFn,
            hCorr keys hkeys encOut henc, Option.bind_some]
        · simp only [hencEq, Bool.false_eq_true, ↓reduceIte]
          rfl
  · pmf_swap with b keys ssRand encOut
    refine congrArg₂ PMF.bind
      (congrArg (fun f => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle f) _)
        (funext fun req =>
          eval_relayKemRedPhase1Handler E reqKs aead hSSLen keys.2 encOut.1 ssRand req))
      (funext fun choice => ?_)
    cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
    · simp [PMF.map]
    · simp only [↓reduceIte, PMF.map, Function.comp_def, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun rn =>
        congrArg (PMF.bind · (fun a => PMF.pure (a ^^ b)))
          (congrArg (fun f => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle f) _)
            (funext fun req =>
              eval_relayKemRedPhase2Handler E reqKs expKs respKdf aead sampleRN rnLen hSSLen
                keys.2 ⟨encOut.1, ssRand, choice.info, choice.aad, _, expKs ssRand choice.info, rn,
                  _⟩ req)))

private theorem advantage_relayH1All_relayH1_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) {q₁ : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (b : Bool) :
    Experiment.advantage
        (relayH1All E sampleSS reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b)
        (relayH1 E sampleSS reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b) ≤
      (q₁ : ℝ≥0) * γ := by
  simp only [Experiment.advantage, relayH1All, relayH1, ProbComp.eval_bind]
  peel_binds keys ssRand
  have hbad (req : Unit × List Bool) :
      (∑' encOut : List Bool × List Bool,
        (ProbComp.eval (E.encaps keys.1)) encOut *
          if decide ((decHPKEBaseQuery.decode req.2).enc = encOut.1) then (1 : ENNReal) else 0) ≤
        (γ : ENNReal) := by
    rw [← Probability.PMF.map_apply_true]
    ennreal_to_real
    simpa only [ProbComp.eval_map, eq_comm] using
      hEncGuess keys keys_mem (decHPKEBaseQuery.decode req.2).enc
  have hrun := Game.run_bind_le_of_stateless (ProbComp.eval (E.encaps keys.1))
    (fun encOut => relayH1Phase1Oracle E reqKs aead keys.2 encOut.1 ssRand)
    (hpkeBasePhase1Oracle E reqKs aead keys.2)
    (fun encOut req => decide ((decHPKEBaseQuery.decode req.2).enc = encOut.1))
    (fun encOut choice =>
      ProbComp.eval (relayH1Phase2 E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b
        keys.2 encOut.1 ssRand choice))
    (hQ₁ keys.1)
    (fun encOut req hfalse => by
      simp [relayH1Phase1Oracle, beq_eq_false_iff_ne.mpr (by simpa using hfalse)])
    hbad true
  have hadv := Game.advantage_le_of_apply_le (by finiteness) hrun.1 hrun.2
  ennreal_to_real at hadv
  exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hadv)

/-- Filter a distinguished key out of a lazy association-list cache (reused in both the HPKE KDF
hop and the response HKDF hop). -/
private def stripKey (key : List Bool) (c : List (List Bool × List Bool)) :
    List (List Bool × List Bool) :=
  c.filter fun e => e.1 != key

private theorem stripKey_cons_of_ne {key k w : List Bool} (hne : k ≠ key)
    (c : List (List Bool × List Bool)) :
    stripKey key ((k, w) :: c) = (k, w) :: stripKey key c := by
  simp [stripKey, bne_iff_ne, hne]

private theorem lookup_stripKey {key q : List Bool} (hne : q ≠ key)
    (c : List (List Bool × List Bool)) :
    (stripKey key c).lookup q = c.lookup q := by
  have h := List.lookup_filter_not_contains c [key] q
  rw [show (fun e : List Bool × List Bool => !([key].contains e.1)) = (fun e => e.1 != key) from
    funext fun e => by
      by_cases h' : e.1 = key <;> simp [h', bne]] at h
  simpa [stripKey, hne] using h

private theorem cachedDistOracle_cap_inv
    (valid : List Bool → Bool) {dist : PMF (List Bool)} {cap : ℕ}
    (hSupp : ∀ w ∈ dist.support, w.length ≤ cap)
    {q : List Bool} {c c' : List (List Bool × List Bool)} {w : List Bool}
    (hcap : ∀ e ∈ c, e.2.length ≤ cap)
    (hmem : (w, c') ∈ (cachedDistOracle valid dist q c).support) :
    ∀ e ∈ c', e.2.length ≤ cap := by
  dsimp only [cachedDistOracle, Cslib.memoize] at hmem
  split_ifs at hmem
  · cases hlook : c.lookup q with
    | some v =>
      simp only [hlook, pmf_norm] at hmem
      supp_cases hmem
      exact hcap
    | none =>
      simp only [hlook, pmf_norm] at hmem
      supp_cases hmem with ⟨v, hv, hEq⟩
      exact hEq.2 ▸ List.forall_mem_cons.mpr ⟨hSupp v hv, hcap⟩
  · supp_cases hmem
    exact hcap

private theorem cachedDistOracle_inv
    (valid : List Bool → Bool) {dist : PMF (List Bool)} {cap : ℕ}
    (hSupp : ∀ w ∈ dist.support, w.length ≤ cap)
    {kStar wStar q : List Bool} {c c' : List (List Bool × List Bool)} {w : List Bool}
    (hinv : (∀ e ∈ c, e.2.length ≤ cap) ∧ c.lookup kStar = some wStar)
    (hmem : (w, c') ∈ (cachedDistOracle valid dist q c).support) :
    (∀ e ∈ c', e.2.length ≤ cap) ∧ c'.lookup kStar = some wStar := by
  refine ⟨cachedDistOracle_cap_inv valid hSupp hinv.1 hmem, ?_⟩
  dsimp only [cachedDistOracle, Cslib.memoize] at hmem
  split_ifs at hmem
  · cases hlook : c.lookup q with
    | some v =>
      simp only [hlook, pmf_norm] at hmem
      supp_cases hmem
      exact hinv.2
    | none =>
      have hne : q ≠ kStar := fun h => by simp [h, hinv.2] at hlook
      simp only [hlook, pmf_norm] at hmem
      supp_cases hmem with ⟨_, _, hEq⟩
      simp [hEq.2, List.lookup, beq_eq_false_iff_ne.mpr hne.symm, hinv.2]
  · supp_cases hmem
    exact hinv.2

private theorem cachedDistOracle_stripKey_take
    (valid : List Bool → Bool) {samp : ProbComp (List Bool)} {cap : ℕ}
    (hSupp : ∀ w ∈ (ProbComp.eval samp).support, w.length ≤ cap)
    {kStar q : List Bool} {c : List (List Bool × List Bool)}
    (hval : valid q = true) (hne : q ≠ kStar)
    (hcap : ∀ e ∈ c, e.2.length ≤ cap) :
    (cachedDistOracle valid (ProbComp.eval samp) q c).map
        (fun p => (List.take cap p.1, stripKey kStar p.2)) =
      ProbComp.eval (cachedSamplerOracle (fun _ => true) samp q (stripKey kStar c)) := by
  simp only [eval_cachedSamplerOracle, cachedDistOracle, hval, ↓reduceIte, Cslib.memoize,
    lookup_stripKey hne, pmf_norm]
  cases hcl : c.lookup q with
  | some w => simp [List.take_of_length_le (hcap _ (List.mem_of_lookup_eq_some hcl))]
  | none =>
    simp only [pmf_norm, stripKey_cons_of_ne hne]
    peel_binds w
    rw [List.take_of_length_le (hSupp w w_mem)]

private theorem support_map_bind2_le {α β : Type} {p : ProbComp α} {q : ProbComp β}
    {g : α → β → List Bool × List Bool} {cap : ℕ}
    (h : ∀ a ∈ (ProbComp.eval p).support, ∀ b ∈ (ProbComp.eval q).support,
      (encProd encBits encBits (g a b)).length ≤ cap) :
    ∀ w ∈ (ProbComp.eval (encProd encBits encBits <$>
      (do let a ← p; let b ← q; pure (g a b)))).support, w.length ≤ cap := by
  intro w hw
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure] at hw
  supp_cases hw with ⟨p, hp, rfl⟩
  rcases hp with ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

private theorem salt_length_beq_of_not_skip {encStar rn : List Bool} {encLen rnLen : ℕ}
    {rnStar ctResp ctRespStar : List Bool} (hEnc : encStar.length = encLen)
    (hq2 : ¬(((rn, ctResp) == (rnStar, ctRespStar) || rn.length != rnLen) = true)) :
    ((encStar ++ rn).length == encLen + rnLen) = true := by
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hq2
  simp [hEnc, hq2.2]

private theorem hpkeKdfPhase2_cache_inv
    {E : KEM (List Bool) (List Bool) (List Bool) (List Bool)}
    {reqKs : List Bool → List Bool → List Bool × List Bool}
    {expKs : List Bool → List Bool → List Bool}
    {sampleReqKN : ProbComp (List Bool × List Bool)} {sampleExpSec : ProbComp (List Bool)}
    {respKdf : List Bool → List Bool → List Bool × List Bool}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN : ProbComp (List Bool)} {rnLen combCap : ℕ}
    (hSupp : ∀ w ∈ (ProbComp.eval (encProd encBits encBits <$>
      ohttpSampleReqAndExp sampleReqKN sampleExpSec)).support, w.length ≤ combCap)
    {ctx : HpkeKdfPhase2Ctx}
    (req : Unit × List Bool) (c : List (List Bool × List Bool))
    (hcap : ∀ e ∈ c, e.2.length ≤ combCap)
    (a : List Bool) (c' : List (List Bool × List Bool))
    (hmem : (a, c') ∈ (ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun _ => true)
        (ProbComp.eval (encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec))
        r.2 s)
      (relayHpkeKdfPhase2Handler E reqKs expKs respKdf aead sampleRN rnLen combCap ctx req)
      c).support) :
    ∀ e ∈ c', e.2.length ≤ combCap := by
  dsimp only [relayHpkeKdfPhase2Handler] at hmem
  split_ifs at hmem <;> simp only [runWith_norm, pmf_norm] at hmem
  all_goals
    try
      supp_cases hmem
      exact hcap
  · supp_cases hmem with ⟨⟨w, c0⟩, hw, _, hEq⟩
    exact hEq ▸ cachedDistOracle_cap_inv _ hSupp hcap (ProbComp.eval_map _ _ ▸ hw)
  · supp_cases hmem with ⟨⟨w, c0⟩, hw, hrest⟩
    have hc0 := cachedDistOracle_cap_inv _ hSupp hcap (ProbComp.eval_map _ _ ▸ hw)
    split_ifs at hrest <;>
      (simp only [runWith_norm, pmf_norm] at hrest
       supp_cases hrest
       exact hc0)

private theorem hpkeKdfPhase2_bisim
    {E : KEM (List Bool) (List Bool) (List Bool) (List Bool)}
    {reqKs : List Bool → List Bool → List Bool × List Bool}
    {expKs : List Bool → List Bool → List Bool}
    {sampleReqKN : ProbComp (List Bool × List Bool)} {sampleExpSec : ProbComp (List Bool)}
    {respKdf : List Bool → List Bool → List Bool × List Bool}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN : ProbComp (List Bool)} {rnLen combCap : ℕ}
    (hSupp : ∀ w ∈ (ProbComp.eval (encProd encBits encBits <$>
      ohttpSampleReqAndExp sampleReqKN sampleExpSec)).support, w.length ≤ combCap)
    {ctx : HpkeKdfPhase2Ctx}
    (req : Unit × List Bool) (c : List (List Bool × List Bool))
    (hcap : ∀ e ∈ c, e.2.length ≤ combCap) :
    (ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun _ => true)
        (ProbComp.eval (encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec))
        r.2 s)
      (relayHpkeKdfPhase2Handler E reqKs expKs respKdf aead sampleRN rnLen combCap ctx req)
      c).map (fun p => (p.1, stripKey ctx.infoStar p.2)) =
    ProbComp.eval (relayH2Phase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf aead
      sampleRN rnLen ctx req (stripKey ctx.infoStar c)) := by
  dsimp only [relayHpkeKdfPhase2Handler, relayH2Phase2Handler]
  set q := decOHTTPPhase2Query.decode req.2
  split_ifs with hk0 hq0 henc0 hi0 hk1 hq1 henc1 hi1 hdec1 hk2
  all_goals simp only [runWith_norm, pmf_norm, PMF.map, Function.comp_def]
  · have hstep := cachedDistOracle_stripKey_take (fun _ => true) hSupp rfl
      (fun h => hi0 (beq_iff_eq.mpr h)) hcap
    simp only [← hstep, PMF.map, Function.comp_def, pmf_norm]
  · have hstep := cachedDistOracle_stripKey_take (fun _ => true) hSupp rfl
      (fun h => hi1 (beq_iff_eq.mpr h)) hcap
    simp only [← hstep, PMF.map, Function.comp_def, pmf_norm]
    peel_binds raw_c
    split_ifs <;> simp [runWith_norm, PMF.map, pmf_norm]

private theorem eval_relayHpkeKdf
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) {combCap : ℕ}
    (hCombCap : ∀ ss info,
      (encProd encBits encBits (ohttpCombinedKs reqKs expKs ss info)).length ≤ combCap)
    (hCombSupp : ∀ rkn ∈ (ProbComp.eval sampleReqKN).support,
      ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (encProd encBits encBits rkn, es)).length ≤ combCap)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (kdfPrfExperiment (ohttpCombinedKs reqKs expKs) sampleSS
        (ohttpSampleReqAndExp sampleReqKN sampleExpSec)
        (ohttpRelayHpkeKdfRed E reqKs expKs respKdf aead sampleRN rnLen validReq validResp combCap
          A) bit) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (if bit then
            relayH2 E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen validReq
              validResp A b
          else
            relayH1 E sampleSS reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b)).map
          fun g => g ^^ b := by
  cases bit
  · simp only [kdfPrfExperiment, ohttpRelayHpkeKdfRed, relayH1, relayH1Phase2, ohttpCombinedKs,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform, apply_ite (OracleComp.evalWith _),
      apply_ite ProbComp.eval, runWith_norm, pmf_norm]
    pmf_swap with b keys ss choice
    cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
    · simp [PMF.bind_const, PMF.map]
    · simp only [↓reduceIte, runWith_norm, pmf_norm]
      have htake info :=
        by simpa only [ohttpCombinedKs] using List.take_of_length_le (hCombCap ss info)
      simp only [htake, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      peel_binds encOut rn
      refine congrArg (PMF.map _)
        (congrArg (fun f => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle f) _)
          (funext fun req => ?_))
      dsimp only [relayHpkeKdfPhase2Handler, relayH1Phase2Oracle]
      set q := decOHTTPPhase2Query.decode req.2
      by_cases hi : q.info == choice.info
      · simp only [eq_of_beq hi, beq_self_eq_true, ↓reduceIte, apply_ite (OracleComp.evalWith _),
          apply_ite ProbComp.eval, apply_ite PMF.pure, runWith_norm, ProbComp.eval_pure]
      · simp only [hi, Bool.false_eq_true, ↓reduceIte, apply_ite (OracleComp.evalWith _),
          apply_ite ProbComp.eval, apply_ite PMF.pure, OracleComp.evalWith_bind,
          OracleComp.evalWith_map, runWith_norm, pmf_norm, htake,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · simp only [kdfPrfExperiment, ohttpRelayHpkeKdfRed, relayH2, ↓reduceIte,
      ProbOracleComp.eval_runState, eval_cachedSamplerOracle, ProbComp.eval_uniform,
      ohttpSampleReqAndExp, runWith_norm, pmf_norm]
    pmf_swap with b keys choice
    cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
    · simp [runWith_norm]
    · simp only [↓reduceIte, runWith_norm, cachedDistOracle, Cslib.memoize, List.lookup_nil,
        pmf_norm]
      peel_binds encOut rknStar esStar
      simp only [List.take_of_length_le (hCombSupp rknStar rknStar_mem esStar esStar_mem),
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      let wStar := encProd encBits encBits (encProd encBits encBits rknStar, esStar)
      peel_binds rn
      let ctx : HpkeKdfPhase2Ctx := ⟨keys.2, encOut.1, choice.info, choice.aad,
        aead.encrypt rknStar.1 (if b then choice.req₁ else choice.req₀) choice.aad rknStar.2,
        rknStar.1, rknStar.2, esStar, rn,
        aead.encrypt (respKdf esStar (encOut.1 ++ rn)).1
          (if b then choice.resp₁ else choice.resp₀) [] (respKdf esStar (encOut.1 ++ rn)).2⟩
      have hbisim := ProbOracleComp.runWith_map_fst_of_invariant _
        (fun req c => ProbComp.eval (relayH2Phase2Handler E reqKs expKs sampleReqKN sampleExpSec
          respKdf aead sampleRN rnLen ctx req c))
        (stripKey choice.info) (fun c => ∀ e ∈ c, e.2.length ≤ combCap)
        (hpkeKdfPhase2_cache_inv (ctx := ctx) (support_map_bind2_le hCombSupp))
        (hpkeKdfPhase2_bisim (ctx := ctx) (support_map_bind2_le hCombSupp))
        (A.guess ⟨choice.state, encOut.1, ctx.ctReqStar, rn, ctx.ctRespStar⟩) [(choice.info, wStar)]
        (fun e he => List.mem_singleton.mp he ▸ hCombSupp rknStar rknStar_mem esStar esStar_mem)
      simpa only [stripKey, List.filter_cons, bne_self_eq_false, List.filter_nil,
        Bool.false_eq_true, ↓reduceIte, ProbOracleComp.eval_runState, cachedDistOracle,
        Cslib.memoize, ohttpSampleReqAndExp, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map, Function.comp_def, pmf_norm] using
        congrArg (PMF.map fun g => g ^^ b) hbisim

private theorem respKdfChallengeEncap_inv
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)} {encLen rnLen respKnCap : ℕ}
    (hSupp : ∀ w ∈ (ProbComp.eval (encProd encBits encBits <$>
      ohttpSampleRespKN sampleRespKey sampleRespNonce)).support, w.length ≤ respKnCap)
    {encStar rnStar resp wStar : List Bool}
    {ic0 rc0 ic1 rc1 : List (List Bool × List Bool)} {ans : List Bool}
    (hinv : (∀ e ∈ rc0, e.2.length ≤ respKnCap) ∧ rc0.lookup (encStar ++ rnStar) = some wStar)
    (hmem : ((ans, ic1), rc1) ∈ (ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun salt => salt.length == encLen + rnLen)
        (ProbComp.eval
          (encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce))
        r.2 s)
      (respKdfChallengeEncap aead sampleRN respKnCap encStar resp ic0) rc0).support) :
    (∀ e ∈ rc1, e.2.length ≤ respKnCap) ∧ rc1.lookup (encStar ++ rnStar) = some wStar := by
  simp only [respKdfChallengeEncap, runWith_norm, pmf_norm] at hmem
  supp_cases hmem with ⟨_, _, ⟨_, _⟩, hw, _, hEq⟩
  exact hEq ▸ cachedDistOracle_inv _ hSupp hinv (ProbComp.eval_map _ _ ▸ hw)

private theorem respKdfPhase2_cache_inv
    {E : KEM (List Bool) (List Bool) (List Bool) (List Bool)}
    {reqKs : List Bool → List Bool → List Bool × List Bool}
    {expKs : List Bool → List Bool → List Bool}
    {sampleReqKN : ProbComp (List Bool × List Bool)} {sampleExpSec : ProbComp (List Bool)}
    {respKdf : List Bool → List Bool → List Bool × List Bool}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)} {encLen rnLen respKnCap : ℕ}
    (hSupp : ∀ w ∈ (ProbComp.eval (encProd encBits encBits <$>
      ohttpSampleRespKN sampleRespKey sampleRespNonce)).support, w.length ≤ respKnCap)
    {ctx : IdealPhase2Ctx}
    (req : Unit × List Bool)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool))
    (hinv : (∀ e ∈ st.2, e.2.length ≤ respKnCap) ∧
      st.2.lookup (ctx.encStar ++ ctx.rnStar) =
        some (encProd encBits encBits (ctx.respKeyStar, ctx.respNonceStar)))
    (a : List Bool) (st' : List (List Bool × List Bool) × List (List Bool × List Bool))
    (hmem : (a, st') ∈ ((ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun salt => salt.length == encLen + rnLen)
        (ProbComp.eval
          (encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce))
        r.2 s)
      (relayRespKdfPhase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen
        respKnCap ⟨ctx.sk, ctx.encStar, ctx.infoStar, ctx.aadStar, ctx.ctReqStar, ctx.rknKey,
          ctx.rknNonce, ctx.rnStar, ctx.ctRespStar⟩ req st.1) st.2).map
        (fun ⟨⟨x, y⟩, z⟩ => (x, y, z))).support) :
    (∀ e ∈ st'.2, e.2.length ≤ respKnCap) ∧
      st'.2.lookup (ctx.encStar ++ ctx.rnStar) =
        some (encProd encBits encBits (ctx.respKeyStar, ctx.respNonceStar)) := by
  rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨⟨_, _⟩, _⟩, hmem', hEq⟩
  cases hEq
  dsimp only [relayRespKdfPhase2Handler] at hmem'
  split_ifs at hmem'
  all_goals try exact respKdfChallengeEncap_inv (sampleRN := sampleRN) hSupp hinv hmem'
  all_goals try
    simp only [runWith_norm, pmf_norm] at hmem'
    supp_cases hmem'
    exact hinv
  simp only [runWith_norm, pmf_norm] at hmem'
  supp_cases hmem' with ⟨⟨_, _⟩, hw, _, hEq⟩
  exact hEq ▸ cachedDistOracle_inv _ hSupp hinv (ProbComp.eval_map _ _ ▸ hw)

private theorem respKdfChallengeEncap_bisim
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)} {encLen rnLen respKnCap : ℕ}
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hSupp : ∀ w ∈ (ProbComp.eval (encProd encBits encBits <$>
      ohttpSampleRespKN sampleRespKey sampleRespNonce)).support, w.length ≤ respKnCap)
    {ctx : IdealPhase2Ctx} (hEnc : ctx.encStar.length = encLen)
    (resp : List Bool) (ic rc : List (List Bool × List Bool))
    (hinv : (∀ e ∈ rc, e.2.length ≤ respKnCap) ∧
      rc.lookup (ctx.encStar ++ ctx.rnStar) =
        some (encProd encBits encBits (ctx.respKeyStar, ctx.respNonceStar))) :
    (ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun salt => salt.length == encLen + rnLen)
        (ProbComp.eval
          (encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce))
        r.2 s)
      (respKdfChallengeEncap aead sampleRN respKnCap ctx.encStar resp ic) rc).map
        (fun x => (x.1.1, (x.1.2, stripKey (ctx.encStar ++ ctx.rnStar) x.2))) =
    ProbComp.eval (idealChallengeEncap aead sampleRN sampleRespKey sampleRespNonce false ctx resp
      ic (stripKey (ctx.encStar ++ ctx.rnStar) rc)) := by
  simp only [respKdfChallengeEncap, idealChallengeEncap, runWith_norm, pmf_norm]
  peel_binds rn'
  have hval : (ctx.encStar ++ rn').length = encLen + rnLen := by simp [hEnc, hRnLen rn' rn'_mem]
  by_cases hcoll : rn' == ctx.rnStar
  · simp only [↓reduceIte, eq_of_beq hcoll, beq_self_eq_true, cachedDistOracle,
      eq_of_beq hcoll ▸ beq_iff_eq.mpr hval, Cslib.memoize, hinv.2,
      List.take_of_length_le (hinv.1 _ (List.mem_of_lookup_eq_some hinv.2)),
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc, Bool.false_eq_true, pmf_norm]
  · simp only [hcoll, Bool.false_eq_true, ↓reduceIte, PMF.map, Function.comp_def, pmf_norm,
      ← cachedDistOracle_stripKey_take (fun s => s.length == encLen + rnLen) hSupp
        (beq_iff_eq.mpr hval) (fun h => hcoll (beq_iff_eq.mpr (List.append_cancel_left h))) hinv.1]

private theorem respKdfPhase2_bisim
    {E : KEM (List Bool) (List Bool) (List Bool) (List Bool)}
    {reqKs : List Bool → List Bool → List Bool × List Bool}
    {expKs : List Bool → List Bool → List Bool}
    {sampleReqKN : ProbComp (List Bool × List Bool)} {sampleExpSec : ProbComp (List Bool)}
    {respKdf : List Bool → List Bool → List Bool × List Bool}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)} {encLen rnLen respKnCap : ℕ}
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hSupp : ∀ w ∈ (ProbComp.eval (encProd encBits encBits <$>
      ohttpSampleRespKN sampleRespKey sampleRespNonce)).support, w.length ≤ respKnCap)
    {ctx : IdealPhase2Ctx} (hEnc : ctx.encStar.length = encLen)
    (req : Unit × List Bool)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool))
    (hinv : (∀ e ∈ st.2, e.2.length ≤ respKnCap) ∧
      st.2.lookup (ctx.encStar ++ ctx.rnStar) =
        some (encProd encBits encBits (ctx.respKeyStar, ctx.respNonceStar))) :
    (((ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun salt => salt.length == encLen + rnLen)
        (ProbComp.eval
          (encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce))
        r.2 s)
      (relayRespKdfPhase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen
        respKnCap ⟨ctx.sk, ctx.encStar, ctx.infoStar, ctx.aadStar, ctx.ctReqStar, ctx.rknKey,
          ctx.rknNonce, ctx.rnStar, ctx.ctRespStar⟩ req st.1) st.2).map
        (fun ⟨⟨x, y⟩, z⟩ => (x, y, z))).map
      (fun p => (p.1, (p.2.1, stripKey (ctx.encStar ++ ctx.rnStar) p.2.2)))) =
    ProbComp.eval (relayIdealPhase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf aead
      sampleRN sampleRespKey sampleRespNonce rnLen false ctx req
      (st.1, stripKey (ctx.encStar ++ ctx.rnStar) st.2)) := by
  simp only [PMF.map_comp, relayRespKdfPhase2Handler, relayIdealPhase2Handler]
  split_ifs with hk0 _ _ _ hk1 _ _ _ _ hk2 hq2 hsame
  all_goals try exact respKdfChallengeEncap_bisim hRnLen hSupp hEnc _ st.1 st.2 hinv
  all_goals try solve | simp [runWith_norm, pmf_norm, Function.comp_def]
  · simp only [runWith_norm, ProbComp.eval_bind, PMF.map_bind, Function.comp_def]
    peel_binds raw_c
    split_ifs <;> simp [ProbComp.eval_pure, PMF.map, pmf_norm]
  · simp only [eq_of_beq hsame, runWith_norm, cachedDistOracle, Cslib.memoize, hinv.2, ↓reduceIte,
      List.take_of_length_le (hinv.1 _ (List.mem_of_lookup_eq_some hinv.2)), pmf_norm,
      eq_of_beq hsame ▸ salt_length_beq_of_not_skip hEnc hq2,
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · simp only [runWith_norm, PMF.map, Function.comp_def, pmf_norm, ← cachedDistOracle_stripKey_take
      (fun s => s.length == encLen + rnLen) hSupp (salt_length_beq_of_not_skip hEnc hq2)
      (fun h => hsame (beq_iff_eq.mpr (List.append_cancel_left h))) hinv.1]

private theorem respKdfChallengeEncap_eval_false
    {respKdf : List Bool → List Bool → List Bool × List Bool}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN : ProbComp (List Bool)} {encLen rnLen respKnCap : ℕ}
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hRespKnCap : ∀ es salt, salt.length = encLen + rnLen →
      (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    {es encStar resp : List Bool} (hEnc : encStar.length = encLen)
    (cache : List (List Bool × List Bool)) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle fun r =>
        PMF.pure (if r.2.length == encLen + rnLen then encProd encBits encBits (respKdf es r.2)
          else []))
      (respKdfChallengeEncap aead sampleRN respKnCap encStar resp cache) =
    (ProbComp.eval (encapRespSeal respKdf aead sampleRN es encStar resp)).bind fun ans =>
      PMF.pure (ans, cache) := by
  simp only [respKdfChallengeEncap, encapRespSeal, OracleComp.evalWith_bind,
    OracleComp.evalWith_map, runWith_norm, pmf_norm]
  peel_binds rn'
  have hS' : (encStar ++ rn').length = encLen + rnLen := by simp [hEnc, hRnLen rn' rn'_mem]
  simp only [hS', beq_self_eq_true, ↓reduceIte, List.take_of_length_le (hRespKnCap es _ hS'),
    (Decoder.pair Decoder.bits Decoder.bits).decode_enc, pmf_norm]

private theorem eval_relayRespKdf
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) {encLen rnLen respKnCap : ℕ}
    (validReq validResp : List Bool → List Bool → Bool)
    (hEncLen : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (E.encaps keys.1)).support, encOut.1.length = encLen)
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hRespKnCap : ∀ es salt, salt.length = encLen + rnLen →
      (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (ohttpRespKdfPrfExperiment (fun salt => salt.length == encLen + rnLen) respKdf
        sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpRelayRespKdfRed E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen
          validReq validResp respKnCap A) bit) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (if bit then
            relayIdeal E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
              sampleRespNonce rnLen validReq validResp false A b b
          else
            relayH2 E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen validReq
              validResp A b)).map fun g => g ^^ b := by
  cases bit <;> simp only [ohttpRespKdfPrfExperiment, ohttpRelayRespKdfRed, relayH2, relayIdeal,
    ohttpSampleRespKN, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.eval_runState,
    eval_cachedSamplerOracle, ProbComp.eval_uniform, runWith_norm, pmf_norm]
  all_goals pmf_swap with b
  all_goals peel_binds keys
  all_goals pmf_swap with choice
  all_goals cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
  all_goals try solve | simp [PMF.bind_const, PMF.map, runWith_norm]
  all_goals simp only [↓reduceIte, runWith_norm, pmf_norm]
  all_goals try rw [PMF.bind_comm (ProbComp.eval sampleExpSec)]
  all_goals peel_binds encOut
  all_goals try rw [PMF.bind_comm (ProbComp.eval sampleExpSec)]
  all_goals peel_binds rkn
  all_goals have hEnc := hEncLen keys keys_mem encOut encOut_mem
  · generalize (if b then choice.req₁ else choice.req₀) = reqB
    generalize (if b then choice.resp₁ else choice.resp₀) = respB
    peel_binds es rn
    rw [ProbOracleComp.eval_runState]
    simp only [List.length_append, hEnc, hRnLen rn rn_mem, beq_self_eq_true, ↓reduceIte, StateT.run,
      List.take_of_length_le (hRespKnCap es (encOut.1 ++ rn) (by simp [hEnc, hRnLen rn rn_mem])),
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc, PMF.map, Function.comp_def, pmf_norm]
    refine congrArg (PMF.bind · fun a => PMF.pure (a.1 ^^ b))
      (congrArg (fun o => ProbOracleComp.runWith o _ []) (funext fun req => funext fun cache => ?_))
    dsimp only [relayRespKdfPhase2Handler, relayH2Phase2Handler]
    split_ifs with hk0 _ _ _ hk1 _ _ _ _ hk2 hq2
    all_goals try simpa only [ProbComp.eval_bind, ProbComp.eval_pure] using
      respKdfChallengeEncap_eval_false hRnLen hRespKnCap hEnc cache
    all_goals try solve | simp [runWith_norm, PMF.map, pmf_norm]
    have hS' := eq_of_beq (salt_length_beq_of_not_skip hEnc hq2)
    simp only [OracleComp.evalWith_map, runWith_norm, pmf_norm, hS', beq_self_eq_true, ↓reduceIte,
      List.take_of_length_le (hRespKnCap es _ hS'),
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · peel_binds rn
    simp only [cachedDistOracle, List.length_append, hEnc, hRnLen rn rn_mem, beq_self_eq_true,
      ↓reduceIte, Cslib.memoize, List.lookup_nil, pmf_norm]
    peel_binds kStar nStar
    let ctx : IdealPhase2Ctx := ⟨keys.2, encOut.1, choice.info, choice.aad,
      aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2, rkn.1, rkn.2,
      rn, aead.encrypt kStar (if b then choice.resp₁ else choice.resp₀) [] nStar, kStar, nStar⟩
    rw [ProbOracleComp.eval_runState]
    simpa only [(Decoder.pair Decoder.bits Decoder.bits).decode_enc, StateT.run, cachedDistOracle,
      List.take_of_length_le (hRespKnSupp _ kStar_mem _ nStar_mem), stripKey, List.filter_cons,
      bne_self_eq_false, List.filter_nil, Bool.false_eq_true, ↓reduceIte, Cslib.memoize,
      ohttpSampleRespKN, PMF.map, Function.comp_def, pmf_norm] using
      congrArg (PMF.map fun g => g ^^ b) (ProbOracleComp.runWith_map_fst_of_invariant _ _
        (fun st : _ × _ => (st.1, stripKey (encOut.1 ++ rn) st.2)) _
        (respKdfPhase2_cache_inv (ctx := ctx) (support_map_bind2_le hRespKnSupp))
        (respKdfPhase2_bisim (ctx := ctx) hRnLen (support_map_bind2_le hRespKnSupp) hEnc)
        (A.guess ⟨choice.state, encOut.1, ctx.ctReqStar, rn, ctx.ctRespStar⟩)
        ([], [(encOut.1 ++ rn, encProd encBits encBits (kStar, nStar))])
        ⟨fun _ he => List.mem_singleton.mp he ▸ hRespKnSupp _ kStar_mem _ nStar_mem, by simp [ctx]⟩)

private theorem advantage_relayIdeal_coll_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) (A : OHTTPRelayAdv)
    {q₂ : ℕ} {δ : ℝ≥0} (hQ₂ : ∀ ch, (A.guess ch).IsQueryBounded q₂)
    (hRnGuess : ∀ r, Pr[(fun rn => decide (rn = r)) <$> sampleRN] ≤ (δ : ℝ)) (b : Bool) :
    Experiment.advantage
        (relayIdeal E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
          sampleRespNonce rnLen validReq validResp false A b b)
        (relayIdeal E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
          sampleRespNonce rnLen validReq validResp true A b b) ≤
      (q₂ : ℝ≥0) * δ := by
  simp only [Experiment.advantage, relayIdeal, ProbComp.eval_bind]
  peel_binds keys choice
  cases validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁
  · simp [Game.advantage]
  · simp only [↓reduceIte, ProbComp.eval_bind]
    peel_binds encOut rkn rn kStar nStar
    set ctReq := aead.encrypt rkn.1 (if b then choice.req₁ else choice.req₀) choice.aad rkn.2
    set ctResp := aead.encrypt kStar (if b then choice.resp₁ else choice.resp₀) [] nStar
    let ctx : IdealPhase2Ctx :=
      ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, rn, ctResp, kStar, nStar⟩
    have hRnLe : (ProbComp.eval sampleRN).toOuterMeasure {rn} ≤ (δ : ENNReal) := by
      rw [PMF.toOuterMeasure_apply_singleton]
      have hpr := hRnGuess rn
      rw [ProbComp.eval_map, Probability.PMF.map_apply_true] at hpr
      ennreal_to_real
      refine le_of_eq_of_le (Eq.symm ?_) hpr
      rw [tsum_eq_single rn] <;> simp +contextual
    have hstep (req : Unit × List Bool) :
        ∀ s : List (List Bool × List Bool) × List (List Bool × List Bool),
        CloseTo
          (ProbComp.eval (relayIdealPhase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf
            aead sampleRN sampleRespKey sampleRespNonce rnLen false ctx req s))
          (ProbComp.eval (relayIdealPhase2Handler E reqKs expKs sampleReqKN sampleExpSec respKdf
            aead sampleRN sampleRespKey sampleRespNonce rnLen true ctx req s))
          (δ : ENNReal) := fun ⟨ic, rc⟩ => by
      have hce (resp : List Bool) :
          CloseTo
            (ProbComp.eval (idealChallengeEncap aead sampleRN sampleRespKey sampleRespNonce false
              ctx resp ic rc))
            (ProbComp.eval (idealChallengeEncap aead sampleRN sampleRespKey sampleRespNonce true
              ctx resp ic rc)) (δ : ENNReal) := by
        simp only [idealChallengeEncap, ProbComp.eval_bind]
        exact (Cslib.Interactive.CloseTo.bind_of_eq_on (ProbComp.eval sampleRN) _ _ {rn}
          fun rn' _ hne => by
            have hbf : (rn' == rn) = false := beq_eq_false_iff_ne.mpr (by simpa using hne)
            simp [ctx, hbf]).mono hRnLe
      dsimp only [relayIdealPhase2Handler]
      set q := decOHTTPPhase2Query.decode req.2
      by_cases hk0 : q.kind == 0
      · simp only [hk0, ↓reduceIte]
        exact (CloseTo.refl _).mono zero_le
      · by_cases hk1 : q.kind == 1
        · simp only [hk0, hk1, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          all_goals first | exact hce _ | exact (CloseTo.refl _).mono zero_le
        · simp only [hk0, hk1, Bool.false_eq_true, ↓reduceIte]
          exact (CloseTo.refl _).mono zero_le
    have hclose := ProbOracleComp.closeTo_runWith_of_isQueryBounded hstep
      (hQ₂ ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩) ([], [])
    rw [ProbComp.eval_map, ProbComp.eval_map, ProbOracleComp.eval_runState,
      ProbOracleComp.eval_runState]
    have hadv := Game.coe_advantage_map_le_of_closeTo hclose Prod.fst
    exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using hadv)

/-- Filter entries with leading tag bit `tag` out of a tagged cache, stripping the tag bit. -/
private def filterTaggedCache (tag : Bool) (c : List (List Bool × List Bool)) :
    List (List Bool × List Bool) :=
  c.filterMap fun e =>
    match e.1 with
    | b :: k => if b == tag then some (k, e.2) else none
    | [] => none

/-- Split a single tagged cache (`false :: k` for HPKE `info` entries, `true :: k` for response
salt entries) into its two component caches (reused in both `eval_relayReqAead` and
`eval_relayRespAead`). -/
private def splitTaggedCache (c : List (List Bool × List Bool)) :
    List (List Bool × List Bool) × List (List Bool × List Bool) :=
  (filterTaggedCache false c, filterTaggedCache true c)

private theorem lookup_filterTaggedCache (tag : Bool) (q : List Bool)
    (c : List (List Bool × List Bool)) :
    (filterTaggedCache tag c).lookup q = c.lookup (tag :: q) := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_ | ⟨b, k⟩, v⟩
    · simp only [filterTaggedCache, List.filterMap_cons, List.lookup]
      exact ih
    · by_cases hb : b == tag
      · simp only [filterTaggedCache, List.filterMap_cons, ↓reduceIte, List.lookup,
          List.cons_beq_cons, eq_of_beq hb, beq_self_eq_true, Bool.true_and]
        cases q == k
        · exact ih
        · rfl
      · have hne : (tag == b) = false :=
          beq_eq_false_iff_ne.mpr fun h => hb (beq_iff_eq.mpr h.symm)
        simp only [filterTaggedCache, List.filterMap_cons, hb, Bool.false_eq_true, ↓reduceIte,
          List.lookup, List.cons_beq_cons, hne, Bool.false_and]
        exact ih

private theorem map_taggedRespEncapStep {o : Unit × List Bool → PMF (List Bool)}
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (ctx : IdealPhase2Ctx) (resp : List Bool) (cache : List (List Bool × List Bool)) :
    (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle o)
      (ProbOracleComp.sample (taggedRespEncapStep aead sampleRN sampleRespKey sampleRespNonce
        ctx.encStar ctx.rnStar resp cache))).map (fun p => (p.1, splitTaggedCache p.2)) =
      ProbComp.eval (idealChallengeEncap aead sampleRN sampleRespKey sampleRespNonce true ctx resp
        (splitTaggedCache cache).1 (splitTaggedCache cache).2) := by
  simp only [taggedRespEncapStep, idealChallengeEncap, runWith_norm, ProbComp.eval_bind,
    PMF.map_bind]
  peel_binds rn'
  by_cases hcoll : rn' == ctx.rnStar
  · simp [hcoll]
  · simp only [hcoll, Bool.false_eq_true, ↓reduceIte, eval_cachedSamplerOracle, cachedDistOracle,
      Cslib.memoize, splitTaggedCache, lookup_filterTaggedCache, pmf_norm]
    cases cache.lookup (true :: (ctx.encStar ++ rn')) with
    | some w => simp [pmf_norm]
    | none => simp [filterTaggedCache, pmf_norm]

private theorem map_taggedInfoOpenStep {o : Unit × List Bool → PMF (List Bool)}
    (sampleReqKN : ProbComp (List Bool × List Bool)) (sampleExpSec : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (info ctReq aad : List Bool) (cache : List (List Bool × List Bool)) :
    (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle o) (do
      let (raw, cache') ← ProbOracleComp.sample (cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec)
        (false :: info) cache)
      let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
      return (encSilentOption encBits (aead.decrypt rkn.1 ctReq aad rkn.2), cache'))).map
        (fun p => (p.1, splitTaggedCache p.2)) =
    ProbComp.eval (do
      let (raw, ic') ← cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec)
        info (splitTaggedCache cache).1
      let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
      return (encSilentOption encBits (aead.decrypt rkn.1 ctReq aad rkn.2),
        (ic', (splitTaggedCache cache).2))) := by
  simp only [runWith_norm, ProbComp.eval_bind, ProbComp.eval_pure, eval_cachedSamplerOracle,
    cachedDistOracle, ↓reduceIte, Cslib.memoize, splitTaggedCache, lookup_filterTaggedCache,
    pmf_norm]
  cases cache.lookup (false :: info) <;> simp [filterTaggedCache, pmf_norm]

private theorem map_taggedInfoEncapStep {o : Unit × List Bool → PMF (List Bool)}
    (sampleReqKN : ProbComp (List Bool × List Bool)) (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (encStar info ctReq aad resp : List Bool)
    (cache : List (List Bool × List Bool)) :
    (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle o) (do
      let (raw, cache') ← ProbOracleComp.sample (cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec)
        (false :: info) cache)
      let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
      if (aead.decrypt rkn.1 ctReq aad rkn.2).isSome then do
        let ans ← ProbOracleComp.sample (encapRespSeal respKdf aead sampleRN both.2 encStar resp)
        return (ans, cache')
      else return ([], cache'))).map (fun p => (p.1, splitTaggedCache p.2)) =
    ProbComp.eval (do
      let (raw, ic') ← cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec)
        info (splitTaggedCache cache).1
      let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
      if (aead.decrypt rkn.1 ctReq aad rkn.2).isSome then do
        let ans ← encapRespSeal respKdf aead sampleRN both.2 encStar resp
        return (ans, (ic', (splitTaggedCache cache).2))
      else return ([], (ic', (splitTaggedCache cache).2))) := by
  simp only [runWith_norm, apply_ite (OracleComp.evalWith _), apply_ite ProbComp.eval,
    ProbComp.eval_bind, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
    splitTaggedCache, lookup_filterTaggedCache, pmf_norm]
  cases cache.lookup (false :: info) with
  | some w =>
    simp only [pmf_norm]
    split_ifs <;> simp [runWith_norm, pmf_norm]
  | none =>
    simp only [pmf_norm]
    peel_binds raw_c
    split_ifs <;> simp [runWith_norm, filterTaggedCache, pmf_norm]

private theorem map_taggedRespOpenStep {o : Unit × List Bool → PMF (List Bool)}
    (sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (encStar rn ctResp : List Bool) (cache : List (List Bool × List Bool)) :
    (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle o) (do
      let (raw, cache') ← ProbOracleComp.sample (cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (true :: (encStar ++ rn)) cache)
      let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      return (encSilentOption encBits (aead.decrypt kn.1 ctResp [] kn.2), cache'))).map
        (fun p => (p.1, splitTaggedCache p.2)) =
    ProbComp.eval (do
      let (raw, rc') ← cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (encStar ++ rn) (splitTaggedCache cache).2
      let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      return (encSilentOption encBits (aead.decrypt kn.1 ctResp [] kn.2),
        ((splitTaggedCache cache).1, rc'))) := by
  simp only [runWith_norm, ProbComp.eval_bind, ProbComp.eval_pure, eval_cachedSamplerOracle,
    cachedDistOracle, ↓reduceIte, Cslib.memoize, splitTaggedCache, lookup_filterTaggedCache,
    pmf_norm]
  cases cache.lookup (true :: (encStar ++ rn)) <;> simp [filterTaggedCache, pmf_norm]

private theorem hpkeBaseQuery_aad_ct_ne
    {enc info aad ct encStar infoStar aadStar ctStar : List Bool}
    (hq : ¬(({ enc := enc, info := info, aad := aad, ct := ct } : HPKEBaseQuery) ==
      ⟨encStar, infoStar, aadStar, ctStar⟩) = true)
    (henc : (enc == encStar) = true) (hi : (info == infoStar) = true) :
    ((aad, ct) == (aadStar, ctStar)) = false :=
  beq_eq_false_iff_ne.mpr fun hp =>
    hq (by simp [eq_of_beq henc, eq_of_beq hi, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2])

private theorem eval_relayReqAead
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (aeadIndCcaExperiment aead sampleReqKN validReq
        (ohttpRelayReqAeadRed E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
          sampleRespKey sampleRespNonce rnLen validResp pad A) bit) =
      ProbComp.eval (relayIdeal E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
        sampleRespKey sampleRespNonce rnLen validReq validResp true A bit false) := by
  simp only [aeadIndCcaExperiment, ohttpRelayReqAeadRed, relayAeadPhase2Guess, relayIdeal,
    decRelayAeadState.decode_enc, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
  pmf_swap with keys choice
  cases hvr : validReq choice.req₀ choice.req₁
  · simp [PMF.bind_const]
  cases hvs : validResp choice.resp₀ choice.resp₁
  · simp [PMF.bind_const]
  simp only [↓reduceIte, Bool.and_true, runWith_norm, pmf_norm]
  pmf_swap with encOut rkn rn respKey respNonce
  set ctReq := aead.encrypt rkn.1 (if bit then choice.req₁ else choice.req₀) choice.aad rkn.2
  set ctResp := aead.encrypt respKey choice.resp₀ [] respNonce
  let ctx : IdealPhase2Ctx :=
    ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, rn, ctResp, respKey, respNonce⟩
  rw [ProbOracleComp.eval_runState]
  simpa only [StateT.run, PMF.map, Function.comp_def, splitTaggedCache, filterTaggedCache,
    List.filterMap_nil, pmf_norm] using ProbOracleComp.runWith_map_fst_of_invariant _ _
    splitTaggedCache (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun req cache _ => by
      dsimp only [relayAeadPhase2Handler, relayIdealPhase2Handler, ctx]
      simp only [Bool.false_eq_true, ↓reduceIte]
      set q := decOHTTPPhase2Query.decode req.2
      by_cases hk0 : q.kind == 0
      · simp only [hk0, ↓reduceIte]
        split_ifs with hq0 henc0 hi0
        all_goals try solve
          | exact map_taggedInfoOpenStep sampleReqKN sampleExpSec aead q.info q.ctReq q.aad cache
          | simp [runWith_norm, pmf_norm]
        simp only [OracleComp.evalWith_map, runWith_norm,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
          hpkeBaseQuery_aad_ct_ne hq0 henc0 hi0, Bool.false_eq_true, ↓reduceIte,
          take_encSilentOption_of_le encBits (hPtLen rkn.1 q.ctReq q.aad rkn.2), pmf_norm]
      · by_cases hk1 : q.kind == 1
        · simp only [hk0, hk1, Bool.false_eq_true, ↓reduceIte]
          split_ifs with hq1 henc1 hi1 hdec
          · exact map_taggedRespEncapStep aead sampleRN sampleRespKey sampleRespNonce ctx q.resp
              cache
          · obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hdec
            simpa only [OracleComp.evalWith_bind, OracleComp.evalWith_map, runWith_norm,
              (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
              hpkeBaseQuery_aad_ct_ne hq1 henc1 hi1, Bool.false_eq_true, ↓reduceIte, hm,
              encSilentOption, encOption, Function.Embedding.coeFn_mk, Option.elim_some,
              List.take_succ_cons, List.take_zero, beq_self_eq_true, pmf_norm] using
              map_taggedRespEncapStep (o := fun _ => PMF.pure []) aead sampleRN sampleRespKey
                sampleRespNonce ctx q.resp cache
          · simp only [OracleComp.evalWith_bind, OracleComp.evalWith_map, runWith_norm,
              (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
              hpkeBaseQuery_aad_ct_ne hq1 henc1 hi1, Bool.false_eq_true, ↓reduceIte,
              Option.not_isSome_iff_eq_none.mp (by simpa using hdec), pmf_norm]
            simp [encSilentOption, encOption]
          · exact map_taggedInfoEncapStep sampleReqKN sampleExpSec respKdf aead sampleRN encOut.1
              q.info q.ctReq q.aad q.resp cache
          · simp [runWith_norm, pmf_norm]
        · by_cases hk2 : q.kind == 2
          · simp only [hk0, hk1, hk2, Bool.false_eq_true, ↓reduceIte]
            split_ifs
            all_goals solve
              | exact map_taggedRespOpenStep sampleRespKey sampleRespNonce aead encOut.1 q.rn
                  q.ctResp cache
              | simp [runWith_norm, pmf_norm]
          · simp [hk0, hk1, hk2, runWith_norm, pmf_norm]) _ [] trivial

private theorem eval_relayRespAead
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (aeadIndCcaExperiment aead (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        validResp
        (ohttpRelayRespAeadRed E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
          sampleRespKey sampleRespNonce rnLen validReq pad A) bit) =
      ProbComp.eval (relayIdeal E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
        sampleRespKey sampleRespNonce rnLen validReq validResp true A true bit) := by
  simp only [aeadIndCcaExperiment, ohttpRelayRespAeadRed, relayAeadPhase2Guess, relayIdeal,
    ohttpSampleRespKN, decRelayAeadState.decode_enc, ↓reduceIte, runWith_norm, pmf_norm]
  pmf_swap with keys choice
  cases hvr : validReq choice.req₀ choice.req₁
  · simp [PMF.bind_const]
  cases hvs : validResp choice.resp₀ choice.resp₁
  · simp [PMF.bind_const]
  simp only [↓reduceIte, Bool.and_true, runWith_norm, pmf_norm]
  pmf_swap with encOut rkn rn respKey respNonce
  set ctReq := aead.encrypt rkn.1 choice.req₁ choice.aad rkn.2
  set ctResp := aead.encrypt respKey (if bit then choice.resp₁ else choice.resp₀) [] respNonce
  let ctx : IdealPhase2Ctx :=
    ⟨keys.2, encOut.1, choice.info, choice.aad, ctReq, rkn.1, rkn.2, rn, ctResp, respKey, respNonce⟩
  rw [ProbOracleComp.eval_runState]
  simpa only [StateT.run, PMF.map, Function.comp_def, splitTaggedCache, filterTaggedCache,
    List.filterMap_nil, pmf_norm] using ProbOracleComp.runWith_map_fst_of_invariant _
    (fun req s => ProbComp.eval (relayIdealPhase2Handler E reqKs expKs sampleReqKN sampleExpSec
      respKdf aead sampleRN sampleRespKey sampleRespNonce rnLen true ctx req s))
    splitTaggedCache (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun req cache _ => by
      dsimp only [relayAeadPhase2Handler, relayIdealPhase2Handler, ctx]
      simp only [↓reduceIte]
      set q := decOHTTPPhase2Query.decode req.2
      by_cases hk0 : q.kind == 0
      · simp only [hk0, ↓reduceIte]
        split_ifs
        all_goals solve
          | exact map_taggedInfoOpenStep sampleReqKN sampleExpSec aead q.info q.ctReq q.aad cache
          | simp [runWith_norm, pmf_norm]
      · by_cases hk1 : q.kind == 1
        · simp only [hk0, hk1, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          all_goals solve
            | exact map_taggedRespEncapStep aead sampleRN sampleRespKey sampleRespNonce ctx q.resp
                cache
            | exact map_taggedInfoEncapStep sampleReqKN sampleExpSec respKdf aead sampleRN encOut.1
                q.info q.ctReq q.aad q.resp cache
            | simp [runWith_norm, pmf_norm]
        · by_cases hk2 : q.kind == 2
          · simp only [hk0, hk1, hk2, Bool.false_eq_true, ↓reduceIte]
            split_ifs with hq2 hrn2
            · simp [runWith_norm, pmf_norm]
            · have hne : ((([], q.ctResp) : List Bool × List Bool) == ([], ctResp)) = false :=
                beq_eq_false_iff_ne.mpr fun hp =>
                  hq2 (by simp [eq_of_beq hrn2, (Prod.mk.inj hp).2])
              simp only [OracleComp.evalWith_map, runWith_norm,
                (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hne, Bool.false_eq_true,
                ↓reduceIte,
                take_encSilentOption_of_le encBits (hPtLen respKey q.ctResp [] respNonce), pmf_norm]
            · exact map_taggedRespOpenStep sampleRespKey sampleRespNonce aead encOut.1 q.rn q.ctResp
                cache
          · simp [hk0, hk1, hk2, runWith_norm, pmf_norm])
    (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩) [] trivial

/-- **Intermediate seven-hop concrete active-response coupled OHTTP Relay-Obliviousness
reduction:** bounds the distinguishing advantage of any adaptive active Relay adversary `A` (with
Phase-1 Gateway `OpenBase` and Phase-2 Gateway `OpenBase`, Gateway response-encapsulation /
request-replay, and Client response-decapsulation oracles over raw RFC 9458 salts
`salt = enc ++ response_nonce`) against `ohttpRelayExperiment` at a fixed instance (step after
RFC 9458; not an asymptotic `Negligible` theorem) by:
1. `2 * Adv_KEM-CCA(ohttpRelayKemRed)`
2. `+ 2 * q₁ * γ` (Phase-1 challenge encapsulation guessing loss)
3. `+ 2 * Adv_KDF-PRF(ohttpRelayHpkeKdfRed)` (combined HPKE request key-schedule + exporter PRF)
4. `+ 2 * Adv_RespKDF-PRF(ohttpRelayRespKdfRed)` (domain-restricted fixed-length response HKDF PRF
   on `salt = enc ++ response_nonce` of length `encLen + rnLen`)
5. `+ 2 * q₂ * δ` (Phase-2 `sampleRN` collision-avoidance loss on Gateway replay/encapsulation)
6. `+ Adv_ReqAEAD-CCA(ohttpRelayReqAeadRed)` (request one-time AEAD `IND-CCA2`)
7. `+ Adv_RespAEAD-CCA(ohttpRelayRespAeadRed)` (response one-time AEAD `IND-CCA2`). -/
theorem ohttpRelay_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (sampleReqKN : ProbComp (List Bool × List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) {q₁ q₂ ssLen combCap respKnCap pad : ℕ} {γ δ : ℝ≥0}
    (hEncLen : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (E.encaps keys.1)).support, encOut.1.length = encLen)
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (hQ₂ : ∀ ch, (A.guess ch).IsQueryBounded q₂)
    (hRnGuess : ∀ r, Pr[(fun rn => decide (rn = r)) <$> sampleRN] ≤ (δ : ℝ))
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hCombCap : ∀ ss info,
      (encProd encBits encBits (ohttpCombinedKs reqKs expKs ss info)).length ≤ combCap)
    (hCombSupp : ∀ rkn ∈ (ProbComp.eval sampleReqKN).support,
      ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (encProd encBits encBits rkn, es)).length ≤ combCap)
    (hRespKnCap : ∀ es salt, salt.length = encLen + rnLen →
      (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad) :
    Experiment.advantage
        (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A false)
        (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment E sampleSS
            (ohttpRelayKemRed reqKs expKs respKdf aead sampleRN rnLen validReq validResp ssLen A)
            false)
          (kemIndCcaExperiment E sampleSS
            (ohttpRelayKemRed reqKs expKs respKdf aead sampleRN rnLen validReq validResp ssLen A)
            true) +
        2 * (q₁ : ℝ≥0) * γ +
        2 * Experiment.advantage
          (kdfPrfExperiment (ohttpCombinedKs reqKs expKs) sampleSS
            (ohttpSampleReqAndExp sampleReqKN sampleExpSec)
            (ohttpRelayHpkeKdfRed E reqKs expKs respKdf aead sampleRN rnLen validReq validResp
              combCap A) false)
          (kdfPrfExperiment (ohttpCombinedKs reqKs expKs) sampleSS
            (ohttpSampleReqAndExp sampleReqKN sampleExpSec)
            (ohttpRelayHpkeKdfRed E reqKs expKs respKdf aead sampleRN rnLen validReq validResp
              combCap A) true) +
        2 * Experiment.advantage
          (ohttpRespKdfPrfExperiment (fun salt => salt.length == encLen + rnLen) respKdf
            sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpRelayRespKdfRed E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen
              validReq validResp respKnCap A) false)
          (ohttpRespKdfPrfExperiment (fun salt => salt.length == encLen + rnLen) respKdf
            sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpRelayRespKdfRed E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen
              validReq validResp respKnCap A) true) +
        2 * (q₂ : ℝ≥0) * δ +
        Experiment.advantage
          (aeadIndCcaExperiment aead sampleReqKN validReq
            (ohttpRelayReqAeadRed E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
              sampleRespKey sampleRespNonce rnLen validResp pad A) false)
          (aeadIndCcaExperiment aead sampleReqKN validReq
            (ohttpRelayReqAeadRed E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
              sampleRespKey sampleRespNonce rnLen validResp pad A) true) +
        Experiment.advantage
          (aeadIndCcaExperiment aead (ohttpSampleRespKN sampleRespKey sampleRespNonce) validResp
            (ohttpRelayRespAeadRed E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
              sampleRespKey sampleRespNonce rnLen validReq pad A) false)
          (aeadIndCcaExperiment aead (ohttpSampleRespKN sampleRespKey sampleRespNonce) validResp
            (ohttpRelayRespAeadRed E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
              sampleRespKey sampleRespNonce rnLen validReq pad A) true) := by
  let gReal b := ProbComp.eval
    (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b)
  let gH1All b := ProbComp.eval
    (relayH1All E sampleSS reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b)
  let gH1 b := ProbComp.eval
    (relayH1 E sampleSS reqKs expKs respKdf aead sampleRN rnLen validReq validResp A b)
  let gH2 b := ProbComp.eval
    (relayH2 E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen validReq validResp
      A b)
  let gH3 b := ProbComp.eval (relayIdeal E reqKs expKs sampleReqKN sampleExpSec respKdf aead
    sampleRN sampleRespKey sampleRespNonce rnLen validReq validResp false A b b)
  let gH4 b₁ b₂ := ProbComp.eval (relayIdeal E reqKs expKs sampleReqKN sampleExpSec respKdf aead
    sampleRN sampleRespKey sampleRespNonce rnLen validReq validResp true A b₁ b₂)
  have hHop15 : Game.advantage (gH1All false) (gH1All true) ≤
      2 * (q₁ : ℝ≥0) * γ + Game.advantage (gH1 false) (gH1 true) := by
    refine le_trans ?_ (le_of_eq (by ring :
      (q₁ : ℝ≥0) * γ + Game.advantage (gH1 false) (gH1 true) + (q₁ : ℝ≥0) * γ = _))
    game_trans [gH1 false, gH1 true] using
      [advantage_relayH1All_relayH1_le E sampleSS reqKs expKs respKdf aead sampleRN rnLen
          validReq validResp A hQ₁ hEncGuess false, le_rfl,
        advantage_relayH1All_relayH1_le E sampleSS reqKs expKs respKdf aead sampleRN rnLen
          validReq validResp A hQ₁ hEncGuess true]
  have hHop45 : Game.advantage (gH3 false) (gH3 true) ≤
      2 * (q₂ : ℝ≥0) * δ + Game.advantage (gH4 false false) (gH4 true true) := by
    refine le_trans ?_ (le_of_eq (by ring :
      (q₂ : ℝ≥0) * δ + Game.advantage (gH4 false false) (gH4 true true) + (q₂ : ℝ≥0) * δ = _))
    game_trans [gH4 false false, gH4 true true] using
      [advantage_relayIdeal_coll_le E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
          sampleRespKey sampleRespNonce rnLen validReq validResp A hQ₂ hRnGuess false, le_rfl,
        advantage_relayIdeal_coll_le E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN
          sampleRespKey sampleRespNonce rnLen validReq validResp A hQ₂ hRnGuess true]
  simp only [Experiment.advantage,
    eval_relayKemRed E hCorr sampleSS reqKs expKs respKdf aead sampleRN rnLen validReq validResp
      hSSLen A false,
    eval_relayKemRed E hCorr sampleSS reqKs expKs respKdf aead sampleRN rnLen validReq validResp
      hSSLen A true,
    eval_relayHpkeKdf E sampleSS reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen
      validReq validResp hCombCap hCombSupp A false,
    eval_relayHpkeKdf E sampleSS reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN rnLen
      validReq validResp hCombCap hCombSupp A true,
    eval_relayRespKdf E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce validReq validResp hEncLen hRnLen hRespKnCap hRespKnSupp A false,
    eval_relayRespKdf E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce validReq validResp hEncLen hRnLen hRespKnCap hRespKnSupp A true,
    eval_relayReqAead E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce rnLen validReq validResp hPtLen A false,
    eval_relayReqAead E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce rnLen validReq validResp hPtLen A true,
    eval_relayRespAead E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce rnLen validReq validResp hPtLen A false,
    eval_relayRespAead E reqKs expKs sampleReqKN sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce rnLen validReq validResp hPtLen A true,
    Bool.false_eq_true, ↓reduceIte]
  simpa only [add_assoc] using (Game.advantage_le_two_mul_uniform_bool_xor gReal gH1All).trans
    (add_le_add le_rfl (hHop15.trans (add_le_add le_rfl
      ((Game.advantage_le_two_mul_uniform_bool_xor gH1 gH2).trans
        (add_le_add le_rfl ((Game.advantage_le_two_mul_uniform_bool_xor gH2 gH3).trans
          (add_le_add le_rfl (hHop45.trans (add_le_add le_rfl
            (Game.advantage_triangle (gH4 false false) (gH4 true false) (gH4 true true)))))))))))

/-! ### 3. Uniform `n`-indexed strict-PPT and strict oracle-PPT certificates -/

private theorem isPPTOn_relayPhase1
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : ℕ → OHTTPRelayAdv)
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk)) :
    IsPPTOn encKeyPairInput encOHTTPRelayChoice
      (fun p => ((A p.1).choose p.2.1).run fun req =>
        pure (hpkeBasePhase1Oracle (E p.1) (reqKs p.1) (aead p.1) p.2.2 req)) := by
  have hO1 := ohttpHpkePhase1Oracle_polyTime E reqKs aead hDecaps hReqKs hDec
  exact hChoose.on.isPPTOn_run (operationEncoding := encUnit)
    (prepare := fun p : ℕ × List Bool × List Bool => (p.1, p.2.1)) (by realize_ppt)
    (hO1.comp (g := fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
      ((p.1.1, p.1.2.2), p.2)) (by realize_ppt)).isPPTOn

private theorem isPPTOn_encapRespSeal
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool))
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRN : IsPPTOn encUnary encBits sampleRN) :
    IsPPTOn (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        encapRespSeal (respKdf p.1.1.1) (aead p.1.1.1) (sampleRN p.1.1.1)
          p.1.1.2 p.1.2 p.2) := by
  unfold encapRespSeal
  realize_ppt

private theorem isPPTOn_gatewayEncapOther
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hExpKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => expKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN) :
    IsPPTOn (encProd (encProd encUnary encBits) encOHTTPPhase2Query) encBits
      (fun p : (ℕ × List Bool) × OHTTPPhase2Query =>
        gatewayEncapOther (E p.1.1) (reqKs p.1.1) (expKs p.1.1) (respKdf p.1.1) (aead p.1.1)
          (sampleRN p.1.1) p.1.2 p.2) := by
  have hSeal := isPPTOn_encapRespSeal respKdf aead sampleRN hRespKdf hEnc hSampleRN
  unfold gatewayEncapOther
  realize_ppt

private theorem isPPTOn_encSampleRespKN
    {sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool)}
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce) :
    IsPPTOn encUnary encBits (fun n =>
      encProd encBits encBits <$> ohttpSampleRespKN (sampleRespKey n) (sampleRespNonce n)) := by
  unfold ohttpSampleRespKN
  realize_ppt

private theorem support_length_le_of_isPPTOn {f : ℕ → ProbComp (List Bool)} {c d : ℕ}
    (h : ∀ n y, y ∈ (ProbComp.eval (f n)).support →
      (encBits y).length ≤ c * ((encUnary n).length + 1) ^ d) (n : ℕ) :
    ∀ w ∈ (ProbComp.eval (f n)).support, w.length ≤ c * (n + 1) ^ d := fun w hw => by
  simpa [encBits_apply, encUnary_apply] using h n w hw

private theorem isPPTOn_taggedRespEncapStep
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce) :
    IsPPTOn
      (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits)
        (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun p : (((ℕ × List Bool) × List Bool) × List Bool) × List (List Bool × List Bool) =>
        taggedRespEncapStep (aead p.1.1.1.1) (sampleRN p.1.1.1.1) (sampleRespKey p.1.1.1.1)
          (sampleRespNonce p.1.1.1.1) p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  have hSampResp := isPPTOn_encSampleRespKN hSampleRespKey hSampleRespNonce
  unfold taggedRespEncapStep
  realize_ppt

private theorem isPPTOn_encSampleReqAndExp
    {sampleReqKN : ℕ → ProbComp (List Bool × List Bool)}
    {sampleExpSec : ℕ → ProbComp (List Bool)}
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hSampleExpSec : IsPPTOn encUnary encBits sampleExpSec) :
    IsPPTOn encUnary encBits (fun n =>
      encProd encBits encBits <$> ohttpSampleReqAndExp (sampleReqKN n) (sampleExpSec n)) := by
  have h1 : IsPPTOn encUnary (encProd encBits encBits) (fun n =>
      ohttpSampleReqAndExp (sampleReqKN n) (sampleExpSec n)) := by
    have hEncPair : ComputableInPolyTime (fun p : List Bool × List Bool =>
        encProd encBits encBits p) (encProd encBits encBits) encBits := by realize_ppt
    unfold ohttpSampleReqAndExp
    realize_ppt
  exact h1.map (by realize_ppt)

private theorem decOHTTPPhase2Query_info_le (w : List Bool) :
    (decOHTTPPhase2Query.decode w).info.length ≤ w.length :=
  (Cslib.Encoding.length_undelimit_le _).trans
    ((Cslib.Encoding.length_dropDelimited_le _).trans (Cslib.Encoding.length_dropDelimited_le _))

private theorem decOHTTPPhase2Query_rn_le (w : List Bool) :
    (decOHTTPPhase2Query.decode w).rn.length ≤ w.length :=
  (Cslib.Encoding.length_undelimit_le _).trans
    ((Cslib.Encoding.length_dropDelimited_le _).trans
      ((Cslib.Encoding.length_dropDelimited_le _).trans
        ((Cslib.Encoding.length_dropDelimited_le _).trans
          ((Cslib.Encoding.length_dropDelimited_le _).trans
            ((Cslib.Encoding.length_dropDelimited_le _).trans
              (Cslib.Encoding.length_dropDelimited_le _))))))

private theorem length_taggedInfo_le (w : List Bool) :
    (false :: (decOHTTPPhase2Query.decode w).info).length ≤ w.length + 1 :=
  Nat.succ_le_succ (decOHTTPPhase2Query_info_le w)

private theorem length_taggedSalt_le (e w : List Bool) :
    (true :: (e ++ (decOHTTPPhase2Query.decode w).rn)).length ≤ e.length + w.length + 1 := by
  rw [List.length_cons, List.length_append]
  exact Nat.succ_le_succ (Nat.add_le_add_left (decOHTTPPhase2Query_rn_le w) e.length)

private theorem cachedSampler_cons_le
    {samp : ProbComp (List Bool)} {cap kBound bound : ℕ}
    (hSupp : ∀ w ∈ (ProbComp.eval samp).support, w.length ≤ cap)
    {key : List Bool} {cache cache' : List (List Bool × List Bool)} {ans : List Bool}
    (hmem : (ans, cache') ∈
      (ProbComp.eval (cachedSamplerOracle (fun _ => true) samp key cache)).support)
    (hkey : key.length ≤ kBound) (hbound : 2 * kBound + 1 + cap ≤ bound) :
    cache' = cache ∨ ∃ e, cache' = e :: cache ∧ (encProd encBits encBits e).length ≤ bound := by
  rcases cachedSamplerOracle_cache_of_mem_support hmem with heq | ⟨_, hfresh, heq⟩
  · exact Or.inl heq
  · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
      hfresh, pmf_norm] at hmem
    supp_cases hmem with ⟨w, hw, hEq⟩
    have hwLe : w.length ≤ cap := hSupp w hw
    exact Or.inr ⟨(key, w), hEq.2, (by enc_len [hwLe] :
      (encProd encBits encBits (key, w)).length ≤ 2 * key.length + 1 + cap).trans (by omega)⟩

private theorem taggedInfoEncap_cons_le
    {sampleReqKN : ProbComp (List Bool × List Bool)} {sampleExpSec : ProbComp (List Bool)}
    {respKdf : List Bool → List Bool → List Bool × List Bool}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN : ProbComp (List Bool)} {cap kBound bound : ℕ}
    (hSupp : ∀ w ∈ (ProbComp.eval (encProd encBits encBits <$>
      ohttpSampleReqAndExp sampleReqKN sampleExpSec)).support, w.length ≤ cap)
    {encStar info ctReq aad resp : List Bool} {cache : List (List Bool × List Bool)}
    {result : List Bool × List (List Bool × List Bool)}
    (hres : result ∈ (do
      let (raw, cache') ← ProbOracleComp.sample (cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleReqAndExp sampleReqKN sampleExpSec)
        (false :: info) cache)
      let both := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      let rkn := (Decoder.pair Decoder.bits Decoder.bits).decode both.1
      if (aead.decrypt rkn.1 ctReq aad rkn.2).isSome then do
        let ans ← ProbOracleComp.sample (encapRespSeal respKdf aead sampleRN both.2 encStar resp)
        return (ans, cache')
      else return ([], cache') : FunctionOracleComp Unit _).support)
    (hkey : (false :: info).length ≤ kBound) (hbound : 2 * kBound + 1 + cap ≤ bound) :
    result.2 = cache ∨ ∃ e, result.2 = e :: cache ∧ (encProd encBits encBits e).length ≤ bound := by
  supp_cases hres with ⟨z, hz, hrest⟩
  have hr2 : result.2 = z.2 := by rcases hrest with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  rw [hr2]
  exact cachedSampler_cons_le hSupp ((ProbOracleComp.support_sample _).subset hz) hkey hbound

private theorem taggedRespEncapStep_cons_le
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)}
    {rnCap respCap bound : ℕ}
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length ≤ rnCap)
    (hRespLen : ∀ w ∈ (ProbComp.eval (encProd encBits encBits <$>
      ohttpSampleRespKN sampleRespKey sampleRespNonce)).support, w.length ≤ respCap)
    {encStar rnStar resp : List Bool} {cache : List (List Bool × List Bool)}
    {res : List Bool × List (List Bool × List Bool)}
    (hmem : res ∈ (ProbComp.eval (taggedRespEncapStep aead sampleRN sampleRespKey sampleRespNonce
      encStar rnStar resp cache)).support)
    (hbound : 2 * (encStar.length + rnCap + 1) + 1 + respCap ≤ bound) :
    res.2 = cache ∨ ∃ e, res.2 = e :: cache ∧ (encProd encBits encBits e).length ≤ bound := by
  dsimp only [taggedRespEncapStep] at hmem
  simp only [ProbComp.eval_bind] at hmem
  supp_cases hmem with ⟨rn', hrn', hrest⟩
  split_ifs at hrest
  · supp_cases hrest
    exact Or.inl rfl
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hrest
    supp_cases hrest with ⟨z, hz, rfl⟩
    exact cachedSampler_cons_le hRespLen hz (by
      have hr := hRnLen rn' hrn'
      simp only [List.length_cons, List.length_append]
      omega) hbound

private theorem isOraclePPTOn_relayPhase2_stateless {Ctx : Type} {encCtx : Ctx ↪ List Bool}
    {A : ℕ → OHTTPRelayAdv}
    {handler : ℕ → Ctx → Unit × List Bool → FunctionOracleComp Unit (List Bool)}
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2))
    (hHandler : IsOraclePPTOn (encStatelessHandlerCall (encProd encUnary encCtx) encUnit)
      encBits (fun p : (ℕ × Ctx) × (Unit × List Bool) => handler p.1.1 p.1.2 p.2)) :
    IsOraclePPTOn (encProd (encProd encUnary encCtx) encOHTTPRelayChallenge) encBool
      (fun p => OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (handler p.1.1 p.1.2))
        ((A p.1.1).guess p.2)) :=
  hGuess.interpret_preprocess_open (operationEncoding := encUnit)
    (prepare := fun p : (ℕ × Ctx) × OHTTPRelayChallenge => (p.1.1, p.2)) (by realize_ppt)
    (hHandler.preprocess
      (prepare := fun p : ((ℕ × Ctx) × OHTTPRelayChallenge) × (Unit × List Bool) => (p.1.1, p.2))
      (by
        dsimp only [encStatelessHandlerCall]
        realize_ppt))

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayKemRed`** over an `n : ℕ`-indexed
primitive, length/cap schedule, and adversary family. -/
theorem isOraclePPTOn_ohttpRelayKemRed
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (rnLen : ℕ → ℕ)
    (validReq validResp : ℕ → List Bool → List Bool → Bool) (ssLen : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hExpKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => expKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidReq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validReq p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hSsLen : ComputableInPolyTime ssLen encUnary encUnary)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk))
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd encUnary encKEMChallengeBits) encBool
      (fun p => ohttpRelayKemRed (reqKs p.1) (expKs p.1) (respKdf p.1) (aead p.1) (sampleRN p.1)
        (rnLen p.1) (validReq p.1) (validResp p.1) (ssLen p.1) (A p.1) p.2) := by
  have hSeal := isPPTOn_encapRespSeal respKdf aead sampleRN hRespKdf hEnc hSampleRN
  let encH1 := encProd (encProd encUnary encBits) encBits
  have hH1 : IsOraclePPTOn (encStatelessHandlerCall encH1 encUnit) encBits
      (fun p : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) =>
        relayKemRedPhase1Handler (reqKs p.1.1.1) (aead p.1.1.1) (ssLen p.1.1.1)
          p.1.1.2 p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall, encH1]
    unfold relayKemRedPhase1Handler
    realize_ppt
  have hPhase1 : IsOraclePPTOn (encProd encUnary encKEMChallengeBits) encOHTTPRelayChoice
      (fun p => OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (relayKemRedPhase1Handler (reqKs p.1) (aead p.1) (ssLen p.1) p.2.ct p.2.key))
        ((A p.1).choose p.2.pk)) :=
    hChoose.on.interpret_preprocess_open (input := encProd encUnary encKEMChallengeBits)
      (operationEncoding := encUnit) (prepare := fun p => (p.1, p.2.pk)) (by realize_ppt)
      (hH1.preprocess
        (prepare := fun p : (ℕ × KEM.Challenge (List Bool) (List Bool) (List Bool)) ×
            (Unit × List Bool) => (((p.1.1, p.1.2.ct), p.1.2.key), p.2))
        (by
          dsimp only [encStatelessHandlerCall, encH1]
          realize_ppt))
  let encH2 := encProd encUnary encKemPhase2Ctx
  have hH2 : IsOraclePPTOn (encStatelessHandlerCall encH2 encUnit) encBits
      (fun p : (ℕ × KemPhase2Ctx) × (Unit × List Bool) =>
        relayKemRedPhase2Handler (reqKs p.1.1) (expKs p.1.1) (respKdf p.1.1) (aead p.1.1)
          (sampleRN p.1.1) (rnLen p.1.1) (ssLen p.1.1) p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall, encH2]
    unfold relayKemRedPhase2Handler
    realize_ppt
  have hPhase2 := isOraclePPTOn_relayPhase2_stateless (encCtx := encKemPhase2Ctx)
    (handler := fun n ctx => relayKemRedPhase2Handler (reqKs n) (expKs n) (respKdf n) (aead n)
      (sampleRN n) (rnLen n) (ssLen n) ctx) hGuess hH2
  unfold ohttpRelayKemRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayHpkeKdfRed`** over an `n : ℕ`-indexed
primitive, length/cap schedule, and adversary family. -/
theorem isOraclePPT_ohttpRelayHpkeKdfRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (rnLen : ℕ → ℕ)
    (validReq validResp : ℕ → List Bool → List Bool → Bool) (combCap : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hExpKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => expKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidReq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validReq p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hCombCap : ComputableInPolyTime combCap encUnary encUnary)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk))
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpRelayHpkeKdfRed (E n) (reqKs n) (expKs n) (respKdf n) (aead n) (sampleRN n) (rnLen n)
        (validReq n) (validResp n) (combCap n) (A n)) := by
  have hPhase1 := isPPTOn_relayPhase1 E reqKs aead A hDecaps hReqKs hDec hChoose
  have hSeal := isPPTOn_encapRespSeal respKdf aead sampleRN hRespKdf hEnc hSampleRN
  have hOther := isPPTOn_gatewayEncapOther E reqKs expKs respKdf aead sampleRN
    hDecaps hReqKs hExpKs hRespKdf hEnc hDec hSampleRN
  let encH := encProd encUnary encHpkeKdfPhase2Ctx
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encH encUnit) encBits
      (fun p : (ℕ × HpkeKdfPhase2Ctx) × (Unit × List Bool) =>
        relayHpkeKdfPhase2Handler (E p.1.1) (reqKs p.1.1) (expKs p.1.1) (respKdf p.1.1)
          (aead p.1.1) (sampleRN p.1.1) (rnLen p.1.1) (combCap p.1.1) p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall, encH]
    unfold relayHpkeKdfPhase2Handler hpkeBaseOpenFn
    realize_ppt
  have hPhase2 := isOraclePPTOn_relayPhase2_stateless (encCtx := encHpkeKdfPhase2Ctx)
    (handler := fun n ctx => relayHpkeKdfPhase2Handler (E n) (reqKs n) (expKs n) (respKdf n)
      (aead n) (sampleRN n) (rnLen n) (combCap n) ctx) hGuess hHandler
  unfold ohttpRelayHpkeKdfRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayRespKdfRed`** over an `n : ℕ`-indexed
primitive, length/cap schedule, and adversary family. -/
theorem isOraclePPT_ohttpRelayRespKdfRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (sampleExpSec : ℕ → ProbComp (List Bool))
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (rnLen : ℕ → ℕ)
    (validReq validResp : ℕ → List Bool → List Bool → Bool) (respKnCap : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hExpKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => expKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hSampleExpSec : IsPPTOn encUnary encBits sampleExpSec)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidReq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validReq p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hRespKnCap : ComputableInPolyTime respKnCap encUnary encUnary)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk))
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpRelayRespKdfRed (E n) (reqKs n) (expKs n) (sampleReqKN n) (sampleExpSec n) (respKdf n)
        (aead n) (sampleRN n) (rnLen n) (validReq n) (validResp n) (respKnCap n) (A n)) := by
  have hPhase1 := isPPTOn_relayPhase1 E reqKs aead A hDecaps hReqKs hDec hChoose
  have hSeal := isPPTOn_encapRespSeal respKdf aead sampleRN hRespKdf hEnc hSampleRN
  have hOther := isPPTOn_gatewayEncapOther E reqKs expKs respKdf aead sampleRN
    hDecaps hReqKs hExpKs hRespKdf hEnc hDec hSampleRN
  have hSampComb := isPPTOn_encSampleReqAndExp hSampleReqKN hSampleExpSec
  obtain ⟨cC, dC, hCLen⟩ := hSampComb.length_le
  let encP := encProd (encProd encUnary encRespKdfPhase2Ctx) encOHTTPRelayChallenge
  let handler := fun (caller : (ℕ × RespKdfPhase2Ctx) × OHTTPRelayChallenge) req cache =>
    relayRespKdfPhase2Handler (E caller.1.1) (reqKs caller.1.1) (expKs caller.1.1)
      (sampleReqKN caller.1.1) (sampleExpSec caller.1.1) (respKdf caller.1.1) (aead caller.1.1)
      (sampleRN caller.1.1) (rnLen caller.1.1) (respKnCap caller.1.1) caller.1.2 req cache
  have hHandler : IsOraclePPTOn (encHandlerCall encP encUnit (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ => handler caller req cache) := by
    dsimp only [encHandlerCall, encP, handler]
    unfold relayRespKdfPhase2Handler respKdfChallengeEncap hpkeBaseOpenFn
    realize_ppt
  have hRun := hGuess.run_interpret_preprocess_open_of_cons_le
    (input := encP) (operationEncoding := encUnit) (entryEncoding := encProd encBits encBits)
    (handler := handler) (prepare := fun p => (p.1.1, p.2))
    (entryBound := fun p w => 2 * w.length + 1 + cC * (p.1.1 + 1) ^ dC)
    (by
      dsimp only [encP]
      realize_ppt) hHandler (.const []) (by growth_poly) (by
    intro caller req cache result hres
    have hSupp := support_length_le_of_isPPTOn hCLen caller.1.1
    dsimp only [handler, relayRespKdfPhase2Handler, respKdfChallengeEncap] at hres
    split_ifs at hres
    all_goals
      try
        supp_cases hres
        exact Or.inl rfl
    · supp_cases hres with ⟨z, hz, rfl⟩
      exact cachedSampler_cons_le hSupp ((ProbOracleComp.support_sample _).subset hz)
        (decOHTTPPhase2Query_info_le req.2) le_rfl
    · have hmem := (ProbOracleComp.support_sample _).subset hres
      simp only [ProbComp.eval_bind] at hmem
      supp_cases hmem with ⟨z, hz, hrest⟩
      split_ifs at hrest
      · supp_cases hrest with ⟨_, _, rfl⟩
        exact cachedSampler_cons_le hSupp hz (decOHTTPPhase2Query_info_le req.2) le_rfl
      · supp_cases hrest
        exact cachedSampler_cons_le hSupp hz (decOHTTPPhase2Query_info_le req.2) le_rfl)
  dsimp only [encP, handler] at hRun
  unfold ohttpRelayRespKdfRed
  realize_ppt

/-- **Uniform strict-PPT certificate for `ohttpRelayReqAeadRed.choose`** over an `n : ℕ`-indexed
primitive, length/padding schedule, and adversary family. -/
theorem isPPTOn_ohttpRelayReqAeadRed_choose
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (sampleExpSec : ℕ → ProbComp (List Bool))
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool)) (rnLen : ℕ → ℕ)
    (validResp : ℕ → List Bool → List Bool → Bool) (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayAdv)
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk)) :
    IsPPTOn encUnary encAEADChoice (fun n =>
      (ohttpRelayReqAeadRed (E n) (reqKs n) (expKs n) (sampleReqKN n) (sampleExpSec n) (respKdf n)
        (aead n) (sampleRN n) (sampleRespKey n) (sampleRespNonce n) (rnLen n) (validResp n) (pad n)
        (A n)).choose) := by
  have hPhase1 := isPPTOn_relayPhase1 E reqKs aead A hDecaps hReqKs hDec hChoose
  unfold ohttpRelayReqAeadRed
  dsimp only
  realize_ppt

private theorem isOraclePPTOn_relayAeadPhase2Guess (isResp : Bool)
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (sampleExpSec : ℕ → ProbComp (List Bool))
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool)) (rnLen pad : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hExpKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => expKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hSampleExpSec : IsPPTOn encUnary encBits sampleExpSec)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn Encryption.encGuessInput encBool
      (fun p => relayAeadPhase2Guess (E p.1) (reqKs p.1) (expKs p.1) (sampleReqKN p.1)
        (sampleExpSec p.1) (respKdf p.1) (aead p.1) (sampleRN p.1) (sampleRespKey p.1)
        (sampleRespNonce p.1) (rnLen p.1) (pad p.1) isResp (A p.1) p.2.1 p.2.2) := by
  have hSeal := isPPTOn_encapRespSeal respKdf aead sampleRN hRespKdf hEnc hSampleRN
  have hOther := isPPTOn_gatewayEncapOther E reqKs expKs respKdf aead sampleRN
    hDecaps hReqKs hExpKs hRespKdf hEnc hDec hSampleRN
  have hStep := isPPTOn_taggedRespEncapStep aead sampleRN sampleRespKey sampleRespNonce
    hEnc hSampleRN hSampleRespKey hSampleRespNonce
  have hSampComb := isPPTOn_encSampleReqAndExp hSampleReqKN hSampleExpSec
  have hSampResp := isPPTOn_encSampleRespKN hSampleRespKey hSampleRespNonce
  obtain ⟨cC, dC, hCLen⟩ := hSampComb.length_le
  obtain ⟨cR, dR, hRLen⟩ := hSampResp.length_le
  obtain ⟨cN, dN, hNLen⟩ := hSampleRN.length_le
  let encP := encProd (encProd encUnary encRelayAeadState) encBits
  let handler := fun (caller : (ℕ × RelayAeadState) × List Bool) req cache =>
    relayAeadPhase2Handler (E caller.1.1) (reqKs caller.1.1) (expKs caller.1.1)
      (sampleReqKN caller.1.1) (sampleExpSec caller.1.1) (respKdf caller.1.1) (aead caller.1.1)
      (sampleRN caller.1.1) (sampleRespKey caller.1.1) (sampleRespNonce caller.1.1)
      (rnLen caller.1.1) (pad caller.1.1) isResp caller.1.2 caller.2 req cache
  have hHandler : IsOraclePPTOn (encHandlerCall encP encUnit (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ => handler caller req cache) := by
    dsimp only [encHandlerCall, encP, handler]
    unfold relayAeadPhase2Handler hpkeBaseOpenFn
    realize_ppt
  have hRun := hGuess.run_interpret_preprocess_open_of_cons_le
    (input := encP) (operationEncoding := encUnit) (entryEncoding := encProd encBits encBits)
    (handler := handler)
    (prepare := fun p => (p.1.1, ⟨p.1.2.advState, p.1.2.encStar,
      if isResp then p.1.2.otherCt else p.2, p.1.2.rnStar,
      if isResp then p.2 else p.1.2.otherCt⟩))
    (entryBound := fun p w =>
      2 * (p.1.2.encStar.length + w.length + cN * (p.1.1 + 1) ^ dN + 1) + 1 +
        cC * (p.1.1 + 1) ^ dC + cR * (p.1.1 + 1) ^ dR)
    (by realize_ppt [encP]) hHandler (.const []) (by growth_poly) (by
    intro caller req cache result hres
    have hSuppC := support_length_le_of_isPPTOn hCLen caller.1.1
    have hSuppR := support_length_le_of_isPPTOn hRLen caller.1.1
    have hSuppN := support_length_le_of_isPPTOn hNLen caller.1.1
    dsimp only [handler, relayAeadPhase2Handler] at hres
    split_ifs at hres
    all_goals first
      | supp_cases hres
        exact Or.inl rfl
      | exact taggedRespEncapStep_cons_le hSuppN hSuppR
          ((ProbOracleComp.support_sample _).subset hres) (by omega)
      | exact taggedInfoEncap_cons_le hSuppC hres (length_taggedInfo_le req.2) (by omega)
      | supp_cases hres with ⟨z, hz, rfl⟩
        exact cachedSampler_cons_le hSuppC ((ProbOracleComp.support_sample _).subset hz)
          (length_taggedInfo_le req.2) (by omega)
      | supp_cases hres with ⟨z, hz, rfl⟩
        exact cachedSampler_cons_le hSuppR ((ProbOracleComp.support_sample _).subset hz)
          (length_taggedSalt_le caller.1.2.encStar req.2) (by omega)
      | supp_cases hres with ⟨_, _, hrest⟩
        rcases hrest with ⟨_, hrest⟩ | ⟨_, rfl⟩
        · exact taggedRespEncapStep_cons_le hSuppN hSuppR
            ((ProbOracleComp.support_sample _).subset hrest) (by omega)
        · exact Or.inl rfl)
  dsimp only [encP, handler, relayAeadPhase2Guess] at hRun ⊢
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayReqAeadRed.guess`** over an
`n : ℕ`-indexed primitive, length/padding schedule, and adversary family. -/
theorem isOraclePPTOn_ohttpRelayReqAeadRed_guess
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (sampleExpSec : ℕ → ProbComp (List Bool))
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool)) (rnLen : ℕ → ℕ)
    (validResp : ℕ → List Bool → List Bool → Bool) (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayAdv)
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hExpKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => expKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hSampleExpSec : IsPPTOn encUnary encBits sampleExpSec)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn Encryption.encGuessInput encBool
      (fun p => (ohttpRelayReqAeadRed (E p.1) (reqKs p.1) (expKs p.1) (sampleReqKN p.1)
        (sampleExpSec p.1) (respKdf p.1) (aead p.1) (sampleRN p.1) (sampleRespKey p.1)
        (sampleRespNonce p.1) (rnLen p.1) (validResp p.1) (pad p.1) (A p.1)).guess
        p.2.1 p.2.2) :=
  isOraclePPTOn_relayAeadPhase2Guess false E reqKs expKs sampleReqKN sampleExpSec respKdf aead
    sampleRN sampleRespKey sampleRespNonce rnLen pad A hDecaps hReqKs hExpKs hSampleReqKN
    hSampleExpSec hRespKdf hEnc hDec hSampleRN hSampleRespKey hSampleRespNonce hRnLen hPad hGuess

/-- **Uniform strict-PPT certificate for `ohttpRelayRespAeadRed.choose`** over an `n : ℕ`-indexed
primitive, length/padding schedule, and adversary family. -/
theorem isPPTOn_ohttpRelayRespAeadRed_choose
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (sampleExpSec : ℕ → ProbComp (List Bool))
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool)) (rnLen : ℕ → ℕ)
    (validReq : ℕ → List Bool → List Bool → Bool) (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayAdv)
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hValidReq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validReq p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk)) :
    IsPPTOn encUnary encAEADChoice (fun n =>
      (ohttpRelayRespAeadRed (E n) (reqKs n) (expKs n) (sampleReqKN n) (sampleExpSec n)
        (respKdf n) (aead n) (sampleRN n) (sampleRespKey n) (sampleRespNonce n) (rnLen n)
        (validReq n) (pad n) (A n)).choose) := by
  have hPhase1 := isPPTOn_relayPhase1 E reqKs aead A hDecaps hReqKs hDec hChoose
  unfold ohttpRelayRespAeadRed
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayRespAeadRed.guess`** over an
`n : ℕ`-indexed primitive, length/padding schedule, and adversary family. -/
theorem isOraclePPTOn_ohttpRelayRespAeadRed_guess
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (sampleReqKN : ℕ → ProbComp (List Bool × List Bool))
    (sampleExpSec : ℕ → ProbComp (List Bool))
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool)) (rnLen : ℕ → ℕ)
    (validReq : ℕ → List Bool → List Bool → Bool) (pad : ℕ → ℕ) (A : ℕ → OHTTPRelayAdv)
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hReqKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hExpKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => expKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hSampleReqKN : IsPPTOn encUnary (encProd encBits encBits) sampleReqKN)
    (hSampleExpSec : IsPPTOn encUnary encBits sampleExpSec)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn Encryption.encGuessInput encBool
      (fun p => (ohttpRelayRespAeadRed (E p.1) (reqKs p.1) (expKs p.1) (sampleReqKN p.1)
        (sampleExpSec p.1) (respKdf p.1) (aead p.1) (sampleRN p.1) (sampleRespKey p.1)
        (sampleRespNonce p.1) (rnLen p.1) (validReq p.1) (pad p.1) (A p.1)).guess p.2.1 p.2.2) :=
  isOraclePPTOn_relayAeadPhase2Guess true E reqKs expKs sampleReqKN sampleExpSec respKdf aead
    sampleRN sampleRespKey sampleRespNonce rnLen pad A hDecaps hReqKs hExpKs hSampleReqKN
    hSampleExpSec hRespKdf hEnc hDec hSampleRN hSampleRespKey hSampleRespNonce hRnLen hPad hGuess

end Cslib.Crypto.Protocols.OHTTP
