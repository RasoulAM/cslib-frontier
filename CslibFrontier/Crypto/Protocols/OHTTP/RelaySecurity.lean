/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
public import CslibFrontier.Crypto.Protocols.OHTTP.Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT

/-!
# OHTTP Relay-Obliviousness, Two-Client Unlinkability, and Target Anonymity

This module formalizes word- and byte-level games, reductions, and counterexamples for Oblivious
HTTP (M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 2, 4,
and 8; locator not verified), composing `CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity`,
`CslibFrontier.Crypto.Protocols.OHTTP.Spec`,
`CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA`, and `CslibFrontier.Tactic.GameHop`:

1. **Modular Single-Response Relay-Obliviousness (`ohttpRelayIndepRespExperiment`,
   `ohttpRelayIndepResp_adv_le`):**
   Models a single-response, replay-free, passive-response Relay adversary granted adaptive Gateway
   `OpenBase` request-decapsulation oracle access (excluding the challenge request) under an
   independent response key/nonce (`sampleRN` unconstrained). Reduces directly to
   `HPKE.hpkeBaseIndCca2Experiment` (via `ohttpRelayToHpkeBaseRed`) plus 1-query
   `NonceCipher.cpaExperiment` adapted through `adCPACodec` (via `ohttpRelayToRespCpaRed`), paired
   with uniform `n : ℕ`-indexed strict oracle-PPT certificates
   (`isOraclePPT_ohttpRelayToHpkeBaseRed_choose`, `isOraclePPTOn_ohttpRelayToHpkeBaseRed_guess`,
   `isOraclePPT_ohttpRelayToRespCpaRed`, where `isOraclePPT_ohttpRelayToRespCpaRed` directly
   discharges `NonceCipher.INDCPAAD`).
2. **Active-Response Coupled RFC 9458 Relay-Obliviousness (`OHTTPPhase2Query`,
   `ohttpRelayPhase2Oracle`, `ohttpRelayExperiment`):**
   Uses raw RFC 9458 response salt concatenation `salt = enc ++ response_nonce`
   (matching `OHTTP.Spec.responseSalt`) and grants adaptive Phase-1 Gateway `OpenBase` plus Phase-2
   Gateway `OpenBase` (excluding the challenge request), Gateway response-encapsulation /
   request-replay (`kind = 1`, drawing a fresh `rn' ← sampleRN` for both exact challenge replay and
   modified requests that decapsulate), and Client response-decapsulation (`kind = 2`, rejecting
   the challenge `(rn*, ctResp*)` and nonces with `rn.length ≠ rnLen`). The seven-hop concrete
   reduction lives in `CslibFrontier.Crypto.Protocols.OHTTP.RelayCoupled`.
3. **Two-Client Active-Response Relay Unlinkability (`OHTTPUnlinkPhase2Query`,
   `ohttpUnlinkPhase2Oracle`, `ohttpRelayUnlinkExperiment`, `ohttpRelayUnlink_adv_le`):**
   An active malicious Relay observing two clients' coupled sessions (with Phase-2 Gateway
   `OpenBase`, Gateway response-encapsulation / replay, and per-client response-decapsulation
   oracles over raw `enc ++ rn` salts) cannot distinguish `(id₀ ↦ (req₀, resp₀), id₁ ↦ (req₁,
   resp₁))` from the swapped assignment, proved via a 2-hybrid reduction (`game_trans`) to
   single-session `ohttpRelayExperiment` with uniform `n : ℕ`-indexed strict oracle-PPT
   certificates (`ohttpRelayUnlinkRed₀`, `ohttpRelayUnlinkRed₁`).
4. **Target Anonymity (Word-Level and `Spec.encapsulateRequest` Bridge) and Breakage
   Counterexamples:**
   An unbounded malicious Gateway/Target adaptively chooses its own shared key configuration
   `(pk, info, aad)` (word-level: `ohttpTargetAnonExperiment`, `ohttpTargetAnonSwapExperiment`) or
   `(hdr, pkR)` (byte-level over `OHTTP.Spec.encapsulateRequest`: `ohttpSpecTargetAnonExperiment`,
   `ohttpSpecTargetAnonSwapExperiment`) without honest key generation, retaining arbitrary private
   state/trapdoors. Under **key-configuration consistency** (both clients share the same advertised
   key configuration) and honest Relay identity stripping (plus uniform honest-Relay shuffling in
   the two-client swap games, an assumption beyond RFC 9458), the Target achieves exact
   information-theoretic advantage `0`. Conversely, leaking `clientId` into `info`
   (`ohttpTargetAnon_broken_of_leaked_clientId`), serving distinct per-client public keys
   `pk₀ ≠ pk₁` under identical `(info, aad, req)` and honest stripping
   (`ohttpTargetAnon_broken_of_distinct_pk`), or serving distinct `key_id` headers `hdr₀` vs `hdr₁`
   under `Spec.encapsulateRequest` with identical `pkR` and honest stripping
   (`ohttpSpecTargetAnon_broken_of_distinct_keyId`) each break anonymity with exact advantage `1`.

## Scope and model boundaries

1. **Concrete word-level Relay bounds (not yet asymptotic or bridged to `Spec`):**
   `ohttpRelayIndepResp_adv_le` and `ohttpRelayUnlink_adv_le` are fixed-instance concrete reduction
   bounds (`Experiment.advantage ... ≤ ...`) over word-level `KEM`, KDF, and `NonceCipher`
   abstractions (matching `CslibFrontier/Crypto/Protocols/HPKE/BaseSecurity.lean`), not directly
   bridged to byte-level `OHTTP.Spec.encapsulateRequest`/`encapsulateResponse`. All four explicit
   reductions carry seven uniform `n : ℕ`-indexed strict oracle-PPT phase certificates
   (`IsOraclePPT` / `IsOraclePPTOn` on unary `n`), avoiding `encUnit`-collapsed constant clocks.
2. **Modular vs. coupled Relay response model:**
   `ohttpRelayIndepRespExperiment` is explicitly **single-response, replay-free (leaving `sampleRN`
   unconstrained), and passive/CPA-only on responses** (no Gateway response-encapsulation oracle
   and no Client response-decapsulation oracle). `ohttpRelayExperiment` and
   `ohttpRelayUnlinkExperiment` add Phase-2 Gateway response-encapsulation / request-replay and
   Client response-decapsulation oracles over raw `enc ++ rn` salts, while keeping `(resp₀, resp₁)`
   chosen non-adaptively in Phase 1 before observing `(enc*, ctReq*)`.
3. **Target Anonymity assumptions and RFC 9458 boundary:**
   Both word-level (`ohttpTargetAnon_advantage_eq_zero`, `ohttpTargetAnonSwap_advantage_eq_zero`)
   and byte-level (`ohttpSpecTargetAnon_advantage_eq_zero`,
   `ohttpSpecTargetAnonSwap_advantage_eq_zero`) theorems require **RFC 9458
   key-configuration consistency** (both clients encrypt under the identical advertised `(pk, info,
   aad)` or `(hdr, pkR)`). The single-request theorems capture syntactic client-identity stripping
   by `honestRelayForward` when client encapsulation takes no client-identifying state (certified
   for `OHTTP.Spec.encapsulateRequest` by `ohttpSpecTargetAnon_advantage_eq_zero`). The two-client
   swap games additionally assume that the honest Relay buffers and uniformly shuffles concurrent
   requests (`coin ← ProbComp.uniform Bool`), which is an extra relay-mixing assumption NOT
   mandated by RFC 9458.
4. **Sibling modules:**
   Coupled seven-hop RFC 9458 Relay-Obliviousness reductions live in
   `CslibFrontier/Crypto/Protocols/OHTTP/RelayCoupled.lean`, Request-Response Binding lives in
   `CslibFrontier/Crypto/Protocols/OHTTP/BindingCore.lean` and `Binding.lean`, and single-stream
   AEAD-layer Chunked OHTTP security lives in `ChunkedCPA.lean` and `ChunkedSecurity.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayChoice`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayChallenge`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayAdv`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPPhase2Query`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayPhase2Oracle`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayIndepRespExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayExperiment`: Relay-Obliviousness records, active Phase-2
  oracle, and games.
* `Cslib.Crypto.Protocols.OHTTP.ohttpRelayToHpkeBaseRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayToRespCpaRed`: explicit HPKE Base IND-CCA and response
  AEAD CPA reductions for modular single-response `ohttpRelayIndepRespExperiment`.
* `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayUnlinkChoice`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayUnlinkChallenge`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPRelayUnlinkAdv`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPUnlinkPhase2Query`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpUnlinkPhase2Oracle`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayUnlinkExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayUnlinkRed₀`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRelayUnlinkRed₁`: two-client active-response Relay
  Unlinkability game and reductions.
* `Cslib.Crypto.Protocols.OHTTP.OHTTPTargetAnonChoice`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPTargetAnonAdv`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPTargetAnonSwapChoice`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPTargetAnonSwapAdv`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnonExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnonSwapExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPSpecTargetAnonChoice`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPSpecTargetAnonAdv`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPSpecTargetAnonSwapChoice`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPSpecTargetAnonSwapAdv`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSpecTargetAnonExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSpecTargetAnonSwapExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnonLeakedExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnonInconsistentKeyExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSpecTargetAnonInconsistentHeaderExperiment`: word-level and
  byte-level Target Anonymity games and breakage counterexample experiments.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.ohttpRelayIndepResp_adv_le`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayToHpkeBaseRed_choose`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayToHpkeBaseRed_guess`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayToRespCpaRed`: modular single-response
  Relay-Obliviousness concrete reduction and uniform `n`-indexed oracle-PPT certificates.
* `Cslib.Crypto.Protocols.OHTTP.ohttpRelayUnlink_adv_le`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayUnlinkRed₀_choose`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayUnlinkRed₀_guess`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRelayUnlinkRed₁_choose`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPTOn_ohttpRelayUnlinkRed₁_guess`: two-client
  active-response Relay Unlinkability concrete reduction and uniform `n`-indexed oracle-PPT
  certificates.
* `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnon_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnonSwap_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSpecTargetAnon_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSpecTargetAnonSwap_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnon_broken_of_leaked_clientId`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpTargetAnon_broken_of_distinct_pk`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSpecTargetAnon_broken_of_distinct_keyId`: word-level and
  `Spec.encapsulateRequest`-bridged Target Anonymity theorems and missing-stripping /
  key-inconsistency counterexamples.

## References

* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 2, 4.3-4.4,
  and 8 (locator not verified).
* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IRTF RFC 9180,
  February 2022, Section 6.1.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 5.5 and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.NonceCipher (adCPACodec encValidPairInput)
open scoped NNReal

/-! ### 1. Records, encodings, and Relay-Obliviousness games -/

/-- Phase-1 challenge choice of an OHTTP Relay-Obliviousness adversary (non-adaptive in
`(resp₀, resp₁)`). -/
structure OHTTPRelayChoice where
  /-- Left challenge request plaintext (`bit = false`). -/
  req₀ : List Bool
  /-- Right challenge request plaintext (`bit = true`). -/
  req₁ : List Bool
  /-- Left challenge response plaintext (`bit = false`). -/
  resp₀ : List Bool
  /-- Right challenge response plaintext (`bit = true`). -/
  resp₁ : List Bool
  /-- OHTTP header-bound HPKE `info`. -/
  info : List Bool
  /-- Request AEAD associated data (`[]` in RFC 9458). -/
  aad : List Bool
  /-- Adversary state forwarded from Phase 1 to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPRelayChoice`. -/
enc_structure encOHTTPRelayChoice : OHTTPRelayChoice where
  req₀ : encBits, req₁ : encBits, resp₀ : encBits, resp₁ : encBits,
  info : encBits, aad : encBits, state : encBits

/-- Phase-2 challenge transcript delivered to an OHTTP Relay-Obliviousness adversary. -/
structure OHTTPRelayChallenge where
  /-- Saved Phase-1 adversary state. -/
  state : List Bool
  /-- Encapsulated HPKE KEM ciphertext `enc*`. -/
  enc : List Bool
  /-- Encapsulated request AEAD ciphertext `ctReq*`. -/
  ctReq : List Bool
  /-- Gateway random `response_nonce*`. -/
  responseNonce : List Bool
  /-- Encapsulated response AEAD ciphertext `ctResp*`. -/
  ctResp : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPRelayChallenge`. -/
enc_structure encOHTTPRelayChallenge : OHTTPRelayChallenge where
  state : encBits, enc : encBits, ctReq : encBits, responseNonce : encBits, ctResp : encBits

/-- Two-stage adaptive malicious Relay adversary for OHTTP Relay-Obliviousness. In
`ohttpRelayIndepRespExperiment`, Phase 2 exposes only Gateway `OpenBase` (`HPKEBaseQuery`); in
`ohttpRelayExperiment`, Phase 2 exposes Gateway `OpenBase`, Gateway response-encapsulation /
request-replay, and Client response-decapsulation (`OHTTPPhase2Query`). -/
structure OHTTPRelayAdv where
  /-- Phase 1: given Gateway `pk` and `OpenBase` oracle, output `OHTTPRelayChoice`. -/
  choose : List Bool → FunctionOracleComp Unit OHTTPRelayChoice
  /-- Phase 2: given `OHTTPRelayChallenge` and the experiment's Phase-2 oracle, output a guess. -/
  guess : OHTTPRelayChallenge → FunctionOracleComp Unit Bool

/-- Phase-2 active oracle query for coupled OHTTP Relay-Obliviousness (`ohttpRelayExperiment`):
* `kind = 0`: Gateway `OpenBase` request-decapsulation query `⟨enc, info, aad, ctReq⟩` (excluding
  the challenge request);
* `kind = 1`: Gateway response-encapsulation / request-replay query on
  `(⟨enc, info, aad, ctReq⟩, resp)` (seals `resp` under a freshly sampled `rn' ← sampleRN` and raw
  RFC 9458 salt `enc ++ rn'` whenever the request equals the challenge or decapsulates cleanly);
* `kind = 2`: Client response-decapsulation query on `(rn, ctResp)` for the challenge session
  (rejecting `(rn*, ctResp*)` and any nonce with `rn.length ≠ rnLen`);
* any other `kind` returns `[]`. -/
structure OHTTPPhase2Query where
  /-- Operation selector (`0` = `OpenBase`, `1` = Gateway `EncapResp`/replay,
  `2` = Client `OpenResp`). -/
  kind : ℕ
  /-- HPKE KEM ciphertext `enc` (used when `kind = 0` or `kind = 1`). -/
  enc : List Bool
  /-- HPKE request `info` (used when `kind = 0` or `kind = 1`). -/
  info : List Bool
  /-- Request AEAD associated data `aad` (used when `kind = 0` or `kind = 1`). -/
  aad : List Bool
  /-- Request AEAD ciphertext `ctReq` (used when `kind = 0` or `kind = 1`). -/
  ctReq : List Bool
  /-- Response plaintext `resp` to seal (used when `kind = 1`). -/
  resp : List Bool
  /-- Candidate `response_nonce` (used when `kind = 2`). -/
  rn : List Bool
  /-- Candidate response ciphertext `ctResp` (used when `kind = 2`). -/
  ctResp : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `OHTTPPhase2Query`. -/
dec_structure encOHTTPPhase2Query decOHTTPPhase2Query : OHTTPPhase2Query where
  kind : Decoder.nat, enc : Decoder.bits, info : Decoder.bits, aad : Decoder.bits,
  ctReq : Decoder.bits, resp : Decoder.bits, rn : Decoder.bits, ctResp : Decoder.bits

/-- Modular single-response, replay-free, passive-response Relay-Obliviousness experiment with
independent response key/nonce: request uses real HPKE Base `(E, reqKs, aead)` with adaptive
Phase-1/Phase-2 `OpenBase` request-decapsulation oracles only, while the single response uses fresh
`respKey ← sampleRespKey`, `rn ← sampleRN` (unconstrained), `respNonce ← sampleRespNonce` with no
Gateway response-encapsulation oracle and no Client response-decapsulation oracle. -/
@[expose] noncomputable def ohttpRelayIndepRespExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn := reqKs encOut.2 choice.info
    let ctReq := aead.encrypt rkn.1 (if bit then choice.req₁ else choice.req₀) choice.aad rkn.2
    let rn ← sampleRN
    let respKey ← sampleRespKey
    let respNonce ← sampleRespNonce
    let ctResp := aead.encrypt respKey (if bit then choice.resp₁ else choice.resp₀) [] respNonce
    (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).run fun req =>
      pure (hpkeBasePhase2Oracle E reqKs aead keys.2 encOut.1 choice.info choice.aad ctReq req)
  else
    return false

/-- Active Phase-2 oracle for coupled RFC 9458 Relay-Obliviousness (`ohttpRelayExperiment`):
dispatches `OHTTPPhase2Query` across Gateway `OpenBase` (`kind = 0`, excluding the challenge
request), Gateway response encapsulation / request replay (`kind = 1`, drawing fresh
`rn' ← sampleRN` and deriving keys from raw `salt = enc ++ rn'`, accepting exact challenge replay
as well as any other request that decapsulates cleanly), and Client response decapsulation
(`kind = 2`, rejecting `(rnStar, ctRespStar)` and any nonce with `rn.length ≠ rnLen`). -/
@[expose] noncomputable def ohttpRelayPhase2Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (sk encStar infoStar aadStar ctReqStar expSecStar rnStar ctRespStar : List Bool)
    (req : Unit × List Bool) : ProbComp (List Bool) :=
  let q := decOHTTPPhase2Query.decode req.2
  let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
  if q.kind == 0 then
    pure (if bq == ⟨encStar, infoStar, aadStar, ctReqStar⟩ then []
      else encSilentOption encBits (hpkeBaseOpenFn E reqKs aead sk bq))
  else if q.kind == 1 then
    if bq == ⟨encStar, infoStar, aadStar, ctReqStar⟩ then do
      let rn' ← sampleRN
      let kn := respKdf expSecStar (encStar ++ rn')
      return encSilentOption encBits
        (some (encProd encBits encBits (rn', aead.encrypt kn.1 q.resp [] kn.2)))
    else
      match E.decaps sk q.enc with
      | none => pure []
      | some ss' =>
        let rkn := reqKs ss' q.info
        if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then do
          let rn' ← sampleRN
          let kn := respKdf (expKs ss' q.info) (q.enc ++ rn')
          return encSilentOption encBits
            (some (encProd encBits encBits (rn', aead.encrypt kn.1 q.resp [] kn.2)))
        else
          pure []
  else if q.kind == 2 then
    pure (if (q.rn, q.ctResp) == (rnStar, ctRespStar) || q.rn.length != rnLen then []
      else
        let kn := respKdf expSecStar (encStar ++ q.rn)
        encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2))
  else
    pure []

/-- **Active-response coupled RFC 9458 Relay-Obliviousness experiment:** request is sealed with HPKE
Base `(E, reqKs, aead)`, exporter secret `expSec := expKs ss* info`, response keys are derived via
raw RFC 9458 salt concatenation `respKdf expSec (enc* ++ rn*)`, and response is sealed
with `aead` under empty AAD. Phase 1 grants Gateway `OpenBase` decryption oracle access; Phase 2
grants `ohttpRelayPhase2Oracle` (Gateway `OpenBase`, Gateway response-encapsulation / request-replay
with fresh `rn' ← sampleRN`, and Client response-decapsulation with fixed nonce length `rnLen`). -/
@[expose] noncomputable def ohttpRelayExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn := reqKs encOut.2 choice.info
    let ctReq := aead.encrypt rkn.1 (if bit then choice.req₁ else choice.req₀) choice.aad rkn.2
    let expSec := expKs encOut.2 choice.info
    let rn ← sampleRN
    let respKN := respKdf expSec (encOut.1 ++ rn)
    let ctResp := aead.encrypt respKN.1 (if bit then choice.resp₁ else choice.resp₀) [] respKN.2
    (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).run
      (ohttpRelayPhase2Oracle E reqKs expKs respKdf aead sampleRN rnLen keys.2 encOut.1 choice.info
        choice.aad ctReq expSec rn ctResp)
  else
    return false

/-! ### 2. Modular single-response Relay-Obliviousness reduction (HPKE Base + Response CPA) -/

private structure RelayToHpkeState where
  resp₀ : List Bool
  resp₁ : List Bool
  advState : List Bool
  deriving DecidableEq

private dec_structure encRelayToHpkeState decRelayToHpkeState : RelayToHpkeState where
  resp₀ : Decoder.bits, resp₁ : Decoder.bits, advState : Decoder.bits

/-- Explicit reduction from modular single-response `ohttpRelayIndepRespExperiment` (request hop)
directly to `HPKE.hpkeBaseIndCca2Experiment`: forwards both Phase-1 and Phase-2 `OpenBase` queries
verbatim and encrypts `resp₀` locally under independent
`(sampleRN, sampleRespKey, sampleRespNonce)`. -/
noncomputable def ohttpRelayToHpkeBaseRed
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validResp : List Bool → List Bool → Bool) (A : OHTTPRelayAdv) : HPKEBaseCCAAdv where
  choose pk := do
    let choice ← A.choose pk
    return ⟨choice.req₀, choice.req₁, choice.info, choice.aad,
      encRelayToHpkeState ⟨choice.resp₀, choice.resp₁, choice.state⟩⟩
  guess state encStar ctReq := do
    let st := decRelayToHpkeState.decode state
    if validResp st.resp₀ st.resp₁ then
      let rn ← ProbOracleComp.sample sampleRN
      let respKey ← ProbOracleComp.sample sampleRespKey
      let respNonce ← ProbOracleComp.sample sampleRespNonce
      let ctResp := aead.encrypt respKey st.resp₀ [] respNonce
      A.guess ⟨st.advState, encStar, ctReq, rn, ctResp⟩
    else
      return false

/-- Explicit 1-query reduction from modular single-response `ohttpRelayIndepRespExperiment`
(response hop) directly to word-level `NonceCipher.cpaExperiment` via `adCPACodec`: generates
Gateway keys and HPKE Base request encryption locally, queries the response CPA oracle once on
`(resp₀, resp₁, [], respNonce)`, and simulates both phases of `OpenBase` locally. -/
noncomputable def ohttpRelayToRespCpaRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (ctPad : ℕ)
    (A : OHTTPRelayAdv) : FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample ((A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req))
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← ProbOracleComp.sample (E.encaps keys.1)
    let rkn := reqKs encOut.2 choice.info
    let ctReq := aead.encrypt rkn.1 choice.req₁ choice.aad rkn.2
    let rn ← ProbOracleComp.sample sampleRN
    let respNonce ← ProbOracleComp.sample sampleRespNonce
    let raw ← List.take (max choice.resp₀.length choice.resp₁.length + ctPad + 1) <$>
      ProbOracleComp.query ((), delimit choice.resp₀ ++ delimit choice.resp₁ ++ delimit [] ++
        respNonce)
    match (Decoder.option Decoder.bits).decode raw with
    | none => return false
    | some ctResp =>
      ProbOracleComp.sample ((A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).run fun req =>
        pure (hpkeBasePhase2Oracle E reqKs aead keys.2 encOut.1 choice.info choice.aad ctReq req))
  else
    return false

private noncomputable def relayIndepRespMid
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (A : OHTTPRelayAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let encOut ← E.encaps keys.1
    let rkn := reqKs encOut.2 choice.info
    let ctReq := aead.encrypt rkn.1 choice.req₁ choice.aad rkn.2
    let rn ← sampleRN
    let respKey ← sampleRespKey
    let respNonce ← sampleRespNonce
    let ctResp := aead.encrypt respKey choice.resp₀ [] respNonce
    (A.guess ⟨choice.state, encOut.1, ctReq, rn, ctResp⟩).run fun req =>
      pure (hpkeBasePhase2Oracle E reqKs aead keys.2 encOut.1 choice.info choice.aad ctReq req)
  else
    return false

private theorem eval_ohttpRelayToHpkeBaseRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (hpkeBaseIndCca2Experiment E reqKs aead validReq
        (ohttpRelayToHpkeBaseRed aead sampleRN sampleRespKey sampleRespNonce validResp A) bit) =
      ProbComp.eval (if bit then
          relayIndepRespMid E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq validResp A
        else
          ohttpRelayIndepRespExperiment E reqKs aead sampleRN sampleRespKey sampleRespNonce
            validReq validResp A false) := by
  cases bit <;>
    simp only [hpkeBaseIndCca2Experiment, ohttpRelayToHpkeBaseRed, relayIndepRespMid,
      ohttpRelayIndepRespExperiment, decRelayToHpkeState.decode_enc, Bool.false_eq_true,
      ↓reduceIte, runWith_norm, rhl_inline] <;>
    peel_binds keys choice <;>
    cases validReq choice.req₀ choice.req₁ <;> cases validResp choice.resp₀ choice.resp₁ <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
      runWith_norm, rhl_inline, PMF.bind_const]

private theorem eval_ohttpRelayToRespCpaRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (validRespNonce : List Bool → Bool)
    {ctPad : ℕ}
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtPad : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ m n,
      (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (A : OHTTPRelayAdv) (bit : Bool) :
    ProbComp.eval (aead.cpaExperiment sampleRespKey validResp validRespNonce
        (adCPACodec.adapt (ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespNonce
          validReq validResp ctPad A)) bit) =
      ProbComp.eval (if bit then
          ohttpRelayIndepRespExperiment E reqKs aead sampleRN sampleRespKey sampleRespNonce
            validReq validResp A true
        else
          relayIndepRespMid E reqKs aead sampleRN sampleRespKey sampleRespNonce
            validReq validResp A) := by
  rw [NonceCipher.eval_cpaExperiment]
  simp_rw [adCPACodec.runWith_adapt]
  cases bit <;>
    simp only [ohttpRelayToRespCpaRed, ohttpRelayIndepRespExperiment, relayIndepRespMid,
      Bool.false_eq_true, ↓reduceIte, runWith_norm, rhl_inline] <;>
    (peel_binds keys choice;
     cases hvr : validReq choice.req₀ choice.req₁ <;>
       cases hvs : validResp choice.resp₀ choice.resp₁ <;>
       simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
         runWith_norm, rhl_inline, PMF.map, PMF.bind_const];
     peel_binds respKey encOut rn respNonce;
     have hdecQ : adCPACodec.decodeQuery
         ((), delimit choice.resp₀ ++ delimit choice.resp₁ ++ delimit [] ++ respNonce) =
         some (⟨choice.resp₀, choice.resp₁⟩, [], respNonce) := by
       rw [adCPACodec.decodeQuery_eq_some_iff]
       rfl
     rw [adCPACodec.functionOracle_stateT_of_some _ hdecQ]
     have htake0 : List.take (max choice.resp₀.length choice.resp₁.length + ctPad + 1)
         (encSilentOption encBits (some (aead.encrypt respKey choice.resp₀ [] respNonce))) =
         encSilentOption encBits (some (aead.encrypt respKey choice.resp₀ [] respNonce)) :=
       take_encSilentOption_of_le encBits (fun _ h => by
         cases h
         exact (hCtPad respKey respKey_mem choice.resp₀ respNonce).trans
           (Nat.add_le_add_right (Nat.le_max_left _ _) _))
     have htake1 : List.take (max choice.resp₀.length choice.resp₁.length + ctPad + 1)
         (encSilentOption encBits (some (aead.encrypt respKey choice.resp₁ [] respNonce))) =
         encSilentOption encBits (some (aead.encrypt respKey choice.resp₁ [] respNonce)) :=
       take_encSilentOption_of_le encBits (fun _ h => by
         cases h
         exact (hCtPad respKey respKey_mem choice.resp₁ respNonce).trans
           (Nat.add_le_add_right (Nat.le_max_right _ _) _))
     simp only [NonceCipher.cpaOracle, hvs, hRNValid respNonce respNonce_mem, List.not_mem_nil,
       not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte, MessagePair.select,
       Bool.cond_false, Bool.cond_true, adCPACodec, rhl_inline, htake0, htake1,
       (Decoder.option Decoder.bits).decode_enc, runWith_norm, Bool.true_and])

/-- **Modular single-response OHTTP Relay-Obliviousness reduction (HPKE Base IND-CCA + Response
AEAD CPA):** in the single-response, replay-free, passive-response model with independent response
keys (`ohttpRelayIndepRespExperiment`), the Relay's distinguishing advantage is bounded by the
Base-mode HPKE `IND-CCA2` advantage of `ohttpRelayToHpkeBaseRed` plus the 1-query response AEAD
`IND-CPA-AD` advantage of `ohttpRelayToRespCpaRed`. -/
theorem ohttpRelayIndepResp_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool))
    (validReq validResp : List Bool → List Bool → Bool) (validRespNonce : List Bool → Bool)
    {ctPad : ℕ}
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtPad : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ m n,
      (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (A : OHTTPRelayAdv) :
    Experiment.advantage
        (ohttpRelayIndepRespExperiment E reqKs aead sampleRN sampleRespKey sampleRespNonce
          validReq validResp A false)
        (ohttpRelayIndepRespExperiment E reqKs aead sampleRN sampleRespKey sampleRespNonce
          validReq validResp A true) ≤
      Experiment.advantage
          (hpkeBaseIndCca2Experiment E reqKs aead validReq
            (ohttpRelayToHpkeBaseRed aead sampleRN sampleRespKey sampleRespNonce validResp A) false)
          (hpkeBaseIndCca2Experiment E reqKs aead validReq
            (ohttpRelayToHpkeBaseRed aead sampleRN sampleRespKey sampleRespNonce validResp A)
              true) +
        Experiment.advantage
          (aead.cpaExperiment sampleRespKey validResp validRespNonce
            (adCPACodec.adapt (ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespNonce
              validReq validResp ctPad A)) false)
          (aead.cpaExperiment sampleRespKey validResp validRespNonce
            (adCPACodec.adapt (ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespNonce
              validReq validResp ctPad A)) true) := by
  simp only [Experiment.advantage,
    eval_ohttpRelayToHpkeBaseRed E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq
      validResp A false,
    eval_ohttpRelayToHpkeBaseRed E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq
      validResp A true,
    eval_ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq
      validResp validRespNonce hRNValid hCtPad A false,
    eval_ohttpRelayToRespCpaRed E reqKs aead sampleRN sampleRespKey sampleRespNonce validReq
      validResp validRespNonce hRNValid hCtPad A true,
    Bool.false_eq_true, ↓reduceIte]
  exact Game.advantage_triangle _ _ _

/-! ### 3. Uniform `n`-indexed PPT efficiency certificates for modular Relay-Obliviousness -/

/-- Uniform polynomial-time computability of the HPKE Base Phase-1 decryption oracle
`hpkeBasePhase1Oracle` over a security-parameter-indexed family `(E, reqKs, aead)`. -/
theorem ohttpHpkePhase1Oracle_polyTime
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        hpkeBasePhase1Oracle (E p.1.1) (reqKs p.1.1) (aead p.1.1) p.1.2 p.2)
      (encProd (encProd encUnary encBits) (encProd encUnit encBits)) encBits := by
  have heq :
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        hpkeBasePhase1Oracle (E p.1.1) (reqKs p.1.1) (aead p.1.1) p.1.2 p.2) =
      (fun p =>
        let q := decHPKEBaseQuery.decode p.2.2
        encSilentOption encBits (match (E p.1.1).decaps p.1.2 q.enc with
          | none => none
          | some ss =>
            let kn := reqKs p.1.1 ss q.info
            (aead p.1.1).decrypt kn.1 q.ct q.aad kn.2)) := by
    funext ⟨⟨n, sk⟩, req⟩
    simp only [hpkeBasePhase1Oracle, hpkeBaseOpenFn]
    cases (E n).decaps sk (decHPKEBaseQuery.decode req.2).enc <;> rfl
  rw [heq]
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayToHpkeBaseRed.choose`** over an
`n : ℕ`-indexed primitive and adversary family. -/
theorem isOraclePPT_ohttpRelayToHpkeBaseRed_choose
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (validResp : ℕ → List Bool → List Bool → Bool) (A : ℕ → OHTTPRelayAdv)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk)) :
    IsOraclePPT encHPKEBaseChoice (fun n pk =>
      (ohttpRelayToHpkeBaseRed (aead n) (sampleRN n) (sampleRespKey n) (sampleRespNonce n)
        (validResp n) (A n)).choose pk) := by
  unfold ohttpRelayToHpkeBaseRed
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayToHpkeBaseRed.guess`** over an
`n : ℕ`-indexed primitive and adversary family. -/
theorem isOraclePPTOn_ohttpRelayToHpkeBaseRed_guess
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (validResp : ℕ → List Bool → List Bool → Bool) (A : ℕ → OHTTPRelayAdv)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd encUnary encTripleBits) encBool
      (fun p => (ohttpRelayToHpkeBaseRed (aead p.1) (sampleRN p.1) (sampleRespKey p.1)
        (sampleRespNonce p.1) (validResp p.1) (A p.1)).guess p.2.1 p.2.2.1 p.2.2.2) := by
  unfold ohttpRelayToHpkeBaseRed
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayToRespCpaRed`** over an `n : ℕ`-indexed
primitive, padding schedule, and adversary family. Composes directly with `NonceCipher.INDCPAAD`. -/
theorem isOraclePPT_ohttpRelayToRespCpaRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespNonce : ℕ → ProbComp (List Bool))
    (validReq validResp : ℕ → List Bool → List Bool → Bool) (ctPad : ℕ → ℕ)
    (A : ℕ → OHTTPRelayAdv)
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hDecaps : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (E p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => reqKs p.1 p.2.1 p.2.2)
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
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hValidReq : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validReq p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hValidResp : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validResp p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hCtPad : ComputableInPolyTime ctPad encUnary encUnary)
    (hChoose : IsOraclePPT encOHTTPRelayChoice (fun n pk => (A n).choose pk))
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpRelayToRespCpaRed (E n) (reqKs n) (aead n) (sampleRN n) (sampleRespNonce n)
        (validReq n) (validResp n) (ctPad n) (A n)) := by
  have hO1 := ohttpHpkePhase1Oracle_polyTime E reqKs aead hDecaps hKs hDec
  have hPhase1 : IsPPTOn encKeyPairInput encOHTTPRelayChoice
      (fun p => ((A p.1).choose p.2.1).run fun req =>
        pure (hpkeBasePhase1Oracle (E p.1) (reqKs p.1) (aead p.1) p.2.2 req)) :=
    hChoose.on.isPPTOn_run (operationEncoding := encUnit)
      (prepare := fun p : ℕ × List Bool × List Bool => (p.1, p.2.1)) (by realize_ppt)
      (hO1.comp (g := fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        ((p.1.1, p.1.2.2), p.2)) (by realize_ppt)).isPPTOn
  have hO2 : ComputableInPolyTime
      (fun p : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
          (Unit × List Bool) =>
        hpkeBasePhase2Oracle (E p.1.1.1.1.1.1) (reqKs p.1.1.1.1.1.1) (aead p.1.1.1.1.1.1)
          p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd
        (encProd (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits)
          encBits)
        (encProd encUnit encBits)) encBits := by
    have heq :
        (fun p : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
            (Unit × List Bool) =>
          hpkeBasePhase2Oracle (E p.1.1.1.1.1.1) (reqKs p.1.1.1.1.1.1) (aead p.1.1.1.1.1.1)
            p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) =
        (fun p =>
          let q := decHPKEBaseQuery.decode p.2.2
          if q == ⟨p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2⟩ then []
          else hpkeBasePhase1Oracle (E p.1.1.1.1.1.1) (reqKs p.1.1.1.1.1.1) (aead p.1.1.1.1.1.1)
            p.1.1.1.1.1.2 p.2) := rfl
    rw [heq]
    realize_ppt
  have hPhase2 : IsPPTOn
      (encProd (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits)
        encOHTTPRelayChallenge)
      encBool
      (fun p => ((A p.1.1.1.1.1).guess p.2).run fun req =>
        pure (hpkeBasePhase2Oracle (E p.1.1.1.1.1) (reqKs p.1.1.1.1.1) (aead p.1.1.1.1.1)
          p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2.ctReq req)) :=
    hGuess.isPPTOn_run
      (input := encProd
        (encProd (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits)
        encOHTTPRelayChallenge)
      (operationEncoding := encUnit)
      (prepare := fun p : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) ×
          OHTTPRelayChallenge => (p.1.1.1.1.1, p.2))
      (by realize_ppt)
      (hO2.comp (g := fun p : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) ×
          OHTTPRelayChallenge) × (Unit × List Bool) =>
        ((((((p.1.1.1.1.1.1, p.1.1.1.1.1.2), p.1.1.1.1.2), p.1.1.1.2), p.1.1.2), p.1.2.ctReq),
          p.2)) (by realize_ppt)).isPPTOn
  unfold ohttpRelayToRespCpaRed
  realize_ppt

/-! ### 4. Two-Client Active-Response Relay Unlinkability -/

/-- Phase-1 challenge choice of a two-client OHTTP Relay Unlinkability adversary. -/
structure OHTTPRelayUnlinkChoice where
  /-- Client-0 (in world `false`) / Client-1 (in world `true`) request. -/
  req₀ : List Bool
  /-- Client-1 (in world `false`) / Client-0 (in world `true`) request. -/
  req₁ : List Bool
  /-- Response paired with `req₀`. -/
  resp₀ : List Bool
  /-- Response paired with `req₁`. -/
  resp₁ : List Bool
  /-- Common OHTTP request `info`. -/
  info : List Bool
  /-- Common request AAD (`[]` in RFC 9458). -/
  aad : List Bool
  /-- Saved Phase-1 adversary state. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPRelayUnlinkChoice`. -/
enc_structure encOHTTPRelayUnlinkChoice : OHTTPRelayUnlinkChoice where
  req₀ : encBits, req₁ : encBits, resp₀ : encBits, resp₁ : encBits,
  info : encBits, aad : encBits, state : encBits

/-- Phase-2 transcript of two concurrent OHTTP client sessions observed by the Relay. -/
structure OHTTPRelayUnlinkChallenge where
  /-- Saved adversary state. -/
  state : List Bool
  /-- Client 0 encapsulated session `(enc₀, ctReq₀, rn₀, ctResp₀)`. -/
  session₀ : OHTTPRelayChallenge
  /-- Client 1 encapsulated session `(enc₁, ctReq₁, rn₁, ctResp₁)`. -/
  session₁ : OHTTPRelayChallenge
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPRelayUnlinkChallenge`. -/
enc_structure encOHTTPRelayUnlinkChallenge : OHTTPRelayUnlinkChallenge where
  state : encBits, session₀ : encOHTTPRelayChallenge, session₁ : encOHTTPRelayChallenge

/-- Two-stage adaptive active-response Relay Unlinkability adversary observing two clients'
sessions. -/
structure OHTTPRelayUnlinkAdv where
  /-- Phase 1: given Gateway `pk` and `OpenBase` oracle, output `OHTTPRelayUnlinkChoice`. -/
  choose : List Bool → FunctionOracleComp Unit OHTTPRelayUnlinkChoice
  /-- Phase 2: given both sessions and `ohttpUnlinkPhase2Oracle`, output a guess. -/
  guess : OHTTPRelayUnlinkChallenge → FunctionOracleComp Unit Bool

/-- Phase-2 active oracle query for two-client Relay Unlinkability (`ohttpRelayUnlinkExperiment`):
extends `OHTTPPhase2Query` with `slot : Bool` (`false` = Client 0, `true` = Client 1) for Client
response-decapsulation queries (`kind = 2`). -/
structure OHTTPUnlinkPhase2Query where
  /-- Operation selector (`0` = `OpenBase`, `1` = Gateway `EncapResp`/replay,
  `2` = Client `OpenResp`). -/
  kind : ℕ
  /-- Client selector (`false` = Client 0, `true` = Client 1) for `kind = 2`. -/
  slot : Bool
  /-- HPKE KEM ciphertext `enc` (used when `kind = 0` or `kind = 1`). -/
  enc : List Bool
  /-- HPKE request `info` (used when `kind = 0` or `kind = 1`). -/
  info : List Bool
  /-- Request AEAD associated data `aad` (used when `kind = 0` or `kind = 1`). -/
  aad : List Bool
  /-- Request AEAD ciphertext `ctReq` (used when `kind = 0` or `kind = 1`). -/
  ctReq : List Bool
  /-- Response plaintext `resp` to seal (used when `kind = 1`). -/
  resp : List Bool
  /-- Candidate `response_nonce` (used when `kind = 2`). -/
  rn : List Bool
  /-- Candidate response ciphertext `ctResp` (used when `kind = 2`). -/
  ctResp : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `OHTTPUnlinkPhase2Query`. -/
dec_structure encOHTTPUnlinkPhase2Query decOHTTPUnlinkPhase2Query : OHTTPUnlinkPhase2Query where
  kind : Decoder.nat, slot : Decoder.bool, enc : Decoder.bits, info : Decoder.bits,
  aad : Decoder.bits, ctReq : Decoder.bits, resp : Decoder.bits, rn : Decoder.bits,
  ctResp : Decoder.bits

/-- Active Phase-2 oracle for two-client Relay Unlinkability: supports Gateway `OpenBase` excluding
both challenge requests (`kind = 0`), Gateway response encapsulation / replay accepting either
challenge request or any other valid request (`kind = 1`), and per-client response decapsulation
(`kind = 2`, selected by `slot`) over raw `enc ++ rn` salts with nonce length `rnLen`. -/
@[expose] noncomputable def ohttpUnlinkPhase2Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ) (sk : List Bool)
    (q₀ q₁ : HPKEBaseQuery) (expSec₀ rn₀ ctResp₀ expSec₁ rn₁ ctResp₁ : List Bool)
    (req : Unit × List Bool) : ProbComp (List Bool) :=
  let q := decOHTTPUnlinkPhase2Query.decode req.2
  let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
  if q.kind == 0 then
    pure (if bq == q₀ || bq == q₁ then []
      else encSilentOption encBits (hpkeBaseOpenFn E reqKs aead sk bq))
  else if q.kind == 1 then
    if bq == q₀ then do
      let rn' ← sampleRN
      let kn := respKdf expSec₀ (q₀.enc ++ rn')
      return encSilentOption encBits
        (some (encProd encBits encBits (rn', aead.encrypt kn.1 q.resp [] kn.2)))
    else if bq == q₁ then do
      let rn' ← sampleRN
      let kn := respKdf expSec₁ (q₁.enc ++ rn')
      return encSilentOption encBits
        (some (encProd encBits encBits (rn', aead.encrypt kn.1 q.resp [] kn.2)))
    else
      match E.decaps sk q.enc with
      | none => pure []
      | some ss' =>
        let rkn := reqKs ss' q.info
        if (aead.decrypt rkn.1 q.ctReq q.aad rkn.2).isSome then do
          let rn' ← sampleRN
          let kn := respKdf (expKs ss' q.info) (q.enc ++ rn')
          return encSilentOption encBits
            (some (encProd encBits encBits (rn', aead.encrypt kn.1 q.resp [] kn.2)))
        else
          pure []
  else if q.kind == 2 then
    let encS := if q.slot then q₁.enc else q₀.enc
    let expS := if q.slot then expSec₁ else expSec₀
    let rnS := if q.slot then rn₁ else rn₀
    let ctS := if q.slot then ctResp₁ else ctResp₀
    pure (if (q.rn, q.ctResp) == (rnS, ctS) || q.rn.length != rnLen then []
      else
        let kn := respKdf expS (encS ++ q.rn)
        encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2))
  else
    pure []

/-- **Two-Client Active-Response OHTTP Relay Unlinkability experiment:** in world `false`, Client 0
sends `(req₀, resp₀)` and Client 1 sends `(req₁, resp₁)`; in world `true`, their sessions are
swapped so Client 0 sends `(req₁, resp₁)` and Client 1 sends `(req₀, resp₀)`, using raw RFC 9458
response salts `enc ++ rn`. Phase 1 grants Gateway `OpenBase`; Phase 2 grants
`ohttpUnlinkPhase2Oracle` (Gateway `OpenBase` excluding both challenge requests, Gateway
response-encapsulation / replay, and per-client response-decapsulation). -/
@[expose] noncomputable def ohttpRelayUnlinkExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool)
    (A : OHTTPRelayUnlinkAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let enc₀ ← E.encaps keys.1
    let rkn₀ := reqKs enc₀.2 choice.info
    let ctReq₀ := aead.encrypt rkn₀.1 (if bit then choice.req₁ else choice.req₀) choice.aad rkn₀.2
    let expSec₀ := expKs enc₀.2 choice.info
    let rn₀ ← sampleRN
    let respKN₀ := respKdf expSec₀ (enc₀.1 ++ rn₀)
    let ctResp₀ := aead.encrypt respKN₀.1 (if bit then choice.resp₁ else choice.resp₀) [] respKN₀.2
    let enc₁ ← E.encaps keys.1
    let rkn₁ := reqKs enc₁.2 choice.info
    let ctReq₁ := aead.encrypt rkn₁.1 (if bit then choice.req₀ else choice.req₁) choice.aad rkn₁.2
    let expSec₁ := expKs enc₁.2 choice.info
    let rn₁ ← sampleRN
    let respKN₁ := respKdf expSec₁ (enc₁.1 ++ rn₁)
    let ctResp₁ := aead.encrypt respKN₁.1 (if bit then choice.resp₀ else choice.resp₁) [] respKN₁.2
    (A.guess ⟨choice.state, ⟨[], enc₀.1, ctReq₀, rn₀, ctResp₀⟩,
        ⟨[], enc₁.1, ctReq₁, rn₁, ctResp₁⟩⟩).run
      (ohttpUnlinkPhase2Oracle E reqKs expKs respKdf aead sampleRN rnLen keys.2
        ⟨enc₀.1, choice.info, choice.aad, ctReq₀⟩ ⟨enc₁.1, choice.info, choice.aad, ctReq₁⟩
        expSec₀ rn₀ ctResp₀ expSec₁ rn₁ ctResp₁)
  else
    return false

private structure UnlinkRedState where
  pk : List Bool
  req₁ : List Bool
  resp₁ : List Bool
  info : List Bool
  aad : List Bool
  advState : List Bool
  deriving DecidableEq

private dec_structure encUnlinkRedState decUnlinkRedState : UnlinkRedState where
  pk : Decoder.bits, req₁ : Decoder.bits, resp₁ : Decoder.bits,
  info : Decoder.bits, aad : Decoder.bits, advState : Decoder.bits

private structure UnlinkLocalSession where
  localSlot : Bool
  forbid : HPKEBaseQuery
  expSec : List Bool
  rn : List Bool
  ctResp : List Bool
  deriving DecidableEq

private enc_structure encUnlinkLocalSession : UnlinkLocalSession where
  localSlot : encBool, forbid : encHPKEBaseQuery, expSec : encBits, rn : encBits, ctResp : encBits

private noncomputable def unlinkFilterHandler
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen pad ctPad : ℕ)
    (loc : UnlinkLocalSession) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decOHTTPUnlinkPhase2Query.decode req.2
  let bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
  let fwd : OHTTPPhase2Query := ⟨q.kind, q.enc, q.info, q.aad, q.ctReq, q.resp, q.rn, q.ctResp⟩
  if q.kind == 0 then
    if bq == loc.forbid then pure []
    else List.take (q.ctReq.length + pad + 1) <$> ProbOracleComp.query ((), encOHTTPPhase2Query fwd)
  else if q.kind == 1 then
    if bq == loc.forbid then do
      let rn' ← ProbOracleComp.sample sampleRN
      let kn := respKdf loc.expSec (loc.forbid.enc ++ rn')
      return encSilentOption encBits
        (some (encProd encBits encBits (rn', aead.encrypt kn.1 q.resp [] kn.2)))
    else
      List.take (2 * rnLen + q.resp.length + ctPad + 2) <$>
        ProbOracleComp.query ((), encOHTTPPhase2Query fwd)
  else if q.kind == 2 then
    if q.slot == loc.localSlot then
      pure (if (q.rn, q.ctResp) == (loc.rn, loc.ctResp) || q.rn.length != rnLen then []
        else
          let kn := respKdf loc.expSec (loc.forbid.enc ++ q.rn)
          encSilentOption encBits (aead.decrypt kn.1 q.ctResp [] kn.2))
    else
      List.take (q.ctResp.length + pad + 1) <$> ProbOracleComp.query ((), encOHTTPPhase2Query fwd)
  else
    pure []

/-- Explicit reduction for Hop 1 of Two-Client Relay Unlinkability (switching Client 0 from
`(req₀, resp₀)` to `(req₁, resp₁)` while simulating Client 1 with `(req₁, resp₁)` locally). -/
noncomputable def ohttpRelayUnlinkRed₀
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen pad ctPad : ℕ)
    (A : OHTTPRelayUnlinkAdv) : OHTTPRelayAdv where
  choose pk := do
    let choice ← A.choose pk
    return ⟨choice.req₀, choice.req₁, choice.resp₀, choice.resp₁, choice.info, choice.aad,
      encUnlinkRedState ⟨pk, choice.req₁, choice.resp₁, choice.info, choice.aad, choice.state⟩⟩
  guess ch := do
    let st := decUnlinkRedState.decode ch.state
    let enc₁ ← ProbOracleComp.sample (E.encaps st.pk)
    let rkn₁ := reqKs enc₁.2 st.info
    let ctReq₁ := aead.encrypt rkn₁.1 st.req₁ st.aad rkn₁.2
    let expSec₁ := expKs enc₁.2 st.info
    let rn₁ ← ProbOracleComp.sample sampleRN
    let respKN₁ := respKdf expSec₁ (enc₁.1 ++ rn₁)
    let ctResp₁ := aead.encrypt respKN₁.1 st.resp₁ [] respKN₁.2
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (unlinkFilterHandler respKdf aead sampleRN rnLen pad ctPad
          ⟨true, ⟨enc₁.1, st.info, st.aad, ctReq₁⟩, expSec₁, rn₁, ctResp₁⟩))
      (A.guess ⟨st.advState, ⟨[], ch.enc, ch.ctReq, ch.responseNonce, ch.ctResp⟩,
        ⟨[], enc₁.1, ctReq₁, rn₁, ctResp₁⟩⟩)

/-- Explicit reduction for Hop 2 of Two-Client Relay Unlinkability (switching Client 1 from
`(req₀, resp₀)` to `(req₁, resp₁)` while simulating Client 0 with `(req₁, resp₁)` locally). -/
noncomputable def ohttpRelayUnlinkRed₁
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen pad ctPad : ℕ)
    (A : OHTTPRelayUnlinkAdv) : OHTTPRelayAdv where
  choose pk := do
    let choice ← A.choose pk
    return ⟨choice.req₀, choice.req₁, choice.resp₀, choice.resp₁, choice.info, choice.aad,
      encUnlinkRedState ⟨pk, choice.req₁, choice.resp₁, choice.info, choice.aad, choice.state⟩⟩
  guess ch := do
    let st := decUnlinkRedState.decode ch.state
    let enc₀ ← ProbOracleComp.sample (E.encaps st.pk)
    let rkn₀ := reqKs enc₀.2 st.info
    let ctReq₀ := aead.encrypt rkn₀.1 st.req₁ st.aad rkn₀.2
    let expSec₀ := expKs enc₀.2 st.info
    let rn₀ ← ProbOracleComp.sample sampleRN
    let respKN₀ := respKdf expSec₀ (enc₀.1 ++ rn₀)
    let ctResp₀ := aead.encrypt respKN₀.1 st.resp₁ [] respKN₀.2
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (unlinkFilterHandler respKdf aead sampleRN rnLen pad ctPad
          ⟨false, ⟨enc₀.1, st.info, st.aad, ctReq₀⟩, expSec₀, rn₀, ctResp₀⟩))
      (A.guess ⟨st.advState, ⟨[], enc₀.1, ctReq₀, rn₀, ctResp₀⟩,
        ⟨[], ch.enc, ch.ctReq, ch.responseNonce, ch.ctResp⟩⟩)

private noncomputable def relayUnlinkMid
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) (A : OHTTPRelayUnlinkAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E reqKs aead keys.2 req)
  if validReq choice.req₀ choice.req₁ && validResp choice.resp₀ choice.resp₁ then
    let enc₀ ← E.encaps keys.1
    let rkn₀ := reqKs enc₀.2 choice.info
    let ctReq₀ := aead.encrypt rkn₀.1 choice.req₁ choice.aad rkn₀.2
    let expSec₀ := expKs enc₀.2 choice.info
    let rn₀ ← sampleRN
    let respKN₀ := respKdf expSec₀ (enc₀.1 ++ rn₀)
    let ctResp₀ := aead.encrypt respKN₀.1 choice.resp₁ [] respKN₀.2
    let enc₁ ← E.encaps keys.1
    let rkn₁ := reqKs enc₁.2 choice.info
    let ctReq₁ := aead.encrypt rkn₁.1 choice.req₁ choice.aad rkn₁.2
    let expSec₁ := expKs enc₁.2 choice.info
    let rn₁ ← sampleRN
    let respKN₁ := respKdf expSec₁ (enc₁.1 ++ rn₁)
    let ctResp₁ := aead.encrypt respKN₁.1 choice.resp₁ [] respKN₁.2
    (A.guess ⟨choice.state, ⟨[], enc₀.1, ctReq₀, rn₀, ctResp₀⟩,
        ⟨[], enc₁.1, ctReq₁, rn₁, ctResp₁⟩⟩).run
      (ohttpUnlinkPhase2Oracle E reqKs expKs respKdf aead sampleRN rnLen keys.2
        ⟨enc₀.1, choice.info, choice.aad, ctReq₀⟩ ⟨enc₁.1, choice.info, choice.aad, ctReq₁⟩
        expSec₀ rn₀ ctResp₀ expSec₁ rn₁ ctResp₁)
  else
    return false

private theorem take_encapResp_map
    {respKdf : List Bool → List Bool → List Bool × List Bool}
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRN : ProbComp (List Bool)} {rnLen ctPad : ℕ}
    (hCtPad : ∀ k m n, (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (expS encS resp : List Bool)
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen) :
    (do
      let rn' ← sampleRN
      let kn := respKdf expS (encS ++ rn')
      pure (encSilentOption encBits
        (some (encProd encBits encBits (rn', aead.encrypt kn.1 resp [] kn.2))))).eval.map
      (List.take (2 * rnLen + resp.length + ctPad + 2)) =
    (do
      let rn' ← sampleRN
      let kn := respKdf expS (encS ++ rn')
      pure (encSilentOption encBits
        (some (encProd encBits encBits (rn', aead.encrypt kn.1 resp [] kn.2))))).eval := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  refine PMF.bind_congr_on_support _ _ _ fun rn' hrn' => ?_
  have hle : (encSilentOption encBits
      (some (encProd encBits encBits
        (rn', aead.encrypt (respKdf expS (encS ++ rn')).1 resp []
          (respKdf expS (encS ++ rn')).2)))).length ≤
      2 * rnLen + resp.length + ctPad + 2 := by
    have hct := hCtPad (respKdf expS (encS ++ rn')).1 resp (respKdf expS (encS ++ rn')).2
    have hrn := hRnLen rn' hrn'
    enc_len [hct, hrn]
  rw [List.take_of_length_le hle]

private theorem eval_unlinkFilterHandler_slot
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) {rnLen pad ctPad : ℕ}
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (hCtPad : ∀ k m n, (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (sk : List Bool) (qOut qLoc : HPKEBaseQuery)
    (expOut rnOut ctOut expLoc rnLoc ctLoc : List Bool)
    (hEqExp : qLoc = qOut → expLoc = expOut) (localSlot : Bool) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun r => ProbComp.eval (ohttpRelayPhase2Oracle E reqKs expKs respKdf aead sampleRN rnLen
          sk qOut.enc qOut.info qOut.aad qOut.ct expOut rnOut ctOut r)))
      (unlinkFilterHandler respKdf aead sampleRN rnLen pad ctPad
        ⟨localSlot, qLoc, expLoc, rnLoc, ctLoc⟩ req) =
    ProbComp.eval (if localSlot then
      ohttpUnlinkPhase2Oracle E reqKs expKs respKdf aead sampleRN rnLen sk
        qOut qLoc expOut rnOut ctOut expLoc rnLoc ctLoc req
    else
      ohttpUnlinkPhase2Oracle E reqKs expKs respKdf aead sampleRN rnLen sk
        qLoc qOut expLoc rnLoc ctLoc expOut rnOut ctOut req) := by
  dsimp only [unlinkFilterHandler]
  set q := decOHTTPUnlinkPhase2Query.decode req.2
  set bq : HPKEBaseQuery := ⟨q.enc, q.info, q.aad, q.ctReq⟩
  have hOpenLen : ∀ m, hpkeBaseOpenFn E reqKs aead sk bq = some m →
      m.length ≤ q.ctReq.length + pad := fun m hm => by
    obtain ⟨_, _, hdec⟩ := Option.bind_eq_some_iff.mp hm
    exact hPtLen _ _ _ _ _ hdec
  by_cases hk0 : q.kind == 0
  · by_cases hloc : bq == qLoc
    · cases localSlot <;>
        simp [ohttpUnlinkPhase2Oracle, q, bq, hk0, hloc, OracleComp.evalWith_pure]
    · simp only [hk0, hloc, Bool.false_eq_true, ↓reduceIte, runWith_norm, rhl_inline,
        ohttpRelayPhase2Oracle, decOHTTPPhase2Query.decode_enc]
      by_cases hout : bq == qOut <;> cases localSlot <;>
        simp only [ohttpUnlinkPhase2Oracle, q, bq, hk0, hloc, hout, Bool.or_false, Bool.or_true,
          Bool.false_eq_true, ↓reduceIte, List.take_nil,
          take_encSilentOption_of_le encBits hOpenLen, rhl_inline]
  · by_cases hk1 : q.kind == 1
    · by_cases hloc : bq == qLoc
      · cases localSlot
        · simp [ohttpUnlinkPhase2Oracle, q, bq, hk0, hk1, hloc, runWith_norm, rhl_inline]
        · by_cases hout : bq == qOut
          · have hQ := (eq_of_beq hloc).symm.trans (eq_of_beq hout)
            simp [ohttpUnlinkPhase2Oracle, q, bq, hk0, hk1, hloc, hout, hEqExp hQ,
              congrArg HPKEBaseQuery.enc hQ, runWith_norm, rhl_inline]
          · simp [ohttpUnlinkPhase2Oracle, q, bq, hk0, hk1, hloc, hout, runWith_norm, rhl_inline]
      · simp only [hk0, hk1, hloc, Bool.false_eq_true, ↓reduceIte, runWith_norm,
          ohttpRelayPhase2Oracle, decOHTTPPhase2Query.decode_enc]
        by_cases hout : bq == qOut
        · cases localSlot <;>
            simpa only [ohttpUnlinkPhase2Oracle, q, bq, hk0, hk1, hloc, hout, Bool.false_eq_true,
              ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] using
              take_encapResp_map hCtPad expOut qOut.enc q.resp hRnLen
        · cases localSlot <;>
            (simp only [ohttpUnlinkPhase2Oracle, q, bq, hk0, hk1, hloc, hout, Bool.false_eq_true,
              ↓reduceIte]
             cases E.decaps sk q.enc with
             | none => simp [rhl_inline]
             | some ss' =>
               dsimp only
               split_ifs
               · exact take_encapResp_map hCtPad (expKs ss' q.info) q.enc q.resp hRnLen
               · simp [rhl_inline])
    · by_cases hk2 : q.kind == 2
      · by_cases hsl : q.slot == localSlot
        · cases hls : localSlot <;>
            simp [eq_of_beq hsl, hls, ohttpUnlinkPhase2Oracle, q, hk0, hk1, hk2,
              OracleComp.evalWith_pure]
        · simp only [hk0, hk1, hk2, hsl, Bool.false_eq_true, ↓reduceIte, runWith_norm,
            ohttpRelayPhase2Oracle, decOHTTPPhase2Query.decode_enc]
          cases hls : localSlot <;>
            (have hqs : q.slot = !localSlot := by cases hq : q.slot <;> simp_all
             simp only [ohttpUnlinkPhase2Oracle, hls, hqs, Bool.not_false, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte, q, hk0, hk1, hk2, rhl_inline]
             split_ifs
             · simp [rhl_inline]
             · simp only [take_encSilentOption_of_le encBits (hPtLen _ _ _ _), rhl_inline])
      · cases localSlot <;>
          simp [ohttpUnlinkPhase2Oracle, q, hk0, hk1, hk2, OracleComp.evalWith_pure]

private theorem eval_ohttpRelayUnlinkRed₀
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) {pad ctPad : ℕ}
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (hCtPad : ∀ k m n, (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (A : OHTTPRelayUnlinkAdv) (bit : Bool) :
    ProbComp.eval (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp
        (ohttpRelayUnlinkRed₀ E reqKs expKs respKdf aead sampleRN rnLen pad ctPad A) bit) =
      ProbComp.eval (if bit then
          relayUnlinkMid E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A
        else
          ohttpRelayUnlinkExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A
            false) := by
  cases bit <;>
    simp only [ohttpRelayExperiment, ohttpRelayUnlinkRed₀, relayUnlinkMid,
      ohttpRelayUnlinkExperiment, decUnlinkRedState.decode_enc, Bool.false_eq_true, ↓reduceIte,
      runWith_norm, rhl_inline] <;>
    (peel_binds keys choice
     cases validReq choice.req₀ choice.req₁ <;> cases validResp choice.resp₀ choice.resp₁ <;>
       simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
         runWith_norm, rhl_inline]
     peel_binds enc₀ rn₀ enc₁ rn₁
     refine congrArg (fun f => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle f) _)
       (funext fun req => ?_)
     refine eval_unlinkFilterHandler_slot E reqKs expKs respKdf aead sampleRN hRnLen hPtLen hCtPad
       keys.2 ⟨enc₀.1, choice.info, choice.aad, _⟩ ⟨enc₁.1, choice.info, choice.aad, _⟩
       _ rn₀ _ _ rn₁ _ (fun hq => ?_) true req
     have he : enc₁.1 = enc₀.1 := congrArg HPKEBaseQuery.enc hq
     have hss : enc₁.2 = enc₀.2 := Option.some.inj
       ((hCorr keys keys_mem enc₁ enc₁_mem).symm.trans (he ▸ hCorr keys keys_mem enc₀ enc₀_mem))
     rw [hss])

private theorem eval_ohttpRelayUnlinkRed₁
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) {pad ctPad : ℕ}
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (hCtPad : ∀ k m n, (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (A : OHTTPRelayUnlinkAdv) (bit : Bool) :
    ProbComp.eval (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp
        (ohttpRelayUnlinkRed₁ E reqKs expKs respKdf aead sampleRN rnLen pad ctPad A) bit) =
      ProbComp.eval (if bit then
          relayUnlinkMid E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A
        else
          ohttpRelayUnlinkExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A
            true) := by
  cases bit <;>
    simp only [ohttpRelayExperiment, ohttpRelayUnlinkRed₁, relayUnlinkMid,
      ohttpRelayUnlinkExperiment, decUnlinkRedState.decode_enc, Bool.false_eq_true, ↓reduceIte,
      runWith_norm, rhl_inline] <;>
    (peel_binds keys choice
     cases validReq choice.req₀ choice.req₁ <;> cases validResp choice.resp₀ choice.resp₁ <;>
       simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
         runWith_norm, rhl_inline]
     rhl_swap left enc₀ to_front
     rhl_swap left rn₀ after enc₀
     peel_binds enc₀ rn₀ enc₁ rn₁
     refine congrArg (fun f => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle f) _)
       (funext fun req => ?_)
     refine eval_unlinkFilterHandler_slot E reqKs expKs respKdf aead sampleRN hRnLen hPtLen hCtPad
       keys.2 ⟨enc₁.1, choice.info, choice.aad, _⟩ ⟨enc₀.1, choice.info, choice.aad, _⟩
       _ rn₁ _ _ rn₀ _ (fun hq => ?_) false req
     have he : enc₀.1 = enc₁.1 := congrArg HPKEBaseQuery.enc hq
     have hss : enc₀.2 = enc₁.2 := Option.some.inj
       ((hCorr keys keys_mem enc₀ enc₀_mem).symm.trans (he ▸ hCorr keys keys_mem enc₁ enc₁_mem))
     rw [hss])

/-- **Two-Client Active-Response OHTTP Relay Unlinkability reduction:** distinguishing swapped
two-client sessions (with Gateway `OpenBase`, Gateway response-encapsulation / replay, and
per-client response-decapsulation oracles over raw `enc ++ rn` salts) reduces via 2-hybrid game hop
(`game_trans`) to two single-session `ohttpRelayExperiment` calls. -/
theorem ohttpRelayUnlink_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (rnLen : ℕ)
    (validReq validResp : List Bool → List Bool → Bool) {pad ctPad : ℕ}
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (hCtPad : ∀ k m n, (aead.encrypt k m [] n).length ≤ m.length + ctPad)
    (A : OHTTPRelayUnlinkAdv) :
    Experiment.advantage
        (ohttpRelayUnlinkExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A
          false)
        (ohttpRelayUnlinkExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A
          true) ≤
      Experiment.advantage
          (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp
            (ohttpRelayUnlinkRed₀ E reqKs expKs respKdf aead sampleRN rnLen pad ctPad A) false)
          (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp
            (ohttpRelayUnlinkRed₀ E reqKs expKs respKdf aead sampleRN rnLen pad ctPad A) true) +
        Experiment.advantage
          (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp
            (ohttpRelayUnlinkRed₁ E reqKs expKs respKdf aead sampleRN rnLen pad ctPad A) false)
          (ohttpRelayExperiment E reqKs expKs respKdf aead sampleRN rnLen validReq validResp
            (ohttpRelayUnlinkRed₁ E reqKs expKs respKdf aead sampleRN rnLen pad ctPad A) true) := by
  simp only [Experiment.advantage,
    eval_ohttpRelayUnlinkRed₀ E hCorr reqKs expKs respKdf aead sampleRN rnLen validReq validResp
      hRnLen hPtLen hCtPad A false,
    eval_ohttpRelayUnlinkRed₀ E hCorr reqKs expKs respKdf aead sampleRN rnLen validReq validResp
      hRnLen hPtLen hCtPad A true,
    eval_ohttpRelayUnlinkRed₁ E hCorr reqKs expKs respKdf aead sampleRN rnLen validReq validResp
      hRnLen hPtLen hCtPad A false,
    eval_ohttpRelayUnlinkRed₁ E hCorr reqKs expKs respKdf aead sampleRN rnLen validReq validResp
      hRnLen hPtLen hCtPad A true,
    Bool.false_eq_true, ↓reduceIte]
  game_trans [ProbComp.eval
    (relayUnlinkMid E reqKs expKs respKdf aead sampleRN rnLen validReq validResp A)]
    using [le_rfl, le_rfl]

private theorem isOraclePPTOn_unlinkFilter_guess
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (rnLen pad ctPad : ℕ → ℕ)
    (A : ℕ → OHTTPRelayUnlinkAdv)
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
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hCtPad : ComputableInPolyTime ctPad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayUnlinkChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd (encProd encUnary encUnlinkLocalSession) encOHTTPRelayUnlinkChallenge)
      encBool
      (fun p : (ℕ × UnlinkLocalSession) × OHTTPRelayUnlinkChallenge =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (unlinkFilterHandler (respKdf p.1.1) (aead p.1.1) (sampleRN p.1.1)
              (rnLen p.1.1) (pad p.1.1) (ctPad p.1.1) p.1.2))
          ((A p.1.1).guess p.2)) := by
  have hHandler : IsOraclePPTOn
      (encStatelessHandlerCall (encProd encUnary encUnlinkLocalSession) encUnit) encBits
      (fun p : (ℕ × UnlinkLocalSession) × (Unit × List Bool) =>
        unlinkFilterHandler (respKdf p.1.1) (aead p.1.1) (sampleRN p.1.1)
          (rnLen p.1.1) (pad p.1.1) (ctPad p.1.1) p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold unlinkFilterHandler
    realize_ppt
  exact hGuess.interpret_preprocess_open (operationEncoding := encUnit)
    (prepare := fun p : (ℕ × UnlinkLocalSession) × OHTTPRelayUnlinkChallenge => (p.1.1, p.2))
    (by realize_ppt)
    (hHandler.preprocess
      (prepare := fun p : ((ℕ × UnlinkLocalSession) × OHTTPRelayUnlinkChallenge) ×
          (Unit × List Bool) => (p.1.1, p.2))
      (by dsimp only [encStatelessHandlerCall]; realize_ppt))

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayUnlinkRed₀.choose`** over an
`n : ℕ`-indexed primitive, length/padding schedule, and adversary family. -/
theorem isOraclePPT_ohttpRelayUnlinkRed₀_choose
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (rnLen pad ctPad : ℕ → ℕ)
    (A : ℕ → OHTTPRelayUnlinkAdv)
    (hChoose : IsOraclePPT encOHTTPRelayUnlinkChoice (fun n pk => (A n).choose pk)) :
    IsOraclePPT encOHTTPRelayChoice (fun n pk =>
      (ohttpRelayUnlinkRed₀ (E n) (reqKs n) (expKs n) (respKdf n) (aead n) (sampleRN n)
        (rnLen n) (pad n) (ctPad n) (A n)).choose pk) := by
  unfold ohttpRelayUnlinkRed₀
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayUnlinkRed₀.guess`** over an
`n : ℕ`-indexed primitive, length/padding schedule, and adversary family. -/
theorem isOraclePPTOn_ohttpRelayUnlinkRed₀_guess
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (rnLen pad ctPad : ℕ → ℕ)
    (A : ℕ → OHTTPRelayUnlinkAdv)
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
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
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hCtPad : ComputableInPolyTime ctPad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayUnlinkChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (ohttpRelayUnlinkRed₀ (E p.1) (reqKs p.1) (expKs p.1) (respKdf p.1) (aead p.1)
        (sampleRN p.1) (rnLen p.1) (pad p.1) (ctPad p.1) (A p.1)).guess p.2) := by
  have hInterp := isOraclePPTOn_unlinkFilter_guess respKdf aead sampleRN rnLen pad ctPad A
    hRespKdf hEnc hDec hSampleRN hRnLen hPad hCtPad hGuess
  unfold ohttpRelayUnlinkRed₀
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayUnlinkRed₁.choose`** over an
`n : ℕ`-indexed primitive, length/padding schedule, and adversary family. -/
theorem isOraclePPT_ohttpRelayUnlinkRed₁_choose
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (rnLen pad ctPad : ℕ → ℕ)
    (A : ℕ → OHTTPRelayUnlinkAdv)
    (hChoose : IsOraclePPT encOHTTPRelayUnlinkChoice (fun n pk => (A n).choose pk)) :
    IsOraclePPT encOHTTPRelayChoice (fun n pk =>
      (ohttpRelayUnlinkRed₁ (E n) (reqKs n) (expKs n) (respKdf n) (aead n) (sampleRN n)
        (rnLen n) (pad n) (ctPad n) (A n)).choose pk) := by
  unfold ohttpRelayUnlinkRed₁
  dsimp only
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpRelayUnlinkRed₁.guess`** over an
`n : ℕ`-indexed primitive, length/padding schedule, and adversary family. -/
theorem isOraclePPTOn_ohttpRelayUnlinkRed₁_guess
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : ℕ → List Bool → List Bool → List Bool × List Bool)
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (rnLen pad ctPad : ℕ → ℕ)
    (A : ℕ → OHTTPRelayUnlinkAdv)
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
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
    (hPad : ComputableInPolyTime pad encUnary encUnary)
    (hCtPad : ComputableInPolyTime ctPad encUnary encUnary)
    (hGuess : IsOraclePPTOn (encProd encUnary encOHTTPRelayUnlinkChallenge) encBool
      (fun p => (A p.1).guess p.2)) :
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (ohttpRelayUnlinkRed₁ (E p.1) (reqKs p.1) (expKs p.1) (respKdf p.1) (aead p.1)
        (sampleRN p.1) (rnLen p.1) (pad p.1) (ctPad p.1) (A p.1)).guess p.2) := by
  have hInterp := isOraclePPTOn_unlinkFilter_guess respKdf aead sampleRN rnLen pad ctPad A
    hRespKdf hEnc hDec hSampleRN hRnLen hPad hCtPad hGuess
  unfold ohttpRelayUnlinkRed₁
  dsimp only
  realize_ppt

/-! ### 5. Target Anonymity (Word-Level & `Spec.encapsulateRequest`) and Counterexamples -/

/-- Honest OHTTP Relay forwarding function: strips client network identity `clientId` and emits
only the encapsulated request `(info, enc, ctReq)`. -/
@[expose] def honestRelayForward (_clientId info enc ctReq : List Bool) :
    List Bool × List Bool × List Bool :=
  (info, enc, ctReq)

/-- Adaptive Phase-1 choice of a malicious Gateway/Target in word-level single-request Target
Anonymity under RFC 9458 key-configuration consistency: the Target chooses an arbitrary
shared public key `pk` (no honest `E.keyGen`), shared header-bound `info` and `aad`, request `req`,
two candidate client identities `id₀, id₁`, and arbitrary private state `state` (such as a secret
key `sk` or trapdoor). -/
structure OHTTPTargetAnonChoice where
  /-- Shared Gateway public key `pk` distributed to both clients. -/
  pk : List Bool
  /-- Shared header-bound HPKE `info`. -/
  info : List Bool
  /-- Shared request AEAD associated data `aad`. -/
  aad : List Bool
  /-- Request plaintext `req`. -/
  req : List Bool
  /-- Left candidate client identity (`bit = false`). -/
  id₀ : List Bool
  /-- Right candidate client identity (`bit = true`). -/
  id₁ : List Bool
  /-- Arbitrary private Gateway/Target state (e.g. secret key `sk` or trapdoor). -/
  state : List Bool
  deriving DecidableEq

/-- Two-stage unbounded malicious Gateway/Target adversary for word-level single-request Target
Anonymity under shared key-configuration consistency. -/
structure OHTTPTargetAnonAdv where
  /-- Phase 1: choose shared key configuration `(pk, info, aad)`, `(req, id₀, id₁)`, and private
  state. -/
  choose : ProbComp OHTTPTargetAnonChoice
  /-- Phase 2: given private state and honest-Relay-forwarded `(info, enc, ctReq)`, guess `bit`. -/
  guess : List Bool → (List Bool × List Bool × List Bool) → ProbComp Bool

/-- **Word-level single-request Target Anonymity experiment (under shared key-configuration
consistency):** an unbounded malicious Gateway/Target adaptively chooses an arbitrary shared public
key `pk` (no honest `E.keyGen`), shared `(info, aad)`, request `req`, candidate client identities
`id₀, id₁`, and private state `state`; client `id_b` encapsulates `req` under `(pk, info, aad)` and
the honest Relay strips `id_b` via `honestRelayForward`. Captures syntactic client-identity
stripping when both clients share `(pk, info, aad)` and encapsulation is client-state-free. -/
-- negative-witness: exempt (info-theoretic adv 0; breaks in broken_of_leaked_clientId/distinct_pk)
@[expose] noncomputable def ohttpTargetAnonExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (T : OHTTPTargetAnonAdv) (bit : Bool) : Experiment := do
  let ch ← T.choose
  let encOut ← E.encaps ch.pk
  let rkn := reqKs encOut.2 ch.info
  let ctReq := aead.encrypt rkn.1 ch.req ch.aad rkn.2
  let forwarded := honestRelayForward (if bit then ch.id₁ else ch.id₀) ch.info encOut.1 ctReq
  T.guess ch.state forwarded

/-- **Word-level single-request Target Anonymity (information-theoretic, under shared
key-configuration consistency):** when both clients share the malicious Gateway's chosen
`(pk, info, aad)` and the honest Relay strips client identities via `honestRelayForward`, any
unbounded malicious Target `T` (choosing arbitrary `pk` without honest `E.keyGen`) has **exact
advantage `0`**. -/
theorem ohttpTargetAnon_advantage_eq_zero
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (T : OHTTPTargetAnonAdv) :
    Experiment.advantage
      (ohttpTargetAnonExperiment E reqKs aead T false)
      (ohttpTargetAnonExperiment E reqKs aead T true) = 0 := by
  have heq :
      ohttpTargetAnonExperiment E reqKs aead T false =
        ohttpTargetAnonExperiment E reqKs aead T true := by
    simp [ohttpTargetAnonExperiment, honestRelayForward]
  simp [Experiment.advantage, heq]

/-- Adaptive Phase-1 choice of a malicious Gateway/Target in word-level two-client shuffled Target
Anonymity under shared key-configuration consistency. -/
structure OHTTPTargetAnonSwapChoice where
  /-- Shared Gateway public key `pk` distributed to both clients. -/
  pk : List Bool
  /-- Shared header-bound HPKE `info`. -/
  info : List Bool
  /-- Shared request AEAD associated data `aad`. -/
  aad : List Bool
  /-- First request plaintext. -/
  req₀ : List Bool
  /-- Second request plaintext. -/
  req₁ : List Bool
  /-- Arbitrary private Gateway/Target state. -/
  state : List Bool
  deriving DecidableEq

/-- Two-stage unbounded malicious Gateway/Target adversary for word-level two-client shuffled Target
Anonymity under shared key-configuration consistency. -/
structure OHTTPTargetAnonSwapAdv where
  /-- Phase 1: choose shared `(pk, info, aad)`, two requests `(req₀, req₁)`, and private state. -/
  choose : ProbComp OHTTPTargetAnonSwapChoice
  /-- Phase 2: given private state and the uniformly shuffled pair of forwarded requests, guess. -/
  guess : List Bool →
    ((List Bool × List Bool × List Bool) × (List Bool × List Bool × List Bool)) → ProbComp Bool

/-- **Word-level two-client shuffled Target Anonymity experiment (under shared key-configuration
consistency and honest-Relay uniform shuffling beyond RFC 9458):** the malicious Gateway/Target
adaptively chooses a single shared `(pk, info, aad)` (no honest `E.keyGen`), `(req₀, req₁)`, and
private `state`; Client 0 sends `req₀` and Client 1 sends `req₁` (world `false`) versus swapped
(world `true`), and the honest Relay strips identities and delivers the pair in uniformly random
order (`coin ← ProbComp.uniform Bool`, an extra relay-mixing assumption beyond RFC 9458). -/
-- negative-witness: exempt (info-theoretic adv 0 under shared key and uniform relay shuffle)
@[expose] noncomputable def ohttpTargetAnonSwapExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (T : OHTTPTargetAnonSwapAdv) (bit : Bool) : Experiment := do
  let ch ← T.choose
  let enc₀ ← E.encaps ch.pk
  let rkn₀ := reqKs enc₀.2 ch.info
  let ct₀ := aead.encrypt rkn₀.1 (if bit then ch.req₁ else ch.req₀) ch.aad rkn₀.2
  let enc₁ ← E.encaps ch.pk
  let rkn₁ := reqKs enc₁.2 ch.info
  let ct₁ := aead.encrypt rkn₁.1 (if bit then ch.req₀ else ch.req₁) ch.aad rkn₁.2
  let coin ← ProbComp.uniform Bool
  let pair := if coin then ((ch.info, enc₁.1, ct₁), (ch.info, enc₀.1, ct₀))
              else ((ch.info, enc₀.1, ct₀), (ch.info, enc₁.1, ct₁))
  T.guess ch.state pair

private theorem advantage_swap_shuffle_eq_zero {α β γ : Type} (choose : ProbComp α)
    (samp : α → ProbComp β) (f₀ f₁ : α → β → γ) (guess : α → γ × γ → ProbComp Bool) :
    Experiment.advantage
      (do
        let ch ← choose
        let x₀ ← samp ch
        let x₁ ← samp ch
        let coin ← ProbComp.uniform Bool
        guess ch (if coin then (f₁ ch x₁, f₀ ch x₀) else (f₀ ch x₀, f₁ ch x₁)))
      (do
        let ch ← choose
        let x₀ ← samp ch
        let x₁ ← samp ch
        let coin ← ProbComp.uniform Bool
        guess ch (if coin then (f₀ ch x₁, f₁ ch x₀) else (f₁ ch x₀, f₀ ch x₁))) = 0 := by
  have heq :
      ProbComp.eval (do
        let ch ← choose
        let x₀ ← samp ch
        let x₁ ← samp ch
        let coin ← ProbComp.uniform Bool
        guess ch (if coin then (f₁ ch x₁, f₀ ch x₀) else (f₀ ch x₀, f₁ ch x₁))) =
      ProbComp.eval (do
        let ch ← choose
        let x₀ ← samp ch
        let x₁ ← samp ch
        let coin ← ProbComp.uniform Bool
        guess ch (if coin then (f₀ ch x₁, f₁ ch x₀) else (f₁ ch x₀, f₀ ch x₁))) := by
    simp only [rhl_inline, ProbComp.eval_uniform]
    peel_binds ch
    rhl_swap left x₁ before x₀
    peel_binds x₀ x₁
    ext b
    simp [PMF.bind_apply, add_comm]
  simp [Experiment.advantage, heq]

/-- **Word-level two-client shuffled Target Anonymity (information-theoretic, under shared
key-configuration consistency and honest-Relay uniform shuffling beyond RFC 9458):** when both
clients share the malicious Target's chosen `(pk, info, aad)` and the honest Relay strips
identities and uniformly shuffles the concurrent requests, any unbounded malicious Target `T` has
**exact advantage `0`**. -/
theorem ohttpTargetAnonSwap_advantage_eq_zero
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (T : OHTTPTargetAnonSwapAdv) :
    Experiment.advantage
      (ohttpTargetAnonSwapExperiment E reqKs aead T false)
      (ohttpTargetAnonSwapExperiment E reqKs aead T true) = 0 := by
  simpa only [ohttpTargetAnonSwapExperiment, Bool.false_eq_true, ↓reduceIte] using
    advantage_swap_shuffle_eq_zero T.choose (fun ch => E.encaps ch.pk)
      (fun ch e => (ch.info, e.1,
        aead.encrypt (reqKs e.2 ch.info).1 ch.req₀ ch.aad (reqKs e.2 ch.info).2))
      (fun ch e => (ch.info, e.1,
        aead.encrypt (reqKs e.2 ch.info).1 ch.req₁ ch.aad (reqKs e.2 ch.info).2))
      (fun ch pair => T.guess ch.state pair)

/-- Adaptive Phase-1 choice of a malicious Gateway/Target in byte-level single-request Target
Anonymity directly over `OHTTP.Spec.encapsulateRequest` (under shared `(hdr, pkR)`). -/
structure OHTTPSpecTargetAnonChoice where
  /-- Shared RFC 9458 7-byte header `(key_id, kem_id, kdf_id, aead_id)`. -/
  hdr : OHTTPHeader
  /-- Shared Gateway serialized public key `pkR`. -/
  pkR : List Byte
  /-- Request payload bytes. -/
  request : List Byte
  /-- Left candidate client identity (`bit = false`). -/
  id₀ : List Byte
  /-- Right candidate client identity (`bit = true`). -/
  id₁ : List Byte
  /-- Arbitrary private Gateway/Target state. -/
  state : List Byte
  deriving DecidableEq

/-- Two-stage unbounded malicious Gateway/Target adversary for byte-level `Spec.encapsulateRequest`
single-request Target Anonymity. -/
structure OHTTPSpecTargetAnonAdv where
  /-- Phase 1: choose shared `(hdr, pkR)`, `(request, id₀, id₁)`, and private state. -/
  choose : ProbComp OHTTPSpecTargetAnonChoice
  /-- Phase 2: given private state and forwarded `Option EncapsulatedRequest`, guess. -/
  guess : List Byte → Option EncapsulatedRequest → ProbComp Bool

/-- Honest byte-level Relay forwarding function: strips client identity and emits only the
encapsulated request `Option EncapsulatedRequest`. -/
@[expose] def honestSpecRelayForward (_clientId : List Byte)
    (req : Option EncapsulatedRequest) : Option EncapsulatedRequest :=
  req

/-- **Byte-level single-request Target Anonymity experiment bridged to `Spec.encapsulateRequest`
(under shared key configuration `(hdr, pkR)`):** the malicious Gateway/Target adaptively chooses an
arbitrary shared `(hdr, pkR)` (no honest key generation), `request`, `(id₀, id₁)`, and private
`state`; client `id_b` runs `OHTTP.Spec.encapsulateRequest` with ephemeral `skE ← sampleSkE` and
the honest Relay strips `id_b` via `honestSpecRelayForward`. Certifies that
`Spec.encapsulateRequest` carries no client-identifying state when both clients share `(hdr, pkR)`.
-/
-- negative-witness: exempt (info-theoretic adv 0; breaks in broken_of_distinct_keyId)
@[expose] noncomputable def ohttpSpecTargetAnonExperiment {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (sampleSkE : ProbComp (ZMod q)ˣ) (T : OHTTPSpecTargetAnonAdv) (bit : Bool) : Experiment := do
  let ch ← T.choose
  let skE ← sampleSkE
  let encReq := (encapsulateRequest dhkem suite ch.hdr ch.pkR ch.request skE).map Prod.fst
  let forwarded := honestSpecRelayForward (if bit then ch.id₁ else ch.id₀) encReq
  T.guess ch.state forwarded

/-- **Byte-level single-request Target Anonymity over `Spec.encapsulateRequest`:** under shared
key configuration `(hdr, pkR)` and honest identity stripping, any unbounded malicious Target `T`
achieves **exact advantage `0`**. -/
theorem ohttpSpecTargetAnon_advantage_eq_zero {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (sampleSkE : ProbComp (ZMod q)ˣ) (T : OHTTPSpecTargetAnonAdv) :
    Experiment.advantage
      (ohttpSpecTargetAnonExperiment dhkem suite sampleSkE T false)
      (ohttpSpecTargetAnonExperiment dhkem suite sampleSkE T true) = 0 := by
  have heq :
      ohttpSpecTargetAnonExperiment dhkem suite sampleSkE T false =
        ohttpSpecTargetAnonExperiment dhkem suite sampleSkE T true := by
    simp [ohttpSpecTargetAnonExperiment, honestSpecRelayForward]
  simp [Experiment.advantage, heq]

/-- Adaptive Phase-1 choice of a malicious Gateway/Target in byte-level two-client shuffled Target
Anonymity over `OHTTP.Spec.encapsulateRequest` (under shared `(hdr, pkR)`). -/
structure OHTTPSpecTargetAnonSwapChoice where
  /-- Shared RFC 9458 7-byte header `(key_id, kem_id, kdf_id, aead_id)`. -/
  hdr : OHTTPHeader
  /-- Shared Gateway serialized public key `pkR`. -/
  pkR : List Byte
  /-- First request payload bytes. -/
  req₀ : List Byte
  /-- Second request payload bytes. -/
  req₁ : List Byte
  /-- Arbitrary private Gateway/Target state. -/
  state : List Byte
  deriving DecidableEq

/-- Two-stage unbounded malicious Gateway/Target adversary for byte-level `Spec.encapsulateRequest`
two-client shuffled Target Anonymity. -/
structure OHTTPSpecTargetAnonSwapAdv where
  /-- Phase 1: choose shared `(hdr, pkR)`, `(req₀, req₁)`, and private state. -/
  choose : ProbComp OHTTPSpecTargetAnonSwapChoice
  /-- Phase 2: given private state and the uniformly shuffled pair of encapsulated requests,
  guess. -/
  guess : List Byte → (Option EncapsulatedRequest × Option EncapsulatedRequest) → ProbComp Bool

/-- **Byte-level two-client shuffled Target Anonymity experiment over `Spec.encapsulateRequest`
(under shared `(hdr, pkR)` and uniform honest-Relay shuffling beyond RFC 9458):** Client 0 and
Client 1 run `OHTTP.Spec.encapsulateRequest` with independent `skE₀, skE₁ ← sampleSkE` under the
malicious Target's shared `(hdr, pkR)`, and the honest Relay strips identities and uniformly
shuffles the pair (`coin ← ProbComp.uniform Bool`, beyond RFC 9458). -/
-- negative-witness: exempt (info-theoretic adv 0 under shared (hdr, pkR) and uniform shuffle)
@[expose] noncomputable def ohttpSpecTargetAnonSwapExperiment {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (sampleSkE : ProbComp (ZMod q)ˣ) (T : OHTTPSpecTargetAnonSwapAdv)
    (bit : Bool) : Experiment := do
  let ch ← T.choose
  let skE₀ ← sampleSkE
  let req₀ := (encapsulateRequest dhkem suite ch.hdr ch.pkR
    (if bit then ch.req₁ else ch.req₀) skE₀).map Prod.fst
  let skE₁ ← sampleSkE
  let req₁ := (encapsulateRequest dhkem suite ch.hdr ch.pkR
    (if bit then ch.req₀ else ch.req₁) skE₁).map Prod.fst
  let coin ← ProbComp.uniform Bool
  let pair := if coin then (req₁, req₀) else (req₀, req₁)
  T.guess ch.state pair

/-- **Byte-level two-client shuffled Target Anonymity over `Spec.encapsulateRequest`:** under
shared `(hdr, pkR)` and uniform honest-Relay shuffling (beyond RFC 9458), any unbounded malicious
Target `T` achieves **exact advantage `0`**. -/
theorem ohttpSpecTargetAnonSwap_advantage_eq_zero {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (sampleSkE : ProbComp (ZMod q)ˣ) (T : OHTTPSpecTargetAnonSwapAdv) :
    Experiment.advantage
      (ohttpSpecTargetAnonSwapExperiment dhkem suite sampleSkE T false)
      (ohttpSpecTargetAnonSwapExperiment dhkem suite sampleSkE T true) = 0 := by
  simpa only [ohttpSpecTargetAnonSwapExperiment, Bool.false_eq_true, ↓reduceIte] using
    advantage_swap_shuffle_eq_zero T.choose (fun _ => sampleSkE)
      (fun ch skE => (encapsulateRequest dhkem suite ch.hdr ch.pkR ch.req₀ skE).map Prod.fst)
      (fun ch skE => (encapsulateRequest dhkem suite ch.hdr ch.pkR ch.req₁ skE).map Prod.fst)
      (fun ch pair => T.guess ch.state pair)

/-- Weakened OHTTP Target Anonymity experiment where client identity `id_b` leaks into the
forwarded header/info field (`encProd encBits encBits (id_b, info)`). -/
@[expose] noncomputable def ohttpTargetAnonLeakedExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (T : OHTTPTargetAnonAdv) (bit : Bool) : Experiment := do
  let ch ← T.choose
  let leakedInfo := encProd encBits encBits (if bit then ch.id₁ else ch.id₀, ch.info)
  let encOut ← E.encaps ch.pk
  let rkn := reqKs encOut.2 leakedInfo
  let ctReq := aead.encrypt rkn.1 ch.req ch.aad rkn.2
  T.guess ch.state (leakedInfo, encOut.1, ctReq)

/-- **Defensive Target Anonymity counterexample (missing metadata stripping):** if client identity
leaks into the forwarded header/info, a trivial deterministic Target distinguisher breaks client
unlinkability for any `id₀ ≠ id₁` with **exact advantage `1`**. -/
theorem ohttpTargetAnon_broken_of_leaked_clientId
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {id₀ id₁ : List Bool} (hne : id₀ ≠ id₁) (pk info aad req : List Bool) :
    let T : OHTTPTargetAnonAdv :=
      { choose := pure ⟨pk, info, aad, req, id₀, id₁, []⟩
        guess := fun _ fwd => pure (fwd.1 == encProd encBits encBits (id₁, info)) }
    Experiment.advantage
      (ohttpTargetAnonLeakedExperiment E reqKs aead T false)
      (ohttpTargetAnonLeakedExperiment E reqKs aead T true) = 1 := by
  intro T
  have hneq : (encProd encBits encBits (id₀, info) == encProd encBits encBits (id₁, info)) =
      false :=
    beq_eq_false_iff_ne.mpr fun h => hne (congrArg Prod.fst ((encProd encBits encBits).injective h))
  have h0 : ProbComp.eval (ohttpTargetAnonLeakedExperiment E reqKs aead T false) =
      PMF.pure false := by
    simp only [ohttpTargetAnonLeakedExperiment, T, Bool.false_eq_true, ↓reduceIte,
      rhl_inline, hneq, PMF.bind_const]
  have h1 : ProbComp.eval (ohttpTargetAnonLeakedExperiment E reqKs aead T true) =
      PMF.pure true := by
    simp only [ohttpTargetAnonLeakedExperiment, T, ↓reduceIte, rhl_inline,
      beq_self_eq_true, PMF.bind_const]
  simp only [Experiment.advantage, h0, h1, Game.advantage]
  ext
  simp [PMF.pure_apply]

/-- Key-configuration-inconsistency ablation of Target Anonymity: even when the honest Relay strips
`clientId` via `honestRelayForward` and both clients share identical `(info, aad, req)`, client
`id₀` encapsulates under `pk₀` while client `id₁` encapsulates under `pk₁`. -/
@[expose] noncomputable def ohttpTargetAnonInconsistentKeyExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pk₀ pk₁ id₀ id₁ info aad req : List Bool)
    (T : (List Bool × List Bool × List Bool) → ProbComp Bool) (bit : Bool) : Experiment := do
  let encOut ← E.encaps (if bit then pk₁ else pk₀)
  let rkn := reqKs encOut.2 info
  let ctReq := aead.encrypt rkn.1 req aad rkn.2
  let forwarded := honestRelayForward (if bit then id₁ else id₀) info encOut.1 ctReq
  T forwarded

/-- **Defensive Target Anonymity counterexample (inconsistent per-client public keys):** violating
RFC 9458 key-configuration consistency by serving `pk₀` to `id₀` and `pk₁` to `id₁`
(even with identical `info`, `aad`, `req`, and honest identity stripping via `honestRelayForward`)
breaks Target Anonymity with **exact advantage `1`** whenever `sk₁` decapsulates `pk₁` ciphertexts
and rejects `pk₀` ciphertexts. -/
theorem ohttpTargetAnon_broken_of_distinct_pk
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (reqKs : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {pk₀ pk₁ sk₁ : List Bool}
    (hDec0 : ∀ encOut ∈ (ProbComp.eval (E.encaps pk₀)).support, E.decaps sk₁ encOut.1 = none)
    (hDec1 : ∀ encOut ∈ (ProbComp.eval (E.encaps pk₁)).support, (E.decaps sk₁ encOut.1).isSome)
    (id₀ id₁ info aad req : List Bool) :
    let T : (List Bool × List Bool × List Bool) → ProbComp Bool :=
      fun ⟨_, enc, _⟩ => pure (E.decaps sk₁ enc).isSome
    Experiment.advantage
      (ohttpTargetAnonInconsistentKeyExperiment E reqKs aead pk₀ pk₁ id₀ id₁ info aad req T false)
      (ohttpTargetAnonInconsistentKeyExperiment E reqKs aead pk₀ pk₁ id₀ id₁ info aad req T true) =
      1 := by
  intro T
  have h0 : ProbComp.eval
      (ohttpTargetAnonInconsistentKeyExperiment E reqKs aead pk₀ pk₁ id₀ id₁ info aad req T false) =
      PMF.pure false := by
    simp only [ohttpTargetAnonInconsistentKeyExperiment, honestRelayForward, T, Bool.false_eq_true,
      ↓reduceIte, rhl_inline]
    rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun encOut hmem => by
      simp [hDec0 encOut hmem], PMF.bind_const]
  have h1 : ProbComp.eval
      (ohttpTargetAnonInconsistentKeyExperiment E reqKs aead pk₀ pk₁ id₀ id₁ info aad req T true) =
      PMF.pure true := by
    simp only [ohttpTargetAnonInconsistentKeyExperiment, honestRelayForward, T, ↓reduceIte,
      rhl_inline]
    rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun encOut hmem => by
      simp [hDec1 encOut hmem], PMF.bind_const]
  simp only [Experiment.advantage, h0, h1, Game.advantage]
  ext
  simp [PMF.pure_apply]

/-- Byte-level `Spec.encapsulateRequest` key-configuration-inconsistency ablation: both clients use
the identical `pkR` and `request` with honest identity stripping (`honestSpecRelayForward`), while
client `id₀` uses `hdr₀` and client `id₁` uses `hdr₁`. -/
@[expose] noncomputable def ohttpSpecTargetAnonInconsistentHeaderExperiment {q : ℕ} {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G)
    (suite : HPKESuiteParams) (sampleSkE : ProbComp (ZMod q)ˣ) (hdr₀ hdr₁ : OHTTPHeader)
    (pkR request id₀ id₁ : List Byte) (T : Option EncapsulatedRequest → ProbComp Bool)
    (bit : Bool) : Experiment := do
  let skE ← sampleSkE
  let hdr := if bit then hdr₁ else hdr₀
  let encReq := (encapsulateRequest dhkem suite hdr pkR request skE).map Prod.fst
  T (honestSpecRelayForward (if bit then id₁ else id₀) encReq)

private theorem encapsulateRequest_exists_of_valid {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hSupports : suite.supportsAead = true)
    (hKem : dhkem.kemId = suite.kemId) {hdr : OHTTPHeader}
    (hHdr : hdr.matchesSuite suite = true) (skR skE : (ZMod q)ˣ) (request : List Byte) :
    ∃ req ctx,
      encapsulateRequest dhkem suite hdr (dhkem.pkOfSk skR) request skE = some (req, ctx) ∧
        req.header = hdr.toBytes := by
  have hnN : 0 < suite.nN := (suite.supportsAead_eq_true_iff.mp hSupports).2.2
  obtain ⟨out, henc, _⟩ := dhkem_decap_encap dhkem hg skR skE
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp
    (show (keySchedule suite .modeBase out.sharedSecret
      (ohttpRequestInfo hdr.toBytes) [] []).isSome by simp [keySchedule, verifyPSKInputs])
  obtain ⟨hkey, hnonce, _⟩ := keySchedule_lengths hks
  have hseq : 0 < 2 ^ (8 * suite.nN) - 1 := by
    have hpow : 2 ≤ 2 ^ (8 * suite.nN) :=
      (show 2 = 2 ^ 1 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  refine ⟨⟨hdr.toBytes, out.enc, suite.aead.encrypt ks.key request [] ks.baseNonce⟩,
    { HPKEContext.ofKeySchedule ks with seq := 1 }, ?_, rfl⟩
  simp only [encapsulateRequest, hSupports, hKem, hHdr, beq_self_eq_true, Bool.and_self,
    ↓reduceIte, setupBaseS, HPKEContext.seal, HPKEContext.ofKeySchedule, hkey, hseq,
    computeNonce_zero hnonce, Option.bind_eq_bind, Option.pure_def, henc, hks,
    Option.bind_some, Option.map_some]

/-- **Defensive byte-level Target Anonymity counterexample (`Spec.encapsulateRequest`, distinct
`key_id`):** serving valid ciphersuite-matching headers `hdr₀` and `hdr₁` with
`hdr₀.keyId ≠ hdr₁.keyId` produces valid encapsulated requests for both clients while breaking
Target Anonymity over `OHTTP.Spec.encapsulateRequest` with **exact advantage `1`**, even when both
clients share the identical public key `pkR = dhkem.pkOfSk skR`, ciphersuite, and `request` and the
honest Relay strips client identities. -/
theorem ohttpSpecTargetAnon_broken_of_distinct_keyId {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hSupports : suite.supportsAead = true)
    (hKem : dhkem.kemId = suite.kemId) (sampleSkE : ProbComp (ZMod q)ˣ)
    {hdr₀ hdr₁ : OHTTPHeader} (hHdr₀ : hdr₀.matchesSuite suite = true)
    (hHdr₁ : hdr₁.matchesSuite suite = true) (hneKey : hdr₀.keyId ≠ hdr₁.keyId)
    (skR : (ZMod q)ˣ) (request id₀ id₁ : List Byte) :
    let T : Option EncapsulatedRequest → ProbComp Bool :=
      fun opt => pure (match opt with | some r => r.header == hdr₁.toBytes | none => false)
    (∀ skE, (encapsulateRequest dhkem suite hdr₀ (dhkem.pkOfSk skR) request skE).isSome) ∧
    (∀ skE, (encapsulateRequest dhkem suite hdr₁ (dhkem.pkOfSk skR) request skE).isSome) ∧
    Experiment.advantage
      (ohttpSpecTargetAnonInconsistentHeaderExperiment dhkem suite sampleSkE hdr₀ hdr₁
        (dhkem.pkOfSk skR) request id₀ id₁ T false)
      (ohttpSpecTargetAnonInconsistentHeaderExperiment dhkem suite sampleSkE hdr₀ hdr₁
        (dhkem.pkOfSk skR) request id₀ id₁ T true) = 1 := by
  intro T
  have hEnc0 := fun skE =>
    encapsulateRequest_exists_of_valid dhkem suite hg hSupports hKem hHdr₀ skR skE request
  have hEnc1 := fun skE =>
    encapsulateRequest_exists_of_valid dhkem suite hg hSupports hKem hHdr₁ skR skE request
  refine ⟨fun skE => ?_, fun skE => ?_, ?_⟩
  · obtain ⟨_, _, hEnc, _⟩ := hEnc0 skE
    simp [hEnc]
  · obtain ⟨_, _, hEnc, _⟩ := hEnc1 skE
    simp [hEnc]
  · have hHdrNe : hdr₀.toBytes ≠ hdr₁.toBytes := fun h =>
      hneKey (congrArg OHTTPHeader.keyId (OHTTPHeader.toBytes_injective h))
    have h0 : ProbComp.eval
        (ohttpSpecTargetAnonInconsistentHeaderExperiment dhkem suite sampleSkE hdr₀ hdr₁
          (dhkem.pkOfSk skR) request id₀ id₁ T false) = PMF.pure false := by
      simp only [ohttpSpecTargetAnonInconsistentHeaderExperiment, honestSpecRelayForward, T,
        Bool.false_eq_true, ↓reduceIte, rhl_inline]
      rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun skE _ => by
        obtain ⟨_, _, hEnc, hH⟩ := hEnc0 skE
        simp [hEnc, hH, beq_eq_false_iff_ne.mpr hHdrNe], PMF.bind_const]
    have h1 : ProbComp.eval
        (ohttpSpecTargetAnonInconsistentHeaderExperiment dhkem suite sampleSkE hdr₀ hdr₁
          (dhkem.pkOfSk skR) request id₀ id₁ T true) = PMF.pure true := by
      simp only [ohttpSpecTargetAnonInconsistentHeaderExperiment, honestSpecRelayForward, T,
        ↓reduceIte, rhl_inline]
      rw [PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skE _ => by
        obtain ⟨_, _, hEnc, hH⟩ := hEnc1 skE
        simp [hEnc, hH], PMF.bind_const]
    simp only [Experiment.advantage, h0, h1, Game.advantage]
    ext
    simp [PMF.pure_apply]

end Cslib.Crypto.Protocols.OHTTP
