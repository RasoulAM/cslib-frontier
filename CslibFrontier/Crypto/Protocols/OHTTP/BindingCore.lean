/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Protocols.HPKE.Security
public import CslibFrontier.Crypto.Protocols.OHTTP.RelayCoupled
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Intermediate Selective Shared-Exporter-Secret OHTTP Binding Reduction and Uniform PPT Certificates

This module provides an **intermediate fixed-instance concrete step** (after M. Thomson and
C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.4, 6, and 7) formalizing a
simplified selective, shared-exporter-secret Request-Response Binding game
(`ohttpSelectiveSharedExpBindingExperiment`) over raw fixed-length response salts
`salt = enc ++ rn` and domain-restricted response KDF PRF (`ohttpRespKdfPrfExperiment`), a
five-hop concrete reduction bound (`ohttpSelectiveSharedExpBinding_succProb_le`), uniform
`n : ℕ`-indexed strict-PPT / strict oracle-PPT certificates for all five explicit reductions, and
a byte-to-bit bridge connecting `CslibFrontier.Crypto.Protocols.OHTTP.Spec`'s `responseSalt`,
`deriveResponseKeys`, `encapsulateResponse`, and `decapsulateResponse` to the word-level binding
oracle and forgery check.
Asymptotic response-layer binding from `PseudorandomFunctionOn` + `NonceCipher.CiphertextIntegrity`
and the defensive missing-`enc`-in-salt counterexample live in
`CslibFrontier.Crypto.Protocols.OHTTP.Binding`.

## Scope and model boundaries

`ohttpSelectiveSharedExpBindingExperiment` and `ohttpSelectiveSharedExpBinding_succProb_le` are an
**intermediate step**, NOT full RFC 9458 Request-Response Binding:

1. **Selective static challenge:** `infoStar` and `honestResp` are fixed statically before key
   generation rather than chosen adaptively by the adversary.
2. **No request ciphertext or joint key schedule:** `OHTTPBindingInput` exposes only
   `(pk, encStar, rnStar, ctHonest)` with no `reqKs` and no challenge request ciphertext `ctReq`.
   Consequently, the KDF hop uses isolated `ohttpExpAsPair expKs` rather than the coupled
   `ohttpCombinedKs reqKs expKs` schedule.
3. **No Gateway `OpenBase` / `E.decaps` oracle (shared-`expSec` cross-request oracle):** the
   experiment discards the Gateway secret key `keys.2` and answers cross-request queries
   `q.enc ≠ encStar` via `ohttpSharedExpBindingCrossOracle`, which reuses the target's own
   `expSec := expKs ss* infoStar` instead of calling `E.decaps keys.2 q.enc`. Consequently, the KEM
   hop uses KEM `IND-CPA` (`KEM.cpaExperiment`) rather than KEM `IND-CCA`.
4. **Concrete bound paired with uniform `n`-indexed PPT certificates:**
   `ohttpSelectiveSharedExpBinding_succProb_le` is a fixed-instance concrete bound (not an
   asymptotic `Negligible` theorem from named asymptotic hardness assumptions). All five explicit
   reductions carry uniform `n : ℕ`-indexed strict-PPT / oracle-PPT certificates (`IsPPTOn` /
   `IsOraclePPT` on unary `n`), avoiding `encUnit`-collapsed constant clocks; in particular,
   `isOraclePPT_ohttpSelectiveBindingSameCiRed` and `isOraclePPT_ohttpSelectiveBindingFreshCiRed`
   directly discharge `NonceCipher.CiphertextIntegrity`.
5. **IKM-keyed / dual-PRF modeling of `HKDF-Extract` and `HKDF-Expand`:**
   `ohttpSelectiveSharedExpBinding_succProb_le` models `respKdf expSec (enc ++ rn)` via
   `ohttpRespKdfPrfExperiment` keyed by the exported secret `expSec` on raw fixed-length salt
   `enc ++ rn`. In RFC 9458 Section 4.4 and `OHTTP.Spec.deriveResponseKeys` (bridged via
   `ohttpSpecWordRespKdf`), `suite.kdf.extract (responseSalt enc responseNonce) secret` places
   `salt` in the HKDF-Extract salt (HMAC-key) slot and `secret` in the IKM (HMAC-message) slot,
   followed by `suite.kdf.expand` under `"key"` and `"nonce"`, while `ohttpExpAsPair` folds
   `hpkeContextExport` (`LabeledExpand`) into `expKs`. Discharging `ohttpRespKdfPrfExperiment` for
   RFC 5869 HKDF therefore relies on the IKM-keyed (dual-PRF) security of `HKDF-Extract` composed
   with `HKDF-Expand` rather than the standard salt-keyed extractor direction.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingInput`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingQuery`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPBindingForgery`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSharedExpBindingCrossOracle`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveSharedExpBindingExperiment`: selective,
  shared-exporter-secret, no-`ctReq`, no-decapsulation-oracle intermediate binding game and
  cross-request oracle.
* `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingExpKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveBindingFreshCiRed`: explicit reductions for all five
  hops of the intermediate step.
* `Cslib.Crypto.Protocols.OHTTP.ohttpSpecWordRespKdf`: byte-to-bit word adapter
  matching `OHTTP.Spec.deriveResponseKeys` over raw salts `enc ++ response_nonce`.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.ohttpSelectiveSharedExpBinding_succProb_le`: intermediate five-hop
  concrete bound for `ohttpSelectiveSharedExpBindingExperiment`.
* `Cslib.Crypto.Protocols.OHTTP.isPPTOn_ohttpSelectiveBindingKemRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpSelectiveBindingExpKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpSelectiveBindingRespKdfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpSelectiveBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpSelectiveBindingFreshCiRed`: uniform `n`-indexed
  strict-PPT / oracle-PPT certificates for all five reductions (the two CI certificates directly
  discharge `NonceCipher.CiphertextIntegrity`).
* `Cslib.Crypto.Protocols.OHTTP.ohttpSpecWordRespKdf_length_le`,
  `Cslib.Crypto.Protocols.OHTTP.bytesToBitsBE_responseSalt_injective_of_length_eq`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSpecWordRespKdf_deriveResponseKeys`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpSharedExpBindingCrossOracle_spec_bridge`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBinding_decapsulateResponse_spec_bridge`: byte-to-bit bridge
  theorems linking `OHTTP.Spec` (`responseSalt`, `deriveResponseKeys`, `encapsulateResponse`,
  `decapsulateResponse`) to word-level response binding.

## References

* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.4, 6,
  and 7.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4 and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.HPKE Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Intermediate selective shared-exporter-secret binding game and reductions -/

/-- Public input handed to an adversary in `ohttpSelectiveSharedExpBindingExperiment`: Gateway
public key `pk`, target request encapsulation `encStar`, honest target response nonce `rnStar`, and
honest response ciphertext `ctHonest`. Does not include the challenge request ciphertext `ctReq`. -/
structure OHTTPBindingInput where
  /-- Gateway public key `pk`. -/
  pk : List Bool
  /-- Target request encapsulation `enc*`. -/
  encStar : List Bool
  /-- Target honest response nonce `rn*`. -/
  rnStar : List Bool
  /-- Target honest response ciphertext `ctHonest`. -/
  ctHonest : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPBindingInput`. -/
enc_structure encOHTTPBindingInput : OHTTPBindingInput where
  pk : encBits, encStar : encBits, rnStar : encBits, ctHonest : encBits

/-- Cross-request response oracle query `(enc, rn, resp)` in Request-Response Binding. -/
structure OHTTPBindingQuery where
  /-- Request encapsulation `enc'` (must differ from target `enc*`). -/
  enc : List Bool
  /-- Response nonce `rn'`. -/
  rn : List Bool
  /-- Response plaintext `resp'`. -/
  resp : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding and total decoder of `OHTTPBindingQuery`. -/
dec_structure encOHTTPBindingQuery decOHTTPBindingQuery : OHTTPBindingQuery where
  enc : Decoder.bits, rn : Decoder.bits, resp : Decoder.bits

/-- Candidate response forgery `(rn, ct)` targeting the request `enc*`. -/
structure OHTTPBindingForgery where
  /-- Candidate response nonce `rn`. -/
  rn : List Bool
  /-- Candidate response AEAD ciphertext `ct`. -/
  ct : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `OHTTPBindingForgery`. -/
enc_structure encOHTTPBindingForgery : OHTTPBindingForgery where
  rn : encBits, ct : encBits

/-- Shared-exporter-secret cross-request response oracle for the intermediate binding step: on a
query `(enc', rn', resp')` with `enc'.length = encLen`, `rn'.length = rnLen`, `enc' ≠ encStar`,
and `validResp resp' = true`, derives response keys from the target's shared `expSec` (without
calling `E.decaps`) and the raw fixed-length RFC 9458 salt `enc' ++ rn'`, returning
`some (aead.encrypt k resp' [] n)`. -/
@[expose] def ohttpSharedExpBindingCrossOracle
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (encLen rnLen : ℕ) (validResp : List Bool → Bool) (expSec encStar : List Bool)
    (req : Unit × List Bool) : List Bool :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc.length == encLen && q.rn.length == rnLen && q.enc != encStar &&
      validResp q.resp then
    let kn := respKdf expSec (q.enc ++ q.rn)
    encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2))
  else
    []

/-- **Intermediate selective, shared-exporter-secret binding experiment** (step after RFC 9458; not
full RFC 9458 Request-Response Binding): with static `(infoStar, honestResp)` and fixed lengths
`(encLen, rnLen)`, generates `(pk, sk)`, discards `sk` (no `OpenBase` or `E.decaps` oracle),
encapsulates `(enc*, ss*)` with no `ctReq`, derives `expSec := expKs ss* infoStar`, computes
`ctHonest` at raw salt `enc* ++ rn*`, answers cross-request queries `enc' ≠ enc*` of exact length
`(encLen, rnLen)` under the target's shared `expSec` via `ohttpSharedExpBindingCrossOracle`, and
accepts `some cand` iff `cand.rn.length = rnLen`, `(cand.rn, cand.ct) ≠ (rn*, ctHonest)`, and
`cand.ct` decrypts under `respKdf expSec (enc* ++ cand.rn)`. -/
@[expose] noncomputable def ohttpSelectiveSharedExpBindingExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (encLen rnLen : ℕ) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let expSec := expKs encOut.2 infoStar
  let rnStar ← sampleRN
  let respKN := respKdf expSec (encOut.1 ++ rnStar)
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpSharedExpBindingCrossOracle respKdf aead encLen rnLen validResp expSec encOut.1 req)
  match out with
  | none => return false
  | some cand =>
    if cand.rn.length == rnLen && (cand.rn, cand.ct) != (rnStar, ctHonest) then
      let kn := respKdf expSec (encOut.1 ++ cand.rn)
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome
    else
      return false

/-- **Explicit KEM `IND-CPA` reduction** for `ohttpSelectiveSharedExpBindingExperiment`: embeds
`ch = (pk, enc*, ss)` into exporter derivation and runs `ohttpSharedExpBindingCrossOracle` and the
forgery check over raw fixed-length salts `enc ++ rn`. -/
noncomputable def ohttpSelectiveBindingKemRed
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (encLen rnLen : ℕ) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) : ProbComp Bool := do
  let expSec := expKs ch.key infoStar
  let rnStar ← sampleRN
  let respKN := respKdf expSec (ch.ct ++ rnStar)
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← (A ⟨ch.pk, ch.ct, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpSharedExpBindingCrossOracle respKdf aead encLen rnLen validResp expSec ch.ct req)
  match out with
  | none => return false
  | some cand =>
    if cand.rn.length == rnLen && (cand.rn, cand.ct) != (rnStar, ctHonest) then
      let kn := respKdf expSec (ch.ct ++ cand.rn)
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome
    else
      return false

/-- Exporter KDF lifted to `List Bool → List Bool → List Bool × List Bool` for
`kdfPrfExperiment`. -/
@[expose] def ohttpExpAsPair (expKs : List Bool → List Bool → List Bool)
    (ss info : List Bool) : List Bool × List Bool :=
  (expKs ss info, [])

/-- Independent exporter sampler lifted to pair form for `kdfPrfExperiment`. -/
@[expose] noncomputable def ohttpSampleExpAsPair (sampleExpSec : ProbComp (List Bool)) :
    ProbComp (List Bool × List Bool) :=
  (fun es => (es, [])) <$> sampleExpSec

/-- **Explicit 1-query HPKE exporter KDF `PRF` reduction** for
`ohttpSelectiveSharedExpBindingExperiment`. -/
noncomputable def ohttpSelectiveBindingExpKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (encLen rnLen : ℕ) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool) (expCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let raw ← List.take expCap <$> ProbOracleComp.query ((), infoStar)
  let expSec := ((Decoder.pair Decoder.bits Decoder.bits).decode raw).1
  let rnStar ← ProbOracleComp.sample sampleRN
  let respKN := respKdf expSec (encOut.1 ++ rnStar)
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← ProbOracleComp.sample ((A ⟨keys.1, encOut.1, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpSharedExpBindingCrossOracle respKdf aead encLen rnLen validResp expSec encOut.1 req))
  match out with
  | none => return false
  | some cand =>
    if cand.rn.length == rnLen && (cand.rn, cand.ct) != (rnStar, ctHonest) then
      let kn := respKdf expSec (encOut.1 ++ cand.rn)
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome
    else
      return false

private def bindingRespKdfHandler
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (encLen rnLen : ℕ) (validResp : List Bool → Bool) (respKnCap : ℕ) (encStar : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc.length == encLen && q.rn.length == rnLen && q.enc != encStar &&
      validResp q.resp then do
    let raw ← List.take respKnCap <$> ProbOracleComp.query ((), q.enc ++ q.rn)
    let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    return encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2))
  else
    pure []

/-- **Explicit domain-restricted response HKDF `PRF` reduction** for
`ohttpSelectiveSharedExpBindingExperiment`: queries the external `ohttpRespKdfPrfExperiment`
oracle exclusively on fixed-length raw salts of length `encLen + rnLen` (`enc* ++ rn*`, admissible
cross-request salts `enc' ++ rn'` with `enc' ≠ enc*`, and valid-length candidate forgery salts
`enc* ++ cand.rn`). -/
noncomputable def ohttpSelectiveBindingRespKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (encLen rnLen : ℕ) (validResp : List Bool → Bool)
    (honestResp : List Bool) (respKnCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let rnStar ← ProbOracleComp.sample sampleRN
  let rawStar ← List.take respKnCap <$> ProbOracleComp.query ((), encOut.1 ++ rnStar)
  let knStar := (Decoder.pair Decoder.bits Decoder.bits).decode rawStar
  let ctHonest := aead.encrypt knStar.1 honestResp [] knStar.2
  let out ← OracleComp.interpret
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (bindingRespKdfHandler aead encLen rnLen validResp respKnCap encOut.1))
    (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩)
  match out with
  | none => return false
  | some cand =>
    if cand.rn.length == rnLen && (cand.rn, cand.ct) != (rnStar, ctHonest) then do
      let rawCand ← List.take respKnCap <$> ProbOracleComp.query ((), encOut.1 ++ cand.rn)
      let knCand := (Decoder.pair Decoder.bits Decoder.bits).decode rawCand
      return (aead.decrypt knCand.1 cand.ct [] knCand.2).isSome
    else
      return false

/-- Local lazy cross-request handler over independent `(sampleRespKey, sampleRespNonce)` keyed by
fixed-length raw salts `q.enc ++ q.rn`. -/
private noncomputable def lazyCrossOracleHandler
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp : List Bool → Bool) (encStar : List Bool) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun cache =>
    let q := decOHTTPBindingQuery.decode req.2
    if q.enc.length == encLen && q.rn.length == rnLen && q.enc != encStar &&
        validResp q.resp then do
      let (raw, cache') ← cachedSamplerOracle (fun _ => true)
        (encProd encBits encBits <$> ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (q.enc ++ q.rn) cache
      let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
      return (encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2)), cache')
    else
      pure ([], cache)

private noncomputable def runLazyCross
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp : List Bool → Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (inp : OHTTPBindingInput) : ProbComp (Option OHTTPBindingForgery) :=
  Prod.fst <$>
    ((A inp).runState
      (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce encLen rnLen validResp
        inp.encStar)).run []

/-- **Explicit 1-query same-nonce `NonceCipher.ciGame` reduction** for
`ohttpSelectiveSharedExpBindingExperiment`: encrypts `honestResp` once via the `INT-CTXT`
encryption oracle at `respNonce*`, simulates cross-request queries locally with independent cached
keys, and outputs `⟨cand.ct, [], respNonce*⟩` when `cand.rn.length = rnLen`, `cand.rn = rn*`, and
`cand.ct ≠ ctHonest`. -/
noncomputable def ohttpSelectiveBindingSameCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp : List Bool → Bool) (honestResp : List Bool) (ctCap : ℕ)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let rnStar ← ProbOracleComp.sample sampleRN
  let respNonce ← ProbOracleComp.sample sampleRespNonce
  let rawCt ← List.take (ctCap + 1) <$>
    ProbOracleComp.query ((), encEncQuery encBits encBits encBits ⟨honestResp, [], respNonce⟩)
  match (Decoder.option Decoder.bits).decode rawCt with
  | none => return none
  | some ctHonest =>
    let out ← ProbOracleComp.sample
      (runLazyCross aead sampleRespKey sampleRespNonce encLen rnLen validResp A
        ⟨keys.1, encOut.1, rnStar, ctHonest⟩)
    match out with
    | none => return none
    | some cand =>
      if cand.rn.length == rnLen && cand.rn == rnStar && cand.ct != ctHonest then
        return some ⟨cand.ct, [], respNonce⟩
      else
        return none

/-- **Explicit 0-query fresh-nonce `NonceCipher.ciGame` reduction** for
`ohttpSelectiveSharedExpBindingExperiment`: generates the honest response locally under independent
`(respKey*, respNonce*)`, simulates cross-request queries locally, and whenever
`cand.rn.length = rnLen` and `cand.rn ≠ rn*`, samples a fresh `respNonceCand` and outputs
`⟨cand.ct, [], respNonceCand⟩` against the external `INT-CTXT` key. -/
noncomputable def ohttpSelectiveBindingFreshCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp : List Bool → Bool) (honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) := do
  let keys ← ProbOracleComp.sample E.keyGen
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let rnStar ← ProbOracleComp.sample sampleRN
  let respKeyStar ← ProbOracleComp.sample sampleRespKey
  let respNonceStar ← ProbOracleComp.sample sampleRespNonce
  let ctHonest := aead.encrypt respKeyStar honestResp [] respNonceStar
  let out ← ProbOracleComp.sample
    (runLazyCross aead sampleRespKey sampleRespNonce encLen rnLen validResp A
      ⟨keys.1, encOut.1, rnStar, ctHonest⟩)
  match out with
  | none => return none
  | some cand =>
    if cand.rn.length == rnLen && cand.rn != rnStar then do
      let respNonceCand ← ProbOracleComp.sample sampleRespNonce
      return some ⟨cand.ct, [], respNonceCand⟩
    else
      return none

/-! ### 2. Concrete 5-hop proof of `ohttpSelectiveSharedExpBinding_succProb_le` -/

private noncomputable def bindingIdealGame
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp : List Bool → Bool) (honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let rnStar ← sampleRN
  let kStar ← sampleRespKey
  let nStar ← sampleRespNonce
  let ctHonest := aead.encrypt kStar honestResp [] nStar
  let out ← runLazyCross aead sampleRespKey sampleRespNonce encLen rnLen validResp A
    ⟨keys.1, encOut.1, rnStar, ctHonest⟩
  match out with
  | none => return false
  | some cand =>
    if cand.rn.length == rnLen && (cand.rn, cand.ct) != (rnStar, ctHonest) then
      if cand.rn == rnStar then
        return (aead.decrypt kStar cand.ct [] nStar).isSome
      else do
        let kCand ← sampleRespKey
        let nCand ← sampleRespNonce
        return (aead.decrypt kCand cand.ct [] nCand).isSome
    else
      return false

private theorem eval_ohttpBindingKemRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (encLen rnLen : ℕ) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (E.cpaExperiment sampleSS
        (ohttpSelectiveBindingKemRed expKs respKdf aead sampleRN encLen rnLen validResp infoStar
          honestResp A) false) =
      ProbComp.eval (ohttpSelectiveSharedExpBindingExperiment E expKs respKdf aead sampleRN
        encLen rnLen validResp infoStar honestResp A) := by
  simp [KEM.cpaExperiment, ohttpSelectiveBindingKemRed, ohttpSelectiveSharedExpBindingExperiment,
    pmf_norm]

private theorem eval_ohttpBindingExpKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS sampleExpSec : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp : List Bool → Bool) (infoStar honestResp : List Bool) {expCap respKnCap : ℕ}
    (hEncLen : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (E.encaps keys.1)).support, encOut.1.length = encLen)
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hExpCap : ∀ ss, (encProd encBits encBits (expKs ss infoStar, [])).length ≤ expCap)
    (hExpSupp : ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (es, [])).length ≤ expCap)
    (hRespKnCap : ∀ es salt, salt.length = encLen + rnLen →
      (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (bit : Bool) :
    ProbComp.eval (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS
        (ohttpSampleExpAsPair sampleExpSec)
        (ohttpSelectiveBindingExpKdfRed E respKdf aead sampleRN encLen rnLen validResp infoStar
          honestResp expCap A) bit) =
      ProbComp.eval (if bit then
        ohttpRespKdfPrfExperiment (fun salt => salt.length == encLen + rnLen) respKdf sampleExpSec
          (ohttpSampleRespKN sampleRespKey sampleRespNonce)
          (ohttpSelectiveBindingRespKdfRed E aead sampleRN encLen rnLen validResp honestResp
            respKnCap A) false
      else
        E.cpaExperiment sampleSS
          (ohttpSelectiveBindingKemRed expKs respKdf aead sampleRN encLen rnLen validResp infoStar
            honestResp A) true) := by
  cases bit
  · simp only [kdfPrfExperiment, ohttpExpAsPair, ohttpSelectiveBindingExpKdfRed, KEM.cpaExperiment,
      ohttpSelectiveBindingKemRed, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    pmf_swap with keys encOut ss
    have htake := List.take_of_length_le (hExpCap ss)
    simp only [htake, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    peel_binds rnStar out
    cases out with
    | none => simp [runWith_norm]
    | some cand =>
      dsimp only
      split_ifs <;> simp [runWith_norm]
  · simp only [kdfPrfExperiment, ohttpRespKdfPrfExperiment, ohttpSampleExpAsPair,
      ohttpSelectiveBindingExpKdfRed, ohttpSelectiveBindingRespKdfRed, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.eval_runState, eval_cachedSamplerOracle, cachedDistOracle,
      Cslib.memoize, List.lookup_nil, runWith_norm, pmf_norm]
    pmf_hoist (ProbComp.eval sampleExpSec)
    peel_binds es keys encOut
    have heLen : encOut.1.length = encLen := hEncLen keys keys_mem encOut encOut_mem
    have htakeExp := List.take_of_length_le (hExpSupp es es_mem)
    simp only [htakeExp, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    peel_binds rnStar
    have hrLen : rnStar.length = rnLen := hRnLen rnStar rnStar_mem
    have hstarLen : (encOut.1 ++ rnStar).length = encLen + rnLen := by simp [heLen, hrLen]
    have htakeStar := List.take_of_length_le (hRespKnCap es (encOut.1 ++ rnStar) hstarLen)
    simp only [hstarLen, beq_self_eq_true, ↓reduceIte, htakeStar,
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    congr 1
    · congr 2
      funext req
      dsimp only [bindingRespKdfHandler, ohttpSharedExpBindingCrossOracle]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hqLen : ((decOHTTPBindingQuery.decode req.2).enc ++
            (decOHTTPBindingQuery.decode req.2).rn).length = encLen + rnLen := by
          simp [hcond.1.1.1, hcond.1.1.2]
        have htakeQ := List.take_of_length_le (hRespKnCap es _ hqLen)
        simp only [runWith_norm, pmf_norm, hqLen, beq_self_eq_true, ↓reduceIte, htakeQ,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      · simp [runWith_norm, pmf_norm]
    · funext out
      cases out with
      | none => simp [runWith_norm]
      | some cand =>
        dsimp only
        split_ifs with hcond
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hcLen : (encOut.1 ++ cand.rn).length = encLen + rnLen := by simp [heLen, hcond.1]
          have htakeC := List.take_of_length_le (hRespKnCap es _ hcLen)
          simp only [runWith_norm, pmf_norm, hcLen, beq_self_eq_true, ↓reduceIte, htakeC,
            (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        · simp [runWith_norm]

private theorem lazyCross_cache_inv
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRespKey sampleRespNonce : ProbComp (List Bool)} {encLen rnLen : ℕ}
    {validResp : List Bool → Bool} {respKnCap : ℕ}
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    {encStar : List Bool} (heLen : encStar.length = encLen) (req : Unit × List Bool)
    (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length ≤ respKnCap)
    (a : List Bool) (cache' : List (List Bool × List Bool))
    (hmem : (a, cache') ∈ (ProbComp.eval (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce
      encLen rnLen validResp encStar req cache)).support) :
    ∀ e ∈ cache', (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length ≤ respKnCap := by
  dsimp only [lazyCrossOracleHandler] at hmem
  split_ifs at hmem with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    have hqLen : (decOHTTPBindingQuery.decode req.2).enc.length = encLen := hcond.1.1.1
    have hne : (decOHTTPBindingQuery.decode req.2).enc ≠ encStar := hcond.1.2
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_cachedSamplerOracle, cachedDistOracle,
      ↓reduceIte, Cslib.memoize, ohttpSampleRespKN, ProbComp.eval_map, pmf_norm] at hmem
    cases hcl : cache.lookup ((decOHTTPBindingQuery.decode req.2).enc ++
        (decOHTTPBindingQuery.decode req.2).rn) with
    | some w =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem
      exact hinv
    | none =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem with ⟨k, hk, n, hn, _, rfl⟩
      exact List.forall_mem_cons.mpr
        ⟨⟨fun rn heq => hne (List.append_inj heq (hqLen.trans heLen.symm)).1,
          hRespKnSupp k hk n hn⟩, hinv⟩
  · simp only [ProbComp.eval_pure] at hmem
    supp_cases hmem
    exact hinv

private theorem lazyCross_handler_bisim
    {aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleRespKey sampleRespNonce : ProbComp (List Bool)} {encLen rnLen : ℕ}
    {validResp : List Bool → Bool} {respKnCap : ℕ}
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    {encStar rnStar wStar : List Bool} (heLen : encStar.length = encLen) (req : Unit × List Bool)
    (cache : List (List Bool × List Bool))
    (hcap : ∀ e ∈ cache, e.2.length ≤ respKnCap) :
    (ProbComp.eval (lazyCrossOracleHandler aead sampleRespKey sampleRespNonce encLen rnLen
      validResp encStar req cache)).map
        (fun p => (p.1, p.2 ++ [(encStar ++ rnStar, wStar)])) =
    ProbOracleComp.runWith
      (fun r s => cachedDistOracle (fun salt => salt.length == encLen + rnLen)
        (ProbComp.eval (encProd encBits encBits <$>
          ohttpSampleRespKN sampleRespKey sampleRespNonce)) r.2 s)
      (bindingRespKdfHandler aead encLen rnLen validResp respKnCap encStar req)
      (cache ++ [(encStar ++ rnStar, wStar)]) := by
  dsimp only [lazyCrossOracleHandler, bindingRespKdfHandler]
  rcases hq : decOHTTPBindingQuery.decode req.2 with ⟨qe, qr, qm⟩
  split_ifs with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    have hsaltNe : (qe ++ qr == encStar ++ rnStar) = false :=
      beq_eq_false_iff_ne.mpr fun heq =>
        hcond.1.2 (List.append_inj heq (hcond.1.1.1.trans heLen.symm)).1
    simp only [runWith_norm, eval_cachedSamplerOracle, cachedDistOracle, List.length_append,
      hcond.1.1.1, hcond.1.1.2, beq_self_eq_true, ↓reduceIte, Cslib.memoize, ohttpSampleRespKN,
      List.lookup_append, List.lookup, hsaltNe, Option.or_none, ProbComp.eval_map,
      ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    cases hcl : cache.lookup (qe ++ qr) with
    | some w => simp [List.take_of_length_le (hcap _ (List.mem_of_lookup_eq_some hcl))]
    | none =>
      simp only [pmf_norm, List.cons_append]
      peel_binds k n
      rw [List.take_of_length_le (hRespKnSupp k k_mem n n_mem)]
  · simp [runWith_norm]

private theorem eval_ohttpBindingRespKdfRed_true
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleExpSec : ProbComp (List Bool))
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp : List Bool → Bool) (honestResp : List Bool) {respKnCap : ℕ}
    (hEncLen : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (E.encaps keys.1)).support, encOut.1.length = encLen)
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (ohttpRespKdfPrfExperiment (fun salt => salt.length == encLen + rnLen) respKdf
        sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
        (ohttpSelectiveBindingRespKdfRed E aead sampleRN encLen rnLen validResp honestResp
          respKnCap A) true) =
      ProbComp.eval (bindingIdealGame E aead sampleRN sampleRespKey sampleRespNonce encLen rnLen
        validResp honestResp A) := by
  simp only [ohttpRespKdfPrfExperiment, ohttpSelectiveBindingRespKdfRed, bindingIdealGame,
    runLazyCross, ohttpSampleRespKN, ↓reduceIte, ProbOracleComp.eval_runState,
    eval_cachedSamplerOracle, cachedDistOracle, Cslib.memoize, List.lookup_nil, runWith_norm,
    pmf_norm]
  peel_binds keys encOut rnStar
  have heLen := hEncLen keys keys_mem encOut encOut_mem
  simp only [List.length_append, heLen, hRnLen rnStar rnStar_mem, beq_self_eq_true, ↓reduceIte,
    pmf_norm]
  peel_binds kStar nStar
  simp only [List.take_of_length_le (hRespKnSupp kStar kStar_mem nStar nStar_mem),
    (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  let wStar := encProd encBits encBits (kStar, nStar)
  let inv : List (List Bool × List Bool) → Prop :=
    fun c => ∀ e ∈ c, (∀ rn, e.1 ≠ encOut.1 ++ rn) ∧ e.2.length ≤ respKnCap
  have hbisim := ProbOracleComp.runWith_map_state_of_invariant _ _
    (fun c => c ++ [(encOut.1 ++ rnStar, wStar)]) inv
    (lazyCross_cache_inv (aead := aead) (rnLen := rnLen) (validResp := validResp) hRespKnSupp heLen)
    (fun req c hinv => lazyCross_handler_bisim (aead := aead) (rnLen := rnLen)
      (validResp := validResp) hRespKnSupp heLen req c fun e he => (hinv e he).2)
    (A ⟨keys.1, encOut.1, rnStar, aead.encrypt kStar honestResp [] nStar⟩) [] (by simp [inv])
  simp only [List.nil_append, cachedDistOracle, Cslib.memoize, ohttpSampleRespKN,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm] at hbisim
  rw [← hbisim, PMF.bind_map]
  peel_binds res
  rcases res with ⟨candOpt, c⟩
  have hresInv : inv c := ProbOracleComp.runWith_invariant _ inv
    (lazyCross_cache_inv (rnLen := rnLen) hRespKnSupp heLen) _ [] (by simp [inv]) candOpt c res_mem
  cases candOpt with
  | none => simp [runWith_norm, pmf_norm]
  | some cand =>
    have hnone := List.lookup_eq_none_of_forall_ne fun e he => (hresInv e he).1 cand.rn
    dsimp only [Function.comp_def]
    split_ifs with hcond hSame
    · rw [eq_of_beq hSame] at hnone
      simp only [runWith_norm, pmf_norm, eq_of_beq hSame, List.length_append, heLen,
        hRnLen rnStar rnStar_mem, beq_self_eq_true, ↓reduceIte, List.lookup_append, hnone,
        List.lookup, Option.none_or, wStar,
        List.take_of_length_le (hRespKnSupp kStar kStar_mem nStar nStar_mem),
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      simp only [runWith_norm, pmf_norm, List.length_append, heLen, hcond.1, beq_self_eq_true,
        ↓reduceIte, List.lookup_append, hnone, List.lookup, Option.none_or,
        beq_eq_false_iff_ne.mpr fun h => hSame (beq_iff_eq.mpr (List.append_cancel_left h))]
      peel_binds kC nC
      simp only [List.take_of_length_le (hRespKnSupp kC kC_mem nC nC_mem),
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    · simp [runWith_norm, pmf_norm]

private theorem eval_ohttpBindingSameCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp validRespNonce : List Bool → Bool) (honestResp : List Bool) {ctCap : ℕ}
    (hHonestValid : validResp honestResp = true)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtCap : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ n,
      (aead.encrypt k honestResp [] n).length ≤ ctCap)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpSelectiveBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce encLen rnLen
          validResp honestResp ctCap A)) =
      (ProbComp.eval E.keyGen).bind fun keys =>
      (ProbComp.eval (E.encaps keys.1)).bind fun encOut =>
      (ProbComp.eval sampleRN).bind fun rnStar =>
      (ProbComp.eval sampleRespKey).bind fun kStar =>
      (ProbComp.eval sampleRespNonce).bind fun nStar =>
      let ctHonest := aead.encrypt kStar honestResp [] nStar
      (ProbComp.eval (runLazyCross aead sampleRespKey sampleRespNonce encLen rnLen validResp A
        ⟨keys.1, encOut.1, rnStar, ctHonest⟩)).bind fun out =>
      PMF.pure (match out with
        | none => false
        | some cand =>
          cand.rn.length == rnLen && cand.rn == rnStar && cand.ct != ctHonest &&
            (aead.decrypt kStar cand.ct [] nStar).isSome) := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpSelectiveBindingSameCiRed, runWith_norm, pmf_norm]
  pmf_swap with keys encOut rnStar
  peel_binds kStar nStar
  rw [encQueryCodec.functionOracle_stateT_of_some _
    ((encQueryCodec.decodeQuery_eq_some_iff
      ((), encEncQuery encBits encBits encBits ⟨honestResp, [], nStar⟩)
      ⟨honestResp, [], nStar⟩).mpr rfl)]
  have htake := take_encSilentOption_some_of_le (hCtCap kStar kStar_mem nStar)
  simp only [NonceCipher.intCtxtOracle, hHonestValid, hRNValid nStar nStar_mem, List.not_mem_nil,
    not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte, encQueryCodec, pmf_norm, htake,
    (Decoder.option Decoder.bits).decode_enc, runWith_norm]
  peel_binds out
  cases out with
  | none => simp [runWith_norm]
  | some cand =>
    by_cases h1 : cand.rn.length == rnLen && cand.rn == rnStar &&
        cand.ct != aead.encrypt kStar honestResp [] nStar
    · simp [h1, hRNValid nStar nStar_mem, bne_iff_ne.mp ((Bool.and_eq_true _ _).mp h1).2,
        runWith_norm]
    · simp [h1, runWith_norm]

private theorem eval_ohttpBindingFreshCiRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp validRespNonce : List Bool → Bool) (honestResp : List Bool)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpSelectiveBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce encLen rnLen
          validResp honestResp A)) =
      (ProbComp.eval E.keyGen).bind fun keys =>
      (ProbComp.eval (E.encaps keys.1)).bind fun encOut =>
      (ProbComp.eval sampleRN).bind fun rnStar =>
      (ProbComp.eval sampleRespKey).bind fun kStar =>
      (ProbComp.eval sampleRespNonce).bind fun nStar =>
      let ctHonest := aead.encrypt kStar honestResp [] nStar
      (ProbComp.eval (runLazyCross aead sampleRespKey sampleRespNonce encLen rnLen validResp A
        ⟨keys.1, encOut.1, rnStar, ctHonest⟩)).bind fun out =>
      match out with
      | none => PMF.pure false
      | some cand =>
        if cand.rn.length == rnLen && cand.rn != rnStar then
          (ProbComp.eval sampleRespKey).bind fun kCand =>
          (ProbComp.eval sampleRespNonce).bind fun nCand =>
            PMF.pure (aead.decrypt kCand cand.ct [] nCand).isSome
        else
          PMF.pure false := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpSelectiveBindingFreshCiRed, runWith_norm, pmf_norm]
  pmf_swap with keys encOut rnStar
  conv_lhs => rw [PMF.bind_comm]
  peel_binds kStar
  pmf_swap with nStar out
  cases out with
  | none => simp [PMF.bind_const]
  | some cand =>
    by_cases hne : cand.rn.length == rnLen && cand.rn != rnStar
    · simp only [hne, ↓reduceIte, runWith_norm, pmf_norm]
      peel_binds kCand nCand
      simp [hRNValid nCand nCand_mem]
    · simp [hne, PMF.bind_const]

/-- **Intermediate 5-hop concrete selective, shared-exporter-secret binding bound** (step after
RFC 9458; not full RFC 9458 Request-Response Binding: static `(infoStar, honestResp)`, no
`reqKs`/`ctReq`, no Gateway `OpenBase` or `E.decaps` oracle, shared `expSec` cross-request oracle):
over raw fixed-length salts `salt = enc ++ rn` of length `encLen + rnLen`, bounds the forgery
probability in `ohttpSelectiveSharedExpBindingExperiment` by:
1. KEM `IND-CPA` advantage of `ohttpSelectiveBindingKemRed`
2. `+` isolated HPKE exporter KDF-PRF advantage of `ohttpSelectiveBindingExpKdfRed`
3. `+` domain-restricted response HKDF-PRF advantage (`ohttpRespKdfPrfExperiment`) of
   `ohttpSelectiveBindingRespKdfRed` on `salt.length = encLen + rnLen`
4. `+` 1-query same-nonce AEAD `INT-CTXT` forging probability of `ohttpSelectiveBindingSameCiRed`
5. `+` 0-query fresh-nonce AEAD `INT-CTXT` forging probability of
   `ohttpSelectiveBindingFreshCiRed`. -/
theorem ohttpSelectiveSharedExpBinding_succProb_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS sampleExpSec : ProbComp (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ProbComp (List Bool)) (encLen rnLen : ℕ)
    (validResp validRespNonce : List Bool → Bool) (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    {expCap respKnCap ctCap : ℕ}
    (hEncLen : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (E.encaps keys.1)).support, encOut.1.length = encLen)
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hExpCap : ∀ ss, (encProd encBits encBits (expKs ss infoStar, [])).length ≤ expCap)
    (hExpSupp : ∀ es ∈ (ProbComp.eval sampleExpSec).support,
      (encProd encBits encBits (es, [])).length ≤ expCap)
    (hRespKnCap : ∀ es salt, salt.length = encLen + rnLen →
      (encProd encBits encBits (respKdf es salt)).length ≤ respKnCap)
    (hRespKnSupp : ∀ k ∈ (ProbComp.eval sampleRespKey).support,
      ∀ n ∈ (ProbComp.eval sampleRespNonce).support,
      (encProd encBits encBits (k, n)).length ≤ respKnCap)
    (hHonestValid : validResp honestResp = true)
    (hRNValid : ∀ n ∈ (ProbComp.eval sampleRespNonce).support, validRespNonce n = true)
    (hCtCap : ∀ k ∈ (ProbComp.eval sampleRespKey).support, ∀ n,
      (aead.encrypt k honestResp [] n).length ≤ ctCap) :
    Game.succProbability (ProbComp.eval (ohttpSelectiveSharedExpBindingExperiment E expKs respKdf
        aead sampleRN encLen rnLen validResp infoStar honestResp A)) ≤
      Experiment.advantage
          (E.cpaExperiment sampleSS
            (ohttpSelectiveBindingKemRed expKs respKdf aead sampleRN encLen rnLen validResp
              infoStar honestResp A) false)
          (E.cpaExperiment sampleSS
            (ohttpSelectiveBindingKemRed expKs respKdf aead sampleRN encLen rnLen validResp
              infoStar honestResp A) true) +
        Experiment.advantage
          (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
            (ohttpSelectiveBindingExpKdfRed E respKdf aead sampleRN encLen rnLen validResp infoStar
              honestResp expCap A) false)
          (kdfPrfExperiment (ohttpExpAsPair expKs) sampleSS (ohttpSampleExpAsPair sampleExpSec)
            (ohttpSelectiveBindingExpKdfRed E respKdf aead sampleRN encLen rnLen validResp infoStar
              honestResp expCap A) true) +
        Experiment.advantage
          (ohttpRespKdfPrfExperiment (fun salt => salt.length == encLen + rnLen) respKdf
            sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpSelectiveBindingRespKdfRed E aead sampleRN encLen rnLen validResp honestResp
              respKnCap A) false)
          (ohttpRespKdfPrfExperiment (fun salt => salt.length == encLen + rnLen) respKdf
            sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
            (ohttpSelectiveBindingRespKdfRed E aead sampleRN encLen rnLen validResp honestResp
              respKnCap A) true) +
        Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
          (ohttpSelectiveBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce encLen
            rnLen validResp honestResp ctCap A))) +
        Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
          (ohttpSelectiveBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce encLen
            rnLen validResp honestResp A))) := by
  let g0 := ProbComp.eval (ohttpSelectiveSharedExpBindingExperiment E expKs respKdf aead sampleRN
    encLen rnLen validResp infoStar honestResp A)
  let g1 := ProbComp.eval (E.cpaExperiment sampleSS (ohttpSelectiveBindingKemRed expKs respKdf aead
    sampleRN encLen rnLen validResp infoStar honestResp A) true)
  let g2 := ProbComp.eval (ohttpRespKdfPrfExperiment (fun salt => salt.length == encLen + rnLen)
    respKdf sampleExpSec (ohttpSampleRespKN sampleRespKey sampleRespNonce)
    (ohttpSelectiveBindingRespKdfRed E aead sampleRN encLen rnLen validResp honestResp respKnCap A)
    false)
  let g3 := ProbComp.eval (bindingIdealGame E aead sampleRN sampleRespKey sampleRespNonce encLen
    rnLen validResp honestResp A)
  have hIdealLe : Game.succProbability g3 ≤
      Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpSelectiveBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce encLen rnLen
          validResp honestResp ctCap A))) +
      Game.succProbability (ProbComp.eval (aead.ciGame sampleRespKey validResp validRespNonce
        (ohttpSelectiveBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce encLen rnLen
          validResp honestResp A))) := by
    rw [eval_ohttpBindingSameCiRed E aead sampleRN sampleRespKey sampleRespNonce encLen rnLen
        validResp validRespNonce honestResp hHonestValid hRNValid hCtCap A,
      eval_ohttpBindingFreshCiRed E aead sampleRN sampleRespKey sampleRespNonce encLen rnLen
        validResp validRespNonce honestResp hRNValid A]
    simp only [g3, bindingIdealGame, ProbComp.eval_bind]
    refine Game.succProbability_bind_le_add_on_support _ fun keys _ =>
      Game.succProbability_bind_le_add_on_support _ fun encOut _ =>
      Game.succProbability_bind_le_add_on_support _ fun rnStar _ =>
      Game.succProbability_bind_le_add_on_support _ fun kStar _ =>
      Game.succProbability_bind_le_add_on_support _ fun nStar _ =>
      Game.succProbability_bind_le_add_on_support _ fun out _ => ?_
    cases out with
    | none => simp
    | some cand =>
      by_cases hLen : cand.rn.length = rnLen
      · by_cases hSame : cand.rn = rnStar
        · rw [hSame] at hLen
          by_cases hCt : cand.ct = aead.encrypt kStar honestResp [] nStar
          · simp [hSame, hCt, Game.succProbability_pure_false]
          · simp [hLen, hSame, hCt, bne_iff_ne.mpr hCt, Game.succProbability_pure_false]
        · simp [hLen, hSame, PMF.map, Function.comp_def]
      · simp [hLen, Game.succProbability_pure_false]
  simp only [Experiment.advantage, eval_ohttpBindingKemRed E sampleSS expKs respKdf aead
      sampleRN encLen rnLen validResp infoStar honestResp A,
    eval_ohttpBindingExpKdfRed E sampleSS sampleExpSec expKs respKdf aead sampleRN
      sampleRespKey sampleRespNonce encLen rnLen validResp infoStar honestResp hEncLen hRnLen
      hExpCap hExpSupp hRespKnCap A false,
    eval_ohttpBindingExpKdfRed E sampleSS sampleExpSec expKs respKdf aead sampleRN
      sampleRespKey sampleRespNonce encLen rnLen validResp infoStar honestResp hEncLen hRnLen
      hExpCap hExpSupp hRespKnCap A true,
    eval_ohttpBindingRespKdfRed_true E sampleExpSec respKdf aead sampleRN sampleRespKey
      sampleRespNonce encLen rnLen validResp honestResp hEncLen hRnLen hRespKnSupp A,
    Bool.false_eq_true, ↓reduceIte]
  refine ((Game.succProbability_le_add_of_advantage_le (g₀ := g0) (g₁ := g1) le_rfl).trans
    (add_le_add ((Game.succProbability_le_add_of_advantage_le (g₀ := g1) (g₁ := g2) le_rfl).trans
      (add_le_add ((Game.succProbability_le_add_of_advantage_le (g₀ := g2) (g₁ := g3) le_rfl).trans
        (add_le_add hIdealLe le_rfl)) le_rfl)) le_rfl)).trans_eq ?_
  dsimp only [g0, g1, g2, g3]
  ring

/-! ### 3. Uniform `n`-indexed strict-PPT and strict oracle-PPT certificates -/

private theorem ohttpSharedExpBindingCrossOracle_polyTime
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (encLen rnLen : ℕ → ℕ) (validResp : ℕ → List Bool → Bool)
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        ohttpSharedExpBindingCrossOracle (respKdf p.1.1) (aead p.1.1) (encLen p.1.1) (rnLen p.1.1)
          (validResp p.1.1) p.1.2.1 p.1.2.2 p.2)
      (encProd (encKeyedInput encBits) (encProd encUnit encBits)) encBits := by
  unfold ohttpSharedExpBindingCrossOracle
  realize_ppt

private theorem isPPTOn_runLazyCross
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (encLen rnLen : ℕ → ℕ) (validResp : ℕ → List Bool → Bool)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsPPTOn (encProd encUnary encOHTTPBindingInput) (encSilentOption encOHTTPBindingForgery)
      (fun p => runLazyCross (aead p.1) (sampleRespKey p.1) (sampleRespNonce p.1)
        (encLen p.1) (rnLen p.1) (validResp p.1) (A p.1) p.2) := by
  have hSampleKN : IsPPTOn encUnary encBits
      (fun n => encProd encBits encBits <$>
        ohttpSampleRespKN (sampleRespKey n) (sampleRespNonce n)) := by
    unfold ohttpSampleRespKN
    realize_ppt
  obtain ⟨cKN, dKN, hKNLen⟩ := hSampleKN.length_le
  unfold runLazyCross
  refine (hA.run_interpret_preprocess_of_cons_le
    (input := encProd encUnary encOHTTPBindingInput) (operationEncoding := encUnit)
    (entryEncoding := encProd encBits encBits)
    (handler := fun p req cache =>
      lazyCrossOracleHandler (aead p.1) (sampleRespKey p.1) (sampleRespNonce p.1)
        (encLen p.1) (rnLen p.1) (validResp p.1) p.2.encStar req cache)
    (prepare := id) (entryBound := fun p w => 4 * w.length + 2 + cKN * (p.1 + 1) ^ dKN)
    (by realize_ppt)
    (by
      dsimp only [encHandlerCall]
      unfold lazyCrossOracleHandler
      realize_ppt)
    (.const []) (by growth_poly) ?_).map (.fst (encSilentOption encOHTTPBindingForgery) _)
  intro p req cache result hres
  dsimp only [lazyCrossOracleHandler] at hres
  split_ifs at hres with hcond
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hres
    supp_cases hres with ⟨res, hmemC, rfl⟩
    rcases cachedSamplerOracle_cache_of_mem_support hmemC with heq | ⟨_, hfresh, heq⟩
    · exact Or.inl heq
    · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
        hfresh, pmf_norm] at hmemC
      supp_cases hmemC with ⟨kn, hkn, rfl⟩
      set w := encProd encBits encBits kn
      set q := decOHTTPBindingQuery.decode req.2
      refine Or.inr ⟨(q.enc ++ q.rn, w), rfl, ?_⟩
      have hqEnc : q.enc.length ≤ req.2.length := Cslib.Encoding.length_undelimit_le _
      have hqRn : q.rn.length ≤ req.2.length :=
        (Cslib.Encoding.length_undelimit_le _).trans (Cslib.Encoding.length_dropDelimited_le _)
      have hwLe : w.length ≤ cKN * (p.1 + 1) ^ dKN := by
        simpa [encBits_apply, encUnary_apply] using hKNLen p.1 w
          ((ProbComp.eval_map _ _).symm ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨kn, hkn, rfl⟩)
      enc_len [hqEnc, hqRn, hwLe]
  · supp_cases hres
    exact Or.inl rfl

private theorem isPPTOn_ohttpSharedExpBindingCrossRun
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (encLen rnLen : ℕ → ℕ) (validResp : ℕ → List Bool → Bool)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hRespKdf : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsPPTOn (encProd (encProd (encProd encUnary encOHTTPBindingInput) encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : ((ℕ × OHTTPBindingInput) × List Bool) × List Bool =>
        (A p.1.1.1 p.1.1.2).run fun req =>
          pure (ohttpSharedExpBindingCrossOracle (respKdf p.1.1.1) (aead p.1.1.1)
            (encLen p.1.1.1) (rnLen p.1.1.1) (validResp p.1.1.1) p.1.2 p.2 req)) :=
  hA.isPPTOn_run
    (input := encProd (encProd (encProd encUnary encOHTTPBindingInput) encBits) encBits)
    (operationEncoding := encUnit) (prepare := fun p => p.1.1) (by realize_ppt)
    ((ohttpSharedExpBindingCrossOracle_polyTime respKdf aead encLen rnLen validResp hRespKdf hEnc
      hEncLen hRnLen hValidResp).comp
      (g := fun p : (((ℕ × OHTTPBindingInput) × List Bool) × List Bool) × (Unit × List Bool) =>
        ((p.1.1.1.1, p.1.1.2, p.1.2), p.2)) (by realize_ppt)).isPPTOn

/-- **Uniform strict-PPT certificate for `ohttpSelectiveBindingKemRed`** over an `n : ℕ`-indexed
primitive, static challenge schedule, and adversary family. -/
theorem isPPTOn_ohttpSelectiveBindingKemRed
    (expKs : ℕ → List Bool → List Bool → List Bool)
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (encLen rnLen : ℕ → ℕ)
    (validResp : ℕ → List Bool → Bool) (infoStar honestResp : ℕ → List Bool)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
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
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hInfoStar : ComputableInPolyTime infoStar encUnary encBits)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsPPTOn (encProd encUnary encKEMChallengeBits) encBool
      (fun p => ohttpSelectiveBindingKemRed (expKs p.1) (respKdf p.1) (aead p.1) (sampleRN p.1)
        (encLen p.1) (rnLen p.1) (validResp p.1) (infoStar p.1) (honestResp p.1) (A p.1) p.2) := by
  have hRun := isPPTOn_ohttpSharedExpBindingCrossRun respKdf aead encLen rnLen validResp A
    hRespKdf hEnc hEncLen hRnLen hValidResp hA
  unfold ohttpSelectiveBindingKemRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpSelectiveBindingExpKdfRed`** over an
`n : ℕ`-indexed primitive, cap schedule, and adversary family. -/
theorem isOraclePPT_ohttpSelectiveBindingExpKdfRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (respKdf : ℕ → List Bool → List Bool → List Bool × List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (encLen rnLen : ℕ → ℕ)
    (validResp : ℕ → List Bool → Bool) (infoStar honestResp : ℕ → List Bool) (expCap : ℕ → ℕ)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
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
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hInfoStar : ComputableInPolyTime infoStar encUnary encBits)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hExpCap : ComputableInPolyTime expCap encUnary encUnary)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpSelectiveBindingExpKdfRed (E n) (respKdf n) (aead n) (sampleRN n) (encLen n) (rnLen n)
        (validResp n) (infoStar n) (honestResp n) (expCap n) (A n)) := by
  have hRun := isPPTOn_ohttpSharedExpBindingCrossRun respKdf aead encLen rnLen validResp A
    hRespKdf hEnc hEncLen hRnLen hValidResp hA
  unfold ohttpSelectiveBindingExpKdfRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpSelectiveBindingRespKdfRed`** over an
`n : ℕ`-indexed primitive, cap schedule, and adversary family. -/
theorem isOraclePPT_ohttpSelectiveBindingRespKdfRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ℕ → ProbComp (List Bool)) (encLen rnLen : ℕ → ℕ)
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (respKnCap : ℕ → ℕ)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hRespKnCap : ComputableInPolyTime respKnCap encUnary encUnary)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsOraclePPT encBool (fun n _ =>
      ohttpSelectiveBindingRespKdfRed (E n) (aead n) (sampleRN n) (encLen n) (rnLen n)
        (validResp n) (honestResp n) (respKnCap n) (A n)) := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall (encProd encUnary encBits) encUnit)
      encBits
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        bindingRespKdfHandler (aead p.1.1) (encLen p.1.1) (rnLen p.1.1) (validResp p.1.1)
          (respKnCap p.1.1) p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold bindingRespKdfHandler
    realize_ppt
  let encP := encProd (encProd (encProd (encProd (encProd encUnary encBits)
    (encProd encBits encBits)) (encProd encBits encBits)) encBits) encBits
  have hRun : IsOraclePPTOn encP (encSilentOption encOHTTPBindingForgery)
      (fun p : ((((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool)) ×
          List Bool) × List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (bindingRespKdfHandler (aead p.1.1.1.1.1) (encLen p.1.1.1.1.1) (rnLen p.1.1.1.1.1)
              (validResp p.1.1.1.1.1) (respKnCap p.1.1.1.1.1) p.1.1.2.1))
          (A p.1.1.1.1.1 ⟨p.1.1.1.2.1, p.1.1.2.1, p.1.2,
            (aead p.1.1.1.1.1).encrypt ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1
              (honestResp p.1.1.1.1.1) []
              ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2⟩)) :=
    hA.interpret_preprocess_open (input := encP) (operationEncoding := encUnit)
      (prepare := fun p : ((((ℕ × List Bool) × (List Bool × List Bool)) ×
          (List Bool × List Bool)) × List Bool) × List Bool =>
        (p.1.1.1.1.1, ⟨p.1.1.1.2.1, p.1.1.2.1, p.1.2,
          (aead p.1.1.1.1.1).encrypt ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1
            (honestResp p.1.1.1.1.1) []
            ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2⟩))
      (by dsimp only [encP]; realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : (((((ℕ × List Bool) × (List Bool × List Bool)) ×
            (List Bool × List Bool)) × List Bool) × List Bool) × (Unit × List Bool) =>
          ((p.1.1.1.1.1.1, p.1.1.1.2.1), p.2))
        (by dsimp only [encStatelessHandlerCall, encP]; realize_ppt))
  dsimp only [encP] at hRun
  unfold ohttpSelectiveBindingRespKdfRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpSelectiveBindingSameCiRed`** over an
`n : ℕ`-indexed primitive, cap schedule, and adversary family. Composes directly with
`NonceCipher.CiphertextIntegrity`. -/
theorem isOraclePPT_ohttpSelectiveBindingSameCiRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (encLen rnLen : ℕ → ℕ) (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (ctCap : ℕ → ℕ)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)) (fun n _ =>
      ohttpSelectiveBindingSameCiRed (E n) (aead n) (sampleRN n) (sampleRespKey n)
        (sampleRespNonce n) (encLen n) (rnLen n) (validResp n) (honestResp n) (ctCap n) (A n)) := by
  have hLazy := isPPTOn_runLazyCross aead sampleRespKey sampleRespNonce encLen rnLen validResp A
    hEnc hSampleRespKey hSampleRespNonce hEncLen hRnLen hValidResp hA
  unfold ohttpSelectiveBindingSameCiRed
  realize_ppt

/-- **Uniform strict oracle-PPT certificate for `ohttpSelectiveBindingFreshCiRed`** over an
`n : ℕ`-indexed primitive, cap schedule, and adversary family. Composes directly with
`NonceCipher.CiphertextIntegrity`. -/
theorem isOraclePPT_ohttpSelectiveBindingFreshCiRed
    (E : ℕ → KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN sampleRespKey sampleRespNonce : ℕ → ProbComp (List Bool))
    (encLen rnLen : ℕ → ℕ) (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hKeyGen : IsPPTOn encUnary (encProd encBits encBits) (fun n => (E n).keyGen))
    (hEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (E p.1).encaps p.2))
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hSampleRN : IsPPTOn encUnary encBits sampleRN)
    (hSampleRespKey : IsPPTOn encUnary encBits sampleRespKey)
    (hSampleRespNonce : IsPPTOn encUnary encBits sampleRespNonce)
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => A p.1 p.2)) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)) (fun n _ =>
      ohttpSelectiveBindingFreshCiRed (E n) (aead n) (sampleRN n) (sampleRespKey n)
        (sampleRespNonce n) (encLen n) (rnLen n) (validResp n) (honestResp n) (A n)) := by
  have hLazy := isPPTOn_runLazyCross aead sampleRespKey sampleRespNonce encLen rnLen validResp A
    hEnc hSampleRespKey hSampleRespNonce hEncLen hRnLen hValidResp hA
  unfold ohttpSelectiveBindingFreshCiRed
  realize_ppt

/-! ### 4. Byte-to-bit bridge to `OHTTP.Spec` response key derivation and encapsulation -/

/-- Word-level RFC 9458 Section 4.4 response key/nonce derivation induced by `HPKESuiteParams`:
when `suite.supportsAead = true`, decodes byte-aligned exported `secret` and raw salt
`salt = enc || response_nonce` via `bitsToBytesBE?`, runs `suite.kdf.extract saltBytes secBytes`
(IKM-keyed / dual-PRF position) followed by `suite.kdf.expand` under `responseKeyLabel` (`"key"`)
and `responseNonceLabel` (`"nonce"`), and encodes `(aead_key, aead_nonce)` via `bytesToBitsBE`.
Returns `([], [])` if `suite.supportsAead = false`, either input is not byte-aligned, or expansion
fails. -/
@[expose] def ohttpSpecWordRespKdf (suite : HPKESuiteParams)
    (secretBits saltBits : List Bool) : List Bool × List Bool :=
  if suite.supportsAead then
    match bitsToBytesBE? secretBits, bitsToBytesBE? saltBits with
    | some secBytes, some saltBytes =>
      let prk := suite.kdf.extract saltBytes secBytes
      match suite.kdf.expand prk responseKeyLabel suite.nK,
          suite.kdf.expand prk responseNonceLabel suite.nN with
      | some aeadKey, some aeadNonce => (bytesToBitsBE aeadKey, bytesToBitsBE aeadNonce)
      | _, _ => ([], [])
    | _, _ => ([], [])
  else
    ([], [])

/-- Encoded `(aeadKey, aeadNonce)` bit-length cap for `ohttpSpecWordRespKdf`,
discharging the `hRespKnCap` hypothesis of `ohttpSelectiveSharedExpBinding_succProb_le`. -/
theorem ohttpSpecWordRespKdf_length_le (suite : HPKESuiteParams)
    (secretBits saltBits : List Bool) :
    (encProd encBits encBits (ohttpSpecWordRespKdf suite secretBits saltBits)).length ≤
      16 * suite.nK + 1 + 8 * suite.nN := by
  unfold ohttpSpecWordRespKdf
  split_ifs
  · cases bitsToBytesBE? secretBits with
    | none => enc_len
    | some secBytes =>
      cases bitsToBytesBE? saltBits with
      | none => enc_len
      | some saltBytes =>
        dsimp only
        cases hk : suite.kdf.expand (suite.kdf.extract saltBytes secBytes) responseKeyLabel
            suite.nK with
        | none => enc_len
        | some aeadKey =>
          cases hn : suite.kdf.expand (suite.kdf.extract saltBytes secBytes) responseNonceLabel
              suite.nN with
          | none => enc_len
          | some aeadNonce =>
            have h1 : (bytesToBitsBE aeadKey).length = 8 * suite.nK := by
              simp [KDF.ByteKDF.length_of_expand_eq_some hk]
            have h2 : (bytesToBitsBE aeadNonce).length = 8 * suite.nN := by
              simp [KDF.ByteKDF.length_of_expand_eq_some hn]
            enc_len [h1, h2]
  · enc_len

/-- **Byte-to-bit fixed-length response salt injectivity:** lifts
`OHTTP.Spec.responseSalt_injective_of_length_eq` through `bytesToBitsBE`, showing that raw bit
concatenations `bytesToBitsBE enc ++ bytesToBitsBE rn` with equal byte-length response nonces
(in particular `responseSecretLen suite`) uniquely determine both `enc` and `rn`. -/
theorem bytesToBitsBE_responseSalt_injective_of_length_eq {enc₁ enc₂ rn₁ rn₂ : List Byte}
    (hrn : rn₁.length = rn₂.length)
    (heq : bytesToBitsBE enc₁ ++ bytesToBitsBE rn₁ = bytesToBitsBE enc₂ ++ bytesToBitsBE rn₂) :
    enc₁ = enc₂ ∧ rn₁ = rn₂ := by
  rw [← bytesToBitsBE_append, ← bytesToBitsBE_append] at heq
  exact responseSalt_injective_of_length_eq hrn (bytesToBitsBE_injective heq)

/-- **Byte-to-bit `deriveResponseKeys` bridge:** whenever `hpkeContextExport` produces `secret` and
`OHTTP.Spec.deriveResponseKeys` succeeds with `keys`, `ohttpSpecWordRespKdf suite` on
`(bytesToBitsBE secret, bytesToBitsBE enc ++ bytesToBitsBE rn)` agrees bit-for-bit with
`(bytesToBitsBE keys.aeadKey, bytesToBitsBE keys.aeadNonce)`. -/
theorem ohttpSpecWordRespKdf_deriveResponseKeys {suite : HPKESuiteParams} {ctx : HPKEState}
    {enc rn secret : List Byte} {keys : OHTTPResponseKeys}
    (hExp : hpkeContextExport suite ctx ohttpResponseLabel (responseSecretLen suite) =
      some secret)
    (hKeys : deriveResponseKeys suite ctx enc rn ohttpResponseLabel = some keys) :
    ohttpSpecWordRespKdf suite (bytesToBitsBE secret) (bytesToBitsBE enc ++ bytesToBitsBE rn) =
      (bytesToBitsBE keys.aeadKey, bytesToBitsBE keys.aeadNonce) := by
  unfold deriveResponseKeys at hKeys
  split at hKeys
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    simp only [Option.bind_eq_bind, Option.pure_def, hExp, Option.bind_some,
      Option.bind_eq_some_iff, Option.some.injEq] at hKeys
    obtain ⟨ak, hak, an, han, rfl⟩ := hKeys
    dsimp only [responseSalt] at hak han
    simp only [ohttpSpecWordRespKdf, hcond.1, ↓reduceIte, ← bytesToBitsBE_append,
      bitsToBytesBE?_bytesToBitsBE, hak, han]
  · cases hKeys

/-- **Byte-to-bit cross-request oracle and `encapsulateResponse` bridge:** for any
`suite.supportsAead = true`, exported response secret `secret`, distinct encapsulations
`enc ≠ encStar` with `enc.length = encByteLen`, fixed-length nonce
`rn.length = responseSecretLen suite`, and admissible response plaintext `resp`,
`ohttpSharedExpBindingCrossOracle` instantiated with `(ohttpSpecWordRespKdf suite,
suite.toWordAEAD)` returns the exact bit encoding of `OHTTP.Spec.encapsulateResponse`, and its raw
salt `bytesToBitsBE enc ++ bytesToBitsBE rn` never collides with
`bytesToBitsBE encStar ++ bytesToBitsBE rn'` for any `rn'` of length `responseSecretLen suite`. -/
theorem ohttpSharedExpBindingCrossOracle_spec_bridge
    {suite : HPKESuiteParams} {ctx : HPKEContext .recipient} {encByteLen : ℕ}
    {validResp : List Bool → Bool} {secret encStar enc rn resp : List Byte}
    (hSupports : suite.supportsAead = true)
    (hExp : hpkeContextExport suite ctx.toHPKEState ohttpResponseLabel (responseSecretLen suite) =
      some secret)
    (hEncLen : enc.length = encByteLen) (hEncNe : enc ≠ encStar)
    (hRnLen : rn.length = responseSecretLen suite)
    (hValid : validResp (bytesToBitsBE resp) = true) :
    ohttpSharedExpBindingCrossOracle (ohttpSpecWordRespKdf suite) suite.toWordAEAD
        (8 * encByteLen) (8 * responseSecretLen suite) validResp
        (bytesToBitsBE secret) (bytesToBitsBE encStar)
        ((), encOHTTPBindingQuery ⟨bytesToBitsBE enc, bytesToBitsBE rn, bytesToBitsBE resp⟩) =
      encSilentOption encBits
        ((encapsulateResponse suite ctx enc rn resp).map (fun r => bytesToBitsBE r.ciphertext)) ∧
    ∀ rn' : List Byte, rn'.length = responseSecretLen suite →
      bytesToBitsBE enc ++ bytesToBitsBE rn ≠ bytesToBitsBE encStar ++ bytesToBitsBE rn' := by
  obtain ⟨keys, hKeys⟩ := Option.isSome_iff_exists.mp
    ((deriveResponseKeys_isSome_iff suite ctx.toHPKEState enc rn ohttpResponseLabel).mpr
      ⟨hSupports, hRnLen⟩)
  have hKdf := ohttpSpecWordRespKdf_deriveResponseKeys hExp hKeys
  have hNeBits : (bytesToBitsBE enc != bytesToBitsBE encStar) = true :=
    bne_iff_ne.mpr fun h => hEncNe (bytesToBitsBE_injective h)
  refine ⟨?_, fun rn' hrn' heq => hEncNe
    (bytesToBitsBE_responseSalt_injective_of_length_eq (hRnLen.trans hrn'.symm) heq).1⟩
  simp only [ohttpSharedExpBindingCrossOracle, decOHTTPBindingQuery.decode_enc,
    length_bytesToBitsBE, hEncLen, hRnLen, beq_self_eq_true, hNeBits, hValid, Bool.and_self,
    ↓reduceIte, hKdf, HPKESuiteParams.toWordAEAD, bitsToBytesBE?_bytesToBitsBE,
    show bitsToBytesBE? [] = some [] from rfl, encapsulateResponse, Option.bind_eq_bind,
    Option.pure_def, hKeys, Option.bind_some, Option.map_some]

/-- **Byte-to-bit `decapsulateResponse` forgery-check bridge:** for any `suite.supportsAead = true`
and exported `secret`, a byte-level candidate `cand : EncapsulatedResponse` decrypts under
`OHTTP.Spec.decapsulateResponse suite ctx encStar cand` if and only if its bit encoding passes the
fixed-length nonce guard `8 * responseSecretLen suite` and decrypts under `suite.toWordAEAD` using
`ohttpSpecWordRespKdf suite (bytesToBitsBE secret) (bytesToBitsBE encStar ++
bytesToBitsBE cand.responseNonce)`. Wrong-length response nonces are rejected on both sides. -/
theorem ohttpBinding_decapsulateResponse_spec_bridge
    {suite : HPKESuiteParams} {ctx : HPKEContext .sender} {secret encStar : List Byte}
    (hSupports : suite.supportsAead = true)
    (hExp : hpkeContextExport suite ctx.toHPKEState ohttpResponseLabel (responseSecretLen suite) =
      some secret)
    (cand : EncapsulatedResponse) :
    (decapsulateResponse suite ctx encStar cand).isSome =
      (if (bytesToBitsBE cand.responseNonce).length == 8 * responseSecretLen suite then
        let kn := ohttpSpecWordRespKdf suite (bytesToBitsBE secret)
          (bytesToBitsBE encStar ++ bytesToBitsBE cand.responseNonce)
        (suite.toWordAEAD.decrypt kn.1 (bytesToBitsBE cand.ciphertext) [] kn.2).isSome
      else false) := by
  by_cases hrn : cand.responseNonce.length = responseSecretLen suite
  · obtain ⟨keys, hKeys⟩ := Option.isSome_iff_exists.mp
      ((deriveResponseKeys_isSome_iff suite ctx.toHPKEState encStar cand.responseNonce
        ohttpResponseLabel).mpr ⟨hSupports, hrn⟩)
    have hKdf := ohttpSpecWordRespKdf_deriveResponseKeys hExp hKeys
    simp only [decapsulateResponse, Option.bind_eq_bind, hKeys, Option.bind_some,
      length_bytesToBitsBE, hrn, beq_self_eq_true, ↓reduceIte, hKdf, HPKESuiteParams.toWordAEAD,
      bitsToBytesBE?_bytesToBitsBE, show bitsToBytesBE? [] = some [] from rfl, Option.isSome_map]
  · have hNeBits : (8 * cand.responseNonce.length == 8 * responseSecretLen suite) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    simp only [decapsulateResponse, Option.bind_eq_bind,
      deriveResponseKeys_eq_none_of_length_ne suite ctx.toHPKEState encStar cand.responseNonce
        ohttpResponseLabel hrn, Option.bind_none, Option.isSome_none, length_bytesToBitsBE,
      hNeBits, Bool.false_eq_true, ↓reduceIte]

end Cslib.Crypto.Protocols.OHTTP
