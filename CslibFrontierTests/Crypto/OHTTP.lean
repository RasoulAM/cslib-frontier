/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Protocols.OHTTP
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Oblivious HTTP (RFC 9458) & Chunked OHTTP Test Vectors and Non-Vacuity Witnesses

Kernel-checked executable vectors (`decide` / `rfl`, zero `native_decide`) and concrete
non-vacuity witnesses for `CslibFrontier.Crypto.Protocols.OHTTP`:

1. **RFC 9458 framing & HKDF-SHA256 vectors:** 7-byte header encoding (`OHTTPHeader.toBytes`,
   `encodeHeader`) and overflow rejection, domain-separated standard vs chunked request `info`
   and response labels, and an `HKDF-SHA256` `deriveResponseKeys` exact-length witness
   (`Nk = 16`, `Nn = 12`).
2. **Chunked OHTTP streaming vectors & truncation contrast:** counter-XOR nonces
   `chunkNonceTotal 12 baseNonce i` across byte-carry boundaries (`i = 0, 1, 2, 255, 256`),
   `"final"` AAD vs empty AAD, bit-level `chunkNonceWord` agreement with `bytesToBitsBE`,
   byte-level `ZMod 7` DHKEM + authenticating-tag AEAD round-trips for both standard RFC 9458 and
   3-chunk Chunked OHTTP, and direct demonstration that truncating a 2-chunk stream fails
   `AEAD.chunkDecrypt` under `chunkedOHTTPConfig` (`"final"` AAD) but succeeds under
   `chunkedOHTTPConfigNoFinalAAD`.
3. **Concrete non-vacuity witnesses for all security reductions & counterexamples:** instantiates
   every hypothesis of `ohttpRelayIndepResp_adv_le`, active-response 7-hop `ohttpRelay_adv_le`
   (over raw fixed-length `enc ++ rn` salts with genuine random nonces `BitString.sampleList 3`
   in the non-trivial regime `2 * q₁ * γ + 2 * q₂ * δ = 3/4 < 1`), adaptive malicious-Target
   word- and byte-level Target Anonymity (`ohttpTargetAnon_advantage_eq_zero`,
   `ohttpTargetAnonSwap_advantage_eq_zero`, `ohttpSpecTargetAnon_advantage_eq_zero`,
   `ohttpSpecTargetAnonSwap_advantage_eq_zero`) plus leaked-`clientId`, distinct-`pk`,
   distinct-`keyId`, and unshuffled counterexamples, `ohttpSelectiveSharedExpBinding_succProb_le`,
   `ohttpBindingNoEncInSalt_broken_of_kemCollision`, active-response replay/malleability and
   unrestricted-PRF collision counterexamples (including RFC 5869 `hkdfExtractWith_nil_eq_zeros`),
   `succProbability_chunkCIExperiment_noFinalAAD_eq_one`,
   `ohttpChunkedNoFinalAAD_truncation_succProb_eq_one`,
   `not_ohttpChunkedNoFinalAAD_truncation_negligible`, and the uniform `n`-indexed strict
   oracle-PPT certificates across `RelaySecurity`, `RelayCoupled`, `BindingCore`, `ChunkedCPA`,
   and `ChunkedSecurity` (including direct `PseudorandomFunctionOn`, `NonceCipher.INDCPAAD`, and
   `CiphertextIntegrity` discharges, wrong-length/binding-KEM/coupled-`ctReq` boundaries, `encUnit`
   collapse separation, and `ohttpChunked_singleStream_cpa_ci_of_aead` specialization plus
   non-final/IND$ boundaries).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.HPKE
  Cslib.Crypto.Protocols.AEAD Cslib.Crypto.Protocols.OHTTP Cslib.Probability
  Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Kernel-checked RFC 9458 header, label, and counter-XOR nonce vectors -/

/-- RFC 9458 7-byte header `(key_id = 0x01, kem_id = 0x0020, kdf_id = 0x0001, aead_id = 0x0001)`
serializes to `[0x01, 0x00, 0x20, 0x00, 0x01, 0x00, 0x01]`. -/
private example :
    let hdr : OHTTPHeader :=
      ⟨1, by decide, 0x0020, by decide, 0x0001, by decide, 0x0001, by decide⟩
    hdr.toBytes = [0x01, 0x00, 0x20, 0x00, 0x01, 0x00, 0x01] := by
  decide

/-- Out-of-range header identifiers are rejected with `none`. -/
private example :
    encodeHeader 256 0x0020 0x0001 0x0001 = none ∧
    encodeHeader 1 65536 0x0001 0x0001 = none ∧
    encodeHeader 1 0x0020 65536 0x0001 = none ∧
    encodeHeader 1 0x0020 0x0001 65536 = none := by
  decide

/-- RFC 9458 request `info` (`"message/bhttp request\0" || hdr`) and Chunked OHTTP request `info`
(`"message/bhttp chunked request\0" || hdr`) have exact byte lengths `29` and `37` on a 7-byte
header, match the exact Appendix A hex vector of RFC 9458, and are distinct. -/
private example :
    let hdrBytes : List Byte := [0x01, 0x00, 0x20, 0x00, 0x01, 0x00, 0x01]
    ohttpRequestInfo hdrBytes =
      [0x6d, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65, 0x2f, 0x62, 0x68, 0x74, 0x74, 0x70, 0x20,
       0x72, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x00, 0x01, 0x00, 0x20, 0x00, 0x01, 0x00,
       0x01] ∧
    (ohttpRequestInfo hdrBytes).length = 29 ∧
    (chunkedRequestInfo hdrBytes).length = 37 ∧
    ohttpRequestInfo hdrBytes ≠ chunkedRequestInfo hdrBytes ∧
    ohttpResponseLabel ≠ chunkedResponseLabel ∧
    responseKeyLabel ≠ responseNonceLabel := by
  decide

/-- Chunked OHTTP counter-XOR nonce schedule `aead_nonce ⊕ I2OSP(i, 12)` across single-byte and
multi-byte carry boundaries (`i = 0, 1, 2, 255, 256`) and finality AAD (`""` vs `"final"`). -/
private example :
    let base : List Byte :=
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b]
    chunkNonceTotal 12 base 0 = base ∧
    chunkNonceTotal 12 base 1 =
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1a] ∧
    chunkNonceTotal 12 base 2 =
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x19] ∧
    chunkNonceTotal 12 base 255 =
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0xe4] ∧
    chunkNonceTotal 12 base 256 =
      [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1b, 0x1b] ∧
    chunkAAD false = [] ∧
    chunkAAD true = [0x66, 0x69, 0x6e, 0x61, 0x6c] := by
  decide

/-- Word-level `chunkNonceWord` agrees bit-for-bit with `bytesToBitsBE (chunkNonceTotal ...)` on
a 2-byte nonce across byte carry `i = 0, 1, 256`. -/
private example :
    let base : List Byte := [0x5a, 0xc3]
    chunkNonceWord 16 (bytesToBitsBE base) 0 = bytesToBitsBE (chunkNonceTotal 2 base 0) ∧
    chunkNonceWord 16 (bytesToBitsBE base) 1 = bytesToBitsBE (chunkNonceTotal 2 base 1) ∧
    chunkNonceWord 16 (bytesToBitsBE base) 256 = bytesToBitsBE (chunkNonceTotal 2 base 256) ∧
    chunkAADWord false = [] ∧
    (chunkAADWord true).length = 40 := by
  decide

/-! ### 2. Byte-level end-to-end OHTTP & Chunked OHTTP round-trips and truncation contrast -/

private local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Lightweight byte-level KDF for fast kernel round-trip tests (distinct from
`HKDF.byteKDFSHA256`, which is verified separately below). -/
private def toyByteKdf : KDF.ByteKDF where
  digestLen := 4
  extract salt ikm :=
    let acc : Byte := (salt ++ ikm).foldl xorByte 0x5a
    [acc, xorByte acc 0x01, xorByte acc 0x02, xorByte acc 0x03]
  expand prk info L :=
    if L ≤ 255 * 4 then
      let seed : Byte := (prk ++ info).foldl xorByte 0xa5
      some ((List.range L).map fun i => xorByte seed ⟨i % 256, Nat.mod_lt _ (by decide)⟩)
    else none
  extract_length _ _ := rfl
  expand_length _ _ L := by split_ifs <;> simp

/-- Toy byte-level authenticating AEAD that prepends an exact `(key, ad, nonce)` tag check so
mismatched `"final"` AAD is rejected with `none` while matching `(k, ad, nonce)` decrypts. -/
private def taggedByteAead : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte)
    (List Byte) where
  encrypt k m ad n :=
    let tag : Byte := (k ++ ad ++ n ++ m).foldl xorByte 0x3c
    let pad := (List.range m.length).map fun i =>
      xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)
    tag :: xorBytes m pad
  decrypt k c ad n :=
    match c with
    | [] => none
    | tag :: body =>
      let pad := (List.range body.length).map fun i =>
        xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)
      let m := xorBytes body pad
      let expected : Byte := (k ++ ad ++ n ++ m).foldl xorByte 0x3c
      if tag == expected then some m else none

private theorem taggedByteAead_correct : taggedByteAead.Correct := by
  intro k m ad n
  simp only [taggedByteAead]
  let pad := (List.range m.length).map fun i =>
    xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)
  have hpadLen : pad.length = m.length := by simp [pad]
  have hlen : (xorBytes m pad).length = m.length := by simp [hpadLen]
  have hcancel : xorBytes (xorBytes m pad) pad = m :=
    xorBytes_cancel_right hpadLen.ge
  change (let pad' := (List.range (xorBytes m pad).length).map fun i =>
      xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)
    let m' := xorBytes (xorBytes m pad) pad'
    if ((k ++ ad ++ n ++ m).foldl xorByte 0x3c == (k ++ ad ++ n ++ m').foldl xorByte 0x3c) then
      some m'
    else none) = some m
  have hpadEq : ((List.range (xorBytes m pad).length).map fun i =>
      xorByte (k.getD (i % max 1 k.length) 0) (n.getD (i % max 1 n.length) 0)) = pad := by
    rw [hlen]
  dsimp only
  rw [hpadEq, hcancel]
  simp

private def testSuite : HPKESuiteParams where
  kemId := 0x0020
  kemId_lt := by decide
  kdfId := 0x0001
  kdfId_lt := by decide
  aeadId := 0x0001
  aeadId_lt := by decide
  kdf := toyByteKdf
  nH_lt := by decide
  nH_le := by decide
  aead := taggedByteAead
  nK := 4
  nK_lt := by decide
  nK_le := by decide
  nN := 4
  nN_lt := by decide
  nN_le := by decide

private def testDHKEM : DHKEMParams 7 (ZMod 7) where
  kemId := 0x0020
  kemId_lt := by decide
  g := 1
  encode x := [⟨x.val, by have := x.val_lt; omega⟩]
  decode
    | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
    | _ => none
  decode_encode x := by
    have hx : x.val < 7 := x.val_lt
    simp [hx]
  encode_of_decode bs x h := by
    match bs with
    | [b] =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨hb, rfl⟩ := h
      simp [ZMod.val_natCast_of_lt hb]
    | [] | _ :: _ :: _ => cases h
  encodeShared x := [⟨x.val, by have := x.val_lt; omega⟩]
  kdf := toyByteKdf
  nSecret := 4
  nSecret_lt := by decide
  nSecret_le := by decide

private def testHdr : OHTTPHeader :=
  OHTTPHeader.ofSuite 1 (by decide) testSuite

private def skR7 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

private def skE7 : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩

/-- RFC 9180, Sections 5.2–5.3. Wrong-role operations fail to elaborate. Both roles can export
the same secret from synchronized state. -/
private example (suite : HPKESuiteParams) (sender : HPKEContext .sender)
    (recipient : HPKEContext .recipient) (h : sender.toHPKEState = recipient.toHPKEState)
    (info : List Byte) (len : ℕ) :
    hpkeContextExport suite sender.toHPKEState info len =
      hpkeContextExport suite recipient.toHPKEState info len := by
  fail_if_success have := HPKEContext.open suite sender [] []
  fail_if_success have := HPKEContext.seal suite recipient [] []
  rw [h]

/-- Kernel-checked RFC 9458 response encapsulation and decapsulation round-trip executing
`hpkeContextExport`, `responseSalt`, `deriveResponseKeys`, and `taggedByteAead` directly. -/
private example :
    let ctx : HPKEState :=
      { key := [0x11, 0x22, 0x33, 0x44],
        baseNonce := [0x55, 0x66, 0x77, 0x88],
        seq := 0,
        exporterSecret := [0x99, 0xaa, 0xbb, 0xcc] }
    let enc : List Byte := [0x01, 0x02, 0x03, 0x04]
    let respNonce : List Byte := [0xde, 0xad, 0xbe, 0xef]
    let respMsg : List Byte := asciiBytes "200 OK"
    let respChunks : List (List Byte) :=
      [asciiBytes "200", asciiBytes "DATA", asciiBytes "FIN"]
    (do
      let encResp ← encapsulateResponse testSuite ⟨ctx⟩ enc respNonce respMsg
      let decResp ← decapsulateResponse testSuite ⟨ctx⟩ enc encResp
      return (decResp == respMsg)) = some true ∧
    (do
      let encChunked ← encapsulateChunkedResponse testSuite ⟨ctx⟩ enc respNonce respChunks
      let decChunked ← decapsulateChunkedResponse testSuite ⟨ctx⟩ enc encChunked
      return (decChunked == respChunks)) = some true := by
  decide

/-- Concrete `ZMod 7` DHKEM + `taggedByteAead` instantiation of both `ohttp_roundTrip` (RFC 9458
single-shot) and `chunkedOHTTP_roundTrip` (3-chunk Chunked OHTTP). -/
private theorem concrete_dhkem_ohttp_and_chunked_roundTrips :
    let reqMsg : List Byte := asciiBytes "GET /ohttp"
    let respMsg : List Byte := asciiBytes "200 OK"
    let reqChunks : List (List Byte) :=
      [asciiBytes "HDR", asciiBytes "BODY1", asciiBytes "END"]
    let respChunks : List (List Byte) :=
      [asciiBytes "200", asciiBytes "DATA", asciiBytes "FIN"]
    let respNonce : List Byte := [0x01, 0x23, 0x45, 0x67]
    (∃ encReq ctx encResp,
      encapsulateRequest testDHKEM testSuite testHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 =
        some (encReq, ⟨ctx⟩) ∧
      decapsulateRequest testDHKEM testSuite testHdr skR7 encReq = some (reqMsg, ⟨ctx⟩) ∧
      encapsulateResponse testSuite ⟨ctx⟩ encReq.enc respNonce respMsg = some encResp ∧
      decapsulateResponse testSuite ⟨ctx⟩ encReq.enc encResp = some respMsg) ∧
    (∃ encReq ctx encResp,
      encapsulateChunkedRequest testDHKEM testSuite testHdr (testDHKEM.pkOfSk skR7) reqChunks skE7 =
        some (encReq, ⟨ctx⟩) ∧
      decapsulateChunkedRequest testDHKEM testSuite testHdr skR7 encReq = some (reqChunks, ⟨ctx⟩) ∧
      encapsulateChunkedResponse testSuite ⟨ctx⟩ encReq.enc respNonce respChunks = some encResp ∧
      decapsulateChunkedResponse testSuite ⟨ctx⟩ encReq.enc encResp = some respChunks) := by
  refine ⟨?_, ?_⟩
  · exact ohttp_roundTrip testDHKEM testSuite (by decide) taggedByteAead_correct (by decide)
      testHdr rfl (OHTTPHeader.matchesSuite_ofSuite _ _ _) skR7 skE7 (asciiBytes "GET /ohttp")
      [0x01, 0x23, 0x45, 0x67] (asciiBytes "200 OK") (by decide)
  · exact chunkedOHTTP_roundTrip testDHKEM testSuite (by decide) taggedByteAead_correct (by decide)
      rfl testHdr (OHTTPHeader.matchesSuite_ofSuite _ _ _) skR7 skE7
      [asciiBytes "HDR", asciiBytes "BODY1", asciiBytes "END"]
      [0x01, 0x23, 0x45, 0x67] [asciiBytes "200", asciiBytes "DATA", asciiBytes "FIN"]
      (by decide) (by decide) (by decide)

/-- Exercise both senders and receivers independently. Encrypt the receiver inputs directly
so even a disallowed plaintext arrives with a valid tag, nonce and finality AAD. -/
private def checkChunkBoundaries (chunks : List (List Byte)) (accept : Bool) : Option Bool := do
  let pkR := testDHKEM.pkOfSk skR7
  let info := chunkedRequestInfo testHdr.toBytes
  let (enc, sctx) ← setupBaseS testDHKEM testSuite pkR info skE7
  let rctx ← setupBaseR testDHKEM testSuite enc skR7 info
  let rn : List Byte := [1, 2, 3, 4]
  let keys ← deriveResponseKeys testSuite rctx.toHPKEState enc rn chunkedResponseLabel
  let raw (key nonce : List Byte) :=
    chunkEncrypt taggedByteAead (chunkedOHTTPConfig testSuite.nN nonce) key chunks
  let req := decapsulateChunkedRequest testDHKEM testSuite testHdr skR7
    ⟨testHdr.toBytes, enc, raw sctx.key sctx.baseNonce⟩
  let resp := decapsulateChunkedResponse testSuite sctx enc ⟨rn, raw keys.aeadKey keys.aeadNonce⟩
  let expected := if accept then some chunks else none
  return (encapsulateChunkedRequest testDHKEM testSuite testHdr pkR chunks skE7).isSome == accept &&
    (encapsulateChunkedResponse testSuite rctx enc rn chunks).isSome == accept &&
    req.map Prod.fst == expected && resp == expected

/-- Draft 08, Section 6 allows an empty final chunk, including a one-chunk message. -/
private example :
    checkChunkBoundaries [[1], []] true = some true ∧
    checkChunkBoundaries [[], [1]] false = some true ∧
    checkChunkBoundaries [[1], [], [2]] false = some true ∧
    checkChunkBoundaries [[]] true = some true ∧
    checkChunkBoundaries [] false = some true := by
  decide +kernel

/-- A one-byte nonce allows 255 chunks, even if none are empty (draft 08, Section 6.2). -/
private example :
    validOHTTPChunks 1 (List.replicate 255 [1]) = true ∧
    validOHTTPChunks 1 (List.replicate 256 [1]) = false := by
  decide +kernel

/-- Positive round-trip witness executing `encapsulateRequest`, `decapsulateRequest`,
`encapsulateResponse`, and `decapsulateResponse` on a suite-consistent header (`testHdr`), plus
symbolic extraction via `encapsulateRequest_consistent_of_eq_some`. -/
private example :
    let reqMsg : List Byte := asciiBytes "GET /ohttp"
    let respMsg : List Byte := asciiBytes "200 OK"
    let respNonce : List Byte := [0x01, 0x23, 0x45, 0x67]
    (do
      let (encReq, sctx) ←
        encapsulateRequest testDHKEM testSuite testHdr (testDHKEM.pkOfSk skR7) reqMsg skE7
      let (decReq, rctx) ← decapsulateRequest testDHKEM testSuite testHdr skR7 encReq
      let encResp ← encapsulateResponse testSuite rctx encReq.enc respNonce respMsg
      let decResp ← decapsulateResponse testSuite sctx encReq.enc encResp
      return (decReq == reqMsg && rctx.toHPKEState == sctx.toHPKEState &&
        decResp == respMsg)) = some true ∧
    (∀ encReq ctx,
      encapsulateRequest testDHKEM testSuite testHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 =
        some (encReq, ctx) →
      testDHKEM.kemId = testSuite.kemId ∧ testHdr.matchesSuite testSuite = true ∧
        encReq.header = testHdr.toBytes) := by
  refine ⟨?_, fun encReq ctx h => encapsulateRequest_consistent_of_eq_some h⟩
  obtain ⟨encReq, ctx, encResp, hEncReq, hDecReq, hEncResp, hDecResp⟩ :=
    ohttp_roundTrip testDHKEM testSuite (by decide) taggedByteAead_correct (by decide)
      testHdr rfl (OHTTPHeader.matchesSuite_ofSuite _ _ _) skR7 skE7
      (asciiBytes "GET /ohttp") [0x01, 0x23, 0x45, 0x67] (asciiBytes "200 OK") (by decide)
  simp [hEncReq, hDecReq, hEncResp, hDecResp]

/-- Negative mismatch rejection witnesses (RFC 9458, Section 4.3): `encapsulateRequest` and
`decapsulateRequest` reject any mismatch in `hdr.aeadId`, `hdr.kdfId`, `hdr.kemId`, or
`dhkem.kemId` relative to `suite`. -/
private example :
    let reqMsg : List Byte := asciiBytes "GET /ohttp"
    let badAeadHdr : OHTTPHeader := { testHdr with aeadId := 0x0002, aeadId_lt := by decide }
    let badKdfHdr : OHTTPHeader := { testHdr with kdfId := 0x0002, kdfId_lt := by decide }
    let badKemHdr : OHTTPHeader := { testHdr with kemId := 0x0010, kemId_lt := by decide }
    let badDHKEM : DHKEMParams 7 (ZMod 7) :=
      { testDHKEM with kemId := 0x0010, kemId_lt := by decide }
    let dummyReq : EncapsulatedRequest := ⟨testHdr.toBytes, [0x01], [0x02]⟩
    encapsulateRequest testDHKEM testSuite badAeadHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest testDHKEM testSuite badKdfHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest testDHKEM testSuite badKemHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest badDHKEM testSuite testHdr (badDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    decapsulateRequest testDHKEM testSuite badAeadHdr skR7 dummyReq = none ∧
    decapsulateRequest testDHKEM testSuite badKdfHdr skR7 dummyReq = none ∧
    decapsulateRequest testDHKEM testSuite badKemHdr skR7 dummyReq = none ∧
    decapsulateRequest badDHKEM testSuite testHdr skR7 dummyReq = none := by
  intro reqMsg badAeadHdr badKdfHdr badKemHdr badDHKEM dummyReq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact encapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badAeadHdr _ reqMsg skE7
      (Or.inr <| Or.inr <| Or.inr <| by decide)
  · exact encapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badKdfHdr _ reqMsg skE7
      (Or.inr <| Or.inr <| Or.inl <| by decide)
  · exact encapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badKemHdr _ reqMsg skE7
      (Or.inr <| Or.inl <| by decide)
  · exact encapsulateRequest_eq_none_of_mismatch badDHKEM testSuite testHdr _ reqMsg skE7
      (Or.inl <| by decide)
  · exact decapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badAeadHdr skR7 dummyReq
      (Or.inr <| Or.inr <| Or.inr <| by decide)
  · exact decapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badKdfHdr skR7 dummyReq
      (Or.inr <| Or.inr <| Or.inl <| by decide)
  · exact decapsulateRequest_eq_none_of_mismatch testDHKEM testSuite badKemHdr skR7 dummyReq
      (Or.inr <| Or.inl <| by decide)
  · exact decapsulateRequest_eq_none_of_mismatch badDHKEM testSuite testHdr skR7 dummyReq
      (Or.inl <| by decide)

/-- Kernel-checked `decide` mismatch witness confirming `encapsulateRequest` evaluates directly to
`none` on mismatched `aeadId`, `kdfId`, `kemId`, and `dhkem.kemId`. -/
private example :
    let reqMsg : List Byte := asciiBytes "GET /ohttp"
    let badAeadHdr : OHTTPHeader := { testHdr with aeadId := 0x0002, aeadId_lt := by decide }
    let badKdfHdr : OHTTPHeader := { testHdr with kdfId := 0x0002, kdfId_lt := by decide }
    let badKemHdr : OHTTPHeader := { testHdr with kemId := 0x0010, kemId_lt := by decide }
    let badDHKEM : DHKEMParams 7 (ZMod 7) :=
      { testDHKEM with kemId := 0x0010, kemId_lt := by decide }
    testHdr.matchesSuite testSuite = true ∧
    badAeadHdr.matchesSuite testSuite = false ∧
    encapsulateRequest testDHKEM testSuite badAeadHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest testDHKEM testSuite badKdfHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest testDHKEM testSuite badKemHdr (testDHKEM.pkOfSk skR7) reqMsg skE7 = none ∧
    encapsulateRequest badDHKEM testSuite testHdr (badDHKEM.pkOfSk skR7) reqMsg skE7 = none := by
  decide

/-- Negative mismatch rejection witnesses (RFC 9458, Section 4.3;
`draft-ietf-ohai-chunked-ohttp-08`, Section 6.1): `encapsulateChunkedRequest` and
`decapsulateChunkedRequest` enforce suite/KEM/header consistency on success and reject any mismatch
in `hdr.aeadId`, `hdr.kdfId`, `hdr.kemId`, or `dhkem.kemId` relative to `suite`. -/
private example :
    let reqChunks : List (List Byte) := [[0x01]]
    let badAeadHdr : OHTTPHeader := { testHdr with aeadId := 0x0002, aeadId_lt := by decide }
    let badKdfHdr : OHTTPHeader := { testHdr with kdfId := 0x0002, kdfId_lt := by decide }
    let badKemHdr : OHTTPHeader := { testHdr with kemId := 0x0010, kemId_lt := by decide }
    let badDHKEM : DHKEMParams 7 (ZMod 7) :=
      { testDHKEM with kemId := 0x0010, kemId_lt := by decide }
    let dummyChunkReq : EncapsulatedChunkedRequest := ⟨testHdr.toBytes, [0x01], [[0x02]]⟩
    (∀ encReq ctx,
      encapsulateChunkedRequest testDHKEM testSuite testHdr (testDHKEM.pkOfSk skR7) reqChunks
        skE7 = some (encReq, ctx) →
      testDHKEM.kemId = testSuite.kemId ∧ testHdr.matchesSuite testSuite = true ∧
        encReq.header = testHdr.toBytes) ∧
    encapsulateChunkedRequest testDHKEM testSuite badAeadHdr (testDHKEM.pkOfSk skR7) reqChunks
      skE7 = none ∧
    encapsulateChunkedRequest testDHKEM testSuite badKdfHdr (testDHKEM.pkOfSk skR7) reqChunks
      skE7 = none ∧
    encapsulateChunkedRequest testDHKEM testSuite badKemHdr (testDHKEM.pkOfSk skR7) reqChunks
      skE7 = none ∧
    encapsulateChunkedRequest badDHKEM testSuite testHdr (badDHKEM.pkOfSk skR7) reqChunks
      skE7 = none ∧
    decapsulateChunkedRequest testDHKEM testSuite badAeadHdr skR7 dummyChunkReq = none ∧
    decapsulateChunkedRequest testDHKEM testSuite badKdfHdr skR7 dummyChunkReq = none ∧
    decapsulateChunkedRequest testDHKEM testSuite badKemHdr skR7 dummyChunkReq = none ∧
    decapsulateChunkedRequest badDHKEM testSuite testHdr skR7 dummyChunkReq = none := by
  intro reqChunks badAeadHdr badKdfHdr badKemHdr badDHKEM dummyChunkReq
  refine ⟨fun _ _ h => encapsulateChunkedRequest_consistent_of_eq_some h, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact encapsulateChunkedRequest_eq_none_of_mismatch testDHKEM testSuite badAeadHdr _ reqChunks
      skE7 (Or.inr <| Or.inr <| Or.inr <| by decide)
  · exact encapsulateChunkedRequest_eq_none_of_mismatch testDHKEM testSuite badKdfHdr _ reqChunks
      skE7 (Or.inr <| Or.inr <| Or.inl <| by decide)
  · exact encapsulateChunkedRequest_eq_none_of_mismatch testDHKEM testSuite badKemHdr _ reqChunks
      skE7 (Or.inr <| Or.inl <| by decide)
  · exact encapsulateChunkedRequest_eq_none_of_mismatch badDHKEM testSuite testHdr _ reqChunks
      skE7 (Or.inl <| by decide)
  · exact decapsulateChunkedRequest_eq_none_of_mismatch testDHKEM testSuite badAeadHdr skR7
      dummyChunkReq (Or.inr <| Or.inr <| Or.inr <| by decide)
  · exact decapsulateChunkedRequest_eq_none_of_mismatch testDHKEM testSuite badKdfHdr skR7
      dummyChunkReq (Or.inr <| Or.inr <| Or.inl <| by decide)
  · exact decapsulateChunkedRequest_eq_none_of_mismatch testDHKEM testSuite badKemHdr skR7
      dummyChunkReq (Or.inr <| Or.inl <| by decide)
  · exact decapsulateChunkedRequest_eq_none_of_mismatch badDHKEM testSuite testHdr skR7
      dummyChunkReq (Or.inl <| by decide)

/-- Kernel-checked `decide` mismatch witness confirming `encapsulateChunkedRequest` and
`decapsulateChunkedRequest` evaluate directly to `none` on mismatched `aeadId`, `kdfId`, `kemId`,
and `dhkem.kemId`. -/
private example :
    let reqChunks : List (List Byte) := [[0x01]]
    let badAeadHdr : OHTTPHeader := { testHdr with aeadId := 0x0002, aeadId_lt := by decide }
    let badKdfHdr : OHTTPHeader := { testHdr with kdfId := 0x0002, kdfId_lt := by decide }
    let badKemHdr : OHTTPHeader := { testHdr with kemId := 0x0010, kemId_lt := by decide }
    let badDHKEM : DHKEMParams 7 (ZMod 7) :=
      { testDHKEM with kemId := 0x0010, kemId_lt := by decide }
    let dummyChunkReq : EncapsulatedChunkedRequest := ⟨testHdr.toBytes, [0x01], [[0x02]]⟩
    encapsulateChunkedRequest testDHKEM testSuite badAeadHdr (testDHKEM.pkOfSk skR7) reqChunks
      skE7 = none ∧
    encapsulateChunkedRequest testDHKEM testSuite badKdfHdr (testDHKEM.pkOfSk skR7) reqChunks
      skE7 = none ∧
    encapsulateChunkedRequest testDHKEM testSuite badKemHdr (testDHKEM.pkOfSk skR7) reqChunks
      skE7 = none ∧
    encapsulateChunkedRequest badDHKEM testSuite testHdr (badDHKEM.pkOfSk skR7) reqChunks
      skE7 = none ∧
    decapsulateChunkedRequest testDHKEM testSuite badAeadHdr skR7 dummyChunkReq = none ∧
    decapsulateChunkedRequest testDHKEM testSuite badKdfHdr skR7 dummyChunkReq = none ∧
    decapsulateChunkedRequest testDHKEM testSuite badKemHdr skR7 dummyChunkReq = none ∧
    decapsulateChunkedRequest badDHKEM testSuite testHdr skR7 dummyChunkReq = none := by
  decide

/-- Negative/regression witnesses for RFC 9180 Sections 5.2, 7.1.2, and 7.3 and RFC 9458 Sections
4.1, 4.3, and 4.4: Export-only `aead_id = 0xFFFF` (with `(nK = 0, nN = 0)`, `(nK = 0, nN = 1)`,
or positive lengths), non-`0xFFFF` zero-key (`nK = 0`) suites, and zero-nonce (`nN = 0`) suites
are rejected across `HPKEContext.{seal, open}`, `sealBase`/`openBase`, `sealAuth`/`openAuth`,
`deriveResponseKeys`, `encapsulateRequest`/`decapsulateRequest`,
`encapsulateResponse`/`decapsulateResponse`, and Chunked OHTTP request/response APIs, while
RFC 9180 Export-only `hpkeContextExport` remains supported. -/
private example (ctx : HPKEState)
    (enc response forged : List Byte) :
    let exportOnly00 : HPKESuiteParams :=
      { testSuite with
        aeadId := hpkeExportOnlyAeadId, aeadId_lt := by decide
        nK := 0, nK_lt := by decide, nK_le := by decide
        nN := 0, nN_lt := by decide, nN_le := by decide }
    let exportOnly01 : HPKESuiteParams :=
      { testSuite with
        aeadId := hpkeExportOnlyAeadId, aeadId_lt := by decide
        nK := 0, nK_lt := by decide, nK_le := by decide
        nN := 1, nN_lt := by decide, nN_le := by decide }
    let exportOnly44 : HPKESuiteParams :=
      { testSuite with aeadId := hpkeExportOnlyAeadId, aeadId_lt := by decide }
    let zeroKey01 : HPKESuiteParams :=
      { testSuite with
        nK := 0, nK_lt := by decide, nK_le := by decide
        nN := 1, nN_lt := by decide, nN_le := by decide }
    let zeroNonce40 : HPKESuiteParams :=
      { testSuite with nN := 0, nN_lt := by decide, nN_le := by decide }
    let hdr01 : OHTTPHeader := OHTTPHeader.ofSuite 1 (by decide) exportOnly01
    let hdrZeroKey : OHTTPHeader := OHTTPHeader.ofSuite 1 (by decide) zeroKey01
    let req01 : EncapsulatedRequest := ⟨hdr01.toBytes, [0x05], [0x01]⟩
    let reqZeroKey : EncapsulatedRequest := ⟨hdrZeroKey.toBytes, [0x05], [0x01]⟩
    let chunkReq01 : EncapsulatedChunkedRequest := ⟨hdr01.toBytes, [0x05], [[0x01]]⟩
    let forgedResp : EncapsulatedResponse := ⟨[], exportOnly00.aead.encrypt [] forged [] []⟩
    deriveResponseKeys exportOnly00 ctx enc [] ohttpResponseLabel = none ∧
    encapsulateResponse exportOnly00 ⟨ctx⟩ enc [] response = none ∧
    decapsulateResponse exportOnly00 ⟨ctx⟩ enc forgedResp = none ∧
    (hpkeContextExport exportOnly00 ctx ohttpResponseLabel 4).isSome = true ∧
    HPKEContext.seal exportOnly01 ⟨ctx⟩ [] response = none ∧
    HPKEContext.open exportOnly01 ⟨ctx⟩ [] response = none ∧
    sealBase testDHKEM exportOnly01 (testDHKEM.pkOfSk skR7) [] [] response skE7 = none ∧
    openBase testDHKEM exportOnly01 (testDHKEM.pkOfSk skE7) skR7 [] [] response = none ∧
    sealAuth testDHKEM exportOnly01 (testDHKEM.pkOfSk skR7) [] [] response skR7 skE7 = none ∧
    openAuth testDHKEM exportOnly01 (testDHKEM.pkOfSk skE7) skR7 [] [] response
      (testDHKEM.pkOfSk skR7) = none ∧
    encapsulateRequest testDHKEM exportOnly01 hdr01 (testDHKEM.pkOfSk skR7) response skE7 = none ∧
    decapsulateRequest testDHKEM exportOnly01 hdr01 skR7 req01 = none ∧
    encapsulateChunkedRequest testDHKEM exportOnly01 hdr01 (testDHKEM.pkOfSk skR7) [response]
      skE7 = none ∧
    decapsulateChunkedRequest testDHKEM exportOnly01 hdr01 skR7 chunkReq01 = none ∧
    encapsulateRequest testDHKEM zeroKey01 hdrZeroKey (testDHKEM.pkOfSk skR7) response skE7 =
      none ∧
    decapsulateRequest testDHKEM zeroKey01 hdrZeroKey skR7 reqZeroKey = none ∧
    deriveResponseKeys exportOnly44 ctx enc [0x01, 0x02, 0x03, 0x04] ohttpResponseLabel = none ∧
    deriveResponseKeys zeroNonce40 ctx enc [0x01, 0x02, 0x03, 0x04] ohttpResponseLabel = none := by
  intro exportOnly00 exportOnly01 exportOnly44 zeroKey01 zeroNonce40 hdr01 hdrZeroKey req01
    reqZeroKey chunkReq01 forgedResp
  have h00 : exportOnly00.supportsAead = false := by decide
  have h01 : exportOnly01.supportsAead = false := by decide
  have h44 : exportOnly44.supportsAead = false := by decide
  have hzk : zeroKey01.supportsAead = false := by decide
  have hzn : zeroNonce40.supportsAead = false := by decide
  refine ⟨deriveResponseKeys_eq_none_of_not_supportsAead _ _ _ _ _ h00,
    encapsulateResponse_eq_none_of_not_supportsAead _ _ _ _ _ h00,
    decapsulateResponse_eq_none_of_not_supportsAead _ _ _ _ h00,
    (hpkeContextExport_isSome_iff.mpr ⟨by decide, by decide⟩),
    hpkeContext_seal_eq_none_of_not_supportsAead _ _ _ _ h01,
    hpkeContext_open_eq_none_of_not_supportsAead _ _ _ _ h01,
    ?_, ?_, ?_, ?_,
    encapsulateRequest_eq_none_of_not_supportsAead _ _ _ _ _ _ h01,
    decapsulateRequest_eq_none_of_not_supportsAead _ _ _ _ _ h01,
    ?_, ?_,
    encapsulateRequest_eq_none_of_not_supportsAead _ _ _ _ _ _ hzk,
    decapsulateRequest_eq_none_of_not_supportsAead _ _ _ _ _ hzk,
    deriveResponseKeys_eq_none_of_not_supportsAead _ _ _ _ _ h44,
    deriveResponseKeys_eq_none_of_not_supportsAead _ _ _ _ _ hzn⟩
  · simp [sealBase, hpkeContext_seal_eq_none_of_not_supportsAead _ _ _ _ h01]
  · simp [openBase, hpkeContext_open_eq_none_of_not_supportsAead _ _ _ _ h01]
  · simp [sealAuth, hpkeContext_seal_eq_none_of_not_supportsAead _ _ _ _ h01]
  · simp [openAuth, hpkeContext_open_eq_none_of_not_supportsAead _ _ _ _ h01]
  · simp [encapsulateChunkedRequest, h01]
  · simp [decapsulateChunkedRequest, h01]

/-- Canonical `DHKEMParams` public-key deserialization witness (RFC 9180, Section 7.1.2):
no `DHKEMParams 7 (ZMod 7)` with canonical encoding `[0x03]` for `3 : ZMod 7` can also accept a
padded alias `[0x00, 0x03]` in `decode`; concretely `testDHKEM` rejects `[0x00, 0x03]` in `decode`
and `encap`, and every accepted wire public key satisfies Base and Auth `DHKEM` completeness via
`dhkem_decap_encap_of_decode` and `dhkem_authDecap_authEncap_of_decode`. -/
private example :
    (∀ p : DHKEMParams 7 (ZMod 7), p.encode (3 : ZMod 7) = [0x03] →
      p.decode [0x00, 0x03] ≠ some (3 : ZMod 7)) ∧
    testDHKEM.decode [0x00, 0x03] = none ∧
    testDHKEM.encap [0x00, 0x03] skE7 = none ∧
    (∀ pkR, testDHKEM.decode pkR = some (skR7 • testDHKEM.g) →
      ∃ out, testDHKEM.encap pkR skE7 = some out ∧
        testDHKEM.decap out.enc skR7 = some out.sharedSecret) ∧
    (∀ pkR pkS, testDHKEM.decode pkR = some (skR7 • testDHKEM.g) →
      testDHKEM.decode pkS = some (skE7 • testDHKEM.g) →
      ∃ out, testDHKEM.authEncap pkR skE7 skE7 = some out ∧
        testDHKEM.authDecap out.enc skR7 pkS = some out.sharedSecret) := by
  refine ⟨fun p henc hdec => ?_, by decide, by decide,
    fun pkR hpkR => dhkem_decap_encap_of_decode testDHKEM (by decide) skR7 skE7 hpkR,
    fun pkR pkS hpkR hpkS =>
      dhkem_authDecap_authEncap_of_decode testDHKEM (by decide) skR7 skE7 skE7 hpkR hpkS⟩
  have hcanon : [0x00, 0x03] = [0x03] := by
    simpa [henc] using p.decode_eq_some_iff.mp hdec
  exact absurd hcanon (by decide)

/-- Kernel-checked truncation contrast: truncating a 2-chunk Chunked OHTTP stream `[ct₀, ct₁]` to
its 1-chunk prefix `[ct₀]` is **rejected** (`none`) under `chunkedOHTTPConfig` (which binds
`"final"` AAD), whereas omitting `"final"` AAD (`chunkedOHTTPConfigNoFinalAAD`) causes the exact
same truncated prefix `[ct₀]` to **decrypt and return `some [chunk₀]`**! -/
private example :
    let key : List Byte := [0x01, 0x02, 0x03, 0x04]
    let baseNonce : List Byte := [0xa0, 0xb0, 0xc0, 0xd0]
    let c₀ : List Byte := asciiBytes "chunk-0"
    let c₁ : List Byte := asciiBytes "chunk-1"
    let ctsSecure :=
      chunkEncrypt taggedByteAead (chunkedOHTTPConfig 4 baseNonce) key [c₀, c₁]
    let ctsBroken :=
      chunkEncrypt taggedByteAead (chunkedOHTTPConfigNoFinalAAD 4 baseNonce) key [c₀, c₁]
    chunkDecrypt taggedByteAead (chunkedOHTTPConfig 4 baseNonce) key (ctsSecure.take 1) = none ∧
    chunkDecrypt taggedByteAead (chunkedOHTTPConfigNoFinalAAD 4 baseNonce) key
      (ctsBroken.take 1) = some [c₀] := by
  decide

/-- Symbolic RFC 5869 `HKDF-SHA256` `deriveResponseKeys` length verification confirming
exact output lengths `(Nk = 16, Nn = 12)` via `deriveResponseKeys_isSome_iff` and
`deriveResponseKeys_lengths`. -/
private theorem hkdfSHA256_deriveResponseKeys_lengths :
    let suite256 : HPKESuiteParams :=
      { kemId := 0x0020, kemId_lt := by decide,
        kdfId := 0x0001, kdfId_lt := by decide,
        aeadId := 0x0001, aeadId_lt := by decide,
        kdf := Cslib.Crypto.HKDF.byteKDFSHA256, nH_lt := by decide, nH_le := by decide,
        aead := taggedByteAead,
        nK := 16, nK_lt := by decide, nK_le := by decide,
        nN := 12, nN_lt := by decide, nN_le := by decide }
    let ctx : HPKEState :=
      { key := List.replicate 16 0x11,
        baseNonce := List.replicate 12 0x22,
        seq := 0,
        exporterSecret := List.replicate 32 0x33 }
    let enc : List Byte := List.replicate 32 0x44
    let rn : List Byte := List.replicate 16 0x55
    ∃ rk, deriveResponseKeys suite256 ctx enc rn ohttpResponseLabel = some rk ∧
      rk.aeadKey.length = 16 ∧ rk.aeadNonce.length = 12 := by
  intro suite256 ctx enc rn
  have his : (deriveResponseKeys suite256 ctx enc rn ohttpResponseLabel).isSome := by
    rw [deriveResponseKeys_isSome_iff]
    decide
  obtain ⟨rk, hrk⟩ := Option.isSome_iff_exists.mp his
  exact ⟨rk, hrk, deriveResponseKeys_lengths hrk⟩

/-! ### 3. Concrete Non-Vacuity Witnesses for Security Reductions & Counterexamples -/

/-- Uniform 2-bit word KEM (`γ = 1/4`) with exact correctness (`decaps sk c = some c` on 2-bit
ciphertexts) and exact shared-secret length cap `2`. -/
private noncomputable def toyWordKEM : KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := pure ([false], [false])
  encaps _ := do
    let c ← BitString.sampleList 2
    return (c, c)
  decaps _ c := if c.length == 2 then some c else none

private theorem toyWordKEM_correct : toyWordKEM.Correct := by
  intro keys _ encOut henc
  simp only [toyWordKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at henc
  obtain ⟨c, hc, rfl⟩ := henc
  have hlen : c.length = 2 :=
    BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)
  simp [toyWordKEM, hlen]

private theorem toyWordKEM_encLen :
    ∀ keys ∈ (ProbComp.eval toyWordKEM.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (toyWordKEM.encaps keys.1)).support, encOut.1.length = 2 := by
  intro keys _ encOut henc
  simp only [toyWordKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at henc
  obtain ⟨c, hc, rfl⟩ := henc
  exact BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)

private theorem sampleList_guess_le (k : ℕ) (r : List Bool) :
    Pr[(fun x => decide (x = r)) <$> BitString.sampleList k] ≤ ((1 / 2 ^ k : ℝ≥0) : ℝ) := by
  simp only [ProbComp.eval_map, BitString.eval_sampleList]
  have hle : ((BitString.uniformList k).bind fun x => PMF.pure (decide (x = r))) true ≤
      ((1 / 2 ^ k : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.bind_apply]
    refine (tsum_le_tsum (g := fun a => if a = r then BitString.uniformList k r else 0)
      fun a => ?_).trans ?_
    · by_cases har : a = r
      · subst har
        simp
      · simp [har, PMF.pure_apply]
    · rw [tsum_ite_eq]
      have hpow : BitString.uniformList k r ≤ (1 / 2 ^ k : ℝ≥0∞) :=
        BitString.uniformList_apply_le k r
      have hcoe : ((1 / 2 ^ k : ℝ≥0) : ℝ≥0∞) = (1 / 2 ^ k : ℝ≥0∞) := by
        simp [one_div, ENNReal.coe_inv (pow_ne_zero k two_ne_zero)]
      exact hcoe ▸ hpow
  simpa only [ENNReal.coe_toReal, PMF.map, Function.comp_def] using
    ENNReal.toReal_mono ENNReal.coe_ne_top hle

private theorem toyWordKEM_encGuess :
    ∀ keys ∈ (ProbComp.eval toyWordKEM.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> toyWordKEM.encaps keys.1] ≤ ((1 / 4 : ℝ≥0) : ℝ) := by
  intro keys _ c
  have h := sampleList_guess_le 2 c
  have heq : Pr[(fun p => decide (p.1 = c)) <$> toyWordKEM.encaps keys.1] =
      Pr[(fun x => decide (x = c)) <$> BitString.sampleList 2] := by
    simp [toyWordKEM, ProbComp.eval_map, PMF.map]
  simpa only [heq] using h.trans (by norm_num)

/-- Genuine uniform 3-bit response-nonce sampler (`rnLen = 3`, `δ = 1/8`) for concrete OHTTP
non-vacuity and security witnesses. -/
private noncomputable def sampleRN3 : ProbComp (List Bool) :=
  BitString.sampleList 3

private theorem sampleRN3_len :
    ∀ rn ∈ (ProbComp.eval sampleRN3).support, rn.length = 3 := fun _ hrn =>
  BitString.length_of_mem_support_uniformList
    (by simpa [sampleRN3, BitString.eval_sampleList] using hrn)

private theorem sampleRN3_guess :
    ∀ r, Pr[(fun rn => decide (rn = r)) <$> sampleRN3] ≤ ((1 / 8 : ℝ≥0) : ℝ) := fun r =>
  (sampleList_guess_le 3 r).trans (by norm_num)

/-- Toy word-level XOR `NonceCipher` with exact correctness and 0-overhead length preservation. -/
private def toyWordAead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool) where
  encrypt k m _ _ := List.zipWith Bool.xor m (k ++ List.replicate m.length false)
  decrypt k c _ _ := some (List.zipWith Bool.xor c (k ++ List.replicate c.length false))

private theorem toyWordAead_correct : toyWordAead.Correct := by
  intro k m d n
  simp only [toyWordAead]
  congr 1
  have hlen : (List.zipWith Bool.xor m (k ++ List.replicate m.length false)).length = m.length := by
    simp
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  simp only [List.getElem_zipWith]
  have hget : (k ++ List.replicate (List.zipWith Bool.xor m
      (k ++ List.replicate m.length false)).length false)[i]'(by simp [hlen]; omega) =
      (k ++ List.replicate m.length false)[i]'(by simp; omega) := by
    simp [hlen]
  have hi2 : i < (k ++ List.replicate m.length false).length := by simp; omega
  rw [hget]
  cases m[i] <;> cases (k ++ List.replicate m.length false)[i]'hi2 <;> rfl

private theorem toyWordAead_length (k m d n : List Bool) :
    (toyWordAead.encrypt k m d n).length = m.length := by
  simp [toyWordAead]

private noncomputable def trivialRelayAdv : OHTTPRelayAdv where
  choose _ := pure ⟨[false], [true], [false], [true], [], [], []⟩
  guess _ := pure false

/-- Non-vacuity witness for modular Relay-Obliviousness (`ohttpRelayIndepResp_adv_le`) on the
genuinely `Correct` cipher `toyWordAead` (`toyWordAead.Correct`) with uniform 3-bit response nonces
`sampleRN3` and non-trivial guessing regime `2 * q₁ * γ = 1 / 2 < 1` (`q₁ = 1`, `γ = 1 / 4`). -/
private theorem nonvacuity_relay_indep_resp :
    let reqKs : List Bool → List Bool → List Bool × List Bool := fun _ _ => ([false], [false])
    let sample1 : ProbComp (List Bool) := pure [false]
    let valid1 : List Bool → List Bool → Bool := fun m₀ m₁ => m₀.length == 1 && m₁.length == 1
    let validN : List Bool → Bool := fun _ => true
    toyWordAead.Correct ∧
    ((2 * (1 : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) < 1) ∧
    Experiment.advantage
        (ohttpRelayIndepRespExperiment toyWordKEM reqKs toyWordAead sampleRN3 sample1 sample1
          valid1 valid1 trivialRelayAdv false)
        (ohttpRelayIndepRespExperiment toyWordKEM reqKs toyWordAead sampleRN3 sample1 sample1
          valid1 valid1 trivialRelayAdv true) ≤
      Experiment.advantage
          (hpkeBaseIndCca2Experiment toyWordKEM reqKs toyWordAead valid1
            (ohttpRelayToHpkeBaseRed toyWordAead sampleRN3 sample1 sample1 valid1 trivialRelayAdv)
            false)
          (hpkeBaseIndCca2Experiment toyWordKEM reqKs toyWordAead valid1
            (ohttpRelayToHpkeBaseRed toyWordAead sampleRN3 sample1 sample1 valid1 trivialRelayAdv)
            true) +
        Experiment.advantage
          (toyWordAead.cpaExperiment sample1 valid1 validN
            (adCPACodec.adapt (ohttpRelayToRespCpaRed toyWordKEM reqKs toyWordAead sampleRN3 sample1
              valid1 valid1 0 trivialRelayAdv)) false)
          (toyWordAead.cpaExperiment sample1 valid1 validN
            (adCPACodec.adapt (ohttpRelayToRespCpaRed toyWordKEM reqKs toyWordAead sampleRN3 sample1
              valid1 valid1 0 trivialRelayAdv)) true) := by
  intro reqKs sample1 valid1 validN
  refine ⟨toyWordAead_correct, by norm_num, ?_⟩
  exact ohttpRelayIndepResp_adv_le toyWordKEM reqKs toyWordAead sampleRN3 sample1 sample1
    valid1 valid1 validN (ctPad := 0) (fun _ _ => rfl)
    (fun _ _ m n => by simp [toyWordAead_length])
    trivialRelayAdv

private def testReqKs : List Bool → List Bool → List Bool × List Bool :=
  fun _ _ => ([false], [false])

private def testExpKs : List Bool → List Bool → List Bool :=
  fun _ _ => [false]

private def testRespKdf : List Bool → List Bool → List Bool × List Bool :=
  fun _ _ => ([false], [false])

private noncomputable def testSample1 : ProbComp (List Bool) :=
  pure [false]

private noncomputable def testSamplePair : ProbComp (List Bool × List Bool) :=
  pure ([false], [false])

private def testValidAll : List Bool → List Bool → Bool :=
  fun _ _ => true

/-- Non-vacuity witness for active-response 7-hop coupled RFC 9458 Relay-Obliviousness
(`ohttpRelay_adv_le`) on the genuinely `Correct` cipher `toyWordAead`, raw fixed-length `enc ++ rn`
salts (`encLen = 2`, `rnLen = 3`), and uniform 3-bit response nonces `sampleRN3` in the non-trivial
guessing regime `2 * q₁ * γ + 2 * q₂ * δ = 3 / 4 < 1` (`q₁ = 1`, `γ = 1/4`, `q₂ = 1`, `δ = 1/8`).
-/
private theorem nonvacuity_coupled_relay :
    toyWordAead.Correct ∧
    ((2 * (1 : ℝ≥0) * (1 / 4 : ℝ≥0) + 2 * (1 : ℝ≥0) * (1 / 8 : ℝ≥0) : ℝ≥0) < 1) ∧
    Experiment.advantage
        (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf toyWordAead sampleRN3 3
          testValidAll testValidAll trivialRelayAdv false)
        (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf toyWordAead sampleRN3 3
          testValidAll testValidAll trivialRelayAdv true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment toyWordKEM (BitString.sampleList 2)
            (ohttpRelayKemRed testReqKs testExpKs testRespKdf toyWordAead sampleRN3 3
              testValidAll testValidAll 2 trivialRelayAdv) false)
          (kemIndCcaExperiment toyWordKEM (BitString.sampleList 2)
            (ohttpRelayKemRed testReqKs testExpKs testRespKdf toyWordAead sampleRN3 3
              testValidAll testValidAll 2 trivialRelayAdv) true) +
        2 * ((1 : ℕ) : ℝ≥0) * (1 / 4 : ℝ≥0) +
        2 * Experiment.advantage
          (kdfPrfExperiment (ohttpCombinedKs testReqKs testExpKs) (BitString.sampleList 2)
            (ohttpSampleReqAndExp testSamplePair testSample1)
            (ohttpRelayHpkeKdfRed toyWordKEM testReqKs testExpKs testRespKdf toyWordAead sampleRN3
              3 testValidAll testValidAll 32 trivialRelayAdv) false)
          (kdfPrfExperiment (ohttpCombinedKs testReqKs testExpKs) (BitString.sampleList 2)
            (ohttpSampleReqAndExp testSamplePair testSample1)
            (ohttpRelayHpkeKdfRed toyWordKEM testReqKs testExpKs testRespKdf toyWordAead sampleRN3
              3 testValidAll testValidAll 32 trivialRelayAdv) true) +
        2 * Experiment.advantage
          (ohttpRespKdfPrfExperiment (fun salt => salt.length == 2 + 3) testRespKdf testSample1
            (ohttpSampleRespKN testSample1 testSample1)
            (ohttpRelayRespKdfRed toyWordKEM testReqKs testExpKs testSamplePair testSample1
              testRespKdf toyWordAead sampleRN3 3 testValidAll testValidAll 32 trivialRelayAdv)
            false)
          (ohttpRespKdfPrfExperiment (fun salt => salt.length == 2 + 3) testRespKdf testSample1
            (ohttpSampleRespKN testSample1 testSample1)
            (ohttpRelayRespKdfRed toyWordKEM testReqKs testExpKs testSamplePair testSample1
              testRespKdf toyWordAead sampleRN3 3 testValidAll testValidAll 32 trivialRelayAdv)
            true) +
        2 * ((1 : ℕ) : ℝ≥0) * (1 / 8 : ℝ≥0) +
        Experiment.advantage
          (aeadIndCcaExperiment toyWordAead testSamplePair testValidAll
            (ohttpRelayReqAeadRed toyWordKEM testReqKs testExpKs testSamplePair testSample1
              testRespKdf toyWordAead sampleRN3 testSample1 testSample1 3 testValidAll 0
              trivialRelayAdv) false)
          (aeadIndCcaExperiment toyWordAead testSamplePair testValidAll
            (ohttpRelayReqAeadRed toyWordKEM testReqKs testExpKs testSamplePair testSample1
              testRespKdf toyWordAead sampleRN3 testSample1 testSample1 3 testValidAll 0
              trivialRelayAdv) true) +
        Experiment.advantage
          (aeadIndCcaExperiment toyWordAead (ohttpSampleRespKN testSample1 testSample1) testValidAll
            (ohttpRelayRespAeadRed toyWordKEM testReqKs testExpKs testSamplePair testSample1
              testRespKdf toyWordAead sampleRN3 testSample1 testSample1 3 testValidAll 0
              trivialRelayAdv) false)
          (aeadIndCcaExperiment toyWordAead (ohttpSampleRespKN testSample1 testSample1) testValidAll
            (ohttpRelayRespAeadRed toyWordKEM testReqKs testExpKs testSamplePair testSample1
              testRespKdf toyWordAead sampleRN3 testSample1 testSample1 3 testValidAll 0
              trivialRelayAdv) true) := by
  refine ⟨toyWordAead_correct, by norm_num, ?_⟩
  exact ohttpRelay_adv_le toyWordKEM toyWordKEM_correct (BitString.sampleList 2)
    testReqKs testExpKs testSamplePair testSample1 testRespKdf toyWordAead sampleRN3
    testSample1 testSample1 2 3 testValidAll testValidAll trivialRelayAdv
    (q₁ := 1) (q₂ := 1) (ssLen := 2) (combCap := 32) (respKnCap := 32) (pad := 0)
    (γ := 1 / 4) (δ := 1 / 8) toyWordKEM_encLen sampleRN3_len
    (fun _ => OracleComp.IsCostBounded.pure _ _) toyWordKEM_encGuess
    (fun _ => OracleComp.IsCostBounded.pure _ _) sampleRN3_guess
    (fun _ _ _ hdec => by
      simp only [toyWordKEM, Option.ite_none_right_eq_some, beq_iff_eq, Option.some.injEq] at hdec
      rcases hdec with ⟨hlen, rfl⟩
      omega)
    (fun _ _ => by simp only [ohttpCombinedKs, testReqKs, testExpKs]; decide)
    (fun rkn hrkn es hes => by
      simp only [testSamplePair, testSample1, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hrkn hes
      subst hrkn
      subst hes
      decide)
    (fun _ _ _ => by simp [testRespKdf])
    (fun k hk n hn => by
      simp only [testSample1, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hk hn
      subst hk
      subst hn
      decide)
    (fun _ ct _ _ m hm => by
      simp only [toyWordAead, Option.some.injEq] at hm
      subst hm
      simp)

/-- Non-vacuity witnesses for adaptive malicious-Target word-level and byte-level
(`Spec.encapsulateRequest`) Target Anonymity (`ohttpTargetAnon_advantage_eq_zero`,
`ohttpTargetAnonSwap_advantage_eq_zero`, `ohttpSpecTargetAnon_advantage_eq_zero`,
`ohttpSpecTargetAnonSwap_advantage_eq_zero`) plus all three library advantage-1 counterexamples
(leaked `clientId`, inconsistent per-client `pk₀ ≠ pk₁`, and distinct byte-level `key_id` under
identical `pkR`). -/
private theorem nonvacuity_target_anon :
    let pkTaggedWordKEM : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([false], [false])
        encaps := fun pk => do
          let c ← BitString.sampleList 2
          return (pk ++ c, c)
        decaps := fun sk ct =>
          if ct.take sk.length == sk && ct.length == sk.length + 2 then
            some (ct.drop sk.length)
          else none }
    let adv1 : OHTTPTargetAnonAdv :=
      { choose := pure ⟨[true, false], [], [], [false], [false], [true], [true]⟩
        guess := fun _ _ => pure false }
    let advSwap : OHTTPTargetAnonSwapAdv :=
      { choose := pure ⟨[true, false], [], [], [false], [true], [true]⟩
        guess := fun _ _ => pure false }
    let specAdv1 : OHTTPSpecTargetAnonAdv :=
      { choose := pure ⟨testHdr, testDHKEM.pkOfSk skR7, asciiBytes "GET /", [0x01], [0x02], []⟩
        guess := fun _ _ => pure false }
    let specAdvSwap : OHTTPSpecTargetAnonSwapAdv :=
      { choose := pure ⟨testHdr, testDHKEM.pkOfSk skR7, asciiBytes "A", asciiBytes "B", []⟩
        guess := fun _ _ => pure false }
    let hdr2 : OHTTPHeader := OHTTPHeader.ofSuite 2 (by decide) testSuite
    Experiment.advantage
        (ohttpTargetAnonExperiment toyWordKEM testReqKs toyWordAead adv1 false)
        (ohttpTargetAnonExperiment toyWordKEM testReqKs toyWordAead adv1 true) = 0 ∧
    Experiment.advantage
        (ohttpTargetAnonSwapExperiment toyWordKEM testReqKs toyWordAead advSwap false)
        (ohttpTargetAnonSwapExperiment toyWordKEM testReqKs toyWordAead advSwap true) = 0 ∧
    Experiment.advantage
        (ohttpSpecTargetAnonExperiment testDHKEM testSuite (pure skE7) specAdv1 false)
        (ohttpSpecTargetAnonExperiment testDHKEM testSuite (pure skE7) specAdv1 true) = 0 ∧
    Experiment.advantage
        (ohttpSpecTargetAnonSwapExperiment testDHKEM testSuite (pure skE7) specAdvSwap false)
        (ohttpSpecTargetAnonSwapExperiment testDHKEM testSuite (pure skE7) specAdvSwap true) = 0 ∧
    Experiment.advantage
        (ohttpTargetAnonLeakedExperiment toyWordKEM testReqKs toyWordAead
          ⟨pure ⟨[true, false], [], [], [false], [false], [true], []⟩,
            fun _ fwd => pure (fwd.1 == encProd encBits encBits ([true], []))⟩ false)
        (ohttpTargetAnonLeakedExperiment toyWordKEM testReqKs toyWordAead
          ⟨pure ⟨[true, false], [], [], [false], [false], [true], []⟩,
            fun _ fwd => pure (fwd.1 == encProd encBits encBits ([true], []))⟩ true) = 1 ∧
    Experiment.advantage
        (ohttpTargetAnonInconsistentKeyExperiment pkTaggedWordKEM testReqKs toyWordAead
          [false] [true] [false] [true] [] [] [false]
          (fun ⟨_, enc, _⟩ => pure (pkTaggedWordKEM.decaps [true] enc).isSome) false)
        (ohttpTargetAnonInconsistentKeyExperiment pkTaggedWordKEM testReqKs toyWordAead
          [false] [true] [false] [true] [] [] [false]
          (fun ⟨_, enc, _⟩ => pure (pkTaggedWordKEM.decaps [true] enc).isSome) true) = 1 ∧
    Experiment.advantage
        (ohttpSpecTargetAnonInconsistentHeaderExperiment testDHKEM testSuite (pure skE7)
          testHdr hdr2 (testDHKEM.pkOfSk skR7) (asciiBytes "GET /") [0x01] [0x02]
          (fun opt => pure (match opt with | some r => r.header == hdr2.toBytes | none => false))
          false)
        (ohttpSpecTargetAnonInconsistentHeaderExperiment testDHKEM testSuite (pure skE7)
          testHdr hdr2 (testDHKEM.pkOfSk skR7) (asciiBytes "GET /") [0x01] [0x02]
          (fun opt => pure (match opt with | some r => r.header == hdr2.toBytes | none => false))
          true) = 1 := by
  intro pkTaggedWordKEM adv1 advSwap specAdv1 specAdvSwap hdr2
  refine ⟨ohttpTargetAnon_advantage_eq_zero _ _ _ _,
    ohttpTargetAnonSwap_advantage_eq_zero _ _ _ _,
    ohttpSpecTargetAnon_advantage_eq_zero _ _ _ _,
    ohttpSpecTargetAnonSwap_advantage_eq_zero _ _ _ _,
    ohttpTargetAnon_broken_of_leaked_clientId _ _ _ (by decide) [true, false] [] [] [false],
    ?_, ?_⟩
  · refine ohttpTargetAnon_broken_of_distinct_pk pkTaggedWordKEM testReqKs toyWordAead
      (pk₀ := [false]) (pk₁ := [true]) (sk₁ := [true]) ?_ ?_ [false] [true] [] [] [false]
    · intro encOut henc
      simp only [pkTaggedWordKEM, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at henc
      obtain ⟨c, _, rfl⟩ := henc
      simp [pkTaggedWordKEM]
    · intro encOut henc
      simp only [pkTaggedWordKEM, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at henc
      obtain ⟨c, hc, rfl⟩ := henc
      have hlen : c.length = 2 :=
        BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)
      simp [pkTaggedWordKEM, hlen]
  · exact (ohttpSpecTargetAnon_broken_of_distinct_keyId testDHKEM testSuite (by decide)
      (by decide) rfl (pure skE7)
      (OHTTPHeader.matchesSuite_ofSuite _ _ _) (OHTTPHeader.matchesSuite_ofSuite _ _ _)
      (by decide) skR7 (asciiBytes "GET /") [0x01] [0x02]).2.2

/- Negative witness demonstrating why the uniform relay shuffle (`coin ← ProbComp.uniform Bool`) in
`ohttpTargetAnonSwapExperiment` is an extra assumption beyond RFC 9458: without shuffling, a
malicious Target decrypting the first forwarded request distinguishes swapped plaintexts
`req₀ = [false] ≠ [true] = req₁` with **exact advantage `1`**. -/
private example :
    let unshuffled (bit : Bool) : Experiment := do
      let enc₀ ← toyWordKEM.encaps [false]
      let rkn₀ := testReqKs enc₀.2 []
      let ct₀ := toyWordAead.encrypt rkn₀.1 (if bit then [true] else [false]) [] rkn₀.2
      let enc₁ ← toyWordKEM.encaps [false]
      let rkn₁ := testReqKs enc₁.2 []
      let ct₁ := toyWordAead.encrypt rkn₁.1 (if bit then [false] else [true]) [] rkn₁.2
      let pair : (List Bool × List Bool × List Bool) × (List Bool × List Bool × List Bool) :=
        (([], enc₀.1, ct₀), ([], enc₁.1, ct₁))
      pure (toyWordAead.decrypt [false] pair.1.2.2 [] [false] == some [true])
    Experiment.advantage (unshuffled false) (unshuffled true) = 1 := by
  intro unshuffled
  have hEval : ∀ b : Bool, ProbComp.eval (unshuffled b) = PMF.pure b := by
    intro b
    cases b <;>
      simp [unshuffled, toyWordKEM, testReqKs, toyWordAead, pmf_norm, PMF.map, Function.comp_def]
  rw [Experiment.advantage, hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

/-- Non-binding 2-bit word KEM whose decapsulation ignores the head bit (`decaps _ [_, b] =
some [b]`), so `flipHeadBit enc` collides on the exact same shared secret `ss` while
preserving ciphertext length `2` and `KEM.Correct`. -/
private noncomputable def collidingWordKEM :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := pure ([false], [false])
  encaps _ := do
    let c ← BitString.sampleList 2
    return (c, c.tail)
  decaps _ c := match c with
    | [_, b] => some [b]
    | _ => none

private theorem collidingWordKEM_enc_len :
    ∀ keys ∈ (ProbComp.eval collidingWordKEM.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (collidingWordKEM.encaps keys.1)).support,
        encOut.1.length = 2 := by
  intro keys _ encOut henc
  simp only [collidingWordKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at henc
  obtain ⟨c, hc, rfl⟩ := henc
  exact BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)

private theorem collidingWordKEM_correct_and_collide :
    collidingWordKEM.Correct ∧
    (∀ keys ∈ (ProbComp.eval collidingWordKEM.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (collidingWordKEM.encaps keys.1)).support,
        collidingWordKEM.decaps keys.2 (flipHeadBit encOut.1) = some encOut.2) := by
  have hmem : ∀ keys ∈ (ProbComp.eval collidingWordKEM.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (collidingWordKEM.encaps keys.1)).support,
        ∃ a b, encOut = ([a, b], [b]) := by
    intro keys _ encOut henc
    simp only [collidingWordKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at henc
    obtain ⟨c, hc, rfl⟩ := henc
    have hlen : c.length = 2 :=
      BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)
    match c, hlen with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  refine ⟨fun keys hk encOut he => ?_, fun keys hk encOut he => ?_⟩
  · obtain ⟨a, b, rfl⟩ := hmem keys hk encOut he; rfl
  · obtain ⟨a, b, rfl⟩ := hmem keys hk encOut he; rfl

/-- Non-vacuity witness for intermediate selective shared-exporter-secret binding
(`ohttpSelectiveSharedExpBinding_succProb_le`) and the fixed-length `E.decaps`-backed
missing-`enc`-in-salt splicing counterexample (`ohttpBindingNoEncInSalt_broken_of_kemCollision`)
on the explicit colliding KEM `collidingWordKEM` with uniform 3-bit response nonces `sampleRN3`. -/
private theorem nonvacuity_binding_and_counterexample :
    let expKs : List Bool → List Bool → List Bool := fun _ _ => [false]
    let respKdf : List Bool → List Bool → List Bool × List Bool := fun _ _ => ([false], [false])
    let sample1 : ProbComp (List Bool) := pure [false]
    let validR : List Bool → Bool := fun _ => true
    let adv : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery) :=
      fun _ => pure none
    Game.succProbability (ProbComp.eval
        (ohttpSelectiveSharedExpBindingExperiment toyWordKEM expKs respKdf toyWordAead sampleRN3
          2 3 validR [] [false] adv)) ≤
      Experiment.advantage
          (toyWordKEM.cpaExperiment (BitString.sampleList 2)
            (ohttpSelectiveBindingKemRed expKs respKdf toyWordAead sampleRN3 2 3 validR [] [false]
              adv) false)
          (toyWordKEM.cpaExperiment (BitString.sampleList 2)
            (ohttpSelectiveBindingKemRed expKs respKdf toyWordAead sampleRN3 2 3 validR [] [false]
              adv) true) +
        Experiment.advantage
          (kdfPrfExperiment (ohttpExpAsPair expKs) (BitString.sampleList 2)
            (ohttpSampleExpAsPair sample1)
            (ohttpSelectiveBindingExpKdfRed toyWordKEM respKdf toyWordAead sampleRN3 2 3 validR []
              [false] 16 adv) false)
          (kdfPrfExperiment (ohttpExpAsPair expKs) (BitString.sampleList 2)
            (ohttpSampleExpAsPair sample1)
            (ohttpSelectiveBindingExpKdfRed toyWordKEM respKdf toyWordAead sampleRN3 2 3 validR []
              [false] 16 adv) true) +
        Experiment.advantage
          (ohttpRespKdfPrfExperiment (fun salt => salt.length == 2 + 3) respKdf sample1
            (ohttpSampleRespKN sample1 sample1)
            (ohttpSelectiveBindingRespKdfRed toyWordKEM toyWordAead sampleRN3 2 3 validR [false]
              16 adv) false)
          (ohttpRespKdfPrfExperiment (fun salt => salt.length == 2 + 3) respKdf sample1
            (ohttpSampleRespKN sample1 sample1)
            (ohttpSelectiveBindingRespKdfRed toyWordKEM toyWordAead sampleRN3 2 3 validR [false]
              16 adv) true) +
        Game.succProbability (ProbComp.eval (toyWordAead.ciGame sample1 validR validR
            (ohttpSelectiveBindingSameCiRed toyWordKEM toyWordAead sampleRN3 sample1 sample1 2 3
              validR [false] 8 adv))) +
        Game.succProbability (ProbComp.eval (toyWordAead.ciGame sample1 validR validR
            (ohttpSelectiveBindingFreshCiRed toyWordKEM toyWordAead sampleRN3 sample1 sample1 2 3
              validR [false] adv))) ∧
    collidingWordKEM.Correct ∧
    Game.succProbability (ProbComp.eval
        (ohttpBindingNoEncInSaltExperiment collidingWordKEM expKs respKdf toyWordAead sampleRN3 2 3
          validR [] [false] (ohttpCrossRequestSpliceAdv [true]))) = 1 := by
  intro expKs respKdf sample1 validR adv
  refine ⟨?_, collidingWordKEM_correct_and_collide.1, ?_⟩
  · refine ohttpSelectiveSharedExpBinding_succProb_le toyWordKEM (BitString.sampleList 2) sample1
      expKs respKdf toyWordAead sampleRN3 sample1 sample1 2 3 validR validR [] [false] adv
      (expCap := 16) (respKnCap := 16) (ctCap := 8) toyWordKEM_encLen sampleRN3_len ?_ ?_ ?_ ?_
      rfl (fun _ _ => rfl) ?_
    · intro _
      decide
    · intro es hes
      simp only [sample1, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hes
      subst hes
      decide
    · intro _ _ _
      decide
    · intro k hk n hn
      simp only [sample1, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hk hn
      subst hk
      subst hn
      decide
    · intro _ _ _
      simp [toyWordAead]
  · exact ohttpBindingNoEncInSalt_broken_of_kemCollision collidingWordKEM expKs respKdf toyWordAead
      toyWordAead_correct sampleRN3 2 3 (by omega) (by omega) collidingWordKEM_enc_len sampleRN3_len
      collidingWordKEM_correct_and_collide.2 validR [] [false] [true] rfl

/-- Non-vacuity witness for both byte-level (`succProbability_chunkCIExperiment_noFinalAAD_eq_one`)
and word-level (`ohttpChunkedNoFinalAAD_truncation_succProb_eq_one`,
`not_ohttpChunkedNoFinalAAD_truncation_negligible`, plus PPT certificates
`isOraclePPT_ohttpChunkedCPARed`, `isOraclePPT_ohttpChunkedCIRed`,
`isOraclePPT_ohttpChunkedNoFinalAADTruncAdv`) Chunked OHTTP streaming theorems. -/
private theorem nonvacuity_chunked_streaming_and_ppt :
    let E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      fun _ => toyWordAead
    let sampleKey : ℕ → ProbComp (List Bool) := fun _ => pure [false]
    let nonceLen : ℕ → ℕ := fun n => n + 1
    let validMsg : ℕ → List Bool → Bool := fun _ _ => true
    let validPair : ℕ → List Bool → List Bool → Bool := fun _ _ _ => true
    let ctBound : ℕ → ℕ → ℕ := fun _ m => m
    let m₀ : ℕ → List Bool := fun _ => [false]
    let m₁ : ℕ → List Bool := fun _ => [true]
    (Game.succProbability (ProbComp.eval
        (chunkCIExperiment taggedByteAead (pure [0x01, 0x02, 0x03, 0x04])
          (MultiChunkConfig.single (chunkedOHTTPConfigNoFinalAAD 4 [0xa0, 0xb0, 0xc0, 0xd0]))
          (truncationPrefixAdversary (asciiBytes "a") (asciiBytes "b")))) = 1) ∧
    (∀ n, Game.succProbability (ProbComp.eval
        (ohttpChunkedNoFinalAADTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
          (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n []))) = 1) ∧
    ¬ Negligible (fun n => Game.succProbability (ProbComp.eval
        (ohttpChunkedNoFinalAADTruncationGame (E n) (sampleKey n) (nonceLen n) (validMsg n)
          (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound n [])))) ∧
    IsOraclePPT encOHTTPChunkStreamOpt
      (ohttpChunkedNoFinalAADTruncAdv m₀ m₁ ctBound) ∧
    IsOraclePPT encBool
      (ohttpChunkedCPARed nonceLen validPair ctBound fun _ _ => pure false) ∧
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (ohttpChunkedCIRed nonceLen validMsg ctBound fun _ _ => pure none) := by
  intro E sampleKey nonceLen validMsg validPair ctBound m₀ m₁
  let validNonce : ℕ → List Bool → Bool := fun _ _ => true
  have hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n) :=
    fun _ _ _ m _ _ _ _ => by simp [E, ctBound, toyWordAead_length]
  have hNoncePoly : ComputableInPolyTime nonceLen encUnary encUnary := by
    dsimp only [nonceLen]; realize_ppt
  have hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    dsimp only [ctBound]; realize_ppt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact succProbability_chunkCIExperiment_noFinalAAD_eq_one taggedByteAead taggedByteAead_correct
      (pure [0x01, 0x02, 0x03, 0x04]) (nN := 4) (by decide) [0xa0, 0xb0, 0xc0, 0xd0]
      (asciiBytes "a") (asciiBytes "b")
  · intro n
    exact ohttpChunkedNoFinalAAD_truncation_succProb_eq_one (E n) (sampleKey n) (nonceLen n)
      (validMsg n) (validNonce n) ctBound m₀ m₁ n (Nat.succ_le_succ (Nat.zero_le n))
      (fun _ _ => rfl) rfl rfl (hCt n) toyWordAead_correct
  · exact not_ohttpChunkedNoFinalAAD_truncation_negligible
      (fun n => Nat.succ_le_succ (Nat.zero_le n))
      (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hCt (fun _ => toyWordAead_correct)
  · exact isOraclePPT_ohttpChunkedNoFinalAADTruncAdv (.const [false]) (.const [true]) hCtPoly
  · exact isOraclePPT_ohttpChunkedCPARed hNoncePoly (.const true) hCtPoly
      (by realize_ppt)
  · exact isOraclePPT_ohttpChunkedCIRed hNoncePoly (.const true) hCtPoly
      (by realize_ppt)

/-! ### 4. Negative Witnesses (Probability-1 / Advantage-1 Attacks on Insecure Cipher) -/

/-- Trivially insecure identity cipher (`encrypt = id`, `decrypt = some`) witnessing that every
computational OHTTP security game is genuinely breakable (non-vacuous). -/
private def brokenWordAead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool) where
  encrypt _ m _ _ := m
  decrypt _ c _ _ := some c

private noncomputable def brokenRelayAdv : OHTTPRelayAdv where
  choose _ := pure ⟨[false], [true], [false], [true], [], [], []⟩
  guess ch := pure (ch.ctReq == [true])

private noncomputable def brokenRelayUnlinkAdv : OHTTPRelayUnlinkAdv where
  choose _ := pure ⟨[false], [true], [false], [true], [], [], []⟩
  guess ch := pure (ch.session₀.ctReq == [true])

private theorem negative_witness_ohttpRelayIndepRespExperiment :
    Experiment.advantage
      (ohttpRelayIndepRespExperiment toyWordKEM testReqKs brokenWordAead sampleRN3 testSample1
        testSample1 testValidAll testValidAll brokenRelayAdv false)
      (ohttpRelayIndepRespExperiment toyWordKEM testReqKs brokenWordAead sampleRN3 testSample1
        testSample1 testValidAll testValidAll brokenRelayAdv true) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpRelayIndepRespExperiment toyWordKEM testReqKs brokenWordAead sampleRN3
        testSample1 testSample1 testValidAll testValidAll brokenRelayAdv b) = PMF.pure b := by
    intro b
    cases b <;> simp [ohttpRelayIndepRespExperiment, toyWordKEM, testReqKs, brokenWordAead,
      sampleRN3, testSample1, testValidAll, brokenRelayAdv, PMF.map, Function.comp_def,
      PMF.bind_const]
  rw [Experiment.advantage, hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private theorem negative_witness_ohttpRelayExperiment :
    Experiment.advantage
      (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead sampleRN3 3
        testValidAll testValidAll brokenRelayAdv false)
      (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead sampleRN3 3
        testValidAll testValidAll brokenRelayAdv true) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpRelayExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead
        sampleRN3 3 testValidAll testValidAll brokenRelayAdv b) = PMF.pure b := by
    intro b
    cases b <;> simp [ohttpRelayExperiment, toyWordKEM, brokenWordAead, sampleRN3, testValidAll,
      brokenRelayAdv, PMF.map, Function.comp_def, PMF.bind_const]
  rw [Experiment.advantage, hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private theorem negative_witness_ohttpRelayUnlinkExperiment :
    Experiment.advantage
      (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead
        sampleRN3 3 testValidAll testValidAll brokenRelayUnlinkAdv false)
      (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs testRespKdf brokenWordAead
        sampleRN3 3 testValidAll testValidAll brokenRelayUnlinkAdv true) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs testRespKdf
        brokenWordAead sampleRN3 3 testValidAll testValidAll brokenRelayUnlinkAdv b) =
      PMF.pure b := by
    intro b
    cases b <;> simp [ohttpRelayUnlinkExperiment, toyWordKEM, brokenWordAead, sampleRN3,
      testValidAll, brokenRelayUnlinkAdv, PMF.map, Function.comp_def, PMF.bind_const]
  rw [Experiment.advantage, hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private example :
    let validSalt : List Bool → Bool := fun s => s.length == 5
    let D : FunctionOracleComp Unit Bool := do
      let r ← ProbOracleComp.query ((), [false, false, false, false, false])
      return (r == encProd encBits encBits ([false], [false]))
    Experiment.advantage
      (ohttpRespKdfPrfExperiment validSalt testRespKdf testSample1
        (ohttpSampleRespKN (pure [true]) (pure [true])) D false)
      (ohttpRespKdfPrfExperiment validSalt testRespKdf testSample1
        (ohttpSampleRespKN (pure [true]) (pure [true])) D true) = 1 := by
  intro validSalt D
  have h0 : ProbComp.eval (ohttpRespKdfPrfExperiment validSalt testRespKdf testSample1
      (ohttpSampleRespKN (pure [true]) (pure [true])) D false) = PMF.pure true := by
    simp [ohttpRespKdfPrfExperiment, validSalt, testRespKdf, testSample1, D, runWith_norm,
      pmf_norm]
  have h1 : ProbComp.eval (ohttpRespKdfPrfExperiment validSalt testRespKdf testSample1
      (ohttpSampleRespKN (pure [true]) (pure [true])) D true) = PMF.pure false := by
    simp only [ohttpRespKdfPrfExperiment, ↓reduceIte, ProbComp.eval_map,
      ProbOracleComp.eval_runState]
    simp [validSalt, ohttpSampleRespKN, D, eval_cachedSamplerOracle, cachedDistOracle,
      Cslib.memoize, runWith_norm, pmf_norm]
  rw [Experiment.advantage, h0, h1]
  simp [Game.advantage, Game.succProbability]

/- Active-response negative witness (1): a deterministic/constant response nonce
`sampleRN := pure [false]` breaks `ohttpRelayExperiment` with **exact advantage `1`** on the
genuinely `Correct` cipher `toyWordAead` for **any** response KDF `respKdf`, via a single Phase-2
`kind = 1` Gateway replay query on the challenge request. -/
private example
    (respKdf : List Bool → List Bool → List Bool × List Bool) :
    let replayAdv : OHTTPRelayAdv :=
      { choose := fun _ => pure ⟨[false], [false], [false], [true], [], [], []⟩
        guess := fun ch => do
          let r ← ProbOracleComp.query
            ((), encOHTTPPhase2Query ⟨1, ch.enc, [], [], ch.ctReq, [true], [], []⟩)
          return (r ==
            encSilentOption encBits (some (encProd encBits encBits ([false], ch.ctResp)))) }
    Experiment.advantage
      (ohttpRelayExperiment toyWordKEM testReqKs testExpKs respKdf toyWordAead (pure [false]) 1
        testValidAll testValidAll replayAdv false)
      (ohttpRelayExperiment toyWordKEM testReqKs testExpKs respKdf toyWordAead (pure [false]) 1
        testValidAll testValidAll replayAdv true) = 1 := by
  intro replayAdv
  have hNe : ∀ k n, toyWordAead.encrypt k [true] [] n ≠ toyWordAead.encrypt k [false] [] n := by
    intro k n h
    have h1 := toyWordAead_correct k [true] [] n
    have h0 := toyWordAead_correct k [false] [] n
    rw [h] at h1
    simp [h0] at h1
  have hEval : ∀ b : Bool, ProbComp.eval (ohttpRelayExperiment toyWordKEM testReqKs testExpKs
      respKdf toyWordAead (pure [false]) 1 testValidAll testValidAll replayAdv b) = PMF.pure b := by
    intro b
    simp only [ohttpRelayExperiment, replayAdv, toyWordKEM, testValidAll, Bool.and_self, ↓reduceIte,
      runWith_norm, pmf_norm, ohttpRelayPhase2Oracle, decOHTTPPhase2Query.decode_enc]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ => ?_
    cases b
    · simp [beq_eq_false_iff_ne.mpr (hNe _ _)]
    · simp
  rw [Experiment.advantage, hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

/- Active-response negative witness (2): an unauthenticated/malleable cipher (`toyWordAead`) breaks
`ohttpRelayExperiment` with **exact advantage `1`** even under uniform 3-bit response nonces
`sampleRN3` and **any** response KDF `respKdf`, via a single Phase-2 `kind = 2` Client response
decapsulation query on `flipHeadBit ch.ctResp`. -/
private example
    (respKdf : List Bool → List Bool → List Bool × List Bool) :
    let flipAdv : OHTTPRelayAdv :=
      { choose := fun _ => pure ⟨[false], [false], [false], [true], [], [], []⟩
        guess := fun ch => do
          let q : OHTTPPhase2Query :=
            ⟨2, [], [], [], [], [], ch.responseNonce, flipHeadBit ch.ctResp⟩
          let r ← ProbOracleComp.query ((), encOHTTPPhase2Query q)
          return (r == encSilentOption encBits (some [false])) }
    Experiment.advantage
      (ohttpRelayExperiment toyWordKEM testReqKs testExpKs respKdf toyWordAead sampleRN3 3
        testValidAll testValidAll flipAdv false)
      (ohttpRelayExperiment toyWordKEM testReqKs testExpKs respKdf toyWordAead sampleRN3 3
        testValidAll testValidAll flipAdv true) = 1 := by
  intro flipAdv
  have hFlip : ∀ k n (b : Bool),
      flipHeadBit (toyWordAead.encrypt k [b] [] n) ≠ toyWordAead.encrypt k [b] [] n ∧
      toyWordAead.decrypt k (flipHeadBit (toyWordAead.encrypt k [b] [] n)) [] n = some [!b] := by
    intro k n b
    cases k with
    | nil => cases b <;> simp [toyWordAead, flipHeadBit]
    | cons k0 _ => cases k0 <;> cases b <;> simp [toyWordAead, flipHeadBit]
  have hEval : ∀ b : Bool, ProbComp.eval (ohttpRelayExperiment toyWordKEM testReqKs testExpKs
      respKdf toyWordAead sampleRN3 3 testValidAll testValidAll flipAdv b) = PMF.pure b := by
    intro b
    simp only [ohttpRelayExperiment, flipAdv, toyWordKEM, testValidAll, Bool.and_self, ↓reduceIte,
      runWith_norm, pmf_norm, ohttpRelayPhase2Oracle, decOHTTPPhase2Query.decode_enc]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun rn hrn => ?_
    have hrn3 : rn.length = 3 := sampleRN3_len rn hrn
    obtain ⟨hne, hdec⟩ := hFlip (respKdf (testExpKs c []) (c ++ rn)).1
      (respKdf (testExpKs c []) (c ++ rn)).2 b
    have hnot : (((rn, flipHeadBit (toyWordAead.encrypt (respKdf (testExpKs c []) (c ++ rn)).1
        [b] [] (respKdf (testExpKs c []) (c ++ rn)).2)) ==
        (rn, toyWordAead.encrypt (respKdf (testExpKs c []) (c ++ rn)).1 [b] []
          (respKdf (testExpKs c []) (c ++ rn)).2)) || rn.length != 3) = false := by
      simp [hrn3, hne]
    cases b <;> simp [hnot, hdec, encSilentOption, encOption]
  rw [Experiment.advantage, hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

/- Active-response unlinkability witnesses exercising `encOHTTPUnlinkPhase2Query` on
`ohttpRelayUnlinkExperiment` (`ohttpUnlinkPhase2Oracle`):
1. `kind = 1` Gateway replay on Client 0's session breaks unlinkability with **exact advantage `1`**
   under deterministic `sampleRN := pure [false]` for any `respKdf`.
2. `kind = 2` Client 0 (`slot = false`) response decapsulation on `flipHeadBit ch.session₀.ctResp`
   breaks unlinkability with **exact advantage `1`** on malleable `toyWordAead` even under uniform
   3-bit `sampleRN3` for any `respKdf`. -/
private example
    (respKdf : List Bool → List Bool → List Bool × List Bool) :
    let replayUnlinkAdv : OHTTPRelayUnlinkAdv :=
      { choose := fun _ => pure ⟨[false], [false], [false], [true], [], [], []⟩
        guess := fun ch => do
          let q : OHTTPUnlinkPhase2Query :=
            ⟨1, false, ch.session₀.enc, [], [], ch.session₀.ctReq, [true], [], []⟩
          let r ← ProbOracleComp.query ((), encOHTTPUnlinkPhase2Query q)
          return (r == encSilentOption encBits
            (some (encProd encBits encBits ([false], ch.session₀.ctResp)))) }
    let flipUnlinkAdv : OHTTPRelayUnlinkAdv :=
      { choose := fun _ => pure ⟨[false], [false], [false], [true], [], [], []⟩
        guess := fun ch => do
          let q : OHTTPUnlinkPhase2Query :=
            ⟨2, false, [], [], [], [], [], ch.session₀.responseNonce,
              flipHeadBit ch.session₀.ctResp⟩
          let r ← ProbOracleComp.query ((), encOHTTPUnlinkPhase2Query q)
          return (r == encSilentOption encBits (some [false])) }
    Experiment.advantage
        (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs respKdf toyWordAead
          (pure [false]) 1 testValidAll testValidAll replayUnlinkAdv false)
        (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs respKdf toyWordAead
          (pure [false]) 1 testValidAll testValidAll replayUnlinkAdv true) = 1 ∧
    Experiment.advantage
        (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs respKdf toyWordAead
          sampleRN3 3 testValidAll testValidAll flipUnlinkAdv false)
        (ohttpRelayUnlinkExperiment toyWordKEM testReqKs testExpKs respKdf toyWordAead
          sampleRN3 3 testValidAll testValidAll flipUnlinkAdv true) = 1 := by
  intro replayUnlinkAdv flipUnlinkAdv
  have hNe : ∀ k n, toyWordAead.encrypt k [true] [] n ≠ toyWordAead.encrypt k [false] [] n := by
    intro k n h
    have h1 := toyWordAead_correct k [true] [] n
    have h0 := toyWordAead_correct k [false] [] n
    rw [h] at h1
    simp [h0] at h1
  have hFlip : ∀ k n (b : Bool),
      flipHeadBit (toyWordAead.encrypt k [b] [] n) ≠ toyWordAead.encrypt k [b] [] n ∧
      toyWordAead.decrypt k (flipHeadBit (toyWordAead.encrypt k [b] [] n)) [] n = some [!b] := by
    intro k n b
    cases k with
    | nil => cases b <;> simp [toyWordAead, flipHeadBit]
    | cons k0 _ => cases k0 <;> cases b <;> simp [toyWordAead, flipHeadBit]
  refine ⟨?_, ?_⟩
  · have hEval : ∀ b : Bool, ProbComp.eval (ohttpRelayUnlinkExperiment toyWordKEM testReqKs
        testExpKs respKdf toyWordAead (pure [false]) 1 testValidAll testValidAll
        replayUnlinkAdv b) = PMF.pure b := by
      intro b
      simp only [ohttpRelayUnlinkExperiment, replayUnlinkAdv, toyWordKEM, testValidAll,
        Bool.and_self, ↓reduceIte, runWith_norm, pmf_norm, ohttpUnlinkPhase2Oracle,
        decOHTTPUnlinkPhase2Query.decode_enc]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c₀ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
      cases b
      · simp [beq_eq_false_iff_ne.mpr (hNe _ _)]
      · simp
    rw [Experiment.advantage, hEval false, hEval true]
    simp [Game.advantage, Game.succProbability]
  · have hEval : ∀ b : Bool, ProbComp.eval (ohttpRelayUnlinkExperiment toyWordKEM testReqKs
        testExpKs respKdf toyWordAead sampleRN3 3 testValidAll testValidAll
        flipUnlinkAdv b) = PMF.pure b := by
      intro b
      simp only [ohttpRelayUnlinkExperiment, flipUnlinkAdv, toyWordKEM, testValidAll,
        Bool.and_self, ↓reduceIte, runWith_norm, pmf_norm, ohttpUnlinkPhase2Oracle,
        decOHTTPUnlinkPhase2Query.decode_enc]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c₀ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun rn₀ hrn₀ =>
          Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
            Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
      have hrn3 : rn₀.length = 3 := sampleRN3_len rn₀ hrn₀
      obtain ⟨hne, hdec⟩ := hFlip (respKdf (testExpKs c₀ []) (c₀ ++ rn₀)).1
        (respKdf (testExpKs c₀ []) (c₀ ++ rn₀)).2 b
      have hnot : (((rn₀, flipHeadBit (toyWordAead.encrypt
          (respKdf (testExpKs c₀ []) (c₀ ++ rn₀)).1 [b] []
          (respKdf (testExpKs c₀ []) (c₀ ++ rn₀)).2)) ==
          (rn₀, toyWordAead.encrypt (respKdf (testExpKs c₀ []) (c₀ ++ rn₀)).1 [b] []
            (respKdf (testExpKs c₀ []) (c₀ ++ rn₀)).2)) || rn₀.length != 3) = false := by
        simp [hrn3, hne]
      cases b <;> simp [hnot, hdec, encSilentOption, encOption]
    rw [Experiment.advantage, hEval false, hEval true]
    simp [Game.advantage, Game.succProbability]

/- Negative 2-query witness explaining why unrestricted `HPKE.kdfPrfExperiment` cannot hold over
variable-length raw `enc ++ rn` salts or RFC 5869 `HKDF-Extract`:
1. Variable-length raw concatenation collides (`[false] ++ [true, false] = [false, true] ++ [false]`
   for distinct pairs `([false], [true, false]) ≠ ([false, true], [false])`).
2. RFC 5869 `HKDF.hkdfExtractWith_nil_eq_zeros` maps distinct salts `[] ≠ bytesToBitsBE [0]` (one
   zero byte) to identical extracted PRKs, breaking unrestricted `kdfPrfExperiment` with **exact
   advantage `3 / 4`** against 2-bit uniform outputs. -/
private example
    (mac : List Byte → List Byte → List Byte) :
    let kdf : List Bool → List Bool → List Bool × List Bool := fun es salt =>
      (bytesToBitsBE (HKDF.hkdfExtractWith mac 1 ((bitsToBytesBE? salt).getD [])
        ((bitsToBytesBE? es).getD [])), [])
    let D : FunctionOracleComp Unit Bool := do
      let r₀ ← ProbOracleComp.query ((), [])
      let r₁ ← ProbOracleComp.query ((), bytesToBitsBE [0])
      return (r₀ == r₁)
    (([false], [true, false]) ≠ ([false, true], [false]) ∧
      [false] ++ [true, false] = [false, true] ++ [false]) ∧
    Experiment.advantage
      (kdfPrfExperiment kdf testSample1 (ohttpSampleRespKN (BitString.sampleList 2) (pure [])) D
        false)
      (kdfPrfExperiment kdf testSample1 (ohttpSampleRespKN (BitString.sampleList 2) (pure [])) D
        true) = 3 / 4 := by
  intro kdf D
  refine ⟨by decide, ?_⟩
  have h0 : ProbComp.eval (kdfPrfExperiment kdf testSample1
      (ohttpSampleRespKN (BitString.sampleList 2) (pure [])) D false) = PMF.pure true := by
    have hNil : (bitsToBytesBE? []).getD [] = [] := rfl
    have hZero : (bitsToBytesBE? (bytesToBitsBE [0])).getD [] = List.replicate 1 0 := by
      simp [bitsToBytesBE?_bytesToBitsBE]
    simp only [kdfPrfExperiment, kdf, testSample1, D, Bool.false_eq_true, ↓reduceIte, runWith_norm,
      pmf_norm, hNil, hZero, HKDF.hkdfExtractWith_nil_eq_zeros mac 1, beq_self_eq_true]
  have h1 : Game.succProbability (ProbComp.eval (kdfPrfExperiment kdf testSample1
      (ohttpSampleRespKN (BitString.sampleList 2) (pure [])) D true)) = 1 / 4 := by
    have hNe : (bytesToBitsBE [0] == ([] : List Bool)) = false :=
      beq_eq_false_iff_ne.mpr fun h => by
        have hlen := congrArg List.length h
        simp [length_bytesToBitsBE] at hlen
    let eqP (k₀ k₁ : List Bool) : ℝ≥0∞ :=
      (PMF.pure (encProd encBits encBits (k₀, []) == encProd encBits encBits (k₁, []))) true
    have hP : (ProbComp.eval (kdfPrfExperiment kdf testSample1
        (ohttpSampleRespKN (BitString.sampleList 2) (pure [])) D true)) true = (1 / 4 : ℝ≥0∞) := by
      simp only [kdfPrfExperiment, ohttpSampleRespKN, D, ↓reduceIte, ProbOracleComp.eval_runState,
        cachedSamplerOracle, Cslib.memoize, List.lookup_nil, List.lookup_cons, hNe, runWith_norm,
        pmf_norm, PMF.map, Function.comp_def, BitString.eval_sampleList, PMF.bind_apply]
      have hInner : ∀ k₀ ∈ (BitString.uniformList 2).support,
          (∑' k₁, BitString.uniformList 2 k₁ * eqP k₀ k₁) = (1 / 4 : ℝ≥0∞) := by
        intro k₀ hk₀
        have hlen := BitString.length_of_mem_support_uniformList hk₀
        have hEq : (fun k₁ => BitString.uniformList 2 k₁ * eqP k₀ k₁) =
            fun k₁ => if k₁ = k₀ then BitString.uniformList 2 k₀ else 0 := by
          funext k₁
          by_cases h : k₁ = k₀
          · subst h
            simp [eqP]
          · simp [eqP, h, Ne.symm h]
        rw [hEq, tsum_ite_eq, BitString.uniformList_apply]
        simp [hlen]
        norm_num
      have hSum : (∑' k₀, BitString.uniformList 2 k₀ *
          (∑' k₁, BitString.uniformList 2 k₁ * eqP k₀ k₁)) =
          ∑' k₀, BitString.uniformList 2 k₀ * (1 / 4 : ℝ≥0∞) := by
        refine tsum_congr fun k₀ => ?_
        by_cases hk₀ : k₀ ∈ (BitString.uniformList 2).support
        · rw [hInner k₀ hk₀]
        · have h0k : BitString.uniformList 2 k₀ = 0 :=
            not_ne_iff.mp ((PMF.mem_support_iff _ _).not.mp hk₀)
          simp [h0k]
      change (∑' k₀, BitString.uniformList 2 k₀ *
        (∑' k₁, BitString.uniformList 2 k₁ * eqP k₀ k₁)) = 1 / 4
      rw [hSum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have h4 : (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by norm_num
    rw [Game.succProbability, hP, h4, ENNReal.toNNReal_coe]
  rw [Experiment.advantage, Game.advantage, h0, h1]
  ext
  simp only [Game.succProbability, nnDist, NNReal.dist_eq, PMF.pure_apply_self,
    ENNReal.toNNReal_one, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]
  norm_num
  rfl

private theorem negative_witness_ohttpSelectiveSharedExpBindingExperiment :
    Game.succProbability (ProbComp.eval
      (ohttpSelectiveSharedExpBindingExperiment toyWordKEM testExpKs testRespKdf brokenWordAead
        sampleRN3 2 3 (fun _ => true) [] [false]
        (fun inp => pure (some ⟨inp.rnStar, true :: inp.ctHonest⟩)))) = 1 := by
  have hEval :
      ProbComp.eval (ohttpSelectiveSharedExpBindingExperiment toyWordKEM testExpKs testRespKdf
        brokenWordAead sampleRN3 2 3 (fun _ => true) [] [false]
        (fun inp => pure (some ⟨inp.rnStar, true :: inp.ctHonest⟩))) = PMF.pure true := by
    simp only [ohttpSelectiveSharedExpBindingExperiment, toyWordKEM, testExpKs, testRespKdf,
      brokenWordAead, sampleRN3, runWith_norm, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun rn hrn => ?_
    have hlen : rn.length = 3 :=
      BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hrn)
    simp [hlen]
  rw [hEval]
  simp [Game.succProbability]

private theorem negative_witness_ohttpRespBindingGame :
    Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame (fun _ => 1) (fun _ => 0) (fun _ => 1)
        (fun _ => BitString.sampleList 1) (fun _ _ => [false, false])
        (fun _ => brokenWordAead) (fun _ _ => true) (fun _ => [false])
        (fun _ _ => pure (some ⟨[], [true]⟩)) 1)) = 1 := by
  have hEval :
      ProbComp.eval (ohttpRespBindingGame (fun _ => 1) (fun _ => 0) (fun _ => 1)
        (fun _ => BitString.sampleList 1) (fun _ _ => [false, false]) (fun _ => brokenWordAead)
        (fun _ _ => true) (fun _ => [false]) (fun _ _ => pure (some ⟨[], [true]⟩)) 1) =
        PMF.pure true := by
    simp [ohttpRespBindingGame, brokenWordAead, PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

private noncomputable def brokenChunkCPATypedAdv :
    ProbOracleComp (fun _ : OHTTPChunkCPAQuery => Option (List Bool)) Bool := do
  match ← ProbOracleComp.query ⟨[false], [true], true⟩ with
  | some ct => return (ct == [true])
  | none => return false

private theorem negative_witness_ohttpChunkedCPAExperiment :
    Game.advantage
      (ProbComp.eval (ohttpChunkedCPAExperiment brokenWordAead testSample1 1 testValidAll
        brokenChunkCPATypedAdv false))
      (ProbComp.eval (ohttpChunkedCPAExperiment brokenWordAead testSample1 1 testValidAll
        brokenChunkCPATypedAdv true)) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpChunkedCPAExperiment brokenWordAead testSample1 1 testValidAll
        brokenChunkCPATypedAdv b) = PMF.pure b := by
    intro b
    simp only [ohttpChunkedCPAExperiment, testSample1, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    cases b <;> simp [brokenChunkCPATypedAdv, ohttpChunkedCPAOracle, brokenWordAead, testValidAll,
      runWith_norm, pmf_norm, PMF.bind_const]
  rw [hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private noncomputable def brokenChunkCPAWordAdv : FunctionOracleComp Unit Bool := do
  let r ← ProbOracleComp.query ((), encOHTTPChunkCPAQuery ⟨[false], [true], true⟩)
  return (r == encSilentOption encBits (some [true]))

private theorem negative_witness_ohttpChunkedCPAGame :
    Game.advantage
      (ProbComp.eval (ohttpChunkedCPAGame brokenWordAead testSample1 1 testValidAll
        brokenChunkCPAWordAdv false))
      (ProbComp.eval (ohttpChunkedCPAGame brokenWordAead testSample1 1 testValidAll
        brokenChunkCPAWordAdv true)) = 1 := by
  have hEval : ∀ b : Bool,
      ProbComp.eval (ohttpChunkedCPAGame brokenWordAead testSample1 1 testValidAll
        brokenChunkCPAWordAdv b) = PMF.pure b := by
    intro b
    have hdec : decodeOHTTPChunkCPAQuery [true, false, false, true, true, false, true] =
        some ⟨[false], [true], true⟩ :=
      (decodeOHTTPChunkCPAQuery_eq_some_iff _ _).mpr rfl
    simp only [ohttpChunkedCPAGame, ohttpChunkedCPAExperiment, testSample1, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    cases b <;> simp [brokenChunkCPAWordAdv, ohttpChunkCPACodec, OracleCodec.adapt,
      OracleCodec.functionOracle, hdec, ohttpChunkedCPAOracle, brokenWordAead, testValidAll,
      runWith_norm, pmf_norm, PMF.bind_const]
  rw [hEval false, hEval true]
  simp [Game.advantage, Game.succProbability]

private theorem negative_witness_ohttpChunkedCIExperiment :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedCIExperiment brokenWordAead testSample1 1 (fun _ => true)
        (pure (some [[false]])))) = 1 := by
  have hEval :
      ProbComp.eval (ohttpChunkedCIExperiment brokenWordAead testSample1 1 (fun _ => true)
        (pure (some [[false]]))) = PMF.pure true := by
    simp [ohttpChunkedCIExperiment, ohttpChunkedCIWins, ohttpChunkedStreamDecrypts,
      brokenWordAead, testSample1, runWith_norm, pmf_norm, PMF.map, Function.comp_def,
      PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

private theorem negative_witness_ohttpChunkedCIGame :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedCIGame brokenWordAead testSample1 1 (fun _ => true)
        (pure (some [[false]])))) = 1 := by
  have hEval :
      ProbComp.eval (ohttpChunkedCIGame brokenWordAead testSample1 1 (fun _ => true)
        (pure (some [[false]]))) = PMF.pure true := by
    simp [ohttpChunkedCIGame, ohttpChunkedCIExperiment, ohttpChunkedCIWins,
      ohttpChunkedStreamDecrypts, brokenWordAead, testSample1, OracleCodec.adapt,
      runWith_norm, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

private noncomputable def brokenChunkTruncTypedAdv :
    ProbOracleComp (fun _ : OHTTPChunkEncQuery => Option (List Bool))
      (Option (List (List Bool))) := do
  let _ ← ProbOracleComp.query ⟨[false], false⟩
  let _ ← ProbOracleComp.query ⟨[true], true⟩
  return some [[false]]

private theorem negative_witness_ohttpChunkedTruncationExperiment :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationExperiment brokenWordAead testSample1 1 (fun _ => true)
        brokenChunkTruncTypedAdv)) = 1 := by
  have hEval :
      ProbComp.eval (ohttpChunkedTruncationExperiment brokenWordAead testSample1 1 (fun _ => true)
        brokenChunkTruncTypedAdv) = PMF.pure true := by
    simp only [ohttpChunkedTruncationExperiment, testSample1, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
    simp [brokenChunkTruncTypedAdv, ohttpChunkedEncOracle, ohttpChunkedTruncationWins,
      ohttpChunkedStreamDecrypts, brokenWordAead, runWith_norm, pmf_norm, PMF.map,
      Function.comp_def, PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

private noncomputable def brokenChunkTruncWordAdv :
    FunctionOracleComp Unit (Option (List (List Bool))) := do
  let _ ← ProbOracleComp.query ((), encOHTTPChunkEncQuery ⟨[false], false⟩)
  let _ ← ProbOracleComp.query ((), encOHTTPChunkEncQuery ⟨[true], true⟩)
  return some [[false]]

private theorem negative_witness_ohttpChunkedTruncationGame :
    Game.succProbability (ProbComp.eval
      (ohttpChunkedTruncationGame brokenWordAead testSample1 1 (fun _ => true)
        brokenChunkTruncWordAdv)) = 1 := by
  have hEval :
      ProbComp.eval (ohttpChunkedTruncationGame brokenWordAead testSample1 1 (fun _ => true)
        brokenChunkTruncWordAdv) = PMF.pure true := by
    have hdec₀ : decodeOHTTPChunkEncQuery [true, false, false, false] =
        some ⟨[false], false⟩ :=
      (decodeOHTTPChunkEncQuery_eq_some_iff _ _).mpr rfl
    have hdec₁ : decodeOHTTPChunkEncQuery [true, true, false, true] =
        some ⟨[true], true⟩ :=
      (decodeOHTTPChunkEncQuery_eq_some_iff _ _).mpr rfl
    simp only [ohttpChunkedTruncationGame, ohttpChunkedTruncationExperiment, testSample1,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbOracleComp.eval_run_interpret_eq_runWith]
    simp [brokenChunkTruncWordAdv, ohttpChunkEncCodec, OracleCodec.adapt,
      OracleCodec.functionOracle, hdec₀, hdec₁, ohttpChunkedEncOracle, ohttpChunkedTruncationWins,
      ohttpChunkedStreamDecrypts, brokenWordAead, runWith_norm, pmf_norm, PMF.bind_const]
  rw [hEval]
  simp [Game.succProbability]

/-! ### 5. Soundness & Boundary Witnesses (Missing-`enc`, Selective Model, Uniform PPT, Chunked) -/

/- Boundary/negative witness for `ohttpBindingNoEncInSaltExperiment`:
(0) a key-authenticating word AEAD (`encrypt k m = k ++ m`) is `Correct`;
(1) wrong-length `enc` and `rn` oracle queries are rejected with `[]`;
(2) wrong-length candidate forgeries are rejected with exact probability `0`;
(3) under the ciphertext-binding KEM `toyWordKEM` (`decaps` returns distinct shared secrets on
distinct 2-bit ciphertexts) with that key-authenticating AEAD, `ohttpCrossRequestSpliceAdv` fails
with exact probability `0`. -/
private example :
    let keyTaggedWordAead :
        NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k m _ _ => k ++ m
        decrypt := fun k c _ _ =>
          if c.take k.length == k then some (c.drop k.length) else none }
    keyTaggedWordAead.Correct ∧
    ohttpBindingCrossOracleNoEncInSalt toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
      keyTaggedWordAead 2 3 (fun _ => true) [false] [] [false, false]
      ((), encOHTTPBindingQuery ⟨[true, false, false], [true, false, true], [true]⟩) = [] ∧
    ohttpBindingCrossOracleNoEncInSalt toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
      keyTaggedWordAead 2 3 (fun _ => true) [false] [] [false, false]
      ((), encOHTTPBindingQuery ⟨[true, false], [true, false], [true]⟩) = [] ∧
    Game.succProbability (ProbComp.eval
      (ohttpBindingNoEncInSaltExperiment toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
        brokenWordAead sampleRN3 2 3 (fun _ => true) [] [false]
        (fun inp => pure (some ⟨true :: inp.rnStar, inp.ctHonest⟩)))) = 0 ∧
    Game.succProbability (ProbComp.eval
      (ohttpBindingNoEncInSaltExperiment toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
        keyTaggedWordAead sampleRN3 2 3 (fun _ => true) [] [false]
        (ohttpCrossRequestSpliceAdv [true]))) = 0 := by
  intro keyTaggedWordAead
  refine ⟨fun k m _ _ => by simp [keyTaggedWordAead], by decide, by decide, ?_, ?_⟩
  · have hEval : ProbComp.eval
        (ohttpBindingNoEncInSaltExperiment toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
          brokenWordAead sampleRN3 2 3 (fun _ => true) [] [false]
          (fun inp => pure (some ⟨true :: inp.rnStar, inp.ctHonest⟩))) = PMF.pure false := by
      simp only [ohttpBindingNoEncInSaltExperiment, toyWordKEM, sampleRN3, runWith_norm, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun rn hrn => ?_
      have hrnLen : rn.length = 3 :=
        BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hrn)
      simp [hrnLen, runWith_norm, pmf_norm]
    rw [hEval]
    simp [Game.succProbability]
  · have hEval : ProbComp.eval
        (ohttpBindingNoEncInSaltExperiment toyWordKEM (fun ss _ => ss) (fun es rn => (es, rn))
          keyTaggedWordAead sampleRN3 2 3 (fun _ => true) [] [false]
          (ohttpCrossRequestSpliceAdv [true])) = PMF.pure false := by
      simp only [ohttpBindingNoEncInSaltExperiment, ohttpCrossRequestSpliceAdv,
        ohttpBindingCrossOracleNoEncInSalt, decOHTTPBindingQuery.decode_enc, toyWordKEM,
        sampleRN3, runWith_norm, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c hc =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun rn hrn => ?_
      have hlen : c.length = 2 :=
        BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hc)
      have hrnLen : rn.length = 3 :=
        BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hrn)
      match c, hlen with
      | [a, b], _ =>
        have hlenFlip : ((flipHeadBit [a, b]).length == 2) = true := by
          cases a <;> cases b <;> decide
        have hneFlip : (flipHeadBit [a, b] != [a, b]) = true := by
          cases a <;> cases b <;> decide
        have hrnFlip : ((flipHeadBit rn).length == 3) = true := by
          cases rn with
          | nil => simp at hrnLen
          | cons _ _ =>
            simp only [flipHeadBit, List.length_cons, List.tail_cons, beq_iff_eq]
            omega
        simp only [hlenFlip, hneFlip, hrnFlip, Bool.and_self, ↓reduceIte,
          (Decoder.option Decoder.bits).decode_enc, runWith_norm, pmf_norm]
        cases a <;> cases b <;> simp [flipHeadBit, keyTaggedWordAead]
    rw [hEval]
    simp [Game.succProbability]

/- Boundary witness for the selective, no-`ctReq` scope of
`ohttpSelectiveSharedExpBindingExperiment`: wrapping any correct AEAD `E` (including an
authenticating one) to prepend the 1-bit request nonce preserves `Correct` yet leaks `expSec`
through `ctReq` whenever `reqKs` shares `expSec` as request nonce, letting a relay observing `ctReq`
forge a distinct ciphertext decrypting to `some [true]`. -/
private example
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hE : E.Correct) :
    let noncePrefixAead :
        NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k m ad n => n.take 1 ++ E.encrypt k m ad n
        decrypt := fun k c ad n =>
          let p := n.take 1
          if c.take p.length == p then E.decrypt k (c.drop p.length) ad n else none }
    noncePrefixAead.Correct ∧
    ∀ (ss rnStar : List Bool),
      let expSec := [ss.headD false]
      let rkn := ([false], expSec)
      let ctReq := noncePrefixAead.encrypt rkn.1 [false] [] rkn.2
      let ctHonest := noncePrefixAead.encrypt expSec [false] [] rnStar
      let ctEvil := noncePrefixAead.encrypt (ctReq.take 1) [true] [] rnStar
      ctEvil ≠ ctHonest ∧ noncePrefixAead.decrypt expSec ctEvil [] rnStar = some [true] := by
  intro noncePrefixAead
  have hCorr : noncePrefixAead.Correct := fun k m ad n => by
    simp [noncePrefixAead, hE k m ad n]
  refine ⟨hCorr, fun ss rnStar => ?_⟩
  have hTake : (noncePrefixAead.encrypt [false] [false] [] [ss.headD false]).take 1 =
      [ss.headD false] := by
    simp [noncePrefixAead]
  have hEvil : noncePrefixAead.decrypt [ss.headD false]
      (noncePrefixAead.encrypt
        ((noncePrefixAead.encrypt [false] [false] [] [ss.headD false]).take 1) [true] [] rnStar)
      [] rnStar = some [true] := by
    rw [hTake]
    exact hCorr _ _ _ _
  have hHon : noncePrefixAead.decrypt [ss.headD false]
      (noncePrefixAead.encrypt [ss.headD false] [false] [] rnStar) [] rnStar = some [false] :=
    hCorr _ _ _ _
  refine ⟨fun h => ?_, hEvil⟩
  have hEq : some [true] = some [false] :=
    hEvil.symm.trans
      ((congrArg (noncePrefixAead.decrypt [ss.headD false] · [] rnStar) h).trans hHon)
  simp at hEq

/-- Uniform `n`-indexed word KEM sampling `n`-bit ciphertexts and shared secrets. -/
private noncomputable def uniformWordKEM (n : ℕ) :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := pure (List.replicate n false, List.replicate n false)
  encaps _ := do
    let c ← BitString.sampleList n
    return (c, c)
  decaps _ c := if c.length == n then some c else none

/-- Non-trivial `n`-indexed Relay adversary reading unary `n` and `pk` to output `n`-bit
challenge plaintexts and inspect the response ciphertext. -/
private noncomputable def uniformRelayAdv (n : ℕ) : OHTTPRelayAdv where
  choose pk := pure ⟨List.replicate n false, List.replicate n true,
    List.replicate n false, List.replicate n true, pk, [], []⟩
  guess ch := pure (ch.ctResp.headD false)

/-- Non-trivial `n`-indexed two-client Relay Unlinkability adversary reading unary `n` and `pk`. -/
private noncomputable def uniformUnlinkAdv (n : ℕ) : OHTTPRelayUnlinkAdv where
  choose pk := pure ⟨List.replicate n false, List.replicate n true,
    List.replicate n false, List.replicate n true, pk, [], []⟩
  guess ch := pure (ch.session₀.ctResp.headD false)

private theorem uniformWordKEM_and_toyAead_ppt :
    IsPPTOn encUnary (encProd encBits encBits) (fun n => (uniformWordKEM n).keyGen) ∧
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => (uniformWordKEM p.1).encaps p.2) ∧
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (uniformWordKEM p.1).decaps p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) ∧
    ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        toyWordAead.encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits ∧
    ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        toyWordAead.decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits) := by
  have hZipXor : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.zipWith Bool.xor p.1 p.2)
      (encProd encBits encBits) encBits := by realize_ppt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold uniformWordKEM; realize_ppt
  · unfold uniformWordKEM; realize_ppt
  · unfold uniformWordKEM; realize_ppt
  · unfold toyWordAead; realize_ppt
  · unfold toyWordAead; realize_ppt

private theorem uniformRelayAndUnlinkAdv_ppt :
    IsOraclePPT encOHTTPRelayChoice (fun n pk => (uniformRelayAdv n).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool
      (fun p => (uniformRelayAdv p.1).guess p.2) ∧
    IsOraclePPT encOHTTPRelayUnlinkChoice (fun n pk => (uniformUnlinkAdv n).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encOHTTPRelayUnlinkChallenge) encBool
      (fun p => (uniformUnlinkAdv p.1).guess p.2) ∧
    IsPPTOn encUnary encBits (fun n => BitString.sampleList n) ∧
    IsPPTOn encUnary (encProd encBits encBits)
      (fun n => (fun k => (k, k)) <$> BitString.sampleList n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold uniformRelayAdv; realize_ppt
  · unfold uniformRelayAdv; realize_ppt
  · unfold uniformUnlinkAdv; realize_ppt
  · unfold uniformUnlinkAdv; realize_ppt
  · realize_ppt
  · realize_ppt

/- Positive witness instantiating the 3 modular `RelaySecurity` uniform `n`-indexed PPT
certificates on `uniformRelayAdv` (reading `1^n`) and directly discharging `NonceCipher.INDCPAAD`
with equal-length `valid` through `isOraclePPT_ohttpRelayToRespCpaRed`. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hCPA : NonceCipher.INDCPAAD E (fun n => BitString.sampleList n)
      (fun _ m₀ m₁ => m₀.length == m₁.length) (fun _ _ => true)) :
    let validEq : List Bool → List Bool → Bool := fun m₀ m₁ => m₀.length == m₁.length
    IsOraclePPT encHPKEBaseChoice (fun n pk =>
      (ohttpRelayToHpkeBaseRed (E n) (BitString.sampleList n) (BitString.sampleList n)
        (BitString.sampleList n) validEq (uniformRelayAdv n)).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encTripleBits) encBool (fun p =>
      (ohttpRelayToHpkeBaseRed (E p.1) (BitString.sampleList p.1) (BitString.sampleList p.1)
        (BitString.sampleList p.1) validEq
        (uniformRelayAdv p.1)).guess p.2.1 p.2.2.1 p.2.2.2) ∧
    Negligible (fun n => Game.advantage
      (ProbComp.eval ((E n).cpaExperiment (BitString.sampleList n) validEq (fun _ => true)
        (adCPACodec.adapt (ohttpRelayToRespCpaRed (uniformWordKEM n) testReqKs (E n)
          (BitString.sampleList n) (BitString.sampleList n) validEq validEq 0
          (uniformRelayAdv n))) false))
      (ProbComp.eval ((E n).cpaExperiment (BitString.sampleList n) validEq (fun _ => true)
        (adCPACodec.adapt (ohttpRelayToRespCpaRed (uniformWordKEM n) testReqKs (E n)
          (BitString.sampleList n) (BitString.sampleList n) validEq validEq 0
          (uniformRelayAdv n))) true))) := by
  intro validEq
  obtain ⟨hKG, hEncaps, hDecaps, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨hChoose, hGuess, _, _, hSRN, _⟩ := uniformRelayAndUnlinkAdv_ppt
  have hValid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => validEq p.2.1 p.2.2)
      encValidPairInput encBool := by dsimp only [validEq]; realize_ppt
  refine ⟨?_, ?_, ?_⟩
  · exact isOraclePPT_ohttpRelayToHpkeBaseRed_choose E (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n) (fun _ => validEq)
      uniformRelayAdv hChoose
  · exact isOraclePPTOn_ohttpRelayToHpkeBaseRed_guess E (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n) (fun _ => validEq)
      uniformRelayAdv hEnc hSRN hSRN hSRN hValid hGuess
  · exact hCPA (fun n _ => ohttpRelayToRespCpaRed (uniformWordKEM n) testReqKs (E n)
      (BitString.sampleList n) (BitString.sampleList n) validEq validEq 0 (uniformRelayAdv n))
      (isOraclePPT_ohttpRelayToRespCpaRed uniformWordKEM (fun _ => testReqKs) E
        (fun n => BitString.sampleList n) (fun n => BitString.sampleList n) (fun _ => validEq)
        (fun _ => validEq) (fun _ => 0) uniformRelayAdv hKG hEncaps hDecaps (.const _) hEnc hDec
        hSRN hSRN hValid hValid (.const 0) hChoose hGuess)

/- Positive witness instantiating the 4 two-client active-response unlinkability uniform
`n`-indexed PPT certificates in `RelaySecurity` on `uniformUnlinkAdv` (reading `1^n`). -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits)) :
    IsOraclePPT encOHTTPRelayChoice (fun n pk =>
      (ohttpRelayUnlinkRed₀ (uniformWordKEM n) testReqKs testExpKs testRespKdf (E n)
        (BitString.sampleList n) n 0 0 (uniformUnlinkAdv n)).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool (fun p =>
      (ohttpRelayUnlinkRed₀ (uniformWordKEM p.1) testReqKs testExpKs testRespKdf (E p.1)
        (BitString.sampleList p.1) p.1 0 0 (uniformUnlinkAdv p.1)).guess p.2) ∧
    IsOraclePPT encOHTTPRelayChoice (fun n pk =>
      (ohttpRelayUnlinkRed₁ (uniformWordKEM n) testReqKs testExpKs testRespKdf (E n)
        (BitString.sampleList n) n 0 0 (uniformUnlinkAdv n)).choose pk) ∧
    IsOraclePPTOn (encProd encUnary encOHTTPRelayChallenge) encBool (fun p =>
      (ohttpRelayUnlinkRed₁ (uniformWordKEM p.1) testReqKs testExpKs testRespKdf (E p.1)
        (BitString.sampleList p.1) p.1 0 0 (uniformUnlinkAdv p.1)).guess p.2) := by
  obtain ⟨_, hEncaps, _, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨_, _, hUChoose, hUGuess, hSRN, _⟩ := uniformRelayAndUnlinkAdv_ppt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isOraclePPT_ohttpRelayUnlinkRed₀_choose uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) (fun _ => testRespKdf) E (fun n => BitString.sampleList n) id
      (fun _ => 0) (fun _ => 0) uniformUnlinkAdv hUChoose
  · exact isOraclePPTOn_ohttpRelayUnlinkRed₀_guess uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) (fun _ => testRespKdf) E (fun n => BitString.sampleList n) id
      (fun _ => 0) (fun _ => 0) uniformUnlinkAdv hEncaps (.const _) (.const _) (.const _) hEnc hDec
      hSRN ComputableInPolyTime.id' (.const 0) (.const 0) hUGuess
  · exact isOraclePPT_ohttpRelayUnlinkRed₁_choose uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) (fun _ => testRespKdf) E (fun n => BitString.sampleList n) id
      (fun _ => 0) (fun _ => 0) uniformUnlinkAdv hUChoose
  · exact isOraclePPTOn_ohttpRelayUnlinkRed₁_guess uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) (fun _ => testRespKdf) E (fun n => BitString.sampleList n) id
      (fun _ => 0) (fun _ => 0) uniformUnlinkAdv hEncaps (.const _) (.const _) (.const _) hEnc hDec
      hSRN ComputableInPolyTime.id' (.const 0) (.const 0) hUGuess

private noncomputable def respKdfSplitAdapter (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (p : ℕ × List Bool) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  if req.2.length == encLen p.1 + rnLen p.1 then
    (fun raw => encProd encBits encBits (raw.take (keyLen p.1), raw.drop (keyLen p.1))) <$>
      (List.take (keyLen p.1 + nonceLen p.1) <$> ProbOracleComp.query ((), req.2))
  else pure []

private theorem respKdfPrf_real_eq
    {encLen rnLen keyLen nonceLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hPRF : PseudorandomFunctionOn (fun n s => s.length == encLen n + rnLen n)
      (fun n => keyLen n + nonceLen n) F)
    (D : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) :
    ProbComp.eval (ohttpRespKdfPrfExperiment (fun s => s.length == encLen n + rnLen n)
      (fun es s => ((F es s).take (keyLen n), (F es s).drop (keyLen n))) (BitString.sampleList n)
      (ohttpSampleRespKN (BitString.sampleList (keyLen n)) (BitString.sampleList (nonceLen n)))
      (D n []) false) =
    ProbComp.eval (prfRealGameOn (fun m s => s.length == encLen m + rnLen m) F
      (fun m x => ProbOracleComp.simulate (respKdfSplitAdapter encLen rnLen keyLen nonceLen (m, x))
        (D m x)) n) := by
  simp only [ohttpRespKdfPrfExperiment, prfRealGameOn, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.eval_run,
    ProbOracleComp.interpret_simulate]
  refine PMF.bind_congr_on_support _ _ _ fun es hes =>
    congrArg (fun o => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o) (D n []))
      (funext fun req => ?_)
  have hesLen := BitString.length_of_mem_support_uniformList hes
  dsimp only [respKdfSplitAdapter, prfOracleOn]
  by_cases hval : req.2.length == encLen n + rnLen n
  · have hFLen := hesLen ▸ hPRF.length_eq es req.2 (by simpa [hesLen] using hval)
    simp [beq_iff_eq.mp hval, runWith_norm, pmf_norm, List.take_of_length_le hFLen.le]
  · simp [hval, runWith_norm, pmf_norm]

/-- Shared helper discharging `ohttpRespKdfPrfExperiment` directly from `PseudorandomFunctionOn`
over fixed-length raw salts `salt.length == encLen n + rnLen n` by splitting
`(keyLen n + nonceLen n)`-bit PRF outputs into `(key, nonce)` pairs. -/
private theorem respKdfPrf_negligible_of_prfOn
    {encLen rnLen keyLen nonceLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hPRF : PseudorandomFunctionOn (fun n s => s.length == encLen n + rnLen n)
      (fun n => keyLen n + nonceLen n) F)
    (D : ℕ → List Bool → FunctionOracleComp Unit Bool) (hD : IsOraclePPT encBool D) :
    Negligible (fun n => Experiment.advantage
      (ohttpRespKdfPrfExperiment (fun s => s.length == encLen n + rnLen n)
        (fun es s => ((F es s).take (keyLen n), (F es s).drop (keyLen n)))
        (BitString.sampleList n)
        (ohttpSampleRespKN (BitString.sampleList (keyLen n)) (BitString.sampleList (nonceLen n)))
        (D n []) false)
      (ohttpRespKdfPrfExperiment (fun s => s.length == encLen n + rnLen n)
        (fun es s => ((F es s).take (keyLen n), (F es s).drop (keyLen n)))
        (BitString.sampleList n)
        (ohttpSampleRespKN (BitString.sampleList (keyLen n)) (BitString.sampleList (nonceLen n)))
        (D n []) true)) := by
  let splitEnc (n : ℕ) (raw : List Bool) : List Bool :=
    encProd encBits encBits (raw.take (keyLen n), raw.drop (keyLen n))
  let D' : OracleDistinguisher := fun n x =>
    ProbOracleComp.simulate (respKdfSplitAdapter encLen rnLen keyLen nonceLen (n, x)) (D n x)
  have hD' : IsOraclePPT encBool D' :=
    (hD.isOraclePPTOn_simulate (input := encProd encUnary encBits) (operationEncoding := encUnit)
      (handler := respKdfSplitAdapter encLen rnLen keyLen nonceLen) .id'
      (by realize_ppt [encStatelessHandlerCall, respKdfSplitAdapter])).isOraclePPT
  convert hPRF.secure D' hD' using 1
  ext n
  refine congrArg (fun r : ℝ => |r|)
    (congrArg₂ (· - ·)
      (congrArg (fun p : PMF Bool => (p true).toReal) (respKdfPrf_real_eq hPRF D n))
      (congrArg (fun p : PMF Bool => (p true).toReal) ?_))
  simp only [ohttpRespKdfPrfExperiment, prfIdealGameOn, D', ↓reduceIte,
    ProbOracleComp.eval_runState, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_simulate]
  refine (ProbOracleComp.runWith_map_fst_of_invariant _ _
    (fun c : List (List Bool × List Bool) => c.map fun e => (e.1, splitEnc n e.2))
    (fun c => ∀ e ∈ c, e.2.length = keyLen n + nonceLen n) (fun req c hinv _ c' hmem => ?_)
    (fun req c hinv => ?_) (D n []) [] (by simp)).symm
  · dsimp only [respKdfSplitAdapter] at hmem
    split_ifs at hmem with hval
    · simp only [hval, ↓reduceIte, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
        cachedDistOracle, runWith_norm, pmf_norm, Cslib.memoize,
        BitString.eval_sampleList] at hmem
      cases hc : c.lookup req.2 with
      | some v =>
        simp only [hc, pmf_norm, PMF.mem_support_pure_iff, Prod.map, Prod.mk.injEq] at hmem
        exact hmem.2 ▸ hinv
      | none =>
        simp only [hc, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.map,
          Prod.mk.injEq] at hmem
        obtain ⟨raw, hraw, _, rfl⟩ := hmem
        exact List.forall_mem_cons.mpr ⟨BitString.length_of_mem_support_uniformList hraw, hinv⟩
    · simp only [runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hinv
  · dsimp only [respKdfSplitAdapter]
    by_cases hval : req.2.length == encLen n + rnLen n
    · simp only [hval, ↓reduceIte, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
        cachedDistOracle, runWith_norm, pmf_norm, Cslib.memoize, List.lookup_map_snd,
        BitString.eval_sampleList, ohttpSampleRespKN]
      cases hc : c.lookup req.2 with
      | some v =>
        obtain ⟨_, _, hlist, -⟩ := List.lookup_eq_some_iff.mp hc
        simp [splitEnc, List.take_of_length_le (hinv (req.2, v) (hlist ▸ by simp)).le, pmf_norm]
      | none =>
        simp only [Option.map_none, List.map_cons, PMF.map, Function.comp_def, pmf_norm]
        refine (PMF.bind_congr_on_support _ _ _ fun raw hraw => by
          simp [List.take_of_length_le (BitString.length_of_mem_support_uniformList hraw).le,
            splitEnc]).trans (BitString.uniformList_bind_split (keyLen n) (nonceLen n)
              fun k rn => PMF.pure (encProd encBits encBits (k, rn),
                (req.2, encProd encBits encBits (k, rn)) :: c.map fun e => (e.1, splitEnc n e.2)))
    · simp [hval, eval_cachedSamplerOracle, cachedDistOracle, runWith_norm, pmf_norm]

/- Positive witness instantiating the 3 KEM and KDF uniform `n`-indexed PPT certificates in
`RelayCoupled` on `uniformRelayAdv` (reading `1^n`) with equal-length `valid`, and directly
discharging `ohttpRespKdfPrfExperiment` on `ohttpRelayRespKdfRed` from `PseudorandomFunctionOn`. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {F : List Bool → List Bool → List Bool}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hPRF : PseudorandomFunctionOn (fun n s => s.length == n + n) (fun n => n + n) F) :
    let validEq : List Bool → List Bool → Bool := fun m₀ m₁ => m₀.length == m₁.length
    let sRKN : ℕ → ProbComp (List Bool × List Bool) :=
      fun n => (fun k => (k, k)) <$> BitString.sampleList n
    let respKdf (n : ℕ) (es s : List Bool) : List Bool × List Bool :=
      ((F es s).take n, (F es s).drop n)
    IsOraclePPTOn (encProd encUnary encKEMChallengeBits) encBool (fun p =>
      ohttpRelayKemRed testReqKs testExpKs (respKdf p.1) (E p.1) (BitString.sampleList p.1) p.1
        validEq validEq p.1 (uniformRelayAdv p.1) p.2) ∧
    IsOraclePPT encBool (fun n _ =>
      ohttpRelayHpkeKdfRed (uniformWordKEM n) testReqKs testExpKs (respKdf n) (E n)
        (BitString.sampleList n) n validEq validEq (4 * n + 8) (uniformRelayAdv n)) ∧
    Negligible (fun n => Experiment.advantage
      (ohttpRespKdfPrfExperiment (fun s => s.length == n + n) (respKdf n) (BitString.sampleList n)
        (ohttpSampleRespKN (BitString.sampleList n) (BitString.sampleList n))
        (ohttpRelayRespKdfRed (uniformWordKEM n) testReqKs testExpKs (sRKN n)
          (BitString.sampleList n) (respKdf n) (E n) (BitString.sampleList n) n validEq validEq
          (4 * n + 8) (uniformRelayAdv n)) false)
      (ohttpRespKdfPrfExperiment (fun s => s.length == n + n) (respKdf n) (BitString.sampleList n)
        (ohttpSampleRespKN (BitString.sampleList n) (BitString.sampleList n))
        (ohttpRelayRespKdfRed (uniformWordKEM n) testReqKs testExpKs (sRKN n)
          (BitString.sampleList n) (respKdf n) (E n) (BitString.sampleList n) n validEq validEq
          (4 * n + 8) (uniformRelayAdv n)) true)) := by
  intro validEq sRKN respKdf
  obtain ⟨hKG, hEncaps, hDecaps, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨hChoose, hGuess, _, _, hSRN, hSRKN⟩ := uniformRelayAndUnlinkAdv_ppt
  have hCap4 : ComputableInPolyTime (fun n => 4 * n + 8) encUnary encUnary := by realize_ppt
  have hValid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => validEq p.2.1 p.2.2)
      encValidPairInput encBool := by
    dsimp only [validEq]
    realize_ppt
  have hF := hPRF.polyTime
  have hRespKdf : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits) := by
    dsimp only [respKdf]
    realize_ppt
  refine ⟨?_, ?_, ?_⟩
  · exact isOraclePPTOn_ohttpRelayKemRed (fun _ => testReqKs) (fun _ => testExpKs) respKdf E
      (fun n => BitString.sampleList n) id (fun _ => validEq) (fun _ => validEq) id
      uniformRelayAdv (.const _) (.const _) hRespKdf hEnc hDec hSRN ComputableInPolyTime.id'
      hValid hValid ComputableInPolyTime.id' hChoose hGuess
  · exact isOraclePPT_ohttpRelayHpkeKdfRed uniformWordKEM (fun _ => testReqKs) (fun _ => testExpKs)
      respKdf E (fun n => BitString.sampleList n) id (fun _ => validEq) (fun _ => validEq)
      (fun n => 4 * n + 8) uniformRelayAdv hKG hEncaps hDecaps (.const _) (.const _) hRespKdf hEnc
      hDec hSRN ComputableInPolyTime.id' hValid hValid hCap4 hChoose hGuess
  · exact respKdfPrf_negligible_of_prfOn (encLen := id) (rnLen := id) (keyLen := id)
      (nonceLen := id) ComputableInPolyTime.id' ComputableInPolyTime.id' ComputableInPolyTime.id'
      ComputableInPolyTime.id' hPRF (fun n _ =>
        ohttpRelayRespKdfRed (uniformWordKEM n) testReqKs testExpKs (sRKN n)
          (BitString.sampleList n) (respKdf n) (E n) (BitString.sampleList n) n validEq validEq
          (4 * n + 8) (uniformRelayAdv n))
      (isOraclePPT_ohttpRelayRespKdfRed uniformWordKEM (fun _ => testReqKs) (fun _ => testExpKs)
        sRKN (fun n => BitString.sampleList n) respKdf E (fun n => BitString.sampleList n) id
        (fun _ => validEq) (fun _ => validEq) (fun n => 4 * n + 8) uniformRelayAdv hKG hEncaps
        hDecaps (.const _) (.const _) hSRKN hSRN hRespKdf hEnc hDec hSRN ComputableInPolyTime.id'
        hValid hValid hCap4 hChoose hGuess)

/- Positive witness instantiating all 4 active-response request & response AEAD `IND-CCA2` uniform
`n`-indexed PPT certificates in `RelayCoupled` on `uniformRelayAdv` (reading `1^n`). -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits)) :
    let validEq : List Bool → List Bool → Bool := fun m₀ m₁ => m₀.length == m₁.length
    let sRKN : ℕ → ProbComp (List Bool × List Bool) :=
      fun n => (fun k => (k, k)) <$> BitString.sampleList n
    IsPPTOn encUnary encAEADChoice (fun n =>
      (ohttpRelayReqAeadRed (uniformWordKEM n) testReqKs testExpKs (sRKN n)
        (BitString.sampleList n) testRespKdf (E n) (BitString.sampleList n)
        (BitString.sampleList n) (BitString.sampleList n) n validEq 0
        (uniformRelayAdv n)).choose) ∧
    IsOraclePPTOn Encryption.encGuessInput encBool (fun p =>
      (ohttpRelayReqAeadRed (uniformWordKEM p.1) testReqKs testExpKs (sRKN p.1)
        (BitString.sampleList p.1) testRespKdf (E p.1) (BitString.sampleList p.1)
        (BitString.sampleList p.1) (BitString.sampleList p.1) p.1 validEq 0
        (uniformRelayAdv p.1)).guess p.2.1 p.2.2) ∧
    IsPPTOn encUnary encAEADChoice (fun n =>
      (ohttpRelayRespAeadRed (uniformWordKEM n) testReqKs testExpKs (sRKN n)
        (BitString.sampleList n) testRespKdf (E n) (BitString.sampleList n)
        (BitString.sampleList n) (BitString.sampleList n) n validEq 0
        (uniformRelayAdv n)).choose) ∧
    IsOraclePPTOn Encryption.encGuessInput encBool (fun p =>
      (ohttpRelayRespAeadRed (uniformWordKEM p.1) testReqKs testExpKs (sRKN p.1)
        (BitString.sampleList p.1) testRespKdf (E p.1) (BitString.sampleList p.1)
        (BitString.sampleList p.1) (BitString.sampleList p.1) p.1 validEq 0
        (uniformRelayAdv p.1)).guess p.2.1 p.2.2) := by
  intro validEq sRKN
  obtain ⟨hKG, hEncaps, hDecaps, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨hChoose, hGuess, _, _, hSRN, hSRKN⟩ := uniformRelayAndUnlinkAdv_ppt
  have hValid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => validEq p.2.1 p.2.2)
      encValidPairInput encBool := by
    dsimp only [validEq]
    realize_ppt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isPPTOn_ohttpRelayReqAeadRed_choose uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) sRKN (fun n => BitString.sampleList n) (fun _ => testRespKdf) E
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) id (fun _ => validEq) (fun _ => 0) uniformRelayAdv hKG
      hEncaps hDecaps (.const _) hEnc hDec hSRN hSRN hSRN hValid hChoose
  · exact isOraclePPTOn_ohttpRelayReqAeadRed_guess uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) sRKN (fun n => BitString.sampleList n) (fun _ => testRespKdf) E
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) id (fun _ => validEq) (fun _ => 0) uniformRelayAdv hDecaps
      (.const _) (.const _) hSRKN hSRN (.const _) hEnc hDec hSRN hSRN hSRN
      ComputableInPolyTime.id' (.const 0) hGuess
  · exact isPPTOn_ohttpRelayRespAeadRed_choose uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) sRKN (fun n => BitString.sampleList n) (fun _ => testRespKdf) E
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) id (fun _ => validEq) (fun _ => 0) uniformRelayAdv hKG
      hEncaps hDecaps (.const _) hSRKN hEnc hDec hSRN hValid hChoose
  · exact isOraclePPTOn_ohttpRelayRespAeadRed_guess uniformWordKEM (fun _ => testReqKs)
      (fun _ => testExpKs) sRKN (fun n => BitString.sampleList n) (fun _ => testRespKdf) E
      (fun n => BitString.sampleList n) (fun n => BitString.sampleList n)
      (fun n => BitString.sampleList n) id (fun _ => validEq) (fun _ => 0) uniformRelayAdv hDecaps
      (.const _) (.const _) hSRKN hSRN (.const _) hEnc hDec hSRN hSRN hSRN
      ComputableInPolyTime.id' (.const 0) hGuess

/-- Non-trivial `n`-indexed selective binding adversary reading unary `n` and `inp` to issue an
`n`-bit cross-request query and assemble a candidate forgery. -/
private noncomputable def uniformBindingAdv (n : ℕ) (inp : OHTTPBindingInput) :
    FunctionOracleComp Unit (Option OHTTPBindingForgery) := do
  let r ← List.take (n + 1) <$>
    ProbOracleComp.query ((), encOHTTPBindingQuery ⟨List.replicate n true, inp.rnStar, []⟩)
  return some ⟨inp.rnStar, r.tail⟩

private theorem uniformBindingAdv_ppt :
    IsOraclePPTOn (encProd encUnary encOHTTPBindingInput)
      (encSilentOption encOHTTPBindingForgery) (fun p => uniformBindingAdv p.1 p.2) := by
  unfold uniformBindingAdv; realize_ppt

/- Positive witness instantiating the 3 KEM and KDF uniform `n`-indexed PPT certificates in
`BindingCore` on `uniformBindingAdv` (reading `1^n`) and directly discharging
`ohttpRespKdfPrfExperiment` on `ohttpSelectiveBindingRespKdfRed` from `PseudorandomFunctionOn`. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {F : List Bool → List Bool → List Bool}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hPRF : PseudorandomFunctionOn (fun n s => s.length == n + n) (fun n => n + n) F) :
    let respKdf (n : ℕ) (es s : List Bool) : List Bool × List Bool :=
      ((F es s).take n, (F es s).drop n)
    IsPPTOn (encProd encUnary encKEMChallengeBits) encBool (fun p =>
      ohttpSelectiveBindingKemRed testExpKs (respKdf p.1) (E p.1) (BitString.sampleList p.1)
        p.1 p.1 (fun _ => true) (List.replicate p.1 false) (List.replicate p.1 false)
        (uniformBindingAdv p.1) p.2) ∧
    IsOraclePPT encBool (fun n _ =>
      ohttpSelectiveBindingExpKdfRed (uniformWordKEM n) (respKdf n) (E n) (BitString.sampleList n)
        n n (fun _ => true) (List.replicate n false) (List.replicate n false) (4 * n + 8)
        (uniformBindingAdv n)) ∧
    Negligible (fun n => Experiment.advantage
      (ohttpRespKdfPrfExperiment (fun s => s.length == n + n) (respKdf n) (BitString.sampleList n)
        (ohttpSampleRespKN (BitString.sampleList n) (BitString.sampleList n))
        (ohttpSelectiveBindingRespKdfRed (uniformWordKEM n) (E n) (BitString.sampleList n) n n
          (fun _ => true) (List.replicate n false) (4 * n + 8) (uniformBindingAdv n)) false)
      (ohttpRespKdfPrfExperiment (fun s => s.length == n + n) (respKdf n) (BitString.sampleList n)
        (ohttpSampleRespKN (BitString.sampleList n) (BitString.sampleList n))
        (ohttpSelectiveBindingRespKdfRed (uniformWordKEM n) (E n) (BitString.sampleList n) n n
          (fun _ => true) (List.replicate n false) (4 * n + 8) (uniformBindingAdv n)) true)) := by
  intro respKdf
  obtain ⟨hKG, hEncaps, _, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨_, _, _, _, hSRN, _⟩ := uniformRelayAndUnlinkAdv_ppt
  have hInfo : ComputableInPolyTime (fun n => List.replicate n false) encUnary encBits := by
    realize_ppt
  have hCap : ComputableInPolyTime (fun n => 4 * n + 8) encUnary encUnary := by realize_ppt
  have hF := hPRF.polyTime
  have hRespKdf : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => respKdf p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encProd encBits encBits) := by
    dsimp only [respKdf]
    realize_ppt
  refine ⟨?_, ?_, ?_⟩
  · exact isPPTOn_ohttpSelectiveBindingKemRed (fun _ => testExpKs) respKdf E
      (fun n => BitString.sampleList n) id id (fun _ _ => true) (fun n => List.replicate n false)
      (fun n => List.replicate n false) uniformBindingAdv (.const _) hRespKdf hEnc hDec hSRN
      ComputableInPolyTime.id' ComputableInPolyTime.id' (.const true) hInfo hInfo
      uniformBindingAdv_ppt
  · exact isOraclePPT_ohttpSelectiveBindingExpKdfRed uniformWordKEM respKdf E
      (fun n => BitString.sampleList n) id id (fun _ _ => true) (fun n => List.replicate n false)
      (fun n => List.replicate n false) (fun n => 4 * n + 8) uniformBindingAdv hKG hEncaps
      hRespKdf hEnc hDec hSRN ComputableInPolyTime.id' ComputableInPolyTime.id' (.const true)
      hInfo hInfo hCap uniformBindingAdv_ppt
  · exact respKdfPrf_negligible_of_prfOn (encLen := id) (rnLen := id) (keyLen := id)
      (nonceLen := id) ComputableInPolyTime.id' ComputableInPolyTime.id' ComputableInPolyTime.id'
      ComputableInPolyTime.id' hPRF (fun n _ =>
        ohttpSelectiveBindingRespKdfRed (uniformWordKEM n) (E n) (BitString.sampleList n) n n
          (fun _ => true) (List.replicate n false) (4 * n + 8) (uniformBindingAdv n))
      (isOraclePPT_ohttpSelectiveBindingRespKdfRed uniformWordKEM E
        (fun n => BitString.sampleList n) id id (fun _ _ => true) (fun n => List.replicate n false)
        (fun n => 4 * n + 8) uniformBindingAdv hKG hEncaps hEnc hDec hSRN ComputableInPolyTime.id'
        ComputableInPolyTime.id' (.const true) hInfo hCap uniformBindingAdv_ppt)

/- Positive witness instantiating both `CiphertextIntegrity` uniform `n`-indexed PPT certificates
in `BindingCore` on `uniformBindingAdv` (reading `1^n`) and directly discharging
`NonceCipher.CiphertextIntegrity`. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (E p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hCI : NonceCipher.CiphertextIntegrity E (fun n => BitString.sampleList n)
      (fun _ _ => true) (fun _ _ => true)) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).ciGame (BitString.sampleList n) (fun _ => true) (fun _ => true)
        (ohttpSelectiveBindingSameCiRed (uniformWordKEM n) (E n) (BitString.sampleList n)
          (BitString.sampleList n) (BitString.sampleList n) n n (fun _ => true)
          (List.replicate n false) n (uniformBindingAdv n))))) ∧
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).ciGame (BitString.sampleList n) (fun _ => true) (fun _ => true)
        (ohttpSelectiveBindingFreshCiRed (uniformWordKEM n) (E n) (BitString.sampleList n)
          (BitString.sampleList n) (BitString.sampleList n) n n (fun _ => true)
          (List.replicate n false) (uniformBindingAdv n))))) := by
  obtain ⟨hKG, hEncaps, _, _, _⟩ := uniformWordKEM_and_toyAead_ppt
  obtain ⟨_, _, _, _, hSRN, _⟩ := uniformRelayAndUnlinkAdv_ppt
  have hInfo : ComputableInPolyTime (fun n => List.replicate n false) encUnary encBits := by
    realize_ppt
  refine ⟨?_, ?_⟩
  · exact hCI.negligible (fun n _ => ohttpSelectiveBindingSameCiRed (uniformWordKEM n) (E n)
      (BitString.sampleList n) (BitString.sampleList n) (BitString.sampleList n) n n
      (fun _ => true) (List.replicate n false) n (uniformBindingAdv n))
      (isOraclePPT_ohttpSelectiveBindingSameCiRed uniformWordKEM E (fun n => BitString.sampleList n)
        (fun n => BitString.sampleList n) (fun n => BitString.sampleList n) id id (fun _ _ => true)
        (fun n => List.replicate n false) id uniformBindingAdv hKG hEncaps hEnc hSRN hSRN hSRN
        ComputableInPolyTime.id' ComputableInPolyTime.id' (.const true) hInfo
        ComputableInPolyTime.id' uniformBindingAdv_ppt)
  · exact hCI.negligible (fun n _ => ohttpSelectiveBindingFreshCiRed (uniformWordKEM n) (E n)
      (BitString.sampleList n) (BitString.sampleList n) (BitString.sampleList n) n n
      (fun _ => true) (List.replicate n false) (uniformBindingAdv n))
      (isOraclePPT_ohttpSelectiveBindingFreshCiRed uniformWordKEM E
        (fun n => BitString.sampleList n) (fun n => BitString.sampleList n)
        (fun n => BitString.sampleList n) id id (fun _ _ => true) (fun n => List.replicate n false)
        uniformBindingAdv hKG hEncaps hEnc hSRN hSRN hSRN ComputableInPolyTime.id'
        ComputableInPolyTime.id' (.const true) hInfo uniformBindingAdv_ppt)

/- Boundary witness separating pointwise `IsOraclePPTOn encUnit` from uniform `IsOraclePPT` and
confirming that exponential padding schedules (`ctPad n = 2 ^ n`) fail the lifted
`ComputableInPolyTime · encUnary encUnary` premise. -/
private example :
    (∀ n : ℕ, IsOraclePPTOn (Operation := Unit) encUnit encBits
      fun _ => pure (List.replicate (2 ^ n) false)) ∧
    ¬ IsOraclePPTOn (Operation := Unit) encUnary encBits
      (fun n => pure (List.replicate (2 ^ n) false)) ∧
    ¬ IsOraclePPT (Operation := Unit) encBits
      (fun n _ => pure (List.replicate (2 ^ n) false)) ∧
    ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary := by
  have hNotUnary : ¬ IsOraclePPTOn (Operation := Unit) encUnary encBits
      (fun n => pure (List.replicate (2 ^ n) false)) := by
    intro h
    obtain ⟨c, d, hlen⟩ := h.length_le
    have hpoly : PolynomiallyBounded (fun n => c * (n + 1) ^ d) :=
      polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpoly.eventually_lt_two_pow
    have hmem : (List.replicate (2 ^ N) false, ()) ∈
        (ProbOracleComp.runWith (fun _ (s : Unit) => PMF.pure ([], s))
          (pure (List.replicate (2 ^ N) false) : FunctionOracleComp Unit (List Bool)) ()).support :=
      by simp [ProbOracleComp.runWith_pure]
    have hle := hlen N Unit (fun _ s => PMF.pure ([], s)) () () _ hmem
    simp only [encBits_apply, encUnary_apply, List.length_replicate] at hle
    exact not_lt_of_ge hle (hN N le_rfl)
  have hNotExp : ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary := by
    intro h
    obtain ⟨b, hbPoly, hle⟩ := h.polyBounded
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbPoly.eventually_lt_two_pow
    exact not_lt_of_ge (by simpa [encUnary_apply] using hle N) (hN N le_rfl)
  exact ⟨fun n => (ComputableInPolyTime.const (List.replicate (2 ^ n) false)).isOraclePPTOn,
    hNotUnary, fun h => hNotUnary (h.on.preprocess (prepare := fun n => (n, [])) (by realize_ppt)),
    hNotExp⟩

/- Positive specialization witness for `ohttpChunked_singleStream_cpa_ci_of_aead` on an abstract
`AEAD` cipher family `E` with equal-length `valid`, `(n + 1)`-bit nonces, and `ctBound n m = m + n`,
discharging every non-assumption hypothesis simultaneously. -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hCt : ∀ n, (E n).CiphertextLengthLE (BitString.sampleList n) (fun _ => true)
      (fun x => x.length == n + 1) (fun m => m + n))
    (hAEAD : NonceCipher.AEAD E (fun n => BitString.sampleList n)
      (fun _ m₀ m₁ => m₀.length == m₁.length) (fun _ _ => true)
      (fun n x => x.length == n + 1)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (BitString.sampleList n) (n + 1)
          (fun m₀ m₁ => m₀.length == m₁.length) (A n []) false))
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (BitString.sampleList n) (n + 1)
          (fun m₀ m₁ => m₀.length == m₁.length) (A n []) true))
      (IsOraclePPT encBool) ∧
    (∀ A : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))),
      IsOraclePPT encOHTTPChunkStreamOpt A →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (ohttpChunkedCIGame (E n) (BitString.sampleList n) (n + 1) (fun _ => true)
            (A n []))))) ∧
    (∀ A : ℕ → List Bool → FunctionOracleComp Unit (Option (List (List Bool))),
      IsOraclePPT encOHTTPChunkStreamOpt A →
        Negligible (fun n => Game.succProbability (ProbComp.eval
          (ohttpChunkedTruncationGame (E n) (BitString.sampleList n) (n + 1) (fun _ => true)
            (A n []))))) :=
  ohttpChunked_singleStream_cpa_ci_of_aead (ctBound := fun n m => m + n)
    (by realize_ppt) (by realize_ppt) (.const true) (by realize_ppt)
    (fun _ _ hx => by simp [hx]) (fun _ _ _ _ => ⟨rfl, rfl⟩) hCt hAEAD

/- Boundary witness (1) for the finalized-stream scope of
`ohttpChunked_singleStream_cpa_ci_of_aead`: modifying any correct AEAD `E` to accept arbitrary
ciphertexts whenever `ad = []` preserves `Correct` and leaves `ohttpChunkedCIGame` identically
distributed at `nonceLen = 0` for every `sampleKey`, `validMsg`, and adversary `A` (since every
admissible stream has length `1` and uses `chunkAADWord true`), while an online non-final receiver
(`ad = chunkAADWord false = []`) accepts every arbitrary ciphertext. -/
private example
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hE : E.Correct) :
    let nonFinalOpenAead :
        NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := E.encrypt
        decrypt := fun k c ad n =>
          match E.decrypt k c ad n with
          | some m => some m
          | none => if ad == [] then some c else none }
    nonFinalOpenAead.Correct ∧
    (∀ sampleKey validMsg A,
      ohttpChunkedCIGame nonFinalOpenAead sampleKey 0 validMsg A =
        ohttpChunkedCIGame E sampleKey 0 validMsg A) ∧
    ∀ k c n, (nonFinalOpenAead.decrypt k c (chunkAADWord false) n).isSome = true := by
  intro nonFinalOpenAead
  refine ⟨fun k m ad n => by simp [nonFinalOpenAead, hE k m ad n], ?_, fun k c n => ?_⟩
  · intro sampleKey validMsg A
    have hfin : (bytesToBitsBE chunkFinalAAD == []) = false := by decide
    have hWins : ∀ k bn opt st,
        ohttpChunkedCIWins nonFinalOpenAead 0 k bn opt st =
          ohttpChunkedCIWins E 0 k bn opt st := by
      intro k bn opt st
      cases opt with
      | none => rfl
      | some cts =>
        cases cts with
        | nil => rfl
        | cons ct rest =>
          cases rest with
          | nil =>
            simp only [ohttpChunkedCIWins, ohttpChunkedStreamDecrypts, nonFinalOpenAead,
              chunkAADWord, List.length_singleton, List.zipIdx_cons, List.zipIdx_nil,
              List.all_cons, List.all_nil, Bool.and_true, Nat.reduceAdd, beq_self_eq_true,
              ↓reduceIte, hfin]
            cases E.decrypt k ct (bytesToBitsBE chunkFinalAAD) (chunkNonceWord 0 bn 0) <;> rfl
          | cons ct₂ rest' =>
            simp [ohttpChunkedCIWins]
    have hEncEq (k bn : List Bool) :
        ohttpChunkedEncOracle nonFinalOpenAead 0 validMsg k bn =
          ohttpChunkedEncOracle E 0 validMsg k bn := by
      funext q st
      rfl
    simp only [ohttpChunkedCIGame, ohttpChunkedCIExperiment, hEncEq, hWins]
  · cases h : E.decrypt k c [] n <;> simp [nonFinalOpenAead, chunkAADWord, h]

/- Boundary witness (2) for the LR-IND-CPA (not `IND$`) scope of
`ohttpChunked_singleStream_cpa_ci_of_aead`: prepending a constant `false` bit to any cipher family
`E` preserves both `Correct` and `NonceCipher.INDCPAAD` while separating every ciphertext from
uniform random bits (`head? = some false`). -/
private example
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    (hE : ∀ n, (E n).Correct)
    (hCPA : NonceCipher.INDCPAAD E sampleKey valid validNonce) :
    let falsePrefixAead (n : ℕ) :
        NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k m ad nonce => false :: (E n).encrypt k m ad nonce
        decrypt := fun k c ad nonce => match c with
          | false :: rest => (E n).decrypt k rest ad nonce
          | _ => none }
    (∀ n, (falsePrefixAead n).Correct) ∧
    NonceCipher.INDCPAAD falsePrefixAead sampleKey valid validNonce ∧
    ∀ n k m ad nonce, ((falsePrefixAead n).encrypt k m ad nonce).head? = some false := by
  intro falsePrefixAead
  refine ⟨fun n k m ad nonce => by simp [falsePrefixAead, hE n k m ad nonce], ?_,
    fun _ _ _ _ _ => rfl⟩
  intro W hW
  obtain ⟨_, _, _, machine, c, d, hrealize⟩ := hW.on.exists_halting_polyClock
  let fuel (p : ℕ × List Bool) : ℕ := c * ((encProd encUnary encBits p).length + 1) ^ d
  have hfuel : ComputableInPolyTime fuel (encProd encUnary encBits) encUnary := by
    realize_ppt [fuel]
  let prefixReply (r : List Bool) := if r.headD false then true :: false :: r.tail else r
  let capped (p : ℕ × List Bool) (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
    prefixReply <$> (List.take (fuel p) <$> ProbOracleComp.query ((), req.2))
  let W' n x := ProbOracleComp.simulate (capped (n, x)) (W n x)
  have hW' : IsOraclePPT encBool W' :=
    (hW.isOraclePPTOn_simulate (input := encProd encUnary encBits) (operationEncoding := encUnit)
      (handler := capped) .id' (by
        realize_ppt [encStatelessHandlerCall, capped, prefixReply])).isOraclePPT
  have hTake (T : ℕ) (r : List Bool) :
      (prefixReply (r.take T)).take T = (prefixReply r).take T := by
    rcases r with _ | ⟨_ | _, tl⟩ <;> rcases T with _ | _ | T <;> simp [prefixReply, List.take_take]
  have hDecBool : ∀ g : Bool, (encBool g == encBool true) = g := by decide
  have hEq (n : ℕ) (b : Bool) :
      ProbComp.eval ((falsePrefixAead n).cpaExperiment (sampleKey n) (valid n) (validNonce n)
        (adCPACodec.adapt (W n [])) b) =
      ProbComp.eval ((E n).cpaExperiment (sampleKey n) (valid n) (validNonce n)
        (adCPACodec.adapt (W' n [])) b) := by
    simp only [NonceCipher.cpaExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret_eq_runWith, adCPACodec.runWith_adapt]
    congr 1
    funext k
    let oE := adCPACodec.functionOracle (m := StateT (Bool × List (List Bool)) PMF) fun q s =>
      ProbComp.eval ((E n).cpaOracle (valid n) (validNonce n) k b q s)
    let oF := adCPACodec.functionOracle (m := StateT (Bool × List (List Bool)) PMF) fun q s =>
      ProbComp.eval ((falsePrefixAead n).cpaOracle (valid n) (validNonce n) k b q s)
    have hoF (req : Unit × List Bool) (s : Bool × List (List Bool)) :
        oF req s = (oE req s).map (fun p => (prefixReply p.1, p.2)) := by
      rcases s with ⟨ok, seen⟩
      simp only [oF, oE, OracleCodec.functionOracle]
      cases hdec : adCPACodec.decodeQuery req with
      | none => simp [prefixReply, Pure.pure, StateT.pure, PMF.map]
      | some q =>
        dsimp only [Functor.map, StateT.map, NonceCipher.cpaOracle, falsePrefixAead]
        split_ifs <;> simp [adCPACodec, encSilentOption, prefixReply, PMF.map]
    have hMapEq : (ProbOracleComp.runWith oF (W n []) (true, [])).map (Prod.map encBool id) =
        (ProbOracleComp.runWith oE (W' n []) (true, [])).map (Prod.map encBool id) := by
      rw [show W' n [] = ProbOracleComp.simulate (capped (n, [])) (W n []) from rfl,
        ProbOracleComp.runWith_simulate, (hrealize (n, []) _ oF _).1, (hrealize (n, []) _ _ _).1]
      rw [Turing.MultiTapePTM.runOracle_eq_simulate_take machine (fuel (n, [])),
        ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
      congr 1
      funext ⟨⟨⟩, req⟩ s
      simp only [capped, runWith_norm, pmf_norm, hoF, Prod.map, id_eq, hTake]
    have hRes := congrArg (PMF.map fun p : List Bool × (Bool × List (List Bool)) =>
      p.2.1 && (p.1 == encBool true)) hMapEq
    rw [PMF.map_comp, PMF.map_comp] at hRes
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, hDecBool,
      ← PMF.bind_pure_comp] using hRes
  simpa only [hEq] using hCPA W' hW'

/- Positive byte-to-bit bridge witness linking `OHTTP.Spec` (`deriveResponseKeys`,
`encapsulateResponse`, `decapsulateResponse`, `responseSalt`) to `BindingCore` via
`ohttpSpecWordRespKdf`, `ohttpSpecWordRespKdf_length_le`,
`bytesToBitsBE_responseSalt_injective_of_length_eq`, `ohttpSpecWordRespKdf_deriveResponseKeys`,
`ohttpSharedExpBindingCrossOracle_spec_bridge`, and
`ohttpBinding_decapsulateResponse_spec_bridge` under fixed-length response nonces. -/
private example :
    let ctx : HPKEState :=
      { key := [0x11, 0x22, 0x33, 0x44],
        baseNonce := [0x55, 0x66, 0x77, 0x88],
        seq := 0,
        exporterSecret := [0x99, 0xaa, 0xbb, 0xcc] }
    let encStar : List Byte := [0x01, 0x02, 0x03, 0x04]
    let encOther : List Byte := [0x05, 0x06, 0x07, 0x08]
    let rn : List Byte := [0xde, 0xad, 0xbe, 0xef]
    let respMsg : List Byte := asciiBytes "200 OK"
    ∃ secret keys encResp,
      hpkeContextExport testSuite ctx ohttpResponseLabel (responseSecretLen testSuite) =
        some secret ∧
      deriveResponseKeys testSuite ctx encOther rn ohttpResponseLabel = some keys ∧
      encapsulateResponse testSuite ⟨ctx⟩ encStar rn respMsg = some encResp ∧
      ohttpSpecWordRespKdf testSuite (bytesToBitsBE secret)
        (bytesToBitsBE encOther ++ bytesToBitsBE rn) =
        (bytesToBitsBE keys.aeadKey, bytesToBitsBE keys.aeadNonce) ∧
      (encProd encBits encBits (ohttpSpecWordRespKdf testSuite (bytesToBitsBE secret)
        (bytesToBitsBE encOther ++ bytesToBitsBE rn))).length ≤
        16 * testSuite.nK + 1 + 8 * testSuite.nN ∧
      ohttpSharedExpBindingCrossOracle (ohttpSpecWordRespKdf testSuite) testSuite.toWordAEAD
        (8 * 4) (8 * responseSecretLen testSuite) (fun _ => true)
        (bytesToBitsBE secret) (bytesToBitsBE encStar)
        ((), encOHTTPBindingQuery
          ⟨bytesToBitsBE encOther, bytesToBitsBE rn, bytesToBitsBE respMsg⟩) =
        encSilentOption encBits
          ((encapsulateResponse testSuite ⟨ctx⟩ encOther rn respMsg).map
            (fun r => bytesToBitsBE r.ciphertext)) ∧
      (bytesToBitsBE encOther ++ bytesToBitsBE rn ≠
        bytesToBitsBE encStar ++ bytesToBitsBE rn) ∧
      (decapsulateResponse testSuite ⟨ctx⟩ encStar encResp).isSome =
        (let kn := ohttpSpecWordRespKdf testSuite (bytesToBitsBE secret)
            (bytesToBitsBE encStar ++ bytesToBitsBE encResp.responseNonce)
        (testSuite.toWordAEAD.decrypt kn.1
          (bytesToBitsBE encResp.ciphertext) [] kn.2).isSome) := by
  intro ctx encStar encOther rn respMsg
  obtain ⟨secret, hExp⟩ := Option.isSome_iff_exists.mp
    ((hpkeContextExport_isSome_iff (suite := testSuite) (ctx := ctx)
      (exporterContext := ohttpResponseLabel) (L := responseSecretLen testSuite)).mpr
      ⟨by decide, by decide⟩)
  obtain ⟨keys, hKeys⟩ := Option.isSome_iff_exists.mp
    ((deriveResponseKeys_isSome_iff testSuite ctx encOther rn ohttpResponseLabel).mpr
      ⟨by decide, by decide⟩)
  obtain ⟨encResp, hEncResp, _⟩ :=
    ohttp_decapsulateResponse_encapsulateResponse testSuite taggedByteAead_correct (by decide)
      ctx encStar rn respMsg (by decide)
  obtain ⟨hCross, hSep⟩ := ohttpSharedExpBindingCrossOracle_spec_bridge (ctx := ⟨ctx⟩)
    (encByteLen := 4)
    (validResp := fun _ => true) (encStar := encStar) (enc := encOther) (rn := rn) (resp := respMsg)
    (by decide) hExp (by decide) (by decide) (by decide) rfl
  have hDecBridge := ohttpBinding_decapsulateResponse_spec_bridge (ctx := ⟨ctx⟩)
    (encStar := encStar) (by decide) hExp encResp
  have hRnEnc : encResp.responseNonce = rn := by
    simp only [encapsulateResponse, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at hEncResp
    obtain ⟨_, _, hEq⟩ := hEncResp
    exact congrArg EncapsulatedResponse.responseNonce hEq.symm
  have hLenEnc : encResp.responseNonce.length = responseSecretLen testSuite :=
    hRnEnc ▸ (by decide)
  simp only [length_bytesToBitsBE, hLenEnc, beq_self_eq_true, ↓reduceIte] at hDecBridge
  refine ⟨secret, keys, encResp, hExp, hKeys, hEncResp,
    ohttpSpecWordRespKdf_deriveResponseKeys hExp hKeys,
    ohttpSpecWordRespKdf_length_le testSuite _ _, hCross, hSep rn (by decide), hDecBridge⟩

/- Negative wrong-length `response_nonce` and unframed-concatenation collision witness:
1. Unframed raw salts without equal `rn` length collide (`[0x01] || [0x02, 0x03] =
   [0x01, 0x02] || [0x03]` both in bytes and bits), explaining why fixed `rn` length is required
   for `bytesToBitsBE_responseSalt_injective_of_length_eq`.
2. Wrong-length `response_nonce` is rejected both by `OHTTP.Spec.decapsulateResponse` (via
   `ohttpBinding_decapsulateResponse_spec_bridge`) and by `ohttpSharedExpBindingCrossOracle` /
   `ohttpSelectiveSharedExpBindingExperiment` (exact winning probability `0`, even under
   `brokenWordAead`). -/
private example :
    let ctx : HPKEState :=
      { key := [0x11, 0x22, 0x33, 0x44],
        baseNonce := [0x55, 0x66, 0x77, 0x88],
        seq := 0,
        exporterSecret := [0x99, 0xaa, 0xbb, 0xcc] }
    let enc₁ : List Byte := [0x01]
    let rn₁ : List Byte := [0x02, 0x03]
    let enc₂ : List Byte := [0x01, 0x02]
    let rn₂ : List Byte := [0x03]
    let badCand : EncapsulatedResponse := ⟨[0xaa, 0xbb], [0x01, 0x02]⟩
    (enc₁ ≠ enc₂ ∧ responseSalt enc₁ rn₁ = responseSalt enc₂ rn₂ ∧
      bytesToBitsBE enc₁ ++ bytesToBitsBE rn₁ = bytesToBitsBE enc₂ ++ bytesToBitsBE rn₂) ∧
    (∀ encA encB rnA rnB : List Byte, rnA.length = rnB.length →
      bytesToBitsBE encA ++ bytesToBitsBE rnA = bytesToBitsBE encB ++ bytesToBitsBE rnB →
      encA = encB ∧ rnA = rnB) ∧
    (decapsulateResponse testSuite ⟨ctx⟩ enc₁ badCand).isSome = false ∧
    ohttpSharedExpBindingCrossOracle (ohttpSpecWordRespKdf testSuite) testSuite.toWordAEAD
      (8 * 4) (8 * responseSecretLen testSuite) (fun _ => true)
      (bytesToBitsBE [0x01, 0x02, 0x03, 0x04]) (bytesToBitsBE [0x01, 0x02, 0x03, 0x04])
      ((), encOHTTPBindingQuery
        ⟨bytesToBitsBE [0x05, 0x06, 0x07, 0x08], bytesToBitsBE [0xaa, 0xbb], []⟩) = [] ∧
    Game.succProbability (ProbComp.eval
      (ohttpSelectiveSharedExpBindingExperiment toyWordKEM testExpKs testRespKdf brokenWordAead
        sampleRN3 2 3 (fun _ => true) [] [false]
        (fun inp => pure (some ⟨true :: inp.rnStar, inp.ctHonest⟩)))) = 0 := by
  intro ctx enc₁ rn₁ enc₂ rn₂ badCand
  refine ⟨by decide, fun _ _ _ _ hrn heq =>
    bytesToBitsBE_responseSalt_injective_of_length_eq hrn heq, ?_, by decide, ?_⟩
  · obtain ⟨secret, hExp⟩ := Option.isSome_iff_exists.mp
      ((hpkeContextExport_isSome_iff (suite := testSuite) (ctx := ctx)
        (exporterContext := ohttpResponseLabel) (L := responseSecretLen testSuite)).mpr
        ⟨by decide, by decide⟩)
    have hBridge := ohttpBinding_decapsulateResponse_spec_bridge (ctx := ⟨ctx⟩)
      (encStar := enc₁) (by decide) hExp badCand
    simpa [badCand, length_bytesToBitsBE, responseSecretLen, testSuite] using hBridge
  · have hEval : ProbComp.eval
        (ohttpSelectiveSharedExpBindingExperiment toyWordKEM testExpKs testRespKdf brokenWordAead
          sampleRN3 2 3 (fun _ => true) [] [false]
          (fun inp => pure (some ⟨true :: inp.rnStar, inp.ctHonest⟩))) = PMF.pure false := by
      simp only [ohttpSelectiveSharedExpBindingExperiment, toyWordKEM, sampleRN3, runWith_norm,
        pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun rn hrn => ?_
      have hrnLen : rn.length = 3 :=
        BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hrn)
      simp [hrnLen, runWith_norm, pmf_norm]
    rw [hEval]
    simp [Game.succProbability]

/-- Non-uniform `0^n`-prefixed encapsulation sampler supported on `{0^n ++ ct0 | ct0.length = n}`
(modeling negligible-density KEM encapsulations such as uncompressed curve points). -/
private noncomputable def sampleZeroPrefixedEnc (n : ℕ) : ProbComp (List Bool) :=
  (List.replicate n false ++ ·) <$> BitString.sampleList n

private theorem sampleZeroPrefixedEnc_ppt_and_len :
    IsPPTOn encUnary encBits sampleZeroPrefixedEnc ∧
    (∀ n, ∀ e ∈ (ProbComp.eval (sampleZeroPrefixedEnc n)).support, e.length = 2 * n) := by
  refine ⟨?_, fun n e he => ?_⟩
  · unfold sampleZeroPrefixedEnc
    realize_ppt
  simp only [sampleZeroPrefixedEnc, ProbComp.eval_map, BitString.eval_sampleList,
    PMF.mem_support_map_iff] at he
  obtain ⟨ct0, hct0, rfl⟩ := he
  have hlen := BitString.length_of_mem_support_uniformList hct0
  simp [hlen]
  omega

/- Positive instantiation of `ohttpRespBinding_negligible_of_prf_intCtxt` on the non-uniform
`0^n`-prefixed encapsulation sampler `sampleZeroPrefixedEnc` (`encLen n = 2 * n`,
`rnLen n = keyLen n = nonceLen n = n`), proving negligible forging probability directly from
`PseudorandomFunctionOn` and `NonceCipher.CiphertextIntegrity`. -/
private example
    {respKdf : List Bool → List Bool → List Bool}
    {aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)}
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hCtCap : ∀ n k, k.length = n → ∀ r, r.length = n →
      ((aead n).encrypt k (List.replicate n false) [] r).length ≤ 2 * n)
    (hPRF : PseudorandomFunctionOn (ohttpSaltValid (fun n => 2 * n) id) (fun n => n + n) respKdf)
    (hCI : CiphertextIntegrity aead (fun n => BitString.sampleList n)
      (fun _ _ => true) (fun n r => r.length == n))
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame (fun n => 2 * n) id id sampleZeroPrefixedEnc respKdf aead
        (fun _ _ => true) (fun n => List.replicate n false) A n))) := by
  have h2n : ComputableInPolyTime (fun n => 2 * n) encUnary encUnary := by realize_ppt
  have hHon : ComputableInPolyTime (fun n => List.replicate n false) encUnary encBits := by
    realize_ppt
  exact ohttpRespBinding_negligible_of_prf_intCtxt (fun n => 2 * n) id id id
    sampleZeroPrefixedEnc respKdf aead (fun _ _ => true) (fun n => List.replicate n false)
    (fun n => 2 * n) h2n .id' .id' .id' h2n sampleZeroPrefixedEnc_ppt_and_len.1
    sampleZeroPrefixedEnc_ppt_and_len.2 hEnc hDec (.const true) hHon (fun _ => rfl) hCtCap
    hPRF hCI A hA

/- Negative witness for `sampleEnc` parameterization: a `0^n`-branch `respKdf` that outputs
`0^(2n)` whenever `salt.take n = 0^n` (negligible probability under uniform `encStar`) is caught
with **exact probability `1`** for every `n ≥ 1` (hence `¬ Negligible`) under
`sampleZeroPrefixedEnc` by an explicit 0-query oracle-PPT adversary for every `Correct` AEAD
family `aead` and every fallback `F`. -/
private example
    (F : List Bool → List Bool → List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hCorr : ∀ n, (aead n).Correct)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits) :
    let respKdf0 (s salt : List Bool) : List Bool :=
      if salt.take s.length == List.replicate s.length false then
        List.replicate (2 * s.length) false
      else F s salt
    let forgeAdv (n : ℕ) (inp : List Bool) : FunctionOracleComp Unit (Option OHTTPBindingForgery) :=
      let dec := (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).decode inp
      let zeros := List.replicate n false
      pure (some ⟨flipHeadBit dec.2.1, (aead n).encrypt zeros zeros [] zeros⟩)
    IsOraclePPT (encSilentOption encOHTTPBindingForgery) forgeAdv ∧
    (∀ n, 1 ≤ n → Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame (fun n => 2 * n) id id sampleZeroPrefixedEnc respKdf0 aead
        (fun _ _ => true) (fun n => List.replicate n false) forgeAdv n)) = 1) ∧
    ¬ Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame (fun n => 2 * n) id id sampleZeroPrefixedEnc respKdf0 aead
        (fun _ _ => true) (fun n => List.replicate n false) forgeAdv n))) := by
  intro respKdf0 forgeAdv
  have hPPT : IsOraclePPT (encSilentOption encOHTTPBindingForgery) forgeAdv := by
    dsimp only [forgeAdv]
    realize_ppt
  have hOne : ∀ n, 1 ≤ n → Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame (fun n => 2 * n) id id sampleZeroPrefixedEnc respKdf0 aead
        (fun _ _ => true) (fun n => List.replicate n false) forgeAdv n)) = 1 := by
    intro n hn
    have hEval : ProbComp.eval
        (ohttpRespBindingGame (fun n => 2 * n) id id sampleZeroPrefixedEnc respKdf0 aead
          (fun _ _ => true) (fun n => List.replicate n false) forgeAdv n) = PMF.pure true := by
      simp only [ohttpRespBindingGame, sampleZeroPrefixedEnc, forgeAdv,
        (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).decode_enc,
        ProbComp.eval_map, BitString.eval_sampleList, runWith_norm, pmf_norm]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun sec hsec =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct0 _ =>
          Probability.PMF.bind_eq_pure_of_forall_mem_support fun rnStar hrn => ?_
      have hsL := BitString.length_of_mem_support_uniformList hsec
      have hrL := BitString.length_of_mem_support_uniformList hrn
      have hrNe : rnStar ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hTake : ((List.replicate n false ++ ct0) ++ flipHeadBit rnStar).take n =
          List.replicate n false := by
        rw [List.append_assoc, List.take_left' (by simp)]
      have hKdf : respKdf0 sec ((List.replicate n false ++ ct0) ++ flipHeadBit rnStar) =
          List.replicate n false ++ List.replicate n false := by
        simp only [respKdf0, hsL, hTake, beq_self_eq_true, ↓reduceIte,
          show 2 * n = n + n by omega, List.replicate_add]
      have hPairNe : (flipHeadBit rnStar,
          (aead n).encrypt (List.replicate n false) (List.replicate n false) []
            (List.replicate n false)) ≠
          (rnStar, (aead n).encrypt
            ((respKdf0 sec ((List.replicate n false ++ ct0) ++ rnStar)).take n)
            (List.replicate n false) []
            ((respKdf0 sec ((List.replicate n false ++ ct0) ++ rnStar)).drop n)) :=
        fun h => flipHeadBit_ne_self rnStar (congrArg Prod.fst h)
      simp only [length_flipHeadBit_of_ne_nil hrNe, hrL, beq_self_eq_true,
        bne_iff_ne.mpr hPairNe, Bool.and_self, ↓reduceIte, hKdf,
        List.take_left' (List.length_replicate (n := n) (a := false)),
        List.drop_left' (List.length_replicate (n := n) (a := false)), ProbComp.eval_pure]
      rw [hCorr n]
      rfl
    rw [hEval]
    simp [Game.succProbability]
  refine ⟨hPPT, hOne, fun hNeg => ?_⟩
  have h0 : Filter.Tendsto (fun n => Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame (fun n => 2 * n) id id sampleZeroPrefixedEnc respKdf0 aead
        (fun _ _ => true) (fun n => List.replicate n false) forgeAdv n)))
      Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hNeg 0
  have h1 : Filter.Tendsto (fun n => Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame (fun n => 2 * n) id id sampleZeroPrefixedEnc respKdf0 aead
        (fun _ _ => true) (fun n => List.replicate n false) forgeAdv n)))
      Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => (hOne n hn).symm⟩)
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end CslibFrontierTests.Crypto.OHTTP
