/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HPKE.Spec
import CslibFrontier.Crypto.Primitives.ByteString.Format

/-!
# Oblivious HTTP (RFC 9458): Byte-Level Specification and Functional Correctness

This module formalizes the core byte-level specification of **Oblivious HTTP (OHTTP)**
(M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.1–4.4)
directly on top of `CslibFrontier.Crypto.Protocols.HPKE.Spec` (RFC 9180, Sections 5.1–5.3),
big-endian `I2OSP` ([RFC8017]), and deterministic nonce-based AEAD
(`Cslib.Crypto.NonceCipher`, [BonehShoup2023]):

1. **7-byte OHTTP request header (`OHTTPHeader`, `encodeHeader`):**
   `hdr = I2OSP(key_id, 1) || I2OSP(kem_id, 2) || I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)`
   with exact length `7`, prefix-free injectivity (`encodeHeader_append_inj`,
   `encodeHeader_injective`), and suite consistency checking (`OHTTPHeader.matchesSuite`).
2. **Domain-separated HPKE request `info` and exporter labels:**
   * Standard RFC 9458 request `info`: `"message/bhttp request" || 0x00 || hdr` (`ohttpRequestInfo`).
   * Chunked OHTTP (`draft-ietf-ohai-chunked-ohttp-08`, Section 6.1) request `info`:
     `"message/bhttp chunked request" || 0x00 || hdr` (`chunkedRequestInfo`).
   * Response exporter labels `"message/bhttp response"` (`ohttpResponseLabel`) and
     `"message/bhttp chunked response"` (`chunkedResponseLabel`), response expand labels `"key"`
     and `"nonce"`, and chunk finality AAD `"final"` (`chunkFinalAAD`), with pairwise injectivity
     and cross-mode separation theorems (`ohttpRequestInfo_injective`,
     `chunkedRequestInfo_injective`, `ohttpRequestInfo_ne_chunkedRequestInfo`).
3. **HPKE context export (`hpkeContextExport`):**
   `LabeledExpand(exporter_secret, "sec", exporter_context, L)` (RFC 9180 Section 5.3),
   parameterized over any `KDF.ByteKDF` (e.g. RFC 5869 `HKDF-SHA256` with
   `maxExpandLen = 255 * Nh`, or another KDF's own RFC 9180 §5.3 bound).
4. **RFC 9458 Sections 4.3–4.4 request and response encapsulation/decapsulation:**
   `encapsulateRequest`, `decapsulateRequest`, `deriveResponseKeys` (`salt = enc || response_nonce`,
   `HKDF-Extract(salt, secret)`, `HKDF-Expand(prk, "key", Nk)`, `HKDF-Expand(prk, "nonce", Nn)`),
   `encapsulateResponse`, and `decapsulateResponse`, with exact honest-run functional correctness
   (`ohttp_decapsulateRequest_encapsulateRequest`, `ohttp_decapsulateResponse_encapsulateResponse`,
   `ohttp_roundTrip`).

Chunked streaming encryption (`draft-ietf-ohai-chunked-ohttp`) and truncation counterexamples live
in `CslibFrontier.Crypto.Protocols.OHTTP.Chunked`; cryptographic security games and reductions live
in `RelaySecurity`, `Binding`, and `ChunkedSecurity`.

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.OHTTPHeader`, `Cslib.Crypto.Protocols.OHTTP.OHTTPHeader.ofSuite`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPHeader.matchesSuite`,
  `Cslib.Crypto.Protocols.OHTTP.encodeHeader`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPHeader.toBytes`: RFC 9458 7-byte request header and
  ciphersuite consistency check.
* `Cslib.Crypto.Protocols.OHTTP.ohttpRequestLabel`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpResponseLabel`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedRequestLabel`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedResponseLabel`,
  `Cslib.Crypto.Protocols.OHTTP.responseKeyLabel`,
  `Cslib.Crypto.Protocols.OHTTP.responseNonceLabel`,
  `Cslib.Crypto.Protocols.OHTTP.chunkFinalAAD`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRequestInfo`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedRequestInfo`: RFC 9458 and Chunked OHTTP labels and
  request `info` builders.
* `Cslib.Crypto.Protocols.OHTTP.hpkeContextExport`: RFC 9180 HPKE exporter interface.
* `Cslib.Crypto.Protocols.OHTTP.EncapsulatedRequest`,
  `Cslib.Crypto.Protocols.OHTTP.OHTTPResponseKeys`,
  `Cslib.Crypto.Protocols.OHTTP.EncapsulatedResponse`,
  `Cslib.Crypto.Protocols.OHTTP.responseSecretLen`,
  `Cslib.Crypto.Protocols.OHTTP.responseSalt`,
  `Cslib.Crypto.Protocols.OHTTP.deriveResponseKeys`,
  `Cslib.Crypto.Protocols.OHTTP.encapsulateRequest`,
  `Cslib.Crypto.Protocols.OHTTP.decapsulateRequest`,
  `Cslib.Crypto.Protocols.OHTTP.encapsulateResponse`,
  `Cslib.Crypto.Protocols.OHTTP.decapsulateResponse`: RFC 9458 request/response encapsulation.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.encodeHeader_append_inj`,
  `Cslib.Crypto.Protocols.OHTTP.encodeHeader_injective`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRequestInfo_injective`,
  `Cslib.Crypto.Protocols.OHTTP.chunkedRequestInfo_injective`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRequestInfo_ne_chunkedRequestInfo`,
  `Cslib.Crypto.Protocols.OHTTP.responseSalt_injective_of_length_eq`:
  header, request-`info`, cross-mode, and `salt = enc || response_nonce` domain separation.
* `Cslib.Crypto.Protocols.OHTTP.deriveResponseKeys_lengths`,
  `Cslib.Crypto.Protocols.OHTTP.deriveResponseKeys_eq_none_of_not_supportsAead`: exact key and
  nonce lengths and Export-only / zero-key rejection.
* `Cslib.Crypto.Protocols.OHTTP.encapsulateRequest_eq_none_of_mismatch`,
  `Cslib.Crypto.Protocols.OHTTP.encapsulateRequest_eq_none_of_not_supportsAead`,
  `Cslib.Crypto.Protocols.OHTTP.encapsulateRequest_consistent_of_eq_some`,
  `Cslib.Crypto.Protocols.OHTTP.decapsulateRequest_eq_none_of_mismatch`,
  `Cslib.Crypto.Protocols.OHTTP.decapsulateRequest_eq_none_of_not_supportsAead`,
  `Cslib.Crypto.Protocols.OHTTP.decapsulateRequest_eq_none_of_header_ne`,
  `Cslib.Crypto.Protocols.OHTTP.decapsulateRequest_consistent_of_eq_some`,
  `Cslib.Crypto.Protocols.OHTTP.encapsulateResponse_eq_none_of_not_supportsAead`,
  `Cslib.Crypto.Protocols.OHTTP.decapsulateResponse_eq_none_of_not_supportsAead`:
  RFC 9458 Sections 4.1, 4.3, and 4.4 Export-only rejection, header-versus-suite, wire-header, and
  KEM consistency enforcement.
* `Cslib.Crypto.Protocols.OHTTP.ohttp_decapsulateRequest_encapsulateRequest`,
  `Cslib.Crypto.Protocols.OHTTP.ohttp_decapsulateResponse_encapsulateResponse`,
  `Cslib.Crypto.Protocols.OHTTP.ohttp_roundTrip`: exact honest-run functional correctness.

## References

* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.1–4.4 and
  Appendix A.
* T. Pauly and M. Thomson, *Chunked Oblivious HTTP Messages*, IETF Internet-Draft
  `draft-ietf-ohai-chunked-ohttp-08`, February 2026, Sections 4–6.
* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IRTF RFC 9180,
  February 2022, Sections 5.1–5.3 and 6.1.
* M. Thomson and C. A. Wood, *Binary Representation of HTTP Messages*, IETF RFC 9292, August 2022,
  Section 7 (`"message/bhttp"` media type).
* [H. Krawczyk and P. Eronen, *HMAC-based Extract-and-Expand Key Derivation Function (HKDF)*,
  RFC 5869, May 2010][RFC5869], Sections 2.2–2.3.
* [K. Moriarty, B. Kaliski, J. Jonsson, and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Section 4.1 (`I2OSP`).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.5 (nonce-based AEAD syntax).
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib.Crypto
open Cslib.Crypto.Protocols.HPKE
open scoped Cslib.Crypto.Format

/-! ### 1. RFC 9458 7-byte header and domain-separation labels -/

/-- RFC 9458 Sections 4.1 (Figure 4) and 4.3 OHTTP request header identifying the gateway key
configuration and HPKE ciphersuite `(key_id, kem_id, kdf_id, aead_id)`. -/
structure OHTTPHeader where
  /-- 8-bit key configuration identifier `key_id`. -/
  keyId : ℕ
  /-- `keyId` fits in 1 byte (`I2OSP(key_id, 1)`). -/
  keyId_lt : keyId < 256
  /-- 16-bit HPKE KEM identifier `kem_id`. -/
  kemId : ℕ
  /-- `kemId` fits in 2 bytes (`I2OSP(kem_id, 2)`). -/
  kemId_lt : kemId < 65536
  /-- 16-bit HPKE KDF identifier `kdf_id`. -/
  kdfId : ℕ
  /-- `kdfId` fits in 2 bytes (`I2OSP(kdf_id, 2)`). -/
  kdfId_lt : kdfId < 65536
  /-- 16-bit HPKE AEAD identifier `aead_id`. -/
  aeadId : ℕ
  /-- `aeadId` fits in 2 bytes (`I2OSP(aead_id, 2)`). -/
  aeadId_lt : aeadId < 65536
  deriving DecidableEq

/-- Construct an `OHTTPHeader` matching `keyId` and the ciphersuite identifiers of `suite`. -/
@[expose] def OHTTPHeader.ofSuite (keyId : ℕ) (hKey : keyId < 256) (suite : HPKESuiteParams) :
    OHTTPHeader :=
  ⟨keyId, hKey, suite.kemId, suite.kemId_lt, suite.kdfId, suite.kdfId_lt,
    suite.aeadId, suite.aeadId_lt⟩

/-- Check whether an `OHTTPHeader` matches the ciphersuite identifiers `(kemId, kdfId, aeadId)` of
`suite` (RFC 9458, Section 4.3). -/
@[expose] def OHTTPHeader.matchesSuite (hdr : OHTTPHeader) (suite : HPKESuiteParams) : Bool :=
  hdr.kemId == suite.kemId && hdr.kdfId == suite.kdfId && hdr.aeadId == suite.aeadId

/-- `hdr.matchesSuite suite` holds if and only if `hdr` carries the exact `(kemId, kdfId, aeadId)`
identifiers of `suite`. -/
@[simp, scoped grind =] theorem OHTTPHeader.matchesSuite_iff (hdr : OHTTPHeader)
    (suite : HPKESuiteParams) :
    hdr.matchesSuite suite = true ↔
      hdr.kemId = suite.kemId ∧ hdr.kdfId = suite.kdfId ∧ hdr.aeadId = suite.aeadId := by
  simp [OHTTPHeader.matchesSuite, and_assoc]

/-- `OHTTPHeader.ofSuite` always satisfies `OHTTPHeader.matchesSuite`. -/
theorem OHTTPHeader.matchesSuite_ofSuite (keyId : ℕ) (hKey : keyId < 256)
    (suite : HPKESuiteParams) :
    (OHTTPHeader.ofSuite keyId hKey suite).matchesSuite suite = true := by
  grind [OHTTPHeader.ofSuite]

/-- Encode the 7-byte RFC 9458 request header
`concat(I2OSP(key_id, 1), I2OSP(kem_id, 2), I2OSP(kdf_id, 2), I2OSP(aead_id, 2))`,
returning `none` if any identifier overflows its field width. -/
@[expose] def encodeHeader (keyId kemId kdfId aeadId : ℕ) : Option (List Byte) := do
  let kid ← i2osp 1 keyId
  let k ← i2osp 2 kemId
  let d ← i2osp 2 kdfId
  let a ← i2osp 2 aeadId
  return kid ++ k ++ d ++ a

private def headerFmt : Format OHTTPHeader true :=
  (Format.uint 1 ⧺ Format.u16 ⧺ Format.u16 ⧺ Format.u16).comap
    (fun h => (⟨h.keyId, h.keyId_lt⟩, ⟨h.kemId, h.kemId_lt⟩,
      ⟨h.kdfId, h.kdfId_lt⟩, ⟨h.aeadId, h.aeadId_lt⟩))
    fun ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl

private theorem encode_headerFmt (h : OHTTPHeader) :
    headerFmt.encode h = (natToFixedBytesBE 1 h.keyId).toList ++
      ((natToFixedBytesBE 2 h.kemId).toList ++
        ((natToFixedBytesBE 2 h.kdfId).toList ++ (natToFixedBytesBE 2 h.aeadId).toList)) := rfl

private theorem encodeHeader_eq_headerFmt (h : OHTTPHeader) :
    encodeHeader h.keyId h.kemId h.kdfId h.aeadId = some (headerFmt.encode h) := by
  simp [encodeHeader, encode_headerFmt, i2osp_eq_natToFixedBytesBE (len := 1) h.keyId_lt,
    i2osp_eq_natToFixedBytesBE (len := 2) h.kemId_lt,
    i2osp_eq_natToFixedBytesBE (len := 2) h.kdfId_lt,
    i2osp_eq_natToFixedBytesBE (len := 2) h.aeadId_lt, List.append_assoc]

/-- `encodeHeader` succeeds if and only if `keyId < 256` and `kemId, kdfId, aeadId < 65536`. -/
@[simp, scoped grind =] theorem encodeHeader_isSome_iff {keyId kemId kdfId aeadId : ℕ} :
    (encodeHeader keyId kemId kdfId aeadId).isSome ↔
      keyId < 256 ∧ kemId < 65536 ∧ kdfId < 65536 ∧ aeadId < 65536 := by
  simp [encodeHeader, Option.isSome_iff_exists, Option.bind_eq_some_iff, i2osp_eq_some_iff,
    and_assoc]

/-- Every successful `encodeHeader` output has exact length `7` bytes. -/
theorem encodeHeader_length {keyId kemId kdfId aeadId : ℕ} {bs : List Byte}
    (h : encodeHeader keyId kemId kdfId aeadId = some bs) :
    bs.length = 7 := by
  obtain ⟨hk, hm, hd, ha⟩ := encodeHeader_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨_, h⟩)
  rw [Option.some.inj (h.symm.trans (encodeHeader_eq_headerFmt ⟨_, hk, _, hm, _, hd, _, ha⟩)),
    encode_headerFmt]
  dsimp only
  simp

/-- Unwrapped 7-byte wire serialization of an `OHTTPHeader`. -/
@[expose] def OHTTPHeader.toBytes (h : OHTTPHeader) : List Byte :=
  (encodeHeader h.keyId h.kemId h.kdfId h.aeadId).get
    (encodeHeader_isSome_iff.mpr ⟨h.keyId_lt, h.kemId_lt, h.kdfId_lt, h.aeadId_lt⟩)

/-- Every `OHTTPHeader.toBytes` has exact length `7` bytes. -/
@[simp, scoped grind =] theorem OHTTPHeader.length_toBytes (h : OHTTPHeader) :
    h.toBytes.length = 7 :=
  encodeHeader_length (Option.some_get _).symm

/-- Prefix-free injectivity of `encodeHeader`: equal concatenations `h₁ ++ t₁ = h₂ ++ t₂` force
identical `(keyId, kemId, kdfId, aeadId)` fields and identical trailing suffixes `t₁ = t₂`. -/
theorem encodeHeader_append_inj {k₁ m₁ d₁ a₁ k₂ m₂ d₂ a₂ : ℕ} {h₁ h₂ t₁ t₂ : List Byte}
    (hh₁ : encodeHeader k₁ m₁ d₁ a₁ = some h₁) (hh₂ : encodeHeader k₂ m₂ d₂ a₂ = some h₂)
    (heq : h₁ ++ t₁ = h₂ ++ t₂) :
    k₁ = k₂ ∧ m₁ = m₂ ∧ d₁ = d₂ ∧ a₁ = a₂ ∧ t₁ = t₂ := by
  obtain ⟨hk₁, hm₁, hd₁, ha₁⟩ := encodeHeader_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨_, hh₁⟩)
  obtain ⟨hk₂, hm₂, hd₂, ha₂⟩ := encodeHeader_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨_, hh₂⟩)
  obtain rfl := Option.some.inj
    (hh₁.symm.trans (encodeHeader_eq_headerFmt ⟨_, hk₁, _, hm₁, _, hd₁, _, ha₁⟩))
  obtain rfl := Option.some.inj
    (hh₂.symm.trans (encodeHeader_eq_headerFmt ⟨_, hk₂, _, hm₂, _, hd₂, _, ha₂⟩))
  obtain ⟨hh, rfl⟩ := headerFmt.encode_append_inj heq
  cases hh
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `encodeHeader` is injective on its domain. -/
theorem encodeHeader_injective {k₁ m₁ d₁ a₁ k₂ m₂ d₂ a₂ : ℕ} {bs : List Byte}
    (h₁ : encodeHeader k₁ m₁ d₁ a₁ = some bs) (h₂ : encodeHeader k₂ m₂ d₂ a₂ = some bs) :
    k₁ = k₂ ∧ m₁ = m₂ ∧ d₁ = d₂ ∧ a₁ = a₂ := by
  have ⟨hk, hm, hd, ha, _⟩ := encodeHeader_append_inj h₁ h₂ (by simp : bs ++ [] = bs ++ [])
  exact ⟨hk, hm, hd, ha⟩

/-- `OHTTPHeader.toBytes` is injective. -/
theorem OHTTPHeader.toBytes_injective : Function.Injective OHTTPHeader.toBytes :=
  headerFmt.injective_of_eq fun h =>
    Option.some.inj ((Option.some_get _).trans (encodeHeader_eq_headerFmt h))

/-- RFC 9458 Section 4.3 request media-type label `"message/bhttp request"` (referencing the
`"message/bhttp"` media type of RFC 9292 Section 7). -/
@[expose] def ohttpRequestLabel : List Byte :=
  asciiBytes "message/bhttp request"

/-- RFC 9458 Section 4.4 response exporter context label `"message/bhttp response"`. -/
@[expose] def ohttpResponseLabel : List Byte :=
  asciiBytes "message/bhttp response"

/-- `draft-ietf-ohai-chunked-ohttp-08` Section 6.1 chunked request media-type label
`"message/bhttp chunked request"`. -/
@[expose] def chunkedRequestLabel : List Byte :=
  asciiBytes "message/bhttp chunked request"

/-- `draft-ietf-ohai-chunked-ohttp-08` Section 6.2 chunked response exporter context label
`"message/bhttp chunked response"`. -/
@[expose] def chunkedResponseLabel : List Byte :=
  asciiBytes "message/bhttp chunked response"

/-- RFC 9458 Section 4.4 response AEAD key expand label `"key"`. -/
@[expose] def responseKeyLabel : List Byte :=
  asciiBytes "key"

/-- RFC 9458 Section 4.4 response AEAD nonce expand label `"nonce"`. -/
@[expose] def responseNonceLabel : List Byte :=
  asciiBytes "nonce"

/-- `draft-ietf-ohai-chunked-ohttp-08` Sections 6.1–6.2 final-chunk AAD sentinel `"final"`. -/
@[expose] def chunkFinalAAD : List Byte :=
  asciiBytes "final"

/-- RFC 9180 Section 5.3 HPKE exporter expand label `"sec"`. -/
@[expose] def hpkeExportLabel : List Byte :=
  asciiBytes "sec"

/-- RFC 9458 Section 4.3 HPKE request `info` parameter:
`"message/bhttp request" || 0x00 || hdr`. -/
@[expose] def ohttpRequestInfo (hdr : List Byte) : List Byte :=
  ohttpRequestLabel ++ [0x00] ++ hdr

/-- `draft-ietf-ohai-chunked-ohttp-08` Section 6.1 HPKE chunked request `info` parameter:
`"message/bhttp chunked request" || 0x00 || hdr`. -/
@[expose] def chunkedRequestInfo (hdr : List Byte) : List Byte :=
  chunkedRequestLabel ++ [0x00] ++ hdr

/-- `ohttpRequestInfo` is injective in `hdr`. -/
theorem ohttpRequestInfo_injective : Function.Injective ohttpRequestInfo :=
  (Format.dstStr "message/bhttp request" ▸⧺ Format.rawTail).injective_of_eq fun _ => by
    simp [ohttpRequestInfo, ohttpRequestLabel]

/-- `chunkedRequestInfo` is injective in `hdr`. -/
theorem chunkedRequestInfo_injective : Function.Injective chunkedRequestInfo :=
  (Format.dstStr "message/bhttp chunked request" ▸⧺ Format.rawTail).injective_of_eq fun _ => by
    simp [chunkedRequestInfo, chunkedRequestLabel]

/-- Standard RFC 9458 request `info` and Chunked OHTTP request `info` never collide for any
headers `hdr₁`, `hdr₂`. -/
theorem ohttpRequestInfo_ne_chunkedRequestInfo (hdr₁ hdr₂ : List Byte) :
    ohttpRequestInfo hdr₁ ≠ chunkedRequestInfo hdr₂ := by
  have h := Format.encode_ne_of_prefixesDisjoint
    (Format.dstStr "message/bhttp request" ▸⧺ Format.rawTail)
    (Format.dstStr "message/bhttp chunked request" ▸⧺ Format.rawTail)
    (by decide_prefixes_disjoint) hdr₁ hdr₂
  simpa [ohttpRequestInfo, chunkedRequestInfo, ohttpRequestLabel, chunkedRequestLabel] using h

/-- Standard and chunked response exporter labels are distinct. -/
theorem ohttpResponseLabel_ne_chunkedResponseLabel :
    ohttpResponseLabel ≠ chunkedResponseLabel := by
  decide

/-- Response AEAD key and nonce expand labels (`"key"` vs `"nonce"`) are distinct. -/
theorem responseKeyLabel_ne_responseNonceLabel :
    responseKeyLabel ≠ responseNonceLabel := by
  decide

/-! ### 2. RFC 9180 Context.Export -/

/-- RFC 9180 Section 5.3 `Context.Export(exporter_context, L)`:
both roles use their shared state to compute
`LabeledExpand(ctx.exporterSecret, "sec", exporterContext, L)`, returning `none` when
`65536 ≤ L` or `suite.kdf.maxExpandLen < L` (`255 * suite.kdf.digestLen` for HKDF suites). -/
@[expose] def hpkeContextExport (suite : HPKESuiteParams) (ctx : HPKEState)
    (exporterContext : List Byte) (L : ℕ) : Option (List Byte) :=
  labeledExpand suite.kdf suite.suiteId ctx.exporterSecret hpkeExportLabel exporterContext L

/-- `hpkeContextExport` succeeds if and only if `L < 65536` and `L ≤ suite.kdf.maxExpandLen`. -/
@[simp, scoped grind =] theorem hpkeContextExport_isSome_iff {suite : HPKESuiteParams}
    {ctx : HPKEState} {exporterContext : List Byte} {L : ℕ} :
    (hpkeContextExport suite ctx exporterContext L).isSome ↔
      L < 65536 ∧ L ≤ suite.kdf.maxExpandLen :=
  labeledExpand_isSome_iff

/-- Every successful output of `hpkeContextExport` has exact length `L`. -/
theorem hpkeContextExport_length {suite : HPKESuiteParams} {ctx : HPKEState}
    {exporterContext out : List Byte} {L : ℕ}
    (h : hpkeContextExport suite ctx exporterContext L = some out) :
    out.length = L :=
  labeledExpand_length h

/-! ### 3. RFC 9458 Sections 4.3–4.4 Request and Response Encapsulation -/

/-- RFC 9458 Sections 4.1 (Figure 4) and 4.3 encapsulated OHTTP request record:
wire format is `header || enc || ciphertext`. -/
structure EncapsulatedRequest where
  /-- 7-byte header
  `I2OSP(key_id, 1) || I2OSP(kem_id, 2) || I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)`. -/
  header : List Byte
  /-- Ephemeral HPKE KEM encapsulated key `enc`. -/
  enc : List Byte
  /-- HPKE Base-mode AEAD ciphertext `ct`. -/
  ciphertext : List Byte
  deriving DecidableEq

/-- Wire concatenation `header || enc || ciphertext` of an `EncapsulatedRequest`. -/
@[expose] def EncapsulatedRequest.toBytes (r : EncapsulatedRequest) : List Byte :=
  r.header ++ r.enc ++ r.ciphertext

/-- Symmetric AEAD key and base nonce `(aead_key, aead_nonce)` derived for an OHTTP response
(RFC 9458, Section 4.4). -/
structure OHTTPResponseKeys where
  /-- Response AEAD key `aead_key` of length `Nk`. -/
  aeadKey : List Byte
  /-- Response AEAD nonce `aead_nonce` of length `Nn`. -/
  aeadNonce : List Byte
  deriving DecidableEq

/-- RFC 9458 Sections 4.2 (Figure 6) and 4.4 encapsulated OHTTP response record:
wire format is `response_nonce || ciphertext`. -/
structure EncapsulatedResponse where
  /-- Random gateway `response_nonce` of length `max(Nk, Nn)`. -/
  responseNonce : List Byte
  /-- Response AEAD ciphertext `ct`. -/
  ciphertext : List Byte
  deriving DecidableEq

/-- Wire concatenation `response_nonce || ciphertext` of an `EncapsulatedResponse`. -/
@[expose] def EncapsulatedResponse.toBytes (r : EncapsulatedResponse) : List Byte :=
  r.responseNonce ++ r.ciphertext

/-- RFC 9458 Sections 4.2 and 4.4 response secret and `response_nonce` byte length
`max(Nk, Nn)`. -/
@[expose] def responseSecretLen (suite : HPKESuiteParams) : ℕ :=
  max suite.nK suite.nN

/-- `responseSecretLen suite < 65536`, derived from `suite.nK_lt` and `suite.nN_lt`. -/
theorem responseSecretLen_lt (suite : HPKESuiteParams) :
    responseSecretLen suite < 65536 :=
  max_lt suite.nK_lt suite.nN_lt

scoped grind_pattern responseSecretLen_lt => responseSecretLen suite

/-- `responseSecretLen suite ≤ suite.kdf.maxExpandLen`, derived from `suite.nK_le` and
`suite.nN_le`. -/
theorem responseSecretLen_le (suite : HPKESuiteParams) :
    responseSecretLen suite ≤ suite.kdf.maxExpandLen :=
  max_le suite.nK_le suite.nN_le

/-- RFC 9458 Section 4.4 response HKDF salt `concat(enc, response_nonce)`. -/
@[expose] def responseSalt (enc responseNonce : List Byte) : List Byte :=
  enc ++ responseNonce

/-- **Request-response salt binding injectivity:** when two `response_nonce` values have equal
length (in particular, the RFC 9458 fixed length `max(Nk, Nn)`), equal salts
`enc₁ || rn₁ = enc₂ || rn₂` force both `enc₁ = enc₂` and `rn₁ = rn₂`. -/
theorem responseSalt_injective_of_length_eq {enc₁ enc₂ rn₁ rn₂ : List Byte}
    (hrn : rn₁.length = rn₂.length) (heq : responseSalt enc₁ rn₁ = responseSalt enc₂ rn₂) :
    enc₁ = enc₂ ∧ rn₁ = rn₂ := by
  have hlen : enc₁.length = enc₂.length := by
    have h := congrArg List.length heq
    simp only [responseSalt, List.length_append, hrn] at h
    omega
  exact List.append_inj heq hlen

/-- RFC 9458 Section 4.4 response key derivation parameterized by exporter label
(`ohttpResponseLabel` for standard OHTTP, `chunkedResponseLabel` for Chunked OHTTP per
`draft-ietf-ohai-chunked-ohttp-08` Section 6.2):
1. Checks `suite.supportsAead` (rejecting RFC 9458 Section 4.1 / RFC 9180 Section 7.3 Export-only
   `aead_id = 0xFFFF` and zero-key/zero-nonce suites) and `responseNonce.length = max(Nk, Nn)`.
2. Exports `secret = ctx.Export(exportLabel, max(Nk, Nn))`.
3. Computes `salt = enc || responseNonce` and `prk = KDF.Extract(salt, secret)`.
4. Expands `aead_key = KDF.Expand(prk, "key", Nk)` and
   `aead_nonce = KDF.Expand(prk, "nonce", Nn)`. -/
@[expose] def deriveResponseKeys (suite : HPKESuiteParams) (ctx : HPKEState)
    (enc responseNonce exportLabel : List Byte) : Option OHTTPResponseKeys :=
  if suite.supportsAead && (responseNonce.length == responseSecretLen suite) then do
    let secret ← hpkeContextExport suite ctx exportLabel (responseSecretLen suite)
    let prk := suite.kdf.extract (responseSalt enc responseNonce) secret
    let aeadKey ← suite.kdf.expand prk responseKeyLabel suite.nK
    let aeadNonce ← suite.kdf.expand prk responseNonceLabel suite.nN
    return ⟨aeadKey, aeadNonce⟩
  else
    none

/-- `deriveResponseKeys` rejects Export-only (`aead_id = 0xFFFF`) or zero-key/zero-nonce suites
(RFC 9458, Sections 4.1 and 4.4; RFC 9180, Section 7.3). -/
theorem deriveResponseKeys_eq_none_of_not_supportsAead
    (suite : HPKESuiteParams) (ctx : HPKEState) (enc responseNonce exportLabel : List Byte)
    (h : suite.supportsAead = false) :
    deriveResponseKeys suite ctx enc responseNonce exportLabel = none := by
  simp [deriveResponseKeys, h]

/-- `deriveResponseKeys` rejects any `response_nonce` whose length differs from `max(Nk, Nn)`. -/
@[simp, scoped grind =] theorem deriveResponseKeys_eq_none_of_length_ne
    (suite : HPKESuiteParams) (ctx : HPKEState) (enc responseNonce exportLabel : List Byte)
    (h : responseNonce.length ≠ responseSecretLen suite) :
    deriveResponseKeys suite ctx enc responseNonce exportLabel = none := by
  simp [deriveResponseKeys, beq_eq_false_iff_ne.mpr h]

/-- `deriveResponseKeys` succeeds if and only if `suite.supportsAead = true` and
`responseNonce.length = max(Nk, Nn)`. -/
@[simp, scoped grind =] theorem deriveResponseKeys_isSome_iff
    (suite : HPKESuiteParams) (ctx : HPKEState) (enc responseNonce exportLabel : List Byte) :
    (deriveResponseKeys suite ctx enc responseNonce exportLabel).isSome ↔
      suite.supportsAead = true ∧ responseNonce.length = responseSecretLen suite := by
  unfold deriveResponseKeys
  by_cases hsup : suite.supportsAead = true
  · by_cases hlen : responseNonce.length = responseSecretLen suite
    · simp only [hsup, hlen, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.bind_eq_bind,
        Option.pure_def]
      obtain ⟨sec, hsec⟩ := Option.isSome_iff_exists.mp
        ((hpkeContextExport_isSome_iff (suite := suite) (ctx := ctx)
          (exporterContext := exportLabel)).mpr
          ⟨responseSecretLen_lt suite, responseSecretLen_le suite⟩)
      let prk := suite.kdf.extract (responseSalt enc responseNonce) sec
      obtain ⟨ak, hak⟩ := Option.isSome_iff_exists.mp
        ((suite.kdf.expand_isSome_iff prk responseKeyLabel suite.nK).mpr suite.nK_le)
      obtain ⟨an, han⟩ := Option.isSome_iff_exists.mp
        ((suite.kdf.expand_isSome_iff prk responseNonceLabel suite.nN).mpr suite.nN_le)
      simp [hsec, prk, hak, han]
    · simp [hsup, beq_eq_false_iff_ne.mpr hlen, hlen]
  · simp [Bool.eq_false_iff.mpr hsup]

/-- Every successful `deriveResponseKeys` output has `aeadKey.length = Nk` and
`aeadNonce.length = Nn`. -/
theorem deriveResponseKeys_lengths {suite : HPKESuiteParams} {ctx : HPKEState}
    {enc responseNonce exportLabel : List Byte} {keys : OHTTPResponseKeys}
    (h : deriveResponseKeys suite ctx enc responseNonce exportLabel = some keys) :
    keys.aeadKey.length = suite.nK ∧ keys.aeadNonce.length = suite.nN := by
  simp only [deriveResponseKeys, Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, hak, _, han, rfl⟩ := h
    exact ⟨KDF.ByteKDF.length_of_expand_eq_some hak, KDF.ByteKDF.length_of_expand_eq_some han⟩
  · cases h

/-- RFC 9458 Sections 4.1 and 4.3 client request encapsulation:
verifies that `suite.supportsAead` (rejecting Export-only `aead_id = 0xFFFF` and zero-key/nonce
suites), `dhkem.kemId = suite.kemId`, and `hdr` matches `(suite.kemId, suite.kdfId, suite.aeadId)`,
constructs `hdr`, sets `info = "message/bhttp request\0" || hdr`, runs HPKE `SetupBaseS`
(RFC 9180, Section 5.1.1) and `ctx.Seal("", request)` (RFC 9180, Section 5.2), and returns the
`EncapsulatedRequest` together with the retained HPKE sender context for response decapsulation. -/
@[expose] def encapsulateRequest {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (hdr : OHTTPHeader)
    (pkR request : List Byte) (skE : (ZMod q)ˣ) :
    Option (EncapsulatedRequest × HPKEContext .sender) :=
  if suite.supportsAead && (dhkem.kemId == suite.kemId) && hdr.matchesSuite suite then do
    let hdrBytes := hdr.toBytes
    let (enc, ctx) ← setupBaseS dhkem suite pkR (ohttpRequestInfo hdrBytes) skE
    let (ct, ctx') ← ctx.seal suite [] request
    return (⟨hdrBytes, enc, ct⟩, ctx')
  else
    none

/-- RFC 9458 Sections 4.1 and 4.3 gateway request decapsulation:
verifies that `suite.supportsAead` (rejecting Export-only `aead_id = 0xFFFF` and zero-key/nonce
suites), `dhkem.kemId = suite.kemId`, `expectedHdr` matches `(suite.kemId, suite.kdfId,
suite.aeadId)`, and `req.header` matches `expectedHdr.toBytes`, sets
`info = "message/bhttp request\0" || req.header`, runs HPKE `SetupBaseR` (RFC 9180, Section 5.1.1)
and `ctx.Open("", ct)` (RFC 9180, Section 5.2), and returns the decrypted request together with the
retained HPKE receiver context. -/
@[expose] def decapsulateRequest {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams) (expectedHdr : OHTTPHeader)
    (skR : (ZMod q)ˣ) (req : EncapsulatedRequest) :
    Option (List Byte × HPKEContext .recipient) :=
  if suite.supportsAead && (dhkem.kemId == suite.kemId) && expectedHdr.matchesSuite suite &&
      (req.header == expectedHdr.toBytes) then do
    let ctx ← setupBaseR dhkem suite req.enc skR (ohttpRequestInfo req.header)
    ctx.open suite [] req.ciphertext
  else
    none

/-- `encapsulateRequest` rejects Export-only (`aead_id = 0xFFFF`) or zero-key/zero-nonce suites
(RFC 9458, Sections 4.1 and 4.3; RFC 9180, Section 7.3). -/
theorem encapsulateRequest_eq_none_of_not_supportsAead {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hdr : OHTTPHeader) (pkR request : List Byte) (skE : (ZMod q)ˣ)
    (h : suite.supportsAead = false) :
    encapsulateRequest dhkem suite hdr pkR request skE = none := by
  simp [encapsulateRequest, h]

/-- `encapsulateRequest` rejects any call where `dhkem.kemId ≠ suite.kemId` or `hdr` does not match
`(suite.kemId, suite.kdfId, suite.aeadId)` (RFC 9458, Section 4.3). -/
theorem encapsulateRequest_eq_none_of_mismatch {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hdr : OHTTPHeader) (pkR request : List Byte) (skE : (ZMod q)ˣ)
    (h : dhkem.kemId ≠ suite.kemId ∨ hdr.kemId ≠ suite.kemId ∨
      hdr.kdfId ≠ suite.kdfId ∨ hdr.aeadId ≠ suite.aeadId) :
    encapsulateRequest dhkem suite hdr pkR request skE = none := by
  rcases h with h | h | h | h <;>
    simp [encapsulateRequest, OHTTPHeader.matchesSuite, beq_eq_false_iff_ne.mpr h]

/-- Every successful `encapsulateRequest` enforces `dhkem.kemId = suite.kemId`,
`hdr.matchesSuite suite = true`, and `req.header = hdr.toBytes` (RFC 9458, Section 4.3). -/
theorem encapsulateRequest_consistent_of_eq_some {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {dhkem : DHKEMParams q G} {suite : HPKESuiteParams}
    {hdr : OHTTPHeader} {pkR request : List Byte} {skE : (ZMod q)ˣ}
    {req : EncapsulatedRequest} {ctx : HPKEContext .sender}
    (h : encapsulateRequest dhkem suite hdr pkR request skE = some (req, ctx)) :
    dhkem.kemId = suite.kemId ∧ hdr.matchesSuite suite = true ∧ req.header = hdr.toBytes := by
  unfold encapsulateRequest at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, rfl, _⟩ := h
    exact ⟨hcond.1.2, hcond.2, rfl⟩
  · cases h

/-- `decapsulateRequest` rejects Export-only (`aead_id = 0xFFFF`) or zero-key/zero-nonce suites
(RFC 9458, Sections 4.1 and 4.3; RFC 9180, Section 7.3). -/
theorem decapsulateRequest_eq_none_of_not_supportsAead {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (expectedHdr : OHTTPHeader) (skR : (ZMod q)ˣ) (req : EncapsulatedRequest)
    (h : suite.supportsAead = false) :
    decapsulateRequest dhkem suite expectedHdr skR req = none := by
  simp [decapsulateRequest, h]

/-- `decapsulateRequest` rejects any call where `dhkem.kemId ≠ suite.kemId` or `expectedHdr` does
not match `(suite.kemId, suite.kdfId, suite.aeadId)` (RFC 9458, Section 4.3). -/
theorem decapsulateRequest_eq_none_of_mismatch {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (expectedHdr : OHTTPHeader) (skR : (ZMod q)ˣ) (req : EncapsulatedRequest)
    (h : dhkem.kemId ≠ suite.kemId ∨ expectedHdr.kemId ≠ suite.kemId ∨
      expectedHdr.kdfId ≠ suite.kdfId ∨ expectedHdr.aeadId ≠ suite.aeadId) :
    decapsulateRequest dhkem suite expectedHdr skR req = none := by
  rcases h with h | h | h | h <;>
    simp [decapsulateRequest, OHTTPHeader.matchesSuite, beq_eq_false_iff_ne.mpr h]

/-- `decapsulateRequest` rejects any request whose wire header `req.header` differs from
`expectedHdr.toBytes` (RFC 9458, Section 4.3). -/
theorem decapsulateRequest_eq_none_of_header_ne {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (expectedHdr : OHTTPHeader) (skR : (ZMod q)ˣ) (req : EncapsulatedRequest)
    (h : req.header ≠ expectedHdr.toBytes) :
    decapsulateRequest dhkem suite expectedHdr skR req = none := by
  simp only [decapsulateRequest, beq_eq_false_iff_ne.mpr h, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte]

/-- Every successful `decapsulateRequest` enforces `dhkem.kemId = suite.kemId`,
`expectedHdr.matchesSuite suite = true`, and `req.header = expectedHdr.toBytes`
(RFC 9458, Section 4.3). -/
theorem decapsulateRequest_consistent_of_eq_some {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {dhkem : DHKEMParams q G} {suite : HPKESuiteParams}
    {expectedHdr : OHTTPHeader} {skR : (ZMod q)ˣ} {req : EncapsulatedRequest}
    {plain : List Byte} {ctx : HPKEContext .recipient}
    (h : decapsulateRequest dhkem suite expectedHdr skR req = some (plain, ctx)) :
    dhkem.kemId = suite.kemId ∧ expectedHdr.matchesSuite suite = true ∧
      req.header = expectedHdr.toBytes := by
  unfold decapsulateRequest at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨hcond.1.1.2, hcond.1.2, hcond.2⟩
  · cases h

/-- RFC 9458 Section 4.4 gateway response encapsulation:
derives `(aead_key, aead_nonce)` using `ohttpResponseLabel` and `enc || responseNonce`, and seals
`response` with empty AAD. -/
@[expose] def encapsulateResponse (suite : HPKESuiteParams) (ctx : HPKEContext .recipient)
    (enc responseNonce response : List Byte) : Option EncapsulatedResponse := do
  let keys ← deriveResponseKeys suite ctx.toHPKEState enc responseNonce ohttpResponseLabel
  let ct := suite.aead.encrypt keys.aeadKey response [] keys.aeadNonce
  return ⟨responseNonce, ct⟩

/-- RFC 9458 Section 4.4 client response decapsulation:
derives `(aead_key, aead_nonce)` using `ohttpResponseLabel` and `enc || resp.responseNonce`, and
opens `resp.ciphertext` with empty AAD. -/
@[expose] def decapsulateResponse (suite : HPKESuiteParams) (ctx : HPKEContext .sender)
    (enc : List Byte) (resp : EncapsulatedResponse) : Option (List Byte) := do
  let keys ← deriveResponseKeys suite ctx.toHPKEState enc resp.responseNonce ohttpResponseLabel
  suite.aead.decrypt keys.aeadKey resp.ciphertext [] keys.aeadNonce

/-- `encapsulateResponse` rejects Export-only (`aead_id = 0xFFFF`) or zero-key/zero-nonce suites
(RFC 9458, Sections 4.1 and 4.4; RFC 9180, Section 7.3). -/
theorem encapsulateResponse_eq_none_of_not_supportsAead (suite : HPKESuiteParams)
    (ctx : HPKEContext .recipient) (enc responseNonce response : List Byte)
    (h : suite.supportsAead = false) :
    encapsulateResponse suite ctx enc responseNonce response = none := by
  simp [encapsulateResponse, deriveResponseKeys_eq_none_of_not_supportsAead, h]

/-- `decapsulateResponse` rejects Export-only (`aead_id = 0xFFFF`) or zero-key/zero-nonce suites
(RFC 9458, Sections 4.1 and 4.4; RFC 9180, Section 7.3). -/
theorem decapsulateResponse_eq_none_of_not_supportsAead (suite : HPKESuiteParams)
    (ctx : HPKEContext .sender) (enc : List Byte) (resp : EncapsulatedResponse)
    (h : suite.supportsAead = false) :
    decapsulateResponse suite ctx enc resp = none := by
  simp [decapsulateResponse, deriveResponseKeys_eq_none_of_not_supportsAead, h]

/-! ### 4. Honest-run functional correctness (RFC 9458) -/

/-- **RFC 9458 request round-trip correctness (Section 4.3):**
whenever `dhkem.g ≠ 0`, `suite.aead.Correct`, `suite.supportsAead = true`,
`dhkem.kemId = suite.kemId`, and `hdr.matchesSuite suite = true`, `encapsulateRequest` succeeds
and `decapsulateRequest` recovers the exact plaintext. The sender and recipient contexts have
identical state, including `exporterSecret`. -/
theorem ohttp_decapsulateRequest_encapsulateRequest {q : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hAead : suite.aead.Correct) (hSupports : suite.supportsAead = true)
    (hdr : OHTTPHeader) (hKem : dhkem.kemId = suite.kemId)
    (hHdr : hdr.matchesSuite suite = true)
    (skR skE : (ZMod q)ˣ) (request : List Byte) :
    ∃ req ctx,
      encapsulateRequest dhkem suite hdr (dhkem.pkOfSk skR) request skE = some (req, ⟨ctx⟩) ∧
        decapsulateRequest dhkem suite hdr skR req = some (request, ⟨ctx⟩) := by
  have hnN : 0 < suite.nN := (suite.supportsAead_eq_true_iff.mp hSupports).2.2
  obtain ⟨out, henc, hdec⟩ := dhkem_decap_encap dhkem hg skR skE
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp
    (show (keySchedule suite .modeBase out.sharedSecret (ohttpRequestInfo hdr.toBytes) [] []).isSome
      by simp [keySchedule, verifyPSKInputs])
  have hseq : 0 < 2 ^ (8 * suite.nN) - 1 := by
    have hpow : 2 ≤ 2 ^ (8 * suite.nN) :=
      (show 2 = 2 ^ 1 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  obtain ⟨hkey, hnonce, _⟩ := keySchedule_lengths hks
  obtain ⟨ct, hseal, hopen⟩ := hpkeContext_open_seal suite hAead hSupports
    (HPKEState.ofKeySchedule ks) [] request hkey hnonce hseq
  refine ⟨⟨hdr.toBytes, out.enc, ct⟩, ⟨ks, 1⟩, ?_, ?_⟩
  · simp only [encapsulateRequest, hSupports, hKem, hHdr, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, setupBaseS, Option.bind_eq_bind, Option.pure_def, henc, hks, hseal,
      Option.bind_some]
    rfl
  · simp only [decapsulateRequest, hSupports, hKem, hHdr, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, setupBaseR, Option.bind_eq_bind, Option.pure_def, hdec, hks, hopen,
      Option.bind_some]
    rfl

/-- **RFC 9458 response round-trip correctness (Section 4.4):**
whenever `suite.aead.Correct`, `suite.supportsAead = true`, and
`responseNonce.length = max(Nk, Nn)`, `encapsulateResponse` succeeds with `some resp` and
`decapsulateResponse` recovers `some response`. -/
theorem ohttp_decapsulateResponse_encapsulateResponse (suite : HPKESuiteParams)
    (hAead : suite.aead.Correct) (hSupports : suite.supportsAead = true)
    (ctx : HPKEState) (enc responseNonce response : List Byte)
    (hrn : responseNonce.length = responseSecretLen suite) :
    ∃ resp,
      encapsulateResponse suite ⟨ctx⟩ enc responseNonce response = some resp ∧
        decapsulateResponse suite ⟨ctx⟩ enc resp = some response := by
  obtain ⟨keys, hkeys⟩ := Option.isSome_iff_exists.mp
    ((deriveResponseKeys_isSome_iff suite ctx enc responseNonce ohttpResponseLabel).mpr
      ⟨hSupports, hrn⟩)
  refine ⟨⟨responseNonce, suite.aead.encrypt keys.aeadKey response [] keys.aeadNonce⟩, ?_, ?_⟩
  · simp only [encapsulateResponse, Option.bind_eq_bind, Option.pure_def, hkeys, Option.bind_some]
  · simp only [decapsulateResponse, Option.bind_eq_bind, hkeys, Option.bind_some,
      hAead keys.aeadKey response [] keys.aeadNonce]

/-- **End-to-end RFC 9458 Client–Gateway round-trip correctness (Sections 4.3–4.4):**
encapsulating a request, decapsulating it at the gateway, encapsulating a response with the
gateway's recipient context, and decapsulating with the client's sender context recovers
both `request` and `response` verbatim. -/
theorem ohttp_roundTrip {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (suite : HPKESuiteParams)
    (hg : dhkem.g ≠ 0) (hAead : suite.aead.Correct) (hSupports : suite.supportsAead = true)
    (hdr : OHTTPHeader) (hKem : dhkem.kemId = suite.kemId)
    (hHdr : hdr.matchesSuite suite = true)
    (skR skE : (ZMod q)ˣ) (request responseNonce response : List Byte)
    (hrn : responseNonce.length = responseSecretLen suite) :
    ∃ req ctx resp,
      encapsulateRequest dhkem suite hdr (dhkem.pkOfSk skR) request skE = some (req, ⟨ctx⟩) ∧
        decapsulateRequest dhkem suite hdr skR req = some (request, ⟨ctx⟩) ∧
        encapsulateResponse suite ⟨ctx⟩ req.enc responseNonce response = some resp ∧
        decapsulateResponse suite ⟨ctx⟩ req.enc resp = some response := by
  obtain ⟨req, ctx, hEncReq, hDecReq⟩ :=
    ohttp_decapsulateRequest_encapsulateRequest dhkem suite hg hAead hSupports hdr hKem hHdr skR
      skE request
  obtain ⟨resp, hEncResp, hDecResp⟩ :=
    ohttp_decapsulateResponse_encapsulateResponse suite hAead hSupports ctx req.enc responseNonce
      response hrn
  exact ⟨req, ctx, resp, hEncReq, hDecReq, hEncResp, hDecResp⟩

/-- Kernel-checked RFC 9458 Section 4.3 wire-header regression test: `decapsulateRequest` accepts a
request carrying `expectedHdr.toBytes` and rejects requests carrying a mismatched `key_id`, a
mismatched ciphersuite wire header, or a truncated header even when `expectedHdr.matchesSuite suite`
holds and `setupBaseR` would otherwise succeed on `ohttpRequestInfo req.header`. -/
private example :
    let kdf : KDF.ByteKDF :=
      { digestLen := 1
        extract salt ikm := [(salt ++ ikm).foldl xorByte 0x5a]
        expand prk info L :=
          if L ≤ 255 then some (List.replicate L ((prk ++ info).foldl xorByte 0xa5)) else none
        extract_length _ _ := rfl
        expand_length _ _ L := by split_ifs <;> simp }
    let aead : NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
      { encrypt k m ad n :=
          let tag := (k ++ ad ++ n ++ m).foldl xorByte 0x3c
          tag :: m
        decrypt k c ad n :=
          match c with
          | [] => none
          | tag :: m =>
            if tag == (k ++ ad ++ n ++ m).foldl xorByte 0x3c then some m else none }
    let suite : HPKESuiteParams :=
      { kemId := 0x0020, kemId_lt := by decide
        kdfId := 0x0001, kdfId_lt := by decide
        aeadId := 0x0001, aeadId_lt := by decide
        kdf := kdf, nH_lt := by decide, nH_le := by decide
        aead := aead
        nK := 1, nK_lt := by decide, nK_le := by decide
        nN := 1, nN_lt := by decide, nN_le := by decide }
    let dhkem : DHKEMParams 3 (ZMod 3) :=
      { kemId := 0x0020, kemId_lt := by decide
        kdf := kdf, nSecret := 1, nSecret_lt := by decide, nSecret_le := by decide
        g := 1
        encode x := [⟨x.val, by have := x.val_lt; omega⟩]
        decode
          | [b] => if b.val < 3 then some (b.val : ZMod 3) else none
          | _ => none
        decode_encode x := by
          have hx : x.val < 3 := x.val_lt
          simp [hx]
        encode_of_decode bs x h := by
          match bs with
          | [b] =>
            simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
            obtain ⟨hb, rfl⟩ := h
            simp [ZMod.val_natCast_of_lt hb]
          | [] | _ :: _ :: _ => cases h
        encodeShared x := [⟨x.val, by have := x.val_lt; omega⟩] }
    let expectedHdr : OHTTPHeader := OHTTPHeader.ofSuite 1 (by decide) suite
    let otherKeyHdr : OHTTPHeader := OHTTPHeader.ofSuite 2 (by decide) suite
    let otherSuiteHdr : OHTTPHeader := { expectedHdr with aeadId := 0x0002, aeadId_lt := by decide }
    let skR : (ZMod 3)ˣ := 1
    let skE : (ZMod 3)ˣ := 1
    let msg : List Byte := [0x42, 0x43]
    let sealUnder (hdrBytes : List Byte) : Option EncapsulatedRequest := do
      let (enc, ctx) ← setupBaseS dhkem suite (dhkem.pkOfSk skR) (ohttpRequestInfo hdrBytes) skE
      let (ct, _) ← ctx.seal suite [] msg
      return ⟨hdrBytes, enc, ct⟩
    (do
      let (req, _) ← encapsulateRequest dhkem suite expectedHdr (dhkem.pkOfSk skR) msg skE
      let (dec, _) ← decapsulateRequest dhkem suite expectedHdr skR req
      return (dec == msg)) = some true ∧
    (do
      let (req, _) ← encapsulateRequest dhkem suite otherKeyHdr (dhkem.pkOfSk skR) msg skE
      return (decapsulateRequest dhkem suite expectedHdr skR req).isNone) = some true ∧
    (do
      let req ← sealUnder otherSuiteHdr.toBytes
      return (decapsulateRequest dhkem suite expectedHdr skR req).isNone) = some true ∧
    (do
      let req ← sealUnder [0x01]
      return (decapsulateRequest dhkem suite expectedHdr skR req).isNone) = some true := by
  decide

end Cslib.Crypto.Protocols.OHTTP
