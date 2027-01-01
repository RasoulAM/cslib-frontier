/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OHTTP.Spec
public import CslibFrontier.Crypto.Protocols.OHTTP.Chunked
public import CslibFrontier.Crypto.Protocols.OHTTP.RelaySecurity
public import CslibFrontier.Crypto.Protocols.OHTTP.RelayCoupled
public import CslibFrontier.Crypto.Protocols.OHTTP.BindingCore
public import CslibFrontier.Crypto.Protocols.OHTTP.Binding
public import CslibFrontier.Crypto.Protocols.OHTTP.ChunkedCPA
public import CslibFrontier.Crypto.Protocols.OHTTP.ChunkedSecurity

/-!
# Oblivious HTTP (RFC 9458) and Chunked OHTTP

Umbrella module re-exporting the specification, streaming chunk framing, security reductions, and
defensive missing-check counterexamples for **Oblivious HTTP** (M. Thomson and C. A. Wood, IETF
RFC 9458, January 2024; locator not verified) and **Chunked Oblivious HTTP Messages**
(T. Pauly and M. Thomson, `draft-ietf-ohai-chunked-ohttp-08`, Section 6).

The client keeps the HPKE sender context and the gateway keeps the recipient context. Both export
the response secret from their synchronized state.

* `CslibFrontier.Crypto.Protocols.OHTTP.Spec`: RFC 9458 7-byte header serialization and
  prefix-free injectivity, domain-separated request/response labels, RFC 9180 `Context.Export` and
  RFC 5869 `HKDF-SHA256`/`HKDF-SHA512` adapters, response key/nonce derivation from
  `salt = enc || response_nonce`, and end-to-end honest-run round-trip theorems.
* `CslibFrontier.Crypto.Protocols.OHTTP.Chunked` instantiates `AEAD.ChunkConfig` with
  counter-XOR nonces, finality AAD and the nonempty plaintext check on non-final chunks.
  It checks suite/KEM/header consistency, proves correspondence with sequential `HPKEContext.seal`
  calls, and gives concrete single-stream INT-CTXT / IND-CPA reductions and a byte-level
  truncation counterexample for a variant that omits the `"final"` AAD.
* `CslibFrontier.Crypto.Protocols.OHTTP.RelaySecurity`: modular single-response Relay-Obliviousness
  from HPKE Base IND-CCA2 + response AEAD CPA, active-response raw-salt (`enc ++ rn`) coupled and
  two-client Relay Unlinkability games (with uniform `n`-indexed strict oracle-PPT certificates),
  adaptive malicious-Target word-level and `Spec.encapsulateRequest` byte-level Target Anonymity
  (explicitly separating RFC 9458 key-configuration consistency from beyond-RFC-9458
  relay shuffling), and exact advantage-1 counterexamples for leaked `clientId`, inconsistent
  keys `pk₀ ≠ pk₁`, and mismatched `keyId` headers.
* `CslibFrontier.Crypto.Protocols.OHTTP.RelayCoupled`: seven-hop concrete coupled RFC 9458
  active-response Relay-Obliviousness reduction composing KEM IND-CCA, Phase-1 encapsulation
  guessing, combined HPKE+Exporter KDF PRF, domain-restricted response HKDF PRF
  (`ohttpRespKdfPrfExperiment` on fixed-length raw salts `enc ++ rn`), Phase-2 `sampleRN`
  collision-avoidance, request AEAD IND-CCA, and response AEAD IND-CCA with uniform `n`-indexed
  strict-PPT / oracle-PPT certificates.
* `CslibFrontier.Crypto.Protocols.OHTTP.BindingCore`: shared Request-Response Binding records,
  intermediate five-hop concrete selective, shared-exporter-secret binding step over raw
  fixed-length salts `enc ++ rn` and `ohttpRespKdfPrfExperiment` (no `ctReq`, no
  `OpenBase`/`E.decaps` oracle, CPA-KEM) with uniform `n`-indexed strict-PPT / oracle-PPT
  certificates, and byte-to-bit `OHTTP.Spec` response key/encapsulation/decapsulation bridge.
* `CslibFrontier.Crypto.Protocols.OHTTP.Binding`: `sampleEnc`-parameterized intermediate
  asymptotic response-layer binding step from `PseudorandomFunctionOn` +
  `NonceCipher.CiphertextIntegrity` and fixed-length `E.decaps`-backed missing-`enc`-in-salt
  splicing counterexample under a non-binding (colliding) KEM.
* `CslibFrontier.Crypto.Protocols.OHTTP.ChunkedCPA`: word-level counter-XOR nonce & finality-AAD
  framing bridged to byte-level `chunkNonceTotal`, plus asymptotic single-stream AEAD-layer
  (OAE2-style, secret uniform `baseNonce`, LR-IND-CPA, no caller AD) confidentiality from
  `NonceCipher.INDCPAAD`.
* `CslibFrontier.Crypto.Protocols.OHTTP.ChunkedSecurity`: word-level asymptotic single-stream
  AEAD-layer (OAE2-style, single-shot finalized-stream INT-CTXT, no interactive online Dec oracle)
  ciphertext integrity and prefix/final-chunk truncation immunity from `NonceCipher.AEAD`, and
  word-level PPT truncation counterexample when `"final"` AAD is omitted.
-/
