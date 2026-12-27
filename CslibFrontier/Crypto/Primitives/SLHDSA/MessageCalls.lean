/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import CslibFrontier.Crypto.Primitives.Hash.MGF1
public import CslibFrontier.Crypto.Primitives.SLHDSA.HashCalls
import Mathlib.Data.List.OfFn

/-!
# SLH-DSA message hash and pseudorandom function calls

This module implements the two FIPS 205 hash calls that process an arbitrary-length message:
`PRF_msg` and `H_msg`. The inputs retain the exact `n`-byte seed, root, randomizer, and optional
randomness boundaries. The output of `H_msg` uses the six Table 2 digest lengths derived in
`ParameterShape.digestBytes`.

The SHAKE parameter sets use the specified direct SHAKE256 packages. The SHA2 category 1 sets
use HMAC-SHA-256 and SHA-256 followed by MGF1-SHA-256; categories 3 and 5 use the corresponding
SHA-512 functions. `prfMessage` and `hMessage` are total functions. FIPS 180-4 defines SHA-2 only
below a message-length limit, and the docstring of each call states the resulting bound on `M`.
These two calls do not choose the optional randomness and cannot abort.

Beyond the executable definitions and byte-package length equations, this module proves the
branchwise specification equations for `prfMessage` and `hMessage` and prefix consistency across
the `.small` and `.fast` digest lengths (`hMessage_small_eq_take_fast`). It
supplies no counts of hash, compression or permutation calls and no machine, program-size, gate,
qubit or query costs (#4987). It does not prove PRF or ITSR security, correctness of digest
slicing, signing or verification, constant-time behavior, FIPS validation, or an EUF-CMA/QROM
reduction. The test module `CslibFrontierTests.Crypto.SLHDSAMessageCalls` evaluates both calls
against values computed outside Lean.

## Main definitions

* `Cslib.Crypto.SLHDSA.prfMessageText`, `shakePRFMessageInput`, `hMessageDigestInput`,
  `hMessageMGFSeed`: exact byte packages for `PRF_msg` and `H_msg`.
* `Cslib.Crypto.SLHDSA.prfMessage`, `hMessage`: the exact FIPS 205 calls.

## Main results

* `Cslib.Crypto.SLHDSA.prfMessage_shake`, `prfMessage_sha2_bytes16`, `prfMessage_sha2_bytes24`,
  `prfMessage_sha2_bytes32`: public specification equations for `PRF_msg`.
* `Cslib.Crypto.SLHDSA.hMessage_shake`, `hMessage_sha2_bytes16`, `hMessage_sha2_bytes24`,
  `hMessage_sha2_bytes32`: public specification equations for `H_msg`.
* `Cslib.Crypto.SLHDSA.hMessage_small_eq_take_fast`: prefix consistency between `.small` and
  `.fast` message digests.

## References

* [NIST, *Stateless Hash-Based Digital Signature Standard*, Section 4.1, Section 9,
  Table 2, Algorithm 19, and Sections 11.1--11.2.2][NISTFIPS205]
* [A. Hülsing and M. Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  Theorem 3 and Equations (5)--(6)][HulsingKudinov2022], cited for the security properties the
  SPHINCS+ proof requires of these two calls; no declaration here states or proves them.
-/

public section

namespace Cslib.Crypto.SLHDSA

open Cslib.Crypto

/-- One standardized `m`-byte message digest. -/
abbrev MessageDigestBytes (p : SecurityBytes) (shape : ParameterShape) :=
  FixedBytes (ParameterShape.digestBytes p shape)

/-- The HMAC text `opt_rand || M` used by the SHA2 `PRF_msg` calls. -/
@[expose] def prfMessageText {p : SecurityBytes} (optionalRandomness : NBytes p)
    (message : List Byte) : List Byte :=
  optionalRandomness.toList ++ message

/-- The SHAKE input `SK.prf || opt_rand || M` used by `PRF_msg`. -/
@[expose] def shakePRFMessageInput {p : SecurityBytes} (secretPRF optionalRandomness : NBytes p)
    (message : List Byte) : List Byte :=
  secretPRF.toList ++ prfMessageText optionalRandomness message

/-- The common `H_msg` digest input `R || PK.seed || PK.root || M`. -/
@[expose] def hMessageDigestInput {p : SecurityBytes} (randomizer publicSeed publicRoot : NBytes p)
    (message : List Byte) : List Byte :=
  randomizer.toList ++ publicSeed.toList ++ publicRoot.toList ++ message

/-- The SHA2 MGF1 seed `R || PK.seed || D`, where `D` is the inner SHA-2 digest. -/
@[expose] def hMessageMGFSeed {p : SecurityBytes} {digestBytes : ℕ}
    (randomizer publicSeed : NBytes p) (digest : FixedBytes digestBytes) : List Byte :=
  randomizer.toList ++ publicSeed.toList ++ digest.toList

/-- The `PRF_msg` HMAC text has `n + |M|` bytes. -/
@[simp, scoped grind =] theorem length_prfMessageText {p : SecurityBytes}
    (optionalRandomness : NBytes p) (message : List Byte) :
    (prfMessageText optionalRandomness message).length = p.count + message.length := by
  simp [prfMessageText]

/-- The SHAKE `PRF_msg` input has `2 * n + |M|` bytes. -/
@[simp, scoped grind =] theorem length_shakePRFMessageInput {p : SecurityBytes}
    (secretPRF optionalRandomness : NBytes p) (message : List Byte) :
    (shakePRFMessageInput secretPRF optionalRandomness message).length =
      2 * p.count + message.length := by
  simp only [shakePRFMessageInput, List.length_append, FixedBytes.length_toList,
    length_prfMessageText]
  omega

/-- The `H_msg` digest input has `3 * n + |M|` bytes. -/
@[simp, scoped grind =] theorem length_hMessageDigestInput {p : SecurityBytes}
    (randomizer publicSeed publicRoot : NBytes p) (message : List Byte) :
    (hMessageDigestInput randomizer publicSeed publicRoot message).length =
      3 * p.count + message.length := by
  simp only [hMessageDigestInput, List.length_append, FixedBytes.length_toList]
  omega

/-- The SHA2 `H_msg` MGF1 seed has `2 * n + digestBytes` bytes. -/
@[simp, scoped grind =] theorem length_hMessageMGFSeed {p : SecurityBytes} {digestBytes : ℕ}
    (randomizer publicSeed : NBytes p) (digest : FixedBytes digestBytes) :
    (hMessageMGFSeed randomizer publicSeed digest).length = 2 * p.count + digestBytes := by
  simp only [hMessageMGFSeed, List.length_append, FixedBytes.length_toList]
  omega

private theorem ofListExact_take_eq_finTake {m k : ℕ} {x : FixedBytes m} {xs : List Byte}
    (hxs : xs = x.toList) (hk : k ≤ m) (hlen : (xs.take k).length = k) :
    FixedBytes.ofListExact (xs.take k) hlen = Fin.take k hk x := by
  apply List.ofFn_injective
  change (FixedBytes.ofListExact (xs.take k) hlen).toList = FixedBytes.toList (Fin.take k hk x)
  rw [FixedBytes.toList_ofListExact, hxs]
  refine List.ext_getElem (by simp [hk]) fun i hi _ => ?_
  simp [FixedBytes.toList, Fin.take_apply]

/-- FIPS 205 `PRF_msg(SK.prf, opt_rand, M)` from Sections 11.1--11.2.2.

The SHAKE branch is the FIPS 205 value for every message. In the SHA2 branch the inner HMAC hash
reads one padded key block followed by `opt_rand ‖ M`, and FIPS 180-4 defines SHA-256 only below
`2 ^ 61` input bytes and SHA-512 only below `2 ^ 125`. The SHA2 branch is therefore the FIPS 205
value when `64 + n + |M| < 2 ^ 61` at `n = 16` and when `128 + n + |M| < 2 ^ 125` at
`n = 24, 32`. For a longer message the standards define no value, and this function returns what
the total evaluators `HMAC.hmacSHA256` and `HMAC.hmacSHA512` return. -/
def prfMessage (family : HashFamily) {p : SecurityBytes}
    (secretPRF optionalRandomness : NBytes p) (message : List Byte) : NBytes p :=
  match family with
  | .shake =>
      FixedBytes.ofListExact
        (Keccak.shake256 (shakePRFMessageInput secretPRF optionalRandomness message) p.count)
        (Keccak.length_shake256 _ _)
  | .sha2 =>
      match p with
      | .bytes16 =>
          FixedBytes.ofListExact
            ((HMAC.hmacSHA256Bytes secretPRF.toList
              (prfMessageText optionalRandomness message)).take 16)
            (by simp [SecurityBytes.count])
      | .bytes24 =>
          FixedBytes.ofListExact
            ((HMAC.hmacSHA512Bytes secretPRF.toList
              (prfMessageText optionalRandomness message)).take 24)
            (by simp [SecurityBytes.count])
      | .bytes32 =>
          FixedBytes.ofListExact
            ((HMAC.hmacSHA512Bytes secretPRF.toList
              (prfMessageText optionalRandomness message)).take 32)
            (by simp [SecurityBytes.count])

/-- The SHAKE branch of `PRF_msg` applies SHAKE256 to `SK.prf || opt_rand || M` for `n` bytes. -/
theorem prfMessage_shake {p : SecurityBytes}
    (secretPRF optionalRandomness : NBytes p) (message : List Byte) :
    prfMessage .shake secretPRF optionalRandomness message =
      FixedBytes.ofListExact
        (Keccak.shake256 (shakePRFMessageInput secretPRF optionalRandomness message) p.count)
        (Keccak.length_shake256 _ _) := by
  rfl

/-- The category 1 (`n = 16`) SHA2 branch of `PRF_msg` truncates HMAC-SHA-256 to 16 bytes. -/
theorem prfMessage_sha2_bytes16 (secretPRF optionalRandomness : NBytes .bytes16)
    (message : List Byte) :
    prfMessage .sha2 secretPRF optionalRandomness message =
      Fin.take 16 (by decide)
        (HMAC.hmacSHA256 secretPRF.toList (prfMessageText optionalRandomness message)) :=
  ofListExact_take_eq_finTake (HMAC.hmacSHA256Bytes_eq_toList _ _) (by decide) _

/-- The category 3 (`n = 24`) SHA2 branch of `PRF_msg` truncates HMAC-SHA-512 to 24 bytes. -/
theorem prfMessage_sha2_bytes24 (secretPRF optionalRandomness : NBytes .bytes24)
    (message : List Byte) :
    prfMessage .sha2 secretPRF optionalRandomness message =
      Fin.take 24 (by decide)
        (HMAC.hmacSHA512 secretPRF.toList (prfMessageText optionalRandomness message)) :=
  ofListExact_take_eq_finTake (HMAC.hmacSHA512Bytes_eq_toList _ _) (by decide) _

/-- The category 5 (`n = 32`) SHA2 branch of `PRF_msg` truncates HMAC-SHA-512 to 32 bytes. -/
theorem prfMessage_sha2_bytes32 (secretPRF optionalRandomness : NBytes .bytes32)
    (message : List Byte) :
    prfMessage .sha2 secretPRF optionalRandomness message =
      Fin.take 32 (by decide)
        (HMAC.hmacSHA512 secretPRF.toList (prfMessageText optionalRandomness message)) :=
  ofListExact_take_eq_finTake (HMAC.hmacSHA512Bytes_eq_toList _ _) (by decide) _

/-- FIPS 205 `H_msg(R, PK.seed, PK.root, M)` from Sections 11.1--11.2.2.

The SHAKE branch is the FIPS 205 value for every message. In the SHA2 branch the inner digest
hashes `R ‖ PK.seed ‖ PK.root ‖ M`, and FIPS 180-4 defines SHA-256 only below `2 ^ 61` input bytes
and SHA-512 only below `2 ^ 125`. The SHA2 branch is therefore the FIPS 205 value when
`3 * n + |M| < 2 ^ 61` at `n = 16` and when `3 * n + |M| < 2 ^ 125` at `n = 24, 32`. For a longer
message the standards define no value, and this function returns what the total evaluators
`SHA2.sha256` and `SHA2.sha512` return. The MGF1 step adds no condition: its seed has the fixed
length `2 * n + 32` or `2 * n + 64` and its output has at most 49 bytes. -/
def hMessage (family : HashFamily) {p : SecurityBytes} (shape : ParameterShape)
    (randomizer publicSeed publicRoot : NBytes p) (message : List Byte) :
    MessageDigestBytes p shape :=
  match family with
  | .shake =>
      FixedBytes.ofListExact
        (Keccak.shake256 (hMessageDigestInput randomizer publicSeed publicRoot message)
          (ParameterShape.digestBytes p shape))
        (Keccak.length_shake256 _ _)
  | .sha2 =>
      match p with
      | .bytes16 =>
          let digestInput := hMessageDigestInput randomizer publicSeed publicRoot message
          let seed := randomizer.toList ++ publicSeed.toList ++ SHA2.sha256Bytes digestInput
          MGF1.mgf1SHA256 seed (ParameterShape.digestBytes .bytes16 shape)
      | .bytes24 | .bytes32 =>
          let digestInput := hMessageDigestInput randomizer publicSeed publicRoot message
          let seed := randomizer.toList ++ publicSeed.toList ++ SHA2.sha512Bytes digestInput
          MGF1.mgf1SHA512 seed (ParameterShape.digestBytes _ shape)

/-- The SHAKE branch of `H_msg` applies SHAKE256 to `R || PK.seed || PK.root || M` for `m`
bytes. -/
theorem hMessage_shake {p : SecurityBytes} (shape : ParameterShape)
    (randomizer publicSeed publicRoot : NBytes p) (message : List Byte) :
    hMessage .shake shape randomizer publicSeed publicRoot message =
      FixedBytes.ofListExact
        (Keccak.shake256 (hMessageDigestInput randomizer publicSeed publicRoot message)
          (ParameterShape.digestBytes p shape))
        (Keccak.length_shake256 _ _) := by
  rfl

/-- The category 1 (`n = 16`) SHA2 branch of `H_msg` applies MGF1-SHA-256 to
`R || PK.seed || SHA-256(R || PK.seed || PK.root || M)`. -/
theorem hMessage_sha2_bytes16 (shape : ParameterShape)
    (randomizer publicSeed publicRoot : NBytes .bytes16) (message : List Byte) :
    hMessage .sha2 shape randomizer publicSeed publicRoot message =
      MGF1.mgf1SHA256
        (hMessageMGFSeed randomizer publicSeed
          (SHA2.sha256 (hMessageDigestInput randomizer publicSeed publicRoot message)))
        (ParameterShape.digestBytes .bytes16 shape) := by
  simp only [hMessage, hMessageMGFSeed, SHA2.sha256Bytes_eq_toList]

/-- The category 3 (`n = 24`) SHA2 branch of `H_msg` applies MGF1-SHA-512 to
`R || PK.seed || SHA-512(R || PK.seed || PK.root || M)`. -/
theorem hMessage_sha2_bytes24 (shape : ParameterShape)
    (randomizer publicSeed publicRoot : NBytes .bytes24) (message : List Byte) :
    hMessage .sha2 shape randomizer publicSeed publicRoot message =
      MGF1.mgf1SHA512
        (hMessageMGFSeed randomizer publicSeed
          (SHA2.sha512 (hMessageDigestInput randomizer publicSeed publicRoot message)))
        (ParameterShape.digestBytes .bytes24 shape) := by
  simp only [hMessage, hMessageMGFSeed, SHA2.sha512Bytes_eq_toList]

/-- The category 5 (`n = 32`) SHA2 branch of `H_msg` applies MGF1-SHA-512 to
`R || PK.seed || SHA-512(R || PK.seed || PK.root || M)`. -/
theorem hMessage_sha2_bytes32 (shape : ParameterShape)
    (randomizer publicSeed publicRoot : NBytes .bytes32) (message : List Byte) :
    hMessage .sha2 shape randomizer publicSeed publicRoot message =
      MGF1.mgf1SHA512
        (hMessageMGFSeed randomizer publicSeed
          (SHA2.sha512 (hMessageDigestInput randomizer publicSeed publicRoot message)))
        (ParameterShape.digestBytes .bytes32 shape) := by
  simp only [hMessage, hMessageMGFSeed, SHA2.sha512Bytes_eq_toList]

/-- Across every FIPS 205 hash family and security level, the shorter `.small` message digest is
the exact leading prefix of the longer `.fast` message digest on the same inputs. -/
theorem hMessage_small_eq_take_fast (family : HashFamily) {p : SecurityBytes}
    (randomizer publicSeed publicRoot : NBytes p) (message : List Byte) :
    hMessage family .small randomizer publicSeed publicRoot message =
      Fin.take (ParameterShape.digestBytes p .small) (ParameterShape.digestBytes_small_le_fast p)
        (hMessage family .fast randomizer publicSeed publicRoot message) := by
  cases family with
  | shake =>
      rw [hMessage_shake, hMessage_shake]
      have htake := Keccak.take_shake256
        (hMessageDigestInput randomizer publicSeed publicRoot message)
        (ParameterShape.digestBytes_small_le_fast p)
      have hle := ParameterShape.digestBytes_small_le_fast p
      symm
      refine Eq.trans (ofListExact_take_eq_finTake (FixedBytes.toList_ofListExact _ _).symm hle
        (by rw [List.length_take, Keccak.length_shake256, Nat.min_eq_left hle])).symm ?_
      apply List.ofFn_injective
      change (FixedBytes.ofListExact _ _).toList = (FixedBytes.ofListExact _ _).toList
      rw [FixedBytes.toList_ofListExact, FixedBytes.toList_ofListExact, htake]
  | sha2 =>
      cases p with
      | bytes16 =>
          rw [hMessage_sha2_bytes16, hMessage_sha2_bytes16]
          exact (MGF1.mgf1SHA256_prefix _ (ParameterShape.digestBytes_small_le_fast .bytes16)).symm
      | bytes24 =>
          rw [hMessage_sha2_bytes24, hMessage_sha2_bytes24]
          exact (MGF1.mgf1SHA512_prefix _ (ParameterShape.digestBytes_small_le_fast .bytes24)).symm
      | bytes32 =>
          rw [hMessage_sha2_bytes32, hMessage_sha2_bytes32]
          exact (MGF1.mgf1SHA512_prefix _ (ParameterShape.digestBytes_small_le_fast .bytes32)).symm

private theorem ofListExact_eq_vectorGet {n : ℕ} (xs : List Byte) (hx : xs.length = n) :
    FixedBytes.ofListExact xs hx =
      fun i : Fin n => (⟨xs.toArray, by simpa using hx⟩ : Vector Byte n)[i.val] := by
  apply List.ofFn_injective
  change (FixedBytes.ofListExact xs hx).toList = _
  rw [FixedBytes.toList_ofListExact]
  refine List.ext_getElem (by simp [hx]) fun i hi _ => ?_
  simp

/-- Materialized `Vector` evaluator for `prfMessage`, executing SHAKE256 or HMAC-SHA-2 once. -/
@[noinline] def prfMessageVec (family : HashFamily) {p : SecurityBytes}
    (secretPRF optionalRandomness : NBytes p) (message : List Byte) : Vector Byte p.count :=
  match family with
  | .shake =>
      ⟨(Keccak.shake256
        (shakePRFMessageInput secretPRF optionalRandomness message) p.count).toArray,
        by rw [List.size_toArray]; exact Keccak.length_shake256 _ _⟩
  | .sha2 =>
      match p with
      | .bytes16 =>
          ⟨((HMAC.hmacSHA256Bytes secretPRF.toList
            (prfMessageText optionalRandomness message)).take 16).toArray,
            by simp [SecurityBytes.count]⟩
      | .bytes24 =>
          ⟨((HMAC.hmacSHA512Bytes secretPRF.toList
            (prfMessageText optionalRandomness message)).take 24).toArray,
            by simp [SecurityBytes.count]⟩
      | .bytes32 =>
          ⟨((HMAC.hmacSHA512Bytes secretPRF.toList
            (prfMessageText optionalRandomness message)).take 32).toArray,
            by simp [SecurityBytes.count]⟩

/-- Materialized `Vector`-backed compiler implementation of `prfMessage`. -/
@[expose, macro_inline] def prfMessageImpl (family : HashFamily) {p : SecurityBytes}
    (secretPRF optionalRandomness : NBytes p) (message : List Byte) : NBytes p :=
  have v := prfMessageVec family secretPRF optionalRandomness message
  fun i => v[i.val]

/-- Proved compiler replacement of `prfMessage` by `prfMessageImpl`. -/
@[csimp] theorem prfMessage_eq_prfMessageImpl : @prfMessage = @prfMessageImpl := by
  funext family p secretPRF optionalRandomness message
  cases family with
  | shake =>
      simpa only [prfMessage, prfMessageImpl, prfMessageVec] using
        ofListExact_eq_vectorGet
          (Keccak.shake256 (shakePRFMessageInput secretPRF optionalRandomness message) p.count)
          (Keccak.length_shake256 _ _)
  | sha2 =>
      cases p with
      | bytes16 =>
          exact ofListExact_eq_vectorGet (n := 16)
            ((HMAC.hmacSHA256Bytes secretPRF.toList
              (prfMessageText optionalRandomness message)).take 16) (by simp)
      | bytes24 =>
          exact ofListExact_eq_vectorGet (n := 24)
            ((HMAC.hmacSHA512Bytes secretPRF.toList
              (prfMessageText optionalRandomness message)).take 24) (by simp)
      | bytes32 =>
          exact ofListExact_eq_vectorGet (n := 32)
            ((HMAC.hmacSHA512Bytes secretPRF.toList
              (prfMessageText optionalRandomness message)).take 32) (by simp)

/-- Materialized `Vector` evaluator for `hMessage`, computing the inner SHA-2 digest and MGF1
stream (or SHAKE256 output) once. -/
@[noinline] def hMessageVec (family : HashFamily) {p : SecurityBytes} (shape : ParameterShape)
    (randomizer publicSeed publicRoot : NBytes p) (message : List Byte) :
    Vector Byte (ParameterShape.digestBytes p shape) :=
  match family with
  | .shake =>
      ⟨(Keccak.shake256 (hMessageDigestInput randomizer publicSeed publicRoot message)
        (ParameterShape.digestBytes p shape)).toArray,
        by rw [List.size_toArray]; exact Keccak.length_shake256 _ _⟩
  | .sha2 =>
      match p with
      | .bytes16 =>
          let digestInput := hMessageDigestInput randomizer publicSeed publicRoot message
          let seed := randomizer.toList ++ publicSeed.toList ++ SHA2.sha256Bytes digestInput
          MGF1.mgf1SHA256Vec seed (ParameterShape.digestBytes .bytes16 shape)
      | .bytes24 | .bytes32 =>
          let digestInput := hMessageDigestInput randomizer publicSeed publicRoot message
          let seed := randomizer.toList ++ publicSeed.toList ++ SHA2.sha512Bytes digestInput
          MGF1.mgf1SHA512Vec seed (ParameterShape.digestBytes _ shape)

/-- Materialized `Vector`-backed compiler implementation of `hMessage`. -/
@[expose, macro_inline] def hMessageImpl (family : HashFamily) {p : SecurityBytes}
    (shape : ParameterShape) (randomizer publicSeed publicRoot : NBytes p)
    (message : List Byte) : MessageDigestBytes p shape :=
  have v := hMessageVec family shape randomizer publicSeed publicRoot message
  fun i => v[i.val]

/-- Proved compiler replacement of `hMessage` by `hMessageImpl`. -/
@[csimp] theorem hMessage_eq_hMessageImpl : @hMessage = @hMessageImpl := by
  funext family p shape randomizer publicSeed publicRoot message
  cases family with
  | shake =>
      simpa only [hMessage, hMessageImpl, hMessageVec] using
        ofListExact_eq_vectorGet
          (Keccak.shake256 (hMessageDigestInput randomizer publicSeed publicRoot message)
            (ParameterShape.digestBytes p shape))
          (Keccak.length_shake256 _ _)
  | sha2 =>
      cases p with
      | bytes16 =>
          simpa only [hMessage, hMessageImpl, hMessageVec, MGF1.mgf1SHA256Impl] using
            congrFun (congrFun MGF1.mgf1SHA256_eq_mgf1SHA256Impl
              (randomizer.toList ++ publicSeed.toList ++
                SHA2.sha256Bytes (hMessageDigestInput randomizer publicSeed publicRoot message)))
              (ParameterShape.digestBytes .bytes16 shape)
      | bytes24 =>
          simpa only [hMessage, hMessageImpl, hMessageVec, MGF1.mgf1SHA512Impl] using
            congrFun (congrFun MGF1.mgf1SHA512_eq_mgf1SHA512Impl
              (randomizer.toList ++ publicSeed.toList ++
                SHA2.sha512Bytes (hMessageDigestInput randomizer publicSeed publicRoot message)))
              (ParameterShape.digestBytes .bytes24 shape)
      | bytes32 =>
          simpa only [hMessage, hMessageImpl, hMessageVec, MGF1.mgf1SHA512Impl] using
            congrFun (congrFun MGF1.mgf1SHA512_eq_mgf1SHA512Impl
              (randomizer.toList ++ publicSeed.toList ++
                SHA2.sha512Bytes (hMessageDigestInput randomizer publicSeed publicRoot message)))
              (ParameterShape.digestBytes .bytes32 shape)

end Cslib.Crypto.SLHDSA
