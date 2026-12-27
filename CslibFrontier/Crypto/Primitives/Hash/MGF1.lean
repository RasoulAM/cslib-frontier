/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.SHA2
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# MGF1 with SHA-256 and SHA-512

This module transcribes the mask generation function MGF1 of RFC 8017 (PKCS #1 v2.2, November
2016), Appendix B.2.1 [RFC8017], instantiated with the SHA-256 and SHA-512 functions of
`CslibFrontier.Crypto.Primitives.Hash.SHA2`. With `hLen` the digest length in bytes (32 for
SHA-256 and 64 for SHA-512), the source reads as follows.

* Step 1: a requested length `maskLen > 2^32 * hLen` is rejected as `mask too long`.
* Step 3: for `counter` from `0` to `⌈maskLen / hLen⌉ - 1`, the digest of
  `mgfSeed || I2OSP(counter, 4)` is appended to an initially empty string `T`. Section 4.1 defines
  `I2OSP(counter, 4)` as the four-byte big-endian encoding of `counter`.
* Step 4: the result is the leading `maskLen` bytes of `T`.

`mgf1SHA256` and `mgf1SHA512` are total functions of the seed and the requested length, and the
length is recorded in the type of the result. For `maskLen ≤ 2^32 * hLen`, the bound of step 1,
every counter is below `2^32`, so `natToFixedBytesBE 4` is `I2OSP(·, 4)` and the functions are the
source's MGF1. Beyond the bound, where the source has no output, they reduce the counter modulo
`2^32`.

The first property beyond the transcription is prefix consistency: a mask is the corresponding
prefix of every longer mask from the same seed. Nothing else is proved about these functions. In
particular there is no proof of agreement with an independent model of RFC 8017 and no
pseudorandomness statement. The definitions are executable specifications, not constant-time
or machine-costed implementations; `mgf1SHA256Bytes` / `mgf1SHA512Bytes` and `mgf1SHA256` /
`mgf1SHA512` compute each counter block once per call rather than once per output byte, though
evaluating them at a very large length remains expensive.

RFC 8017 gives no test vectors for MGF1. The test module `CslibFrontierTests.Crypto.HMACMGF1`
evaluates both functions at the lengths `0`, `hLen - 1`, `hLen` and `hLen + 1` against values
computed outside Lean from the steps above.

## Main definitions

* `Cslib.Crypto.MGF1.mgf1SHA256Bytes`, `mgf1SHA512Bytes`: byte-list masks of the requested length.
* `Cslib.Crypto.MGF1.mgf1SHA256`, `mgf1SHA512`: fixed-length masks of the requested length.

## Main results

* `Cslib.Crypto.MGF1.length_mgf1SHA256Bytes`, `length_mgf1SHA512Bytes`: byte-list mask lengths.
* `Cslib.Crypto.MGF1.mgf1SHA256Bytes_eq_toList`, `mgf1SHA512Bytes_eq_toList`: `mgf1SHA256Bytes`
  and `mgf1SHA512Bytes` agree with `(mgf1SHA256 _ _).toList` and `(mgf1SHA512 _ _).toList`.
* `Cslib.Crypto.MGF1.mgf1SHA256_prefix`, `mgf1SHA512_prefix`: a shorter mask is the corresponding
  prefix of a longer one.

## References

* [K. Moriarty, B. Kaliski, J. Jonsson and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Section 4.1 and Appendix B.2.1.
-/

public section

namespace Cslib.Crypto.MGF1

open Cslib.Crypto

/-- The string `T` of RFC 8017 after `blockCount` counters: the digests of
`seed || I2OSP(counter, 4)` in increasing counter order. -/
private def counterBytes (hash : List Byte → List Byte) (seed : List Byte) (blockCount : ℕ) :
    List Byte :=
  (List.range blockCount).flatMap fun counter =>
    hash (seed ++ (natToFixedBytesBE 4 counter).toList)

/-- The leading `maskLen` bytes of the string `T` built from `⌈maskLen / hLen⌉` counters, as a
byte list. -/
private def maskBytes (hash : List Byte → List Byte) (hLen : ℕ) (seed : List Byte)
    (maskLen : ℕ) : List Byte :=
  (counterBytes hash seed (maskLen ⌈/⌉ hLen)).take maskLen

private theorem length_counterBytes {hash : List Byte → List Byte} {hLen : ℕ}
    (hhash : ∀ input, (hash input).length = hLen) (seed : List Byte) (blockCount : ℕ) :
    (counterBytes hash seed blockCount).length = blockCount * hLen := by
  simp [counterBytes, List.length_flatMap, hhash]

private theorem length_maskBytes {hash : List Byte → List Byte} {hLen : ℕ} (hpos : 0 < hLen)
    (hhash : ∀ input, (hash input).length = hLen) (seed : List Byte) (maskLen : ℕ) :
    (maskBytes hash hLen seed maskLen).length = maskLen := by
  simp only [maskBytes, List.length_take, length_counterBytes hhash]
  exact Nat.min_eq_left (Nat.le_ceilDiv_mul hpos)

/-- More counters extend the string `T` on the right. -/
private theorem counterBytes_eq_append (hash : List Byte → List Byte) (seed : List Byte)
    {smaller larger : ℕ} (h : smaller ≤ larger) :
    ∃ rest, counterBytes hash seed larger = counterBytes hash seed smaller ++ rest := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold counterBytes
  rw [List.range_add, List.flatMap_append]
  exact ⟨_, rfl⟩

/-- A shorter byte-list mask is the corresponding prefix of a longer one, for any hash with
digests of length `hLen`. -/
private theorem take_maskBytes {hash : List Byte → List Byte} {hLen : ℕ} (hpos : 0 < hLen)
    (hhash : ∀ input, (hash input).length = hLen) (seed : List Byte) {shorter longer : ℕ}
    (h : shorter ≤ longer) :
    (maskBytes hash hLen seed longer).take shorter = maskBytes hash hLen seed shorter := by
  have hblocks : shorter ⌈/⌉ hLen ≤ longer ⌈/⌉ hLen :=
    (Nat.ceilDiv_le_iff hpos).2 (h.trans (Nat.le_ceilDiv_mul hpos))
  obtain ⟨rest, hrest⟩ := counterBytes_eq_append hash seed hblocks
  simp only [maskBytes, List.take_take, Nat.min_eq_left h, hrest]
  rw [List.take_append_of_le_length]
  rw [length_counterBytes hhash]
  exact Nat.le_ceilDiv_mul hpos

private theorem finTake_ofListExact {shorter longer : ℕ} (h : shorter ≤ longer)
    {xs ys : List Byte} (hxs : xs.length = longer) (hys : ys.length = shorter)
    (htake : xs.take shorter = ys) :
    Fin.take shorter h (FixedBytes.ofListExact xs hxs) = FixedBytes.ofListExact ys hys := by
  apply List.ofFn_injective
  change FixedBytes.toList (Fin.take shorter h (FixedBytes.ofListExact xs hxs)) =
    (FixedBytes.ofListExact ys hys).toList
  rw [FixedBytes.toList_ofListExact, ← htake]
  refine List.ext_getElem (by simp [hxs, h]) fun i hi _ => ?_
  have hi' : i < longer := Nat.lt_of_lt_of_le (by simpa using hi) h
  have hget := congrArg (fun l => l[i]?) (FixedBytes.toList_ofListExact xs hxs)
  simp only [FixedBytes.toList, List.getElem?_ofFn, hi', ↓reduceDIte,
    List.getElem?_eq_getElem (by omega : i < xs.length), Option.some.injEq] at hget
  simpa [FixedBytes.toList, Fin.take_apply] using hget

/-- MGF1 of RFC 8017, Appendix B.2.1, with SHA-256, returning the leading `maskLen` bytes as a
byte list. Execution computes each counter block once. -/
def mgf1SHA256Bytes (seed : List Byte) (maskLen : ℕ) : List Byte :=
  maskBytes SHA2.sha256Bytes 32 seed maskLen

/-- MGF1 of RFC 8017, Appendix B.2.1, with SHA-512, returning the leading `maskLen` bytes as a
byte list. Execution computes each counter block once. -/
def mgf1SHA512Bytes (seed : List Byte) (maskLen : ℕ) : List Byte :=
  maskBytes SHA2.sha512Bytes 64 seed maskLen

/-- `mgf1SHA256Bytes` always returns `maskLen` bytes. -/
@[simp, scoped grind =] theorem length_mgf1SHA256Bytes (seed : List Byte) (maskLen : ℕ) :
    (mgf1SHA256Bytes seed maskLen).length = maskLen :=
  length_maskBytes (by decide) SHA2.length_sha256Bytes seed maskLen

/-- `mgf1SHA512Bytes` always returns `maskLen` bytes. -/
@[simp, scoped grind =] theorem length_mgf1SHA512Bytes (seed : List Byte) (maskLen : ℕ) :
    (mgf1SHA512Bytes seed maskLen).length = maskLen :=
  length_maskBytes (by decide) SHA2.length_sha512Bytes seed maskLen

/-- MGF1 of RFC 8017, Appendix B.2.1, with SHA-256: the leading `maskLen` bytes of the
concatenated SHA-256 digests of `seed || C` for the counters `0, 1, …`, where `C` is the counter
as four big-endian bytes (the source's `I2OSP(counter, 4)`). For `maskLen ≤ 2^32 * 32` this is the
source's function. For larger `maskLen`, where the source outputs `mask too long`, the counter is
reduced modulo `2^32`. -/
def mgf1SHA256 (seed : List Byte) (maskLen : ℕ) : FixedBytes maskLen :=
  FixedBytes.ofListExact (mgf1SHA256Bytes seed maskLen) (length_mgf1SHA256Bytes seed maskLen)

/-- MGF1 of RFC 8017, Appendix B.2.1, with SHA-512: the leading `maskLen` bytes of the
concatenated SHA-512 digests of `seed || C` for the counters `0, 1, …`, where `C` is the counter
as four big-endian bytes (the source's `I2OSP(counter, 4)`). For `maskLen ≤ 2^32 * 64` this is the
source's function. For larger `maskLen`, where the source outputs `mask too long`, the counter is
reduced modulo `2^32`. -/
def mgf1SHA512 (seed : List Byte) (maskLen : ℕ) : FixedBytes maskLen :=
  FixedBytes.ofListExact (mgf1SHA512Bytes seed maskLen) (length_mgf1SHA512Bytes seed maskLen)

/-- `mgf1SHA256Bytes` lists the bytes of `mgf1SHA256`. -/
theorem mgf1SHA256Bytes_eq_toList (seed : List Byte) (maskLen : ℕ) :
    mgf1SHA256Bytes seed maskLen = (mgf1SHA256 seed maskLen).toList :=
  (FixedBytes.toList_ofListExact _ _).symm

/-- `mgf1SHA512Bytes` lists the bytes of `mgf1SHA512`. -/
theorem mgf1SHA512Bytes_eq_toList (seed : List Byte) (maskLen : ℕ) :
    mgf1SHA512Bytes seed maskLen = (mgf1SHA512 seed maskLen).toList :=
  (FixedBytes.toList_ofListExact _ _).symm

/-- A shorter SHA-256 MGF1 mask is the corresponding prefix of any longer mask from the same
seed. -/
theorem mgf1SHA256_prefix (seed : List Byte) {shorter longer : ℕ} (h : shorter ≤ longer) :
    Fin.take shorter h (mgf1SHA256 seed longer) = mgf1SHA256 seed shorter :=
  finTake_ofListExact h (length_mgf1SHA256Bytes seed longer) (length_mgf1SHA256Bytes seed shorter)
    (take_maskBytes (by decide) SHA2.length_sha256Bytes seed h)

/-- A shorter SHA-512 MGF1 mask is the corresponding prefix of any longer mask from the same
seed. -/
theorem mgf1SHA512_prefix (seed : List Byte) {shorter longer : ℕ} (h : shorter ≤ longer) :
    Fin.take shorter h (mgf1SHA512 seed longer) = mgf1SHA512 seed shorter :=
  finTake_ofListExact h (length_mgf1SHA512Bytes seed longer) (length_mgf1SHA512Bytes seed shorter)
    (take_maskBytes (by decide) SHA2.length_sha512Bytes seed h)

/-- Materialized `Vector` evaluator for `mgf1SHA256`, computing each counter block once. -/
@[noinline] def mgf1SHA256Vec (seed : List Byte) (maskLen : ℕ) : Vector Byte maskLen :=
  ⟨(mgf1SHA256Bytes seed maskLen).toArray, by simp⟩

/-- Materialized `Vector`-backed compiler implementation of `mgf1SHA256`. -/
@[expose, macro_inline] def mgf1SHA256Impl (seed : List Byte) (maskLen : ℕ) :
    FixedBytes maskLen :=
  have v := mgf1SHA256Vec seed maskLen
  fun i => v[i.val]

/-- Proved compiler replacement of `mgf1SHA256` by `mgf1SHA256Impl`. -/
@[csimp] theorem mgf1SHA256_eq_mgf1SHA256Impl : @mgf1SHA256 = @mgf1SHA256Impl := by
  funext seed maskLen
  apply List.ofFn_injective
  change (mgf1SHA256 seed maskLen).toList = List.ofFn (mgf1SHA256Impl seed maskLen)
  rw [← mgf1SHA256Bytes_eq_toList]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [mgf1SHA256Impl, mgf1SHA256Vec]

/-- Materialized `Vector` evaluator for `mgf1SHA512`, computing each counter block once. -/
@[noinline] def mgf1SHA512Vec (seed : List Byte) (maskLen : ℕ) : Vector Byte maskLen :=
  ⟨(mgf1SHA512Bytes seed maskLen).toArray, by simp⟩

/-- Materialized `Vector`-backed compiler implementation of `mgf1SHA512`. -/
@[expose, macro_inline] def mgf1SHA512Impl (seed : List Byte) (maskLen : ℕ) :
    FixedBytes maskLen :=
  have v := mgf1SHA512Vec seed maskLen
  fun i => v[i.val]

/-- Proved compiler replacement of `mgf1SHA512` by `mgf1SHA512Impl`. -/
@[csimp] theorem mgf1SHA512_eq_mgf1SHA512Impl : @mgf1SHA512 = @mgf1SHA512Impl := by
  funext seed maskLen
  apply List.ofFn_injective
  change (mgf1SHA512 seed maskLen).toList = List.ofFn (mgf1SHA512Impl seed maskLen)
  rw [← mgf1SHA512Bytes_eq_toList]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [mgf1SHA512Impl, mgf1SHA512Vec]

end Cslib.Crypto.MGF1
