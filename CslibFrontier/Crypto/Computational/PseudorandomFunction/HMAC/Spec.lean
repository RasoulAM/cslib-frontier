/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.NMAC
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import CslibFrontier.Foundations.Data.BitString.Pad10Star
import CslibFrontier.Tactic.RealizePPT

/-!
# FIPS 198-1 Single-Key HMAC over Iterated Compression Functions

This module formalizes single-key HMAC (FIPS 198-1, Sections 2.3, 3, and 4 / Table 1
[NISTFIPS1981]; Bellare 2006 / 2015, *New Proofs for NMAC and HMAC: Security without Collision
Resistance*, locator not verified) in two complementary, explicitly bridged layers:

1. **Word-level iterated-compression HMAC (`Cslib.Crypto.PRF.hmacWord`)** over an arbitrary
   compression function `F : List Bool → List Bool → List Bool`, public chaining-state IV schedule
   `iv : ℕ → List Bool`, and `width n`-bit pad schedules `ipad opad : ℕ → List Bool` (including the
   canonical FIPS 198-1 Section 2.3 repeating-byte bit schedules `rfc2104IpadBits` for `0x36` and
   `rfc2104OpadBits` for `0x5c`). Given a single key `key`, HMAC normalizes `key` to one block
   `K0` per FIPS 198-1, Section 3 and Table 1, steps 1-3 [NISTFIPS1981] (hashing keys longer than
   `width n` bits via `H` after injective `10*` block padding `BitString.pad10star`, then
   right-padding with zero bits to `width n`), forms the inner and outer key blocks `K0 ⊕ ipad`
   and `K0 ⊕ opad`, and computes `H((K0 ⊕ opad) ∥ pad(H((K0 ⊕ ipad) ∥ msg)))` where
   `H = cascadeFamily width F (iv n)`.
   Theorem `Cslib.Crypto.PRF.hmacWord_eq_nmac` proves that this single-key iterated-hash definition
   equals two-key NMAC (`F kOut (PRF.nmacDigest width F n kIn msg)`) evaluated at the derived
   chaining keys `kIn = F (iv n) (K0 ⊕ ipad)` and `kOut = F (iv n) (K0 ⊕ opad)` for every key
   length.

2. **Concrete SHA-256 and SHA-512 bridge** connecting merged `Cslib.Crypto.HMAC.hmacSHA256Bytes`
   and `Cslib.Crypto.HMAC.hmacSHA512Bytes` directly to two-key Merkle–Damgård NMAC starting from
   the first-block compressed chaining states `hmacSHA256InnerKey` / `hmacSHA256OuterKey` (and
   `hmacSHA512InnerKey` / `hmacSHA512OuterKey`), proved unconditionally for all byte-list keys and
   messages in `hmacSHA256Bytes_eq_iteratedNMAC`, `hmacSHA256Bytes_eq_outerCompress`,
   `hmacSHA512Bytes_eq_iteratedNMAC`, and `hmacSHA512Bytes_eq_outerCompress`.

## Main definitions

* `Cslib.Crypto.PRF.rfc2104IpadBits`, `Cslib.Crypto.PRF.rfc2104OpadBits`: canonical FIPS 198-1
  Section 2.3 `0x36` and `0x5c` repeating-byte bit schedules of arbitrary width `w`.
* `Cslib.Crypto.PRF.hmacPadKey`, `hmacInnerBlock`, `hmacOuterBlock`, `hmacInnerKey`,
  `hmacOuterKey`, `hmacWord`: single-key HMAC over `cascadeFamily` with full key normalization
  for short, block-sized, and overlong keys (reusing `Cslib.BitString.pad10star`).
* `Cslib.Crypto.HMAC.sha256CompressBlock`, `sha256TailPad`, `sha256HashFromState`,
  `hmacSHA256InnerKey`, `hmacSHA256OuterKey` (and SHA-512 counterparts), parameterized by exact
  absorbed block counts (`prefixBlocks : ℕ`).

## Main results

* `Cslib.Crypto.PRF.rfc2104IpadBits_ne_opadBits`: the `0x36` and `0x5c` pads are distinct for all
  widths `2 ≤ w`.
* `Cslib.Crypto.PRF.hmacPadKey_of_le`, `length_hmacPadKey`: FIPS 198-1 Table 1 block-fitting
  branch identity and exact block-width preservation for arbitrary-length keys.
* `Cslib.Crypto.PRF.hmacWord_eq_nmac`: exact equality between single-key iterated-compression
  `hmacWord` and two-key `PRF.nmacDigest` + `F` from `NMAC.lean` for arbitrary-length keys.
* `Cslib.Crypto.PRF.computableInPolyTime_hmacWord`: polynomial-time evaluation of `hmacWord`.
* `Cslib.Crypto.HMAC.sha256TailPad_length_mod`, `sha256HashFromState_zero`,
  `sha256HashFromState_block_append`, `hmacSHA256Bytes_eq_iteratedNMAC`,
  `hmacSHA256Bytes_eq_outerCompress` (and SHA-512 counterparts): exact block-alignment,
  multi-block chaining, and bridges from merged FIPS 198-1 SHA-256 / SHA-512 HMAC to two-key
  iterated Merkle-Damgård NMAC.

## References

* [National Institute of Standards and Technology, *The Keyed-Hash Message Authentication Code
  (HMAC)*, FIPS PUB 198-1, July 2008][NISTFIPS1981], Sections 2.3, 3, and 4 (Table 1).
* [National Institute of Standards and Technology, *Secure Hash Standard*, FIPS PUB 180-4,
  August 2015][NISTFIPS1804], Sections 5.1.1 and 5.1.2.
* M. Bellare, *New Proofs for NMAC and HMAC: Security without Collision Resistance*, CRYPTO 2006 /
  Journal of Cryptology 28(4), 2015 (locator not verified).
-/

public section

namespace Cslib.Crypto.PRF

open Turing.MultiTapeTM

/-! ### 1. FIPS 198-1 Bit-Level Pad Constants (`0x36` and `0x5c`) -/

/-- The FIPS 198-1 Section 2.3 inner pad `ipad` truncated/repeated to `w` bits (for `w = 8 * B`,
exactly `B` copies of the byte `0x36 = 00110110₂` in big-endian bit order). -/
@[expose] def rfc2104IpadBits (w : ℕ) : List Bool :=
  (List.range w).map fun i =>
    ([false, false, true, true, false, true, true, false] : List Bool).getD (i % 8) false

/-- The FIPS 198-1 Section 2.3 outer pad `opad` truncated/repeated to `w` bits (for `w = 8 * B`,
exactly `B` copies of the byte `0x5c = 01011100₂` in big-endian bit order). -/
@[expose] def rfc2104OpadBits (w : ℕ) : List Bool :=
  (List.range w).map fun i =>
    ([false, true, false, true, true, true, false, false] : List Bool).getD (i % 8) false

/-- `rfc2104IpadBits w` has exact bit length `w`. -/
@[simp, scoped grind =] theorem length_rfc2104IpadBits (w : ℕ) :
    (rfc2104IpadBits w).length = w := by
  simp [rfc2104IpadBits]

/-- `rfc2104OpadBits w` has exact bit length `w`. -/
@[simp, scoped grind =] theorem length_rfc2104OpadBits (w : ℕ) :
    (rfc2104OpadBits w).length = w := by
  simp [rfc2104OpadBits]

/-- The FIPS 198-1 Section 2.3 inner and outer pads are distinct for every block width `2 ≤ w`
(they already differ at bit position 1: `0x36` has bit 1 equal to `0`, whereas `0x5c` has bit 1
equal to `1`). -/
theorem rfc2104IpadBits_ne_opadBits {w : ℕ} (hw : 2 ≤ w) :
    rfc2104IpadBits w ≠ rfc2104OpadBits w := by
  intro h
  have h1 := congrArg (fun xs => xs.getD 1 false) h
  have hlt : 1 < w := by omega
  simp [rfc2104IpadBits, rfc2104OpadBits, hlt] at h1

private theorem computableInPolyTime_padPattern (pat : List Bool) :
    ComputableInPolyTime (fun w : ℕ => (List.range w).map fun i => pat.getD (i % 8) false)
      encUnary encBits := by
  have hget : ComputableInPolyTime (fun p : ℕ × ℕ => pat.getD (p.2 % 8) false)
      (encProd encUnary encUnary) encBool := by
    have hmod : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % 8)
        (encProd encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_mod' (ComputableInPolyTime.snd' .id') (.const 8)
    have hpat : ComputableInPolyTime (fun _ : ℕ × ℕ => pat) (encProd encUnary encUnary) encBits :=
      .const pat
    exact (ComputableInPolyTime.bitsGetD false).comp (hpat.prod hmod)
  exact ComputableInPolyTime.mapToBitsWithInput ComputableInPolyTime.range hget

/-- `rfc2104IpadBits` is computable in polynomial time from the unary block width. -/
theorem computableInPolyTime_rfc2104IpadBits :
    ComputableInPolyTime rfc2104IpadBits encUnary encBits :=
  computableInPolyTime_padPattern [false, false, true, true, false, true, true, false]

/-- `rfc2104OpadBits` is computable in polynomial time from the unary block width. -/
theorem computableInPolyTime_rfc2104OpadBits :
    ComputableInPolyTime rfc2104OpadBits encUnary encBits :=
  computableInPolyTime_padPattern [false, true, false, true, true, true, false, false]

/-! ### 2. Word-Level Single-Key HMAC over `cascadeFamily` and Exact NMAC Identity -/

/-- Normalize an arbitrary-length key word to one compression block `K0` of width `width n`
(FIPS 198-1, Section 3 and Table 1, steps 1-3 [NISTFIPS1981]): when `width n < key.length`, first
compress `key` via `cascadeFamily width F (iv n) (BitString.pad10star (width n) key)`, then
right-pad the resulting key material with zero bits to `width n`. -/
@[expose] def hmacPadKey (width : ℕ → ℕ) (iv : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool) : List Bool :=
  let k :=
    if width n < key.length then
      cascadeFamily width F (iv n) (BitString.pad10star (width n) key)
    else
      key
  k ++ List.replicate (width n - k.length) false

/-- Keys fitting in one block (`key.length ≤ width n`) are right-padded directly with zero bits
without hashing (FIPS 198-1, Table 1, steps 1 and 3 [NISTFIPS1981]). -/
@[simp] theorem hmacPadKey_of_le {width : ℕ → ℕ} {iv : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool} {n : ℕ} {key : List Bool}
    (hk : key.length ≤ width n) :
    hmacPadKey width iv F n key = key ++ List.replicate (width n - key.length) false := by
  simp [hmacPadKey, Nat.not_lt.mpr hk]

/-- The inner padded key block `K0 ⊕ ipad`. -/
@[expose] def hmacInnerBlock (width : ℕ → ℕ) (iv ipad : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool) : List Bool :=
  (hmacPadKey width iv F n key).zipWith xor (ipad n)

/-- The outer padded key block `K0 ⊕ opad`. -/
@[expose] def hmacOuterBlock (width : ℕ → ℕ) (iv opad : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool) : List Bool :=
  (hmacPadKey width iv F n key).zipWith xor (opad n)

/-- The inner NMAC chaining key derived by one compression step: `kIn = F(IV, K0 ⊕ ipad)`. -/
@[expose] def hmacInnerKey (width : ℕ → ℕ) (iv ipad : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool) : List Bool :=
  F (iv n) (hmacInnerBlock width iv ipad F n key)

/-- The outer NMAC chaining key derived by one compression step: `kOut = F(IV, K0 ⊕ opad)`. -/
@[expose] def hmacOuterKey (width : ℕ → ℕ) (iv opad : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key : List Bool) : List Bool :=
  F (iv n) (hmacOuterBlock width iv opad F n key)

/-- Single-key HMAC on word messages over the iterated compression function
`H(x) = cascadeFamily width F (iv n) x` (FIPS 198-1, Sections 3-4 and Table 1 [NISTFIPS1981]):
`HMAC(K, msg) = H((K0 ⊕ opad) ∥ pad(H((K0 ⊕ ipad) ∥ msg)))`, where `K0 = hmacPadKey width iv F n K`
hashes keys longer than `width n` bits before zero-padding to `width n`, and `pad` appends zero
bits to embed the inner digest into one block of width `width n`. -/
@[expose] def hmacWord (width : ℕ → ℕ) (iv ipad opad : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key msg : List Bool) : List Bool :=
  let innerDigest := cascadeFamily width F (iv n) (hmacInnerBlock width iv ipad F n key ++ msg)
  let paddedInner := innerDigest ++ List.replicate (width n - innerDigest.length) false
  cascadeFamily width F (iv n) (hmacOuterBlock width iv opad F n key ++ paddedInner)

/-- Normalizing any key word (short, block-sized, or overlong) yields a block of exact width
`width n`. -/
@[simp, scoped grind =] theorem length_hmacPadKey {width : ℕ → ℕ} {iv : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    {n : ℕ} (hFits : n ≤ width n) (hiv : (iv n).length = n) (key : List Bool) :
    (hmacPadKey width iv F n key).length = width n := by
  unfold hmacPadKey
  split_ifs with h
  · simp [length_cascadeFamily hLen, hiv, Nat.add_sub_of_le hFits]
  · simp [Nat.add_sub_of_le (Nat.le_of_not_lt h)]

/-- The inner padded key block `K0 ⊕ ipad` has length `width n` for every key. -/
@[simp, scoped grind =] theorem length_hmacInnerBlock {width : ℕ → ℕ} {iv ipad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool} {n : ℕ} (hipad : (ipad n).length = width n)
    (key : List Bool) :
    (hmacInnerBlock width iv ipad F n key).length = width n := by
  simp only [hmacInnerBlock, hmacPadKey, List.length_zipWith, List.length_append,
    List.length_replicate, hipad]
  omega

/-- The outer padded key block `K0 ⊕ opad` has length `width n` for every key. -/
@[simp, scoped grind =] theorem length_hmacOuterBlock {width : ℕ → ℕ} {iv opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool} {n : ℕ} (hopad : (opad n).length = width n)
    (key : List Bool) :
    (hmacOuterBlock width iv opad F n key).length = width n := by
  simp only [hmacOuterBlock, hmacPadKey, List.length_zipWith, List.length_append,
    List.length_replicate, hopad]
  omega

/-- The derived inner key `F(IV, K0 ⊕ ipad)` has length `n` for every key. -/
@[simp, scoped grind =] theorem length_hmacInnerKey {width : ℕ → ℕ} {iv ipad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    {n : ℕ} (hiv : (iv n).length = n) (hipad : (ipad n).length = width n) (key : List Bool) :
    (hmacInnerKey width iv ipad F n key).length = n := by
  rw [hmacInnerKey, hLen (iv n) _ (by rw [hiv, length_hmacInnerBlock hipad]), hiv]

/-- The derived outer key `F(IV, K0 ⊕ opad)` has length `n` for every key. -/
@[simp, scoped grind =] theorem length_hmacOuterKey {width : ℕ → ℕ} {iv opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    {n : ℕ} (hiv : (iv n).length = n) (hopad : (opad n).length = width n) (key : List Bool) :
    (hmacOuterKey width iv opad F n key).length = n := by
  rw [hmacOuterKey, hLen (iv n) _ (by rw [hiv, length_hmacOuterBlock hopad]), hiv]

/-- **Exact Single-Key HMAC = Two-Key NMAC Identity**: evaluating the iterated-hash definition
`hmacWord` on any key (short, block-sized, or overlong) equals two-key NMAC
`F (hmacOuterKey ...) (PRF.nmacDigest width F n (hmacInnerKey ...) msg)` from `NMAC.lean`. -/
theorem hmacWord_eq_nmac {width : ℕ → ℕ} {iv ipad opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    {n : ℕ} {key : List Bool} (hFits : n ≤ width n) (hiv : (iv n).length = n)
    (hipad : (ipad n).length = width n) (hopad : (opad n).length = width n) (msg : List Bool) :
    hmacWord width iv ipad opad F n key msg =
      F (hmacOuterKey width iv opad F n key)
        (PRF.nmacDigest width F n (hmacInnerKey width iv ipad F n key) msg) := by
  have hInKeyLen : (hmacInnerKey width iv ipad F n key).length = n :=
    length_hmacInnerKey hLen hiv hipad key
  have hOutKeyLen : (hmacOuterKey width iv opad F n key).length = n :=
    length_hmacOuterKey hLen hiv hopad key
  have hPadLen :
      (PRF.nmacDigest width F n (hmacInnerKey width iv ipad F n key) msg).length =
        width (hmacOuterKey width iv opad F n key).length := by
    rw [hOutKeyLen, PRF.length_nmacDigest hLen (hInKeyLen.trans_le hFits)]
  rcases Nat.eq_zero_or_pos (width n) with hZero | hPos
  · have hn0 : n = 0 := by omega
    have hL : (hmacWord width iv ipad opad F n key msg).length = 0 := by
      rw [hmacWord, length_cascadeFamily hLen, hiv, hn0]
    have hR : (F (hmacOuterKey width iv opad F n key)
        (PRF.nmacDigest width F n (hmacInnerKey width iv ipad F n key) msg)).length = 0 :=
      (hLen _ _ hPadLen).trans (hOutKeyLen.trans hn0)
    rw [List.eq_nil_of_length_eq_zero hL, List.eq_nil_of_length_eq_zero hR]
  · have hInBlk : (hmacInnerBlock width iv ipad F n key).length = width (iv n).length := by grind
    have hOutBlk : (hmacOuterBlock width iv opad F n key).length = width (iv n).length := by grind
    have hPosIV : 0 < width (iv n).length := by grind
    have hIn :
        cascadeFamily width F (iv n) (hmacInnerBlock width iv ipad F n key ++ msg) =
          cascadeFamily width F (hmacInnerKey width iv ipad F n key) msg := by
      rw [cascadeFamily_append hLen (iv n) (hInBlk ▸ dvd_refl _),
        cascadeFamily_oneBlock hPosIV hInBlk]
      rfl
    have hDigLen : (cascadeFamily width F (hmacInnerKey width iv ipad F n key) msg).length = n := by
      rw [length_cascadeFamily hLen, hInKeyLen]
    have hPadEq :
        cascadeFamily width F (hmacInnerKey width iv ipad F n key) msg ++
            List.replicate (width n -
              (cascadeFamily width F (hmacInnerKey width iv ipad F n key) msg).length) false =
          PRF.nmacDigest width F n (hmacInnerKey width iv ipad F n key) msg := by
      rw [PRF.nmacDigest, hDigLen, hInKeyLen]
    rw [hmacWord]
    dsimp only
    rw [hIn, hPadEq, cascadeFamily_append hLen (iv n) (hOutBlk ▸ dvd_refl _),
      cascadeFamily_oneBlock hPosIV hOutBlk]
    exact cascadeFamily_oneBlock (hOutKeyLen.symm ▸ hPos) hPadLen

/-- Output length of `hmacWord` equals the chaining-state length `n`. -/
theorem length_hmacWord {width : ℕ → ℕ} {iv ipad opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    {n : ℕ} {key : List Bool} (hiv : (iv n).length = n) (msg : List Bool) :
    (hmacWord width iv ipad opad F n key msg).length = n := by
  rw [hmacWord, length_cascadeFamily hLen, hiv]

private theorem computableInPolyTime_hmacPadKey {width : ℕ → ℕ} {iv : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hIV : ComputableInPolyTime iv encUnary encBits)
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool => hmacPadKey width iv F p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have _ := computableInPolyTime_cascadeFamily hWidth hLen hF
  realize_ppt [hmacPadKey, BitString.pad10star]

/-- Polynomial-time evaluation of `hmacInnerBlock`. -/
theorem computableInPolyTime_hmacInnerBlock {width : ℕ → ℕ} {iv ipad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hIV : ComputableInPolyTime iv encUnary encBits)
    (hIpad : ComputableInPolyTime ipad encUnary encBits)
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool => hmacInnerBlock width iv ipad F p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have _ := computableInPolyTime_hmacPadKey hWidth hIV hLen hF
  realize_ppt [hmacInnerBlock]

/-- Polynomial-time evaluation of `hmacOuterBlock`. -/
theorem computableInPolyTime_hmacOuterBlock {width : ℕ → ℕ} {iv opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hIV : ComputableInPolyTime iv encUnary encBits)
    (hOpad : ComputableInPolyTime opad encUnary encBits)
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool => hmacOuterBlock width iv opad F p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have _ := computableInPolyTime_hmacPadKey hWidth hIV hLen hF
  realize_ppt [hmacOuterBlock]

/-- Polynomial-time evaluation of `hmacWord` from polynomial-time width, IV, pads, and compression
function `F`. -/
theorem computableInPolyTime_hmacWord {width : ℕ → ℕ} {iv ipad opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hIV : ComputableInPolyTime iv encUnary encBits)
    (hIpad : ComputableInPolyTime ipad encUnary encBits)
    (hOpad : ComputableInPolyTime opad encUnary encBits)
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      hmacWord width iv ipad opad F p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  have _ := computableInPolyTime_cascadeFamily hWidth hLen hF
  have _ := computableInPolyTime_hmacInnerBlock hWidth hIV hIpad hLen hF
  have _ := computableInPolyTime_hmacOuterBlock hWidth hIV hOpad hLen hF
  realize_ppt [hmacWord]

end Cslib.Crypto.PRF

namespace Cslib.Crypto.HMAC

open Cslib.Crypto

/-! ### 3. Direct Bridge from Merged `hmacSHA256Bytes` / `hmacSHA512Bytes` to Iterated NMAC -/

private theorem length_keyBlockList (hash : List Byte → List Byte) (blockBytes : ℕ)
    (hhash : ∀ xs, (hash xs).length ≤ blockBytes) (key : List Byte) :
    (Internal.keyBlockList hash blockBytes key).length = blockBytes := by
  unfold Internal.keyBlockList
  split_ifs with h
  · simp [Nat.add_sub_of_le (hhash key)]
  · simp [Nat.add_sub_of_le (Nat.le_of_not_lt h)]

private theorem length_xorBothPads_fst (bs : List Byte) :
    (Internal.xorBothPads bs).1.length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [Internal.xorBothPads, ih]

private theorem length_xorBothPads_snd (bs : List Byte) :
    (Internal.xorBothPads bs).2.length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [Internal.xorBothPads, ih]

private theorem takeWords32Rev_append :
    ∀ (k : ℕ) (blk tail : List Byte) (acc : List ℕ), blk.length = 4 * k →
      SHA2.Internal.takeWords32Rev k (blk ++ tail) acc =
        ((SHA2.Internal.takeWords32Rev k blk acc).1, tail)
  | 0, blk, tail, acc, hlen => by
    cases blk with
    | nil => rfl
    | cons _ _ => simp at hlen
  | k + 1, blk, tail, acc, hlen => by
    match blk with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      simp only [List.cons_append, SHA2.Internal.takeWords32Rev]
      exact takeWords32Rev_append k rest tail _ (by
        simp only [List.length_cons] at hlen
        omega)
    | [] | [_] | [_, _] | [_, _, _] =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega

private theorem takeWords64Rev_append :
    ∀ (k : ℕ) (blk tail : List Byte) (acc : List ℕ), blk.length = 8 * k →
      SHA2.Internal.takeWords64Rev k (blk ++ tail) acc =
        ((SHA2.Internal.takeWords64Rev k blk acc).1, tail)
  | 0, blk, tail, acc, hlen => by
    cases blk with
    | nil => rfl
    | cons _ _ => simp at hlen
  | k + 1, blk, tail, acc, hlen => by
    match blk with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      simp only [List.cons_append, SHA2.Internal.takeWords64Rev]
      exact takeWords64Rev_append k rest tail _ (by
        simp only [List.length_cons] at hlen
        omega)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] |
      [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega

/-- Compress one 64-byte block into a raw SHA-256 chaining state (matching `SHA2.sha256Bytes`). -/
@[expose] def sha256CompressBlock (st : List ℕ) (blk : List Byte) : List ℕ :=
  SHA2.Internal.sha256CompressNat st (SHA2.Internal.takeWords32Rev 16 blk []).1

/-- Compress one 128-byte block into a raw SHA-512 chaining state (matching `SHA2.sha512Bytes`). -/
@[expose] def sha512CompressBlock (st : List ℕ) (blk : List Byte) : List ℕ :=
  SHA2.Internal.sha512CompressNat st (SHA2.Internal.takeWords64Rev 16 blk []).1

/-- Suffix SHA-256 padding of `msg` assuming `prefixBlocks` full 64-byte blocks
(`64 * prefixBlocks` bytes) were already absorbed into the chaining state (for HMAC,
`prefixBlocks = 1`; FIPS 180-4, Section 5.1.1). -/
@[expose] def sha256TailPad (prefixBlocks : ℕ) (msg : List Byte) : List Byte :=
  let totalLen := 64 * prefixBlocks + msg.length
  let zeroBytes := (56 + 64 - (totalLen + 1) % 64) % 64
  msg ++ [0x80] ++ List.replicate zeroBytes 0 ++ SHA2.Internal.natBytesBE 8 (8 * totalLen)

/-- Suffix SHA-512 padding of `msg` assuming `prefixBlocks` full 128-byte blocks
(`128 * prefixBlocks` bytes) were already absorbed into the chaining state (for HMAC,
`prefixBlocks = 1`; FIPS 180-4, Section 5.1.2). -/
@[expose] def sha512TailPad (prefixBlocks : ℕ) (msg : List Byte) : List Byte :=
  let totalLen := 128 * prefixBlocks + msg.length
  let zeroBytes := (112 + 128 - (totalLen + 1) % 128) % 128
  msg ++ [0x80] ++ List.replicate zeroBytes 0 ++ SHA2.Internal.natBytesBE 16 (8 * totalLen)

/-- `sha256TailPad prefixBlocks msg` always produces a whole number of 64-byte blocks. -/
@[simp] theorem sha256TailPad_length_mod (prefixBlocks : ℕ) (msg : List Byte) :
    (sha256TailPad prefixBlocks msg).length % 64 = 0 := by
  have h := SHA2.sha256Pad_length_mod (List.replicate (64 * prefixBlocks) 0 ++ msg)
  have hpad : SHA2.sha256Pad (List.replicate (64 * prefixBlocks) 0 ++ msg) =
      List.replicate (64 * prefixBlocks) 0 ++ sha256TailPad prefixBlocks msg := by
    simp [SHA2.sha256Pad, sha256TailPad, List.append_assoc]
  rw [hpad, List.length_append, List.length_replicate] at h
  omega

/-- `sha512TailPad prefixBlocks msg` always produces a whole number of 128-byte blocks. -/
@[simp] theorem sha512TailPad_length_mod (prefixBlocks : ℕ) (msg : List Byte) :
    (sha512TailPad prefixBlocks msg).length % 128 = 0 := by
  have h := SHA2.sha512Pad_length_mod (List.replicate (128 * prefixBlocks) 0 ++ msg)
  have hpad : SHA2.sha512Pad (List.replicate (128 * prefixBlocks) 0 ++ msg) =
      List.replicate (128 * prefixBlocks) 0 ++ sha512TailPad prefixBlocks msg := by
    simp [SHA2.sha512Pad, sha512TailPad, List.append_assoc]
  rw [hpad, List.length_append, List.length_replicate] at h
  omega

/-- Evaluate iterated SHA-256 starting from a block-aligned chaining state `st`, recording
`prefixBlocks` already-absorbed 64-byte blocks (`64 * prefixBlocks` bytes) in the FIPS 180-4
Section 5.1.1 length trailer. -/
@[expose] def sha256HashFromState (st : List ℕ) (prefixBlocks : ℕ) (msg : List Byte) :
    List Byte :=
  let padded := sha256TailPad prefixBlocks msg
  (SHA2.Internal.sha256BlocksLoop (padded.length / 64) st padded).flatMap
    SHA2.Internal.word32ToBytes

/-- Evaluate iterated SHA-512 starting from a block-aligned chaining state `st`, recording
`prefixBlocks` already-absorbed 128-byte blocks (`128 * prefixBlocks` bytes) in the FIPS 180-4
Section 5.1.2 length trailer. -/
@[expose] def sha512HashFromState (st : List ℕ) (prefixBlocks : ℕ) (msg : List Byte) :
    List Byte :=
  let padded := sha512TailPad prefixBlocks msg
  (SHA2.Internal.sha512BlocksLoop (padded.length / 128) st padded).flatMap
    SHA2.Internal.word64ToBytes

/-- With zero absorbed prefix blocks from `SHA2.Internal.sha256InitNat`, `sha256HashFromState`
recovers `SHA2.sha256Bytes` identically. -/
@[simp] theorem sha256HashFromState_zero (msg : List Byte) :
    sha256HashFromState SHA2.Internal.sha256InitNat 0 msg = SHA2.sha256Bytes msg := by
  have hpad : sha256TailPad 0 msg = SHA2.sha256Pad msg := by
    simp [sha256TailPad, SHA2.sha256Pad]
  simp [sha256HashFromState, SHA2.sha256Bytes, hpad]

/-- With zero absorbed prefix blocks from `SHA2.Internal.sha512InitNat`, `sha512HashFromState`
recovers `SHA2.sha512Bytes` identically. -/
@[simp] theorem sha512HashFromState_zero (msg : List Byte) :
    sha512HashFromState SHA2.Internal.sha512InitNat 0 msg = SHA2.sha512Bytes msg := by
  have hpad : sha512TailPad 0 msg = SHA2.sha512Pad msg := by
    simp [sha512TailPad, SHA2.sha512Pad]
  simp [sha512HashFromState, SHA2.sha512Bytes, hpad]

/-- Absorbing one 64-byte leading block into `sha256HashFromState` advances the chaining state by
`sha256CompressBlock` and increments `prefixBlocks` by `1`. -/
theorem sha256HashFromState_block_append (st : List ℕ) (prefixBlocks : ℕ)
    {blk : List Byte} (hblk : blk.length = 64) (msg : List Byte) :
    sha256HashFromState st prefixBlocks (blk ++ msg) =
      sha256HashFromState (sha256CompressBlock st blk) (prefixBlocks + 1) msg := by
  have hlen : 64 * prefixBlocks + (blk ++ msg).length = 64 * (prefixBlocks + 1) + msg.length := by
    simp only [List.length_append, hblk]
    omega
  have hpad : sha256TailPad prefixBlocks (blk ++ msg) =
      blk ++ sha256TailPad (prefixBlocks + 1) msg := by
    simp only [sha256TailPad, hlen, List.append_assoc]
  have hdiv : (blk ++ sha256TailPad (prefixBlocks + 1) msg).length / 64 =
      (sha256TailPad (prefixBlocks + 1) msg).length / 64 + 1 := by
    rw [List.length_append, hblk, Nat.add_comm, Nat.add_div_right _ (by decide)]
  unfold sha256HashFromState
  dsimp only
  rw [hpad, hdiv]
  simp only [SHA2.Internal.sha256BlocksLoop,
    takeWords32Rev_append 16 blk (sha256TailPad (prefixBlocks + 1) msg) [] (by omega),
    sha256CompressBlock]

/-- Absorbing one 128-byte leading block into `sha512HashFromState` advances the chaining state by
`sha512CompressBlock` and increments `prefixBlocks` by `1`. -/
theorem sha512HashFromState_block_append (st : List ℕ) (prefixBlocks : ℕ)
    {blk : List Byte} (hblk : blk.length = 128) (msg : List Byte) :
    sha512HashFromState st prefixBlocks (blk ++ msg) =
      sha512HashFromState (sha512CompressBlock st blk) (prefixBlocks + 1) msg := by
  have hlen :
      128 * prefixBlocks + (blk ++ msg).length = 128 * (prefixBlocks + 1) + msg.length := by
    simp only [List.length_append, hblk]
    omega
  have hpad : sha512TailPad prefixBlocks (blk ++ msg) =
      blk ++ sha512TailPad (prefixBlocks + 1) msg := by
    simp only [sha512TailPad, hlen, List.append_assoc]
  have hdiv : (blk ++ sha512TailPad (prefixBlocks + 1) msg).length / 128 =
      (sha512TailPad (prefixBlocks + 1) msg).length / 128 + 1 := by
    rw [List.length_append, hblk, Nat.add_comm, Nat.add_div_right _ (by decide)]
  unfold sha512HashFromState
  dsimp only
  rw [hpad, hdiv]
  simp only [SHA2.Internal.sha512BlocksLoop,
    takeWords64Rev_append 16 blk (sha512TailPad (prefixBlocks + 1) msg) [] (by omega),
    sha512CompressBlock]

/-- First-block compressed inner NMAC key of `hmacSHA256Bytes`:
`kIn = f_SHA256(IV_SHA256, K0 ⊕ 0x36)`. -/
@[expose] def hmacSHA256InnerKey (key : List Byte) : List ℕ :=
  sha256CompressBlock SHA2.Internal.sha256InitNat
    (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).1

/-- First-block compressed outer NMAC key of `hmacSHA256Bytes`:
`kOut = f_SHA256(IV_SHA256, K0 ⊕ 0x5c)`. -/
@[expose] def hmacSHA256OuterKey (key : List Byte) : List ℕ :=
  sha256CompressBlock SHA2.Internal.sha256InitNat
    (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).2

/-- First-block compressed inner NMAC key of `hmacSHA512Bytes`:
`kIn = f_SHA512(IV_SHA512, K0 ⊕ 0x36)`. -/
@[expose] def hmacSHA512InnerKey (key : List Byte) : List ℕ :=
  sha512CompressBlock SHA2.Internal.sha512InitNat
    (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).1

/-- First-block compressed outer NMAC key of `hmacSHA512Bytes`:
`kOut = f_SHA512(IV_SHA512, K0 ⊕ 0x5c)`. -/
@[expose] def hmacSHA512OuterKey (key : List Byte) : List ℕ :=
  sha512CompressBlock SHA2.Internal.sha512InitNat
    (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).2

/-- Peeling one 64-byte leading block off `SHA2.sha256Bytes` produces `sha256HashFromState`
initialized at `sha256CompressBlock SHA2.Internal.sha256InitNat blk` with `prefixBlocks = 1`. -/
theorem sha256Bytes_block_append {blk : List Byte} (hblk : blk.length = 64) (msg : List Byte) :
    SHA2.sha256Bytes (blk ++ msg) =
      sha256HashFromState (sha256CompressBlock SHA2.Internal.sha256InitNat blk) 1 msg := by
  rw [← sha256HashFromState_zero, sha256HashFromState_block_append _ 0 hblk]

/-- Peeling one 128-byte leading block off `SHA2.sha512Bytes` produces `sha512HashFromState`
initialized at `sha512CompressBlock SHA2.Internal.sha512InitNat blk` with `prefixBlocks = 1`. -/
theorem sha512Bytes_block_append {blk : List Byte} (hblk : blk.length = 128) (msg : List Byte) :
    SHA2.sha512Bytes (blk ++ msg) =
      sha512HashFromState (sha512CompressBlock SHA2.Internal.sha512InitNat blk) 1 msg := by
  rw [← sha512HashFromState_zero, sha512HashFromState_block_append _ 0 hblk]

/-- **Exact FIPS 198-1 HMAC-SHA256 = Two-Key Iterated NMAC Bridge**: for every key and message,
merged `Cslib.Crypto.HMAC.hmacSHA256Bytes` equals iterated SHA-256 under `hmacSHA256OuterKey`
applied to iterated SHA-256 under `hmacSHA256InnerKey`. -/
theorem hmacSHA256Bytes_eq_iteratedNMAC (key text : List Byte) :
    hmacSHA256Bytes key text =
      sha256HashFromState (hmacSHA256OuterKey key) 1
        (sha256HashFromState (hmacSHA256InnerKey key) 1 text) := by
  have hkb : (Internal.keyBlockList SHA2.sha256Bytes 64 key).length = 64 :=
    length_keyBlockList SHA2.sha256Bytes 64 (fun xs => by simp) key
  have hin : (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).1.length = 64 :=
    (length_xorBothPads_fst _).trans hkb
  have hout :
      (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).2.length = 64 :=
    (length_xorBothPads_snd _).trans hkb
  unfold hmacSHA256Bytes Internal.hmacOuterInput hmacSHA256OuterKey hmacSHA256InnerKey
  rw [sha256Bytes_block_append hout, sha256Bytes_block_append hin]

/-- **Single-Block Outer Compression Form of HMAC-SHA256**: because the inner SHA-256 digest is
always 32 bytes, its padded outer tail is a single 64-byte block, so `hmacSHA256Bytes` applies
exactly one outer SHA-256 compression step under `hmacSHA256OuterKey` to the padded inner digest. -/
theorem hmacSHA256Bytes_eq_outerCompress (key text : List Byte) :
    hmacSHA256Bytes key text =
      (sha256CompressBlock (hmacSHA256OuterKey key)
        (sha256TailPad 1 (sha256HashFromState (hmacSHA256InnerKey key) 1 text))).flatMap
        SHA2.Internal.word32ToBytes := by
  have hkb : (Internal.keyBlockList SHA2.sha256Bytes 64 key).length = 64 :=
    length_keyBlockList SHA2.sha256Bytes 64 (fun xs => by simp) key
  have hin : (Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).1.length = 64 :=
    (length_xorBothPads_fst _).trans hkb
  have hinnerEq :
      sha256HashFromState (hmacSHA256InnerKey key) 1 text =
        SHA2.sha256Bytes
          ((Internal.xorBothPads (Internal.keyBlockList SHA2.sha256Bytes 64 key)).1 ++ text) :=
    (sha256Bytes_block_append hin text).symm
  have hinnerLen : (sha256HashFromState (hmacSHA256InnerKey key) 1 text).length = 32 := by
    rw [hinnerEq, SHA2.length_sha256Bytes]
  have hpadLen :
      (sha256TailPad 1 (sha256HashFromState (hmacSHA256InnerKey key) 1 text)).length = 64 := by
    simp only [sha256TailPad, hinnerLen, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    decide
  rw [hmacSHA256Bytes_eq_iteratedNMAC]
  set inner := sha256HashFromState (hmacSHA256InnerKey key) 1 text
  unfold sha256HashFromState
  dsimp only
  rw [hpadLen]
  rfl

/-- **Exact FIPS 198-1 HMAC-SHA512 = Two-Key Iterated NMAC Bridge**: for every key and message,
merged `Cslib.Crypto.HMAC.hmacSHA512Bytes` equals iterated SHA-512 under `hmacSHA512OuterKey`
applied to iterated SHA-512 under `hmacSHA512InnerKey`. -/
theorem hmacSHA512Bytes_eq_iteratedNMAC (key text : List Byte) :
    hmacSHA512Bytes key text =
      sha512HashFromState (hmacSHA512OuterKey key) 1
        (sha512HashFromState (hmacSHA512InnerKey key) 1 text) := by
  have hkb : (Internal.keyBlockList SHA2.sha512Bytes 128 key).length = 128 :=
    length_keyBlockList SHA2.sha512Bytes 128 (fun xs => by simp) key
  have hin :
      (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).1.length = 128 :=
    (length_xorBothPads_fst _).trans hkb
  have hout :
      (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).2.length = 128 :=
    (length_xorBothPads_snd _).trans hkb
  unfold hmacSHA512Bytes Internal.hmacOuterInput hmacSHA512OuterKey hmacSHA512InnerKey
  rw [sha512Bytes_block_append hout, sha512Bytes_block_append hin]

/-- **Single-Block Outer Compression Form of HMAC-SHA512**: because the inner SHA-512 digest is
always 64 bytes, its padded outer tail is a single 128-byte block, so `hmacSHA512Bytes` applies
exactly one outer SHA-512 compression step under `hmacSHA512OuterKey` to the padded inner digest. -/
theorem hmacSHA512Bytes_eq_outerCompress (key text : List Byte) :
    hmacSHA512Bytes key text =
      (sha512CompressBlock (hmacSHA512OuterKey key)
        (sha512TailPad 1 (sha512HashFromState (hmacSHA512InnerKey key) 1 text))).flatMap
        SHA2.Internal.word64ToBytes := by
  have hkb : (Internal.keyBlockList SHA2.sha512Bytes 128 key).length = 128 :=
    length_keyBlockList SHA2.sha512Bytes 128 (fun xs => by simp) key
  have hin :
      (Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).1.length = 128 :=
    (length_xorBothPads_fst _).trans hkb
  have hinnerEq :
      sha512HashFromState (hmacSHA512InnerKey key) 1 text =
        SHA2.sha512Bytes
          ((Internal.xorBothPads (Internal.keyBlockList SHA2.sha512Bytes 128 key)).1 ++ text) :=
    (sha512Bytes_block_append hin text).symm
  have hinnerLen : (sha512HashFromState (hmacSHA512InnerKey key) 1 text).length = 64 := by
    rw [hinnerEq, SHA2.length_sha512Bytes]
  have hpadLen :
      (sha512TailPad 1 (sha512HashFromState (hmacSHA512InnerKey key) 1 text)).length = 128 := by
    simp only [sha512TailPad, hinnerLen, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    decide
  rw [hmacSHA512Bytes_eq_iteratedNMAC]
  set inner := sha512HashFromState (hmacSHA512InnerKey key) 1 text
  unfold sha512HashFromState
  dsimp only
  rw [hpadLen]
  rfl

end Cslib.Crypto.HMAC
