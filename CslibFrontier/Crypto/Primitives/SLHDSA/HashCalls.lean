/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.Blocks
public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Crypto.Primitives.SLHDSA.Address
public import CslibFrontier.Crypto.Primitives.SLHDSA.Parameters
public import CslibFrontier.Foundations.Data.BitString.Block
import Mathlib.Data.List.OfFn

/-!
# Addressed SLH-DSA hash calls

This module implements the four FIPS 205 hash calls whose inputs are separated by an address:
`PRF`, `F`, `H`, and `T_l`. The SHAKE parameter sets use the canonical 32-byte address and
SHAKE256. The SHA2 parameter sets use the compressed 22-byte address and the precise SHA-256 or
SHA-512 branch prescribed for each call and security-element length.

The low-level calls accept every typed `Address`, as the signatures in Section 4.1 do. SHA2
applies the standard's total compressed-address projection; protocol call sites are responsible for
setting the address type and keeping the retained layer and tree fields in their standardized
ranges.

Inputs encode the source arities in their types: `F` and `PRF` consume one `n`-byte payload, `H`
consumes two consecutive `n`-byte blocks, and `T_l` consumes exactly `l * n` bytes. All outputs are
exactly `n` bytes. The hash calls use the total SHA2 functions, while `ValidTInput` separately
records the standard's SHA-2 input domain; `validTInput_of_blocks_le_67` proves that fact for every
standardized WOTS+ or FORS call.

This is executable hash plumbing, not a constant-time or machine-costed implementation, a NIST
validation, a security proof, or an asymptotic parameter family. It does not define `H_msg`,
`PRF_msg`, WOTS+, XMSS, FORS, the hypertree, signing, or verification.

## Main definitions

* `Cslib.Crypto.SLHDSA.HashFamily`: the SHAKE and SHA2 instantiation families.
* `Cslib.Crypto.SLHDSA.NBytes`, `TwoNBytes`, `LBlocksBytes`: typed call inputs.
* `Cslib.Crypto.SLHDSA.shakeInput`, `sha256Input`, `sha512Input`: exact byte packages.
* `Cslib.Crypto.SLHDSA.prf`, `f`, `h`, `tL`: the four addressed FIPS 205 calls.
* `Cslib.Crypto.SLHDSA.ValidTInput`: the underlying SHA-2 input-domain obligation for `T_l`.

## Main results

* `Cslib.Crypto.SLHDSA.prf_shake`, `prf_sha2`: public specification equations for `PRF` (and `F`).
* `Cslib.Crypto.SLHDSA.tL_shake`, `tL_sha2_bytes16`, `tL_sha2_bytes24`, `tL_sha2_bytes32`: public
  specification equations for `T_l` (and `H`).
* `Cslib.Crypto.SLHDSA.validTInput_of_blocks_le_67`: every standardized block count is valid.

## References

* [NIST, *Stateless Hash-Based Digital Signature Standard*, Section 4.1, Section 11.1,
  Sections 11.2--11.2.2, Figure 18 and Table 3][NISTFIPS205]
-/

public section

namespace Cslib.Crypto.SLHDSA

open Cslib.Crypto

/-- The two concrete hash families used by the FIPS 205 parameter sets. -/
inductive HashFamily where
  | shake
  | sha2
  deriving DecidableEq, Repr

/-- One `n`-byte SLH-DSA security element. -/
abbrev NBytes (p : SecurityBytes) := FixedBytes p.count

/-- Two consecutive `n`-byte blocks, the input shape of `H`. -/
abbrev TwoNBytes (p : SecurityBytes) := FixedBytes (2 * p.count)

/-- Exactly `l` consecutive `n`-byte blocks, the input shape of `T_l`. -/
abbrev LBlocksBytes (p : SecurityBytes) (l : ℕ) := FixedBytes (l * p.count)

/-- The exact SHAKE input `PK.seed || ADRS || X`, using the canonical 32-byte address. -/
@[expose] def shakeInput {p : SecurityBytes} {m : ℕ} (publicSeed : NBytes p)
    (address : Address) (message : FixedBytes m) : List Byte :=
  publicSeed.toList ++ address.toBytes.toList ++ message.toList

/-- SHAKE call packaging has `n + 32 + m` bytes. -/
@[simp, scoped grind =] theorem length_shakeInput {p : SecurityBytes} {m : ℕ}
    (publicSeed : NBytes p) (address : Address) (message : FixedBytes m) :
    (shakeInput publicSeed address message).length = p.count + 32 + m := by
  simp [shakeInput, Nat.add_assoc]

/-- The exact SHA-256 input `PK.seed || toByte(0, 64 - n) || ADRS^c || X`. -/
@[expose] def sha256Input {p : SecurityBytes} {m : ℕ} (publicSeed : NBytes p)
    (address : Address) (message : FixedBytes m) : List Byte :=
  publicSeed.toList ++ List.replicate (64 - p.count) 0 ++
    address.toCompressedBytes.toList ++ message.toList

/-- SHA-256 call packaging has `64 + 22 + m` bytes. -/
@[simp, scoped grind =] theorem length_sha256Input {p : SecurityBytes} {m : ℕ}
    (publicSeed : NBytes p) (address : Address) (message : FixedBytes m) :
    (sha256Input publicSeed address message).length = 64 + 22 + m := by
  have hp := p.count_le_32
  simp only [sha256Input, List.length_append, FixedBytes.length_toList, List.length_replicate]
  omega

/-- The exact SHA-512 input `PK.seed || toByte(0, 128 - n) || ADRS^c || X`. -/
@[expose] def sha512Input {p : SecurityBytes} {m : ℕ} (publicSeed : NBytes p)
    (address : Address) (message : FixedBytes m) : List Byte :=
  publicSeed.toList ++ List.replicate (128 - p.count) 0 ++
    address.toCompressedBytes.toList ++ message.toList

/-- SHA-512 call packaging has `128 + 22 + m` bytes. -/
@[simp, scoped grind =] theorem length_sha512Input {p : SecurityBytes} {m : ℕ}
    (publicSeed : NBytes p) (address : Address) (message : FixedBytes m) :
    (sha512Input publicSeed address message).length = 128 + 22 + m := by
  have hp := p.count_le_32
  simp only [sha512Input, List.length_append, FixedBytes.length_toList, List.length_replicate]
  omega

private theorem ofListExact_take_eq_finTake {m k : ℕ} {x : FixedBytes m} {xs : List Byte}
    (hxs : xs = x.toList) (hk : k ≤ m) (hlen : (xs.take k).length = k) :
    FixedBytes.ofListExact (xs.take k) hlen = Fin.take k hk x := by
  apply List.ofFn_injective
  change (FixedBytes.ofListExact (xs.take k) hlen).toList = FixedBytes.toList (Fin.take k hk x)
  rw [FixedBytes.toList_ofListExact, hxs]
  refine List.ext_getElem (by simp [hk]) fun i hi _ => ?_
  simp [FixedBytes.toList, Fin.take_apply]

private def shakeFixed (input : List Byte) (outputBytes : ℕ) : FixedBytes outputBytes :=
  FixedBytes.ofListExact (Keccak.shake256 input outputBytes)
    (Keccak.length_shake256 input outputBytes)

private def sha256Truncated {p : SecurityBytes} (input : List Byte) : NBytes p :=
  FixedBytes.ofListExact ((SHA2.sha256Bytes input).take p.count)
    (by simp [p.count_le_32])

private def sha512Truncated {p : SecurityBytes} (input : List Byte) : NBytes p :=
  FixedBytes.ofListExact ((SHA2.sha512Bytes input).take p.count)
    (by simp [p.count_le_32.trans (by decide : 32 ≤ 64)])

private def addressedOneBlock (family : HashFamily) {p : SecurityBytes}
    (publicSeed : NBytes p) (address : Address) (message : NBytes p) : NBytes p :=
  match family with
  | .shake => shakeFixed (shakeInput publicSeed address message) p.count
  | .sha2 => sha256Truncated (sha256Input publicSeed address message)

/-- FIPS 205 `PRF(PK.seed, SK.seed, ADRS)` from Sections 11.1--11.2.2. -/
def prf (family : HashFamily) {p : SecurityBytes} (publicSeed secretSeed : NBytes p)
    (address : Address) : NBytes p :=
  addressedOneBlock family publicSeed address secretSeed

/-- The SHAKE branch of `PRF` applies SHAKE256 to `PK.seed || ADRS || SK.seed` for `n` bytes. -/
theorem prf_shake {p : SecurityBytes} (publicSeed secretSeed : NBytes p) (address : Address) :
    prf .shake publicSeed secretSeed address =
      FixedBytes.ofListExact
        (Keccak.shake256 (shakeInput publicSeed address secretSeed) p.count)
        (Keccak.length_shake256 _ _) := by
  rfl

/-- The SHA2 branch of `PRF` truncates `SHA-256(PK.seed || toByte(0, 64 - n) || ADRS^c || SK.seed)`
to `n` bytes for every security level `n ∈ {16, 24, 32}`. -/
theorem prf_sha2 {p : SecurityBytes} (publicSeed secretSeed : NBytes p) (address : Address) :
    prf .sha2 publicSeed secretSeed address =
      Fin.take p.count p.count_le_32
        (SHA2.sha256 (sha256Input publicSeed address secretSeed)) :=
  ofListExact_take_eq_finTake (SHA2.sha256Bytes_eq_toList _) p.count_le_32 _

/-- FIPS 205 `F(PK.seed, ADRS, M_1)` from Sections 11.1--11.2.2. -/
@[expose]
def f (family : HashFamily) {p : SecurityBytes} (publicSeed : NBytes p)
    (address : Address) (message : NBytes p) : NBytes p :=
  prf family publicSeed message address

/-- The standard's source-domain predicate for an arbitrary `T_l` call.

SHAKE256 accepts every finite byte string. For SHA2, this is exactly the input predicate of the
SHA-256 or SHA-512 branch selected by FIPS 205. The executable hash functions are total outside
this domain; this predicate records that a call is within the source domain rather than imposing a
runtime precondition. -/
@[expose] def ValidTInput (family : HashFamily) {p : SecurityBytes} {l : ℕ}
    (publicSeed : NBytes p) (address : Address) (message : LBlocksBytes p l) : Prop :=
  match family, p with
  | .shake, _ => True
  | .sha2, .bytes16 => SHA2.ValidSHA256Input (sha256Input publicSeed address message)
  | .sha2, .bytes24 => SHA2.ValidSHA512Input (sha512Input publicSeed address message)
  | .sha2, .bytes32 => SHA2.ValidSHA512Input (sha512Input publicSeed address message)

instance (family : HashFamily) {p : SecurityBytes} {l : ℕ}
    (publicSeed : NBytes p) (address : Address) (message : LBlocksBytes p l) :
    Decidable (ValidTInput family publicSeed address message) := by
  unfold ValidTInput
  cases family <;> cases p <;> infer_instance

/-- Every block count used by a standardized WOTS+ or FORS call is inside the SHA2 source domain.

The largest WOTS+ value is `len = 67`, while every standardized FORS value has `k ≤ 35`. -/
theorem validTInput_of_blocks_le_67 (family : HashFamily) {p : SecurityBytes} {l : ℕ}
    (publicSeed : NBytes p) (address : Address) (message : LBlocksBytes p l)
    (hl : l ≤ 67) : ValidTInput family publicSeed address message := by
  cases family <;> cases p <;>
    norm_num [SecurityBytes.count, ValidTInput, SHA2.ValidSHA256Input,
      SHA2.ValidSHA512Input] at * <;>
    omega

/-- FIPS 205 `T_l(PK.seed, ADRS, M_l)` from Sections 11.1--11.2.2, extended totally through the
total SHA2 functions. `ValidTInput` separately records the standard's source domain. -/
def tL (family : HashFamily) {p : SecurityBytes} (l : ℕ) (publicSeed : NBytes p)
    (address : Address) (message : LBlocksBytes p l) : NBytes p :=
  match family with
  | .shake => shakeFixed (shakeInput publicSeed address message) p.count
  | .sha2 =>
      match p with
      | .bytes16 => sha256Truncated (sha256Input publicSeed address message)
      | .bytes24 => sha512Truncated (sha512Input publicSeed address message)
      | .bytes32 => sha512Truncated (sha512Input publicSeed address message)

/-- The SHAKE branch of `T_l` applies SHAKE256 to `PK.seed || ADRS || M_l` for `n` bytes. -/
theorem tL_shake {p : SecurityBytes} (l : ℕ) (publicSeed : NBytes p)
    (address : Address) (message : LBlocksBytes p l) :
    tL .shake l publicSeed address message =
      FixedBytes.ofListExact
        (Keccak.shake256 (shakeInput publicSeed address message) p.count)
        (Keccak.length_shake256 _ _) := by
  rfl

/-- The category 1 (`n = 16`) SHA2 branch of `T_l` truncates SHA-256 to 16 bytes. -/
theorem tL_sha2_bytes16 (l : ℕ) (publicSeed : NBytes .bytes16)
    (address : Address) (message : LBlocksBytes .bytes16 l) :
    tL .sha2 l publicSeed address message =
      Fin.take 16 (by decide) (SHA2.sha256 (sha256Input publicSeed address message)) :=
  ofListExact_take_eq_finTake (SHA2.sha256Bytes_eq_toList _) (by decide) _

/-- The category 3 (`n = 24`) SHA2 branch of `T_l` truncates SHA-512 to 24 bytes. -/
theorem tL_sha2_bytes24 (l : ℕ) (publicSeed : NBytes .bytes24)
    (address : Address) (message : LBlocksBytes .bytes24 l) :
    tL .sha2 l publicSeed address message =
      Fin.take 24 (by decide) (SHA2.sha512 (sha512Input publicSeed address message)) :=
  ofListExact_take_eq_finTake (SHA2.sha512Bytes_eq_toList _) (by decide) _

/-- The category 5 (`n = 32`) SHA2 branch of `T_l` truncates SHA-512 to 32 bytes. -/
theorem tL_sha2_bytes32 (l : ℕ) (publicSeed : NBytes .bytes32)
    (address : Address) (message : LBlocksBytes .bytes32 l) :
    tL .sha2 l publicSeed address message =
      Fin.take 32 (by decide) (SHA2.sha512 (sha512Input publicSeed address message)) :=
  ofListExact_take_eq_finTake (SHA2.sha512Bytes_eq_toList _) (by decide) _

/-- FIPS 205 `H(PK.seed, ADRS, M_2)` from Sections 11.1--11.2.2. -/
@[expose]
def h (family : HashFamily) {p : SecurityBytes} (publicSeed : NBytes p)
    (address : Address) (message : TwoNBytes p) : NBytes p :=
  tL family 2 publicSeed address message

private theorem ofListExact_eq_vectorGet {n : ℕ} (xs : List Byte) (hx : xs.length = n) :
    FixedBytes.ofListExact xs hx =
      fun i : Fin n => (⟨xs.toArray, by simpa using hx⟩ : Vector Byte n)[i.val] := by
  apply List.ofFn_injective
  change (FixedBytes.ofListExact xs hx).toList = _
  rw [FixedBytes.toList_ofListExact]
  refine List.ext_getElem (by simp [hx]) fun i hi _ => ?_
  simp

/-- Materialized `Vector` evaluator for `prf` (and `f`), executing SHAKE256 or SHA-256 once. -/
@[noinline] def prfVec (family : HashFamily) {p : SecurityBytes}
    (publicSeed secretSeed : NBytes p) (address : Address) : Vector Byte p.count :=
  match family with
  | .shake =>
      ⟨(Keccak.shake256 (shakeInput publicSeed address secretSeed) p.count).toArray,
        by rw [List.size_toArray]; exact Keccak.length_shake256 _ _⟩
  | .sha2 =>
      ⟨((SHA2.sha256Bytes (sha256Input publicSeed address secretSeed)).take p.count).toArray,
        by simp [p.count_le_32]⟩

/-- Materialized `Vector`-backed compiler implementation of `prf`. -/
@[expose, macro_inline] def prfImpl (family : HashFamily) {p : SecurityBytes}
    (publicSeed secretSeed : NBytes p) (address : Address) : NBytes p :=
  have v := prfVec family publicSeed secretSeed address
  fun i => v[i.val]

/-- Proved compiler replacement of `prf` by `prfImpl`. -/
@[csimp] theorem prf_eq_prfImpl : @prf = @prfImpl := by
  funext family p publicSeed secretSeed address
  cases family with
  | shake =>
      simpa only [prf, addressedOneBlock, shakeFixed, prfImpl, prfVec] using
        ofListExact_eq_vectorGet
          (Keccak.shake256 (shakeInput publicSeed address secretSeed) p.count)
          (Keccak.length_shake256 _ _)
  | sha2 =>
      simpa only [prf, addressedOneBlock, sha256Truncated, prfImpl, prfVec] using
        ofListExact_eq_vectorGet
          ((SHA2.sha256Bytes (sha256Input publicSeed address secretSeed)).take p.count)
          (by simp [p.count_le_32])

/-- Materialized `Vector`-backed compiler implementation of `f`. -/
@[expose, macro_inline] def fImpl (family : HashFamily) {p : SecurityBytes}
    (publicSeed : NBytes p) (address : Address) (message : NBytes p) : NBytes p :=
  have v := prfVec family publicSeed message address
  fun i => v[i.val]

/-- Proved compiler replacement of `f` by `fImpl`. -/
@[csimp] theorem f_eq_fImpl : @f = @fImpl := by
  funext family p publicSeed address message
  simpa only [f, fImpl, prfImpl] using congrFun (congrFun (congrFun (congrFun
    (congrFun prf_eq_prfImpl family) p) publicSeed) message) address

/-- Materialized `Vector` evaluator for `tL` (and `h`), executing SHAKE256, SHA-256, or SHA-512
once. -/
@[noinline] def tLVec (family : HashFamily) {p : SecurityBytes} (l : ℕ)
    (publicSeed : NBytes p) (address : Address) (message : LBlocksBytes p l) :
    Vector Byte p.count :=
  match family with
  | .shake =>
      ⟨(Keccak.shake256 (shakeInput publicSeed address message) p.count).toArray,
        by rw [List.size_toArray]; exact Keccak.length_shake256 _ _⟩
  | .sha2 =>
      match p with
      | .bytes16 =>
          ⟨((SHA2.sha256Bytes (sha256Input publicSeed address message)).take 16).toArray,
            by simp [SecurityBytes.count]⟩
      | .bytes24 =>
          ⟨((SHA2.sha512Bytes (sha512Input publicSeed address message)).take 24).toArray,
            by simp [SecurityBytes.count]⟩
      | .bytes32 =>
          ⟨((SHA2.sha512Bytes (sha512Input publicSeed address message)).take 32).toArray,
            by simp [SecurityBytes.count]⟩

/-- Materialized `Vector`-backed compiler implementation of `tL`. -/
@[expose, macro_inline] def tLImpl (family : HashFamily) {p : SecurityBytes} (l : ℕ)
    (publicSeed : NBytes p) (address : Address) (message : LBlocksBytes p l) : NBytes p :=
  have v := tLVec family l publicSeed address message
  fun i => v[i.val]

/-- Proved compiler replacement of `tL` by `tLImpl`. -/
@[csimp] theorem tL_eq_tLImpl : @tL = @tLImpl := by
  funext family p l publicSeed address message
  cases family with
  | shake =>
      simpa only [tL, shakeFixed, tLImpl, tLVec] using
        ofListExact_eq_vectorGet
          (Keccak.shake256 (shakeInput publicSeed address message) p.count)
          (Keccak.length_shake256 _ _)
  | sha2 =>
      cases p with
      | bytes16 =>
          exact ofListExact_eq_vectorGet (n := 16)
            ((SHA2.sha256Bytes (sha256Input publicSeed address message)).take 16) (by simp)
      | bytes24 =>
          exact ofListExact_eq_vectorGet (n := 24)
            ((SHA2.sha512Bytes (sha512Input publicSeed address message)).take 24) (by simp)
      | bytes32 =>
          exact ofListExact_eq_vectorGet (n := 32)
            ((SHA2.sha512Bytes (sha512Input publicSeed address message)).take 32) (by simp)

/-- Materialized `Vector`-backed compiler implementation of `h`. -/
@[expose, macro_inline] def hImpl (family : HashFamily) {p : SecurityBytes}
    (publicSeed : NBytes p) (address : Address) (message : TwoNBytes p) : NBytes p :=
  have v := tLVec family 2 publicSeed address message
  fun i => v[i.val]

/-- Proved compiler replacement of `h` by `hImpl`. -/
@[csimp] theorem h_eq_hImpl : @h = @hImpl := by
  funext family p publicSeed address message
  simpa only [h, hImpl, tLImpl] using congrFun (congrFun (congrFun (congrFun
    (congrFun (congrFun tL_eq_tLImpl family) p) 2) publicSeed) address) message

end Cslib.Crypto.SLHDSA
