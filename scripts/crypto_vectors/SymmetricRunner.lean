/-
NIST ACVP and IETF RFC/CFRG Compiled Lean IO Runner
Symmetric, Hash, KDF, MAC, AEAD, DRBG & Memory-Hard Suites
Covers 10 suites:
  1. fips180_4_sha2          (NIST ACVP SHA2-256-1.0 & SHA2-512-1.0)
  2. fips202_sha3_shake      (NIST ACVP SHA3-224/256/384/512-2.0 & SHAKE-128/256-FIPS202, bit-level)
  3. fips198_1_hmac          (NIST ACVP HMAC-SHA2-256-2.0 & HMAC-SHA2-512-2.0)
  4. sp800_56c_rfc5869_hkdf  (NIST ACVP KDA-HKDF-Sp800-56Cr2 & RFC 5869 App A)
  5. pbkdf2                  (RFC 7914 §11 & SP 800-132 boundary vectors)
  6. aes_gcm_cmac            (NIST ACVP AES-GCM/GCM-SIV/CMAC/modes, RFC 4493, C2SP XAES-256-GCM)
  7. sp800_90a_ctr_drbg      (NIST ACVP ctrDRBG-1.0 AES-256 no-df 4096-bit transcripts)
  8. rfc7693_blake2b         (Official BLAKE2b KATs & RFC 7693 variable-outLen)
  9. rfc9106_argon2          (RFC 9106 §§5.1-5.3 Argon2d, Argon2i, Argon2id & Valid boundaries)
 10. rfc7914_scrypt          (RFC 7914 §§8, 12, multi-lane/block, ValidScryptParams boundaries)
Zero `native_decide`, zero `sorry`, zero custom axioms.
-/

import Lean
import CslibFrontier.Crypto.Primitives.Hash.SHA2
import CslibFrontier.Crypto.Primitives.Hash.Keccak
import CslibFrontier.Crypto.Primitives.Hash.Keccak.SHAKE128
import CslibFrontier.Crypto.Primitives.Hash.HMAC
import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
import CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC
import CslibFrontier.Crypto.Computational.CMAC
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
import CslibFrontier.Crypto.Primitives.ByteString.Bits
import CslibFrontier.Crypto.Primitives.ByteString.Xor
import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.Basic
import CslibFrontier.Crypto.Protocols.AEAD.Committing.Polyval
import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV
import CslibFrontier.Crypto.Protocols.AEAD.XAES256GCM
import CslibFrontier.Crypto.Protocols.Argon2.BLAKE2b
import CslibFrontier.Crypto.Protocols.Argon2.Spec
import CslibFrontier.Crypto.Protocols.Scrypt.ROMix

open Cslib Cslib.Crypto
open Cslib.Crypto.Protocols.AEAD.Committing
open Cslib.Crypto.Protocols.AEAD.XAES256GCM
open Cslib.Crypto.Protocols.Argon2
open Cslib.Crypto.Protocols.Scrypt

namespace CryptoVectors.Symmetric

def hexNibble (c : Char) : Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 55
  else if 97 ≤ n && n ≤ 102 then n - 87
  else 0

def hexToBytes (s : String) : List Byte :=
  let rec loop : List Char → List Byte → List Byte
    | c1 :: c2 :: rest, acc =>
      let v := (hexNibble c1 * 16 + hexNibble c2) % 256
      loop rest (Fin.ofNat 256 v :: acc)
    | _, acc => acc.reverse
  loop s.toList []

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def bytesToHex (bs : List Byte) : String :=
  String.ofList <| bs.flatMap fun b =>
    [hexDigit (b.val / 16), hexDigit (b.val % 16)]

def parseBitStr (s : String) : List Bool :=
  s.toList.map (· == '1')

structure BoxedFB (n : Nat) where
  arr : Array Byte
  size_eq : arr.size = n

@[noinline] def mkBoxedFB {n : Nat} (b : FixedBytes n) : BoxedFB n :=
  ⟨Array.ofFn b, Array.size_ofFn⟩

def BoxedFB.toFB {n : Nat} (x : BoxedFB n) : FixedBytes n :=
  fun i => x.arr[i.val]'(by rw [x.size_eq]; exact i.isLt)

@[simp] theorem toFB_mkBoxedFB {n : Nat} (b : FixedBytes n) :
    (mkBoxedFB b).toFB = b := by
  funext i
  simp [mkBoxedFB, BoxedFB.toFB]

def ofBytes {n : Nat} (xs : List Byte) : FixedBytes n :=
  let arr := xs.toArray
  fun i => arr.getD i.val 0

/-! ### Pre-expanded AES-128 / AES-256 Block Helpers (Kernel-Proved Equal to `AES.aes*`) -/

@[noinline] def precompAes128 (k : FixedBytes 16) : List AES.AESState :=
  AES.aes128ExpandKey (mkBoxedFB k).toFB

@[noinline] def runAes128Box (rks : List AES.AESState) (x : FixedBytes 16) : BoxedFB 16 :=
  let xb := (mkBoxedFB x).toFB
  match rks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10] =>
    mkBoxedFB (AES.aesEncryptWithKeys k0 [k1, k2, k3, k4, k5, k6, k7, k8, k9] k10
      (AES.AESState.ofFixedBytes xb)).toFixedBytes
  | _ => mkBoxedFB xb

@[noinline] def runAes128DecBox (rks : List AES.AESState) (x : FixedBytes 16) : BoxedFB 16 :=
  let xb := (mkBoxedFB x).toFB
  match rks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10] =>
    mkBoxedFB (AES.aesDecryptWithKeys k0 [k1, k2, k3, k4, k5, k6, k7, k8, k9] k10
      (AES.AESState.ofFixedBytes xb)).toFixedBytes
  | _ => mkBoxedFB xb

def fastAes128 (k : FixedBytes 16) : FixedBytes 16 → FixedBytes 16 :=
  let rks := precompAes128 k
  fun x => (runAes128Box rks x).toFB

def fastAes128Dec (k : FixedBytes 16) : FixedBytes 16 → FixedBytes 16 :=
  let rks := precompAes128 k
  fun x => (runAes128DecBox rks x).toFB

theorem fastAes128_eq (k : FixedBytes 16) : fastAes128 k = AES.aes128Encrypt k := by
  funext x
  simp only [fastAes128, precompAes128, runAes128Box, toFB_mkBoxedFB, AES.aes128Encrypt]
  split <;> simp [*]

theorem fastAes128Dec_eq (k : FixedBytes 16) : fastAes128Dec k = AES.aes128Decrypt k := by
  funext x
  simp only [fastAes128Dec, precompAes128, runAes128DecBox, toFB_mkBoxedFB, AES.aes128Decrypt]
  split <;> simp [*]

@[noinline] def precompAes256 (k : FixedBytes 32) : List AES.AESState :=
  AES.aes256ExpandKey (mkBoxedFB k).toFB

@[noinline] def runAes256Box (rks : List AES.AESState) (x : FixedBytes 16) : BoxedFB 16 :=
  let xb := (mkBoxedFB x).toFB
  match rks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14] =>
    let mid := [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13]
    mkBoxedFB (AES.aesEncryptWithKeys k0 mid k14
      (AES.AESState.ofFixedBytes xb)).toFixedBytes
  | _ => mkBoxedFB xb

@[noinline] def runAes256DecBox (rks : List AES.AESState) (x : FixedBytes 16) : BoxedFB 16 :=
  let xb := (mkBoxedFB x).toFB
  match rks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14] =>
    let mid := [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13]
    mkBoxedFB (AES.aesDecryptWithKeys k0 mid k14
      (AES.AESState.ofFixedBytes xb)).toFixedBytes
  | _ => mkBoxedFB xb

def fastAes256 (k : FixedBytes 32) : FixedBytes 16 → FixedBytes 16 :=
  let rks := precompAes256 k
  fun x => (runAes256Box rks x).toFB

def fastAes256Dec (k : FixedBytes 32) : FixedBytes 16 → FixedBytes 16 :=
  let rks := precompAes256 k
  fun x => (runAes256DecBox rks x).toFB

theorem fastAes256_eq (k : FixedBytes 32) : fastAes256 k = AES.aes256Encrypt k := by
  funext x
  simp only [fastAes256, precompAes256, runAes256Box, toFB_mkBoxedFB, AES.aes256Encrypt]
  split <;> simp [*]

theorem fastAes256Dec_eq (k : FixedBytes 32) : fastAes256Dec k = AES.aes256Decrypt k := by
  funext x
  simp only [fastAes256Dec, precompAes256, runAes256DecBox, toFB_mkBoxedFB, AES.aes256Decrypt]
  split <;> simp [*]

/-! ### Extra FIPS 202 Sponge Layouts for SHA3-224 and SHA3-384 -/

def sha3224Layout : Keccak.SpongeLayout := ⟨18, 7, by decide, by decide⟩
def sha3384Layout : Keccak.SpongeLayout := ⟨13, 12, by decide, by decide⟩

/-! ### NIST SP 800-38D AES-GCM (96-bit & general non-96-bit IVs, full & truncated tags) -/

def revBytes16 (b : FixedBytes 16) : FixedBytes 16 :=
  fun i => b ⟨15 - i.val, by omega⟩

def divXGf128 (h : Nat) : Nat :=
  if h % 2 = 1 then (h ^^^ ((1 <<< 128) ||| 0x87)) >>> 1 else h >>> 1

def ghashViaPolyvalBox (H : FixedBytes 16) (blocks : List (FixedBytes 16)) : BoxedFB 16 :=
  let hPoly := bitrev128Nat (fixedBytesToNatLE (revBytes16 H))
  let hPv := (mkBoxedFB (natToFixedBytesLE 16 (bitrev128Nat (divXGf128 hPoly)))).toFB
  let revBlocks := blocks.map fun blk => (mkBoxedFB (revBytes16 blk)).toFB
  mkBoxedFB (revBytes16 (polyval hPv revBlocks))

def gcmLengthBlockBytes (aadByteLen ctByteLen : Nat) : FixedBytes 16 :=
  ofBytes ((natToFixedBytesBE 8 (aadByteLen * 8)).toList ++
           (natToFixedBytesBE 8 (ctByteLen * 8)).toList)

def gcmHashBlocks (aad ct : List Byte) : List (FixedBytes 16) :=
  padBytes16ToBlocks aad ++ padBytes16ToBlocks ct ++ [gcmLengthBlockBytes aad.length ct.length]

def gcmComputeJ0Box (H : FixedBytes 16) (iv : List Byte) : BoxedFB 16 :=
  if iv.length == 12 then
    mkBoxedFB (ofBytes (iv ++ (natToFixedBytesBE 4 1).toList))
  else
    ghashViaPolyvalBox H (padBytes16ToBlocks iv ++ [gcmLengthBlockBytes 0 iv.length])

def gcmInc32 (j0 : BoxedFB 16) (steps : Nat) : FixedBytes 16 :=
  let j0List := j0.arr.toList
  let low32 := os2ip (j0List.drop 12)
  ofBytes (j0List.take 12 ++ (natToFixedBytesBE 4 ((low32 + steps) % (2 ^ 32))).toList)

def gcmGctrBox (encBox : FixedBytes 16 → BoxedFB 16) (j0 : BoxedFB 16) (input : List Byte) :
    List Byte :=
  let numBlocks := (input.length + 15) / 16
  let ks := (List.range numBlocks).flatMap fun idx =>
    (encBox (gcmInc32 j0 (idx + 1))).arr.toList
  xorBytes input (ks.take input.length)

def aesGcmEncryptBox (encBox : FixedBytes 16 → BoxedFB 16) (iv aad pt : List Byte)
    (tagBytes : Nat) : List Byte × List Byte :=
  let hKey := encBox (ofBytes [])
  let j0 := gcmComputeJ0Box hKey.toFB iv
  let ct := gcmGctrBox encBox j0 pt
  let s := ghashViaPolyvalBox hKey.toFB (gcmHashBlocks aad ct)
  let eJ0 := encBox j0.toFB
  let fullTag := mkBoxedFB (xorFixedBytes s.toFB eJ0.toFB)
  (ct, fullTag.arr.toList.take tagBytes)

def aesGcmDecryptBox (encBox : FixedBytes 16 → BoxedFB 16) (iv aad ct tag : List Byte)
    (tagBytes : Nat) : Option (List Byte) :=
  if tag.length != tagBytes then none
  else
    let hKey := encBox (ofBytes [])
    let j0 := gcmComputeJ0Box hKey.toFB iv
    let s := ghashViaPolyvalBox hKey.toFB (gcmHashBlocks aad ct)
    let eJ0 := encBox j0.toFB
    let expected := (mkBoxedFB (xorFixedBytes s.toFB eJ0.toFB)).arr.toList.take tagBytes
    if expected == tag then some (gcmGctrBox encBox j0 ct) else none

/-! ### Fast Kernel-Verified `AEAD_AES_{128,256}_GCM_SIV` Evaluators -/

def fastGcmSiv128Encrypt (k : FixedBytes 16) (pt aad : List Byte) (nonce : FixedBytes 12) :
    GCMSIVCiphertext :=
  let kb := (mkBoxedFB k).toFB
  let nb := (mkBoxedFB nonce).toFB
  let rawKeys := gcmSivDeriveKeys128 fastAes128 kb nb
  let authKey := (mkBoxedFB rawKeys.1).toFB
  let encKey := (mkBoxedFB rawKeys.2).toFB
  let tagBox := mkBoxedFB (gcmSivTag fastAes128 authKey encKey nb aad pt)
  let ct := gcmSivCtrEncrypt fastAes128 encKey tagBox.toFB pt
  ⟨ct, tagBox.toFB⟩

def fastGcmSiv128Decrypt (k : FixedBytes 16) (sealed : GCMSIVCiphertext) (aad : List Byte)
    (nonce : FixedBytes 12) : Option (List Byte) :=
  let kb := (mkBoxedFB k).toFB
  let nb := (mkBoxedFB nonce).toFB
  let tb := mkBoxedFB sealed.tag
  let rawKeys := gcmSivDeriveKeys128 fastAes128 kb nb
  let authKey := (mkBoxedFB rawKeys.1).toFB
  let encKey := (mkBoxedFB rawKeys.2).toFB
  let pt := gcmSivCtrEncrypt fastAes128 encKey tb.toFB sealed.ciphertext
  let expectedBox := mkBoxedFB (gcmSivTag fastAes128 authKey encKey nb aad pt)
  if expectedBox.toFB = tb.toFB then some pt else none

theorem fastGcmSiv128Encrypt_eq (k : FixedBytes 16) (pt aad : List Byte) (nonce : FixedBytes 12) :
    fastGcmSiv128Encrypt k pt aad nonce = aes128GcmSivCipher.encrypt k pt aad nonce := by
  have hE : fastAes128 = AES.aes128Encrypt := funext fastAes128_eq
  simp [fastGcmSiv128Encrypt, aes128GcmSivCipher, gcmSivCipher128, derivedKeyCipher,
    gcmSivSingleKeyCipher, toFB_mkBoxedFB, hE]

theorem fastGcmSiv128Decrypt_eq (k : FixedBytes 16) (sealed : GCMSIVCiphertext) (aad : List Byte)
    (nonce : FixedBytes 12) :
    fastGcmSiv128Decrypt k sealed aad nonce = aes128GcmSivCipher.decrypt k sealed aad nonce := by
  have hE : fastAes128 = AES.aes128Encrypt := funext fastAes128_eq
  simp [fastGcmSiv128Decrypt, aes128GcmSivCipher, gcmSivCipher128, derivedKeyCipher,
    gcmSivSingleKeyCipher, toFB_mkBoxedFB, hE]

def fastGcmSiv256Encrypt (k : FixedBytes 32) (pt aad : List Byte) (nonce : FixedBytes 12) :
    GCMSIVCiphertext :=
  let kb := (mkBoxedFB k).toFB
  let nb := (mkBoxedFB nonce).toFB
  let rawKeys := gcmSivDeriveKeys256 fastAes256 kb nb
  let authKey := (mkBoxedFB rawKeys.1).toFB
  let encKey := (mkBoxedFB rawKeys.2).toFB
  let tagBox := mkBoxedFB (gcmSivTag fastAes256 authKey encKey nb aad pt)
  let ct := gcmSivCtrEncrypt fastAes256 encKey tagBox.toFB pt
  ⟨ct, tagBox.toFB⟩

def fastGcmSiv256Decrypt (k : FixedBytes 32) (sealed : GCMSIVCiphertext) (aad : List Byte)
    (nonce : FixedBytes 12) : Option (List Byte) :=
  let kb := (mkBoxedFB k).toFB
  let nb := (mkBoxedFB nonce).toFB
  let tb := mkBoxedFB sealed.tag
  let rawKeys := gcmSivDeriveKeys256 fastAes256 kb nb
  let authKey := (mkBoxedFB rawKeys.1).toFB
  let encKey := (mkBoxedFB rawKeys.2).toFB
  let pt := gcmSivCtrEncrypt fastAes256 encKey tb.toFB sealed.ciphertext
  let expectedBox := mkBoxedFB (gcmSivTag fastAes256 authKey encKey nb aad pt)
  if expectedBox.toFB = tb.toFB then some pt else none

theorem fastGcmSiv256Encrypt_eq (k : FixedBytes 32) (pt aad : List Byte) (nonce : FixedBytes 12) :
    fastGcmSiv256Encrypt k pt aad nonce = aes256GcmSivCipher.encrypt k pt aad nonce := by
  have hE : fastAes256 = AES.aes256Encrypt := funext fastAes256_eq
  simp [fastGcmSiv256Encrypt, aes256GcmSivCipher, gcmSivCipher256, derivedKeyCipher,
    gcmSivSingleKeyCipher, toFB_mkBoxedFB, hE]

theorem fastGcmSiv256Decrypt_eq (k : FixedBytes 32) (sealed : GCMSIVCiphertext) (aad : List Byte)
    (nonce : FixedBytes 12) :
    fastGcmSiv256Decrypt k sealed aad nonce = aes256GcmSivCipher.decrypt k sealed aad nonce := by
  have hE : fastAes256 = AES.aes256Encrypt := funext fastAes256_eq
  simp [fastGcmSiv256Decrypt, aes256GcmSivCipher, gcmSivCipher256, derivedKeyCipher,
    gcmSivSingleKeyCipher, toFB_mkBoxedFB, hE]

-- Use the library length checks unchanged. The two optimized ciphers have exactly the
-- same encryption and decryption functions as the corresponding reference ciphers.
private def fastSiv128 :
    NonceCipher (FixedBytes 16) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  ⟨fastGcmSiv128Encrypt, fastGcmSiv128Decrypt⟩

private def fastSiv256 :
    NonceCipher (FixedBytes 32) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  ⟨fastGcmSiv256Encrypt, fastGcmSiv256Decrypt⟩

private theorem fastSiv128_eq : fastSiv128 = aes128GcmSivCipher := by
  unfold fastSiv128
  rw [show fastGcmSiv128Encrypt = aes128GcmSivCipher.encrypt from by
        funext k pt aad n; exact fastGcmSiv128Encrypt_eq k pt aad n,
      show fastGcmSiv128Decrypt = aes128GcmSivCipher.decrypt from by
        funext k ct aad n; exact fastGcmSiv128Decrypt_eq k ct aad n]

private theorem fastSiv256_eq : fastSiv256 = aes256GcmSivCipher := by
  unfold fastSiv256
  rw [show fastGcmSiv256Encrypt = aes256GcmSivCipher.encrypt from by
        funext k pt aad n; exact fastGcmSiv256Encrypt_eq k pt aad n,
      show fastGcmSiv256Decrypt = aes256GcmSivCipher.decrypt from by
        funext k ct aad n; exact fastGcmSiv256Decrypt_eq k ct aad n]


/-! ### XAES-256-GCM Adapter over canonical `xaes256GcmCipher` -/

def bitVec128ToFixedBytes16 (x : BitVec 128) : FixedBytes 16 :=
  revBytes16 (natToFixedBytesLE 16 x.toNat)

def fixedBytes16ToBitVec128 (b : FixedBytes 16) : BitVec 128 :=
  BitVec.ofNat 128 (fixedBytesToNatLE (revBytes16 b))

def aes256BitVec (k : BitVec 256) (x : BitVec 128) : BitVec 128 :=
  let rks := precompAes256 (natToFixedBytesBE 32 k.toNat)
  fixedBytes16ToBitVec128 (runAes256Box rks (bitVec128ToFixedBytes16 x)).toFB

def aes256GcmBaseCipher :
    NonceCipher (BitVec 256) (List Byte) (List Byte) (List Byte × FixedBytes 16) (BitVec 96) where
  encrypt k pt aad nonce :=
    let rks := precompAes256 (natToFixedBytesBE 32 k.toNat)
    let nonceBytes := (natToFixedBytesBE 12 nonce.toNat).toList
    let (ct, tagList) := aesGcmEncryptBox (runAes256Box rks) nonceBytes aad pt 16
    (ct, ofBytes tagList)
  decrypt k sealed aad nonce :=
    let rks := precompAes256 (natToFixedBytesBE 32 k.toNat)
    let nonceBytes := (natToFixedBytesBE 12 nonce.toNat).toList
    aesGcmDecryptBox (runAes256Box rks) nonceBytes aad sealed.1 sealed.2.toList 16

/-! ### NIST SP 800-38B / RFC 4493 AES-CMAC via `dbl`, `cmacRpfWord`, `cbcMacBlocks` -/

structure BoxedBS128 where
  arr : Array Bool
  size_eq : arr.size = 128

@[noinline] def mkBoxedBS128 (bs : BitString 128) : BoxedBS128 :=
  ⟨Array.ofFn bs, Array.size_ofFn⟩

def BoxedBS128.toBS (x : BoxedBS128) : BitString 128 :=
  fun i => x.arr[i.val]'(by rw [x.size_eq]; exact i.isLt)

@[simp] theorem toBS_mkBoxedBS128 (bs : BitString 128) :
    (mkBoxedBS128 bs).toBS = bs := by
  funext i
  simp [mkBoxedBS128, BoxedBS128.toBS]

@[noinline] def fixedBytes16ToBoxedBS128 (b : FixedBytes 16) : BoxedBS128 :=
  let arr := (bytesToBitsBE (mkBoxedFB b).arr.toList).toArray
  mkBoxedBS128 (fun i => arr.getD i.val false)

def fixedBytes16ToBitStringBE (b : FixedBytes 16) : BitString 128 :=
  (fixedBytes16ToBoxedBS128 b).toBS

@[noinline] def bitString128ToBytesBE (bs : BitString 128) : List Byte :=
  (mkBoxedFB (bitsToFixedBytesBE 16 (List.ofFn bs))).arr.toList

def liftBlockPermBE (enc : FixedBytes 16 → FixedBytes 16) : BitString 128 → BitString 128 :=
  fun x => fixedBytes16ToBitStringBE (enc (ofBytes (bitString128ToBytesBE x)))

@[noinline] def stepBlockPermBox (enc : FixedBytes 16 → FixedBytes 16) (x : BitString 128) :
    BoxedBS128 :=
  let xb := (mkBoxedBS128 x).toBS
  fixedBytes16ToBoxedBS128 (enc (ofBytes (bitString128ToBytesBE xb)))

theorem stepBlockPermBox_toBS (enc : FixedBytes 16 → FixedBytes 16) (x : BitString 128) :
    (stepBlockPermBox enc x).toBS = liftBlockPermBE enc x := by
  simp [stepBlockPermBox, liftBlockPermBE, fixedBytes16ToBitStringBE]

def fastCbcMacBlocks (enc : FixedBytes 16 → FixedBytes 16) (iv : BitString 128)
    (msg : List (BitString 128)) : BoxedBS128 :=
  msg.foldl (fun (st : BoxedBS128) block => stepBlockPermBox enc (st.toBS + block))
    (mkBoxedBS128 iv)

theorem fastCbcMacBlocks_eq (enc : FixedBytes 16 → FixedBytes 16) (iv : BitString 128)
    (msg : List (BitString 128)) :
    (fastCbcMacBlocks enc iv msg).toBS = cbcMacBlocks (liftBlockPermBE enc) iv msg := by
  unfold fastCbcMacBlocks cbcMacBlocks
  suffices ∀ st : BoxedBS128,
      (msg.foldl (fun (s : BoxedBS128) block => stepBlockPermBox enc (s.toBS + block)) st).toBS =
        msg.foldl (fun s block => liftBlockPermBE enc (s + block)) st.toBS by
    simpa [toBS_mkBoxedBS128] using this (mkBoxedBS128 iv)
  induction msg with
  | nil => intro st; rfl
  | cons b bs ih =>
    intro st
    simpa only [List.foldl_cons, stepBlockPermBox_toBS] using
      ih (stepBlockPermBox enc (st.toBS + b))

def chunkBits128Aux : Nat → List Bool → List (BitString 128) → List (BitString 128)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | fuel + 1, xs, acc =>
    let arr := (xs.take 128).toArray
    let blk : BitString 128 := fun j => arr.getD j.val false
    chunkBits128Aux fuel (xs.drop 128) (blk :: acc)

def aesCmacCompute (enc : FixedBytes 16 → FixedBytes 16) (msg : List Byte) (tagBytes : Nat) :
    List Byte :=
  let L := mkBoxedFB (enc (fun _ => 0))
  let lBV : BitVec 128 := BitVec.ofNat 128 (os2ip L.arr.toList)
  let k1BV := dbl lBV
  let k2BV := dbl k1BV
  let k1Bits := bytesToBitsBE (natToFixedBytesBE 16 k1BV.toNat).toList
  let k2Bits := bytesToBitsBE (natToFixedBytesBE 16 k2BV.toNat).toList
  let encoded := PRF.cmacRpfWord 128 (k1Bits ++ k2Bits) (bytesToBitsBE msg)
  let blocks := chunkBits128Aux (encoded.length / 128 + 1) encoded []
  let tagBox := fastCbcMacBlocks enc 0 blocks
  (bitString128ToBytesBE tagBox.toBS).take tagBytes

/-! ### Block Cipher Modes (ECB, CBC, CFB-128, OFB, CTR) via `Cslib.Crypto` Modes -/

def fastCbcEncrypt (enc : FixedBytes 16 → FixedBytes 16) :
    BoxedBS128 → List (BitString 128) → List BoxedBS128
  | _, [] => []
  | iv, m :: ms =>
    let c := stepBlockPermBox enc (iv.toBS + m)
    c :: fastCbcEncrypt enc c ms

theorem fastCbcEncrypt_eq (enc : FixedBytes 16 → FixedBytes 16) (iv : BoxedBS128)
    (ms : List (BitString 128)) :
    (fastCbcEncrypt enc iv ms).map BoxedBS128.toBS =
      cbcEncryptBlocks (liftBlockPermBE enc) iv.toBS ms := by
  induction ms generalizing iv with
  | nil => rfl
  | cons m ms ih => simp [fastCbcEncrypt, stepBlockPermBox_toBS, ih]

def fastCbcDecrypt (dec : FixedBytes 16 → FixedBytes 16) :
    BoxedBS128 → List (BitString 128) → List BoxedBS128
  | _, [] => []
  | iv, c :: cs =>
    let cb := mkBoxedBS128 c
    let p := mkBoxedBS128 (iv.toBS + (stepBlockPermBox dec cb.toBS).toBS)
    p :: fastCbcDecrypt dec cb cs

theorem fastCbcDecrypt_eq (dec : FixedBytes 16 → FixedBytes 16) (iv : BoxedBS128)
    (cs : List (BitString 128)) :
    (fastCbcDecrypt dec iv cs).map BoxedBS128.toBS =
      cbcDecryptBlocks (liftBlockPermBE dec) iv.toBS cs := by
  induction cs generalizing iv with
  | nil => rfl
  | cons c cs ih =>
    simpa [fastCbcDecrypt, stepBlockPermBox_toBS, toBS_mkBoxedBS128] using ih (mkBoxedBS128 c)

def fastCfbEncrypt (enc : FixedBytes 16 → FixedBytes 16) :
    BoxedBS128 → List (BitString 128) → List BoxedBS128
  | _, [] => []
  | iv, m :: ms =>
    let c := mkBoxedBS128 ((stepBlockPermBox enc iv.toBS).toBS + m)
    c :: fastCfbEncrypt enc c ms

theorem fastCfbEncrypt_eq (enc : FixedBytes 16 → FixedBytes 16) (iv : BoxedBS128)
    (ms : List (BitString 128)) :
    (fastCfbEncrypt enc iv ms).map BoxedBS128.toBS =
      cfbEncryptBlocks (liftBlockPermBE enc) iv.toBS ms := by
  induction ms generalizing iv with
  | nil => rfl
  | cons m ms ih =>
    simpa [fastCfbEncrypt, stepBlockPermBox_toBS, toBS_mkBoxedBS128] using
      ih (mkBoxedBS128 ((stepBlockPermBox enc iv.toBS).toBS + m))

def fastCfbDecrypt (enc : FixedBytes 16 → FixedBytes 16) :
    BoxedBS128 → List (BitString 128) → List BoxedBS128
  | _, [] => []
  | iv, c :: cs =>
    let cb := mkBoxedBS128 c
    let p := mkBoxedBS128 ((stepBlockPermBox enc iv.toBS).toBS + cb.toBS)
    p :: fastCfbDecrypt enc cb cs

theorem fastCfbDecrypt_eq (enc : FixedBytes 16 → FixedBytes 16) (iv : BoxedBS128)
    (cs : List (BitString 128)) :
    (fastCfbDecrypt enc iv cs).map BoxedBS128.toBS =
      cfbDecryptBlocks (liftBlockPermBE enc) iv.toBS cs := by
  induction cs generalizing iv with
  | nil => rfl
  | cons c cs ih =>
    simpa [fastCfbDecrypt, stepBlockPermBox_toBS, toBS_mkBoxedBS128] using ih (mkBoxedBS128 c)

def fastOfbChain (enc : FixedBytes 16 → FixedBytes 16) : BoxedBS128 → Nat → List BoxedBS128
  | _, 0 => []
  | iv, k + 1 =>
    let y := stepBlockPermBox enc iv.toBS
    y :: fastOfbChain enc y k

theorem fastOfbChain_eq (enc : FixedBytes 16 → FixedBytes 16) (iv : BoxedBS128) (k : Nat) :
    (fastOfbChain enc iv k).map BoxedBS128.toBS = ofbChain (liftBlockPermBE enc) iv.toBS k := by
  induction k generalizing iv with
  | zero => rfl
  | succ k ih => simp [fastOfbChain, ofbChain, stepBlockPermBox_toBS, ih]

def splitBytes16 (bs : List Byte) : List (FixedBytes 16) :=
  let n := bs.length / 16
  (List.range n).map fun i => ofBytes ((bs.drop (i * 16)).take 16)

def runBlockMode (mode : String) (dir : String) (enc dec : FixedBytes 16 → FixedBytes 16)
    (iv data : List Byte) : List Byte :=
  if mode == "ecb" then
    let blks := splitBytes16 data
    let fn := if dir == "encrypt" then enc else dec
    blks.flatMap fun b => (mkBoxedFB (fn b)).arr.toList
  else if mode == "ctr" then
    let nBlocks := (data.length + 15) / 16
    let padded := data ++ List.replicate (nBlocks * 16 - data.length) 0
    let inBits := (splitBytes16 padded).map fixedBytes16ToBitStringBE
    let base := os2ip iv
    let outBoxes : List BoxedBS128 := (List.range inBits.length).zipWith (fun idx m =>
      let ctrBlk := fixedBytes16ToBoxedBS128 (natToFixedBytesBE 16 ((base + idx) % (2 ^ 128)))
      let ks := stepBlockPermBox enc ctrBlk.toBS
      mkBoxedBS128 (ks.toBS + m)) inBits
    (outBoxes.flatMap (fun b => bitString128ToBytesBE b.toBS)).take data.length
  else
    let inBits := (splitBytes16 data).map fixedBytes16ToBitStringBE
    let ivBox := fixedBytes16ToBoxedBS128 (ofBytes iv)
    let outBoxes : List BoxedBS128 :=
      if mode == "cbc" then
        if dir == "encrypt" then fastCbcEncrypt enc ivBox inBits
        else fastCbcDecrypt dec ivBox inBits
      else if mode == "cfb128" then
        if dir == "encrypt" then fastCfbEncrypt enc ivBox inBits
        else fastCfbDecrypt enc ivBox inBits
      else
        List.zipWith (fun y m => mkBoxedBS128 (y.toBS + m))
          (fastOfbChain enc ivBox inBits.length) inBits
    outBoxes.flatMap (fun b => bitString128ToBytesBE b.toBS)

/-! ### NIST SP 800-90A AES-256 `CTR_DRBG` (no `df`) over canonical `Cslib.CtrDrbg.step` -/

def concatKeyBox (k : FixedBytes 16 × FixedBytes 16) : BoxedFB 32 :=
  mkBoxedFB (fun i => if h : i.val < 16 then k.1 ⟨i.val, h⟩ else k.2 ⟨i.val - 16, by omega⟩)

def aes256PairCipher (k : FixedBytes 16 × FixedBytes 16) : FixedBytes 16 → FixedBytes 16 :=
  fastAes256 (concatKeyBox k).toFB

def ctrDrbgCounter : Cslib.CtrDrbg.Counter (FixedBytes 16) where
  next v i := natToFixedBytesBE 16 (os2ip v.toList + i.val + 1)
  injective v i j h := by
    have hos := congrArg (fun b => os2ip b.toList) h
    simp only [os2ip_natToFixedBytesBE] at hos
    have hM : 256 ^ 16 = 340282366920938463463374607431768211456 := by decide
    rw [hM] at hos
    have hi : i.val < 4 := i.isLt
    have hj : j.val < 4 := j.isLt
    apply Fin.ext
    omega

/-- SP 800-90A §10.2.1.2 `CTR_DRBG_Update(provided_data, Key, V)` for AES-256 (`seedlen = 48`),
driven directly by canonical `Cslib.CtrDrbg.step`: note that `CtrDrbg.step` evaluates
`(E_K(V+1), E_K(V+2), E_K(V+3), E_K(V+4))`, returning `output = E_K(V+1)` and new state
`(E_K(V+2), E_K(V+3), E_K(V+4))`, while `Update` uses
`(E_K(V+1), E_K(V+2), E_K(V+3)) ⊕ provided_data`!
Setting `vPre = (V - 1) mod 2^128` makes `step`'s `(k1, k2, v)` equal to
`(E_K(V+1), E_K(V+2), E_K(V+3))`! -/
def ctrDrbgUpdate (provided : List Byte) (st : Cslib.CtrDrbg.State (FixedBytes 16)) :
    Cslib.CtrDrbg.State (FixedBytes 16) :=
  let vNat := os2ip st.v.toList
  let vMinus1 := (mkBoxedFB (natToFixedBytesBE 16 ((vNat + (2 ^ 128 - 1)) % (2 ^ 128)))).toFB
  let (_, rawNext) := Cslib.CtrDrbg.step ctrDrbgCounter aes256PairCipher { st with v := vMinus1 }
  let pd := provided ++ List.replicate (48 - provided.length) 0
  let p0 : FixedBytes 16 := ofBytes (pd.take 16)
  let p1 : FixedBytes 16 := ofBytes ((pd.drop 16).take 16)
  let p2 : FixedBytes 16 := ofBytes ((pd.drop 32).take 16)
  let k1Box := mkBoxedFB (xorFixedBytes rawNext.key.1 p0)
  let k2Box := mkBoxedFB (xorFixedBytes rawNext.key.2 p1)
  let vBox  := mkBoxedFB (xorFixedBytes rawNext.v p2)
  { key := (k1Box.toFB, k2Box.toFB), v := vBox.toFB }

def ctrDrbgGenerateBlocks (st : Cslib.CtrDrbg.State (FixedBytes 16)) (numBlocks : Nat) :
    List Byte × FixedBytes 16 :=
  let baseV := os2ip st.v.toList
  let rks := precompAes256 (concatKeyBox st.key).toFB
  let blocks := (List.range numBlocks).flatMap fun i =>
    let vNext := natToFixedBytesBE 16 ((baseV + i + 1) % (2 ^ 128))
    (runAes256Box rks vNext).arr.toList
  let vFinal := (mkBoxedFB (natToFixedBytesBE 16 ((baseV + numBlocks) % (2 ^ 128)))).toFB
  (blocks, vFinal)

def replayCtrDrbg (pr : Bool) (entropy perso stepsEnc : String) : List Byte :=
  let seedMat := xorBytes (hexToBytes entropy) (
    let p := hexToBytes perso
    if p.isEmpty then List.replicate 48 0 else p)
  let st0 : Cslib.CtrDrbg.State (FixedBytes 16) :=
    { key := (fun _ => 0, fun _ => 0), v := fun _ => 0 }
  let stInit := ctrDrbgUpdate seedMat st0
  let steps := stepsEnc.splitOn ";"
  let stepFn (acc : List Byte × Cslib.CtrDrbg.State (FixedBytes 16)) (item : String) :=
    let st := acc.2
    match item.splitOn ":" with
    | [intent, entHex, addHex] =>
      let ent := hexToBytes entHex
      let add := hexToBytes addHex
      if intent == "reSeed" then
        let seed := if add.isEmpty then ent else xorBytes ent add
        (acc.1, ctrDrbgUpdate seed st)
      else
        -- intent == "generate" (32 blocks = 4096 bits)
        let st1 :=
          if pr then
            let seed := if add.isEmpty then ent else xorBytes ent add
            ctrDrbgUpdate seed st
          else if !add.isEmpty then
            ctrDrbgUpdate add st
          else st
        let (outBytes, vAfter) := ctrDrbgGenerateBlocks st1 32
        let updData := if pr || add.isEmpty then [] else add
        let st2 := ctrDrbgUpdate updData { st1 with v := vAfter }
        (outBytes, st2)
    | _ => acc
  let (finalOut, _) := steps.foldl stepFn ([], stInit)
  finalOut

/-! ### Test Execution & Result Accounting -/

structure FailureRecord where
  suite : String
  op : String
  caseId : String
  file : String
  decl : String
  line : Nat
  expected : String
  actual : String

def jsonEscape (s : String) : String :=
  String.ofList <| s.toList.flatMap fun c =>
    if c == '"' then ['\\', '"']
    else if c == '\\' then ['\\', '\\']
    else if c == '\n' then ['\\', 'n']
    else if c == '\t' then ['\\', 't']
    else [c]

def malformedRow (suite op cid : String) (rest : List String) : Except FailureRecord String :=
  .error ⟨suite, op, cid, "", "", 0, "valid_row", String.intercalate "," rest⟩

-- Resolve imported declarations when the runner elaborates, so source edits cannot leave
-- a stale line number in a failure report.
elab "declSite% " id:ident : term => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  let some r ← Lean.findDeclarationRanges? name
    | throwErrorAt id "missing declaration range for {name}"
  return Lean.toExpr (name.toString, r.selectionRange.pos.line)

private def validHex (s : String) : Bool :=
  s.length % 2 == 0 && s.toList.all fun c =>
    c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def evalGcmSiv {n : Nat}
    (cipher : NonceCipher (FixedBytes n) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12))
    (site : String × Nat) (encrypt : Bool) (op cid : String) (rest : List String) :
    Except FailureRecord String := do
  let malformed := malformedRow "aes_gcm_cmac" op cid rest
  let [keyH, ivH, aadH, ptH, ctH, passS] := rest | malformed
  unless keyH.length == 2 * n && ivH.length == 24 &&
      [keyH, ivH, aadH, ptH, ctH].all validHex &&
      (passS == "1" || (!encrypt && passS == "0")) do
    return ← malformed
  let key : FixedBytes n := ofBytes (hexToBytes keyH)
  let nonce : FixedBytes 12 := ofBytes (hexToBytes ivH)
  let aad := hexToBytes aadH
  let expected :=
    if encrypt then some ctH.toLower else if passS == "1" then some ptH.toLower else none
  let got : Option String := if encrypt then
      (gcmSivSeal? cipher key nonce aad (hexToBytes ptH)).map fun sealed =>
        bytesToHex sealed.toBytes
    else do
      let ct := hexToBytes ctH
      guard (16 ≤ ct.length)
      let bodyLen := ct.length - 16
      let sealed := GCMSIVCiphertext.mk (ct.take bodyLen) (ofBytes (ct.drop bodyLen))
      return bytesToHex (← gcmSivOpen? cipher key nonce aad sealed)
  if got == expected then return "aes_gcm_cmac"
  throw ⟨"aes_gcm_cmac", op, cid,
    "CslibFrontier/Crypto/Protocols/AEAD/Committing/AESGCMSIV.lean",
    site.1, site.2, expected.getD "none", got.getD "none"⟩

def evalRow (cols : List String) : Except FailureRecord String :=
  match cols with
  | "fips180_4_sha2" :: op :: cid :: msgH :: expH :: _ =>
    let msg := hexToBytes msgH
    let got := bytesToHex (if op == "sha256" then SHA2.sha256Bytes msg else SHA2.sha512Bytes msg)
    if got == expH then .ok "fips180_4_sha2"
    else .error ⟨"fips180_4_sha2", op, cid,
      "CslibFrontier/Crypto/Primitives/Hash/SHA2.lean",
      if op == "sha256" then "Cslib.Crypto.SHA2.sha256Bytes" else "Cslib.Crypto.SHA2.sha512Bytes",
      if op == "sha256" then 405 else 411, expH, got⟩

  | "fips202_sha3_shake" :: op :: cid :: bitStr :: outBytesS :: expH :: _ =>
    let bits := parseBitStr bitStr
    let outLen := outBytesS.toNat!
    let (layout, suffix, decl, line, file) :=
      if op == "sha3_224_bits" then
        (sha3224Layout, [false, true], "Cslib.Crypto.Keccak.bitSponge", 451,
          "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean")
      else if op == "sha3_256_bits" then
        (Keccak.shake256Layout, [false, true], "Cslib.Crypto.Keccak.bitSponge", 451,
          "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean")
      else if op == "sha3_384_bits" then
        (sha3384Layout, [false, true], "Cslib.Crypto.Keccak.bitSponge", 451,
          "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean")
      else if op == "sha3_512_bits" then
        (Keccak.sha3512Layout, [false, true], "Cslib.Crypto.Keccak.bitSponge", 451,
          "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean")
      else if op == "shake128_bits" then
        (Keccak.shake128Layout, [true, true, true, true], "Cslib.Crypto.Keccak.bitSponge", 451,
          "CslibFrontier/Crypto/Primitives/Hash/Keccak/SHAKE128.lean")
      else
        (Keccak.shake256Layout, [true, true, true, true], "Cslib.Crypto.Keccak.bitSponge", 451,
          "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean")
    let got := bytesToHex (Keccak.bitSponge layout suffix bits outLen)
    if got == expH then .ok "fips202_sha3_shake"
    else .error ⟨"fips202_sha3_shake", op, cid, file, decl, line, expH, got⟩

  | "fips198_1_hmac" :: op :: cid :: keyH :: msgH :: tlenS :: expH :: _ =>
    let k := hexToBytes keyH
    let m := hexToBytes msgH
    let tlen := tlenS.toNat!
    let full := if op == "hmac_sha256" then HMAC.hmacSHA256Bytes k m else HMAC.hmacSHA512Bytes k m
    let got := bytesToHex (full.take tlen)
    let decl :=
      if op == "hmac_sha256" then "Cslib.Crypto.HMAC.hmacSHA256Bytes"
      else "Cslib.Crypto.HMAC.hmacSHA512Bytes"
    if got == expH then .ok "fips198_1_hmac"
    else .error ⟨"fips198_1_hmac", op, cid,
      "CslibFrontier/Crypto/Primitives/Hash/HMAC.lean",
      decl, if op == "hmac_sha256" then 106 else 110, expH, got⟩

  | "sp800_56c_rfc5869_hkdf" :: op :: cid :: rest =>
    if op == "hkdf_sha256_reject" || op == "hkdf_sha512_reject" then
      match rest with
      | saltH :: ikmH :: infoH :: lenS :: _ =>
        let res :=
          if op == "hkdf_sha256_reject" then
            HKDF.hkdfSHA256 (hexToBytes saltH) (hexToBytes ikmH) (hexToBytes infoH) lenS.toNat!
          else
            HKDF.hkdfSHA512 (hexToBytes saltH) (hexToBytes ikmH) (hexToBytes infoH) lenS.toNat!
        if res.isNone then .ok "sp800_56c_rfc5869_hkdf"
        else .error ⟨"sp800_56c_rfc5869_hkdf", op, cid,
          "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean", "Cslib.Crypto.HKDF.hkdfSHA256", 319,
          "none", "some"⟩
      | _ => malformedRow "sp800_56c_rfc5869_hkdf" op cid rest
    else
      match rest with
      | saltH :: ikmH :: infoH :: lenS :: expH :: passS :: _ =>
        let res :=
          if op == "hkdf_sha256" then
            HKDF.hkdfSHA256 (hexToBytes saltH) (hexToBytes ikmH) (hexToBytes infoH) lenS.toNat!
          else
            HKDF.hkdfSHA512 (hexToBytes saltH) (hexToBytes ikmH) (hexToBytes infoH) lenS.toNat!
        let got := match res with | some bs => bytesToHex bs | none => "none"
        let ok := if passS == "1" then got == expH else got != expH
        let decl :=
          if op == "hkdf_sha256" then "Cslib.Crypto.HKDF.hkdfSHA256"
          else "Cslib.Crypto.HKDF.hkdfSHA512"
        if ok then .ok "sp800_56c_rfc5869_hkdf"
        else .error ⟨"sp800_56c_rfc5869_hkdf", op, cid,
          "CslibFrontier/Crypto/Primitives/KDF/HKDF.lean",
          decl, if op == "hkdf_sha256" then 319 else 333, s!"pass={passS}:{expH}", got⟩
      | _ => malformedRow "sp800_56c_rfc5869_hkdf" op cid rest

  | "pbkdf2" :: op :: cid :: pwH :: sltH :: cS :: dklS :: expH :: _ =>
    let res := pbkdf2HMACSHA256 (hexToBytes pwH) (hexToBytes sltH) cS.toNat! dklS.toNat!
    let got := match res with | some bs => bytesToHex bs | none => "none"
    if got == expH then .ok "pbkdf2"
    else .error ⟨"pbkdf2", op, cid,
      "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean",
      "Cslib.Crypto.Protocols.Scrypt.pbkdf2HMACSHA256", 806, expH, got⟩

  | "aes_gcm_cmac" :: op :: cid :: rest =>
    if op == "aes128_gcm_encrypt" || op == "aes256_gcm_encrypt" then
      match rest with
      | keyH :: ivH :: aadH :: ptH :: ctH :: tagH :: tagBytesS :: _ =>
        let encBox : FixedBytes 16 → BoxedFB 16 :=
          if op == "aes128_gcm_encrypt" then
            runAes128Box (precompAes128 (ofBytes (hexToBytes keyH)))
          else
            runAes256Box (precompAes256 (ofBytes (hexToBytes keyH)))
        let (ct, tag) := aesGcmEncryptBox encBox
          (hexToBytes ivH) (hexToBytes aadH) (hexToBytes ptH) tagBytesS.toNat!
        let got := bytesToHex ct ++ ":" ++ bytesToHex tag
        let exp := ctH ++ ":" ++ tagH
        if got == exp then .ok "aes_gcm_cmac"
        else .error ⟨"aes_gcm_cmac", op, cid,
          "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Cipher.lean",
          "Cslib.Crypto.AES.aes128Encrypt", 721, exp, got⟩
      | _ => malformedRow "aes_gcm_cmac" op cid rest
    else if op == "aes128_gcm_decrypt" || op == "aes256_gcm_decrypt" then
      match rest with
      | keyH :: ivH :: aadH :: ptH :: ctH :: tagH :: tagBytesS :: passS :: _ =>
        let encBox : FixedBytes 16 → BoxedFB 16 :=
          if op == "aes128_gcm_decrypt" then
            runAes128Box (precompAes128 (ofBytes (hexToBytes keyH)))
          else
            runAes256Box (precompAes256 (ofBytes (hexToBytes keyH)))
        let res := aesGcmDecryptBox encBox
          (hexToBytes ivH) (hexToBytes aadH) (hexToBytes ctH) (hexToBytes tagH) tagBytesS.toNat!
        let ok := match res with
          | some pt => passS == "1" && bytesToHex pt == ptH
          | none => passS == "0"
        if ok then .ok "aes_gcm_cmac"
        else .error ⟨"aes_gcm_cmac", op, cid,
          "CslibFrontier/Crypto/Primitives/BlockCipher/AES/Cipher.lean",
          "Cslib.Crypto.AES.aes128Encrypt", 721, s!"pass={passS}:{ptH}",
          match res with | some pt => bytesToHex pt | none => "none"⟩
      | _ => malformedRow "aes_gcm_cmac" op cid rest
    else if op == "aes128_gcmsiv_encrypt" || op == "aes128_gcmsiv_decrypt" then
      evalGcmSiv fastSiv128 (declSite% aes128GcmSivCipher) (op == "aes128_gcmsiv_encrypt")
        op cid rest
    else if op == "aes256_gcmsiv_encrypt" || op == "aes256_gcmsiv_decrypt" then
      evalGcmSiv fastSiv256 (declSite% aes256GcmSivCipher) (op == "aes256_gcmsiv_encrypt")
        op cid rest
    else if op == "aes128_cmac_gen" || op == "aes256_cmac_gen" ||
        op == "aes128_cmac_ver" || op == "aes256_cmac_ver" then
      match rest with
      | keyH :: msgH :: tlenS :: macH :: passS :: _ =>
        let enc := if op.startsWith "aes128"
          then fastAes128 (ofBytes (hexToBytes keyH))
          else fastAes256 (ofBytes (hexToBytes keyH))
        let got := bytesToHex (aesCmacCompute enc (hexToBytes msgH) tlenS.toNat!)
        let ok := if passS == "1" then got == macH else got != macH
        if ok then .ok "aes_gcm_cmac"
        else .error ⟨"aes_gcm_cmac", op, cid,
          "CslibFrontier/Crypto/Computational/CMAC.lean",
          "Cslib.Crypto.PRF.cmacRpfWord", 64, s!"pass={passS}:{macH}", got⟩
      | _ => malformedRow "aes_gcm_cmac" op cid rest
    else if op == "xaes256_gcm" then
      match rest with
      | keyH :: nonceH :: aadH :: ptH :: ctH :: tagH :: passS :: _ =>
        let cipher := xaes256GcmCipher aes256BitVec aes256GcmBaseCipher
        let kBV : BitVec 256 := BitVec.ofNat 256 (os2ip (hexToBytes keyH))
        let nBV : BitVec 192 := BitVec.ofNat 192 (os2ip (hexToBytes nonceH))
        if passS == "1" then
          let (ct, tag) := cipher.encrypt kBV (hexToBytes ptH) (hexToBytes aadH) nBV
          let dec := cipher.decrypt kBV (ct, tag) (hexToBytes aadH) nBV
          let ok := bytesToHex ct == ctH && bytesToHex tag.toList == tagH &&
            dec == some (hexToBytes ptH)
          if ok then .ok "aes_gcm_cmac"
          else .error ⟨"aes_gcm_cmac", op, cid,
            "CslibFrontier/Crypto/Protocols/AEAD/XAES256GCM.lean",
            "Cslib.Crypto.Protocols.AEAD.XAES256GCM.xaes256GcmCipher", 329,
            ctH ++ ":" ++ tagH, bytesToHex ct ++ ":" ++ bytesToHex tag.toList⟩
        else
          let sealed := (hexToBytes ctH, ofBytes (hexToBytes tagH))
          let dec := cipher.decrypt kBV sealed (hexToBytes aadH) nBV
          if dec.isNone then .ok "aes_gcm_cmac"
          else .error ⟨"aes_gcm_cmac", op, cid,
            "CslibFrontier/Crypto/Protocols/AEAD/XAES256GCM.lean",
            "Cslib.Crypto.Protocols.AEAD.XAES256GCM.xaes256GcmCipher", 329, "none", "some"⟩
      | _ => malformedRow "aes_gcm_cmac" op cid rest
    else
      -- AES block modes: aes{128,256}_{ecb,cbc,cfb128,ofb,ctr}_{encrypt,decrypt}
      match op.splitOn "_", rest with
      | [bits, mode, dir], [keyH, ivH, ptH, ctH] => do
        unless ["aes128", "aes256"].contains bits &&
            ["ecb", "cbc", "cfb128", "ofb", "ctr"].contains mode &&
            ["encrypt", "decrypt"].contains dir do
          return ← malformedRow "aes_gcm_cmac" op cid rest
        let (enc, dec) :=
          if bits == "aes128" then
            let k : FixedBytes 16 := ofBytes (hexToBytes keyH)
            (fastAes128 k, fastAes128Dec k)
          else
            let k : FixedBytes 32 := ofBytes (hexToBytes keyH)
            (fastAes256 k, fastAes256Dec k)
        let inp := if dir == "encrypt" then hexToBytes ptH else hexToBytes ctH
        let exp := (if dir == "encrypt" then ctH else ptH).toLower
        let got := bytesToHex (runBlockMode mode dir enc dec (hexToBytes ivH) inp)
        if got == exp then return "aes_gcm_cmac"
        throw ⟨"aes_gcm_cmac", op, cid,
          "CslibFrontier/Crypto/Primitives/BlockCipher/Modes.lean",
          "Cslib.Crypto.cbcEncryptBlocks", 107, exp, got⟩
      | _, _ => malformedRow "aes_gcm_cmac" op cid rest

  | "sp800_90a_ctr_drbg" :: op :: cid :: prS :: entH :: persoH :: stepsEnc :: expH :: _ =>
    let got := bytesToHex (replayCtrDrbg (prS == "1") entH persoH stepsEnc)
    if got == expH then .ok "sp800_90a_ctr_drbg"
    else .error ⟨"sp800_90a_ctr_drbg", op, cid,
      "CslibFrontier/Crypto/Primitives/PRG/CtrDrbg/Basic.lean",
      "Cslib.CtrDrbg.step", 100, expH, got⟩

  | "rfc7693_blake2b" :: op :: cid :: olenS :: keyH :: inH :: expH :: _ =>
    let got := bytesToHex (blake2b olenS.toNat! (hexToBytes keyH) (hexToBytes inH))
    if got == expH then .ok "rfc7693_blake2b"
    else .error ⟨"rfc7693_blake2b", op, cid,
      "CslibFrontier/Crypto/Protocols/Argon2/BLAKE2b.lean",
      "Cslib.Crypto.Protocols.Argon2.blake2b", 367, expH, got⟩

  | "rfc9106_argon2" :: "argon2_valid_check" :: cid :: rest => do
    let bad := malformedRow "rfc9106_argon2" "argon2_valid_check" cid rest
    let [lanesS, tlenS, memS, passS, verS, expS] := rest | bad
    let some [lanes, tagLen, memKiB, passes, version] :=
      [lanesS, tlenS, memS, passS, verS].mapM String.toNat? | bad
    unless expS == "1" || expS == "0" do return ← bad
    let p : Argon2Params := { lanes, tagLen, memKiB, passes, version, variant := .argon2id }
    let ok := decide p.Valid
    let exp := expS == "1"
    if ok == exp then return "rfc9106_argon2"
    else
      let (decl, line) := declSite% Argon2Params.Valid
      throw ⟨"rfc9106_argon2", "argon2_valid_check", cid,
        "CslibFrontier/Crypto/Protocols/Argon2/Spec.lean", decl, line, toString exp, toString ok⟩

  | "rfc9106_argon2" :: op :: cid :: rest => do
    let bad := malformedRow "rfc9106_argon2" op cid rest
    let [lanesS, tlenS, memS, passS, pwH, sltH, secH, adH, expH] := rest | bad
    let some [lanes, tagLen, memKiB, passes] :=
      [lanesS, tlenS, memS, passS].mapM String.toNat? | bad
    let variant ← match op with
      | "argon2d" => pure Argon2Type.argon2d
      | "argon2i" => pure Argon2Type.argon2i
      | "argon2id" => pure Argon2Type.argon2id
      | _ => return ← bad
    unless [pwH, sltH, secH, adH, expH].all validHex do return ← bad
    let p : Argon2Params := { lanes, tagLen, memKiB, passes, version := 0x13, variant }
    let inp : Argon2Input :=
      { password := hexToBytes pwH, salt := hexToBytes sltH,
        secret := hexToBytes secH, associatedData := hexToBytes adH }
    let got := (argon2? p inp).map bytesToHex
    if got == some expH.toLower then return "rfc9106_argon2"
    let (decl, line) := declSite% argon2?
    throw ⟨"rfc9106_argon2", op, cid, "CslibFrontier/Crypto/Protocols/Argon2/Spec.lean",
      decl, line, expH, got.getD "none"⟩

  | "rfc7914_scrypt" :: "salsa20_core8" :: cid :: inH :: expH :: _ =>
    let got := bytesToHex (salsa20Core8 (hexToBytes inH))
    if got == expH then .ok "rfc7914_scrypt"
    else .error ⟨"rfc7914_scrypt", "salsa20_core8", cid,
      "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean",
      "Cslib.Crypto.Protocols.Scrypt.salsa20Core8", 367, expH, got⟩

  | "rfc7914_scrypt" :: "scrypt_valid_check" :: cid :: nS :: rS :: pS :: dkS :: expS :: _ =>
    let n := nS.toNat!
    let r := rS.toNat!
    let p := pS.toNat!
    let dk := dkS.toNat!
    let okB := decide (ValidScryptParams n r p dk)
    let exp := expS == "1"
    if okB == exp then .ok "rfc7914_scrypt"
    else .error ⟨"rfc7914_scrypt", "scrypt_valid_check", cid,
      "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean",
      "Cslib.Crypto.Protocols.Scrypt.ValidScryptParams", 831, toString exp, toString okB⟩

  | "rfc7914_scrypt" :: "scrypt_full" :: cid ::
      pwH :: sltH :: nS :: rS :: pS :: dkS :: expH :: _ =>
    let res := scrypt (hexToBytes pwH) (hexToBytes sltH)
      nS.toNat! rS.toNat! pS.toNat! dkS.toNat!
    let got := match res with | some bs => bytesToHex bs | none => "none"
    if got == expH then .ok "rfc7914_scrypt"
    else .error ⟨"rfc7914_scrypt", "scrypt_full", cid,
      "CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean",
      "Cslib.Crypto.Protocols.Scrypt.scrypt", 900, expH, got⟩

  | other =>
    .error ⟨other.headD "unknown", "parse_error", "malformed_row", "", "", 0, "valid_row",
      String.intercalate "," other⟩

-- Exercise reporting without needing a downloaded corpus or any large allocation.
-- A ciphertext shorter than the tag cannot match the requested successful decryption.
private def reportsSivFailure (bits : String) (keyBytes : Nat) (site : String × Nat) : Bool :=
  let zeros := fun n => String.ofList (List.replicate (2 * n) '0')
  let op := "aes" ++ bits ++ "_gcmsiv_decrypt"
  match evalRow ["aes_gcm_cmac", op, "short", zeros keyBytes, zeros 12, "", "", "00", "1"] with
  | .error e => (e.decl, e.line) == site && e.actual == "none"
  | .ok _ => false

#guard reportsSivFailure "128" 16 (declSite% aes128GcmSivCipher)
#guard reportsSivFailure "256" 32 (declSite% aes256GcmSivCipher)

-- A typo in the operation must not silently run OFB on an empty message.
#guard match evalRow ["aes_gcm_cmac", "aes256_gcmsiv_invalid", "typo", "", "", "", ""] with
  | .error e => e.expected == "valid_row"
  | .ok _ => false

#guard match evalRow ["rfc9106_argon2", "argon2id", "invalid", "0", "32", "32", "3",
    "", "", "", "", "00"] with
  | .error e => (e.decl, e.line) == (declSite% argon2?) && e.actual == "none"
  | .ok _ => false

end CryptoVectors.Symmetric

open CryptoVectors.Symmetric

def main (args : List String) : IO UInt32 := do
  let trace := args.contains "--trace"
  let posArgs := args.filter (· != "--trace")
  let tsvPath := posArgs.getD 0
    "vectors/symmetric.tsv"
  let outPath := posArgs.getD 1
    "results/symmetric_results.json"
  let stdout ← IO.getStdout
  let content ← IO.FS.readFile tsvPath
  let lines := content.splitOn "\n" |>.filter (fun l => !l.isEmpty)
  let mut totalRun : Nat := 0
  let mut totalPassed : Nat := 0
  let mut totalFailed : Nat := 0
  let mut suiteOrder : List String := []
  let mut suiteCounts : List (String × Nat × Nat × Nat) := []
  let mut failures : List FailureRecord := []

  let bumpSuite (sc : List (String × Nat × Nat × Nat)) (s : String) (ok : Bool) :
      List (String × Nat × Nat × Nat) :=
    match sc.find? (fun x => x.1 == s) with
    | none => (s, 1, if ok then 1 else 0, if ok then 0 else 1) :: sc
    | some _ =>
      sc.map fun (name, r, p, f) =>
        if name == s then (name, r + 1, p + (if ok then 1 else 0), f + (if ok then 0 else 1))
        else (name, r, p, f)

  for line in lines do
    let cols := (line.splitOn "\t").map fun s =>
      String.ofList (s.toList.filter (· != '\r'))
    let sname := cols.headD "unknown"
    if !suiteOrder.contains sname then
      suiteOrder := suiteOrder ++ [sname]
    totalRun := totalRun + 1
    if trace then
      let opName := cols.getD 1 ""
      let cidName := cols.getD 2 ""
      IO.println s!"[trace] start {totalRun}/{lines.length}: {sname}:{opName}:{cidName}"
      stdout.flush
    match evalRow cols with
    | .ok s =>
      totalPassed := totalPassed + 1
      suiteCounts := bumpSuite suiteCounts s true
    | .error f =>
      totalFailed := totalFailed + 1
      suiteCounts := bumpSuite suiteCounts f.suite false
      failures := failures ++ [f]
    if trace || totalRun % 100 == 0 then
      let opName := cols.getD 1 ""
      IO.println (
        s!"[SymmetricRunner] progress: {totalRun}/{lines.length} " ++
        s!"[{sname}:{opName}] (pass={totalPassed}, fail={totalFailed})")
      stdout.flush

  let suitesJson := suiteOrder.filterMap fun s =>
    suiteCounts.find? (fun x => x.1 == s) |>.map fun (name, r, p, f) =>
      s!"    \{\"suite\": \"{jsonEscape name}\", \"vectors_run\": {r}, " ++
      s!"\"vectors_passed\": {p}, \"vectors_failed\": {f}}"
  let failsJson := failures.map fun f =>
    let expS := jsonEscape (f.expected.take 96).toString
    let actS := jsonEscape (f.actual.take 96).toString
    s!"    \{\"suite\": \"{jsonEscape f.suite}\", \"op\": \"{jsonEscape f.op}\", " ++
    s!"\"case_id\": \"{jsonEscape f.caseId}\", \"file\": \"{jsonEscape f.file}\", " ++
    s!"\"decl\": \"{jsonEscape f.decl}\", \"line\": {f.line}, " ++
    s!"\"expected\": \"{expS}\", \"actual\": \"{actS}\"}"

  let jsonOut := String.intercalate "\n" [
    "{",
    "  \"runner\": \"SymmetricRunner.lean\",",
    s!"  \"suites_count\": {suiteOrder.length},",
    s!"  \"vectors_run\": {totalRun},",
    s!"  \"vectors_passed\": {totalPassed},",
    s!"  \"vectors_failed\": {totalFailed},",
    "  \"suites\": [",
    String.intercalate ",\n" suitesJson,
    "  ],",
    "  \"failures\": [",
    String.intercalate ",\n" failsJson,
    "  ]",
    "}\n"
  ]
  if let some parent := System.FilePath.parent outPath then
    IO.FS.createDirAll parent
  IO.FS.writeFile outPath jsonOut
  IO.println (
    s!"[SymmetricRunner] DONE: suites={suiteOrder.length} " ++
    s!"run={totalRun} passed={totalPassed} failed={totalFailed}")
  return 0
