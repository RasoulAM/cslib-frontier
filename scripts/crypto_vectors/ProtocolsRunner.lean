/-
NIST ACVP and IETF RFC/CFRG Compiled Lean IO Runner
Cryptographic Protocols, Curves & Wire Suites
Covers 11 suites:
 15. rfc9605_sframe        (RFC 9605 SFrame headers, rejections, CTR-HMAC, GCM, ratchet)
 16. rfc9381_ecvrf         (RFC 9381 ECVRF-EDWARDS25519-SHA512-TAI & C2SP CCTV Ed25519 vectors)
 17. rfc9380_hash_to_curve (RFC 9380 J.1.1 RO, J.1.2 NU, K.1/K.3 expand_message_xmd + >255B DST)
 18. rfc9496_ristretto255  (RFC 9496 A.1 [0]B..[15]B, A.2 invalid, A.3 MAP, A.4 SQRT_RATIO_M1)
 19. rfc9591_frost         (RFC 9591 E.1 Ed25519, E.3 ristretto255, E.4 P-256 2-of-3 Schnorr)
 20. rfc9807_opaque        (RFC 9807 C.1.2 ristretto255 & C.1.6 P256 registration + 3DH AKE)
 21. rfc9420_mls           (RFC 9420 MLS tree-math.json & key-schedule.json SHA-256/512 suites)
 22. rfc9180_hpke          (RFC 9180 HPKE P-256/X25519, SHA-256/512, AEADs, Modes 0..3)
 23. rfc9458_ohttp         (RFC 9458 App A req/resp & Chunked OHTTP + truncation rejection)
 24. rfc9497_oprf          (RFC 9497 A.1 ristretto255-SHA512 & A.3 P256-SHA256 OPRF/VOPRF/POPRF)
 25. rfc9578_privacy_pass  (RFC 9578 App A.1 TVs 1-5 wire codecs + FastP256 VOPRF issuance)
Zero `native_decide`, zero `sorry`, zero custom axioms.
-/

import CslibFrontier.Crypto.Primitives.Hash.SHA2
import CslibFrontier.Crypto.Primitives.Hash.HMAC
import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305
import CslibFrontier.Crypto.Primitives.ByteString.Ascii
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
import CslibFrontier.Crypto.Primitives.ByteString.Xor
import CslibFrontier.Crypto.Primitives.Curves.Curve25519
import CslibFrontier.Crypto.Primitives.Curves.Ed25519
import CslibFrontier.Crypto.Primitives.Curves.Ristretto255
import CslibFrontier.Crypto.Primitives.Curves.P256
import CslibFrontier.Crypto.Primitives.Curves.HashToCurve
import CslibFrontier.Crypto.Protocols.AEAD.Committing.Polyval
import CslibFrontier.Crypto.Protocols.SFrame.Spec
import CslibFrontier.Crypto.Protocols.ECVRF.Spec
import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy
import CslibFrontier.Crypto.Protocols.FROST
import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Protocol
import CslibFrontier.Crypto.Protocols.Messaging.MLS
import CslibFrontier.Crypto.Protocols.HPKE.Spec
import CslibFrontier.Crypto.Protocols.OHTTP.Chunked
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
import CslibFrontier.Crypto.Protocols.PrivacyPass.Spec

open Cslib Cslib.Crypto
open Cslib.Crypto.Protocols.AEAD.Committing
open Cslib.Crypto.Protocols.OPRF Cslib.Crypto.Protocols.OPRF.RFC9497
open Cslib.Crypto.Protocols.HPKE (HPKEContext HPKEState)

namespace CryptoVectors.Protocols

/-! ### 0. Hex, Strict `FixedBytes`, and AES-GCM / ChaCha20-Poly1305 `NonceCipher` Helpers -/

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

structure BoxedFB (n : Nat) where
  arr : Array Byte
  size_eq : arr.size = n

@[noinline] def mkBoxedFB {n : Nat} (b : FixedBytes n) : BoxedFB n :=
  ⟨Array.ofFn b, Array.size_ofFn⟩

def BoxedFB.toFB {n : Nat} (x : BoxedFB n) : FixedBytes n :=
  fun i => x.arr[i.val]'(by rw [x.size_eq]; exact i.isLt)

def ofBytes {n : Nat} (xs : List Byte) : FixedBytes n :=
  let arr := xs.toArray
  fun i => arr.getD i.val 0

@[noinline] def precompAes128 (k : FixedBytes 16) : List AES.AESState :=
  AES.aes128ExpandKey (mkBoxedFB k).toFB

@[noinline] def runAes128Box (rks : List AES.AESState) (x : FixedBytes 16) : BoxedFB 16 :=
  let xb := (mkBoxedFB x).toFB
  match rks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10] =>
    mkBoxedFB (AES.aesEncryptWithKeys k0 [k1, k2, k3, k4, k5, k6, k7, k8, k9] k10
      (AES.AESState.ofFixedBytes xb)).toFixedBytes
  | _ => mkBoxedFB xb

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

def flipByteAt (idx : Nat) (xs : List Byte) : List Byte :=
  xs.mapIdx fun i b =>
    if i == idx then ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩ else b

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

def aesGcmSeal96 (encBox : FixedBytes 16 → BoxedFB 16) (nonce aad pt : List Byte) : List Byte :=
  let hKey := encBox (ofBytes [])
  let j0 := mkBoxedFB (ofBytes (nonce ++ (natToFixedBytesBE 4 1).toList))
  let ct := gcmGctrBox encBox j0 pt
  let s := ghashViaPolyvalBox hKey.toFB (gcmHashBlocks aad ct)
  let eJ0 := encBox j0.toFB
  let tag := (mkBoxedFB (xorFixedBytes s.toFB eJ0.toFB)).arr.toList
  ct ++ tag

def aesGcmOpen96 (encBox : FixedBytes 16 → BoxedFB 16) (nonce aad ctWithTag : List Byte) :
    Option (List Byte) :=
  if ctWithTag.length < 16 then none
  else
    let bodyLen := ctWithTag.length - 16
    let ct := ctWithTag.take bodyLen
    let tag := ctWithTag.drop bodyLen
    let hKey := encBox (ofBytes [])
    let j0 := mkBoxedFB (ofBytes (nonce ++ (natToFixedBytesBE 4 1).toList))
    let s := ghashViaPolyvalBox hKey.toFB (gcmHashBlocks aad ct)
    let eJ0 := encBox j0.toFB
    let expected := (mkBoxedFB (xorFixedBytes s.toFB eJ0.toFB)).arr.toList
    if expected == tag then some (gcmGctrBox encBox j0 ct) else none

def aes128GcmNonceCipher :
    NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  encrypt k pt aad nonce := aesGcmSeal96 (runAes128Box (precompAes128 (ofBytes k))) nonce aad pt
  decrypt k ct aad nonce := aesGcmOpen96 (runAes128Box (precompAes128 (ofBytes k))) nonce aad ct

def aes256GcmNonceCipher :
    NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  encrypt k pt aad nonce := aesGcmSeal96 (runAes256Box (precompAes256 (ofBytes k))) nonce aad pt
  decrypt k ct aad nonce := aesGcmOpen96 (runAes256Box (precompAes256 (ofBytes k))) nonce aad ct

def chacha20Poly1305NonceCipher :
    NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  encrypt k pt aad nonce :=
    let s := ChaCha20Poly1305.chacha20Poly1305Seal (ofBytes k) (ofBytes nonce) aad pt
    s.ciphertext ++ s.tag.toList
  decrypt k ct aad nonce :=
    if ct.length < 16 then none
    else
      let bodyLen := ct.length - 16
      ChaCha20Poly1305.chacha20Poly1305Open (ofBytes k) (ofBytes nonce) aad
        ⟨ct.take bodyLen, ofBytes (ct.drop bodyLen)⟩

def dummyNonceCipher :
    NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  encrypt _ pt _ _ := pt
  decrypt _ ct _ _ := some ct

/-! ### 1. Fast Word-Backed Prime-Order Group Adapter (`FastElem`)
Executes `AddCommGroup` and `Module (ZMod (F.order d))` in `O(log q)` binary double-and-add via
`F.add` and `F.smul` on `List Bool` words, with zero `sorry` and zero unary `nsmulRec`. -/

@[ext] structure FastElem (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) where
  bits : List Bool
  valid : F.isElem (d, bits) = true

namespace FastElem

variable {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}

instance : DecidableEq (FastElem F d) :=
  fun a b => decidable_of_iff (a.bits = b.bits) ⟨FastElem.ext, congrArg FastElem.bits⟩

def ofCarrier (c : F.Carrier d) : FastElem F d :=
  ⟨F.encode d c, F.isElem_encode d c⟩

def toCarrier (x : FastElem F d) : F.Carrier d :=
  (F.decode d x.bits).get (by simpa only [DecodablePrimeOrderGroupFamily.isElem] using x.valid)

theorem toCarrier_ofCarrier (c : F.Carrier d) : (ofCarrier c : FastElem F d).toCarrier = c := by
  simp [ofCarrier, toCarrier, F.decode_encode]

theorem ofCarrier_toCarrier (x : FastElem F d) : ofCarrier x.toCarrier = x := by
  apply FastElem.ext
  dsimp only [ofCarrier, toCarrier]
  exact (F.encode_eq_of_decode_eq_some (Option.some_get _).symm).symm

theorem toCarrier_inj : Function.Injective (toCarrier (F := F) (d := d)) := by
  intro x y h
  rw [← ofCarrier_toCarrier x, ← ofCarrier_toCarrier y, h]

theorem bits_eq_encode_toCarrier (x : FastElem F d) : x.bits = F.encode d x.toCarrier :=
  (congrArg FastElem.bits (ofCarrier_toCarrier x)).symm

theorem isElem_add (x y : FastElem F d) :
    F.isElem (d, F.add (d, x.bits, y.bits)) = true := by
  rw [bits_eq_encode_toCarrier x, bits_eq_encode_toCarrier y, F.add_encode]
  exact F.isElem_encode d _

theorem isElem_smul (k : Nat) (x : FastElem F d) :
    F.isElem (d, F.smul (d, k % F.order d, x.bits)) = true := by
  rw [bits_eq_encode_toCarrier x, F.smul_encode]
  exact F.isElem_encode d _

def fastAdd (x y : FastElem F d) : FastElem F d :=
  ⟨F.add (d, x.bits, y.bits), isElem_add x y⟩

def fastSmulNat (k : Nat) (x : FastElem F d) : FastElem F d :=
  ⟨F.smul (d, k % F.order d, x.bits), isElem_smul k x⟩

def fastNeg (x : FastElem F d) : FastElem F d :=
  fastSmulNat (F.order d - 1) x

def fastZsmul (z : Int) (x : FastElem F d) : FastElem F d :=
  match z with
  | Int.ofNat n => fastSmulNat n x
  | Int.negSucc n => fastNeg (fastSmulNat (n + 1) x)

theorem toCarrier_fastAdd (x y : FastElem F d) :
    (fastAdd x y).toCarrier = x.toCarrier + y.toCarrier := by
  apply F.encode_injective d
  rw [← bits_eq_encode_toCarrier]
  dsimp only [fastAdd]
  rw [bits_eq_encode_toCarrier x, bits_eq_encode_toCarrier y, F.add_encode]

theorem toCarrier_fastSmulNat (k : Nat) (x : FastElem F d) :
    (fastSmulNat k x).toCarrier = ((k : ZMod (F.order d)) • x.toCarrier) := by
  apply F.encode_injective d
  rw [← bits_eq_encode_toCarrier]
  dsimp only [fastSmulNat]
  rw [bits_eq_encode_toCarrier x, F.smul_encode, ZMod.natCast_mod]

theorem toCarrier_fastNeg (x : FastElem F d) :
    (fastNeg x).toCarrier = -x.toCarrier := by
  rw [fastNeg, toCarrier_fastSmulNat]
  have h1 : ((F.order d - 1 : Nat) : ZMod (F.order d)) = -1 := by
    rw [Nat.cast_sub (F.prime_order d).one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [h1, neg_one_smul]

instance : Zero (FastElem F d) := ⟨ofCarrier 0⟩
instance : Add (FastElem F d) := ⟨fastAdd⟩
instance : Neg (FastElem F d) := ⟨fastNeg⟩
instance : Sub (FastElem F d) := ⟨fun x y => fastAdd x (fastNeg y)⟩

theorem toCarrier_zero : (0 : FastElem F d).toCarrier = 0 := toCarrier_ofCarrier 0
theorem toCarrier_add (x y : FastElem F d) : (x + y).toCarrier = x.toCarrier + y.toCarrier :=
  toCarrier_fastAdd x y

instance : AddCommGroup (FastElem F d) where
  add := fastAdd
  zero := ofCarrier 0
  neg := fastNeg
  sub x y := fastAdd x (fastNeg y)
  nsmul := fastSmulNat
  zsmul := fastZsmul
  add_assoc a b c := toCarrier_inj (by
    change (fastAdd (fastAdd a b) c).toCarrier = (fastAdd a (fastAdd b c)).toCarrier
    simp only [toCarrier_fastAdd, add_assoc])
  zero_add a := toCarrier_inj (by
    change (fastAdd (ofCarrier 0) a).toCarrier = a.toCarrier
    simp only [toCarrier_fastAdd, toCarrier_ofCarrier, zero_add])
  add_zero a := toCarrier_inj (by
    change (fastAdd a (ofCarrier 0)).toCarrier = a.toCarrier
    simp only [toCarrier_fastAdd, toCarrier_ofCarrier, add_zero])
  add_comm a b := toCarrier_inj (by
    change (fastAdd a b).toCarrier = (fastAdd b a).toCarrier
    simp only [toCarrier_fastAdd, add_comm])
  neg_add_cancel a := toCarrier_inj (by
    change (fastAdd (fastNeg a) a).toCarrier = (ofCarrier 0).toCarrier
    simp only [toCarrier_fastAdd, toCarrier_fastNeg, toCarrier_ofCarrier, neg_add_cancel])
  sub_eq_add_neg _ _ := rfl
  nsmul_zero a := toCarrier_inj (by
    change (fastSmulNat 0 a).toCarrier = (ofCarrier 0).toCarrier
    simp only [toCarrier_fastSmulNat, toCarrier_ofCarrier, Nat.cast_zero, zero_smul])
  nsmul_succ n a := toCarrier_inj (by
    change (fastSmulNat (n + 1) a).toCarrier = (fastAdd (fastSmulNat n a) a).toCarrier
    simp only [toCarrier_fastSmulNat, toCarrier_fastAdd, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul])
  zsmul_zero' a := toCarrier_inj (by
    change (fastSmulNat 0 a).toCarrier = (ofCarrier 0).toCarrier
    simp only [toCarrier_fastSmulNat, toCarrier_ofCarrier, Nat.cast_zero, zero_smul])
  zsmul_succ' n a := toCarrier_inj (by
    change (fastSmulNat (n.succ) a).toCarrier = (fastAdd (fastSmulNat n a) a).toCarrier
    simp only [toCarrier_fastSmulNat, toCarrier_fastAdd, Nat.succ_eq_add_one, Nat.cast_add,
      Nat.cast_one, add_smul, one_smul])
  zsmul_neg' _ _ := rfl

instance : SMul (ZMod (F.order d)) (FastElem F d) :=
  ⟨fun c x => fastSmulNat c.val x⟩

theorem toCarrier_zmodSmul (c : ZMod (F.order d)) (x : FastElem F d) :
    (c • x).toCarrier = c • x.toCarrier := by
  change (fastSmulNat c.val x).toCarrier = c • x.toCarrier
  rw [toCarrier_fastSmulNat, ZMod.natCast_zmod_val]

instance : Module (ZMod (F.order d)) (FastElem F d) where
  one_smul x := toCarrier_inj (by rw [toCarrier_zmodSmul, one_smul])
  mul_smul a b x := toCarrier_inj (by simp only [toCarrier_zmodSmul, mul_smul])
  smul_zero a := toCarrier_inj (by rw [toCarrier_zmodSmul, toCarrier_zero, smul_zero])
  smul_add a x y := toCarrier_inj (by simp only [toCarrier_zmodSmul, toCarrier_add, smul_add])
  add_smul a b x := toCarrier_inj (by simp only [toCarrier_zmodSmul, toCarrier_add, add_smul])
  zero_smul x := toCarrier_inj (by rw [toCarrier_zmodSmul, zero_smul, toCarrier_zero])

def gen (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : FastElem F d :=
  ofCarrier (F.generator d)

end FastElem

abbrev p256Desc : P256.p256DecodableGroupFamily.Desc := ()
abbrev r255Desc : Cslib.Crypto.ristretto255DecodableGroupFamily.Desc := ()

abbrev FastP256 := FastElem P256.p256DecodableGroupFamily p256Desc
abbrev FastR255 := FastElem Cslib.Crypto.ristretto255DecodableGroupFamily r255Desc

instance : SMul (ZMod P256.p256N) FastP256 :=
  inferInstanceAs (SMul (ZMod (P256.p256DecodableGroupFamily.order p256Desc)) FastP256)

instance : Module (ZMod P256.p256N) FastP256 :=
  inferInstanceAs (Module (ZMod (P256.p256DecodableGroupFamily.order p256Desc)) FastP256)

instance : SMul (ZMod Ed25519.ell25519) FastR255 :=
  inferInstanceAs
    (SMul (ZMod (Cslib.Crypto.ristretto255DecodableGroupFamily.order r255Desc)) FastR255)

instance : Module (ZMod Ed25519.ell25519) FastR255 :=
  inferInstanceAs
    (Module (ZMod (Cslib.Crypto.ristretto255DecodableGroupFamily.order r255Desc)) FastR255)

instance : Fact (Nat.Prime P256.p256N) := ⟨P256.p256N_prime⟩
instance : Fact (Nat.Prime Ed25519.ell25519) := ⟨Ed25519.ell25519_prime⟩

def fastP256Gen : FastP256 := FastElem.gen P256.p256DecodableGroupFamily p256Desc
def fastR255Gen : FastR255 := FastElem.gen Cslib.Crypto.ristretto255DecodableGroupFamily r255Desc

def encodeFastP256Comp (x : FastP256) : List Byte :=
  P256.encodeCompressed x.toCarrier.val

def encodeFastP256Uncomp (x : FastP256) : List Byte :=
  P256.encodeUncompressed x.toCarrier.val

def decodeFastP256SEC1 (bs : List Byte) : Option FastP256 :=
  (P256.decodeSEC1 bs).map fun P => FastElem.ofCarrier ⟨P, P256.mem_zmultiples_G P⟩

def decodeFastP256Uncomp (bs : List Byte) : Option FastP256 :=
  (P256.decodeSEC1 bs).bind fun P =>
    if bs = P256.encodeUncompressed P then
      some (FastElem.ofCarrier ⟨P, P256.mem_zmultiples_G P⟩)
    else none

theorem decodeFastP256Uncomp_encode (x : FastP256) :
    decodeFastP256Uncomp (encodeFastP256Uncomp x) = some x := by
  dsimp only [decodeFastP256Uncomp, encodeFastP256Uncomp]
  rw [P256.decodeSEC1_encodeUncompressed x.toCarrier.val, Option.bind_some]
  simp only [↓reduceIte]
  exact congrArg some (FastElem.ofCarrier_toCarrier x)

theorem encodeFastP256Uncomp_of_decode (bs : List Byte) (x : FastP256)
    (h : decodeFastP256Uncomp bs = some x) :
    encodeFastP256Uncomp x = bs := by
  dsimp only [decodeFastP256Uncomp] at h
  cases hdec : P256.decodeSEC1 bs with
  | none =>
    rw [hdec, Option.bind_none] at h
    cases h
  | some P =>
    rw [hdec, Option.bind_some] at h
    split_ifs at h with heq
    cases h
    have htc :
        (FastElem.ofCarrier (F := P256.p256DecodableGroupFamily) (d := p256Desc)
          ⟨P, P256.mem_zmultiples_G P⟩).toCarrier =
        (⟨P, P256.mem_zmultiples_G P⟩ : P256.p256DecodableGroupFamily.Carrier p256Desc) :=
      FastElem.toCarrier_ofCarrier _
    exact (congrArg (fun c => P256.encodeUncompressed c.val) htc).trans heq.symm

def encodeFastR255 (x : FastR255) : List Byte :=
  Ristretto255.encode x.toCarrier

def decodeFastR255 (bs : List Byte) : Option FastR255 :=
  (Ristretto255.decode bs).map FastElem.ofCarrier

def mkUnitModDefault (q : Nat) [Fact (Nat.Prime q)] (n : Nat) (_ : 1 < q) : (ZMod q)ˣ :=
  if h : (n : ZMod q) ≠ 0 then Units.mk0 (n : ZMod q) h
  else Units.mk0 (1 : ZMod q) one_ne_zero

/-! ### 2. RFC 9496 §4.3.4 `ristretto255_from_uniform_bytes` (`MAP`) -/

def sqrtAdMinusOneNat : Nat :=
  25063068953384623474111414158702152701244531502492656460079210482610430750235
def oneMinusDSqNat : Nat :=
  1159843021668779879193775521855586647937357759715417654439879720876111806838
def dMinusOneSqNat : Nat :=
  40440834346308536858101042469323190826248399146238708352240133220865137265952

def ristrettoMapOne (b32 : List Byte) : Ed25519.ExtPoint :=
  let r0 := (bytesToNatLE b32 % (2 ^ 255)) % Curve25519.p25519
  let r := Curve25519.fpMul Ed25519.sqrtMinusOneNat (Curve25519.fpSq r0)
  let u := Curve25519.fpMul (Curve25519.fpAdd r 1) oneMinusDSqNat
  let minus1 := Curve25519.fpSub 0 1
  let v := Curve25519.fpMul (Curve25519.fpSub minus1 (Curve25519.fpMul Ed25519.d25519Nat r))
    (Curve25519.fpAdd r Ed25519.d25519Nat)
  let (wasSq, s0) := Ristretto255.sqrtRatioM1Nat u v
  let sPrime := Curve25519.fpSub 0 (Ristretto255.fpAbsNat (Curve25519.fpMul s0 r0))
  let s := if wasSq then s0 else sPrime
  let c := if wasSq then minus1 else r
  let capN := Curve25519.fpSub
    (Curve25519.fpMul (Curve25519.fpMul c (Curve25519.fpSub r 1)) dMinusOneSqNat) v
  let w0 := Curve25519.fpMul 2 (Curve25519.fpMul s v)
  let w1 := Curve25519.fpMul capN sqrtAdMinusOneNat
  let sSq := Curve25519.fpSq s
  let w2 := Curve25519.fpSub 1 sSq
  let w3 := Curve25519.fpAdd 1 sSq
  ⟨Curve25519.fpMul w0 w3, Curve25519.fpMul w2 w1,
   Curve25519.fpMul w1 w3, Curve25519.fpMul w0 w2⟩

def ristrettoFromUniformBytesRaw (b64 : List Byte) : List Byte :=
  let e1 := ristrettoMapOne (b64.take 32)
  let e2 := ristrettoMapOne ((b64.drop 32).take 32)
  natToBytesLE 32 (Ristretto255.encodeExtNat (Ed25519.extAdd e1 e2))

/-! ### 3. RFC 9591 FROST Helpers (`Ed25519`, `ristretto255`, `P-256`) -/

def ed25519EncodeScalar (k : Nat) : List Byte :=
  Protocols.EdDSABUFF.encodeExtPoint
    (Ed25519.extScalarMulBits 253 (k % Ed25519.ell25519) Ed25519.extBasePoint)

def evalFrostRow (suiteTag : String) (cols : List String) : Bool :=
  match cols with
  | [skH, pkH, a1H, s1H, s2H, s3H, d1H, e1H, d1cH, e1cH, d3H, e3H, d3cH, e3cH,
      bf1H, bf3H, msgH, z1H, z3H, sigH] =>
    let msg := hexToBytes msgH
    if suiteTag == "frost_p256" then
      let q := P256.p256N
      let pNat (h : String) : ZMod q := (os2ip (hexToBytes h) : ZMod q)
      let sk := pNat skH; let a1 := pNat a1H
      let s1 := pNat s1H; let s2 := pNat s2H; let s3 := pNat s3H
      let sh1 : ZMod q := sk + 1 * a1
      let sh2 : ZMod q := sk + 2 * a1
      let sh3 : ZMod q := sk + 3 * a1
      let lam1 : ZMod q := ((1 : ZMod q) - 3)⁻¹ * (-(3 : ZMod q))
      let lam3 : ZMod q := ((3 : ZMod q) - 1)⁻¹ * (-(1 : ZMod q))
      let np1 : Protocols.FROST.NoncePair q := ⟨pNat d1H, pNat e1H⟩
      let np3 : Protocols.FROST.NoncePair q := ⟨pNat d3H, pNat e3H⟩
      let cp1 := Protocols.FROST.commitNonces fastP256Gen np1
      let cp3 := Protocols.FROST.commitNonces fastP256Gen np3
      let dstPfx := asciiBytes "FROST-P256-SHA256-v1"
      let h4 := SHA2.sha256Bytes (dstPfx ++ asciiBytes "msg" ++ msg)
      let encCommits :=
        (i2osp 32 1).getD [] ++ encodeFastP256Comp cp1.D ++ encodeFastP256Comp cp1.E ++
        (i2osp 32 3).getD [] ++ encodeFastP256Comp cp3.D ++ encodeFastP256Comp cp3.E
      let h5 := SHA2.sha256Bytes (dstPfx ++ asciiBytes "com" ++ encCommits)
      let h2s (dst inp : List Byte) : ZMod q :=
        let xs :=
          (HashToCurve.hashToFieldPrime
            HashToCurve.expandMessageXmdSHA256 q 48 dst inp 1).getD []
        (xs.getD 0 0 : ZMod q)
      let pk := sk • fastP256Gen
      let pkBytes := encodeFastP256Comp pk
      let rho1 := h2s (dstPfx ++ asciiBytes "rho") (pkBytes ++ h4 ++ h5 ++ (i2osp 32 1).getD [])
      let rho3 := h2s (dstPfx ++ asciiBytes "rho") (pkBytes ++ h4 ++ h5 ++ (i2osp 32 3).getD [])
      let quorum : Finset (Fin 3) := {0, 2}
      let commits : Fin 3 → Protocols.FROST.CommitPair FastP256
        | 0 => cp1 | 1 => ⟨0, 0⟩ | 2 => cp3
      let rhos : Fin 3 → ZMod q
        | 0 => rho1 | 1 => 0 | 2 => rho3
      let grpR := Protocols.FROST.groupCommit quorum commits rhos
      let h2Fn (R P : FastP256) (m : List Byte) : ZMod q :=
        h2s (dstPfx ++ asciiBytes "chal") (encodeFastP256Comp R ++ encodeFastP256Comp P ++ m)
      let c := h2Fn grpR pk msg
      let z1 := Protocols.FROST.partialSign np1 rho1 lam1 s1 c
      let z3 := Protocols.FROST.partialSign np3 rho3 lam3 s3 c
      let shares : Fin 3 → ZMod q | 0 => z1 | 1 => 0 | 2 => z3
      let aggSig := Protocols.FROST.aggregate quorum grpR shares
      let sigBytes := encodeFastP256Comp aggSig.R ++ (i2osp 32 aggSig.z.val).getD []
      decide (sh1 = s1 ∧ sh2 = s2 ∧ sh3 = s3) &&
      bytesToHex pkBytes == pkH &&
      bytesToHex (encodeFastP256Comp cp1.D) == d1cH &&
      bytesToHex (encodeFastP256Comp cp1.E) == e1cH &&
      bytesToHex (encodeFastP256Comp cp3.D) == d3cH &&
      bytesToHex (encodeFastP256Comp cp3.E) == e3cH &&
      decide (rho1 = pNat bf1H ∧ rho3 = pNat bf3H ∧ z1 = pNat z1H ∧ z3 = pNat z3H) &&
      decide (Protocols.FROST.verifyShare fastP256Gen cp1 rho1 lam1 c (s1 • fastP256Gen) z1) &&
      decide (Protocols.FROST.verifyShare fastP256Gen cp3 rho3 lam3 c (s3 • fastP256Gen) z3) &&
      !decide (Protocols.FROST.verifyShare
        fastP256Gen cp1 rho1 lam1 c (s1 • fastP256Gen) (z1 + 1)) &&
      decide (Protocols.FROST.verify fastP256Gen h2Fn pk msg aggSig) &&
      !decide (Protocols.FROST.verify fastP256Gen h2Fn pk msg ⟨aggSig.R, aggSig.z + 1⟩) &&
      bytesToHex sigBytes == sigH
    else if suiteTag == "frost_ristretto255" then
      let q := Ed25519.ell25519
      let pNat (h : String) : ZMod q := (bytesToNatLE (hexToBytes h) : ZMod q)
      let sk := pNat skH; let a1 := pNat a1H
      let s1 := pNat s1H; let s2 := pNat s2H; let s3 := pNat s3H
      let sh1 : ZMod q := sk + 1 * a1
      let sh2 : ZMod q := sk + 2 * a1
      let sh3 : ZMod q := sk + 3 * a1
      let lam1 : ZMod q := ((1 : ZMod q) - 3)⁻¹ * (-(3 : ZMod q))
      let lam3 : ZMod q := ((3 : ZMod q) - 1)⁻¹ * (-(1 : ZMod q))
      let np1 : Protocols.FROST.NoncePair q := ⟨pNat d1H, pNat e1H⟩
      let np3 : Protocols.FROST.NoncePair q := ⟨pNat d3H, pNat e3H⟩
      let cp1 := Protocols.FROST.commitNonces fastR255Gen np1
      let cp3 := Protocols.FROST.commitNonces fastR255Gen np3
      let dstPfx := asciiBytes "FROST-RISTRETTO255-SHA512-v1"
      let h4 := SHA2.sha512Bytes (dstPfx ++ asciiBytes "msg" ++ msg)
      let encCommits := natToBytesLE 32 1 ++ encodeFastR255 cp1.D ++ encodeFastR255 cp1.E ++
        natToBytesLE 32 3 ++ encodeFastR255 cp3.D ++ encodeFastR255 cp3.E
      let h5 := SHA2.sha512Bytes (dstPfx ++ asciiBytes "com" ++ encCommits)
      let h512Mod (inp : List Byte) : ZMod q := (bytesToNatLE (SHA2.sha512Bytes inp) : ZMod q)
      let pk := sk • fastR255Gen
      let pkBytes := encodeFastR255 pk
      let rho1 := h512Mod (dstPfx ++ asciiBytes "rho" ++ pkBytes ++ h4 ++ h5 ++ natToBytesLE 32 1)
      let rho3 := h512Mod (dstPfx ++ asciiBytes "rho" ++ pkBytes ++ h4 ++ h5 ++ natToBytesLE 32 3)
      let quorum : Finset (Fin 3) := {0, 2}
      let commits : Fin 3 → Protocols.FROST.CommitPair FastR255
        | 0 => cp1 | 1 => ⟨0, 0⟩ | 2 => cp3
      let rhos : Fin 3 → ZMod q
        | 0 => rho1 | 1 => 0 | 2 => rho3
      let grpR := Protocols.FROST.groupCommit quorum commits rhos
      let h2Fn (R P : FastR255) (m : List Byte) : ZMod q :=
        h512Mod (dstPfx ++ asciiBytes "chal" ++ encodeFastR255 R ++ encodeFastR255 P ++ m)
      let c := h2Fn grpR pk msg
      let z1 := Protocols.FROST.partialSign np1 rho1 lam1 s1 c
      let z3 := Protocols.FROST.partialSign np3 rho3 lam3 s3 c
      let shares : Fin 3 → ZMod q | 0 => z1 | 1 => 0 | 2 => z3
      let aggSig := Protocols.FROST.aggregate quorum grpR shares
      let sigBytes := encodeFastR255 aggSig.R ++ natToBytesLE 32 aggSig.z.val
      decide (sh1 = s1 ∧ sh2 = s2 ∧ sh3 = s3) &&
      bytesToHex pkBytes == pkH &&
      bytesToHex (encodeFastR255 cp1.D) == d1cH &&
      bytesToHex (encodeFastR255 cp1.E) == e1cH &&
      bytesToHex (encodeFastR255 cp3.D) == d3cH &&
      bytesToHex (encodeFastR255 cp3.E) == e3cH &&
      decide (rho1 = pNat bf1H ∧ rho3 = pNat bf3H ∧ z1 = pNat z1H ∧ z3 = pNat z3H) &&
      decide (Protocols.FROST.verifyShare fastR255Gen cp1 rho1 lam1 c (s1 • fastR255Gen) z1) &&
      decide (Protocols.FROST.verifyShare fastR255Gen cp3 rho3 lam3 c (s3 • fastR255Gen) z3) &&
      !decide (Protocols.FROST.verifyShare
        fastR255Gen cp1 rho1 lam1 c (s1 • fastR255Gen) (z1 + 1)) &&
      decide (Protocols.FROST.verify fastR255Gen h2Fn pk msg aggSig) &&
      !decide (Protocols.FROST.verify fastR255Gen h2Fn pk msg ⟨aggSig.R, aggSig.z + 1⟩) &&
      bytesToHex sigBytes == sigH
    else
      -- frost_ed25519 (RFC 9591 Appendix E.1 + RFC 8032 Ed25519.verify / EdDSABUFF.verifyStrict)
      let q := Ed25519.ell25519
      let g1 : ZMod q := 1
      let pNat (h : String) : ZMod q := (bytesToNatLE (hexToBytes h) : ZMod q)
      let sk := pNat skH; let a1 := pNat a1H
      let s1 := pNat s1H; let s2 := pNat s2H; let s3 := pNat s3H
      let sh1 : ZMod q := sk + 1 * a1
      let sh2 : ZMod q := sk + 2 * a1
      let sh3 : ZMod q := sk + 3 * a1
      let lam1 : ZMod q := ((1 : ZMod q) - 3)⁻¹ * (-(3 : ZMod q))
      let lam3 : ZMod q := ((3 : ZMod q) - 1)⁻¹ * (-(1 : ZMod q))
      let np1 : Protocols.FROST.NoncePair q := ⟨pNat d1H, pNat e1H⟩
      let np3 : Protocols.FROST.NoncePair q := ⟨pNat d3H, pNat e3H⟩
      let cp1 := Protocols.FROST.commitNonces g1 np1
      let cp3 := Protocols.FROST.commitNonces g1 np3
      let dstPfx := asciiBytes "FROST-ED25519-SHA512-v1"
      let h4 := SHA2.sha512Bytes (dstPfx ++ asciiBytes "msg" ++ msg)
      let encG (x : ZMod q) : List Byte := ed25519EncodeScalar x.val
      let encCommits := natToBytesLE 32 1 ++ encG cp1.D ++ encG cp1.E ++
        natToBytesLE 32 3 ++ encG cp3.D ++ encG cp3.E
      let h5 := SHA2.sha512Bytes (dstPfx ++ asciiBytes "com" ++ encCommits)
      let h512Mod (inp : List Byte) : ZMod q := (bytesToNatLE (SHA2.sha512Bytes inp) : ZMod q)
      let pkBytes := encG sk
      let rho1 := h512Mod (dstPfx ++ asciiBytes "rho" ++ pkBytes ++ h4 ++ h5 ++ natToBytesLE 32 1)
      let rho3 := h512Mod (dstPfx ++ asciiBytes "rho" ++ pkBytes ++ h4 ++ h5 ++ natToBytesLE 32 3)
      let quorum : Finset (Fin 3) := {0, 2}
      let commits : Fin 3 → Protocols.FROST.CommitPair (ZMod q)
        | 0 => cp1 | 1 => ⟨0, 0⟩ | 2 => cp3
      let rhos : Fin 3 → ZMod q
        | 0 => rho1 | 1 => 0 | 2 => rho3
      let grpR := Protocols.FROST.groupCommit quorum commits rhos
      -- RFC 9591 §6.1: H2 omits context prefix for Ed25519 compatibility
      let h2Fn (R P : ZMod q) (m : List Byte) : ZMod q :=
        h512Mod (encG R ++ encG P ++ m)
      let c := h2Fn grpR sk msg
      let z1 := Protocols.FROST.partialSign np1 rho1 lam1 s1 c
      let z3 := Protocols.FROST.partialSign np3 rho3 lam3 s3 c
      let shares : Fin 3 → ZMod q | 0 => z1 | 1 => 0 | 2 => z3
      let aggSig := Protocols.FROST.aggregate quorum grpR shares
      let sigBytes := encG aggSig.R ++ natToBytesLE 32 aggSig.z.val
      decide (sh1 = s1 ∧ sh2 = s2 ∧ sh3 = s3) &&
      bytesToHex pkBytes == pkH &&
      bytesToHex (encG cp1.D) == d1cH &&
      bytesToHex (encG cp1.E) == e1cH &&
      bytesToHex (encG cp3.D) == d3cH &&
      bytesToHex (encG cp3.E) == e3cH &&
      decide (rho1 = pNat bf1H ∧ rho3 = pNat bf3H ∧ z1 = pNat z1H ∧ z3 = pNat z3H) &&
      decide (Protocols.FROST.verifyShare g1 cp1 rho1 lam1 c (s1 • g1) z1) &&
      decide (Protocols.FROST.verifyShare g1 cp3 rho3 lam3 c (s3 • g1) z3) &&
      !decide (Protocols.FROST.verifyShare g1 cp1 rho1 lam1 c (s1 • g1) (z1 + 1)) &&
      decide (Protocols.FROST.verify g1 h2Fn sk msg aggSig) &&
      bytesToHex sigBytes == sigH &&
      Ed25519.verify pkBytes msg sigBytes &&
      Protocols.EdDSABUFF.verifyCofactorless pkBytes msg sigBytes &&
      Protocols.EdDSABUFF.verifyStrict pkBytes msg sigBytes &&
      !Ed25519.verify pkBytes msg (flipByteAt 0 sigBytes)
  | _ => false

/-! ### 4. RFC 9807 OPAQUE Wire Instantiation (`ristretto255-SHA512` & `P256-SHA256`) -/

@[ext] structure MaskBytes (n : Nat) where
  data : List Byte
  length_eq : data.length = n

instance {n : Nat} : DecidableEq (MaskBytes n) :=
  fun a b => decidable_of_iff (a.data = b.data) ⟨MaskBytes.ext, congrArg MaskBytes.data⟩

theorem xorBytes_zero_right_len {n : Nat} {xs : List Byte} (h : xs.length = n) :
    xorBytes xs (List.replicate n 0) = xs := by
  rw [← h, ← xorBytes_self xs]
  exact xorBytes_cancel_left le_rfl

instance {n : Nat} : Zero (MaskBytes n) := ⟨⟨List.replicate n 0, List.length_replicate⟩⟩
instance {n : Nat} : Add (MaskBytes n) :=
  ⟨fun a b => ⟨xorBytes a.data b.data, by rw [xorBytes_length, a.length_eq, b.length_eq, min_self]⟩⟩
instance {n : Nat} : Neg (MaskBytes n) := ⟨id⟩
instance {n : Nat} : Sub (MaskBytes n) := ⟨(· + ·)⟩

instance {n : Nat} : AddCommGroup (MaskBytes n) where
  add_assoc a b c := MaskBytes.ext (xorBytes_assoc a.data b.data c.data)
  zero_add a := MaskBytes.ext ((xorBytes_comm _ _).trans (xorBytes_zero_right_len a.length_eq))
  add_zero a := MaskBytes.ext (xorBytes_zero_right_len a.length_eq)
  add_comm a b := MaskBytes.ext (xorBytes_comm a.data b.data)
  neg_add_cancel a := MaskBytes.ext (by
    change xorBytes a.data a.data = List.replicate n 0
    rw [xorBytes_self, a.length_eq])
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

def mkMaskBytes (n : Nat) (xs : List Byte) : MaskBytes n :=
  let padded := (xs ++ List.replicate n 0).take n
  ⟨padded, by simp [padded]⟩

def lenPrefix2 (bs : List Byte) : List Byte :=
  (i2osp 2 bs.length).getD [] ++ bs

def lenPrefix1 (bs : List Byte) : List Byte :=
  (i2osp 1 bs.length).getD [] ++ bs

def opaqueDeriveScalarLoop (expandXmd : List Byte → List Byte → Nat → Option (List Byte))
    (q lBytes : Nat) (isLE : Bool) (seed info dst : List Byte) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, ctr =>
    let inp := seed ++ lenPrefix2 info ++ [Fin.ofNat 256 ctr]
    let ub := (expandXmd inp dst lBytes).getD []
    let sk := (if isLE then bytesToNatLE ub else os2ip ub) % q
    if sk != 0 then sk
    else opaqueDeriveScalarLoop expandXmd q lBytes isLE seed info dst fuel (ctr + 1)

def opaqueExpandLabel (hkdfExp : List Byte → List Byte → Nat → Option (List Byte))
    (secret label ctx : List Byte) (len : Nat) : List Byte :=
  let fl := asciiBytes "OPAQUE-" ++ label
  (hkdfExp secret ((i2osp 2 len).getD [] ++ lenPrefix1 fl ++ lenPrefix1 ctx) len).getD []

-- Note: `OPAQUEParams.decodeMasked_encodeMasked` requires round-trip for *all* `env`, so we store
-- typed fixed-width `MaskBytes 32` / `MaskBytes 64` inside `Envelope`!
def encodeMaskedR255Typed (pk : FastR255)
    (env : Protocols.PAKE.OPAQUE.Envelope (MaskBytes 32) (MaskBytes 64)) : MaskBytes 128 :=
  have hpk : (encodeFastR255 pk).length = 32 := Ristretto255.length_encode pk.toCarrier
  ⟨encodeFastR255 pk ++ env.envelopeNonce.data ++ env.authTag.data, by
    simp [hpk, env.envelopeNonce.length_eq, env.authTag.length_eq]⟩

def decodeMaskedR255Typed (m : MaskBytes 128) :
    Option (FastR255 × Protocols.PAKE.OPAQUE.Envelope (MaskBytes 32) (MaskBytes 64)) :=
  (decodeFastR255 (m.data.take 32)).map fun pk =>
    (pk, ⟨⟨(m.data.drop 32).take 32, by simp [m.length_eq]⟩,
          ⟨m.data.drop 64, by simp [m.length_eq]⟩⟩)

theorem decodeMaskedR255Typed_encode (pk : FastR255)
    (env : Protocols.PAKE.OPAQUE.Envelope (MaskBytes 32) (MaskBytes 64)) :
    decodeMaskedR255Typed (encodeMaskedR255Typed pk env) = some (pk, env) := by
  rcases env with ⟨⟨nD, hn⟩, ⟨tD, ht⟩⟩
  have hpk : (encodeFastR255 pk).length = 32 := Ristretto255.length_encode pk.toCarrier
  have htake : (encodeFastR255 pk ++ nD ++ tD).take 32 = encodeFastR255 pk := by
    rw [List.append_assoc, List.take_left' hpk]
  have hmid : ((encodeFastR255 pk ++ nD ++ tD).drop 32).take 32 = nD := by
    rw [List.append_assoc, List.drop_left' hpk, List.take_left' hn]
  have htail : (encodeFastR255 pk ++ nD ++ tD).drop 64 = tD :=
    List.drop_left' (by simp [hpk, hn])
  have hdec : decodeFastR255 (encodeFastR255 pk) = some pk := by
    dsimp only [decodeFastR255, encodeFastR255]
    rw [Ristretto255.decode_encode pk.toCarrier]
    exact congrArg some (FastElem.ofCarrier_toCarrier pk)
  simp only [decodeMaskedR255Typed, encodeMaskedR255Typed, htake, hdec, Option.map_some,
    Option.some.injEq, Prod.mk.injEq, Protocols.PAKE.OPAQUE.Envelope.mk.injEq, true_and]
  exact ⟨MaskBytes.ext hmid, MaskBytes.ext htail⟩

def encodeFastP256Fixed33 (pk : FastP256) : MaskBytes 33 :=
  if h : (encodeFastP256Comp pk).length = 33 then ⟨encodeFastP256Comp pk, h⟩
  else ⟨0x00 :: List.replicate 32 0, rfl⟩

def decodeFastP256Fixed33 (bs : List Byte) : Option FastP256 :=
  if bs == (0x00 :: List.replicate 32 0) then some 0
  else if bs.length == 33 then decodeFastP256SEC1 bs
  else none

theorem decodeFastP256Fixed33_encode (pk : FastP256) :
    decodeFastP256Fixed33 (encodeFastP256Fixed33 pk).data = some pk := by
  unfold decodeFastP256Fixed33 encodeFastP256Fixed33 encodeFastP256Comp
  cases hpt : pk.toCarrier.val with
  | zero =>
    have h0 : (0 : FastP256).toCarrier.val = WeierstrassCurve.Affine.Point.zero :=
      congrArg Subtype.val
        (FastElem.toCarrier_zero (F := P256.p256DecodableGroupFamily) (d := p256Desc))
    have hpk0 : pk = 0 := FastElem.toCarrier_inj (Subtype.ext (hpt.trans h0.symm))
    subst hpk0
    simp [P256.encodeCompressed]
  | some x y hns =>
    have hlen : (P256.encodeCompressed (.some x y hns)).length = 33 := by
      simp [P256.encodeCompressed]
    have hhead : (P256.encodeCompressed (.some x y hns)) ≠ (0x00 :: List.replicate 32 0) := by
      intro heq
      have hh := congrArg List.head? heq
      simp [P256.encodeCompressed] at hh
      split_ifs at hh <;> simp at hh
    simp only [hlen, ↓reduceDIte, beq_iff_eq, hhead, ↓reduceIte, decodeFastP256SEC1]
    have hdec := P256.decodeSEC1_encodeCompressed (.some x y hns)
    rw [hdec]
    let c : P256.p256DecodableGroupFamily.Carrier p256Desc :=
      ⟨.some x y hns, P256.mem_zmultiples_G (.some x y hns)⟩
    change some (FastElem.ofCarrier c) = some pk
    rw [Option.some.injEq]
    apply FastElem.toCarrier_inj
    rw [FastElem.toCarrier_ofCarrier]
    exact Subtype.ext hpt.symm

def encodeMaskedP256Typed (pk : FastP256)
    (env : Protocols.PAKE.OPAQUE.Envelope (MaskBytes 32) (MaskBytes 32)) : MaskBytes 97 :=
  let pk33 := encodeFastP256Fixed33 pk
  ⟨pk33.data ++ env.envelopeNonce.data ++ env.authTag.data, by
    simp [pk33.length_eq, env.envelopeNonce.length_eq, env.authTag.length_eq]⟩

def decodeMaskedP256Typed (m : MaskBytes 97) :
    Option (FastP256 × Protocols.PAKE.OPAQUE.Envelope (MaskBytes 32) (MaskBytes 32)) :=
  (decodeFastP256Fixed33 (m.data.take 33)).map fun pk =>
    (pk, ⟨⟨(m.data.drop 33).take 32, by simp [m.length_eq]⟩,
          ⟨m.data.drop 65, by simp [m.length_eq]⟩⟩)

theorem decodeMaskedP256Typed_encode (pk : FastP256)
    (env : Protocols.PAKE.OPAQUE.Envelope (MaskBytes 32) (MaskBytes 32)) :
    decodeMaskedP256Typed (encodeMaskedP256Typed pk env) = some (pk, env) := by
  rcases env with ⟨⟨nD, hn⟩, ⟨tD, ht⟩⟩
  let pk33 := encodeFastP256Fixed33 pk
  have hpk : pk33.data.length = 33 := pk33.length_eq
  have htake : (pk33.data ++ nD ++ tD).take 33 = pk33.data := by
    rw [List.append_assoc, List.take_left' hpk]
  have hmid : ((pk33.data ++ nD ++ tD).drop 33).take 32 = nD := by
    rw [List.append_assoc, List.drop_left' hpk, List.take_left' hn]
  have htail : (pk33.data ++ nD ++ tD).drop 65 = tD :=
    List.drop_left' (by simp [hpk, hn])
  dsimp only [decodeMaskedP256Typed, encodeMaskedP256Typed]
  rw [htake, decodeFastP256Fixed33_encode pk]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq,
    Protocols.PAKE.OPAQUE.Envelope.mk.injEq, true_and]
  exact ⟨MaskBytes.ext hmid, MaskBytes.ext htail⟩

def buildOpaqueR255Params (ctxBytes : List Byte) :
    Protocols.PAKE.OPAQUE.OPAQUEParams Ed25519.ell25519 FastR255 (List Byte) (List Byte)
      (MaskBytes 32) (MaskBytes 128) (List Byte) (MaskBytes 64) (List Byte) :=
  let suiteId := Wire.ristretto255Sha512.suiteIDBytes
  let dkpDst := Wire.deriveKeyPairDST Wire.modeOPRF suiteId
  let h1Dst := Wire.hashToGroupDST Wire.modeOPRF suiteId
  let ep : Protocols.PAKE.OPAQUE.EnvelopeParams Ed25519.ell25519 FastR255
      (MaskBytes 32) (List Byte) (MaskBytes 64) (List Byte) := {
    generator := fastR255Gen
    encodePk := encodeFastR255
    deriveMaskingKey := fun rpwd =>
      (HKDF.hkdfExpandSHA512 rpwd (asciiBytes "MaskingKey") 64).getD []
    deriveAuthKey := fun rpwd n =>
      (HKDF.hkdfExpandSHA512 rpwd (n.data ++ asciiBytes "AuthKey") 64).getD []
    deriveExportKey := fun rpwd n =>
      (HKDF.hkdfExpandSHA512 rpwd (n.data ++ asciiBytes "ExportKey") 64).getD []
    deriveClientSk := fun rpwd n =>
      let seed := (HKDF.hkdfExpandSHA512 rpwd (n.data ++ asciiBytes "PrivateKey") 32).getD []
      let sk := opaqueDeriveScalarLoop HashToCurve.expandMessageXmdSHA512 Ed25519.ell25519 64 true
        seed (asciiBytes "OPAQUE-DeriveDiffieHellmanKeyPair") dkpDst 256 0
      mkUnitModDefault Ed25519.ell25519 sk (by decide)
    mac := fun ak n creds =>
      mkMaskBytes 64 (HMAC.hmacSHA512Bytes ak (n.data ++ encodeFastR255 creds.serverPublicKey ++
        lenPrefix2 creds.serverIdentity ++ lenPrefix2 creds.clientIdentity))
  }
  let serPre
      (t : Protocols.PAKE.OPAQUE.AKETranscript FastR255 (MaskBytes 32) (MaskBytes 128) (List Byte))
      : List Byte :=
    asciiBytes "OPAQUEv1-" ++ lenPrefix2 t.context ++ lenPrefix2 t.clientIdentity ++
    encodeFastR255 t.ke1.credentialRequest.blindedMessage ++ t.ke1.authRequest.clientNonce.data ++
    encodeFastR255 t.ke1.authRequest.clientPublicKeyshare ++ lenPrefix2 t.serverIdentity ++
    encodeFastR255 t.credentialResponse.evaluatedMessage ++
    t.credentialResponse.maskingNonce.data ++ t.credentialResponse.maskedResponse.data ++
    t.serverNonce.data ++ encodeFastR255 t.serverPublicKeyshare
  { envelope := ep
    oprfH1 := fun pw =>
      let ub := (HashToCurve.expandMessageXmdSHA512 pw h1Dst 64).getD []
      (decodeFastR255 (ristrettoFromUniformBytesRaw ub)).getD 0
    oprfH2 := fun pw unb =>
      SHA2.sha512Bytes ((Wire.finalizeInput pw (encodeFastR255 unb)).getD [])
    deriveOprfKey := fun oprfSeed credId =>
      let seed := (HKDF.hkdfExpandSHA512 oprfSeed (credId ++ asciiBytes "OprfKey") 32).getD []
      let sk := opaqueDeriveScalarLoop HashToCurve.expandMessageXmdSHA512 Ed25519.ell25519 64 true
        seed (asciiBytes "OPAQUE-DeriveKeyPair") dkpDst 256 0
      (sk : ZMod Ed25519.ell25519)
    stretch := id
    extractRandomizedPwd := fun oprfOut stretched =>
      HKDF.hkdfExtractSHA512 [] (oprfOut ++ stretched)
    deriveMaskingPad := fun mk mn =>
      let padInfo := mn.data ++ asciiBytes "CredentialResponsePad"
      mkMaskBytes 128 ((HKDF.hkdfExpandSHA512 mk padInfo 128).getD [])
    encodeMasked := encodeMaskedR255Typed
    decodeMasked := decodeMaskedR255Typed
    decodeMasked_encodeMasked := decodeMaskedR255Typed_encode
    context := ctxBytes
    deriveKeys := fun dh1 dh2 dh3 t =>
      let ikm := encodeFastR255 dh1 ++ encodeFastR255 dh2 ++ encodeFastR255 dh3
      let prk := HKDF.hkdfExtractSHA512 [] ikm
      let ph := SHA2.sha512Bytes (serPre t)
      let hs := opaqueExpandLabel HKDF.hkdfExpandSHA512 prk (asciiBytes "HandshakeSecret") ph 64
      ⟨opaqueExpandLabel HKDF.hkdfExpandSHA512 hs (asciiBytes "ServerMAC") [] 64,
       opaqueExpandLabel HKDF.hkdfExpandSHA512 hs (asciiBytes "ClientMAC") [] 64,
       opaqueExpandLabel HKDF.hkdfExpandSHA512 prk (asciiBytes "SessionKey") ph 64⟩
    serverMacFn := fun km2 t =>
      mkMaskBytes 64 (HMAC.hmacSHA512Bytes km2 (SHA2.sha512Bytes (serPre t)))
    clientMacFn := fun km3 t smac =>
      mkMaskBytes 64 (HMAC.hmacSHA512Bytes km3 (SHA2.sha512Bytes (serPre t ++ smac.data))) }

def buildOpaqueP256Params (ctxBytes : List Byte) :
    Protocols.PAKE.OPAQUE.OPAQUEParams P256.p256N FastP256 (List Byte) (List Byte)
      (MaskBytes 32) (MaskBytes 97) (List Byte) (MaskBytes 32) (List Byte) :=
  let suiteId := Wire.p256Sha256.suiteIDBytes
  let dkpDst := Wire.deriveKeyPairDST Wire.modeOPRF suiteId
  let h1Dst := Wire.hashToGroupDST Wire.modeOPRF suiteId
  let ep : Protocols.PAKE.OPAQUE.EnvelopeParams P256.p256N FastP256
      (MaskBytes 32) (List Byte) (MaskBytes 32) (List Byte) := {
    generator := fastP256Gen
    encodePk := encodeFastP256Comp
    deriveMaskingKey := fun rpwd =>
      (HKDF.hkdfExpandSHA256 rpwd (asciiBytes "MaskingKey") 32).getD []
    deriveAuthKey := fun rpwd n =>
      (HKDF.hkdfExpandSHA256 rpwd (n.data ++ asciiBytes "AuthKey") 32).getD []
    deriveExportKey := fun rpwd n =>
      (HKDF.hkdfExpandSHA256 rpwd (n.data ++ asciiBytes "ExportKey") 32).getD []
    deriveClientSk := fun rpwd n =>
      let seed := (HKDF.hkdfExpandSHA256 rpwd (n.data ++ asciiBytes "PrivateKey") 32).getD []
      let sk := opaqueDeriveScalarLoop HashToCurve.expandMessageXmdSHA256 P256.p256N 48 false
        seed (asciiBytes "OPAQUE-DeriveDiffieHellmanKeyPair") dkpDst 256 0
      mkUnitModDefault P256.p256N sk (by decide)
    mac := fun ak n creds =>
      mkMaskBytes 32 (HMAC.hmacSHA256Bytes ak (n.data ++ encodeFastP256Comp creds.serverPublicKey ++
        lenPrefix2 creds.serverIdentity ++ lenPrefix2 creds.clientIdentity))
  }
  let serPre
      (t : Protocols.PAKE.OPAQUE.AKETranscript FastP256 (MaskBytes 32) (MaskBytes 97) (List Byte))
      : List Byte :=
    asciiBytes "OPAQUEv1-" ++ lenPrefix2 t.context ++ lenPrefix2 t.clientIdentity ++
    encodeFastP256Comp t.ke1.credentialRequest.blindedMessage ++
    t.ke1.authRequest.clientNonce.data ++
    encodeFastP256Comp t.ke1.authRequest.clientPublicKeyshare ++ lenPrefix2 t.serverIdentity ++
    encodeFastP256Comp t.credentialResponse.evaluatedMessage ++
    t.credentialResponse.maskingNonce.data ++ t.credentialResponse.maskedResponse.data ++
    t.serverNonce.data ++ encodeFastP256Comp t.serverPublicKeyshare
  { envelope := ep
    oprfH1 := fun pw =>
      let P := ((HashToCurve.p256HashToCurveSuite h1Dst).hashToCurve pw).getD 0
      FastElem.ofCarrier ⟨P, P256.mem_zmultiples_G P⟩
    oprfH2 := fun pw unb =>
      SHA2.sha256Bytes ((Wire.finalizeInput pw (encodeFastP256Comp unb)).getD [])
    deriveOprfKey := fun oprfSeed credId =>
      let seed := (HKDF.hkdfExpandSHA256 oprfSeed (credId ++ asciiBytes "OprfKey") 32).getD []
      let sk := opaqueDeriveScalarLoop HashToCurve.expandMessageXmdSHA256 P256.p256N 48 false
        seed (asciiBytes "OPAQUE-DeriveKeyPair") dkpDst 256 0
      (sk : ZMod P256.p256N)
    stretch := id
    extractRandomizedPwd := fun oprfOut stretched =>
      HKDF.hkdfExtractSHA256 [] (oprfOut ++ stretched)
    deriveMaskingPad := fun mk mn =>
      let padInfo := mn.data ++ asciiBytes "CredentialResponsePad"
      mkMaskBytes 97 ((HKDF.hkdfExpandSHA256 mk padInfo 97).getD [])
    encodeMasked := encodeMaskedP256Typed
    decodeMasked := decodeMaskedP256Typed
    decodeMasked_encodeMasked := decodeMaskedP256Typed_encode
    context := ctxBytes
    deriveKeys := fun dh1 dh2 dh3 t =>
      let ikm := encodeFastP256Comp dh1 ++ encodeFastP256Comp dh2 ++ encodeFastP256Comp dh3
      let prk := HKDF.hkdfExtractSHA256 [] ikm
      let ph := SHA2.sha256Bytes (serPre t)
      let hs := opaqueExpandLabel HKDF.hkdfExpandSHA256 prk (asciiBytes "HandshakeSecret") ph 32
      ⟨opaqueExpandLabel HKDF.hkdfExpandSHA256 hs (asciiBytes "ServerMAC") [] 32,
       opaqueExpandLabel HKDF.hkdfExpandSHA256 hs (asciiBytes "ClientMAC") [] 32,
       opaqueExpandLabel HKDF.hkdfExpandSHA256 prk (asciiBytes "SessionKey") ph 32⟩
    serverMacFn := fun km2 t =>
      mkMaskBytes 32 (HMAC.hmacSHA256Bytes km2 (SHA2.sha256Bytes (serPre t)))
    clientMacFn := fun km3 t smac =>
      mkMaskBytes 32 (HMAC.hmacSHA256Bytes km3 (SHA2.sha256Bytes (serPre t ++ smac.data))) }

def evalOpaqueRow (op : String) (cols : List String) : Bool :=
  match cols with
  | [ctxH, cliIdH, srvIdH, oprfSeedH, credIdH, pwH, envNonceH, maskNonceH, srvSkH, srvPkH,
      srvNonceH, cliNonceH, cliKsSeedH, srvKsSeedH, blindRegH, blindLogH, cliPkH, _rpwdH,
      regReqH, regRespH, regUpH, ke1H, ke2H, ke3H, expKH, sessKH] =>
    let ctx := hexToBytes ctxH
    let cliId := hexToBytes cliIdH; let srvId := hexToBytes srvIdH
    let oprfSeed := hexToBytes oprfSeedH; let credId := hexToBytes credIdH
    let pw := hexToBytes pwH
    let envNonce := mkMaskBytes 32 (hexToBytes envNonceH)
    let maskNonce := mkMaskBytes 32 (hexToBytes maskNonceH)
    let srvNonce := mkMaskBytes 32 (hexToBytes srvNonceH)
    let cliNonce := mkMaskBytes 32 (hexToBytes cliNonceH)
    let dhLabel := asciiBytes "OPAQUE-DeriveDiffieHellmanKeyPair"
    if op == "opaque_ristretto255_sha512" then
      let q := Ed25519.ell25519
      let p := buildOpaqueR255Params ctx
      let dkpDst := Wire.deriveKeyPairDST Wire.modeOPRF Wire.ristretto255Sha512.suiteIDBytes
      let rReg := mkUnitModDefault q (bytesToNatLE (hexToBytes blindRegH)) (by decide)
      let rLog := mkUnitModDefault q (bytesToNatLE (hexToBytes blindLogH)) (by decide)
      let srvSk := mkUnitModDefault q (bytesToNatLE (hexToBytes srvSkH)) (by decide)
      let cliEphNat := opaqueDeriveScalarLoop HashToCurve.expandMessageXmdSHA512 q 64 true
        (hexToBytes cliKsSeedH) dhLabel dkpDst 256 0
      let srvEphNat := opaqueDeriveScalarLoop HashToCurve.expandMessageXmdSHA512 q 64 true
        (hexToBytes srvKsSeedH) dhLabel dkpDst 256 0
      let cliEph := mkUnitModDefault q cliEphNat (by decide)
      let srvEph := mkUnitModDefault q srvEphNat (by decide)
      let srvPk := srvSk • fastR255Gen
      match Protocols.PAKE.OPAQUE.createRegistrationRequest p pw rReg with
      | none => false
      | some regReq =>
        match Protocols.PAKE.OPAQUE.createRegistrationResponse p regReq srvPk credId oprfSeed with
        | none => false
        | some regResp =>
          match Protocols.PAKE.OPAQUE.finalizeRegistrationRequest
              p pw rReg regResp (some srvId) (some cliId) envNonce with
          | none => false
          | some regOut =>
            let regUpBytes := encodeFastR255 regOut.record.clientPublicKey ++
              regOut.record.maskingKey ++
              regOut.record.envelope.envelopeNonce.data ++ regOut.record.envelope.authTag.data
            let regRespBytes :=
              encodeFastR255 regResp.evaluatedMessage ++ encodeFastR255 regResp.serverPublicKey
            match Protocols.PAKE.OPAQUE.generateKE1 p pw rLog cliNonce cliEph with
            | none => false
            | some ke1Res =>
              let ke1Bytes := encodeFastR255 ke1Res.ke1.credentialRequest.blindedMessage ++
                ke1Res.ke1.authRequest.clientNonce.data ++
                encodeFastR255 ke1Res.ke1.authRequest.clientPublicKeyshare
              match Protocols.PAKE.OPAQUE.generateKE2
                  p (some srvId) srvSk regOut.record credId oprfSeed
                  ke1Res.ke1 (some cliId) maskNonce srvNonce srvEph with
              | none => false
              | some ke2Res =>
                let ke2Bytes := encodeFastR255 ke2Res.ke2.credentialResponse.evaluatedMessage ++
                  ke2Res.ke2.credentialResponse.maskingNonce.data ++
                  ke2Res.ke2.credentialResponse.maskedResponse.data ++
                  ke2Res.ke2.authResponse.serverNonce.data ++
                  encodeFastR255 ke2Res.ke2.authResponse.serverPublicKeyshare ++
                  ke2Res.ke2.authResponse.serverMac.data
                match Protocols.PAKE.OPAQUE.generateKE3
                    p ke1Res.state (some cliId) (some srvId) ke2Res.ke2 with
                | none => false
                | some cliFin =>
                  let srvFin := Protocols.PAKE.OPAQUE.serverFinish ke2Res.state cliFin.ke3
                  let badSrvFin := Protocols.PAKE.OPAQUE.serverFinish ke2Res.state
                    ⟨mkMaskBytes 64 (flipByteAt 0 cliFin.ke3.clientMac.data)⟩
                  let badPwSt := { ke1Res.state with password := pw ++ [0x00] }
                  let badPwKe3 := Protocols.PAKE.OPAQUE.generateKE3
                    p badPwSt (some cliId) (some srvId) ke2Res.ke2
                  bytesToHex (encodeFastR255 srvPk) == srvPkH &&
                  bytesToHex (encodeFastR255 regReq.blindedMessage) == regReqH &&
                  bytesToHex regRespBytes == regRespH &&
                  bytesToHex (encodeFastR255 regOut.record.clientPublicKey) == cliPkH &&
                  bytesToHex regUpBytes == regUpH &&
                  bytesToHex regOut.exportKey == expKH &&
                  bytesToHex ke1Bytes == ke1H &&
                  bytesToHex ke2Bytes == ke2H &&
                  bytesToHex cliFin.ke3.clientMac.data == ke3H &&
                  bytesToHex cliFin.sessionKey == sessKH &&
                  bytesToHex cliFin.exportKey == expKH &&
                  srvFin == some cliFin.sessionKey &&
                  badSrvFin.isNone && badPwKe3.isNone
    else
      let q := P256.p256N
      let p := buildOpaqueP256Params ctx
      let dkpDst := Wire.deriveKeyPairDST Wire.modeOPRF Wire.p256Sha256.suiteIDBytes
      let rReg := mkUnitModDefault q (os2ip (hexToBytes blindRegH)) (by decide)
      let rLog := mkUnitModDefault q (os2ip (hexToBytes blindLogH)) (by decide)
      let srvSk := mkUnitModDefault q (os2ip (hexToBytes srvSkH)) (by decide)
      let cliEphNat := opaqueDeriveScalarLoop HashToCurve.expandMessageXmdSHA256 q 48 false
        (hexToBytes cliKsSeedH) dhLabel dkpDst 256 0
      let srvEphNat := opaqueDeriveScalarLoop HashToCurve.expandMessageXmdSHA256 q 48 false
        (hexToBytes srvKsSeedH) dhLabel dkpDst 256 0
      let cliEph := mkUnitModDefault q cliEphNat (by decide)
      let srvEph := mkUnitModDefault q srvEphNat (by decide)
      let srvPk := srvSk • fastP256Gen
      match Protocols.PAKE.OPAQUE.createRegistrationRequest p pw rReg with
      | none => false
      | some regReq =>
        match Protocols.PAKE.OPAQUE.createRegistrationResponse p regReq srvPk credId oprfSeed with
        | none => false
        | some regResp =>
          match Protocols.PAKE.OPAQUE.finalizeRegistrationRequest
              p pw rReg regResp (some srvId) (some cliId) envNonce with
          | none => false
          | some regOut =>
            let regUpBytes := encodeFastP256Comp regOut.record.clientPublicKey ++
              regOut.record.maskingKey ++
              regOut.record.envelope.envelopeNonce.data ++ regOut.record.envelope.authTag.data
            let regRespBytes := encodeFastP256Comp regResp.evaluatedMessage ++
              encodeFastP256Comp regResp.serverPublicKey
            match Protocols.PAKE.OPAQUE.generateKE1 p pw rLog cliNonce cliEph with
            | none => false
            | some ke1Res =>
              let ke1Bytes := encodeFastP256Comp ke1Res.ke1.credentialRequest.blindedMessage ++
                ke1Res.ke1.authRequest.clientNonce.data ++
                encodeFastP256Comp ke1Res.ke1.authRequest.clientPublicKeyshare
              match Protocols.PAKE.OPAQUE.generateKE2
                  p (some srvId) srvSk regOut.record credId oprfSeed
                  ke1Res.ke1 (some cliId) maskNonce srvNonce srvEph with
              | none => false
              | some ke2Res =>
                let ke2Bytes := encodeFastP256Comp ke2Res.ke2.credentialResponse.evaluatedMessage ++
                  ke2Res.ke2.credentialResponse.maskingNonce.data ++
                  ke2Res.ke2.credentialResponse.maskedResponse.data ++
                  ke2Res.ke2.authResponse.serverNonce.data ++
                  encodeFastP256Comp ke2Res.ke2.authResponse.serverPublicKeyshare ++
                  ke2Res.ke2.authResponse.serverMac.data
                match Protocols.PAKE.OPAQUE.generateKE3
                    p ke1Res.state (some cliId) (some srvId) ke2Res.ke2 with
                | none => false
                | some cliFin =>
                  let srvFin := Protocols.PAKE.OPAQUE.serverFinish ke2Res.state cliFin.ke3
                  let badSrvFin := Protocols.PAKE.OPAQUE.serverFinish ke2Res.state
                    ⟨mkMaskBytes 32 (flipByteAt 0 cliFin.ke3.clientMac.data)⟩
                  let badPwSt := { ke1Res.state with password := pw ++ [0x00] }
                  let badPwKe3 := Protocols.PAKE.OPAQUE.generateKE3
                    p badPwSt (some cliId) (some srvId) ke2Res.ke2
                  bytesToHex (encodeFastP256Comp srvPk) == srvPkH &&
                  bytesToHex (encodeFastP256Comp regReq.blindedMessage) == regReqH &&
                  bytesToHex regRespBytes == regRespH &&
                  bytesToHex (encodeFastP256Comp regOut.record.clientPublicKey) == cliPkH &&
                  bytesToHex regUpBytes == regUpH &&
                  bytesToHex regOut.exportKey == expKH &&
                  bytesToHex ke1Bytes == ke1H &&
                  bytesToHex ke2Bytes == ke2H &&
                  bytesToHex cliFin.ke3.clientMac.data == ke3H &&
                  bytesToHex cliFin.sessionKey == sessKH &&
                  bytesToHex cliFin.exportKey == expKH &&
                  srvFin == some cliFin.sessionKey &&
                  badSrvFin.isNone && badPwKe3.isNone
  | _ => false

/-! ### 5. RFC 9420 MLS Tree-Math & Key-Schedule Helpers -/

def mlsVarint (n : Nat) : List Byte :=
  if n < 64 then [Fin.ofNat 256 n]
  else if n < 16384 then (i2osp 2 (0x4000 ||| n)).getD []
  else (i2osp 4 (0x80000000 ||| n)).getD []

def mlsExpandWithLabel (hkdfExp : List Byte → List Byte → Nat → Option (List Byte))
    (secret : List Byte) (label : String) (ctx : List Byte) (len : Nat) : List Byte :=
  let fl := asciiBytes ("MLS 1.0 " ++ label)
  let info := (i2osp 2 len).getD [] ++ mlsVarint fl.length ++ fl ++ mlsVarint ctx.length ++ ctx
  (hkdfExp secret info len).getD []

def trailingOnes (x : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, cur, acc =>
      if cur % 2 == 1 then loop fuel (cur / 2) (acc + 1) else acc
  loop 32 x 0

def nodePosToFlat {h : Nat} (p : Protocols.Messaging.TreeKEM.NodePos h) : Nat :=
  (2 * p.offset + 1) * (2 ^ p.level) - 1

def evalMlsTreeMath (nLeaves : Nat) (rootS leftS rightS parentS sibS : String) : Bool :=
  let h := Nat.log2 nLeaves
  let rootGot := nodePosToFlat (Protocols.Messaging.TreeKEM.rootPos h)
  let lefts := leftS.splitOn ","
  let rights := rightS.splitOn ","
  let parents := parentS.splitOn ","
  let sibs := sibS.splitOn ","
  let totalNodes := 2 * nLeaves - 1
  rootGot == rootS.toNat! &&
  (List.range totalNodes).all fun x =>
    let lvl := trailingOnes x
    let off := ((x + 1) / (2 ^ lvl) - 1) / 2
    if hle : lvl ≤ h then
      if hoff : off < 2 ^ (h - lvl) then
        let pos : Protocols.Messaging.TreeKEM.NodePos h := ⟨lvl, off, hle, hoff⟩
        let lStr :=
          if h0 : 0 < pos.level then
            toString (nodePosToFlat (Protocols.Messaging.TreeKEM.leftChild pos h0))
          else "none"
        let rStr :=
          if h0 : 0 < pos.level then
            toString (nodePosToFlat (Protocols.Messaging.TreeKEM.rightChild pos h0))
          else "none"
        let pStr :=
          if hh : pos.level < h then
            toString (nodePosToFlat (Protocols.Messaging.TreeKEM.parent pos hh))
          else "none"
        let sStr :=
          if hh : pos.level < h then
            toString (nodePosToFlat (Protocols.Messaging.TreeKEM.sibling pos hh))
          else "none"
        lStr == lefts.getD x "" && rStr == rights.getD x "" &&
        pStr == parents.getD x "" && sStr == sibs.getD x ""
      else false
    else false

/-! ### 6. RFC 9180 HPKE & RFC 9458 OHTTP Helpers -/

def p256DhkemParams (kdf : KDF.ByteKDF) (hnLe : 32 ≤ kdf.maxExpandLen) :
    Protocols.HPKE.DHKEMParams P256.p256N FastP256 where
  kemId := 0x0010
  kemId_lt := by decide
  kdf := kdf
  nSecret := 32
  nSecret_lt := by decide
  nSecret_le := hnLe
  g := fastP256Gen
  encode := encodeFastP256Uncomp
  decode := decodeFastP256Uncomp
  decode_encode := decodeFastP256Uncomp_encode
  encode_of_decode := encodeFastP256Uncomp_of_decode
  encodeShared := fun P => (P256.encodeXCoord P.toCarrier.val).getD []

def byteKDFSHA512 : KDF.ByteKDF where
  digestLen := 64
  extract := HKDF.hkdfExtractSHA512
  expand := HKDF.hkdfExpandSHA512
  extract_length := HKDF.length_hkdfExtractSHA512
  expand_length := HKDF.length_hkdfExpandSHA512

def buildHpkeSuite (kemId kdfId aeadId : Nat) : Option Protocols.HPKE.HPKESuiteParams :=
  if hKem : kemId < 65536 then
    if hKdf : kdfId < 65536 then
      if hAead : aeadId < 65536 then
        let use512 := kdfId == 0x0003
        let (aeadCipher, nK, nN) :=
          if aeadId == 0x0001 then (aes128GcmNonceCipher, 16, 12)
          else if aeadId == 0x0002 then (aes256GcmNonceCipher, 32, 12)
          else if aeadId == 0x0003 then (chacha20Poly1305NonceCipher, 32, 12)
          else (dummyNonceCipher, 0, 0)
        if use512 then
          if hnk : nK < 65536 ∧ nK ≤ byteKDFSHA512.maxExpandLen ∧
                   nN < 65536 ∧ nN ≤ byteKDFSHA512.maxExpandLen then
            some {
              kemId := kemId, kemId_lt := hKem
              kdfId := kdfId, kdfId_lt := hKdf
              aeadId := aeadId, aeadId_lt := hAead
              kdf := byteKDFSHA512
              nH_lt := by decide, nH_le := by decide
              nK := nK, nK_lt := hnk.1, nK_le := hnk.2.1
              nN := nN, nN_lt := hnk.2.2.1, nN_le := hnk.2.2.2
              aead := aeadCipher
            }
          else none
        else
          if hnk : nK < 65536 ∧ nK ≤ HKDF.byteKDFSHA256.maxExpandLen ∧
                   nN < 65536 ∧ nN ≤ HKDF.byteKDFSHA256.maxExpandLen then
            some {
              kemId := kemId, kemId_lt := hKem
              kdfId := kdfId, kdfId_lt := hKdf
              aeadId := aeadId, aeadId_lt := hAead
              kdf := HKDF.byteKDFSHA256
              nH_lt := by decide, nH_le := by decide
              nK := nK, nK_lt := hnk.1, nK_le := hnk.2.1
              nN := nN, nN_lt := hnk.2.2.1, nN_le := hnk.2.2.2
              aead := aeadCipher
            }
          else none
      else none
    else none
  else none

def parseHpkeMode : Nat → Protocols.HPKE.HPKEMode
  | 1 => .modePSK
  | 2 => .modeAuth
  | 3 => .modeAuthPSK
  | _ => .modeBase

def evalHpkeRow (cols : List String) : Bool :=
  match cols with
  | [modeS, kemS, kdfS, aeadS, infoH, pskH, pskIdH, skRmH, skEmH, skSmH, pkRmH, pkEmH, pkSmH,
      encH, ssH, ksCtxH, _secH, keyH, bnH, expSecH,
      aad0H, pt0H, ct0H, aad1H, pt1H, ct1H, expCtxH, expLS, expValH] =>
    let modeNat := modeS.toNat!
    let kemId := kemS.toNat!
    let kdfId := kdfS.toNat!
    let aeadId := aeadS.toNat!
    let mode := parseHpkeMode modeNat
    match buildHpkeSuite kemId kdfId aeadId with
    | none => false
    | some suite =>
      let kemOk : Bool :=
        if kemId == 0x0010 then
          let dhkem := p256DhkemParams HKDF.byteKDFSHA256 (by decide)
          let skR := mkUnitModDefault P256.p256N (os2ip (hexToBytes skRmH)) (by decide)
          let skE := mkUnitModDefault P256.p256N (os2ip (hexToBytes skEmH)) (by decide)
          if modeNat == 0 || modeNat == 1 then
            let encOut := dhkem.encap (hexToBytes pkRmH) skE
            let decOut := dhkem.decap (hexToBytes encH) skR
            encOut == some ⟨hexToBytes ssH, hexToBytes encH⟩ && decOut == some (hexToBytes ssH)
          else
            let skS := mkUnitModDefault P256.p256N (os2ip (hexToBytes skSmH)) (by decide)
            let encOut := dhkem.authEncap (hexToBytes pkRmH) skS skE
            let decOut := dhkem.authDecap (hexToBytes encH) skR (hexToBytes pkSmH)
            encOut == some ⟨hexToBytes ssH, hexToBytes encH⟩ && decOut == some (hexToBytes ssH)
        else
          -- kem_id == 0x0020: DHKEM(X25519, HKDF-SHA256)
          let kSid := (Protocols.HPKE.kemSuiteId 0x0020).getD []
          let skR := hexToBytes skRmH
          let skE := hexToBytes skEmH
          let pkR := hexToBytes pkRmH
          let pkEGot := Curve25519.x25519KeyGen skE
          let pkRGot := Curve25519.x25519KeyGen skR
          let dh1 := Curve25519.x25519 skE pkR
          let (dhBytes, kemCtx) :=
            if modeNat == 0 || modeNat == 1 then
              (dh1, pkEGot ++ pkRGot)
            else
              let skS := hexToBytes skSmH
              let dh2 := Curve25519.x25519 skS pkR
              (dh1 ++ dh2, pkEGot ++ pkRGot ++ hexToBytes pkSmH)
          let eaePrk := Protocols.HPKE.labeledExtract HKDF.byteKDFSHA256 kSid []
            Protocols.HPKE.HPKELabel.eaePrk.toBytes dhBytes
          let ssGot := (Protocols.HPKE.labeledExpand HKDF.byteKDFSHA256 kSid eaePrk
            Protocols.HPKE.HPKELabel.sharedSecret.toBytes kemCtx 32).getD []
          bytesToHex pkEGot == pkEmH && bytesToHex pkEGot == encH &&
          bytesToHex pkRGot == pkRmH && bytesToHex ssGot == ssH
      let ksCtx := Protocols.HPKE.keyScheduleContext suite mode
        (hexToBytes infoH) (hexToBytes pskIdH)
      match Protocols.HPKE.keySchedule suite mode (hexToBytes ssH) (hexToBytes infoH)
          (hexToBytes pskH) (hexToBytes pskIdH) with
      | none => false
      | some kso =>
        let ctx0 := HPKEState.ofKeySchedule kso
        let expGot := Protocols.OHTTP.hpkeContextExport suite ctx0 (hexToBytes expCtxH) expLS.toNat!
        let expOk := expGot == some (hexToBytes expValH)
        let ksOk :=
          bytesToHex ksCtx == ksCtxH &&
          bytesToHex kso.exporterSecret == expSecH &&
          (if aeadId == 0xFFFF then true
           else bytesToHex kso.key == keyH && bytesToHex kso.baseNonce == bnH)
        let aeadOk :=
          if aeadId == 0xFFFF then true
          else
            match HPKEContext.seal suite ⟨ctx0⟩ (hexToBytes aad0H) (hexToBytes pt0H),
                  HPKEContext.open suite ⟨ctx0⟩ (hexToBytes aad0H) (hexToBytes ct0H) with
            | some (c0, ctx1S), some (p0, ctx1R) =>
              let badOpen := HPKEContext.open suite ⟨ctx0⟩ (hexToBytes aad0H) (flipByteAt 0 c0)
              match ctx1S.seal suite (hexToBytes aad1H) (hexToBytes pt1H),
                    ctx1R.open suite (hexToBytes aad1H) (hexToBytes ct1H) with
              | some (c1, _), some (p1, _) =>
                bytesToHex c0 == ct0H && bytesToHex p0 == pt0H &&
                bytesToHex c1 == ct1H && bytesToHex p1 == pt1H &&
                badOpen.isNone
              | _, _ => false
            | _, _ => false
        kemOk && ksOk && expOk && aeadOk
  | _ => false

/-! ### 7. RFC 9497 OPRF / VOPRF / POPRF Helpers (`ristretto255-SHA512` & `P256-SHA256`) -/

def r255HashToScalar (mode : Byte) (msg : List Byte) : ZMod Ed25519.ell25519 :=
  let dst := Wire.hashToScalarDST mode Wire.ristretto255Sha512.suiteIDBytes
  let ub := (HashToCurve.expandMessageXmdSHA512 msg dst 64).getD []
  (bytesToNatLE ub : ZMod Ed25519.ell25519)

def p256HashToScalar (mode : Byte) (msg : List Byte) : ZMod P256.p256N :=
  let dst := Wire.hashToScalarDST mode Wire.p256Sha256.suiteIDBytes
  let xs :=
    (HashToCurve.hashToFieldPrime
      HashToCurve.expandMessageXmdSHA256 P256.p256N 48 dst msg 1).getD []
  (xs.getD 0 0 : ZMod P256.p256N)

def r255DLEQHashes (mode : Byte) : DLEQHashes Ed25519.ell25519 FastR255 where
  batchWeight pk i c d :=
    let seedIn :=
      (Wire.seedInput (encodeFastR255 pk) mode Wire.ristretto255Sha512.suiteIDBytes).getD []
    let seed := SHA2.sha512Bytes seedIn
    let comp := (Wire.compositeInput seed i (encodeFastR255 c) (encodeFastR255 d)).getD []
    r255HashToScalar mode comp
  challenge pk m z t2 t3 :=
    r255HashToScalar mode ((Wire.challengeInput (encodeFastR255 pk) (encodeFastR255 m)
      (encodeFastR255 z) (encodeFastR255 t2) (encodeFastR255 t3)).getD [])

def p256DLEQHashes (mode : Byte) : DLEQHashes P256.p256N FastP256 where
  batchWeight pk i c d :=
    let seedIn :=
      (Wire.seedInput (encodeFastP256Comp pk) mode Wire.p256Sha256.suiteIDBytes).getD []
    let seed := SHA2.sha256Bytes seedIn
    let comp :=
      (Wire.compositeInput seed i (encodeFastP256Comp c) (encodeFastP256Comp d)).getD []
    p256HashToScalar mode comp
  challenge pk m z t2 t3 :=
    p256HashToScalar mode ((Wire.challengeInput (encodeFastP256Comp pk) (encodeFastP256Comp m)
      (encodeFastP256Comp z) (encodeFastP256Comp t2) (encodeFastP256Comp t3)).getD [])

def evalOprfRow (op : String) (cols : List String) : Bool :=
  match cols with
  | [skH, pkH, infoH, inpH, blindH, blindedH, evalH, proofH, proofRandH, outH] =>
    let inp := hexToBytes inpH; let info := hexToBytes infoH
    if op.startsWith "r255_sha512" then
      let q := Ed25519.ell25519
      let sk : ZMod q := (bytesToNatLE (hexToBytes skH) : ZMod q)
      let r := mkUnitModDefault q (bytesToNatLE (hexToBytes blindH)) (by decide)
      let modeByte : Byte :=
        if op.endsWith "_voprf" then Wire.modeVOPRF
        else if op.endsWith "_poprf" then Wire.modePOPRF
        else Wire.modeOPRF
      let h1 (x : List Byte) : FastR255 :=
        let dst := Wire.hashToGroupDST modeByte Wire.ristretto255Sha512.suiteIDBytes
        let ub := (HashToCurve.expandMessageXmdSHA512 x dst 64).getD []
        (decodeFastR255 (ristrettoFromUniformBytesRaw ub)).getD 0
      let h2 (x : List Byte) (unb : FastR255) : List Byte :=
        SHA2.sha512Bytes ((Wire.finalizeInput x (encodeFastR255 unb)).getD [])
      let h2Poprf (x inf : List Byte) (unb : FastR255) : List Byte :=
        SHA2.sha512Bytes ((Wire.poprfFinalizeInput x inf (encodeFastR255 unb)).getD [])
      let h3 (inf : List Byte) : ZMod q :=
        r255HashToScalar Wire.modePOPRF ((Wire.framedInfo inf).getD [])
      if modeByte == Wire.modePOPRF then
        let pk := sk • fastR255Gen
        match RFC9497.poprfBlind fastR255Gen h1 h3 pk inp info r with
        | none => false
        | some st =>
          let bOk := bytesToHex (encodeFastR255 st.blinded) == blindedH
          let nonce : ZMod q := (bytesToNatLE (hexToBytes proofRandH) : ZMod q)
          let hashes := r255DLEQHashes Wire.modePOPRF
          match RFC9497.poprfBlindEvaluate fastR255Gen hashes h3 sk info st.blinded nonce with
          | none => false
          | some ve =>
            let prfBytes := natToBytesLE 32 ve.proof.c.val ++ natToBytesLE 32 ve.proof.s.val
            let fin := RFC9497.poprfFinalize fastR255Gen hashes h2Poprf h3 pk inp info st ve
            let dir := RFC9497.poprfEvaluate h1 h2Poprf h3 sk inp info
            let badFin := RFC9497.poprfFinalize
              fastR255Gen hashes h2Poprf h3 pk inp (info ++ [0x01]) st ve
            bOk && bytesToHex (encodeFastR255 pk) == pkH &&
            bytesToHex (encodeFastR255 ve.evaluatedElement) == evalH &&
            bytesToHex prfBytes == proofH &&
            fin == some (hexToBytes outH) && dir == some (hexToBytes outH) && badFin.isNone
      else match RFC9497.blind h1 inp r with
      | none => false
      | some blinded =>
        let bOk := bytesToHex (encodeFastR255 blinded) == blindedH
        if op == "r255_sha512_oprf" then
          match RFC9497.blindEvaluate sk blinded with
          | none => false
          | some ev =>
            let fin := RFC9497.finalize h2 inp r ev
            let dir := RFC9497.evaluate h1 h2 sk inp
            bOk && bytesToHex (encodeFastR255 ev) == evalH &&
            fin == some (hexToBytes outH) && dir == some (hexToBytes outH)
        else if op == "r255_sha512_voprf" then
          let pk := sk • fastR255Gen
          let nonce : ZMod q := (bytesToNatLE (hexToBytes proofRandH) : ZMod q)
          let hashes := r255DLEQHashes Wire.modeVOPRF
          match RFC9497.voprfBlindEvaluate fastR255Gen hashes sk blinded nonce with
          | none => false
          | some ve =>
            let prfBytes := natToBytesLE 32 ve.proof.c.val ++ natToBytesLE 32 ve.proof.s.val
            let fin := RFC9497.voprfFinalize fastR255Gen hashes h2 pk inp r blinded ve
            let badFin := RFC9497.voprfFinalize fastR255Gen hashes h2 pk inp r blinded
              { ve with proof := ⟨ve.proof.c + 1, ve.proof.s⟩ }
            bOk && bytesToHex (encodeFastR255 pk) == pkH &&
            bytesToHex (encodeFastR255 ve.evaluatedElement) == evalH &&
            bytesToHex prfBytes == proofH &&
            fin == some (hexToBytes outH) && badFin.isNone
        else false
    else
      let q := P256.p256N
      let sk : ZMod q := (os2ip (hexToBytes skH) : ZMod q)
      let r := mkUnitModDefault q (os2ip (hexToBytes blindH)) (by decide)
      let modeByte : Byte :=
        if op.endsWith "_voprf" then Wire.modeVOPRF
        else if op.endsWith "_poprf" then Wire.modePOPRF
        else Wire.modeOPRF
      let h1 (x : List Byte) : FastP256 :=
        let dst := Wire.hashToGroupDST modeByte Wire.p256Sha256.suiteIDBytes
        let P := ((HashToCurve.p256HashToCurveSuite dst).hashToCurve x).getD 0
        FastElem.ofCarrier ⟨P, P256.mem_zmultiples_G P⟩
      let h2 (x : List Byte) (unb : FastP256) : List Byte :=
        SHA2.sha256Bytes ((Wire.finalizeInput x (encodeFastP256Comp unb)).getD [])
      let h2Poprf (x inf : List Byte) (unb : FastP256) : List Byte :=
        SHA2.sha256Bytes ((Wire.poprfFinalizeInput x inf (encodeFastP256Comp unb)).getD [])
      let h3 (inf : List Byte) : ZMod q :=
        p256HashToScalar Wire.modePOPRF ((Wire.framedInfo inf).getD [])
      if modeByte == Wire.modePOPRF then
        let pk := sk • fastP256Gen
        match RFC9497.poprfBlind fastP256Gen h1 h3 pk inp info r with
        | none => false
        | some st =>
          let bOk := bytesToHex (encodeFastP256Comp st.blinded) == blindedH
          let nonce : ZMod q := (os2ip (hexToBytes proofRandH) : ZMod q)
          let hashes := p256DLEQHashes Wire.modePOPRF
          match RFC9497.poprfBlindEvaluate fastP256Gen hashes h3 sk info st.blinded nonce with
          | none => false
          | some ve =>
            let prfBytes := (i2osp 32 ve.proof.c.val).getD [] ++ (i2osp 32 ve.proof.s.val).getD []
            let fin := RFC9497.poprfFinalize fastP256Gen hashes h2Poprf h3 pk inp info st ve
            let dir := RFC9497.poprfEvaluate h1 h2Poprf h3 sk inp info
            let badFin := RFC9497.poprfFinalize
              fastP256Gen hashes h2Poprf h3 pk inp (info ++ [0x01]) st ve
            bOk && bytesToHex (encodeFastP256Comp pk) == pkH &&
            bytesToHex (encodeFastP256Comp ve.evaluatedElement) == evalH &&
            bytesToHex prfBytes == proofH &&
            fin == some (hexToBytes outH) && dir == some (hexToBytes outH) && badFin.isNone
      else match RFC9497.blind h1 inp r with
      | none => false
      | some blinded =>
        let bOk := bytesToHex (encodeFastP256Comp blinded) == blindedH
        if op == "p256_sha256_oprf" then
          match RFC9497.blindEvaluate sk blinded with
          | none => false
          | some ev =>
            let fin := RFC9497.finalize h2 inp r ev
            let dir := RFC9497.evaluate h1 h2 sk inp
            bOk && bytesToHex (encodeFastP256Comp ev) == evalH &&
            fin == some (hexToBytes outH) && dir == some (hexToBytes outH)
        else if op == "p256_sha256_voprf" then
          let pk := sk • fastP256Gen
          let nonce : ZMod q := (os2ip (hexToBytes proofRandH) : ZMod q)
          let hashes := p256DLEQHashes Wire.modeVOPRF
          match RFC9497.voprfBlindEvaluate fastP256Gen hashes sk blinded nonce with
          | none => false
          | some ve =>
            let prfBytes := (i2osp 32 ve.proof.c.val).getD [] ++ (i2osp 32 ve.proof.s.val).getD []
            let fin := RFC9497.voprfFinalize fastP256Gen hashes h2 pk inp r blinded ve
            let badFin := RFC9497.voprfFinalize fastP256Gen hashes h2 pk inp r blinded
              { ve with proof := ⟨ve.proof.c, ve.proof.s + 1⟩ }
            bOk && bytesToHex (encodeFastP256Comp pk) == pkH &&
            bytesToHex (encodeFastP256Comp ve.evaluatedElement) == evalH &&
            bytesToHex prfBytes == proofH &&
            fin == some (hexToBytes outH) && badFin.isNone
        else false
  | _ => false

/-! ### 8. Row Dispatcher & Result Accounting -/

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

def evalRow (cols : List String) : Except FailureRecord String :=
  match cols with
  | "rfc9605_sframe" :: "header_ok" :: cid :: kidS :: ctrS :: encH :: _ =>
    let h : Protocols.SFrame.Header := ⟨kidS.toNat!, ctrS.toNat!⟩
    let enc := Protocols.SFrame.encodeHeader h
    let dec := Protocols.SFrame.decodeHeader (hexToBytes encH)
    let stream := Protocols.SFrame.parseHeader (hexToBytes encH ++ [0xaa])
    if enc.map bytesToHex == some encH && dec == some h && stream == some (h, [0xaa]) then
      .ok "rfc9605_sframe"
    else
      .error ⟨"rfc9605_sframe", "header_ok", cid,
        "CslibFrontier/Crypto/Protocols/SFrame/Spec.lean",
        "Cslib.Crypto.Protocols.SFrame.encodeHeader", 380, encH,
        match enc with | some b => bytesToHex b | none => "none"⟩

  | "rfc9605_sframe" :: "header_reject" :: cid :: badH :: _ =>
    let dec := Protocols.SFrame.decodeHeader (hexToBytes badH)
    if dec.isNone then .ok "rfc9605_sframe"
    else .error ⟨"rfc9605_sframe", "header_reject", cid,
      "CslibFrontier/Crypto/Protocols/SFrame/Spec.lean",
      "Cslib.Crypto.Protocols.SFrame.decodeHeader", 380, "none", "some"⟩

  | "rfc9605_sframe" :: "ctr_hmac" :: cid :: csS :: keyH :: encKH :: authKH ::
      nonceH :: aadH :: ptH :: ctH :: _ =>
    match Protocols.SFrame.CipherSuite.fromId csS.toNat! with
    | none => .error ⟨"rfc9605_sframe", "ctr_hmac", cid,
        "CslibFrontier/Crypto/Protocols/SFrame/Spec.lean",
        "Cslib.Crypto.Protocols.SFrame.CipherSuite.fromId", 175, csS, "none"⟩
    | some suite =>
      let key := hexToBytes keyH
      let nonce := hexToBytes nonceH
      let aad := hexToBytes aadH
      let pt := hexToBytes ptH
      let ct := hexToBytes ctH
      let sub := Protocols.SFrame.deriveCtrHmacSubkeys key
      let enc := Protocols.SFrame.ctrHmacEncrypt suite.tagLen key nonce aad pt
      let dec := Protocols.SFrame.ctrHmacDecrypt suite.tagLen key nonce aad ct
      let badDec := Protocols.SFrame.ctrHmacDecrypt suite.tagLen key nonce aad
        (flipByteAt ct.length.pred ct)
      let ok := sub == (hexToBytes encKH, hexToBytes authKH) &&
        enc == some ct && dec == some pt && badDec.isNone
      if ok then .ok "rfc9605_sframe"
      else .error ⟨"rfc9605_sframe", "ctr_hmac", cid,
        "CslibFrontier/Crypto/Protocols/SFrame/Spec.lean",
        "Cslib.Crypto.Protocols.SFrame.ctrHmacEncrypt", 989, ctH,
        match enc with | some c => bytesToHex c | none => "none"⟩

  | "rfc9605_sframe" :: "sframe_e2e" :: cid :: csS :: kidS :: ctrS :: baseKH ::
      keyLblH :: saltLblH :: secH :: sfKeyH :: sfSaltH :: metaH ::
      nonceH :: aadH :: ptH :: ctH :: _ =>
    match Protocols.SFrame.CipherSuite.fromId csS.toNat! with
    | none => .error ⟨"rfc9605_sframe", "sframe_e2e", cid,
        "CslibFrontier/Crypto/Protocols/SFrame/Spec.lean",
        "Cslib.Crypto.Protocols.SFrame.CipherSuite.fromId", 175, csS, "none"⟩
    | some suite =>
      let kid := kidS.toNat!; let ctr := ctrS.toNat!
      let h : Protocols.SFrame.Header := ⟨kid, ctr⟩
      let baseK := hexToBytes baseKH; let metaB := hexToBytes metaH
      let pt := hexToBytes ptH; let ctExp := hexToBytes ctH
      let sfSalt := hexToBytes sfSaltH
      let kdfOk :=
        Protocols.SFrame.sframeKeyLabel suite kid == some (hexToBytes keyLblH) &&
        Protocols.SFrame.sframeSaltLabel suite kid == some (hexToBytes saltLblH) &&
        Protocols.SFrame.deriveSecret suite baseK == hexToBytes secH &&
        Protocols.SFrame.deriveKeySalt suite kid baseK ==
          some ⟨hexToBytes sfKeyH, sfSalt⟩ &&
        Protocols.SFrame.deriveNonce suite.nonceLen sfSalt ctr ==
          some (hexToBytes nonceH) &&
        ((Protocols.SFrame.encodeHeader h).map fun hdr =>
          Protocols.SFrame.frameAAD hdr metaB) == some (hexToBytes aadH) &&
        (Protocols.SFrame.ratchetBaseKey suite baseK).length == suite.hashLen
      let frameOk :=
        if suite.isCtrHmac then
          let keyFn := fun k => if k == kid then some baseK else none
          let enc := Protocols.SFrame.sframeCtrHmacEncrypt suite baseK h metaB pt
          let dec := Protocols.SFrame.sframeCtrHmacDecrypt suite keyFn metaB ctExp
          let bad := Protocols.SFrame.sframeCtrHmacDecrypt suite keyFn metaB
            (flipByteAt (ctExp.length - 1) ctExp)
          enc == some ctExp && dec == some pt && bad.isNone
        else
          let aead :=
            if suite == .aes128GcmSha256_128 then aes128GcmNonceCipher
            else aes256GcmNonceCipher
          let ks (k : Nat) :=
            if k == kid then Protocols.SFrame.deriveKeySalt suite k baseK else none
          let enc := Protocols.SFrame.sframeEncryptWith aead suite ks h metaB pt
          let dec := Protocols.SFrame.sframeDecryptWith aead suite ks metaB ctExp
          let bad := Protocols.SFrame.sframeDecryptWith aead suite ks metaB
            (flipByteAt (ctExp.length - 1) ctExp)
          enc == some ctExp && dec == some pt && bad.isNone
      if kdfOk && frameOk then .ok "rfc9605_sframe"
      else .error ⟨"rfc9605_sframe", "sframe_e2e", cid,
        "CslibFrontier/Crypto/Protocols/SFrame/Spec.lean",
        "Cslib.Crypto.Protocols.SFrame.sframeCtrHmacEncrypt", 1083, ctH, "mismatch"⟩

  | "rfc9381_ecvrf" :: "ecvrf_tai" :: cid :: skH :: pkH :: alphaH :: hH :: piH :: betaH :: _ =>
    let sk := hexToBytes skH; let pk := hexToBytes pkH; let alpha := hexToBytes alphaH
    let piExp := hexToBytes piH; let betaExp := hexToBytes betaH
    let ok :=
      Ed25519.keygen sk == pk &&
      Protocols.ECVRF.encodeToCurveTAI pk alpha == some (hexToBytes hH) &&
      Protocols.ECVRF.ecvrfProve sk alpha == some piExp &&
      Protocols.ECVRF.ecvrfProofToHash piExp == some betaExp &&
      Protocols.ECVRF.ecvrfVerify pk alpha piExp == some betaExp &&
      (Protocols.ECVRF.ecvrfVerify pk alpha (flipByteAt 0 piExp)).isNone
    if ok then .ok "rfc9381_ecvrf"
    else .error ⟨"rfc9381_ecvrf", "ecvrf_tai", cid,
      "CslibFrontier/Crypto/Protocols/ECVRF/Spec.lean",
      "Cslib.Crypto.Protocols.ECVRF.ecvrfProve", 240, piH, "mismatch"⟩

  | "rfc9381_ecvrf" :: "cctv_ed25519" :: cid :: pkH :: msgH :: sigH :: flagsS :: _ =>
    let pk := hexToBytes pkH; let msg := hexToBytes msgH; let sig := hexToBytes sigH
    let flags := if flagsS == "valid_canonical" then [] else flagsS.splitOn ","
    let hasFlag (f : String) : Bool := flags.contains f
    let nonCanonA := hasFlag "non_canonical_A"
    let nonCanonR := hasFlag "non_canonical_R"
    let lowOrderA := hasFlag "low_order_A"
    let lowOrderR := hasFlag "low_order_R"
    let lowCompA := hasFlag "low_order_component_A"
    let lowCompR := hasFlag "low_order_component_R"
    let lowRes := hasFlag "low_order_residue"
    let decA := Ed25519.decodePoint pk
    let decR := Ed25519.decodePoint (sig.take 32)
    let clsOk :=
      decA.isNone == nonCanonA && decR.isNone == nonCanonR &&
      (match decA, decR with
       | some A, some R =>
         Protocols.EdDSABUFF.isSmallOrderPoint A == lowOrderA &&
         Protocols.EdDSABUFF.isSmallOrderPoint R == lowOrderR &&
         Protocols.EdDSABUFF.isPrimeOrderPoint A == !lowCompA &&
         Protocols.EdDSABUFF.isPrimeOrderPoint R == !lowCompR
       | _, _ => true)
    let expCof := !nonCanonA && !nonCanonR
    let expCfl := expCof && !lowRes
    let expStrict := expCfl && !lowOrderA && !lowCompA && !lowCompR
    let expRejR := expCfl && !lowOrderR
    let polRejR := { Protocols.EdDSABUFF.rfc8032CofactorlessPolicy with rejectSmallOrderR := true }
    let polOk :=
      Ed25519.verify pk msg sig == expCof &&
      Protocols.EdDSABUFF.verifyWithPolicy
        Protocols.EdDSABUFF.rfc8032CofactoredPolicy pk msg sig == expCof &&
      Protocols.EdDSABUFF.verifyCofactorless pk msg sig == expCfl &&
      Protocols.EdDSABUFF.verifyStrict pk msg sig == expStrict &&
      Protocols.EdDSABUFF.verifyWithPolicy polRejR pk msg sig == expRejR
    if clsOk && polOk then .ok "rfc9381_ecvrf"
    else .error ⟨"rfc9381_ecvrf", "cctv_ed25519", cid,
      "CslibFrontier/Crypto/Protocols/EdDSABUFF/Taxonomy.lean",
      "Cslib.Crypto.Protocols.EdDSABUFF.verifyWithPolicy", 125, flagsS, "policy_mismatch"⟩

  | "rfc9380_hash_to_curve" :: op :: cid :: rest =>
    if op == "p256_ro" || op == "p256_nu" then
      match rest with
      | dstH :: msgH :: pxH :: pyH :: _ =>
        let dst := hexToBytes dstH; let msg := hexToBytes msgH
        let expPt : P256.AffineNat := ⟨os2ip (hexToBytes pxH), os2ip (hexToBytes pyH)⟩
        let suiteH2c := HashToCurve.p256HashToCurveSuite dst
        let ok :=
          if op == "p256_ro" then
            HashToCurve.p256HashToCurveRaw dst msg == some (some expPt) &&
            (suiteH2c.hashToCurve msg).map P256.toRaw == some (some expPt)
          else
            (suiteH2c.encodeToCurve msg).map P256.toRaw == some (some expPt)
        if ok then .ok "rfc9380_hash_to_curve"
        else .error ⟨"rfc9380_hash_to_curve", op, cid,
          "CslibFrontier/Crypto/Primitives/Curves/HashToCurve.lean",
          "Cslib.Crypto.HashToCurve.p256HashToCurveSuite", 520, pxH, "mismatch"⟩
      | _ => malformedRow "rfc9380_hash_to_curve" op cid rest
    else
      match rest with
      | dstH :: msgH :: lenS :: ubH :: _ =>
        let res :=
          if op == "xmd_sha256" then
            HashToCurve.expandMessageXmdSHA256 (hexToBytes msgH) (hexToBytes dstH) lenS.toNat!
          else
            HashToCurve.expandMessageXmdSHA512 (hexToBytes msgH) (hexToBytes dstH) lenS.toNat!
        let got := match res with | some b => bytesToHex b | none => "none"
        if got == ubH then .ok "rfc9380_hash_to_curve"
        else .error ⟨"rfc9380_hash_to_curve", op, cid,
          "CslibFrontier/Crypto/Primitives/Curves/HashToCurve.lean",
          "Cslib.Crypto.HashToCurve.expandMessageXmd", 205, ubH, got⟩
      | _ => malformedRow "rfc9380_hash_to_curve" op cid rest

  | "rfc9496_ristretto255" :: "generator_mul" :: cid :: kS :: encH :: _ =>
    let k := kS.toNat!
    let pt := (k : ZMod Ed25519.ell25519) • fastR255Gen
    let enc := encodeFastR255 pt
    let dec := decodeFastR255 (hexToBytes encH)
    if bytesToHex enc == encH && dec == some pt then .ok "rfc9496_ristretto255"
    else .error ⟨"rfc9496_ristretto255", "generator_mul", cid,
      "CslibFrontier/Crypto/Primitives/Curves/Ristretto255.lean",
      "Cslib.Crypto.Ristretto255.encode", 720, encH, bytesToHex enc⟩

  | "rfc9496_ristretto255" :: "decode_invalid" :: cid :: badH :: _ =>
    if (Ristretto255.decode (hexToBytes badH)).isNone then .ok "rfc9496_ristretto255"
    else .error ⟨"rfc9496_ristretto255", "decode_invalid", cid,
      "CslibFrontier/Crypto/Primitives/Curves/Ristretto255.lean",
      "Cslib.Crypto.Ristretto255.decode", 730, "none", "some"⟩

  | "rfc9496_ristretto255" :: "from_uniform_bytes" :: cid :: inpH :: outH :: _ =>
    let got := ristrettoFromUniformBytesRaw (hexToBytes inpH)
    if bytesToHex got == outH && (Ristretto255.decode got).isSome then .ok "rfc9496_ristretto255"
    else .error ⟨"rfc9496_ristretto255", "from_uniform_bytes", cid,
      "CslibFrontier/Crypto/Primitives/Curves/Ristretto255.lean",
      "Cslib.Crypto.Ristretto255.encodeExtNat", 77, outH, bytesToHex got⟩

  | "rfc9496_ristretto255" :: "sqrt_ratio_m1" :: cid :: uH :: vH :: wsS :: rH :: _ =>
    let u := bytesToNatLE (hexToBytes uH)
    let v := bytesToNatLE (hexToBytes vH)
    let (ws, r) := Ristretto255.sqrtRatioM1Nat u v
    let gotR := bytesToHex (natToBytesLE 32 r)
    if ws == (wsS == "1") && gotR == rH then .ok "rfc9496_ristretto255"
    else .error ⟨"rfc9496_ristretto255", "sqrt_ratio_m1", cid,
      "CslibFrontier/Crypto/Primitives/Curves/Ristretto255/Group.lean",
      "Cslib.Crypto.Ristretto255.sqrtRatioM1Nat", 158, wsS ++ ":" ++ rH,
      (if ws then "1:" else "0:") ++ gotR⟩

  | "rfc9591_frost" :: op :: cid :: rest =>
    if evalFrostRow op rest then .ok "rfc9591_frost"
    else .error ⟨"rfc9591_frost", op, cid,
      "CslibFrontier/Crypto/Protocols/FROST.lean",
      "Cslib.Crypto.Protocols.FROST.verify", 241, "true", "false"⟩

  | "rfc9807_opaque" :: op :: cid :: rest =>
    if evalOpaqueRow op rest then .ok "rfc9807_opaque"
    else .error ⟨"rfc9807_opaque", op, cid,
      "CslibFrontier/Crypto/Protocols/PAKE/OPAQUE/Protocol.lean",
      "Cslib.Crypto.Protocols.PAKE.OPAQUE.generateKE3", 629, "true", "false"⟩

  | "rfc9420_mls" :: "tree_math_pow2" :: cid ::
      nLS :: rootS :: leftS :: rightS :: parS :: sibS :: _ =>
    if evalMlsTreeMath nLS.toNat! rootS leftS rightS parS sibS then .ok "rfc9420_mls"
    else .error ⟨"rfc9420_mls", "tree_math_pow2", cid,
      "CslibFrontier/Crypto/Protocols/Messaging/TreeKEM.lean",
      "Cslib.Crypto.Protocols.Messaging.TreeKEM.NodePos", 155, "true", "false"⟩

  | "rfc9420_mls" :: op :: cid :: prevInitH :: commitH :: ctxH :: pskH :: joinerH ::
      welcomeH :: encH :: expH :: authH :: extH :: confH :: membH :: resPskH :: initH :: _ =>
    let use512 := op == "key_schedule_sha512"
    let nh := if use512 then 64 else 32
    let hkdfExt := if use512 then HKDF.hkdfExtractSHA512 else HKDF.hkdfExtractSHA256
    let hkdfExp := if use512 then HKDF.hkdfExpandSHA512 else HKDF.hkdfExpandSHA256
    let ctxBytes := hexToBytes ctxH
    let pskBytes := hexToBytes pskH
    let deriveSec (sec : List Byte) (lbl : String) : List Byte :=
      mlsExpandWithLabel hkdfExp sec lbl [] nh
    let sched : Protocols.Messaging.MLS.MLSSchedule (List Byte) (List Byte) := {
      extractJoiner := fun prevInit commitSec c =>
        mlsExpandWithLabel hkdfExp (hkdfExt prevInit commitSec) "joiner" c nh
      extractEpoch := fun joiner c =>
        mlsExpandWithLabel hkdfExp (hkdfExt joiner pskBytes) "epoch" c nh
      deriveApplication := fun ep => deriveSec ep "encryption"
      deriveConfirmation := fun ep => deriveSec ep "confirm"
      deriveNextInit := fun ep => deriveSec ep "init"
    }
    let epOut := sched.deriveEpoch (hexToBytes prevInitH) (hexToBytes commitH) ctxBytes
    let memberSec := hkdfExt epOut.joinerSecret pskBytes
    let welcome := deriveSec memberSec "welcome"
    let ok :=
      bytesToHex epOut.joinerSecret == joinerH &&
      bytesToHex welcome == welcomeH &&
      bytesToHex epOut.applicationSecret == encH &&
      bytesToHex (deriveSec epOut.epochSecret "exporter") == expH &&
      bytesToHex (deriveSec epOut.epochSecret "authentication") == authH &&
      bytesToHex (deriveSec epOut.epochSecret "external") == extH &&
      bytesToHex epOut.confirmationKey == confH &&
      bytesToHex (deriveSec epOut.epochSecret "membership") == membH &&
      bytesToHex (deriveSec epOut.epochSecret "resumption") == resPskH &&
      bytesToHex epOut.nextInitSecret == initH
    if ok then .ok "rfc9420_mls"
    else .error ⟨"rfc9420_mls", op, cid,
      "CslibFrontier/Crypto/Protocols/Messaging/MLS.lean",
      "Cslib.Crypto.Protocols.Messaging.MLS.MLSSchedule.deriveEpoch", 162, joinerH,
      bytesToHex epOut.joinerSecret⟩

  | "rfc9180_hpke" :: "hpke_vector" :: cid :: rest =>
    if evalHpkeRow rest then .ok "rfc9180_hpke"
    else .error ⟨"rfc9180_hpke", "hpke_vector", cid,
      "CslibFrontier/Crypto/Protocols/HPKE/Spec.lean",
      "Cslib.Crypto.Protocols.HPKE.keySchedule", 626, "true", "false"⟩

  | "rfc9458_ohttp" :: "ohttp_app_a" :: cid :: kidS :: kemS :: kdfS :: aeadS ::
      skRH :: pkRH :: skEH :: encH :: reqH :: encReqH ::
      respH :: respNonceH :: aeadKH :: aeadNH :: encRespH :: _ =>
    match buildHpkeSuite kemS.toNat! kdfS.toNat! aeadS.toNat!,
          Protocols.OHTTP.encodeHeader kidS.toNat! kemS.toNat! kdfS.toNat! aeadS.toNat! with
    | some suite, some hdrBytes =>
      -- 1. RFC 9458 Appendix A complete X25519 + HKDF-SHA256 + AES-128-GCM wire check
      let kSid := (Protocols.HPKE.kemSuiteId 0x0020).getD []
      let dh := Curve25519.x25519 (hexToBytes skEH) (hexToBytes pkRH)
      let dhR := Curve25519.x25519 (hexToBytes skRH) (hexToBytes encH)
      let eaePrk := Protocols.HPKE.labeledExtract HKDF.byteKDFSHA256 kSid []
        Protocols.HPKE.HPKELabel.eaePrk.toBytes dh
      let kemCtx := hexToBytes encH ++ hexToBytes pkRH
      let ss := (Protocols.HPKE.labeledExpand HKDF.byteKDFSHA256 kSid eaePrk
        Protocols.HPKE.HPKELabel.sharedSecret.toBytes kemCtx 32).getD []
      let reqInfo := Protocols.OHTTP.ohttpRequestInfo hdrBytes
      let appAOk :=
        match Protocols.HPKE.keySchedule suite .modeBase ss reqInfo [] [] with
        | none => false
        | some kso =>
          let ctx0 := HPKEState.ofKeySchedule kso
          match HPKEContext.seal suite ⟨ctx0⟩ [] (hexToBytes reqH),
                HPKEContext.open suite ⟨ctx0⟩ [] ((hexToBytes encReqH).drop 39) with
          | some (ctReq, client), some (ptReq, gateway) =>
            let wireReq : Protocols.OHTTP.EncapsulatedRequest := ⟨hdrBytes, hexToBytes encH, ctReq⟩
            let rKeys := Protocols.OHTTP.deriveResponseKeys suite gateway.toHPKEState
              (hexToBytes encH) (hexToBytes respNonceH) Protocols.OHTTP.ohttpResponseLabel
            let encResp := Protocols.OHTTP.encapsulateResponse suite gateway (hexToBytes encH)
              (hexToBytes respNonceH) (hexToBytes respH)
            let decResp := encResp.bind
              (Protocols.OHTTP.decapsulateResponse suite client (hexToBytes encH))
            let encRespBytes := encResp.map Protocols.OHTTP.EncapsulatedResponse.toBytes
            dh == dhR &&
            bytesToHex wireReq.toBytes == encReqH &&
            ptReq == hexToBytes reqH &&
            rKeys == some ⟨hexToBytes aeadKH, hexToBytes aeadNH⟩ &&
            encRespBytes == some (hexToBytes encRespH) &&
            decResp == some (hexToBytes respH)
          | _, _ => false
      -- 2. Group-level OHTTP & Chunked OHTTP round-trip + prefix-truncation rejection over FastP256
      let p256Ok :=
        match buildHpkeSuite 0x0010 0x0001 0x0001 with
        | none => false
        | some suiteP =>
          let dhkem := p256DhkemParams HKDF.byteKDFSHA256 (by decide)
          let hdrP := Protocols.OHTTP.OHTTPHeader.ofSuite 1 (by decide) suiteP
          let skRP := mkUnitModDefault P256.p256N 7 (by decide)
          let skEP := mkUnitModDefault P256.p256N 11 (by decide)
          let pkRP := dhkem.pkOfSk skRP
          let stdOk :=
            match Protocols.OHTTP.encapsulateRequest
                dhkem suiteP hdrP pkRP (hexToBytes reqH) skEP with
            | none => false
            | some (eReq, _) =>
              match Protocols.OHTTP.decapsulateRequest dhkem suiteP hdrP skRP eReq with
              | some (dReq, _) => dReq == hexToBytes reqH
              | none => false
          let chunks := [asciiBytes "chunk-0", asciiBytes "chunk-1"]
          let chkOk :=
            match Protocols.OHTTP.encapsulateChunkedRequest dhkem suiteP hdrP pkRP chunks skEP with
            | none => false
            | some (cReq, _) =>
              let fullDec := Protocols.OHTTP.decapsulateChunkedRequest dhkem suiteP hdrP skRP cReq
              let truncDec := Protocols.OHTTP.decapsulateChunkedRequest dhkem suiteP hdrP skRP
                { cReq with chunks := cReq.chunks.take 1 }
              (fullDec.map Prod.fst) == some chunks && truncDec.isNone
          stdOk && chkOk
      if appAOk && p256Ok then .ok "rfc9458_ohttp"
      else .error ⟨"rfc9458_ohttp", "ohttp_app_a", cid,
        "CslibFrontier/Crypto/Protocols/OHTTP/Spec.lean",
        "Cslib.Crypto.Protocols.OHTTP.encapsulateRequest", 478, encReqH, "mismatch"⟩
    | _, _ =>
      .error ⟨"rfc9458_ohttp", "ohttp_app_a", cid,
        "CslibFrontier/Crypto/Protocols/OHTTP/Spec.lean",
        "Cslib.Crypto.Protocols.OHTTP.encodeHeader", 144, "some", "none"⟩

  | "rfc9497_oprf" :: op :: cid :: rest =>
    if evalOprfRow op rest then .ok "rfc9497_oprf"
    else .error ⟨"rfc9497_oprf", op, cid,
      "CslibFrontier/Crypto/Protocols/OPRF/RFC9497/Spec.lean",
      "Cslib.Crypto.Protocols.OPRF.RFC9497.blind", 172, "true", "false"⟩

  | "rfc9578_privacy_pass" :: "privacypass_a1" :: cid ::
      _skIH :: pkIH :: chalH :: nonceH :: _blindH :: reqH :: respH :: tokH :: _ =>
    let pkI := hexToBytes pkIH; let chalB := hexToBytes chalH
    let nonceB := hexToBytes nonceH; let reqB := hexToBytes reqH
    let respB := hexToBytes respH; let tokB := hexToBytes tokH
    let chalDig := SHA2.sha256Bytes chalB
    let tokKeyId := SHA2.sha256Bytes pkI
    let tid := Protocols.PrivacyPass.truncatedKeyId tokKeyId
    let tiRec : Protocols.PrivacyPass.TokenInput :=
      ⟨Protocols.PrivacyPass.tokenTypeVOPRF, nonceB, chalDig, tokKeyId⟩
    let wireOk :=
      match Protocols.PrivacyPass.parseTokenChallenge chalB,
            Protocols.PrivacyPass.tokenInput tiRec,
            Protocols.PrivacyPass.parseTokenRequest 49 reqB,
            Protocols.PrivacyPass.parseTokenResponse 49 96 respB,
            Protocols.PrivacyPass.parseToken 48 tokB with
      | some cParsed, some tiBytes, some rParsed, some rsParsed, some tParsed =>
        Protocols.PrivacyPass.serializeTokenChallenge cParsed == some chalB &&
        tiBytes.length == 98 &&
        tokB.take 98 == tiBytes &&
        Protocols.PrivacyPass.parseTokenInput tiBytes == some tiRec &&
        rParsed.tokenType == Protocols.PrivacyPass.tokenTypeVOPRF &&
        rParsed.truncatedTokenKeyId == tid &&
        Protocols.PrivacyPass.serializeTokenRequest 49 rParsed == some reqB &&
        Protocols.PrivacyPass.serializeTokenResponse 49 96 rsParsed == some respB &&
        Protocols.PrivacyPass.serializeToken 48 tParsed == some tokB &&
        (Protocols.PrivacyPass.parseToken 48 (tokB.take 145)).isNone &&
        (Protocols.PrivacyPass.parseTokenRequest 33 reqB).isNone
      | _, _, _, _, _ => false
    -- End-to-end group-level VOPRF Privacy Pass issuance & redemption over FastP256
    let q := P256.p256N
    let h1 (x : List Byte) : FastP256 :=
      let dst := Wire.hashToGroupDST Wire.modeVOPRF Wire.p256Sha256.suiteIDBytes
      let P := ((HashToCurve.p256HashToCurveSuite dst).hashToCurve x).getD 0
      FastElem.ofCarrier ⟨P, P256.mem_zmultiples_G P⟩
    let h2 (x : List Byte) (unb : FastP256) : List Byte :=
      SHA2.sha256Bytes ((Wire.finalizeInput x (encodeFastP256Comp unb)).getD [])
    let hashes := p256DLEQHashes Wire.modeVOPRF
    let skP : ZMod q := 42
    let pkP := skP • fastP256Gen
    let rP := mkUnitModDefault q 19 (by decide)
    let protoOk :=
      match Protocols.PrivacyPass.createTokenRequest h1 nonceB chalDig tokKeyId rP with
      | none => false
      | some bReq =>
        let badTidOk :=
          (Protocols.PrivacyPass.issueToken fastP256Gen hashes skP (tid + 1) bReq 77).isNone
        match Protocols.PrivacyPass.issueToken fastP256Gen hashes skP tid bReq 77 with
        | none => false
        | some vResp =>
          match Protocols.PrivacyPass.finalizeToken
              fastP256Gen hashes h2 pkP nonceB chalDig tokKeyId rP bReq vResp with
          | none => false
          | some tokP =>
            let badTok := { tokP with authenticator := flipByteAt 0 tokP.authenticator }
            badTidOk &&
            Protocols.PrivacyPass.verifyToken h1 h2 skP tokP &&
            Protocols.PrivacyPass.redeemToken h1 h2 skP chalDig tokKeyId tokP &&
            !Protocols.PrivacyPass.verifyToken h1 h2 skP badTok
    if wireOk && protoOk then .ok "rfc9578_privacy_pass"
    else .error ⟨"rfc9578_privacy_pass", "privacypass_a1", cid,
      "CslibFrontier/Crypto/Protocols/PrivacyPass/Spec.lean",
      "Cslib.Crypto.Protocols.PrivacyPass.parseToken", 729, tokH, "mismatch"⟩

  | other =>
    .error ⟨other.headD "unknown", "parse_error", "malformed_row", "", "", 0, "valid_row",
      String.intercalate "," other⟩

end CryptoVectors.Protocols

open CryptoVectors.Protocols

def main (args : List String) : IO UInt32 := do
  let tsvPath := args.getD 0
    "vectors/protocols.tsv"
  let outPath := args.getD 1
    "results/protocols_results.json"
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
    match evalRow cols with
    | .ok s =>
      totalPassed := totalPassed + 1
      suiteCounts := bumpSuite suiteCounts s true
    | .error f =>
      totalFailed := totalFailed + 1
      suiteCounts := bumpSuite suiteCounts f.suite false
      failures := failures ++ [f]
    if totalRun % 50 == 0 then
      let opName := cols.getD 1 ""
      IO.println (
        s!"[ProtocolsRunner] progress: {totalRun}/{lines.length} " ++
        s!"[{sname}:{opName}] (pass={totalPassed}, fail={totalFailed})")
      (← IO.getStdout).flush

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
    "  \"runner\": \"ProtocolsRunner.lean\",",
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
    s!"[ProtocolsRunner] DONE: suites={suiteOrder.length} " ++
    s!"run={totalRun} passed={totalPassed} failed={totalFailed}")
  return 0
