/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.ProxyReEncryption.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontierTests.Crypto.Pairing

/-!
# Proxy re-encryption concrete instances, word-level checks, and `InvDBDH` nonvacuity

An ordinary private `module` client of `CslibFrontier.Crypto.Computational.ProxyReEncryption` and
`CslibFrontier.Crypto.Computational.ProxyReEncryption.Security`:

1. **Algebraic concrete instances (`BBS` over `ZMod 7`, `AFGH` and `zeroPairing11` over
   `ZMod 11`):** executability, wrong-key/zero-key boundary witnesses, and degenerate zero-pairing
   check via `decide +kernel`.
2. **Word-level correctness, collusion, and validation checks:** exercises `BBS` and `AFGH`
   re-keying, re-encryption, decryption, and delegatee-proxy weak-key recovery over `ZMod 7`, plus
   concrete subgroup, canonical-framing, scalar-range, non-bit, and non-identity rejection witnesses
   over `schnorrDecodableGroups` (`p = 31, q = 5`) and `cofactor2PairingFamily` (`q = 5`).
3. **Nonvacuity witness (`not_invDBDH_const`):** proves that `InvDBDH` fails on every constant
   fixed-group setup law `fun _ => PMF.pure d`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ProxyReEncryptionSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.ProxyReEncryption Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

/-! ### 1. Algebraic `BBS` (`ZMod 7`) and `AFGH` (`ZMod 11`) instances -/

private def pk7 (a : ZMod 7) : ZMod 7 := a • (3 : ZMod 7)

/-- Bidirectional `BBS` over `ZMod 7`: re-encryption round-trip, wrong-key mismatch, and zero-key
degeneracy (`a ≠ 0` cannot be dropped). -/
example :
    BBS.dec (q := 7) 5 (BBS.reEnc (BBS.rk (2 : ZMod 7) 5) (BBS.enc (q := 7) 3 (pk7 2) 4 6)) = 4 ∧
      BBS.dec (q := 7) 5 (BBS.enc (q := 7) 3 (pk7 2) 4 6) = 5 ∧
      pk7 0 = 0 ∧ (∀ m r : ZMod 7, (BBS.enc 3 (pk7 0) m r).fst = 0) ∧
      BBS.dec (q := 7) 0 (BBS.enc (q := 7) 3 (pk7 0) 4 6) = 1 ∧ BBS.rk (0 : ZMod 7) 5 = 0 := by
  decide +kernel

/-- `G = GT = ZMod 11` with multiplication as the pairing and generator `2`, so `Z = 4`. -/
private def afgh11 : AFGH.Params 11 (ZMod 11) (ZMod 11) where
  g := 2
  pair := LinearMap.mul (ZMod 11) (ZMod 11)

private def pk11 (a : ZMod 11) : ZMod 11 := a • afgh11.g

private def zeroPairing11 : AFGH.Params 11 (ZMod 11) (ZMod 11) :=
  { afgh11 with pair := 0 }

/-- Unidirectional `AFGH` over `ZMod 11`: target generator and re-key check, zero-key witness at
level 2, and degenerate zero-pairing check (correctness still holds while hiding fails). -/
example :
    afgh11.Z = 4 ∧ afgh11.rk 3 5 = 7 ∧ afgh11.dec2 0 (afgh11.enc2 (pk11 0) 5 2) = 2 ∧
      (∀ m r : ZMod 11, (zeroPairing11.enc2 (pk11 3) m r).snd = m) ∧
      ∀ m r : ZMod 11,
        BBS.dec (q := 11) 5 (zeroPairing11.reEnc (zeroPairing11.rk 3 5)
          (zeroPairing11.enc2 (pk11 3) m r)) = m := by
  decide +kernel

/-! ### 2. Concrete word-level PRE, collusion, and validation checks -/

private abbrev primeTargetPairing : AFGH.TargetDecodablePairing where
  toDecodablePairingGroupFamily := primeDecodablePairing
  decodeT := primeDecode
  decodeT_encode := primeDecode_encode
  encodeT_eq_of_decodeT_eq_some := primeEncode_eq_of_decode_eq_some
  computableInPolyTime_isElemT := computableInPolyTime_primeIsElem

private def cofactor2DecodeT (d : Cofactor2OddPrime) (w : List Bool) : Option (ZMod d.val) :=
  if w == (ofBits w % d.val).bits then some (ofBits w : ZMod d.val) else none

private theorem cofactor2DecodeT_encode (d : Cofactor2OddPrime) (x : ZMod d.val) :
    cofactor2DecodeT d (cofactor2GT.encode d x) = some x := by
  have : NeZero d.val := ⟨d.property.1.ne_zero⟩
  simp only [cofactor2DecodeT, ofBits_bits, Nat.mod_eq_of_lt (ZMod.val_lt x),
    beq_self_eq_true, ↓reduceIte, ZMod.natCast_zmod_val]

private theorem cofactor2EncodeT_eq_of_decodeT_eq_some {d : Cofactor2OddPrime} {w : List Bool}
    {x : ZMod d.val} (h : cofactor2DecodeT d w = some x) : w = cofactor2GT.encode d x := by
  have : NeZero d.val := ⟨d.property.1.ne_zero⟩
  dsimp only [cofactor2DecodeT] at h
  split_ifs at h with heq
  · obtain rfl := Option.some.inj h
    simpa only [cofactor2GT, ZMod.val_natCast] using beq_iff_eq.mp heq

private theorem computableInPolyTime_cofactor2IsElemT :
    ComputableInPolyTime
      (fun p : Cofactor2OddPrime × List Bool => (cofactor2DecodeT p.1 p.2).isSome)
      (encProd encCofactor2OddPrime encBits) encBool := by
  have hval : ComputableInPolyTime (fun d : Cofactor2OddPrime => d.val)
      encCofactor2OddPrime encNat := ComputableInPolyTime.of_eq fun _ => rfl
  have h1 : ComputableInPolyTime (fun p : Cofactor2OddPrime × List Bool => p.1.val)
      (encProd encCofactor2OddPrime encBits) encNat :=
    hval.comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun p : Cofactor2OddPrime × List Bool => p.2)
      (encProd encCofactor2OddPrime encBits) encBits := by fun_prop
  have hmodBits :
      ComputableInPolyTime (fun p : Cofactor2OddPrime × List Bool => (ofBits p.2 % p.1.val).bits)
        (encProd encCofactor2OddPrime encBits) encBits :=
    ((Decoder.nat.computableInPolyTime.comp h2).binary_mod' h1).encoding_comp
  refine (h2.beq hmodBits).of_enc_eq fun p => ?_
  dsimp only [cofactor2DecodeT]
  cases hbeq : p.2 == (ofBits p.2 % p.1.val).bits <;> simp

private def cofactor2TargetPairing : AFGH.TargetDecodablePairing where
  toDecodablePairingGroupFamily := cofactor2PairingFamily.toDecodablePairingGroupFamily
  decodeT := cofactor2DecodeT
  decodeT_encode := cofactor2DecodeT_encode
  encodeT_eq_of_decodeT_eq_some := cofactor2EncodeT_eq_of_decodeT_eq_some
  computableInPolyTime_isElemT := computableInPolyTime_cofactor2IsElemT

private abbrev d7Const : ℕ → PrimeDesc := fun _ => d7

private theorem primeSMul_bits (p : PrimeDesc) (a : ℕ) (x : ZMod p.val) :
    primeSMul (p, a, x.val.bits) = ((a : ZMod p.val) • x).val.bits :=
  primeFields.smul_encode p a x

private theorem primePairEncoded_bits (p : PrimeDesc) (x y : ZMod p.val) :
    primePairEncoded (p, x.val.bits, y.val.bits) = (primePairing.pair p x y).val.bits :=
  primePairing.pairEncoded_encode p x y

private theorem wordSub_primeFields_bits (p : PrimeDesc) (y x : ZMod p.val) :
    primeFields.wordSub p y.val.bits x.val.bits = (y - x).val.bits :=
  primeFields.wordSub_encode p y x

private theorem wordSub_primeSelf_bits (p : PrimeDesc) (y x : ZMod p.val) :
    primeFields.self.toFamily.wordSub p y.val.bits x.val.bits = (y - x).val.bits :=
  primePairing.GT.toFamily.wordSub_encode p y x

private theorem modInv_two_seven : BinaryGcd.modInv 2 7 = 4 := by
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  decide +kernel

private theorem modInv_five_seven : BinaryGcd.modInv 5 7 = 3 := by
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  decide +kernel

private theorem undelimit_encProd_bits (a b : List Bool) :
    undelimit (encProd encBits encBits (a, b)) = a := by
  simp only [encProd_apply, encBits_apply, undelimit_delimit_append]

private theorem dropDelimited_encProd_bits (a b : List Bool) :
    dropDelimited (encProd encBits encBits (a, b)) = b := by
  simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append]

-- Concrete `BBS` re-keying, encoded re-encryption, decryption, and non-bit rejection over `ZMod 7`
-- (`skA = 2`, `skB = 5`, randomness `r = 2`, message `m = 4` -> `c₁ = 4`, `c₂ = 6`).
example :
    let skA := Nat.bits 2
    let skB := Nat.bits 5
    let rk := BBS.bbsReKeyGen primeDecodableFields d7Const 0 skA skB
    let ct := encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits)
    rk = some (Nat.bits 6) ∧
      BBS.bbsDecryptEncoded primeDecodableFields d7Const 0 skA ct = some (Nat.bits 4) ∧
      BBS.bbsDecryptBit primeDecodableFields d7Const 0 skA ct = none ∧
      (rk.bind (fun k => BBS.bbsReEncrypt primeDecodableFields d7Const 0 k ct)).bind
        (BBS.bbsDecryptEncoded primeDecodableFields d7Const 0 skB) = some (Nat.bits 4) := by
  have hrk : BBS.bbsReKeyGen primeDecodableFields d7Const 0 (Nat.bits 2) (Nat.bits 5) =
      some (Nat.bits 6) := by
    simp only [BBS.bbsReKeyGen, ofBits_bits, encNat_apply, beq_self_eq_true,
      modInv_two_seven]
    decide
  have hdec4 : BBS.bbsDecryptEncoded primeDecodableFields d7Const 0 (Nat.bits 2)
      (encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits)) =
      some (Nat.bits 4) := by
    have h4 : primeDecodableFields.isElem (d7, (4 : ZMod 7).val.bits) = true :=
      primeDecodableFields.isElem_encode d7 4
    have h6 : primeDecodableFields.isElem (d7, (6 : ZMod 7).val.bits) = true :=
      primeDecodableFields.isElem_encode d7 6
    dsimp only [BBS.bbsDecryptEncoded, d7Const]
    rw [ofBits_bits, modInv_two_seven, undelimit_encProd_bits, dropDelimited_encProd_bits, h4, h6,
      primeSMul_bits, wordSub_primeFields_bits,
      show ((6 : ZMod 7) - ((4 : ℕ) : ZMod 7) • (4 : ZMod 7)) = (4 : ZMod 7) by decide +kernel]
    decide +kernel
  refine ⟨hrk, hdec4, ?_, ?_⟩
  · simp only [BBS.bbsDecryptBit, hdec4, PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement,
      PrimeOrderGroupFamily.bitElement]
    decide +kernel
  · have h4 : primeDecodableFields.isElem (d7, (4 : ZMod 7).val.bits) = true :=
      primeDecodableFields.isElem_encode d7 4
    have h6 : primeDecodableFields.isElem (d7, (6 : ZMod 7).val.bits) = true :=
      primeDecodableFields.isElem_encode d7 6
    have h3 : primeDecodableFields.isElem (d7, (3 : ZMod 7).val.bits) = true :=
      primeDecodableFields.isElem_encode d7 3
    rw [hrk, Option.bind_some]
    dsimp only [BBS.bbsReEncrypt, d7Const]
    rw [ofBits_bits, undelimit_encProd_bits, dropDelimited_encProd_bits, h4, h6, primeSMul_bits,
      show ((6 : ℕ) : ZMod 7) • (4 : ZMod 7) = (3 : ZMod 7) by decide +kernel]
    have hreEq :
        (if (decide (0 < 6 ∧ 6 < primeDecodableFields.order d7) && (encNat 6 == Nat.bits 6)) &&
            (encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits) ==
              encProd encBits encBits ((4 : ZMod 7).val.bits, (6 : ZMod 7).val.bits)) &&
            true && ((4 : ZMod 7).val.bits != primeDecodableFields.encode d7 0) && true then
          some (encProd encBits encBits ((3 : ZMod 7).val.bits, (6 : ZMod 7).val.bits))
        else none) =
        some (encProd encBits encBits ((3 : ZMod 7).val.bits, (6 : ZMod 7).val.bits)) := by
      decide +kernel
    rw [hreEq, Option.bind_some]
    dsimp only [BBS.bbsDecryptEncoded, d7Const]
    rw [ofBits_bits, modInv_five_seven, undelimit_encProd_bits, dropDelimited_encProd_bits, h3, h6,
      primeSMul_bits, wordSub_primeFields_bits,
      show ((6 : ZMod 7) - ((3 : ℕ) : ZMod 7) • (3 : ZMod 7)) = (4 : ZMod 7) by decide +kernel]
    decide +kernel

private theorem afgh_d7_rk :
    AFGH.afghReKeyGen primeTargetPairing d7Const 0 (Nat.bits 2) (Nat.bits 5) =
      some (Nat.bits 6) := by
  dsimp only [AFGH.afghReKeyGen, d7Const]
  rw [ofBits_bits, ofBits_bits, modInv_two_seven]
  change (if _ then some (primeSMul (d7, 4 * 5 % 7, (1 : ZMod 7).val.bits)) else none) =
    some (Nat.bits 6)
  rw [primeSMul_bits,
    show (((4 * 5 % 7 : ℕ) : ZMod 7) • (1 : ZMod 7)) = (6 : ZMod 7) by decide +kernel]
  decide +kernel

private theorem afgh_d7_weakKey :
    AFGH.afghColludeWeakKey primeTargetPairing d7Const 0 (Nat.bits 5) (Nat.bits 6) =
      some (Nat.bits 4) := by
  have h6 : primeTargetPairing.isElem₀ (d7, (6 : ZMod 7).val.bits) = true :=
    primeTargetPairing.toDecodableG₀.isElem_encode d7 (6 : ZMod 7)
  dsimp only [AFGH.afghColludeWeakKey, d7Const]
  rw [ofBits_bits, modInv_five_seven, show (Nat.bits 6) = (6 : ZMod 7).val.bits by decide, h6]
  change (if _ then some (primeSMul (d7, 3, (6 : ZMod 7).val.bits)) else none) =
    some (Nat.bits 4)
  rw [primeSMul_bits, show ((3 : ℕ) : ZMod 7) • (6 : ZMod 7) = (4 : ZMod 7) by decide +kernel]
  decide +kernel

private theorem afgh_d7_dec2 :
    AFGH.afghDecrypt₂Encoded primeTargetPairing d7Const 0 (Nat.bits 2)
        (encProd encBits encBits ((4 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) =
      some (Nat.bits 3) := by
  have h4 : primeTargetPairing.isElem₀ (d7, (4 : ZMod 7).val.bits) = true :=
    primeTargetPairing.toDecodableG₀.isElem_encode d7 (4 : ZMod 7)
  have h5 : primeTargetPairing.toDecodableGT.isElem (d7, (5 : ZMod 7).val.bits) = true :=
    primeTargetPairing.toDecodableGT.isElem_encode d7 (5 : ZMod 7)
  dsimp only [AFGH.afghDecrypt₂Encoded, d7Const]
  rw [ofBits_bits, modInv_two_seven, undelimit_encProd_bits, dropDelimited_encProd_bits, h4, h5]
  change (if _ then
    some (primeFields.self.toFamily.wordSub d7 (5 : ZMod 7).val.bits
      (primeSMul (d7, 4, primePairEncoded (d7, (4 : ZMod 7).val.bits, (1 : ZMod 7).val.bits))))
    else none) = some (Nat.bits 3)
  rw [primePairEncoded_bits, primeSMul_bits, wordSub_primeSelf_bits, primePairing_pair_eq,
    show ((5 : ZMod 7) - ((4 : ℕ) : ZMod 7) • ((4 : ZMod 7) * 1)) = (3 : ZMod 7) by
      decide +kernel]
  decide +kernel

-- Concrete `AFGH` level-2 decryption, non-bit rejection, level-2 -> level-1 re-encryption, and
-- collusion weak-key recovery over `primeTargetPairing` at `d7` (`skA = 2`, `skB = 5`, `r = 2`,
-- `m = 3` -> `ct₂ = (4, 5)`).
example :
    let skA := Nat.bits 2
    let skB := Nat.bits 5
    let rk := AFGH.afghReKeyGen primeTargetPairing d7Const 0 skA skB
    let w := rk.bind (AFGH.afghColludeWeakKey primeTargetPairing d7Const 0 skB)
    let ct₂ := encProd encBits encBits ((4 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)
    rk = some (Nat.bits 6) ∧ w = some (Nat.bits 4) ∧
      AFGH.afghDecrypt₂Encoded primeTargetPairing d7Const 0 skA ct₂ = some (Nat.bits 3) ∧
      AFGH.afghDecryptBit₂ primeTargetPairing d7Const 0 skA ct₂ = none ∧
      (rk.bind (fun k => AFGH.afghReEncrypt primeTargetPairing d7Const 0 k ct₂)).bind
        (AFGH.afghDecrypt₁Encoded primeTargetPairing d7Const 0 skB) = some (Nat.bits 3) ∧
      w.bind (fun wk => AFGH.afghDecrypt₂WeakEncoded primeTargetPairing d7Const 0 wk ct₂) =
        some (Nat.bits 3) := by
  have h4 : primeTargetPairing.isElem₀ (d7, (4 : ZMod 7).val.bits) = true :=
    primeTargetPairing.toDecodableG₀.isElem_encode d7 (4 : ZMod 7)
  have h5 : primeTargetPairing.toDecodableGT.isElem (d7, (5 : ZMod 7).val.bits) = true :=
    primeTargetPairing.toDecodableGT.isElem_encode d7 (5 : ZMod 7)
  have h6 : primeTargetPairing.isElem₀ (d7, (6 : ZMod 7).val.bits) = true :=
    primeTargetPairing.toDecodableG₀.isElem_encode d7 (6 : ZMod 7)
  have h3T : primeTargetPairing.toDecodableGT.isElem (d7, (3 : ZMod 7).val.bits) = true :=
    primeTargetPairing.toDecodableGT.isElem_encode d7 (3 : ZMod 7)
  refine ⟨afgh_d7_rk, ?_, afgh_d7_dec2, ?_, ?_, ?_⟩
  · rw [afgh_d7_rk, Option.bind_some]
    exact afgh_d7_weakKey
  · simp only [AFGH.afghDecryptBit₂, afgh_d7_dec2,
      PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement, PrimeOrderGroupFamily.bitElement]
    decide +kernel
  · rw [afgh_d7_rk, Option.bind_some]
    dsimp only [AFGH.afghReEncrypt, d7Const]
    rw [undelimit_encProd_bits, dropDelimited_encProd_bits,
      show Nat.bits 6 = (6 : ZMod 7).val.bits by decide, h6, h4, h5]
    rw [primePairEncoded_bits, primePairing_pair_eq,
      show (4 : ZMod 7) * 6 = (3 : ZMod 7) by decide +kernel]
    have hre : (if (true && ((6 : ZMod 7).val.bits != primeTargetPairing.G₀.encode d7 0)) &&
        (encProd encBits encBits ((4 : ZMod 7).val.bits, (5 : ZMod 7).val.bits) ==
          encProd encBits encBits ((4 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) &&
        true && ((4 : ZMod 7).val.bits != primeTargetPairing.G₀.encode d7 0) && true then
      some (encProd encBits encBits ((3 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) else none) =
      some (encProd encBits encBits ((3 : ZMod 7).val.bits, (5 : ZMod 7).val.bits)) := by
      decide +kernel
    rw [hre, Option.bind_some]
    dsimp only [AFGH.afghDecrypt₁Encoded, BBS.bbsDecryptEncoded, d7Const]
    rw [ofBits_bits, undelimit_encProd_bits, dropDelimited_encProd_bits, h3T, h5]
    change (if _ then
      some (primeFields.self.toFamily.wordSub d7 (5 : ZMod 7).val.bits
        (primeSMul (d7, BinaryGcd.modInv 5 7, (3 : ZMod 7).val.bits))) else none) =
      some (Nat.bits 3)
    rw [modInv_five_seven, primeSMul_bits, wordSub_primeSelf_bits,
      show ((5 : ZMod 7) - ((3 : ℕ) : ZMod 7) • (3 : ZMod 7)) = (3 : ZMod 7) by decide +kernel]
    decide +kernel
  · rw [afgh_d7_rk, Option.bind_some, afgh_d7_weakKey, Option.bind_some]
    dsimp only [AFGH.afghDecrypt₂WeakEncoded, d7Const]
    rw [undelimit_encProd_bits, dropDelimited_encProd_bits,
      show Nat.bits 4 = (4 : ZMod 7).val.bits by decide, h4, h5]
    change (if _ then
      some (primeFields.self.toFamily.wordSub d7 (5 : ZMod 7).val.bits
        (primePairEncoded (d7, (4 : ZMod 7).val.bits, (4 : ZMod 7).val.bits))) else none) =
      some (Nat.bits 3)
    rw [primePairEncoded_bits, wordSub_primeSelf_bits, primePairing_pair_eq,
      show ((5 : ZMod 7) - (4 : ZMod 7) * 4) = (3 : ZMod 7) by decide +kernel]
    decide +kernel

/-! ### 3. Concrete subgroup, framing, scalar, and torsion validation witnesses -/

/-- Concrete Schnorr group `(p = 31, q = 5, g = 2)` where `5` and `25` are order-3 twist residues
outside the order-5 subgroup. -/
private def d31 : SchnorrGroup.Desc where
  modulus := 31
  order := 5
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

private abbrev d31Const : ℕ → SchnorrGroup.Desc := fun _ => d31

/-- Concrete `BBS` negative witnesses over `schnorrDecodableGroups` at `d31`: order-3 twist
residues (`5`, `25`), zero residue `[]`, identity `1`, non-canonical framing (`[]`, `[true]`),
and invalid scalars (`0`, `q = 5`, non-canonical `[true, false]`) are all rejected. -/
example :
    let sk := (2 : ℕ).bits
    let gWord := (2 : ℕ).bits
    let twist5 := (5 : ℕ).bits
    let twist25 := (25 : ℕ).bits
    let idWord := (1 : ℕ).bits
    BBS.bbsDecryptEncoded schnorrDecodableGroups d31Const 0 sk
        (encProd encBits encBits (twist5, gWord)) = none ∧
      BBS.bbsDecryptBit schnorrDecodableGroups d31Const 0 sk
        (encProd encBits encBits (twist25, gWord)) = none ∧
      BBS.bbsDecryptEncoded schnorrDecodableGroups d31Const 0 sk
        (encProd encBits encBits ([], gWord)) = none ∧
      BBS.bbsDecryptEncoded schnorrDecodableGroups d31Const 0 sk
        (encProd encBits encBits (idWord, gWord)) = none ∧
      BBS.bbsDecryptEncoded schnorrDecodableGroups d31Const 0 sk
        (encProd encBits encBits (gWord, twist5)) = none ∧
      BBS.bbsDecryptEncoded schnorrDecodableGroups d31Const 0 sk [] = none ∧
      BBS.bbsDecryptBit schnorrDecodableGroups d31Const 0 sk [true] = none ∧
      BBS.bbsReEncrypt schnorrDecodableGroups d31Const 0 sk
        (encProd encBits encBits (twist5, gWord)) = none ∧
      BBS.bbsReKeyGen schnorrDecodableGroups d31Const 0 [] sk = none ∧
      BBS.bbsReKeyGen schnorrDecodableGroups d31Const 0 (5 : ℕ).bits sk = none ∧
      BBS.bbsReKeyGen schnorrDecodableGroups d31Const 0 [true, false] sk = none ∧
      BBS.bbsEncryptEncoded schnorrDecodableGroups d31Const 0
        (encProd schnorrDecodableGroups.encDesc encBits (d31, idWord)) gWord = pure [] ∧
      BBS.bbsEncryptEncoded schnorrDecodableGroups d31Const 0
        (encProd schnorrDecodableGroups.encDesc encBits (d31, twist5)) gWord = pure [] ∧
      BBS.bbsEncryptEncoded schnorrDecodableGroups d31Const 0
        (encProd schnorrDecodableGroups.encDesc encBits (d31, gWord)) twist5 = pure [] := by
  have h5 : schnorrDecodableGroups.isElem (d31, (5 : ℕ).bits) = false := by
    rw [schnorrDecodableGroups_isElem]
    decide
  have h25 : schnorrDecodableGroups.isElem (d31, (25 : ℕ).bits) = false := by
    rw [schnorrDecodableGroups_isElem]
    decide
  have h0 : schnorrDecodableGroups.isElem (d31, []) = false := by
    rw [schnorrDecodableGroups_isElem]
    decide
  let _ := schnorrDecodableGroups.addCommGroup d31
  have hid : (1 : ℕ).bits = schnorrDecodableGroups.encode d31 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [BBS.bbsDecryptEncoded, d31Const, h5]
  · have h : BBS.bbsDecryptEncoded schnorrDecodableGroups d31Const 0 (2 : ℕ).bits
        (encProd encBits encBits ((25 : ℕ).bits, (2 : ℕ).bits)) = none := by
      simp [BBS.bbsDecryptEncoded, d31Const, h25]
    simp only [BBS.bbsDecryptBit, h]
  · simp [BBS.bbsDecryptEncoded, d31Const, h0]
  · simp [BBS.bbsDecryptEncoded, d31Const, hid]
  · simp [BBS.bbsDecryptEncoded, d31Const, h5]
  · simp [BBS.bbsDecryptEncoded, d31Const, encProd_apply, encBits_apply, delimit]
  · have h :
        BBS.bbsDecryptEncoded schnorrDecodableGroups d31Const 0 (2 : ℕ).bits [true] = none := by
      simp [BBS.bbsDecryptEncoded, d31Const, encProd_apply, encBits_apply, delimit, undelimit,
        dropDelimited]
    simp only [BBS.bbsDecryptBit, h]
  · simp [BBS.bbsReEncrypt, d31Const, h5]
  · simp [BBS.bbsReKeyGen, d31Const, ofBits]
  · simp [BBS.bbsReKeyGen, d31Const, schnorrDecodableGroups, schnorrGroups, d31, ofBits_bits]
  · simp [BBS.bbsReKeyGen, d31Const, encNat_apply, ofBits]
  · simp [BBS.bbsEncryptEncoded, d31Const, encProd_apply, encBits_apply,
      dropDelimited_delimit_append, hid]
  · simp [BBS.bbsEncryptEncoded, d31Const, encProd_apply, encBits_apply,
      dropDelimited_delimit_append, h5]
  · simp [BBS.bbsEncryptEncoded, d31Const, h5]

private abbrev d5 : Cofactor2OddPrime := ⟨5, by decide, by decide⟩

private abbrev d5Const : ℕ → Cofactor2OddPrime := fun _ => d5

/-- Concrete `AFGH` negative witnesses over `cofactor2TargetPairing` at `d5`: order-2 torsion word
`cofactor2TorsionWord d5`, coset-shifted word `cofactor2ShiftedWord d5 1`, out-of-range target word
`(5 : ℕ).bits`, non-canonical framing `[]`/`[true]`, and invalid scalars (`0`, `q = 5`) are all
rejected across decryption, re-encryption, collusion, re-keying, and encryption. -/
example :
    let sk := (2 : ℕ).bits
    let g0Word := (2 : ℕ).bits
    let gTWord := (4 : ℕ).bits
    let tor := cofactor2TorsionWord d5
    let sh := cofactor2ShiftedWord d5 1
    let badT := (5 : ℕ).bits
    AFGH.afghDecrypt₂Encoded cofactor2TargetPairing d5Const 0 sk
        (encProd encBits encBits (tor, gTWord)) = none ∧
      AFGH.afghDecryptBit₂ cofactor2TargetPairing d5Const 0 sk
        (encProd encBits encBits (sh, gTWord)) = none ∧
      AFGH.afghDecrypt₂WeakEncoded cofactor2TargetPairing d5Const 0 tor
        (encProd encBits encBits (g0Word, gTWord)) = none ∧
      AFGH.afghReEncrypt cofactor2TargetPairing d5Const 0 g0Word
        (encProd encBits encBits (tor, gTWord)) = none ∧
      AFGH.afghReEncrypt cofactor2TargetPairing d5Const 0 tor
        (encProd encBits encBits (g0Word, gTWord)) = none ∧
      AFGH.afghColludeWeakKey cofactor2TargetPairing d5Const 0 sk tor = none ∧
      AFGH.afghDecrypt₂Encoded cofactor2TargetPairing d5Const 0 sk
        (encProd encBits encBits (g0Word, badT)) = none ∧
      AFGH.afghDecrypt₁Encoded cofactor2TargetPairing d5Const 0 sk [] = none ∧
      AFGH.afghDecrypt₂Encoded cofactor2TargetPairing d5Const 0 sk [true] = none ∧
      AFGH.afghReKeyGen cofactor2TargetPairing d5Const 0 [] sk = none ∧
      AFGH.afghReKeyGen cofactor2TargetPairing d5Const 0 (5 : ℕ).bits sk = none ∧
      AFGH.afghEncrypt₁Encoded cofactor2TargetPairing d5Const 0
        (encProd cofactor2TargetPairing.G₀.encDesc encBits (d5, tor)) gTWord = pure [] ∧
      AFGH.afghEncrypt₂Encoded cofactor2TargetPairing d5Const 0
        (encProd cofactor2TargetPairing.G₀.encDesc encBits (d5, tor)) gTWord = pure [] ∧
      AFGH.afghEncrypt₂Encoded cofactor2TargetPairing d5Const 0
        (encProd cofactor2TargetPairing.G₀.encDesc encBits (d5, g0Word)) badT = pure [] := by
  have htor : cofactor2TargetPairing.isElem₀ (d5, cofactor2TorsionWord d5) = false :=
    (cofactor2TorsionWord_spec d5).2
  have hsh : cofactor2TargetPairing.isElem₀ (d5, cofactor2ShiftedWord d5 1) = false :=
    (cofactor2ShiftedWord_spec d5 1).2
  have hbadT : cofactor2TargetPairing.toDecodableGT.isElem (d5, (5 : ℕ).bits) = false := by
    change (cofactor2DecodeT d5 (5 : ℕ).bits).isSome = false
    decide
  have hord5 : cofactor2TargetPairing.G₀.order d5 = 5 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [AFGH.afghDecrypt₂Encoded, d5Const, htor]
  · have h : AFGH.afghDecrypt₂Encoded cofactor2TargetPairing d5Const 0 (2 : ℕ).bits
        (encProd encBits encBits (cofactor2ShiftedWord d5 1, (4 : ℕ).bits)) = none := by
      simp [AFGH.afghDecrypt₂Encoded, d5Const, hsh]
    simp only [AFGH.afghDecryptBit₂, h]
  · simp [AFGH.afghDecrypt₂WeakEncoded, d5Const, htor]
  · simp [AFGH.afghReEncrypt, d5Const, htor]
  · simp [AFGH.afghReEncrypt, d5Const, htor]
  · simp [AFGH.afghColludeWeakKey, d5Const, htor]
  · simp [AFGH.afghDecrypt₂Encoded, d5Const, hbadT]
  · simp [AFGH.afghDecrypt₁Encoded, BBS.bbsDecryptEncoded, d5Const, encProd_apply, encBits_apply,
      delimit]
  · simp [AFGH.afghDecrypt₂Encoded, d5Const, encProd_apply, encBits_apply, delimit, undelimit,
      dropDelimited]
  · simp [AFGH.afghReKeyGen, d5Const, ofBits]
  · simp [AFGH.afghReKeyGen, d5Const, hord5, ofBits_bits]
  · simp [AFGH.afghEncrypt₁Encoded, d5Const, encProd_apply, encBits_apply,
      dropDelimited_delimit_append, htor]
  · simp [AFGH.afghEncrypt₂Encoded, d5Const, encProd_apply, encBits_apply,
      dropDelimited_delimit_append, htor]
  · simp [AFGH.afghEncrypt₂Encoded, d5Const, hbadT]

/-! ### 4. Nonvacuity witness for `InvDBDH` -/

/-- `InvDBDH` fails for every fixed pairing group `d` (`fun _ => PMF.pure d`), since `(order d)⁻¹`
is a positive constant and therefore not negligible. -/
private theorem not_invDBDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ InvDBDH P fun _ => PMF.pure d :=
  fun h => not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    h.negligible_inv_order

end CslibFrontierTests.Crypto.ProxyReEncryptionSecurity
