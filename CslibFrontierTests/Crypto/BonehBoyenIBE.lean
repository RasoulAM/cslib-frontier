/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Concrete
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

/-!
# Non-vacuity witnesses for the Boneh–Boyen `BB₁` scheme

Concrete instances of the hypotheses and definitions of the `BB₁` development, over the symmetric
pairing `ZMod 11 × ZMod 11 → ZMod 11`, `(u, v) ↦ u * v`, with residues encoded in binary. A discrete
logarithm in this group is read off the encoding, so no hardness assumption holds for it: the
witnesses show only that the structures are inhabited, that the encodings compute, and that the
scheme, its admissibility predicate and its simulator behave as intended on concrete values.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehBoyenIBE

open Cslib.Crypto.BonehBoyenIBE
open CslibFrontierTests.Crypto.Pairing

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### A pairing group of order `11` -/

/-- The trivial encoding of the single group parameter. -/
private def encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- The additive group `ZMod 11` with generator `1` and residues encoded in binary. -/
private abbrev zmod11 : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := 11
  prime_order _ := by norm_num
  Carrier _ := ZMod 11
  generator _ := 1
  card_carrier _ := Nat.card_zmod 11
  generator_ne_zero _ := by decide
  encode _ x := encNat x.val
  encode_injective _ x y h := ZMod.val_injective _ (encNat.injective h)
  add p := encNat ((ofBits p.2.1 + ofBits p.2.2) % 11)
  add_encode _ x y := by
    simp only [ofBits_encNat, ZMod.val_add]
  smul p := encNat (p.2.1 * ofBits p.2.2 % 11)
  smul_encode _ a x := by
    simp only [ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.const 11
  computableInPolyTime_generator := ComputableInPolyTime.const _
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id' (encIn := encProd encUnit (encProd encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const 11)).encoding_comp

/-- Canonical decoder for `ZMod 11` residues represented as canonical binary words `< 11`. -/
private def decode11 (_ : Unit) (w : List Bool) : Option (ZMod 11) :=
  if isCanonicalIdWord 11 w then some (ofBits w : ZMod 11) else none

private theorem decode11_encode (_ : Unit) (x : ZMod 11) :
    decode11 () (encNat x.val) = some x := by
  have h : isCanonicalIdWord 11 (encNat x.val) = true := isCanonicalIdWord_encNat_val x
  simp only [decode11, h, ↓reduceIte, ofBits_encNat, ZMod.natCast_zmod_val]

private theorem encode11_eq_of_decode_eq_some {d : Unit} {w : List Bool} {x : ZMod 11}
    (h : decode11 d w = some x) : w = encNat x.val := by
  dsimp only [decode11] at h
  split_ifs at h with hc
  · obtain ⟨he, hlt⟩ := isCanonicalIdWord_iff.1 hc
    obtain rfl := Option.some.inj h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, he]

private theorem computableInPolyTime_isElem11 :
    ComputableInPolyTime (fun p : Unit × List Bool => (decode11 p.1 p.2).isSome)
      (encProd encUnit encBits) encBool := by
  have hp := ComputableInPolyTime.id' (encIn := encProd encUnit encBits)
  refine (computableInPolyTime_isCanonicalIdWord.comp
    ((ComputableInPolyTime.const 11).prod hp.snd')).of_enc_eq fun ⟨_, w⟩ => ?_
  dsimp only [decode11, Function.comp_def]
  cases isCanonicalIdWord 11 w <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some]

/-- The symmetric pairing `(u, v) ↦ u * v` on `ZMod 11` as a `BiDecodablePairingGroupFamily`. -/
private noncomputable abbrev P11 : BiDecodablePairingGroupFamily :=
  let P0 : PairingGroupFamily :=
    { G₀ := zmod11
      G₁ := zmod11.self
      GT := zmod11.self
      pair _ := LinearMap.mul (ZMod 11) (ZMod 11)
      pair_generator _ := by simp
      pairEncoded p := encNat (ofBits p.2.1 * ofBits p.2.2 % 11)
      pairEncoded_encode _ u v := by simp [ZMod.val_mul]
      computableInPolyTime_pairEncoded := by
        have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit)
        exact (ComputableInPolyTime.binary_mod'
          (ComputableInPolyTime.binary_mul'
            (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
            (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
          (ComputableInPolyTime.const 11)).encoding_comp }
  let Pdec : DecodablePairingGroupFamily :=
    { toPairingGroupFamily := P0
      decode₀ := decode11
      decode₀_encode := decode11_encode
      encode_eq_of_decode₀_eq_some := encode11_eq_of_decode_eq_some
      computableInPolyTime_isElem₀ := computableInPolyTime_isElem11 }
  BiDecodablePairingGroupFamily.ofDecodable Pdec decode11 decode11_encode
    encode11_eq_of_decode_eq_some computableInPolyTime_isElem11

/-! ### The typed scheme -/

/-- A concrete decryption, under the master secret key `(2, 5, 9)`, of the encryption of `7` to the
identity `3`, with key randomness `4` and encryption randomness `6`. -/
example :
    bb1Decrypt P11.toPairingGroupFamily
      (bb1SecretKey P11.toPairingGroupFamily (⟨2, 5, 9⟩ : BB1MSK P11.toPairingGroupFamily ()) 3 4)
      (bb1Ciphertext P11.toPairingGroupFamily
        (bb1MPKOf P11.toPairingGroupFamily (⟨2, 5, 9⟩ : BB1MSK P11.toPairingGroupFamily ()))
        3 6 7) = 7 := by
  decide

/-! ### The word-level scheme -/

/-- The words of the master public key `(2 • g₁, 9 • g₁, 10 • g_T)` of `(α, β, δ) = (2, 5, 9)` and
of the key `(4 • g₀, 4 • g₀)` for the identity `3` with randomness `4`. -/
example :
    bb1MPKWord P11.toPairingGroupFamily () 2 5 9 =
        encBB1MPK P11.toPairingGroupFamily ((), encNat 2, encNat 9, encNat 10) ∧
      bb1SKWord P11.toPairingGroupFamily () 2 5 9 3 4 =
        encBB1SK P11.toPairingGroupFamily ((), encNat 4, encNat 4) := by
  decide

/-- Membership in `G_T = ZMod 11`: the canonical words of residues. -/
private def isElem11 (p : P11.G₀.Desc × List Bool) : Bool := isCanonicalIdWord 11 p.2

private theorem isElem11_complete :
    ∀ d (x : P11.GT.Carrier d), isElem11 (d, P11.GT.encode d x) = true := by
  rintro d (x : ZMod 11)
  simp only [isElem11]
  exact isCanonicalIdWord_encNat_val (q := 11) x

/-- Encrypting `7` to the identity `3` with randomness `6` under that public key gives
`some (6, 2, 1)`, and the key decrypts it to `some 7`, all with the encoded group operations. -/
example :
    bb1EncryptWord P11 isElem11 () (encNat 2) (encNat 9) (encNat 10) (encNat 3) (encNat 7) 6 =
        some (encBB1CT (encNat 6, encNat 2, encNat 1)) ∧
      bb1DecryptWord P11 isElem11 () (encNat 4) (encNat 4) (encNat 6) (encNat 2) (encNat 1) =
        some (encNat 7) := by
  decide

/-! ### Canonical identity words -/

example : isCanonicalIdWord 11 (encNat 3) = true := by decide

/-- A word with a trailing zero bit is not canonical. -/
example : isCanonicalIdWord 11 [true, false] = false := by decide

/-- A canonical word of a natural number `≥ 11` is not an identity of `ZMod 11`. -/
example : isCanonicalIdWord 11 (encNat 12) = false := by decide

/-! ### The `G_T` membership test, the group generator and the reduction -/

private theorem isElem11_sound :
    ∀ d w, isElem11 (d, w) = true → w ∈ Set.range (P11.GT.encode d) := by
  intro d w h
  obtain ⟨he, hlt⟩ := isCanonicalIdWord_iff.1 h
  refine ⟨(ofBits w : ZMod 11), ?_⟩
  change encNat (ofBits w : ZMod 11).val = w
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, he]

private theorem isElem11_polyTime :
    ComputableInPolyTime isElem11 (encProd P11.G₀.encDesc encBits) encBool := by
  have hp := ComputableInPolyTime.id' (encIn := encProd P11.G₀.encDesc encBits)
  exact computableInPolyTime_isCanonicalIdWord.comp
    ((ComputableInPolyTime.const 11).prod hp.snd')

/-- The constant group generator. -/
private noncomputable def gen11 (_ : ℕ) : ProbComp P11.G₀.Desc := pure ()

private theorem gen11_isPPT : IsPPTOn encUnary P11.G₀.encDesc gen11 :=
  (ComputableInPolyTime.const ()).isPPTOn

/-- Admissible challenges exist: the identity `3` with the messages `1` and `2`, under every honest
master public key word. -/
example (n a b δ : ℕ) :
    bb1Valid P11.toPairingGroupFamily isElem11 n (bb1MPKWord P11.toPairingGroupFamily () a b δ)
        (encNat 3, encNat 1) (encNat 3, encNat 2) =
      true := by
  simp only [bb1Valid, bb1MPKWord,
    Function.partialInv_left (encBB1MPK P11.toPairingGroupFamily).injective]
  decide

/-- Distinct challenge identities are not admissible. -/
example (n a b δ : ℕ) :
    bb1Valid P11.toPairingGroupFamily isElem11 n (bb1MPKWord P11.toPairingGroupFamily () a b δ)
        (encNat 3, encNat 1) (encNat 4, encNat 1) =
      false := by
  simp only [bb1Valid, bb1MPKWord,
    Function.partialInv_left (encBB1MPK P11.toPairingGroupFamily).injective]
  decide

/-- The simulated key for `id = 4` with randomness `3`, on `u₀ = 2 • g₀`, `v₀ = 5 • g₀`, blinding
exponent `7` and target `3`, is the real key for `4` under `(2, 5, 7 - 3 * 2)` with randomness
`3 - 5 * (4 - 3)⁻¹ = 9`. -/
example :
    bb1SimKeyWord P11.toPairingGroupFamily ⟨0, (), encNat 2, encNat 5, 7, encNat 3⟩ (encNat 4) 3 =
      bb1SKWord P11.toPairingGroupFamily () 2 5 1 4 9 := by
  decide

/-- **Non-vacuity of the hypotheses of `ibeSelectiveOn_bb1WordIBE` other than Decision BDH**:
some bi-decodable pairing group family has a PPT group generator and a sound polynomial-time `G_T`
membership test under which, at every security parameter and for every supported key pair of
`bb1WordIBE`, a challenge with two distinct messages is admissible. -/
private theorem exists_bb1WordIBE_admissible :
    ∃ (P : BiDecodablePairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)
      (isElemT : P.G₀.Desc × List Bool → Bool),
      IsPPTOn encUnary P.G₀.encDesc gen ∧
        ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool ∧
        (∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) ∧
        (∀ d (x : P.GT.Carrier d), isElemT (d, P.GT.encode d x) = true) ∧
        ∀ n, ∀ keys ∈ (ProbComp.eval ((bb1WordIBE P isElemT gen n).setup)).support,
          ∃ t m₀ m₁, m₀ ≠ m₁ ∧
            bb1Valid P.toPairingGroupFamily isElemT n keys.1 (t, m₀) (t, m₁) = true := by
  refine ⟨P11, gen11, isElem11, gen11_isPPT, isElem11_polyTime, isElem11_sound, isElem11_complete,
    fun n keys hkeys => ⟨encNat 3, encNat 1, encNat 2, by decide, ?_⟩⟩
  obtain ⟨⟨⟩, a, b, δ, -, -, -, -, -, -, rfl, -⟩ :=
    bb1WordIBE_correct P11 isElem11 isElem11_complete gen11 n keys hkeys
  simp only [bb1Valid, bb1MPKWord,
    Function.partialInv_left (encBB1MPK P11.toPairingGroupFamily).injective]
  decide

/-! ### Concrete `< 1` bounds and `0`-query sharpness / refutation witnesses -/

/-- Concrete `< 1` sampling-slack check: at `q₁ = q₂ = 1, n = 5`, `bb1ConcreteSlack 1 1 5 < 1`,
and at `n = 6, q = 67`, the combined dyadic plus inverse-order slack is strictly `< 1`. -/
example : bb1ConcreteSlack 1 1 5 < 1 ∧
    bb1ConcreteSlack 1 1 6 + ((10 + 4 * (1 + 1) : ℕ) : ℝ≥0) * (67 : ℝ≥0)⁻¹ < 1 := by
  refine ⟨bb1ConcreteSlack_lt_one (by norm_num), ?_⟩
  unfold bb1ConcreteSlack
  norm_num

/-- Polynomial-time MPK decoder for `P11` (using `encUnit () = [] = encBits []`). -/
private def decodeMPK11 (mpk : List Bool) : Unit × List Bool × List Bool × List Bool :=
  ((), ((Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode mpk).2)

private theorem decodeMPK11_polyTime :
    ComputableInPolyTime decodeMPK11 encBits
      (encProd P11.G₀.encDesc (encProd encBits (encProd encBits encBits))) := by
  have hp : ComputableInPolyTime
      (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode
      encBits (encProd encBits (encProd encBits (encProd encBits encBits))) :=
    (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).computableInPolyTime
  exact ((ComputableInPolyTime.const ()).prod hp.snd').of_enc_eq fun _ => rfl

private theorem decodeMPK11_eq (d : Unit) (u₁ h₁ T : List Bool) :
    decodeMPK11 (encBB1MPK P11.toPairingGroupFamily (d, u₁, h₁, T)) = (d, u₁, h₁, T) := by
  cases d
  change ((), ((Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode
    (encProd encBits (encProd encBits (encProd encBits encBits)) ([], u₁, h₁, T))).2) =
    ((), u₁, h₁, T)
  rw [(Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).decode_enc]

private theorem decodeG1Exp11_polyTime :
    ComputableInPolyTime (fun p : Unit × List Bool => ofBits p.2)
      (encProd P11.G₀.encDesc encBits) encNat := by
  have hp := ComputableInPolyTime.id' (encIn := encProd P11.G₀.encDesc encBits)
  exact (Decoder.nat.computableInPolyTime.comp hp.snd').of_enc_eq fun p => by
    simp [Decoder.nat]

private noncomputable def bb1Break11 : Encryption.SelectiveIBEAdversaryOf (List Bool) :=
  bb1ZeroQueryDLogAdversary P11.toPairingGroupFamily decodeMPK11 (fun _ => encNat 0)
    (fun _ => encNat 1) (fun p => ofBits p.2)

private theorem bb1Break11_isPPT : bb1Break11.IsPPT encBits :=
  isPPT_bb1ZeroQueryDLogAdversary P11.toPairingGroupFamily decodeMPK11_polyTime
    (ComputableInPolyTime.const (encNat 0)) (ComputableInPolyTime.const (encNat 1))
    decodeG1Exp11_polyTime

/-- `0`-query uniform strict-PPT selective break over `P11`: verifies `0`-query boundedness,
exact advantage `1`, concrete `IndistinguishableWithin` refutation at `ε = 9 / 16 < 1`, asymptotic
`Encryption.IBESelectiveOn` refutation, and `exists_withinDBDHControl_bb1SelectiveToDBDH` on
`bb1Break11`. -/
example (n : ℕ) (st mpk ct : List Bool) :
    bb1Break11.IsPPT encBits ∧
      (bb1Break11.choose n st mpk).IsQueryBounded 0 ∧
      (bb1Break11.guess n st ct).IsQueryBounded 0 ∧
      Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P11.toPairingGroupFamily isElem11)
          (bb1WordIBE P11 isElem11 gen11) bb1Break11.toAdaptive.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P11.toPairingGroupFamily isElem11)
          (bb1WordIBE P11 isElem11 gen11) bb1Break11.toAdaptive.toPrivate true n)) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) k =>
          ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P11.toPairingGroupFamily isElem11)
            (bb1WordIBE P11 isElem11 gen11) A.toAdaptive.toPrivate false k))
        (fun (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) k =>
          ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P11.toPairingGroupFamily isElem11)
            (bb1WordIBE P11 isElem11 gen11) A.toAdaptive.toPrivate true k))
        (fun _ (_ : Unit) (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) =>
          A.IsPPT encBits)
        (fun _ (_ : Unit) => (9 / 16 : ℝ≥0)) ∧
      ¬ Encryption.IBESelectiveOn (bb1Valid P11.toPairingGroupFamily isElem11) encBits
        (bb1WordIBE P11 isElem11 gen11) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ k bit, PairingGroupFamily.WithinDBDHControl P11.toPairingGroupFamily k B
          (bb1SelectiveToDBDH P11.toPairingGroupFamily isElem11 bb1Break11 bit)) := by
  have hQ := isQueryBounded_bb1ZeroQueryDLogAdversary P11.toPairingGroupFamily decodeMPK11
    (fun _ => encNat 0) (fun _ => encNat 1) (fun p => ofBits p.2) n st mpk ct
  have hExp : ∀ k, ∀ d ∈ (ProbComp.eval (gen11 k)).support, ∀ s : ZMod (P11.G₀.order d),
      (ofBits (P11.G₁.encode d (s • P11.G₁.generator d)) : ZMod (P11.G₀.order d)) = s := by
    intro _ d _ s
    change (ofBits (encNat (s • (1 : ZMod 11)).val) : ZMod 11) = s
    simp
  have hmG : ∀ k, ∀ d ∈ (ProbComp.eval (gen11 k)).support,
      ∃ x₀ x₁ : P11.GT.Carrier d, x₀ ≠ x₁ ∧
        encNat 0 = P11.GT.encode d x₀ ∧ encNat 1 = P11.GT.encode d x₁ :=
    fun _ _ _ => ⟨(0 : ZMod 11), (1 : ZMod 11), (by decide : (0 : ZMod 11) ≠ 1), rfl, rfl⟩
  refine ⟨bb1Break11_isPPT, hQ.1, hQ.2,
    advantage_bb1ZeroQueryDLogAdversary_eq_one P11 gen11 isElem11_complete decodeMPK11_eq n
      (hExp n) (hmG n),
    not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog P11 gen11 isElem11_complete
      decodeMPK11_eq (r := ()) bb1Break11_isPPT (hExp n) (hmG n) (by norm_num),
    not_ibeSelectiveOn_bb1WordIBE_of_zeroQueryDLog P11 gen11 isElem11_complete
      decodeMPK11_polyTime decodeMPK11_eq (ComputableInPolyTime.const _)
      (ComputableInPolyTime.const _) decodeG1Exp11_polyTime hExp hmG,
    exists_withinDBDHControl_bb1SelectiveToDBDH P11.toPairingGroupFamily isElem11_polyTime
      bb1Break11_isPPT⟩

/-! ### Subgroup, canonical-identity, nonzero-exponent, and non-identity regressions -/

private def isElemTCofactor2 (p : Cofactor2OddPrime × List Bool) : Bool :=
  isCanonicalIdWord p.1.val p.2

private theorem isElemTCofactor2_complete (d : Cofactor2OddPrime)
    (x : cofactor2PairingFamily.GT.Carrier d) :
    isElemTCofactor2 (d, cofactor2PairingFamily.GT.encode d x) = true := by
  have : NeZero d.val := ⟨d.property.1.ne_zero⟩
  exact isCanonicalIdWord_encNat_val (q := d.val) x

private def isElemTPrime (p : PrimeFieldGroups.PrimeDesc × List Bool) : Bool :=
  isCanonicalIdWord p.1.val p.2

private theorem isElemTPrime_complete (d : PrimeFieldGroups.PrimeDesc)
    (x : biDecodablePrimePairing.GT.Carrier d) :
    isElemTPrime (d, biDecodablePrimePairing.GT.encode d x) = true := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  change isCanonicalIdWord d.val (encNat x.val) = true
  exact isCanonicalIdWord_encNat_val (q := d.val) x

private theorem encBB1CT_ne_nil (c₀ c₁ c₂ : List Bool) : encBB1CT (c₀, c₁, c₂) ≠ [] := by
  intro h
  have hlen : 0 < (encBB1CT (c₀, c₁, c₂)).length := by
    dsimp only [encBB1CT, encProd_apply, encBits_apply]
    simp [List.length_append]
  rw [h] at hlen
  exact Nat.lt_irrefl 0 hlen

private theorem bb1WordIBE_decrypt_nil (P : BiDecodablePairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool) (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ)
    (sk : List Bool) :
    (bb1WordIBE P isElemT gen n).decrypt sk [] = none := by
  classical
  have hnone : Function.partialInv encBB1CT [] = none := by
    by_cases hex : ∃ x, encBB1CT x = []
    · rcases hex with ⟨⟨c₀, c₁, c₂⟩, hx⟩
      exact absurd hx (encBB1CT_ne_nil c₀ c₁ c₂)
    · simp only [Function.partialInv, hex, ↓reduceDIte]
  simp only [bb1WordIBE, hnone]
  cases Function.partialInv (encBB1SK P.toPairingGroupFamily) sk <;> rfl

/-- Positive regression on `cofactor2PairingFamily`: every supported master key pair from `setup`
has nonzero exponents in `{1, ..., q - 1}`, and for every odd prime `d` and non-forbidden canonical
identity `id < d.val`, every supported key decrypts every supported ciphertext of every `G_T`
message `m`. -/
example (gen : ℕ → ProbComp Cofactor2OddPrime) (n : ℕ) :
    let P2 := cofactor2PairingFamily
    ∀ keys ∈ (ProbComp.eval ((bb1WordIBE P2 isElemTCofactor2 gen n).setup)).support,
      ∃ d a b δ, 1 ≤ a ∧ a < d.val ∧ 1 ≤ b ∧ b < d.val ∧ 1 ≤ δ ∧ δ < d.val ∧
        keys = (bb1MPKWord P2.toPairingGroupFamily d a b δ,
          encBB1MSK P2.toPairingGroupFamily (d, a, b, δ)) ∧
        ∀ id (m : ZMod d.val), id < d.val → ((id : ZMod d.val) * a + δ) ≠ 0 →
          ∀ sk ∈ (ProbComp.eval
              ((bb1WordIBE P2 isElemTCofactor2 gen n).keyGen keys.2 id.bits)).support,
            ∀ c ∈ (ProbComp.eval ((bb1WordIBE P2 isElemTCofactor2 gen n).encrypt keys.1 id.bits
              (P2.GT.encode d m))).support,
              (bb1WordIBE P2 isElemTCofactor2 gen n).decrypt sk c = some (P2.GT.encode d m) := by
  intro P2 keys hkeys
  obtain ⟨d, a, b, δ, ha1, haq, hb1, hbq, hδ1, hδq, hEq, hdec⟩ :=
    bb1WordIBE_correct cofactor2PairingFamily isElemTCofactor2 isElemTCofactor2_complete gen n keys
      hkeys
  refine ⟨d, a, b, δ, ha1, haq, hb1, hbq, hδ1, hδq, hEq, fun id m hid hden => ?_⟩
  have hw : isCanonicalIdWord d.val id.bits = true :=
    isCanonicalIdWord_iff.2 ⟨(encNat_apply _).trans (congrArg Nat.bits (ofBits_bits id)),
      (ofBits_bits id).symm ▸ hid⟩
  exact hdec d.property.2 id.bits m hw (by simpa only [ofBits_bits] using hden)

private theorem bb1EncryptWord_decrypt_of_nonzero (P : BiDecodablePairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hTcomplete : ∀ d (x : P.GT.Carrier d), isElemT (d, P.GT.encode d x) = true)
    (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) (d : P.G₀.Desc) {a b δ id r s : ℕ}
    (ha : (a : ZMod (P.G₀.order d)) ≠ 0) (hb : (b : ZMod (P.G₀.order d)) ≠ 0)
    (hδ : (δ : ZMod (P.G₀.order d)) ≠ 0) (hden : ((id : ZMod (P.G₀.order d)) * a + δ) ≠ 0)
    (hr : (r : ZMod (P.G₀.order d)) ≠ 0)
    (hsk₀ : ((a : ZMod (P.G₀.order d)) * b + r * (id * a + δ)) ≠ 0)
    (hs0 : 0 < s) (hsq : s < P.G₀.order d)
    (hw : isCanonicalIdWord (P.G₀.order d) id.bits = true) (x : P.GT.Carrier d) :
    let mpk := bb1MPKOf P.toPairingGroupFamily ⟨(a : ZMod (P.G₀.order d)),
      (b : ZMod (P.G₀.order d)), (δ : ZMod (P.G₀.order d))⟩
    let sk := bb1SKWord P.toPairingGroupFamily d a b δ id r
    let mWord := P.GT.encode d x
    ∃ ct,
      bb1EncryptWord P isElemT d (P.G₁.encode d mpk.u₁) (P.G₁.encode d mpk.h₁)
          (P.GT.encode d mpk.targetT) id.bits mWord s = some ct ∧
        (bb1WordIBE P isElemT gen n).decrypt sk ct = some mWord := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hsNe : (s : ZMod (P.G₀.order d)) ≠ 0 := fun h0 =>
    Nat.not_dvd_of_pos_of_lt hs0 hsq ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  let msk : BB1MSK P.toPairingGroupFamily d := ⟨a, b, δ⟩
  let mpk := bb1MPKOf P.toPairingGroupFamily msk
  let skT := bb1SecretKey P.toPairingGroupFamily msk id r
  let ct := bb1Ciphertext P.toPairingGroupFamily mpk id s x
  have hneU : P.G₁.encode d mpk.u₁ ≠ P.G₁.encode d 0 :=
    (P.G₁.encode_injective d).ne (smul_ne_zero ha (P.G₁.generator_ne_zero d))
  have hneH : P.G₁.encode d mpk.h₁ ≠ P.G₁.encode d 0 :=
    (P.G₁.encode_injective d).ne (smul_ne_zero hδ (P.G₁.generator_ne_zero d))
  have hneT : P.GT.encode d mpk.targetT ≠ P.GT.encode d 0 :=
    (P.GT.encode_injective d).ne (smul_ne_zero (mul_ne_zero ha hb) (P.GT.generator_ne_zero d))
  have hbaseNe : P.G₁.encode d ((id : ZMod (P.G₀.order d)) • mpk.u₁ + mpk.h₁) ≠
      P.G₁.encode d 0 := (P.G₁.encode_injective d).ne (by
    dsimp only [mpk, bb1MPKOf]; rw [smul_smul, ← add_smul]
    exact smul_ne_zero hden (P.G₁.generator_ne_zero d))
  have hsk₀Ne : P.G₀.encode d skT.sk₀ ≠ P.G₀.encode d 0 :=
    (P.G₀.encode_injective d).ne (smul_ne_zero hsk₀ (P.G₀.generator_ne_zero d))
  have hsk₁Ne : P.G₀.encode d skT.sk₁ ≠ P.G₀.encode d 0 :=
    (P.G₀.encode_injective d).ne (smul_ne_zero hr (P.G₀.generator_ne_zero d))
  have hc₀Ne : P.G₁.encode d ct.c₀ ≠ P.G₁.encode d 0 :=
    (P.G₁.encode_injective d).ne (smul_ne_zero hsNe (P.G₁.generator_ne_zero d))
  have hc₁Ne : P.G₁.encode d ct.c₁ ≠ P.G₁.encode d 0 := (P.G₁.encode_injective d).ne (by
    dsimp only [ct, bb1Ciphertext, mpk, bb1MPKOf]; rw [smul_smul, ← add_smul, smul_smul]
    exact smul_ne_zero (mul_ne_zero hsNe hden) (P.G₁.generator_ne_zero d))
  dsimp only [mpk, msk] at hneU hneH hneT hbaseNe
  dsimp only [skT, msk] at hsk₀Ne hsk₁Ne
  refine ⟨encBB1CT (P.G₁.encode d ct.c₀, P.G₁.encode d ct.c₁, P.GT.encode d ct.c₂), ?_, ?_⟩
  · simp only [bb1EncryptWord, ct, bb1Ciphertext, hw, BiDecodablePairingGroupFamily.isElem₁,
      BiDecodablePairingGroupFamily.G₁Dec, DecodablePrimeOrderGroupFamily.isElem, P.decode₁_encode,
      Option.isSome_some, hTcomplete, P.G₁.smul_encode, P.G₁.add_encode, P.GT.smul_encode,
      P.GT.add_encode, ofBits_bits, bne_iff_ne.mpr hneU, bne_iff_ne.mpr hneH, bne_iff_ne.mpr hneT,
      bne_iff_ne.mpr hbaseNe, hs0, hsq, decide_true, Bool.and_self, ↓reduceIte]
    rfl
  · simp only [bb1WordIBE, bb1SKWord,
      Function.partialInv_left (encBB1SK P.toPairingGroupFamily).injective,
      Function.partialInv_left encBB1CT.injective, bb1DecryptWord,
      DecodablePairingGroupFamily.isElem₀, DecodablePairingGroupFamily.toDecodableG₀,
      BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
      DecodablePrimeOrderGroupFamily.isElem, P.decode₀_encode, P.decode₁_encode, Option.isSome_some,
      hTcomplete, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode,
      bne_iff_ne.mpr hsk₀Ne, bne_iff_ne.mpr hsk₁Ne, bne_iff_ne.mpr hc₀Ne, bne_iff_ne.mpr hc₁Ne,
      Bool.and_self, ↓reduceIte]
    have hq1 : ((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) = -1 := by
      rw [Nat.cast_sub (P.G₀.prime_order d).one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hq1, neg_one_smul]
    congr 2
    have hdec := bb1Decrypt_ciphertext P.toPairingGroupFamily msk id r s x
    simp only [bb1Decrypt] at hdec
    calc ct.c₂ + (P.pair d skT.sk₁ ct.c₁ + -P.pair d skT.sk₀ ct.c₀)
        = ct.c₂ - (P.pair d skT.sk₀ ct.c₀ - P.pair d skT.sk₁ ct.c₁) := by abel
      _ = x := hdec

/-- Positive regression on `biDecodablePrimePairing` at `d7`: honest encryption and decryption
succeed for concrete nonzero exponents `(a, b, δ, id, r, s) = (2, 3, 4, 1, 2, 5)` and recover
every `G_T` message `m : ZMod 7`. -/
example (gen : ℕ → ProbComp _) (n : ℕ) (m : ZMod 7) :
    let P := biDecodablePrimePairing
    let mpk := bb1MPKOf P.toPairingGroupFamily ⟨(2 : ZMod 7), (3 : ZMod 7), (4 : ZMod 7)⟩
    let sk := bb1SKWord P.toPairingGroupFamily d7 2 3 4 1 2
    let mWord := P.GT.encode d7 m
    ∃ ct,
      bb1EncryptWord P isElemTPrime d7 (P.G₁.encode d7 mpk.u₁) (P.G₁.encode d7 mpk.h₁)
          (P.GT.encode d7 mpk.targetT) (1 : ℕ).bits mWord 5 = some ct ∧
        (bb1WordIBE P isElemTPrime gen n).decrypt sk ct = some mWord :=
  bb1EncryptWord_decrypt_of_nonzero biDecodablePrimePairing isElemTPrime isElemTPrime_complete gen n
    d7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) m

/-- Negative regression 1 (cofactor-2 torsion ciphertext rejection): on `cofactor2PairingFamily`,
both `bb1DecryptWord` and `(bb1WordIBE ...).decrypt` reject non-identity order-2 torsion
ciphertexts (both full torsion `(q.bits, q.bits, c₂)` and single-component torsion) with `none`. -/
example (gen : ℕ → ProbComp Cofactor2OddPrime) (n : ℕ) (d : Cofactor2OddPrime)
    (a b δ id r : ℕ) (c₀ : ZMod d.val) (m : ZMod d.val) (sk₀ sk₁ : List Bool) :
    let P2 := cofactor2PairingFamily
    let sk := bb1SKWord P2.toPairingGroupFamily d a b δ id r
    let ctTorsion := encBB1CT (cofactor2TorsionWord d, cofactor2TorsionWord d, P2.GT.encode d m)
    let ctPartial := encBB1CT (P2.G₁.encode d c₀, cofactor2TorsionWord d, P2.GT.encode d m)
    cofactor2TorsionWord d ≠ P2.G₁.encode d (0 : ZMod d.val) ∧
      P2.isElem₁ (d, cofactor2TorsionWord d) = false ∧
      bb1DecryptWord P2 isElemTCofactor2 d sk₀ sk₁ (cofactor2TorsionWord d)
        (cofactor2TorsionWord d) (P2.GT.encode d m) = none ∧
      (bb1WordIBE P2 isElemTCofactor2 gen n).decrypt sk ctTorsion = none ∧
      (bb1WordIBE P2 isElemTCofactor2 gen n).decrypt sk ctPartial = none := by
  have hspec := cofactor2TorsionWord_spec d
  exact ⟨hspec.1, hspec.2,
    (bb1DecryptWord_eq_none_iff cofactor2PairingFamily isElemTCofactor2 d sk₀ sk₁ _ _ _).mpr
      (by simp [hspec.2]),
    (bb1WordIBE_decrypt_eq_none_iff cofactor2PairingFamily isElemTCofactor2 gen n d _ _ _ _ _).mpr
      (by simp [hspec.2]),
    (bb1WordIBE_decrypt_eq_none_iff cofactor2PairingFamily isElemTCofactor2 gen n d _ _ _ _ _).mpr
      (by simp [hspec.2])⟩

/-- Negative regression 2 (cofactor-2 shifted ciphertext, non-subgroup secret key, and non-subgroup
public key rejection): replacing honest `G₁` ciphertext or public-key words or `G₀` secret-key words
with strictly distinct non-subgroup words on `cofactor2PairingFamily` is rejected. -/
example (gen : ℕ → ProbComp Cofactor2OddPrime) (n : ℕ) (d : Cofactor2OddPrime)
    (sk₀ sk₁ c₀ c₁ : ZMod d.val) (c₂ T w m : List Bool) (s : ℕ) :
    let P2 := cofactor2PairingFamily
    let skHonest := encBB1SK P2.toPairingGroupFamily (d, P2.G₀.encode d sk₀, P2.G₀.encode d sk₁)
    let skBad₀ := encBB1SK P2.toPairingGroupFamily
      (d, cofactor2ShiftedWord d sk₀, P2.G₀.encode d sk₁)
    let ctHonest := encBB1CT (P2.G₁.encode d c₀, P2.G₁.encode d c₁, c₂)
    let ctBad := encBB1CT (cofactor2ShiftedWord d c₀, cofactor2ShiftedWord d c₁, c₂)
    let mpkBad := encBB1MPK P2.toPairingGroupFamily
      (d, cofactor2ShiftedWord d c₀, P2.G₁.encode d c₁, T)
    ctBad ≠ ctHonest ∧
      P2.isElem₁ (d, cofactor2ShiftedWord d c₀) = false ∧
      P2.isElem₁ (d, cofactor2ShiftedWord d c₁) = false ∧
      bb1DecryptWord P2 isElemTCofactor2 d (P2.G₀.encode d sk₀) (P2.G₀.encode d sk₁)
        (cofactor2ShiftedWord d c₀) (cofactor2ShiftedWord d c₁) c₂ = none ∧
      (bb1WordIBE P2 isElemTCofactor2 gen n).decrypt skHonest ctBad = none ∧
      (bb1WordIBE P2 isElemTCofactor2 gen n).decrypt skBad₀ ctHonest = none ∧
      bb1EncryptWord P2 isElemTCofactor2 d (cofactor2ShiftedWord d c₀) (P2.G₁.encode d c₁) T w m
        s = none ∧
      (bb1WordIBE P2 isElemTCofactor2 gen n).encrypt mpkBad w m = pure [] := by
  have h0 := cofactor2ShiftedWord_spec d c₀
  have h1 := cofactor2ShiftedWord_spec d c₁
  have hsk0 : cofactor2PairingFamily.isElem₀ (d, cofactor2ShiftedWord d sk₀) = false :=
    (cofactor2ShiftedWord_spec d sk₀).2
  have hne : encBB1CT (cofactor2ShiftedWord d c₀, cofactor2ShiftedWord d c₁, c₂) ≠
      encBB1CT (cofactor2PairingFamily.G₁.encode d c₀,
        cofactor2PairingFamily.G₁.encode d c₁, c₂) := fun h =>
    h0.1 (Prod.mk.inj (encBB1CT.injective h)).1
  exact ⟨hne, h0.2, h1.2,
    (bb1DecryptWord_eq_none_iff cofactor2PairingFamily isElemTCofactor2 d _ _ _ _ _).mpr
      (by simp [h0.2]),
    (bb1WordIBE_decrypt_eq_none_iff cofactor2PairingFamily isElemTCofactor2 gen n d _ _ _ _ _).mpr
      (by simp [h0.2]),
    (bb1WordIBE_decrypt_eq_none_iff cofactor2PairingFamily isElemTCofactor2 gen n d _ _ _ _ _).mpr
      (fun h => Bool.false_ne_true (hsk0 ▸ h.1)),
    (bb1EncryptWord_eq_none_iff cofactor2PairingFamily isElemTCofactor2 d _ _ T w m s).mpr
      (by simp [h0.2]),
    bb1WordIBE_encrypt_eq_pure_nil_of_invalid cofactor2PairingFamily isElemTCofactor2 gen n d _ _ T
      w m (by simp [h0.2])⟩

/-- Negative regression 3 (universal non-canonical identity rejection in encryption): across every
`BiDecodablePairingGroupFamily`, for any honest nonzero `mpk`, non-forbidden canonical `id < q`,
and `G_T` message `m`, both `(id + q).bits` and `id.bits ++ [false]` fail `isCanonicalIdWord`, are
rejected with `none` by `bb1EncryptWord` and `pure []` by `(bb1WordIBE ...).encrypt`, differ in
distribution from canonical encryption, and `[]` is rejected by decryption. -/
example (P : BiDecodablePairingGroupFamily) (isElemT : P.G₀.Desc × List Bool → Bool)
    (hTcomplete : ∀ d (x : P.GT.Carrier d), isElemT (d, P.GT.encode d x) = true)
    (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) (d : P.G₀.Desc)
    (a b δ id s : ℕ) (ha : (a : ZMod (P.G₀.order d)) ≠ 0) (hb : (b : ZMod (P.G₀.order d)) ≠ 0)
    (hδ : (δ : ZMod (P.G₀.order d)) ≠ 0) (hid : id < P.G₀.order d)
    (hden : ((id : ZMod (P.G₀.order d)) * a + δ) ≠ 0) (x : P.GT.Carrier d) (sk : List Bool) :
    let q := P.G₀.order d
    let wCanon := id.bits
    let wShift := (id + q).bits
    let wPad := wCanon ++ [false]
    let mpk := bb1MPKWord P.toPairingGroupFamily d a b δ
    let mpkT := bb1MPKOf P.toPairingGroupFamily ⟨(a : ZMod q), (b : ZMod q), (δ : ZMod q)⟩
    let m := P.GT.encode d x
    wShift ≠ wCanon ∧ wPad ≠ wCanon ∧
      isCanonicalIdWord q wCanon = true ∧ isCanonicalIdWord q wShift = false ∧
      isCanonicalIdWord q wPad = false ∧
      bb1EncryptWord P isElemT d (P.G₁.encode d mpkT.u₁) (P.G₁.encode d mpkT.h₁)
        (P.GT.encode d mpkT.targetT) wShift m s = none ∧
      bb1EncryptWord P isElemT d (P.G₁.encode d mpkT.u₁) (P.G₁.encode d mpkT.h₁)
        (P.GT.encode d mpkT.targetT) wPad m s = none ∧
      (bb1WordIBE P isElemT gen n).encrypt mpk wShift m = pure [] ∧
      (bb1WordIBE P isElemT gen n).encrypt mpk wPad m = pure [] ∧
      ProbComp.eval ((bb1WordIBE P isElemT gen n).encrypt mpk wShift m) ≠
        ProbComp.eval ((bb1WordIBE P isElemT gen n).encrypt mpk wCanon m) ∧
      ProbComp.eval ((bb1WordIBE P isElemT gen n).encrypt mpk wPad m) ≠
        ProbComp.eval ((bb1WordIBE P isElemT gen n).encrypt mpk wCanon m) ∧
      (bb1WordIBE P isElemT gen n).decrypt sk [] = none := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hneShift : (id + P.G₀.order d).bits ≠ id.bits := fun h => by
    have hv := congrArg ofBits h
    simp only [ofBits_bits] at hv
    omega
  have hnePad : id.bits ++ [false] ≠ id.bits := fun h => by
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at hl
    omega
  have hcan : isCanonicalIdWord (P.G₀.order d) id.bits = true :=
    isCanonicalIdWord_iff.2 ⟨(encNat_apply _).trans (congrArg Nat.bits (ofBits_bits id)),
      (ofBits_bits id).symm ▸ hid⟩
  have hbadShift : isCanonicalIdWord (P.G₀.order d) (id + P.G₀.order d).bits = false := by
    simp only [isCanonicalIdWord, ofBits_bits, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact Or.inr (by omega)
  have hbadPad : isCanonicalIdWord (P.G₀.order d) (id.bits ++ [false]) = false := by
    simp only [isCanonicalIdWord, ofBits, List.foldr_append, List.foldr_cons, List.foldr_nil,
      Nat.bit_false, mul_zero, Nat.foldr_bit_bits, encNat_apply, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    exact Or.inl hnePad.symm
  have hEncShift : (bb1WordIBE P isElemT gen n).encrypt
      (bb1MPKWord P.toPairingGroupFamily d a b δ) (id + P.G₀.order d).bits (P.GT.encode d x) =
      pure [] := bb1WordIBE_encrypt_eq_pure_nil_of_invalid P isElemT gen n d _ _ _ _ _
    (by simp [hbadShift])
  have hEncPad : (bb1WordIBE P isElemT gen n).encrypt
      (bb1MPKWord P.toPairingGroupFamily d a b δ) (id.bits ++ [false]) (P.GT.encode d x) =
      pure [] := bb1WordIBE_encrypt_eq_pure_nil_of_invalid P isElemT gen n d _ _ _ _ _
    (by simp [hbadPad])
  have hDistNe : ProbComp.eval (pure ([] : List Bool)) ≠
      ProbComp.eval ((bb1WordIBE P isElemT gen n).encrypt
        (bb1MPKWord P.toPairingGroupFamily d a b δ) id.bits (P.GT.encode d x)) := fun h => by
    have hmem : ([] : List Bool) ∈ (ProbComp.eval ((bb1WordIBE P isElemT gen n).encrypt
        (bb1MPKWord P.toPairingGroupFamily d a b δ) id.bits (P.GT.encode d x))).support :=
      h ▸ ProbComp.eval_pure ([] : List Bool) ▸ PMF.support_pure _ ▸ Set.mem_singleton _
    rw [eval_bb1WordIBE_encrypt_of_nonzero P isElemT gen n d (hTcomplete d _) ha hb hδ hcan
      (hTcomplete d x) (by simpa only [ofBits_bits] using hden), PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨_, -, hsEq⟩
    exact encBB1CT_ne_nil _ _ _ hsEq
  exact ⟨hneShift, hnePad, hcan, hbadShift, hbadPad,
    (bb1EncryptWord_eq_none_iff P isElemT d _ _ _ _ _ s).mpr (by simp [hbadShift]),
    (bb1EncryptWord_eq_none_iff P isElemT d _ _ _ _ _ s).mpr (by simp [hbadPad]),
    hEncShift, hEncPad, by rw [hEncShift]; exact hDistNe, by rw [hEncPad]; exact hDistNe,
    bb1WordIBE_decrypt_nil P isElemT gen n sk⟩

/-- Negative regression 4 (zero master exponents excluded from `setup` support and identity public
keys rejected in encryption): across every `BiDecodablePairingGroupFamily`, `setup` never emits
`a = 0` or `b = 0`, forged public keys with `a = 0`, `b = 0`, or `δ = 0` are rejected by
`(bb1WordIBE ...).encrypt`, and identity `u₁`, `h₁`, or `T` components are rejected by
`bb1EncryptWord`. -/
example (P : BiDecodablePairingGroupFamily) (isElemT : P.G₀.Desc × List Bool → Bool)
    (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) (d : P.G₀.Desc) (a b δ : ℕ) (w m : List Bool) (s : ℕ) :
    (∀ b' δ', (bb1MPKWord P.toPairingGroupFamily d 0 b' δ',
        encBB1MSK P.toPairingGroupFamily (d, 0, b', δ')) ∉
      (ProbComp.eval ((bb1WordIBE P isElemT gen n).setup)).support) ∧
    (∀ a' δ', (bb1MPKWord P.toPairingGroupFamily d a' 0 δ',
        encBB1MSK P.toPairingGroupFamily (d, a', 0, δ')) ∉
      (ProbComp.eval ((bb1WordIBE P isElemT gen n).setup)).support) ∧
    (bb1WordIBE P isElemT gen n).encrypt (bb1MPKWord P.toPairingGroupFamily d 0 b δ) w m =
      pure [] ∧
    (bb1WordIBE P isElemT gen n).encrypt (bb1MPKWord P.toPairingGroupFamily d a 0 δ) w m =
      pure [] ∧
    (bb1WordIBE P isElemT gen n).encrypt (bb1MPKWord P.toPairingGroupFamily d a b 0) w m =
      pure [] ∧
    bb1EncryptWord P isElemT d (P.G₁.encode d 0) (P.G₁.encode d (P.G₁.generator d))
      (P.GT.encode d (P.GT.generator d)) w m s = none ∧
    bb1EncryptWord P isElemT d (P.G₁.encode d (P.G₁.generator d)) (P.G₁.encode d 0)
      (P.GT.encode d (P.GT.generator d)) w m s = none ∧
    bb1EncryptWord P isElemT d (P.G₁.encode d (P.G₁.generator d))
      (P.G₁.encode d (P.G₁.generator d)) (P.GT.encode d 0) w m s = none := by
  have hno0 : ∀ a' b' δ', (a' = 0 ∨ b' = 0) →
      (bb1MPKWord P.toPairingGroupFamily d a' b' δ',
        encBB1MSK P.toPairingGroupFamily (d, a', b', δ')) ∉
      (ProbComp.eval ((bb1WordIBE P isElemT gen n).setup)).support := fun a' b' δ' hz hmem => by
    simp only [bb1WordIBE, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    rcases hmem with ⟨d', -, a'', ha'', b'', hb'', δ'', -, hEq⟩
    have hmsk := (encBB1MSK P.toPairingGroupFamily).injective (congrArg Prod.snd hEq)
    rcases Prod.mk.inj hmsk with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨rfl, -⟩
    have := (P.G₀.mem_support_sampleNonzeroExp n d ha'').1
    have := (P.G₀.mem_support_sampleNonzeroExp n d hb'').1
    omega
  refine ⟨fun b' δ' => hno0 0 b' δ' (Or.inl rfl), fun a' δ' => hno0 a' 0 δ' (Or.inr rfl),
    bb1WordIBE_encrypt_eq_pure_nil_of_invalid P isElemT gen n d _ _ _ w m (by simp [bb1MPKOf]),
    bb1WordIBE_encrypt_eq_pure_nil_of_invalid P isElemT gen n d _ _ _ w m (by simp [bb1MPKOf]),
    bb1WordIBE_encrypt_eq_pure_nil_of_invalid P isElemT gen n d _ _ _ w m (by simp [bb1MPKOf]),
    (bb1EncryptWord_eq_none_iff P isElemT d _ _ _ w m s).mpr (by simp),
    (bb1EncryptWord_eq_none_iff P isElemT d _ _ _ w m s).mpr (by simp),
    (bb1EncryptWord_eq_none_iff P isElemT d _ _ _ w m s).mpr (by simp)⟩

/-- Negative regression 5 (`r = 0` master-secret leak excluded from `keyGen` support, `sk₀ = 0`
and `sk₁ = 0` rejected by `decrypt`/`bb1DecryptWord`, and malformed `a = 0` `msk` rejected by
`keyGen`). -/
example (P : BiDecodablePairingGroupFamily) (isElemT : P.G₀.Desc × List Bool → Bool)
    (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) (d : P.G₀.Desc) (a b δ : ℕ)
    (w c₀ c₁ c₂ sk₀ sk₁ : List Bool) :
    let msk := encBB1MSK P.toPairingGroupFamily (d, a, b, δ)
    let skZeroR := bb1SKWord P.toPairingGroupFamily d a b δ (ofBits w) 0
    (skZeroR ∉ (ProbComp.eval ((bb1WordIBE P isElemT gen n).keyGen msk w)).support) ∧
    (bb1WordIBE P isElemT gen n).decrypt skZeroR (encBB1CT (c₀, c₁, c₂)) = none ∧
    bb1DecryptWord P isElemT d (P.G₀.encode d 0) sk₁ c₀ c₁ c₂ = none ∧
    bb1DecryptWord P isElemT d sk₀ (P.G₀.encode d 0) c₀ c₁ c₂ = none ∧
    (bb1WordIBE P isElemT gen n).keyGen
      (encBB1MSK P.toPairingGroupFamily (d, 0, b, δ)) w = pure [] := by
  have hnoZeroR : bb1SKWord P.toPairingGroupFamily d a b δ (ofBits w) 0 ∉
      (ProbComp.eval ((bb1WordIBE P isElemT gen n).keyGen
        (encBB1MSK P.toPairingGroupFamily (d, a, b, δ)) w)).support := by
    intro hmem
    simp only [bb1WordIBE, Function.partialInv_left (encBB1MSK P.toPairingGroupFamily).injective]
      at hmem
    split_ifs at hmem with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨_, hq⟩, ha0⟩, haq⟩, hb0⟩, hbq⟩, _⟩, _⟩, hdenMod⟩
      simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨r, hr, hEq⟩
      have haNe : (a : ZMod (P.G₀.order d)) ≠ 0 := fun h =>
        Nat.not_dvd_of_pos_of_lt ha0 haq ((ZMod.natCast_eq_zero_iff _ _).mp h)
      have hbNe : (b : ZMod (P.G₀.order d)) ≠ 0 := fun h =>
        Nat.not_dvd_of_pos_of_lt hb0 hbq ((ZMod.natCast_eq_zero_iff _ _).mp h)
      have hden : ((ofBits w : ZMod (P.G₀.order d)) * a + δ) ≠ 0 := fun h =>
        hdenMod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (by
          simpa [Nat.cast_add, Nat.cast_mul] using h)))
      obtain ⟨-, -, hrNe, -⟩ :=
        bb1SampleKeyRand_mem_support P.toPairingGroupFamily n d hq haNe hbNe hden hr
      have hsk1 := (Prod.mk.inj (Prod.mk.inj ((encBB1SK P.toPairingGroupFamily).injective hEq)).2).2
      have h0 : (r : ZMod (P.G₀.order d)) • P.G₀.generator d = 0 := by
        simpa [bb1SecretKey] using P.G₀.encode_injective d hsk1
      exact smul_ne_zero hrNe (P.G₀.generator_ne_zero d) h0
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
      have hlen : 0 < (bb1SKWord P.toPairingGroupFamily d a b δ (ofBits w) 0).length := by
        simp [bb1SKWord, encBB1SK, List.length_append]
      rw [hmem] at hlen; exact Nat.lt_irrefl 0 hlen
  refine ⟨hnoZeroR,
    (bb1WordIBE_decrypt_eq_none_iff P isElemT gen n d _ _ c₀ c₁ c₂).mpr (by simp [bb1SecretKey]),
    (bb1DecryptWord_eq_none_iff P isElemT d _ sk₁ c₀ c₁ c₂).mpr (by simp),
    (bb1DecryptWord_eq_none_iff P isElemT d sk₀ _ c₀ c₁ c₂).mpr (by simp),
    bb1WordIBE_keyGen_eq_pure_nil_of_invalid P isElemT gen n d 0 b δ w (by omega)⟩

/-- Negative regression 6 (`s = 0` cleartext ciphertext and `c₀/c₁ = 0` or `isElemT = false`
rejection): across every `BiDecodablePairingGroupFamily`, `bb1EncryptWord` rejects `s = 0`,
`s = q`, `isElemT (d, T) = false`, `isElemT (d, m) = false`, and forbidden `id • u₁ + h₁ = 0`;
`encrypt` never emits cleartext `c₂ = m`; and `decrypt` rejects `c₀ = 0`, `c₁ = 0`, and
`isElemT (d, c₂) = false`. -/
example (P : BiDecodablePairingGroupFamily) (isElemT : P.G₀.Desc × List Bool → Bool)
    (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) (d : P.G₀.Desc)
    (u₁ h₁ T w m sk₀ sk₁ c₀ c₁ c₂ : List Bool) (s : ℕ)
    (hbadT : isElemT (d, T) = false) (hbadM : isElemT (d, m) = false)
    (hbadC₂ : isElemT (d, c₂) = false)
    (a b δ : ℕ) (x : P.GT.Carrier d) (ha : (a : ZMod (P.G₀.order d)) ≠ 0)
    (hb : (b : ZMod (P.G₀.order d)) ≠ 0) :
    bb1EncryptWord P isElemT d u₁ h₁ T w m 0 = none ∧
    bb1EncryptWord P isElemT d u₁ h₁ T w m (P.G₀.order d) = none ∧
    (∀ m', bb1EncryptWord P isElemT d u₁ h₁ T w m' s = none) ∧
    (∀ T', bb1EncryptWord P isElemT d u₁ h₁ T' w m s = none) ∧
    bb1EncryptWord P isElemT d (P.G₁.encode d (P.G₁.generator d))
      (P.G₁.encode d (-(ofBits w : ZMod (P.G₀.order d)) • P.G₁.generator d))
      (P.GT.encode d (P.GT.generator d)) w (P.GT.encode d x) s = none ∧
    bb1DecryptWord P isElemT d sk₀ sk₁ (P.G₁.encode d 0) c₁ c₂ = none ∧
    bb1DecryptWord P isElemT d sk₀ sk₁ c₀ (P.G₁.encode d 0) c₂ = none ∧
    bb1DecryptWord P isElemT d sk₀ sk₁ c₀ c₁ c₂ = none ∧
    (bb1WordIBE P isElemT gen n).decrypt (encBB1SK P.toPairingGroupFamily (d, sk₀, sk₁))
      (encBB1CT (P.G₁.encode d 0, P.G₁.encode d 0, P.GT.encode d x)) = none ∧
    (∀ c₀' c₁', encBB1CT (c₀', c₁', P.GT.encode d x) ∉
      (ProbComp.eval ((bb1WordIBE P isElemT gen n).encrypt
        (bb1MPKWord P.toPairingGroupFamily d a b δ) w (P.GT.encode d x))).support) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnoCleartext : ∀ c₀' c₁', encBB1CT (c₀', c₁', P.GT.encode d x) ∉
      (ProbComp.eval ((bb1WordIBE P isElemT gen n).encrypt
        (bb1MPKWord P.toPairingGroupFamily d a b δ) w (P.GT.encode d x))).support := by
    intro c₀' c₁' hmem
    simp only [bb1WordIBE, bb1MPKWord, bb1MPKOf,
      Function.partialInv_left (encBB1MPK P.toPairingGroupFamily).injective] at hmem
    split_ifs at hmem with hc
    · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨s', hs', hEq⟩
      obtain ⟨hs1, hsq⟩ := P.G₀.mem_support_sampleNonzeroExp n d hs'
      have hsNe := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hs'
      simp only [bb1EncryptWord, hc, Nat.succ_le_iff.mp hs1, hsq, decide_true, Bool.and_self,
        ↓reduceIte, Option.getD_some, P.GT.smul_encode, P.GT.add_encode] at hEq
      have hc₂ := (Prod.mk.inj (Prod.mk.inj (encBB1CT.injective hEq)).2).2
      have h0 : ((s' : ZMod (P.G₀.order d)) * (a * b)) • P.GT.generator d = 0 := by
        have hinj := P.GT.encode_injective d hc₂
        rw [smul_smul] at hinj
        exact add_right_cancel (by simpa using hinj : _ + x = 0 + x)
      exact smul_ne_zero (mul_ne_zero hsNe (mul_ne_zero ha hb)) (P.GT.generator_ne_zero d) h0
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
      exact encBB1CT_ne_nil _ _ _ hmem
  refine ⟨(bb1EncryptWord_eq_none_iff P isElemT d u₁ h₁ T w m 0).mpr (by omega),
    (bb1EncryptWord_eq_none_iff P isElemT d u₁ h₁ T w m (P.G₀.order d)).mpr (by omega),
    fun m' => (bb1EncryptWord_eq_none_iff P isElemT d u₁ h₁ T w m' s).mpr (by simp [hbadT]),
    fun T' => (bb1EncryptWord_eq_none_iff P isElemT d u₁ h₁ T' w m s).mpr (by simp [hbadM]),
    (bb1EncryptWord_eq_none_iff P isElemT d _ _ _ w _ s).mpr (by
      simp [P.G₁.smul_encode, P.G₁.add_encode, neg_smul]),
    (bb1DecryptWord_eq_none_iff P isElemT d sk₀ sk₁ _ c₁ c₂).mpr (by simp),
    (bb1DecryptWord_eq_none_iff P isElemT d sk₀ sk₁ c₀ _ c₂).mpr (by simp),
    (bb1DecryptWord_eq_none_iff P isElemT d sk₀ sk₁ c₀ c₁ c₂).mpr (by simp [hbadC₂]),
    (bb1WordIBE_decrypt_eq_none_iff P isElemT gen n d sk₀ sk₁ _ _ _).mpr (by simp),
    hnoCleartext⟩

end CslibFrontierTests.Crypto.BonehBoyenIBE
