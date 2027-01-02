/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.BonehFranklinIBE.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests for word-level Boneh-Franklin `BasicIdent` scheme and selective-ID ROM security

An ordinary private `module` client of `CslibFrontier.Crypto.Computational.BonehFranklinIBE.Scheme`
and `CslibFrontier.Crypto.Computational.BonehFranklinIBE.Security`:

1. **Concrete pairing fixtures & `CanonicalElemMembership`:** reuses `biDecodablePrimePairing`,
   `d7`, `primeDecodableFields.toCanonicalElemMembership`, `cofactor2PairingFamily`,
   `cofactor2TorsionWord`, and `cofactor2ShiftedWord` from `CslibFrontierTests.Crypto.Pairing`,
   plus a canonical target-group membership predicate `cofactor2GTMembership` for
   `cofactor2PairingFamily`.
2. **Concrete `ZMod 7` & cofactor-2 positive execution:** checks `setup`, `extractFromPoint`,
   `encryptToPoint`, `decryptWord`, exhaustive round-trip decryption over nonzero `ZMod 7`
   parameters, wrong-key decryption failure, and honest cofactor-2 round-trip decryption.
3. **Independent guard-isolating negative regressions:** independently rejects every invalid
   input on `setup` (zero master secret excluded), `extractFromPoint` (`s = 0`, `s ≥ q`, identity
   `qid`, order-2 torsion and coset-shifted `qid`), `encryptToPoint` (torsion/shifted/identity
   `pk`, torsion/shifted/identity `qid`, non-canonical `GT` message `m`, plus universal nonzero
   coin and non-cleartext masking), `decryptWord` (malformed/malleated `encProd` framing,
   torsion/shifted/identity `sk`, torsion/shifted/identity `u`, non-canonical `GT` `v`), and
   `realROMOracle` (exact probability `0` of identity `H₁` and nonzero-key `Extract` outputs).
4. **Efficiency, game-boundary, concrete-break & family-polymorphic security tests:** instantiates
   `isPPTOn_setup`, verifies all `bfSelectiveROMGame` acceptance/voiding boundaries and
   cross-stage cache consistency, proves
   `¬ BFSelectiveROMSecure biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
      constSetupGen`, and instantiates `bfSelectiveROMSecure_of_decisionBDH` polymorphically.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehFranklinIBESecurity

open Cslib Cslib.Crypto Cslib.Crypto.BonehFranklinIBE Cslib.Crypto.Encryption
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing
open scoped Cslib.Crypto.Encryption

private theorem cofactor2GTMembership_isElem_iff (d : Cofactor2OddPrime) (w : List Bool) :
    (w == (ofBits w % d.val).bits) = true ↔
      ∃ x : cofactor2PairingFamily.GT.toFamily.Carrier d,
        w = cofactor2PairingFamily.GT.toFamily.encode d x := by
  have : NeZero d.val := ⟨d.property.1.ne_zero⟩
  simp only [beq_iff_eq]
  constructor
  · intro h
    refine ⟨(ofBits w : ZMod d.val), ?_⟩
    rw [ZMod.val_natCast]
    exact h
  · rintro ⟨x, rfl⟩
    rw [ofBits_bits, Nat.mod_eq_of_lt (ZMod.val_lt x)]

private theorem computableInPolyTime_cofactor2GTMembership :
    ComputableInPolyTime
      (fun p : Cofactor2OddPrime × List Bool => p.2 == (ofBits p.2 % p.1.val).bits)
      (encProd encCofactor2OddPrime encBits) encBool := by
  have hval : ComputableInPolyTime (fun d : Cofactor2OddPrime => d.val)
      encCofactor2OddPrime encNat := ComputableInPolyTime.of_eq fun _ => rfl
  have h1 : ComputableInPolyTime (fun p : Cofactor2OddPrime × List Bool => p.1)
      (encProd encCofactor2OddPrime encBits) encCofactor2OddPrime := by fun_prop
  have h2 : ComputableInPolyTime (fun p : Cofactor2OddPrime × List Bool => p.2)
      (encProd encCofactor2OddPrime encBits) encBits := by fun_prop
  have hmod : ComputableInPolyTime
      (fun p : Cofactor2OddPrime × List Bool => (ofBits p.2 % p.1.val).bits)
      (encProd encCofactor2OddPrime encBits) encBits :=
    ((Decoder.nat.computableInPolyTime.comp h2).binary_mod' (hval.comp h1)).encoding_comp
  exact h2.beq hmod

/-- Canonical `GT` membership predicate for `cofactor2PairingFamily`. -/
private def cofactor2GTMembership : CanonicalElemMembership cofactor2PairingFamily.GT.toFamily where
  isElem d w := w == (ofBits w % d.val).bits
  isElem_iff := cofactor2GTMembership_isElem_iff
  computableInPolyTime_isElem := computableInPolyTime_cofactor2GTMembership

/-- Concrete odd prime `q = 5` descriptor for cofactor-2 tests. -/
private abbrev d5Cofactor2 : Cofactor2OddPrime := ⟨5, by decide, by decide⟩

/-- Executable `CanonicalElemMembership` acceptance of canonical residues and rejection of
out-of-range and non-canonical leading-zero bitstrings over `ZMod 7`. -/
example :
    (∀ m : ZMod 7,
        primeDecodableFields.toCanonicalElemMembership.isElem d7
          (biDecodablePrimePairing.GT.encode d7 m) = true) ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (Nat.bits 7) = false ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7 [false] = false := by
  decide

/-- General symbolic evaluation of `decryptWord` on a canonical ciphertext encrypted under nonzero
`s`, `r` and decrypted with an arbitrary canonical nonzero extracted key `skS • Q`. -/
private theorem decryptWord_eval (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (d : P.G₀.Desc) {s skS r : ℕ}
    (hsk0 : 0 < skS) (hskq : skS < P.G₀.order d) (hr0 : 0 < r) (hrq : r < P.G₀.order d)
    {Q : P.G₁.Carrier d} (hQ : Q ≠ 0) (M : P.GT.Carrier d) :
    let pk := P.G₀.encode d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d)
    let sk := P.G₁.encode d (extractKey (skS : ZMod (P.G₀.order d)) Q)
    let u := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
    let mask := P.GT.smul (d, r, P.pairEncoded (d, pk, P.G₁.encode d Q))
    let ct := encProd encBits encBits (u, P.GT.add (d, P.GT.encode d M, mask))
    extractFromPoint P d skS (P.G₁.encode d Q) = some sk ∧
      decryptWord P cm d sk ct =
        some (P.GT.encode d (M + (r : ZMod (P.G₀.order d)) •
          P.pair d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d) Q -
          P.pair d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((skS : ZMod (P.G₀.order d)) • Q))) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hcastNe : ∀ {k : ℕ}, 0 < k → k < P.G₀.order d → (k : ZMod (P.G₀.order d)) ≠ 0 := by
    intro k hk0 hkq h0
    have hdvd : P.G₀.order d ∣ k := (ZMod.natCast_eq_zero_iff k (P.G₀.order d)).mp h0
    exact absurd (Nat.le_of_dvd hk0 hdvd) (by omega)
  refine ⟨extractFromPoint_encode P d hsk0 hskq hQ, ?_⟩
  rw [decryptWord_eq_some_iff]
  refine ⟨extractKey (skS : ZMod (P.G₀.order d)) Q,
    (r : ZMod (P.G₀.order d)) • P.G₀.generator d,
    M + (r : ZMod (P.G₀.order d)) • P.pair d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d) Q,
    smul_ne_zero (hcastNe hsk0 hskq) hQ,
    smul_ne_zero (hcastNe hr0 hrq) (P.G₀.generator_ne_zero d), rfl, ?_, rfl⟩
  simp only [P.G₀.smul_encode, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode]

/-- Executable word-level `extractFromPoint`, direct `decryptWord`, exhaustive round-trip
`decryptWord` over all nonzero `(s, qid, r)` and all `m : ZMod 7`, and wrong-key failure. -/
example :
    decryptWord biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership d7
        (biDecodablePrimePairing.G₁.encode d7 (2 : ZMod 7))
        (encProd encBits encBits (biDecodablePrimePairing.G₀.encode d7 (1 : ZMod 7),
          biDecodablePrimePairing.GT.encode d7 (5 : ZMod 7))) =
      some (biDecodablePrimePairing.GT.encode d7 (3 : ZMod 7)) ∧
      extractFromPoint biDecodablePrimePairing d7 2
          (biDecodablePrimePairing.G₁.encode d7 (4 : ZMod 7)) =
        some (biDecodablePrimePairing.G₁.encode d7 (1 : ZMod 7)) ∧
      (∀ s qid r : (ZMod 7)ˣ, ∀ m : ZMod 7,
        let pk := biDecodablePrimePairing.G₀.encode d7
          (((s : ZMod 7).val : ZMod 7) • biDecodablePrimePairing.G₀.generator d7)
        let u := biDecodablePrimePairing.G₀.smul (d7, (r : ZMod 7).val,
          biDecodablePrimePairing.G₀.encode d7 (biDecodablePrimePairing.G₀.generator d7))
        let mask := biDecodablePrimePairing.GT.smul (d7, (r : ZMod 7).val,
          biDecodablePrimePairing.pairEncoded (d7, pk,
            biDecodablePrimePairing.G₁.encode d7 (qid : ZMod 7)))
        let ct := encProd encBits encBits
          (u, biDecodablePrimePairing.GT.add (d7, biDecodablePrimePairing.GT.encode d7 m, mask))
        (extractFromPoint biDecodablePrimePairing d7 (s : ZMod 7).val
          (biDecodablePrimePairing.G₁.encode d7 (qid : ZMod 7))).bind
            (fun sk => decryptWord biDecodablePrimePairing
              primeDecodableFields.toCanonicalElemMembership d7 sk ct) =
          some (biDecodablePrimePairing.GT.encode d7 m)) ∧
      (let pk := biDecodablePrimePairing.G₀.encode d7
          (((2 : ℕ) : ZMod 7) • biDecodablePrimePairing.G₀.generator d7)
       let u := biDecodablePrimePairing.G₀.smul (d7, 5,
          biDecodablePrimePairing.G₀.encode d7 (biDecodablePrimePairing.G₀.generator d7))
       let mask := biDecodablePrimePairing.GT.smul (d7, 5,
          biDecodablePrimePairing.pairEncoded (d7, pk,
            biDecodablePrimePairing.G₁.encode d7 (4 : ZMod 7)))
       let ct := encProd encBits encBits
          (u, biDecodablePrimePairing.GT.add (d7,
            biDecodablePrimePairing.GT.encode d7 (3 : ZMod 7), mask))
       (extractFromPoint biDecodablePrimePairing d7 3
          (biDecodablePrimePairing.G₁.encode d7 (4 : ZMod 7))).bind
            (fun sk => decryptWord biDecodablePrimePairing
              primeDecodableFields.toCanonicalElemMembership d7 sk ct) ≠
          some (biDecodablePrimePairing.GT.encode d7 (3 : ZMod 7))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [decryptWord_eq_some_iff]
    exact ⟨(2 : ZMod 7), (1 : ZMod 7), (5 : ZMod 7), by decide, by decide, rfl, rfl, by decide⟩
  · rw [extractFromPoint_encode biDecodablePrimePairing d7 (by decide) (by decide)
      (by decide : (4 : ZMod 7) ≠ 0)]
    decide
  · intro s qid r m
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hs0 : 0 < (s : ZMod 7).val := Nat.pos_of_ne_zero fun h =>
      s.ne_zero (ZMod.val_eq_zero _ |>.mp h)
    have hr0 : 0 < (r : ZMod 7).val := Nat.pos_of_ne_zero fun h =>
      r.ne_zero (ZMod.val_eq_zero _ |>.mp h)
    obtain ⟨hext, hdec⟩ := decryptWord_eval biDecodablePrimePairing
      primeDecodableFields.toCanonicalElemMembership d7 hs0 (ZMod.val_lt _) hr0 (ZMod.val_lt _)
      qid.ne_zero m (s := (s : ZMod 7).val)
    dsimp only
    rw [hext]
    dsimp only [Option.bind]
    rw [hdec]
    simp only [map_smul, LinearMap.smul_apply]
    rw [smul_comm, add_sub_cancel_right]
  · obtain ⟨hext, hdec⟩ := decryptWord_eval biDecodablePrimePairing
      primeDecodableFields.toCanonicalElemMembership d7 (by decide : 0 < 3) (by decide : 3 < 7)
      (by decide : 0 < 5) (by decide : 5 < 7) (by decide : (4 : ZMod 7) ≠ 0) (3 : ZMod 7) (s := 2)
    dsimp only
    rw [hext]
    dsimp only [Option.bind]
    rw [hdec]
    decide

/-- Universal `setup` support guarantee: zero master secrets (`s = 0`) and identity master public
keys (`pk = P.G₀.encode d 0`) never lie in the support of `setup P setupGen n`. -/
example (P : PairingGroupFamily) (setupGen : ℕ → ProbComp P.G₀.Desc) (n : ℕ)
    (d : P.G₀.Desc) (mpk msk : List Bool)
    (hmem : (mpk, msk) ∈ (ProbComp.eval (setup P setupGen n)).support) :
    mpk ≠ encProd P.G₀.encDesc encBits (d, P.G₀.encode d 0) ∧
      msk ≠ encProd P.G₀.encDesc encNat (d, 0) := by
  obtain ⟨d', -, s, hs1, -, hsne, rfl, rfl⟩ := mem_support_setup P setupGen n hmem
  constructor
  · intro h
    have hp := (encProd P.G₀.encDesc encBits).injective h
    obtain ⟨rfl, hpk⟩ := Prod.mk.inj hp
    exact smul_ne_zero hsne (P.G₀.generator_ne_zero d') (P.G₀.encode_injective d' hpk)
  · intro h
    have hp := (encProd P.G₀.encDesc encNat).injective h
    obtain ⟨_, hs0⟩ := Prod.mk.inj hp
    omega

/-- Positive cofactor-2 baseline on `cofactor2PairingFamily` (`q = 5`): honest `extractFromPoint`,
`encryptToPoint` (with explicit existential support witness and `none ∉ support`), and
`decryptWord` round-trip cleanly. -/
example (n : ℕ) :
    let d := d5Cofactor2
    let pk := cofactor2PairingFamily.G₀.encode d
      (((2 : ℕ) : ZMod 5) • cofactor2PairingFamily.G₀.generator d)
    let qid := cofactor2PairingFamily.G₁.encode d (3 : ZMod 5)
    let m := cofactor2PairingFamily.GT.encode d (4 : ZMod 5)
    extractFromPoint cofactor2PairingFamily d 2 qid =
        some (cofactor2PairingFamily.G₁.encode d (1 : ZMod 5)) ∧
      none ∉ (ProbComp.eval (encryptToPoint cofactor2PairingFamily cofactor2GTMembership n d
        pk qid m)).support ∧
      ∃ ct, some ct ∈ (ProbComp.eval (encryptToPoint cofactor2PairingFamily cofactor2GTMembership
        n d pk qid m)).support ∧
        (extractFromPoint cofactor2PairingFamily d 2 qid).bind
          (fun sk => decryptWord cofactor2PairingFamily cofactor2GTMembership d sk ct) =
            some m := by
  dsimp only
  have hpk : (((2 : ℕ) : ZMod 5) • cofactor2PairingFamily.G₀.generator d5Cofactor2) ≠ 0 := by
    decide
  have hQ : (3 : ZMod 5) ≠ 0 := by decide
  have henc := encryptToPoint_encode cofactor2PairingFamily cofactor2GTMembership n d5Cofactor2
    hpk hQ (4 : ZMod 5)
  refine ⟨?_, ?_, ?_⟩
  · rw [extractFromPoint_encode cofactor2PairingFamily d5Cofactor2 (by decide) (by decide) hQ]
    decide
  · rw [henc]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, reduceCtorEq, and_false, exists_false, not_false_eq_true]
  · have hr1 : 1 ∈ (ProbComp.eval (cofactor2PairingFamily.G₀.sampleNonzeroExp n
        d5Cofactor2)).support :=
      (cofactor2PairingFamily.G₀.mem_support_sampleNonzeroExp_iff n d5Cofactor2).mpr
        ⟨le_rfl, by decide⟩
    let ct := encProd encBits encBits
      (cofactor2PairingFamily.G₀.encode d5Cofactor2
        (((1 : ℕ) : ZMod 5) • cofactor2PairingFamily.G₀.generator d5Cofactor2),
        cofactor2PairingFamily.GT.encode d5Cofactor2
          ((4 : ZMod 5) + ((1 : ℕ) : ZMod 5) • cofactor2PairingFamily.pair d5Cofactor2
            (((2 : ℕ) : ZMod 5) • cofactor2PairingFamily.G₀.generator d5Cofactor2) (3 : ZMod 5)))
    have hct : some ct ∈ (ProbComp.eval (encryptToPoint cofactor2PairingFamily
        cofactor2GTMembership n d5Cofactor2
        (cofactor2PairingFamily.G₀.encode d5Cofactor2
          (((2 : ℕ) : ZMod 5) • cofactor2PairingFamily.G₀.generator d5Cofactor2))
        (cofactor2PairingFamily.G₁.encode d5Cofactor2 (3 : ZMod 5))
        (cofactor2PairingFamily.GT.encode d5Cofactor2 (4 : ZMod 5)))).support := by
      rw [henc]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff]
      exact ⟨1, hr1, rfl⟩
    exact ⟨ct, hct, decryptWord_encryptToPoint cofactor2PairingFamily cofactor2GTMembership n
      d5Cofactor2 (by decide) (4 : ZMod 5) hct⟩

/-- Negative guard isolation for `extractFromPoint`: independently rejects `s = 0`, `s ≥ q`,
identity `qid = encode₁ 0`, cofactor-2 order-2 torsion `qid`, and coset-shifted `qid` while all
other arguments are valid. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (s : ℕ)
    (hs0 : 0 < s) (hsq : s < P.G₀.order d)
    (d2 : Cofactor2OddPrime) (Q2 : ZMod d2.val) :
    extractFromPoint P d 0 (P.G₁.encode d (P.G₁.generator d)) = none ∧
      extractFromPoint P d (P.G₀.order d) (P.G₁.encode d (P.G₁.generator d)) = none ∧
      extractFromPoint P d s (P.G₁.encode d 0) = none ∧
      extractFromPoint cofactor2PairingFamily d2 1 (cofactor2TorsionWord d2) = none ∧
      extractFromPoint cofactor2PairingFamily d2 1 (cofactor2ShiftedWord d2 Q2) = none := by
  have htor := (cofactor2TorsionWord_spec d2).2
  have hsh := (cofactor2ShiftedWord_spec d2 Q2).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [extractFromPoint]
  · simp [extractFromPoint]
  · simp [extractFromPoint, hs0, hsq]
  · simp only [extractFromPoint, htor, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [extractFromPoint, hsh, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]

/-- Negative guard isolation for `encryptToPoint`: independently rejects torsion/shifted/identity
`pk`, torsion/shifted/identity `qid`, and non-canonical `GT` message `m`, while all other
arguments are strictly valid. -/
example (P : BiDecodablePairingGroupFamily) (cm : CanonicalElemMembership P.GT.toFamily)
    (n : ℕ) (d : P.G₀.Desc) (M : P.GT.Carrier d) (badM : List Bool)
    (hbadM : cm.isElem d badM = false)
    (d2 : Cofactor2OddPrime) (pk2 Q2 M2 : ZMod d2.val) :
    encryptToPoint P cm n d (P.G₀.encode d 0) (P.G₁.encode d (P.G₁.generator d))
        (P.GT.encode d M) = pure none ∧
      encryptToPoint P cm n d (P.G₀.encode d (P.G₀.generator d)) (P.G₁.encode d 0)
        (P.GT.encode d M) = pure none ∧
      encryptToPoint P cm n d (P.G₀.encode d (P.G₀.generator d))
        (P.G₁.encode d (P.G₁.generator d)) badM = pure none ∧
      encryptToPoint cofactor2PairingFamily cofactor2GTMembership n d2
        (cofactor2TorsionWord d2) (cofactor2PairingFamily.G₁.encode d2 (1 : ZMod d2.val))
        (cofactor2PairingFamily.GT.encode d2 M2) = pure none ∧
      encryptToPoint cofactor2PairingFamily cofactor2GTMembership n d2
        (cofactor2ShiftedWord d2 pk2) (cofactor2PairingFamily.G₁.encode d2 (1 : ZMod d2.val))
        (cofactor2PairingFamily.GT.encode d2 M2) = pure none ∧
      encryptToPoint cofactor2PairingFamily cofactor2GTMembership n d2
        (cofactor2PairingFamily.G₀.encode d2 (1 : ZMod d2.val)) (cofactor2TorsionWord d2)
        (cofactor2PairingFamily.GT.encode d2 M2) = pure none ∧
      encryptToPoint cofactor2PairingFamily cofactor2GTMembership n d2
        (cofactor2PairingFamily.G₀.encode d2 (1 : ZMod d2.val)) (cofactor2ShiftedWord d2 Q2)
        (cofactor2PairingFamily.GT.encode d2 M2) = pure none := by
  have htor1 := (cofactor2TorsionWord_spec d2).2
  have htor0 : cofactor2PairingFamily.isElem₀ (d2, cofactor2TorsionWord d2) = false := htor1
  have hsh1 := (cofactor2ShiftedWord_spec d2 Q2).2
  have hsh0 : cofactor2PairingFamily.isElem₀ (d2, cofactor2ShiftedWord d2 pk2) = false :=
    (cofactor2ShiftedWord_spec d2 pk2).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [encryptToPoint]
  · simp [encryptToPoint]
  · simp [encryptToPoint, hbadM]
  · simp only [encryptToPoint, htor0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [encryptToPoint, hsh0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [encryptToPoint, htor1, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [encryptToPoint, hsh1, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]

/-- Universal nonzero encryption-coin and non-cleartext masking guarantee: for valid nonzero
`pk ≠ 0`, `Q ≠ 0`, and any `M : P.GT.Carrier d`, every ciphertext in `encryptToPoint`'s support
is `some ct` with non-identity `undelimit ct ≠ encode₀ 0` and masked `dropDelimited ct ≠ encodeT M`.
-/
example (P : BiDecodablePairingGroupFamily) (cm : CanonicalElemMembership P.GT.toFamily)
    (n : ℕ) (d : P.G₀.Desc) {pk : P.G₀.Carrier d} (hpk : pk ≠ 0)
    {Q : P.G₁.Carrier d} (hQ : Q ≠ 0) (M : P.GT.Carrier d) {o : Option (List Bool)}
    (ho : o ∈ (ProbComp.eval (encryptToPoint P cm n d (P.G₀.encode d pk) (P.G₁.encode d Q)
      (P.GT.encode d M))).support) :
    ∃ ct, o = some ct ∧
      undelimit ct ≠ P.G₀.encode d 0 ∧
      dropDelimited ct ≠ P.GT.encode d M := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [encryptToPoint_encode P cm n d hpk hQ M] at ho
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at ho
  obtain ⟨r, hr, rfl⟩ := ho
  have hrne : (r : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr
  obtain ⟨α, rfl⟩ := P.G₀.smul_generator_surjective d pk
  obtain ⟨γ₀, hγeq⟩ := P.G₁.toFamily.smul_generator_surjective d Q
  let γ : ZMod (P.G₀.order d) := γ₀
  have hQeq : γ • P.G₁.generator d = Q := hγeq
  subst hQeq
  have hα : α ≠ 0 := fun h0 => hpk (by simp [h0])
  have hγ : γ ≠ 0 := fun h0 => hQ (by simp [h0])
  refine ⟨_, rfl, ?_, ?_⟩
  · intro h
    rw [undelimit_encProd_encBits] at h
    exact smul_ne_zero hrne (P.G₀.generator_ne_zero d) (P.G₀.encode_injective d h)
  · intro h
    rw [dropDelimited_encProd_encBits] at h
    have heq := P.GT.encode_injective d h
    have hmask : (r : ZMod (P.G₀.order d)) •
        P.pair d (α • P.G₀.generator d) (γ • P.G₁.generator d) = 0 := by
      simpa using eq_sub_of_add_eq' heq
    rw [P.pair_smul_generator_smul_generator, smul_smul] at hmask
    exact smul_ne_zero (mul_ne_zero hrne (mul_ne_zero hα hγ)) (P.GT.generator_ne_zero d) hmask

/-- Negative guard isolation for `decryptWord` (universal guards and concrete malleated framings):
independently rejects non-canonical `encProd` framings (`[]`, `[true]`, arbitrary non-canonical
`badFrame`, and concrete malleated-delimiter ciphertexts on `d7` and `d5Cofactor2` whose
`undelimit`/`dropDelimited` components are valid non-identity elements), identity `sk`, identity
`u`, and non-canonical `GT` `v`, while all other arguments are strictly valid. -/
example (P : BiDecodablePairingGroupFamily) (cm : CanonicalElemMembership P.GT.toFamily)
    (d : P.G₀.Desc) (v₀ : P.GT.Carrier d) (badV badFrame : List Bool)
    (hbadV : cm.isElem d badV = false)
    (hframe : encProd encBits encBits (undelimit badFrame, dropDelimited badFrame) ≠ badFrame) :
    decryptWord P cm d (P.G₁.encode d (P.G₁.generator d)) [] = none ∧
      decryptWord P cm d (P.G₁.encode d (P.G₁.generator d)) [true] = none ∧
      decryptWord P cm d (P.G₁.encode d (P.G₁.generator d)) badFrame = none ∧
      decryptWord biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership d7
        (biDecodablePrimePairing.G₁.encode d7 (1 : ZMod 7)) [true, true, true] = none ∧
      decryptWord cofactor2PairingFamily cofactor2GTMembership d5Cofactor2
        (cofactor2PairingFamily.G₁.encode d5Cofactor2 (1 : ZMod 5))
        [true, false, true, true, true] = none ∧
      decryptWord P cm d (P.G₁.encode d 0)
        (encProd encBits encBits (P.G₀.encode d (P.G₀.generator d), P.GT.encode d v₀)) = none ∧
      decryptWord P cm d (P.G₁.encode d (P.G₁.generator d))
        (encProd encBits encBits (P.G₀.encode d 0, P.GT.encode d v₀)) = none ∧
      decryptWord P cm d (P.G₁.encode d (P.G₁.generator d))
        (encProd encBits encBits (P.G₀.encode d (P.G₀.generator d), badV)) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [decryptWord, encProd_apply, encBits_apply, delimit]
  · simp [decryptWord, encProd_apply, encBits_apply, delimit]
  · simp only [decryptWord, beq_false_of_ne hframe, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  · decide
  · decide
  · simp only [decryptWord, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  · simp only [decryptWord, undelimit_encProd_encBits, bne_self_eq_false, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [decryptWord, dropDelimited_encProd_encBits, hbadV, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]

/-- Negative guard isolation for `decryptWord` on `cofactor2PairingFamily`: independently rejects
order-2 torsion and coset-shifted `u` and `sk` words while all other arguments are strictly valid.
-/
example (d : Cofactor2OddPrime) (u₀ sk₀ m : ZMod d.val) :
    let validSk := cofactor2PairingFamily.G₁.encode d (1 : ZMod d.val)
    let validU := cofactor2PairingFamily.G₀.encode d (1 : ZMod d.val)
    let validV := cofactor2PairingFamily.GT.encode d m
    decryptWord cofactor2PairingFamily cofactor2GTMembership d validSk
        (encProd encBits encBits (cofactor2TorsionWord d, validV)) = none ∧
      decryptWord cofactor2PairingFamily cofactor2GTMembership d validSk
        (encProd encBits encBits (cofactor2ShiftedWord d u₀, validV)) = none ∧
      decryptWord cofactor2PairingFamily cofactor2GTMembership d (cofactor2TorsionWord d)
        (encProd encBits encBits (validU, validV)) = none ∧
      decryptWord cofactor2PairingFamily cofactor2GTMembership d (cofactor2ShiftedWord d sk₀)
        (encProd encBits encBits (validU, validV)) = none := by
  have htor1 := (cofactor2TorsionWord_spec d).2
  have htor0 : cofactor2PairingFamily.isElem₀ (d, cofactor2TorsionWord d) = false := htor1
  have hsh0 : cofactor2PairingFamily.isElem₀ (d, cofactor2ShiftedWord d u₀) = false :=
    (cofactor2ShiftedWord_spec d u₀).2
  have hsh1 := (cofactor2ShiftedWord_spec d sk₀).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [decryptWord, undelimit_encProd_encBits, htor0, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [decryptWord, undelimit_encProd_encBits, hsh0, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [decryptWord, htor1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [decryptWord, hsh1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Universal nonzero `realROMOracle` guarantee: both `H₁(id)` (channel `false`) and `Extract(id)`
(channel `true` under any nonzero master secret `s ≠ 0`) emit `P.G₁.encode d 0` with exact
probability `0`. -/
example (P : PairingGroupFamily) (d : P.G₀.Desc) (s : ZMod (P.G₀.order d)) (hs : s ≠ 0)
    (idStar id : List Bool) :
    ((realROMOracle P d s idStar (false, id) (fun _ => none, false)).map
      fun out => decide (out.1 = P.G₁.encode d 0)) true = 0 ∧
    ((realROMOracle P d s idStar (true, id) (fun _ => none, false)).map
      fun out => decide (out.1 = P.G₁.encode d 0)) true = 0 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  constructor
  · rw [PMF.apply_eq_zero_iff]
    simp only [realROMOracle, RandomOracle.answer, PMF.map_comp, Function.comp_def,
      Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff, decide_eq_true_eq,
      (P.G₁.encode_injective d).eq_iff]
    rintro ⟨u, -, h0⟩
    exact smul_ne_zero u.ne_zero (P.G₁.generator_ne_zero d) h0
  · rw [PMF.apply_eq_zero_iff]
    simp only [realROMOracle, RandomOracle.answer, PMF.map_comp, Function.comp_def,
      ↓reduceIte, PMF.mem_support_map_iff, decide_eq_true_eq,
      (P.G₁.encode_injective d).eq_iff, extractKey]
    rintro ⟨u, -, h0⟩
    exact smul_ne_zero hs (smul_ne_zero u.ne_zero (P.G₁.generator_ne_zero d)) h0

/-- Constant group-parameter generator selecting `d7`. -/
private def constSetupGen : ℕ → ProbComp PrimeDesc :=
  fun _ => pure d7

private theorem isPPTOn_constSetupGen : IsPPTOn encUnary encPrime constSetupGen :=
  (ComputableInPolyTime.const (encIn := encUnary) (encOut := encPrime) d7).isPPTOn

/-- Recover the master secret exponent in `{1, ..., 6}` matching a `d7` master public key. -/
private def findSecretMod7 (mpk : List Bool) : ℕ :=
  ([1, 2, 3, 4, 5, 6].find? fun i => encProd encPrime encBits (d7, encNat i) == mpk).getD 0

private theorem findSecretMod7_encode (s : ℕ) (hs1 : 1 ≤ s) (hs : s < 7) :
    findSecretMod7
      (encProd encPrime encBits
        (d7, biDecodablePrimePairing.G₀.encode d7
          ((s : ZMod 7) • biDecodablePrimePairing.G₀.generator d7))) = s := by
  have hs0 : ((s : ZMod 7) • biDecodablePrimePairing.G₀.generator d7) = (s : ZMod 7) := by
    simp [biDecodablePrimePairing, primeDecodablePairing, primeDecodableFields, primeFields]
  have hs1' : biDecodablePrimePairing.G₀.encode d7 (s : ZMod 7) = encNat s := by
    simp [ZMod.val_natCast_of_lt hs]
  rw [hs0, hs1']
  unfold findSecretMod7
  interval_cases s <;> decide

/-- Selective-ID ROM adversary breaking `BasicIdent` over `biDecodablePrimePairing` (`ZMod 7`):
queries `H₁(id*)`, recovers the small-order nonzero master secret `s ∈ {1, ..., 6}` from `mpk`,
derives `sk` via `extractFromPoint`, and decrypts the challenge ciphertext via `decryptWord`. -/
private def breakAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ mpk := do
    let qStar ← List.take 3 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [true])
    let s := findSecretMod7 mpk
    let sk := (extractFromPoint biDecodablePrimePairing d7 s qStar).getD []
    return {
      msg₀ := biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      state := sk }
  guess _ sk ct :=
    pure (decryptWord biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership d7 sk
      ct == some (biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)))

private theorem computableInPolyTime_findSecretMod7 :
    ComputableInPolyTime findSecretMod7 encBits encNat := by
  unfold findSecretMod7
  have henc : ComputableInPolyTime
      (fun x : List Bool × ℕ => encProd encPrime encBits (d7, encNat x.2))
      (encProd encBits encNat) encBits :=
    ((ComputableInPolyTime.const d7).prod
      (ComputableInPolyTime.encoding_comp (by fun_prop))).encoding_comp
  have hbeq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
    simp [beq_eq_decide]
  simp only [hbeq]
  realize_ppt

private theorem isPPT_breakAdversary : breakAdversary.IsPPT encBits where
  target := by
    dsimp only [breakAdversary]
    realize_ppt
  choose := by
    dsimp only [breakAdversary]
    have hsec : ComputableInPolyTime
        (fun x : (ℕ × List Bool × List Bool) × List Bool => findSecretMod7 x.1.2.2)
        (encProd (encProd encUnary (encProd encBits encBits)) encBits) encNat :=
      computableInPolyTime_findSecretMod7.comp (by fun_prop)
    have hext : ComputableInPolyTime
        (fun x : (ℕ × List Bool × List Bool) × List Bool =>
          (extractFromPoint biDecodablePrimePairing d7 (findSecretMod7 x.1.2.2) x.2).getD [])
        (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBits :=
      ComputableInPolyTime.optionGetDWithInput
        ((computableInPolyTime_extractFromPoint biDecodablePrimePairing).comp
          ((ComputableInPolyTime.const d7).prod (hsec.prod (by fun_prop))))
        (ComputableInPolyTime.const [])
    realize_ppt
  guess := by
    dsimp only [breakAdversary]
    have hd : ComputableInPolyTime (fun _ : ℕ × List Bool × List Bool => d7)
        Encryption.encGuessInput encPrime := by
      dsimp only [Encryption.encGuessInput]
      fun_prop
    have hsk : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1)
        Encryption.encGuessInput encBits := by
      dsimp only [Encryption.encGuessInput]
      fun_prop
    have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
        Encryption.encGuessInput encBits := by
      dsimp only [Encryption.encGuessInput]
      fun_prop
    have hdec : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          decryptWord biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership d7
            x.2.1 x.2.2)
        Encryption.encGuessInput (encSilentOption encBits) :=
      (computableInPolyTime_decryptWord biDecodablePrimePairing
        primeDecodableFields.toCanonicalElemMembership).comp (hd.prod (hsk.prod hct))
    have hres : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          decryptWord biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership d7
            x.2.1 x.2.2 == some (biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)))
        Encryption.encGuessInput encBool :=
      hdec.beq (ComputableInPolyTime.const (encOut := encSilentOption encBits)
        (some (biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7))))
    dsimp only [Encryption.encGuessInput] at hres ⊢
    realize_ppt

/-- Boundary check instantiating `isPPTOn_setup` at the `module` boundary. -/
example :
    IsPPTOn encUnary (encProd encBits encBits)
      (setup biDecodablePrimePairing.toPairingGroupFamily constSetupGen) :=
  isPPTOn_setup biDecodablePrimePairing.toPairingGroupFamily isPPTOn_constSetupGen

private def extractInChooseAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [true])
    return {
      msg₀ := biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      state := [] }
  guess _ _ _ := pure true

private def extractInGuessAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ :=
    pure {
      msg₀ := biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      state := [] }
  guess _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [true])
    return true

private def h1TargetAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [true])
    return {
      msg₀ := biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      state := [] }
  guess _ _ _ := pure true

private def extractOtherIdAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [false])
    return {
      msg₀ := biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      state := [] }
  guess _ _ _ := pure true

private def invalidChallengeAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ :=
    pure {
      msg₀ := Nat.bits 7
      msg₁ := biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      state := [] }
  guess _ _ _ := pure true

/-- Helper collapsing `encryptToPoint` on valid `d7` inputs inside `bfSelectiveROMGame` boundary
tests. -/
private theorem d7_encryptToPoint_bind_const (n : ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hs7 : s < 7)
    (γ : (ZMod 7)ˣ) (m : ZMod 7) (b : Bool) (k : Option (List Bool) → PMF Bool)
    (hk : ∀ ct, k (some ct) = PMF.pure b) :
    (ProbComp.eval (encryptToPoint biDecodablePrimePairing
        primeDecodableFields.toCanonicalElemMembership n d7
        (biDecodablePrimePairing.G₀.smul (d7, s,
          biDecodablePrimePairing.G₀.encode d7 (biDecodablePrimePairing.G₀.generator d7)))
        (biDecodablePrimePairing.G₁.encode d7 ((γ : ZMod 7) •
          biDecodablePrimePairing.G₁.generator d7))
        (biDecodablePrimePairing.GT.encode d7 m))).bind k = PMF.pure b := by
  have hsne : (s : ZMod 7) ≠ 0 := by
    interval_cases s <;> decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpk : ((s : ZMod 7) • biDecodablePrimePairing.G₀.generator d7) ≠ 0 :=
    smul_ne_zero hsne (biDecodablePrimePairing.G₀.generator_ne_zero d7)
  have hq : ((γ : ZMod 7) • biDecodablePrimePairing.G₁.generator d7) ≠ 0 :=
    smul_ne_zero γ.ne_zero (biDecodablePrimePairing.G₁.generator_ne_zero d7)
  rw [biDecodablePrimePairing.G₀.smul_encode,
    encryptToPoint_encode biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
      n d7 hpk hq m]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, hk,
    PMF.bind_const]

/-- `Extract(id*)` voids in both `choose` and `guess`, and an inadmissible challenge message
`Nat.bits 7` voids. -/
example (n : ℕ) (bit : Bool) :
    bfSelectiveROMGame biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
        constSetupGen extractInChooseAdversary bit n = PMF.pure false ∧
      bfSelectiveROMGame biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
        constSetupGen extractInGuessAdversary bit n = PMF.pure false ∧
      bfSelectiveROMGame biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
        constSetupGen invalidChallengeAdversary bit n = PMF.pure false := by
  have hvalid01 :
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (0 : ZMod 7)).bits =
        true ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (1 : ZMod 7)).bits =
        true := by
    decide
  have hmb : (if bit then biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      else biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)) =
      biDecodablePrimePairing.GT.encode d7 (if bit then (1 : ZMod 7) else 0) := by
    cases bit <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold bfSelectiveROMGame extractInChooseAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte,
      beq_self_eq_true, hvalid01.1, hvalid01.2, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_or, PMF.pure_bind, PMF.bind_map, PMF.pure_map, PMF.bind_bind,
      Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨hs1, hs7⟩ := biDecodablePrimePairing.G₀.mem_support_sampleNonzeroExp n d7 hs
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun γ _ => ?_).trans
      (PMF.bind_const _ _)
    simpa only [Function.update_self, PMF.pure_bind, hmb] using
      d7_encryptToPoint_bind_const n hs1 hs7 γ (if bit then 1 else 0) false _ (fun _ => rfl)
  · unfold bfSelectiveROMGame extractInGuessAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte,
      beq_self_eq_true, hvalid01.1, hvalid01.2, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_or, Function.update_self, PMF.pure_bind, PMF.bind_map, PMF.pure_map,
      Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨hs1, hs7⟩ := biDecodablePrimePairing.G₀.mem_support_sampleNonzeroExp n d7 hs
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun γ _ => ?_).trans
      (PMF.bind_const _ _)
    simpa only [hmb] using
      d7_encryptToPoint_bind_const n hs1 hs7 γ (if bit then 1 else 0) false _ (fun _ => rfl)
  · unfold bfSelectiveROMGame invalidChallengeAdversary constSetupGen
    have hbad :
        primeDecodableFields.toCanonicalElemMembership.isElem d7 (Nat.bits 7) = false := by
      decide
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, hbad, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.bind_const]

/-- `H₁(id*)` and `Extract(id' ≠ id*)` do not void `bfSelectiveROMGame`. -/
example (n : ℕ) :
    bfSelectiveROMGame biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
        constSetupGen h1TargetAdversary true n = PMF.pure true ∧
      bfSelectiveROMGame biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
        constSetupGen extractOtherIdAdversary true n = PMF.pure true := by
  have hvalid01 :
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (0 : ZMod 7)).bits =
        true ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (1 : ZMod 7)).bits =
        true := by
    decide
  refine ⟨?_, ?_⟩
  · unfold bfSelectiveROMGame h1TargetAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte,
      Bool.false_eq_true, hvalid01.1, hvalid01.2, Bool.and_self, Bool.not_false, PMF.pure_bind,
      PMF.bind_map, PMF.pure_map, PMF.bind_bind, Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨hs1, hs7⟩ := biDecodablePrimePairing.G₀.mem_support_sampleNonzeroExp n d7 hs
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun γ _ => ?_).trans
      (PMF.bind_const _ _)
    simpa only [Function.update_self, PMF.pure_bind] using
      d7_encryptToPoint_bind_const n hs1 hs7 γ 1 true _ (fun _ => rfl)
  · unfold bfSelectiveROMGame extractOtherIdAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte, hvalid01.1,
      hvalid01.2, Bool.and_self, Bool.false_or, (by decide : ([false] == [true]) = false),
      Bool.not_false, PMF.pure_bind, PMF.bind_map, PMF.pure_map, PMF.bind_bind,
      Function.comp_def, Function.update_of_ne (by decide : ([true] : List Bool) ≠ [false])]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨hs1, hs7⟩ := biDecodablePrimePairing.G₀.mem_support_sampleNonzeroExp n d7 hs
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun γ _ => ?_).trans
      (PMF.bind_const _ _)
    exact d7_encryptToPoint_bind_const n hs1 hs7 γ 1 true _ (fun _ => rfl)

/-- Adversary querying `H₁([false])` across both `choose` and `guess` and checking exact reply
consistency. -/
private def repeatIdAdversary : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let q₁ ← ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [false])
    return {
      msg₀ := biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)
      msg₁ := biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      state := q₁ }
  guess _ q₁ _ := do
    let q₂ ← ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [false])
    return (q₁ == q₂)

/-- Cross-stage lazy RO cache consistency: querying `H₁([false])` in `choose` and again in `guess`
returns the exact same value with probability `1` under `bfSelectiveROMGame`. -/
example (n : ℕ) (bit : Bool) :
    bfSelectiveROMGame biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
      constSetupGen repeatIdAdversary bit n = PMF.pure true := by
  have hvalid01 :
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (0 : ZMod 7)).bits =
        true ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7 (ZMod.val (1 : ZMod 7)).bits =
        true := by
    decide
  have hmb : (if bit then biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      else biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)) =
      biDecodablePrimePairing.GT.encode d7 (if bit then (1 : ZMod 7) else 0) := by
    cases bit <;> rfl
  unfold bfSelectiveROMGame repeatIdAdversary constSetupGen realROMOracle
  simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, RandomOracle.answer, PMF.map_comp, ↓reduceIte,
    Bool.false_eq_true, hvalid01.1, hvalid01.2, Bool.and_self, Bool.not_false,
    Function.update_of_ne (by decide : ([true] : List Bool) ≠ [false]),
    Function.update_of_ne (by decide : ([false] : List Bool) ≠ [true]),
    Function.update_self, beq_self_eq_true, PMF.pure_bind, PMF.bind_map,
    PMF.pure_map, PMF.bind_bind, Function.comp_def]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans
    (PMF.bind_const _ _)
  obtain ⟨hs1, hs7⟩ := biDecodablePrimePairing.G₀.mem_support_sampleNonzeroExp n d7 hs
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun γ _ => ?_).trans
    (PMF.bind_const _ _)
  simpa only [hmb] using
    d7_encryptToPoint_bind_const n hs1 hs7 γ (if bit then 1 else 0) true _ (fun _ => rfl)

/-- Concrete `bfSelectiveROMGame` evaluation for `breakAdversary`: outputs `PMF.pure b`. -/
private theorem bfSelectiveROMGame_breakAdversary (b : Bool) (n : ℕ) :
    bfSelectiveROMGame biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
      constSetupGen breakAdversary b n = PMF.pure b := by
  have hbit : (some (if b then (1 : ZMod 7) else 0).val.bits ==
      some (ZMod.val (1 : ZMod 7)).bits) = b := by
    cases b <;> decide
  have htake3 : ∀ γ : (ZMod 7)ˣ,
      List.take 3 (ZMod.val ((γ : ZMod 7) • (1 : ZMod 7))).bits =
        (ZMod.val ((γ : ZMod 7) • (1 : ZMod 7))).bits := fun γ => by
    revert γ
    decide
  have hvalid01 :
      primeDecodableFields.toCanonicalElemMembership.isElem d7
          (biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)) = true ∧
      primeDecodableFields.toCanonicalElemMembership.isElem d7
          (biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)) = true := by
    decide
  unfold bfSelectiveROMGame breakAdversary constSetupGen
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b), PMF.bind_const]
  intro s hs
  obtain ⟨hs1, hs_lt⟩ := biDecodablePrimePairing.G₀.mem_support_sampleNonzeroExp n d7 hs
  have hsmul : primeSMul (d7, s, (ZMod.val (1 : ZMod 7)).bits) =
      biDecodablePrimePairing.G₀.encode d7
        ((s : ZMod 7) • biDecodablePrimePairing.G₀.generator d7) :=
    biDecodablePrimePairing.G₀.smul_encode d7 s (biDecodablePrimePairing.G₀.generator d7)
  rw [hsmul, findSecretMod7_encode s hs1 hs_lt]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, realROMOracle, RandomOracle.answer,
    PMF.map_comp, ↓reduceIte, Bool.false_eq_true, Prod.map, id_eq, Function.comp_def, htake3,
    Function.update_self, hvalid01.1, hvalid01.2, Bool.and_self, PMF.pure_bind, PMF.bind_map,
    PMF.pure_map, PMF.bind_bind]
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b), PMF.bind_const]
  intro γ _
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hQ : ((γ : ZMod 7) • biDecodablePrimePairing.G₁.generator d7) ≠ 0 :=
    smul_ne_zero γ.ne_zero (biDecodablePrimePairing.G₁.generator_ne_zero d7)
  have hpk : ((s : ZMod 7) • biDecodablePrimePairing.G₀.generator d7) ≠ 0 :=
    smul_ne_zero (biDecodablePrimePairing.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d7 hs)
      (biDecodablePrimePairing.G₀.generator_ne_zero d7)
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b), PMF.bind_const]
  intro oct hoct
  have hmb : (if b then biDecodablePrimePairing.GT.encode d7 (1 : ZMod 7)
      else biDecodablePrimePairing.GT.encode d7 (0 : ZMod 7)) =
      biDecodablePrimePairing.GT.encode d7 (if b then (1 : ZMod 7) else 0) := by
    cases b <;> rfl
  have hoct' : oct ∈ (ProbComp.eval (encryptToPoint biDecodablePrimePairing
      primeDecodableFields.toCanonicalElemMembership n d7
      (biDecodablePrimePairing.G₀.encode d7
        ((s : ZMod 7) • biDecodablePrimePairing.G₀.generator d7))
      (biDecodablePrimePairing.G₁.encode d7
        ((γ : ZMod 7) • biDecodablePrimePairing.G₁.generator d7))
      (biDecodablePrimePairing.GT.encode d7 (if b then (1 : ZMod 7) else 0)))).support := by
    simpa only [hmb] using hoct
  cases oct with
  | none =>
    rw [encryptToPoint_encode biDecodablePrimePairing
      primeDecodableFields.toCanonicalElemMembership n d7 hpk hQ] at hoct'
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, reduceCtorEq, and_false, exists_false] at hoct'
  | some ct =>
    have hext := extractFromPoint_encode biDecodablePrimePairing d7 hs1 hs_lt hQ
    have hdec := decryptWord_encryptToPoint biDecodablePrimePairing
      primeDecodableFields.toCanonicalElemMembership n d7 hs_lt
      (if b then (1 : ZMod 7) else 0) hoct'
    rw [hext, Option.bind_some] at hdec
    simp only [hext, Option.getD_some, hdec, Bool.not_false, Bool.and_true]
    exact congrArg PMF.pure hbit

/-- Concrete security break: `BFSelectiveROMSecure` fails for the small-order `ZMod 7` fixture
`biDecodablePrimePairing`. -/
example :
    ¬ BFSelectiveROMSecure biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
      constSetupGen := by
  intro hsec
  have hneg := hsec breakAdversary isPPT_breakAdversary
  have hadv : ∀ n, Game.advantage
      (bfSelectiveROMGame biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
        constSetupGen breakAdversary false n)
      (bfSelectiveROMGame biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
        constSetupGen breakAdversary true n)
      = 1 := fun n => by
    rw [bfSelectiveROMGame_breakAdversary false n, bfSelectiveROMGame_breakAdversary true n]
    simp [Game.advantage, Game.succProbability]
  exact not_negligible_const one_ne_zero (by simpa only [hadv] using hneg)

/-- Family-polymorphic client instantiating `bfSelectiveROMSecure_of_decisionBDH` over an arbitrary
`BiDecodablePairingGroupFamily`. -/
example (P : BiDecodablePairingGroupFamily) (cm : CanonicalElemMembership P.GT.toFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc)
    (hDBDH : P.DecisionBDH fun n => ProbComp.eval (setupGen n)) :
    BFSelectiveROMSecure P cm setupGen :=
  bfSelectiveROMSecure_of_decisionBDH P cm hDBDH

end CslibFrontierTests.Crypto.BonehFranklinIBESecurity
