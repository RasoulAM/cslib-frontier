/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehFranklinIBE
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Boneh-Franklin `BasicIdent` target-group variant over pairing group families

This module instantiates the target-group message variant of the algebraic `BasicIdent` core
(`Cslib.Crypto.BonehFranklinIBE`) over a `Cslib.Crypto.BiDecodablePairingGroupFamily` `P` and
canonical target-group membership predicate `cm : CanonicalElemMembership P.GT.toFamily` on
binary words, with messages in the target group `P.GT`:

* `setup P setupGen n`: draws group parameters `d ← setupGen n`, samples a nonzero master secret
  `s ← P.G₀.sampleNonzeroExp n d` in `{1, ..., P.G₀.order d - 1}`, and outputs
  `(⟨d, s • g₀⟩, ⟨d, s⟩)`.
* `extractFromPoint P d s qid`: validates `0 < s < P.G₀.order d` and canonical non-identity
  `G₁` membership of `qid` (`P.isElem₁` and `qid ≠ P.G₁.encode d 0`), returning
  `some (s • qid)` on valid inputs and `none` otherwise.
* `encryptToPoint P cm n d pk qid m`: validates canonical non-identity `G₀` membership of `pk`,
  canonical non-identity `G₁` membership of `qid`, and canonical `GT` membership of `m`
  (`cm.isElem d m`), then draws nonzero randomness `r ← P.G₀.sampleNonzeroExp n d` and outputs
  `some ⟨r • g₀, m + r • e(pk, qid)⟩` (failing closed to `pure none` on invalid inputs).
* `decryptWord P cm d sk ct`: validates canonical `encProd encBits encBits` framing of `ct`,
  canonical non-identity `G₁` membership of `sk`, canonical non-identity `G₀` membership of
  `ct.u = undelimit ct`, and canonical `GT` membership of `ct.v = dropDelimited ct`, returning
  `some (ct.v - e(ct.u, sk))` via `Cslib.Crypto.PrimeOrderGroupFamily.wordSub` and `none`
  otherwise.

All four algorithms are certified uniform strict PPT / polynomial time (`isPPTOn_setup`,
`computableInPolyTime_extractFromPoint`, `isPPTOn_encryptToPoint`,
`computableInPolyTime_decryptWord`), and `decryptWord_encryptToPoint` proves perfect decryption
correctness by reducing directly to `BonehFranklinIBE.Params.decrypt_encrypt`.

## Main definitions

* `Cslib.Crypto.BonehFranklinIBE.setup`, `Cslib.Crypto.BonehFranklinIBE.extractFromPoint`,
  `Cslib.Crypto.BonehFranklinIBE.encryptToPoint`, `Cslib.Crypto.BonehFranklinIBE.decryptWord`:
  validated word-level `BasicIdent` operations over `P` and `cm`.

## Main results

* `Cslib.Crypto.BonehFranklinIBE.mem_support_setup`: support characterization of `setup`
  (nonzero canonical master secret and non-identity master public key).
* `Cslib.Crypto.BonehFranklinIBE.extractFromPoint_eq_some_iff`,
  `Cslib.Crypto.BonehFranklinIBE.extractFromPoint_encode`,
  `Cslib.Crypto.BonehFranklinIBE.encryptToPoint_encode`,
  `Cslib.Crypto.BonehFranklinIBE.decryptWord_eq_some_iff`: exact acceptance and evaluation laws
  for validated extraction, encryption, and decryption.
* `Cslib.Crypto.BonehFranklinIBE.isPPTOn_setup`,
  `Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_extractFromPoint`,
  `Cslib.Crypto.BonehFranklinIBE.isPPTOn_encryptToPoint`,
  `Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_decryptWord`: strict-PPT and polynomial-time
  certificates for the word-level scheme.
* `Cslib.Crypto.BonehFranklinIBE.decryptWord_encryptToPoint`: perfect decryption correctness.

## Scope and deviations

* Messages live directly in the target group `P.GT` (encoded as `P.GT.encode d m` and validated
  by `cm : CanonicalElemMembership P.GT.toFamily`) rather than passing through `[BonehShoup2023]`
  `E_BF` (§15.6.3.1, KDF + symmetric encryption, proved under Decision BDH + KDF +
  symmetric-encryption security in §15.6.3.3 Theorem 15.6) or through Boneh-Franklin's second
  random oracle `H₂ : GT → {0, 1}^n` (`[BonehFranklin2003]`, §4.1, Theorem 4.1, under
  Computational BDH). Accordingly, selective-ID ROM security in `BonehFranklinIBE.Security` is an
  original reduction resting on `DecisionBDH` (`[BonehShoup2023]` §15.6.3.2, Attack Game 15.8 /
  Definition 15.12).
* Both master key generation (`setup`) and encryption (`encryptToPoint`) draw nonzero exponents
  in `{1, ..., P.G₀.order d - 1}` via `P.G₀.sampleNonzeroExp n d` (within `1 / 2 ^ n` statistical
  distance of uniform units `(ZMod (P.G₀.order d))ˣ`). No `register_result` entry is claimed for
  `[BonehShoup2023]` Theorem 15.6 or `[BonehFranklin2003]` Theorem 4.1.

## References

* [D. Boneh, M. Franklin, *Identity-Based Encryption from the Weil Pairing*,
  SIAM J. Comput., 2003, 32(3), pp. 586-615][BonehFranklin2003], Section 4.1 (Theorem 4.1).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.6.3.
-/

public section

namespace Cslib.Crypto.BonehFranklinIBE

open Probability Turing.MultiTapeTM

/-! ### Pairing-group bridge -/

/-- Package the generators and bilinear map of a `PairingGroupFamily` at parameters `d` as
`BonehFranklinIBE.Params`. -/
private def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₁ := P.G₀.generator d
  pair := P.pair d

/-! ### Word-level `BasicIdent` algorithms -/

/-- **Boneh-Franklin `BasicIdent` master setup** over `P`: draw group parameters `d ← setupGen n`,
sample nonzero master secret `s ← P.G₀.sampleNonzeroExp n d` in `{1, ..., P.G₀.order d - 1}`,
and return `(mpk, msk) = (⟨d, s • g₀⟩, ⟨d, s⟩)`. -/
@[expose] noncomputable def setup (P : PairingGroupFamily)
    (setupGen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let d ← setupGen n
  let s ← P.G₀.sampleNonzeroExp n d
  let pk := P.G₀.smul (d, s, P.G₀.encode d (P.G₀.generator d))
  return (encProd P.G₀.encDesc encBits (d, pk), encProd P.G₀.encDesc encNat (d, s))

/-- Every `(mpk, msk)` pair in the support of `setup P setupGen n` comes from a supported parameter
description `d` and a canonical nonzero master secret `1 ≤ s < P.G₀.order d`, yielding a canonical
non-identity master public key `s • g₀ ≠ 0`. -/
theorem mem_support_setup (P : PairingGroupFamily) (setupGen : ℕ → ProbComp P.G₀.Desc) (n : ℕ)
    {mpk msk : List Bool} (h : (mpk, msk) ∈ (ProbComp.eval (setup P setupGen n)).support) :
    ∃ d ∈ (ProbComp.eval (setupGen n)).support, ∃ s : ℕ,
      1 ≤ s ∧ s < P.G₀.order d ∧ (s : ZMod (P.G₀.order d)) ≠ 0 ∧
      mpk = encProd P.G₀.encDesc encBits
        (d, P.G₀.encode d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d)) ∧
      msk = encProd P.G₀.encDesc encNat (d, s) := by
  unfold setup at h
  supp_cases h with ⟨d, hd, s, hs, hmpk, hmsk⟩
  obtain ⟨hs1, hsq⟩ := P.G₀.mem_support_sampleNonzeroExp n d hs
  refine ⟨d, hd, s, hs1, hsq, P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hs, ?_, hmsk⟩
  simpa only [P.G₀.smul_encode] using hmpk

/-- **Validated identity secret key extraction** on an encoded identity point `qid ∈ G₁`: validates
`0 < s < P.G₀.order d`, canonical `G₁` membership `P.isElem₁ (d, qid)`, and non-identity
`qid != P.G₁.encode d 0`, returning `some (s • qid)` on valid inputs and `none` otherwise. -/
@[expose] def extractFromPoint (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (s : ℕ)
    (qid : List Bool) : Option (List Bool) :=
  if decide (0 < s) && decide (s < P.G₀.order d) &&
      P.isElem₁ (d, qid) && (qid != P.G₁.encode d 0) then
    some (P.G₁.smul (d, s, qid))
  else
    none

/-- Exact acceptance characterization for `extractFromPoint`: it succeeds with `some sk` iff
`0 < s < P.G₀.order d` and `qid` canonically encodes a nonzero `Q ∈ G₁`, in which case
`sk = P.G₁.encode d (extractKey s Q)`. -/
theorem extractFromPoint_eq_some_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ℕ) (qid sk : List Bool) :
    extractFromPoint P d s qid = some sk ↔
      0 < s ∧ s < P.G₀.order d ∧
        ∃ Q : P.G₁.Carrier d, Q ≠ 0 ∧ qid = P.G₁.encode d Q ∧
          sk = P.G₁.encode d (extractKey (s : ZMod (P.G₀.order d)) Q) := by
  unfold extractFromPoint
  constructor
  · intro h
    split_ifs at h with hok
    · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
      rcases hok with ⟨⟨⟨hs0, hsq⟩, hmem⟩, hne⟩
      cases hdec : P.decode₁ d qid with
      | none => simp [BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
          DecodablePrimeOrderGroupFamily.isElem, hdec] at hmem
      | some Q =>
        have hqid : qid = P.G₁.encode d Q := P.encode₁_eq_of_decode₁_eq_some hdec
        have hQ : Q ≠ 0 := fun h0 => hne (by rw [hqid, h0])
        refine ⟨hs0, hsq, Q, hQ, hqid, ?_⟩
        simpa only [hqid, Option.some.injEq, P.G₁.smul_encode, extractKey] using h.symm
  · rintro ⟨hs0, hsq, Q, hQ, rfl, rfl⟩
    have hmem : P.isElem₁ (d, P.G₁.encode d Q) = true := P.G₁Dec.isElem_encode d Q
    have hne : (P.G₁.encode d Q != P.G₁.encode d 0) = true := by
      rw [P.G₁.toFamily.bne_encode_zero, decide_eq_true hQ]
    simp only [hs0, hsq, hmem, hne, decide_true, Bool.and_self, ↓reduceIte, P.G₁.smul_encode,
      extractKey]

/-- On a canonical nonzero master secret `0 < s < P.G₀.order d` and canonical non-identity `G₁`
point `Q ≠ 0`, `extractFromPoint` returns `some (P.G₁.encode d (extractKey s Q))`. -/
theorem extractFromPoint_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) {s : ℕ}
    (hs0 : 0 < s) (hsq : s < P.G₀.order d) {Q : P.G₁.Carrier d} (hQ : Q ≠ 0) :
    extractFromPoint P d s (P.G₁.encode d Q) =
      some (P.G₁.encode d (extractKey (s : ZMod (P.G₀.order d)) Q)) :=
  (extractFromPoint_eq_some_iff P d s (P.G₁.encode d Q) _).mpr ⟨hs0, hsq, Q, hQ, rfl, rfl⟩

/-- **Validated `BasicIdent` encryption** of an encoded target-group message `m` to encoded master
public key `pk` and encoded identity point `qid`: validates canonical non-identity `pk ∈ G₀`,
canonical non-identity `qid ∈ G₁`, and canonical `m ∈ GT` (`cm.isElem d m`), then samples nonzero
`r ← P.G₀.sampleNonzeroExp n d` and outputs `some ⟨r • g₀, m + r • e(pk, qid)⟩`, failing closed
to `pure none` on any invalid input. -/
@[expose] noncomputable def encryptToPoint (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk qid m : List Bool) : ProbComp (Option (List Bool)) :=
  if P.isElem₀ (d, pk) && (pk != P.G₀.encode d 0) &&
      P.isElem₁ (d, qid) && (qid != P.G₁.encode d 0) &&
      cm.isElem d m then do
    let r ← P.G₀.sampleNonzeroExp n d
    let u := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
    let shared := P.GT.smul (d, r, P.pairEncoded (d, pk, qid))
    let v := P.GT.add (d, m, shared)
    return some (encProd encBits encBits (u, v))
  else
    pure none

/-- On canonical non-identity `pk ≠ 0`, canonical non-identity `Q ≠ 0`, and canonical target-group
message `M`, `encryptToPoint` simplifies to sampling `r ← P.G₀.sampleNonzeroExp n d` and emitting
`some ⟨r • g₀, M + r • e(pk, Q)⟩`. -/
theorem encryptToPoint_encode (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : P.G₀.Carrier d} (hpk : pk ≠ 0) {Q : P.G₁.Carrier d} (hQ : Q ≠ 0)
    (M : P.GT.Carrier d) :
    encryptToPoint P cm n d (P.G₀.encode d pk) (P.G₁.encode d Q) (P.GT.encode d M) = do
      let r ← P.G₀.sampleNonzeroExp n d
      let u := P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)
      let v := P.GT.encode d (M + (r : ZMod (P.G₀.order d)) • P.pair d pk Q)
      return some (encProd encBits encBits (u, v)) := by
  simp only [encryptToPoint, DecodablePairingGroupFamily.isElem₀,
    BiDecodablePairingGroupFamily.isElem₁, DecodablePairingGroupFamily.toDecodableG₀,
    BiDecodablePairingGroupFamily.G₁Dec, DecodablePrimeOrderGroupFamily.isElem,
    P.decode₀_encode, P.decode₁_encode, Option.isSome_some, P.G₀.bne_encode_zero,
    decide_eq_true hpk, P.G₁.toFamily.bne_encode_zero, decide_eq_true hQ, cm.isElem_encode,
    Bool.and_self, ↓reduceIte, P.G₀.smul_encode, P.pairEncoded_encode, P.GT.smul_encode,
    P.GT.add_encode]

/-- **Validated `BasicIdent` decryption** of ciphertext `ct = ⟨u, v⟩` under encoded identity secret
key `sk`: validates canonical `encProd encBits encBits` framing of `ct`, canonical non-identity
`sk ∈ G₁`, canonical non-identity `u ∈ G₀`, and canonical `v ∈ GT` (`cm.isElem d v`), returning
`some (v - e(u, sk))` on valid inputs and `none` otherwise. -/
@[expose] def decryptWord (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (d : P.G₀.Desc) (sk ct : List Bool) :
    Option (List Bool) :=
  let u := undelimit ct
  let v := dropDelimited ct
  if (encProd encBits encBits (u, v) == ct) &&
      P.isElem₁ (d, sk) && (sk != P.G₁.encode d 0) &&
      P.isElem₀ (d, u) && (u != P.G₀.encode d 0) &&
      cm.isElem d v then
    some (P.GT.toFamily.wordSub d v (P.pairEncoded (d, u, sk)))
  else
    none

/-- Exact acceptance characterization for `decryptWord`: it returns `some m` iff `sk` canonically
encodes a nonzero `sk₀ ∈ G₁`, `ct` is the canonical `encProd encBits encBits` framing of a nonzero
`u₀ ∈ G₀` and a `v₀ ∈ GT`, and `m = P.GT.encode d (v₀ - e(u₀, sk₀))`. -/
theorem decryptWord_eq_some_iff (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (d : P.G₀.Desc) (sk ct m : List Bool) :
    decryptWord P cm d sk ct = some m ↔
      ∃ (sk₀ : P.G₁.Carrier d) (u₀ : P.G₀.Carrier d) (v₀ : P.GT.Carrier d),
        sk₀ ≠ 0 ∧ u₀ ≠ 0 ∧
        sk = P.G₁.encode d sk₀ ∧
        ct = encProd encBits encBits (P.G₀.encode d u₀, P.GT.encode d v₀) ∧
        m = P.GT.encode d (v₀ - P.pair d u₀ sk₀) := by
  unfold decryptWord
  dsimp only
  constructor
  · intro h
    split_ifs at h with hok
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
      rcases hok with ⟨⟨⟨⟨⟨hframe, hskElem⟩, hskNe⟩, huElem⟩, huNe⟩, hvElem⟩
      cases hskDec : P.decode₁ d sk with
      | none => simp [BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
          DecodablePrimeOrderGroupFamily.isElem, hskDec] at hskElem
      | some sk₀ =>
        cases huDec : P.decode₀ d (undelimit ct) with
        | none => simp [DecodablePairingGroupFamily.isElem₀,
            DecodablePairingGroupFamily.toDecodableG₀,
            DecodablePrimeOrderGroupFamily.isElem, huDec] at huElem
        | some u₀ =>
          have hskEq : sk = P.G₁.encode d sk₀ := P.encode₁_eq_of_decode₁_eq_some hskDec
          have huEq : undelimit ct = P.G₀.encode d u₀ := P.encode_eq_of_decode₀_eq_some huDec
          obtain ⟨v₀, hvEq⟩ := (cm.isElem_iff d (dropDelimited ct)).mp hvElem
          have hsk0 : sk₀ ≠ 0 := fun h0 => hskNe (by rw [hskEq, h0])
          have hu0 : u₀ ≠ 0 := fun h0 => huNe (by rw [huEq, h0])
          refine ⟨sk₀, u₀, v₀, hsk0, hu0, hskEq, ?_, ?_⟩
          · rw [← hframe, huEq, hvEq]
          · simp only [Option.some.injEq] at h
            rw [← h, hskEq, huEq, hvEq, P.pairEncoded_encode, P.GT.toFamily.wordSub_encode]
  · rintro ⟨sk₀, u₀, v₀, hsk0, hu0, rfl, rfl, rfl⟩
    simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits, beq_self_eq_true,
      DecodablePairingGroupFamily.isElem₀, BiDecodablePairingGroupFamily.isElem₁,
      DecodablePairingGroupFamily.toDecodableG₀, BiDecodablePairingGroupFamily.G₁Dec,
      DecodablePrimeOrderGroupFamily.isElem, P.decode₀_encode, P.decode₁_encode,
      Option.isSome_some, P.G₁.toFamily.bne_encode_zero, decide_eq_true hsk0,
      P.G₀.bne_encode_zero, decide_eq_true hu0, cm.isElem_encode, Bool.and_self, ↓reduceIte,
      P.pairEncoded_encode, P.GT.toFamily.wordSub_encode]

/-! ### Efficiency certificates -/

/-- `setup P setupGen` is uniform strict PPT whenever `setupGen` is. -/
theorem isPPTOn_setup (P : PairingGroupFamily) {setupGen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc setupGen) :
    IsPPTOn encUnary (encProd encBits encBits) (setup P setupGen) := by
  have _ := P.G₀.isPPTOn_sampleNonzeroExp (γ := ℕ × P.G₀.Desc)
    (encIn := encProd encUnary P.G₀.encDesc) (n := Prod.fst) (d := Prod.snd)
    (by fun_prop) (by fun_prop)
  unfold setup
  realize_ppt

/-- `extractFromPoint` is computable in polynomial time. -/
theorem computableInPolyTime_extractFromPoint (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × List Bool => extractFromPoint P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encNat encBits)) (encSilentOption encBits) := by
  have _ : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × List Bool => P.isElem₁ (p.1, p.2.2))
      (encProd P.G₀.encDesc (encProd encNat encBits)) encBool :=
    P.computableInPolyTime_isElem₁_app (by fun_prop) (by fun_prop)
  have _ : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × List Bool => P.G₁.encode p.1 0)
      (encProd P.G₀.encDesc (encProd encNat encBits)) encBits :=
    P.G₁.toFamily.computableInPolyTime_encode_zero (by fun_prop)
  unfold extractFromPoint
  realize_ppt

/-- `encryptToPoint` is uniform strict PPT. -/
theorem isPPTOn_encryptToPoint (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      (encSilentOption encBits) (fun ⟨n, d, pk, qid, m⟩ => encryptToPoint P cm n d pk qid m) := by
  have _ : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool => P.isElem₀ (x.2.1, x.2.2.1))
      (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      encBool :=
    P.computableInPolyTime_isElem₀_app (by fun_prop) (by fun_prop)
  have _ : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool => P.isElem₁ (x.2.1, x.2.2.2.1))
      (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      encBool :=
    P.computableInPolyTime_isElem₁_app (by fun_prop) (by fun_prop)
  have _ : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool => cm.isElem x.2.1 x.2.2.2.2)
      (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      encBool :=
    cm.computableInPolyTime_isElem_app (by fun_prop) (by fun_prop)
  have _ : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool => P.G₁.encode x.2.1 0)
      (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
      encBits :=
    P.G₁.toFamily.computableInPolyTime_encode_zero (by fun_prop)
  have _ := P.G₀.isPPTOn_sampleNonzeroExp
    (γ := ℕ × P.G₀.Desc × List Bool × List Bool × List Bool)
    (encIn := encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))))
    (n := fun x => x.1) (d := fun x => x.2.1) (by fun_prop) (by fun_prop)
  unfold encryptToPoint
  realize_ppt

/-- `decryptWord` is computable in polynomial time. -/
theorem computableInPolyTime_decryptWord (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => decryptWord P cm p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encBits encBits)) (encSilentOption encBits) := by
  let encIn := encProd P.G₀.encDesc (encProd encBits encBits)
  have hd : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => p.1)
      encIn P.G₀.encDesc := by
    dsimp only [encIn]
    fun_prop
  have hsk : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => p.2.1)
      encIn encBits := by
    dsimp only [encIn]
    fun_prop
  have hct : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => p.2.2)
      encIn encBits := by
    dsimp only [encIn]
    fun_prop
  have hu : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => undelimit p.2.2)
      encIn encBits := by
    dsimp only [encIn]
    fun_prop
  have hv : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool => dropDelimited p.2.2)
      encIn encBits := by
    dsimp only [encIn]
    fun_prop
  have hframe : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool =>
        encProd encBits encBits (undelimit p.2.2, dropDelimited p.2.2) == p.2.2)
      encIn encBool := ((hu.prod hv).encoding_comp).beq hct
  have _ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool =>
        (encProd encBits encBits (undelimit p.2.2, dropDelimited p.2.2) == p.2.2) &&
          P.isElem₁ (p.1, p.2.1) && (p.2.1 != P.G₁.encode p.1 0) &&
          P.isElem₀ (p.1, undelimit p.2.2) && (undelimit p.2.2 != P.G₀.encode p.1 0) &&
          cm.isElem p.1 (dropDelimited p.2.2))
      (encProd P.G₀.encDesc (encProd encBits encBits)) encBool :=
    ((((hframe.bool_and' (P.computableInPolyTime_isElem₁_app hd hsk)).bool_and'
      (hsk.bne (P.G₁.toFamily.computableInPolyTime_encode_zero hd))).bool_and'
      (P.computableInPolyTime_isElem₀_app hd hu)).bool_and'
      (hu.bne (P.G₀.computableInPolyTime_encode_zero hd))).bool_and'
      (cm.computableInPolyTime_isElem_app hd hv)
  unfold decryptWord
  dsimp only
  realize_ppt

/-! ### Correctness -/

/-- **Perfect decryption correctness** of word-level `BasicIdent`: for every group parameter `d`,
master secret `s < P.G₀.order d`, identity point `Q : P.G₁.Carrier d`, and target-group message
`M : P.GT.Carrier d`, every ciphertext `some ct` in the support of `encryptToPoint` decrypts under
`extractFromPoint` back to `some (P.GT.encode d M)`. Both `0 < s` and `Q ≠ 0` follow from `hct`. -/
theorem decryptWord_encryptToPoint (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (n : ℕ) (d : P.G₀.Desc) {s : ℕ}
    (hsq : s < P.G₀.order d) {Q : P.G₁.Carrier d} (M : P.GT.Carrier d) {ct : List Bool}
    (hct : some ct ∈ (ProbComp.eval (encryptToPoint P cm n d
      (P.G₀.encode d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d))
      (P.G₁.encode d Q) (P.GT.encode d M))).support) :
    (extractFromPoint P d s (P.G₁.encode d Q)).bind (fun sk => decryptWord P cm d sk ct) =
      some (P.GT.encode d M) := by
  have hs0 : 0 < s := by
    refine Nat.pos_of_ne_zero fun hs => ?_
    subst hs
    simp [encryptToPoint] at hct
  have hQ : Q ≠ 0 := by
    intro h0
    subst h0
    simp [encryptToPoint] at hct
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hsne : (s : ZMod (P.G₀.order d)) ≠ 0 := by
    intro h0
    have hdvd : P.G₀.order d ∣ s := (ZMod.natCast_eq_zero_iff s (P.G₀.order d)).mp h0
    exact absurd (Nat.le_of_dvd hs0 hdvd) (by omega)
  have hpk : ((s : ZMod (P.G₀.order d)) • P.G₀.generator d) ≠ 0 :=
    smul_ne_zero hsne (P.G₀.generator_ne_zero d)
  rw [encryptToPoint_encode P cm n d hpk hQ M] at hct
  supp_cases hct with ⟨r, hr, hsome⟩
  cases hsome
  have hrne : (r : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr
  rw [extractFromPoint_encode P d hs0 hsq hQ, Option.bind_some, decryptWord_eq_some_iff]
  refine ⟨extractKey (s : ZMod (P.G₀.order d)) Q,
    (r : ZMod (P.G₀.order d)) • P.G₀.generator d,
    M + (r : ZMod (P.G₀.order d)) • P.pair d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d) Q,
    smul_ne_zero hsne hQ, smul_ne_zero hrne (P.G₀.generator_ne_zero d), rfl, rfl, ?_⟩
  exact congrArg (P.GT.encode d)
    ((toParams P.toPairingGroupFamily d).decrypt_encrypt id
      (s : ZMod (P.G₀.order d)) Q (r : ZMod (P.G₀.order d)) M).symm

end Cslib.Crypto.BonehFranklinIBE
