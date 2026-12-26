/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Protocols.BellareMicaliOT
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.CloseTo -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-level Chou–Orlandi oblivious transfer in the random-oracle model

This module defines the word-level algorithms, polynomial-time efficiency certificates,
completeness, and unconditional/statistical receiver privacy for the 1-out-of-2 Chou–Orlandi
oblivious transfer protocol [ChouOrlandi2015] over a `DecodablePrimeOrderGroupFamily` `F` in the
random-oracle model, reusing `PrimeOrderGroupFamily.wordSub` for group subtraction.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.COKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.COReceiverState`,
  `Cslib.Crypto.PrimeOrderGroupFamily.COCiphertextPair`: word-level wire records and
  `enc_structure` encodings for Chou–Orlandi keys, receiver states, and ciphertext pairs.
* `Cslib.Crypto.PrimeOrderGroupFamily.COReceiverIn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.COSenderEncIn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.COReceiverDecIn`: structured algorithm inputs with
  `enc_structure` encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.coSetupProb`: uniform strict-PPT sender setup sampling a
  nonzero scalar `a ← F.sampleNonzeroExp n d` and outputting `(encode (a • g), encNat a)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.coValidKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.coReceiverScalar`,
  `Cslib.Crypto.PrimeOrderGroupFamily.coSafeExp`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coValidReceiverMsg`: canonical key-pair,
  non-degenerate receiver scalar, and receiver-message validation predicates.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coReceiverProb`: uniform strict-PPT receiver first
  message, returning `none` unless `F.isElem (d, pkWord)`, `pkWord ≠ F.encode d 0`, and
  `2 < F.order d`, and sampling a nonzero scalar avoiding `0` and `pkWord`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderEncOracle`: uniform strict oracle-PPT sender
  encryption against a random oracle `H : List Bool → List Bool`, returning `none` unless
  `F.coValidKeyPair d keys` and `F.coValidReceiverMsg d keys.publicKey msgWord` hold.
* `Cslib.Crypto.PrimeOrderGroupFamily.coReceiverDecOracle`: uniform strict oracle-PPT receiver
  decryption querying the random oracle at `recvKey`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coLazyROHandler`: lazy random-oracle handler over
  `Unit` queries sampling `msgLen` fresh bits on cache misses.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_coSetupProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.of_mem_support_coSetupProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_coReceiverProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.of_mem_support_coReceiverProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_coSenderEncOracle`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_coReceiverDecOracle`: uniform strict
  (oracle-)PPT certificates and support non-degeneracy guarantees.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coOT_complete_stateless`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coOT_complete_lazyRO`: exact shared-ROM completeness
  on messages of length `msgLen`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.closeTo_coReceiverProb_message`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_coReceiverProb_le`:
  unconditional/statistical receiver privacy against every sender message `pkWord` (valid or
  malformed), with statistical distance / advantage at most `2 / 2 ^ n` between `c = false` and
  `c = true` (and exact `0` whenever `pkWord` is invalid).

## Scope

The construction is inspired by [ChouOrlandi2015]; the primary paper PDF was not consulted at
source (bibliographic metadata only), so the definitions and theorems here and in `Security.lean`
are standalone word-level random-oracle results rather than cited-paper locator claims.
`coSenderEncOracle` hashes the Diffie–Hellman key `k_i` alone rather than domain-separated
`(A, B, k_i)`. The companion sender-privacy definition (`COSenderPrivacy` in `Security.lean`)
models single-instance static non-UC sender privacy where the malicious receiver outputs a single
`Bool` without auxiliary input `z` or a post-execution distinguisher seeing `(m₀, m₁)` jointly
with the receiver's output.

## References

* [ChouOrlandi2015] T. Chou and C. Orlandi, *The Simplest Protocol for Oblivious Transfer*,
  LATINCRYPT 2015.
* `CslibFrontier/Crypto/Protocols/BellareMicaliOT.lean`: algebraic identities
  (`coReceiverMsg`, `coSenderKey`, `coEnc`, `coDec`) and exact-uniform receiver privacy
  (`map_coReceiverMsg`).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.BellareMicaliOT
open scoped NNReal ENNReal

namespace PrimeOrderGroupFamily

/-- A Chou–Orlandi sender key pair `(A = encode (a • g), encNat a)`. -/
structure COKeyPair where
  /-- Encoded public group element `A`. -/
  publicKey : List Bool
  /-- Binary-encoded secret scalar `a`. -/
  secretKey : List Bool

/-- Encoding of `COKeyPair`: `publicKey` as `encBits` followed by `secretKey`. -/
enc_structure encCOKeyPair : COKeyPair where
  publicKey : encBits, secretKey : encBits

/-- A Chou–Orlandi receiver state `(B, k • A)` produced in the first round. -/
structure COReceiverState where
  /-- Encoded receiver message `B = c • A + k • g`. -/
  message : List Bool
  /-- Encoded shared Diffie–Hellman element `k • A`. -/
  key : List Bool

/-- Encoding of `COReceiverState`: `message` as `encBits` followed by `key`. -/
enc_structure encCOReceiverState : COReceiverState where
  message : encBits, key : encBits

/-- A pair of Chou–Orlandi ciphertexts `(ct₀, ct₁)`. -/
structure COCiphertextPair where
  /-- Ciphertext encrypting `m₀`. -/
  ct0 : List Bool
  /-- Ciphertext encrypting `m₁`. -/
  ct1 : List Bool

/-- Encoding of `COCiphertextPair`: `ct0` as `encBits` followed by `ct1`. -/
enc_structure encCOCiphertextPair : COCiphertextPair where
  ct0 : encBits, ct1 : encBits

/-- Input record `(1ⁿ, d, c, pkWord)` for `coReceiverProb`. -/
structure COReceiverIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  desc : F.Desc
  /-- Receiver choice bit `c`. -/
  choice : Bool
  /-- Candidate sender public-key word `pkWord`. -/
  publicKey : List Bool

/-- Canonical encoding for `COReceiverIn`. -/
enc_structure encCOReceiverIn (F : PrimeOrderGroupFamily) : COReceiverIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  choice : encBool,
  publicKey : encBits

/-- Input record `(1ⁿ, d, keys, m₀, m₁, msgWord)` for `coSenderEncOracle`. -/
structure COSenderEncIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  desc : F.Desc
  /-- Sender key pair `(A, a)`. -/
  keys : COKeyPair
  /-- First sender message `m₀`. -/
  msg0 : List Bool
  /-- Second sender message `m₁`. -/
  msg1 : List Bool
  /-- Candidate receiver message word `msgWord`. -/
  receiverMsg : List Bool

/-- Canonical encoding for `COSenderEncIn`. -/
enc_structure encCOSenderEncIn (F : PrimeOrderGroupFamily) : COSenderEncIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  keys : encCOKeyPair,
  msg0 : encBits,
  msg1 : encBits,
  receiverMsg : encBits

/-- Input record `(1ⁿ, c, recvKey, ct)` for `coReceiverDecOracle`. -/
structure COReceiverDecIn where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Receiver choice bit `c`. -/
  choice : Bool
  /-- Shared receiver key word `k • A`. -/
  recvKey : List Bool
  /-- Sender ciphertext pair `(ct₀, ct₁)`. -/
  ciphertext : COCiphertextPair

/-- Canonical encoding for `COReceiverDecIn`. -/
enc_structure encCOReceiverDecIn : COReceiverDecIn where
  secParam : encUnary,
  choice : encBool,
  recvKey : encBits,
  ciphertext : encCOCiphertextPair

variable (F : PrimeOrderGroupFamily)

/-- Fair-coin Chou-Orlandi sender setup at security parameter `n` and group parameters `d`,
sampling a nonzero exponent `a ∈ {1, ..., F.order d - 1}` via `F.sampleNonzeroExp n d`. -/
@[expose] noncomputable def coSetupProb (n : ℕ) (d : F.Desc) : ProbComp COKeyPair := do
  let a ← F.sampleNonzeroExp n d
  return ⟨F.smul (d, a, F.encode d (F.generator d)), encNat a⟩

/-- `coSetupProb` is uniformly strict PPT. -/
theorem isPPTOn_coSetupProb :
    IsPPTOn (encProd encUnary F.encDesc) encCOKeyPair (fun p => F.coSetupProb p.1 p.2) := by
  unfold coSetupProb
  realize_ppt

/-- Canonical validity predicate for a Chou-Orlandi sender key pair at group parameters `d`:
`keys.secretKey` is the canonical `encNat` encoding of a nonzero scalar
`a ∈ {1, ..., F.order d - 1}` and `keys.publicKey` matches `a • g`. -/
@[expose] def coValidKeyPair (d : F.Desc) (keys : COKeyPair) : Bool :=
  let a := ofBits keys.secretKey
  (encNat a == keys.secretKey) && decide (0 < a) && decide (a < F.order d) &&
    (keys.publicKey == F.smul (d, a, F.encode d (F.generator d)))

/-- Characterization of `F.coValidKeyPair d keys = true`: canonical `encNat` secret scalar in
`{1, ..., F.order d - 1}` with matching public key `a • g`. -/
theorem coValidKeyPair_eq_true_iff (d : F.Desc) (keys : COKeyPair) :
    F.coValidKeyPair d keys = true ↔
      encNat (ofBits keys.secretKey) = keys.secretKey ∧
        1 ≤ ofBits keys.secretKey ∧ ofBits keys.secretKey < F.order d ∧
        keys.publicKey = F.smul (d, ofBits keys.secretKey, F.encode d (F.generator d)) := by
  simp [coValidKeyPair, Bool.and_eq_true, and_assoc, Nat.succ_le_iff]

/-- Polynomial-time computability of `coValidKeyPair`. -/
@[fun_prop] theorem computableInPolyTime_coValidKeyPair {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {keys : α → COKeyPair}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hk : ComputableInPolyTime keys enc encCOKeyPair) :
    ComputableInPolyTime (fun x => F.coValidKeyPair (d x) (keys x)) enc encBool := by
  unfold coValidKeyPair
  have hsk : ComputableInPolyTime (fun x => (keys x).secretKey) enc encBits := by fun_prop
  have ha : ComputableInPolyTime (fun x => ofBits (keys x).secretKey) enc encNat :=
    ComputableInPolyTime.bitsToNat.comp hsk
  have hcanon : ComputableInPolyTime (fun x => encNat (ofBits (keys x).secretKey)) enc encBits :=
    ha.encoding_comp
  have h0 : ComputableInPolyTime (fun x => decide (0 < ofBits (keys x).secretKey)) enc encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) ha
  have hlt : ComputableInPolyTime (fun x => decide (ofBits (keys x).secretKey < F.order (d x)))
      enc encBool :=
    ComputableInPolyTime.binary_lt' ha (F.computableInPolyTime_order.comp hd)
  realize_ppt

/-- Every key pair in `(ProbComp.eval (F.coSetupProb n d)).support` arises from a nonzero scalar
`1 ≤ a < F.order d`, satisfies `F.coValidKeyPair d keys = true`, and has non-identity public key
`keys.publicKey ≠ F.encode d 0`. -/
theorem of_mem_support_coSetupProb {n : ℕ} {d : F.Desc} {keys : COKeyPair}
    (h : keys ∈ (ProbComp.eval (F.coSetupProb n d)).support) :
    ∃ a : ℕ, 1 ≤ a ∧ a < F.order d ∧
      keys = ⟨F.encode d ((a : ZMod (F.order d)) • F.generator d), encNat a⟩ ∧
      F.coValidKeyPair d keys = true ∧ keys.publicKey ≠ F.encode d 0 := by
  supp_cases h [coSetupProb] with ⟨a, ha, rfl⟩
  obtain ⟨h1, hlt⟩ := F.mem_support_sampleNonzeroExp n d ha
  have haZ : (a : ZMod (F.order d)) ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha
  refine ⟨a, h1, hlt, by simp [F.smul_encode], ?_, ?_⟩
  · rw [F.coValidKeyPair_eq_true_iff]
    simp [encNat_apply, ofBits_bits, h1, hlt]
  · intro heq
    rw [F.smul_encode] at heq
    have h0 := F.encode_injective d heq
    rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h0
    exact haZ (F.smul_generator_injective d h0)

/-- Non-degenerate receiver scalar adjustment for `coReceiverProb` on odd prime-order groups:
keeps `kRaw` whenever `c • pkWord + kRaw • g` is neither `encode d 0` nor `pkWord`, and on the
single colliding scalar redirects both choices to the same fallback element `jStar • g`
(`jStar = if aHat == 1 then 2 else 1`). -/
@[expose] def coReceiverScalar (d : F.Desc) (c : Bool) (pkWord : List Bool) (kRaw : ℕ) : ℕ :=
  let gWord := F.encode d (F.generator d)
  let kRawG := F.smul (d, kRaw, gWord)
  let msgRaw := if c then F.add (d, pkWord, kRawG) else kRawG
  if (msgRaw == F.encode d 0) || (msgRaw == pkWord) then
    let aHat := if c then F.order d - kRaw else kRaw
    let jStar := if aHat == 1 then 2 else 1
    if c then jStar + kRaw else jStar
  else kRaw

/-- Polynomial-time computability of `coReceiverScalar`. -/
@[fun_prop] theorem computableInPolyTime_coReceiverScalar {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {c : α → Bool} {pkWord : α → List Bool} {kRaw : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc : ComputableInPolyTime c enc encBool)
    (hpk : ComputableInPolyTime pkWord enc encBits) (hk : ComputableInPolyTime kRaw enc encNat) :
    ComputableInPolyTime (fun x => F.coReceiverScalar (d x) (c x) (pkWord x) (kRaw x))
      enc encNat := by
  unfold coReceiverScalar
  have hord := F.computableInPolyTime_order.comp hd
  have _ := ComputableInPolyTime.binary_sub' hord hk
  have _ := ComputableInPolyTime.binary_add' (ComputableInPolyTime.const (encIn := enc) 2) hk
  realize_ppt

/-- Algebraic `ZMod q` scalar produced by `coReceiverScalar` on `pk = a • g` (`a ≠ 0`) and raw
nonzero exponent `k`. -/
@[expose] def coSafeExp {q : ℕ} (a : ZMod q) (c : Bool) (k : ZMod q) : ZMod q :=
  let j : ZMod q := if a = 1 then 2 else 1
  if c then (if k = -a then j - a else k) else (if k = a then j else k)

/-- Word-level Chou–Orlandi receiver decryption querying a `Unit`-indexed random oracle. -/
@[expose] noncomputable def coReceiverDecOracle (msgLen : ℕ) (c : Bool) (recvKey : List Bool)
    (ct : COCiphertextPair) : FunctionOracleComp Unit (List Bool) := do
  let pad ← List.take msgLen <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), recvKey)
  return Cslib.BitString.listXor msgLen [pad, if c then ct.ct1 else ct.ct0]

/-- `coReceiverDecOracle` is uniformly strict oracle PPT whenever `msgLen` is computable in unary
polynomial time. -/
theorem isOraclePPTOn_coReceiverDecOracle {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsOraclePPTOn encCOReceiverDecIn encBits
      (fun inp => coReceiverDecOracle (msgLen inp.secParam) inp.choice inp.recvKey
        inp.ciphertext) := by
  unfold coReceiverDecOracle
  realize_ppt

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

open PrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Canonical validity predicate for a Chou-Orlandi receiver message `msgWord` relative to group
parameters `d` and sender public key `pkWord`: canonical prime-order subgroup membership plus
non-identity (`msgWord ≠ encode d 0`) and non-public-key (`msgWord ≠ pkWord`) guards. -/
@[expose] def coValidReceiverMsg (d : F.Desc) (pkWord msgWord : List Bool) : Bool :=
  F.isElem (d, msgWord) && (msgWord != F.encode d 0) && (msgWord != pkWord)

/-- Characterization of `F.coValidReceiverMsg d pkWord msgWord = true`. -/
theorem coValidReceiverMsg_eq_true_iff (d : F.Desc) (pkWord msgWord : List Bool) :
    F.coValidReceiverMsg d pkWord msgWord = true ↔
      F.isElem (d, msgWord) = true ∧ msgWord ≠ F.encode d 0 ∧ msgWord ≠ pkWord := by
  simp [coValidReceiverMsg, Bool.and_eq_true, and_assoc]

/-- Polynomial-time computability of `coValidReceiverMsg`. -/
@[fun_prop] theorem computableInPolyTime_coValidReceiverMsg {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pkWord msgWord : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime pkWord enc encBits)
    (hmsg : ComputableInPolyTime msgWord enc encBits) :
    ComputableInPolyTime (fun x => F.coValidReceiverMsg (d x) (pkWord x) (msgWord x))
      enc encBool := by
  unfold coValidReceiverMsg
  realize_ppt

/-- Fair-coin Chou-Orlandi receiver first message at security parameter `n`, group parameters `d`,
choice bit `c`, and candidate sender public key `pkWord`. Rejects malformed or identity `pkWord`
and order-2 groups (`none`), samples a nonzero scalar via `F.sampleNonzeroExp n d`, and redirects
the single colliding scalar via `F.coReceiverScalar` so every emitted message avoids `0` and
`pkWord` and every emitted receiver key is non-identity. -/
@[expose] noncomputable def coReceiverProb (n : ℕ) (d : F.Desc) (c : Bool) (pkWord : List Bool) :
    ProbComp (Option COReceiverState) :=
  if F.isElem (d, pkWord) && (pkWord != F.encode d 0) && decide (2 < F.order d) then do
    let kRaw ← F.sampleNonzeroExp n d
    let k := F.coReceiverScalar d c pkWord kRaw
    let kG := F.smul (d, k, F.encode d (F.generator d))
    let msg := if c then F.add (d, pkWord, kG) else kG
    return some ⟨msg, F.smul (d, k, pkWord)⟩
  else return none

/-- `coReceiverProb` is uniformly strict PPT. -/
theorem isPPTOn_coReceiverProb :
    IsPPTOn (encCOReceiverIn F.toPrimeOrderGroupFamily)
      (encSilentOption encCOReceiverState)
      (fun inp => F.coReceiverProb inp.secParam inp.desc inp.choice inp.publicKey) := by
  unfold coReceiverProb
  have hd : ComputableInPolyTime (fun inp : COReceiverIn F.toPrimeOrderGroupFamily => inp.desc)
      (encCOReceiverIn F.toPrimeOrderGroupFamily) F.encDesc := by fun_prop
  have _ : ComputableInPolyTime
      (fun inp : COReceiverIn F.toPrimeOrderGroupFamily => decide (2 < F.order inp.desc))
      (encCOReceiverIn F.toPrimeOrderGroupFamily) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 2)
      (F.computableInPolyTime_order.comp hd)
  realize_ppt

/-- Word-level Chou-Orlandi sender encryption querying a `Unit`-indexed random oracle. Rejects
invalid sender key pairs (`!coValidKeyPair d keys`) and invalid, identity, or public-key receiver
messages (`!coValidReceiverMsg d keys.publicKey msgWord`) without querying the random oracle. -/
@[expose] noncomputable def coSenderEncOracle (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 msgWord : List Bool) : FunctionOracleComp Unit (Option COCiphertextPair) :=
  if F.toPrimeOrderGroupFamily.coValidKeyPair d keys &&
      F.coValidReceiverMsg d keys.publicKey msgWord then do
    let a := ofBits keys.secretKey
    let k0 := F.smul (d, a, msgWord)
    let k1 := F.smul (d, a, F.wordSub d msgWord keys.publicKey)
    let pad0 ← List.take msgLen <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), k0)
    let pad1 ← List.take msgLen <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), k1)
    return some
      ⟨Cslib.BitString.listXor msgLen [pad0, m0], Cslib.BitString.listXor msgLen [pad1, m1]⟩
  else return none

/-- `coSenderEncOracle` is uniformly strict oracle PPT whenever `msgLen` is computable in unary
polynomial time. -/
theorem isOraclePPTOn_coSenderEncOracle {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsOraclePPTOn (encCOSenderEncIn F.toPrimeOrderGroupFamily)
      (encSilentOption encCOCiphertextPair)
      (fun inp => F.coSenderEncOracle (msgLen inp.secParam) inp.desc inp.keys inp.msg0 inp.msg1
        inp.receiverMsg) := by
  unfold coSenderEncOracle
  realize_ppt

/-! ### Correspondence with `Protocols.BellareMicaliOT` -/

private theorem zmod_jStar_ne {q : ℕ} (hq2 : 2 < q) (a : ZMod q) :
    let j : ZMod q := if a = 1 then 2 else 1
    j ≠ 0 ∧ j ≠ a := by
  have : NeZero q := ⟨by omega⟩
  have h10 : (1 : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num,
      ZMod.val_natCast_of_lt hq2, ZMod.val_zero] at hv
    omega
  by_cases ha : a = 1
  · subst ha
    refine ⟨by simp [h20], ?_⟩
    simp only [↓reduceIte]
    intro h
    exact h10 (by linear_combination h)
  · simp [ha, h10, Ne.symm ha]

private theorem coReceiverScalar_cast_eq (d : F.Desc) (c : Bool) {a : ZMod (F.order d)}
    (hq2 : 2 < F.order d) {k : ℕ} (hk1 : 1 ≤ k) (hklt : k < F.order d) :
    (F.coReceiverScalar d c (F.encode d (a • F.generator d)) k : ZMod (F.order d)) =
      coSafeExp a c (k : ZMod (F.order d)) := by
  have hkZ : (k : ZMod (F.order d)) ≠ 0 := fun h0 => by
    have hdvd : F.order d ∣ k := (ZMod.natCast_eq_zero_iff k (F.order d)).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have : Fact (1 < F.order d) := ⟨by omega⟩
  have heq_pk (z y : ZMod (F.order d)) :
      (F.encode d (z • F.generator d) == F.encode d (y • F.generator d)) = decide (z = y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, (F.encode_injective d).eq_iff,
      (F.smul_generator_injective d).eq_iff]
  have heq_zero (z : ZMod (F.order d)) :
      (F.encode d (z • F.generator d) == F.encode d 0) = decide (z = 0) := by
    simpa only [zero_smul] using heq_pk z 0
  have hval1 (m : ℕ) (hm : a.val = m) : (m == 1) = decide (a = 1) := by
    rw [← hm, ← ZMod.val_one (F.order d), Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
      (ZMod.val_injective (F.order d)).eq_iff]
  cases c
  · simp only [coReceiverScalar, coSafeExp, Bool.false_eq_true, ↓reduceIte, F.smul_encode,
      heq_zero, heq_pk, decide_eq_false hkZ, Bool.false_or]
    by_cases hka : (k : ZMod (F.order d)) = a
    · have h1iff := hval1 k (by rw [← hka, ZMod.val_natCast_of_lt hklt])
      simp only [hka, decide_true, ↓reduceIte, h1iff]
      by_cases h1 : a = 1 <;> simp [h1]
    · simp [hka]
  · have hadd : F.add (d, F.encode d (a • F.generator d),
        F.smul (d, k, F.encode d (F.generator d))) =
        F.encode d ((a + (k : ZMod (F.order d))) • F.generator d) := by
      rw [F.smul_encode, F.add_encode, add_smul]
    have hne_a : a + (k : ZMod (F.order d)) ≠ a := fun h => hkZ (by linear_combination h)
    simp only [coReceiverScalar, coSafeExp, ↓reduceIte, hadd, heq_zero, heq_pk,
      decide_eq_false hne_a, Bool.or_false]
    by_cases hka : (k : ZMod (F.order d)) = -a
    · have hsubCast : ((F.order d - k : ℕ) : ZMod (F.order d)) = a := by
        rw [Nat.cast_sub hklt.le, ZMod.natCast_self, zero_sub, hka, neg_neg]
      have h1iff := hval1 (F.order d - k) (by rw [← hsubCast, ZMod.val_natCast_of_lt (by omega)])
      simp only [↓reduceIte, hka, h1iff, add_neg_cancel, decide_true]
      by_cases h1 : a = 1 <;> simp [h1, hka, sub_eq_add_neg]
    · have hsumne : a + (k : ZMod (F.order d)) ≠ 0 := fun h => hka (eq_neg_of_add_eq_zero_right h)
      simp [hsumne, hka]

private theorem coSafeExp_spec {q : ℕ} (hq2 : 2 < q) {a k : ZMod q} (hk : k ≠ 0) (c : Bool) :
    let k' := coSafeExp a c k
    let msgScalar := (if c then a else 0) + k'
    k' ≠ 0 ∧ msgScalar ≠ 0 ∧ msgScalar ≠ a := by
  obtain ⟨hj0, hja⟩ := zmod_jStar_ne hq2 a
  cases c
  · simp only [coSafeExp, Bool.false_eq_true, ↓reduceIte, zero_add]
    by_cases hka : k = a
    · simp [hka, hj0, hja]
    · simp [hka, hk]
  · simp only [coSafeExp, ↓reduceIte]
    by_cases hka : k = -a
    · have hsub : (if a = 1 then (2 : ZMod q) else 1) - a ≠ 0 := sub_ne_zero.mpr hja
      simp [hka, hsub, add_sub_cancel, hj0, hja]
    · have hsum : a + k ≠ 0 := fun h => hka (eq_neg_of_add_eq_zero_right h)
      have hnea : a + k ≠ a := fun h => hk (by linear_combination h)
      simp [hka, hk, hsum, hnea]

/-- For an honest nonzero public key `pk = encode (a • g)` on an odd prime-order group
(`2 < F.order d`), `coReceiverProb` maps `F.sampleNonzeroExp n d` through `coSafeExp` into
`coReceiverMsg` and `coSafeExp • pk`. -/
theorem coReceiverProb_eq_map_sampleNonzeroExp (n : ℕ) (d : F.Desc) (c : Bool)
    (a : ZMod (F.order d)) (ha : a ≠ 0) (hq2 : 2 < F.order d) :
    ProbComp.eval (F.coReceiverProb n d c (F.encode d (a • F.generator d))) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).map fun k : ℕ =>
        let A := a • F.generator d
        let k' := coSafeExp a c (k : ZMod (F.order d))
        let msg := coReceiverMsg (F.generator d) A (if c then 1 else 0) k'
        some ⟨F.encode d msg, F.encode d (k' • A)⟩ := by
  have hne0 : F.encode d (a • F.generator d) ≠ F.encode d 0 := fun h => by
    have h0 := F.encode_injective d h
    rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h0
    exact ha (F.smul_generator_injective d h0)
  have hcond : (F.isElem (d, F.encode d (a • F.generator d)) &&
      (F.encode d (a • F.generator d) != F.encode d 0) && decide (2 < F.order d)) = true := by
    simp [F.isElem_encode, hne0, hq2]
  simp only [coReceiverProb, hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  obtain ⟨hk1, hklt⟩ := F.mem_support_sampleNonzeroExp n d hk
  have hcast := F.coReceiverScalar_cast_eq d c (a := a) hq2 hk1 hklt
  cases c <;> simp [coReceiverMsg, F.smul_encode, F.add_encode, hcast]

/-- Every `some st` output in the support of `F.coReceiverProb n d c pkWord` has a valid
non-identity, non-public-key message (`F.coValidReceiverMsg d pkWord st.message = true`) and a
non-identity shared receiver key (`F.isElem (d, st.key) = true ∧ st.key ≠ F.encode d 0`). -/
theorem of_mem_support_coReceiverProb {n : ℕ} {d : F.Desc} {c : Bool} {pkWord : List Bool}
    {st : COReceiverState}
    (h : some st ∈ (ProbComp.eval (F.coReceiverProb n d c pkWord)).support) :
    F.isElem (d, pkWord) = true ∧ pkWord ≠ F.encode d 0 ∧ 2 < F.order d ∧
      F.coValidReceiverMsg d pkWord st.message = true ∧
      F.isElem (d, st.key) = true ∧ st.key ≠ F.encode d 0 := by
  by_cases hcond : F.isElem (d, pkWord) && (pkWord != F.encode d 0) && decide (2 < F.order d)
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
    obtain ⟨⟨his, hne0⟩, hq2⟩ := hcond
    obtain ⟨A, _, rfl⟩ := F.exists_decode_eq_some_of_isElem his
    obtain ⟨a, rfl⟩ := F.smul_generator_surjective d A
    have ha : a ≠ 0 := fun ha0 => hne0 (by simp [ha0])
    rw [F.coReceiverProb_eq_map_sampleNonzeroExp n d c a ha hq2, PMF.mem_support_map_iff] at h
    rcases h with ⟨k, hk, hst⟩
    cases hst
    have hkZ := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hk
    obtain ⟨hk'0, hmsg0, hmsga⟩ := coSafeExp_spec hq2 hkZ c
    have hmsgEq : coReceiverMsg (F.generator d) (a • F.generator d) (if c then 1 else 0)
        (coSafeExp a c (k : ZMod (F.order d))) =
        ((if c then a else 0) + coSafeExp a c (k : ZMod (F.order d))) • F.generator d := by
      cases c <;> simp [coReceiverMsg, add_smul]
    have hkeyEq : coSafeExp a c (k : ZMod (F.order d)) • (a • F.generator d) =
        (coSafeExp a c (k : ZMod (F.order d)) * a) • F.generator d := by rw [mul_smul]
    refine ⟨his, hne0, hq2, ?_, F.isElem_encode d _, ?_⟩
    · rw [F.coValidReceiverMsg_eq_true_iff, hmsgEq]
      refine ⟨F.isElem_encode d _, fun heq => ?_, fun heq => ?_⟩
      · have h0 := F.encode_injective d heq
        rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h0
        exact hmsg0 (F.smul_generator_injective d h0)
      · exact hmsga (F.smul_generator_injective d (F.encode_injective d heq))
    · rw [hkeyEq]
      intro heq
      have h0 := F.encode_injective d heq
      rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h0
      exact mul_ne_zero hk'0 ha (F.smul_generator_injective d h0)
  · simp only [coReceiverProb, Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at h

/-- For an arbitrary encoded group element `B` and sender key pair `(encode (a • g), encNat a)`,
the two keys queried by `coSenderEncOracle` are `F.encode d (coSenderKey a A B 0)` and
`F.encode d (coSenderKey a A B 1)`. -/
theorem coSenderEncOracle_keys (d : F.Desc) (a : ℕ) (B : F.Carrier d) :
    let A := (a : ZMod (F.order d)) • F.generator d
    F.smul (d, ofBits (encNat a), F.encode d B) =
        F.encode d (coSenderKey (a : ZMod (F.order d)) A B 0) ∧
      F.smul (d, ofBits (encNat a),
          F.wordSub d (F.encode d B) (F.encode d A)) =
        F.encode d (coSenderKey (a : ZMod (F.order d)) A B 1) := by
  simp [coSenderKey, F.wordSub_encode, F.smul_encode, ofBits_bits]

/-! ### Completeness and statistical receiver privacy -/

/-- Lazy random-oracle handler over `Unit` queries, caching answers in
`List (List Bool × List Bool)` and sampling `msgLen` fresh fair bits on every cache miss. -/
@[expose] noncomputable def coLazyROHandler (msgLen : ℕ) (req : Unit × List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) :=
  match cache.find? (fun entry => entry.1 == req.2) with
  | some entry => pure (entry.2, cache)
  | none => do
    let ans ← Cslib.BitString.sampleList msgLen
    pure (ans, (req.2, ans) :: cache)

private theorem eval_freeM_pure {α : Type} (a : α) :
    ProbComp.eval (PFunctor.FreeM.pure a) = PMF.pure a :=
  ProbComp.eval_pure a

private theorem coOT_complete_with {σ : Type} (msgLen n : ℕ) (d : F.Desc) (hq2 : 2 < F.order d)
    (c : Bool) (m0 m1 : List Bool) (H : Unit × List Bool → σ → ProbComp (List Bool × σ)) (init : σ)
    (hH : ∀ k0 k1 : List Bool,
      ((ProbComp.eval (H ((), k0) init)).bind fun r0 =>
        (ProbComp.eval (H ((), k1) r0.2)).bind fun r1 =>
          (ProbComp.eval (H ((), if c then k1 else k0) r1.2)).bind fun pad =>
            PMF.pure (some (Cslib.BitString.listXor msgLen [List.take msgLen pad.1,
              if c then Cslib.BitString.listXor msgLen [List.take msgLen r1.1, m1]
              else Cslib.BitString.listXor msgLen [List.take msgLen r0.1, m0]]))) =
        PMF.pure (some (if c then m1 else m0))) :
    ProbComp.eval (do
      let keys ← F.coSetupProb n d
      let recvOpt ← F.coReceiverProb n d c keys.publicKey
      match recvOpt with
      | none => return none
      | some recv =>
        let (ctOpt, s₁) ← (ProbOracleComp.runState
          (F.coSenderEncOracle msgLen d keys m0 m1 recv.message) H).run init
        match ctOpt with
        | none => return none
        | some ct =>
          let (out, _) ← (ProbOracleComp.runState
            (coReceiverDecOracle msgLen c recv.key ct) H).run s₁
          return some out) =
      PMF.pure (some (if c then m1 else m0)) := by
  simp only [ProbComp.eval_bind]
  rw [← PMF.bind_const (ProbComp.eval (F.coSetupProb n d)) (PMF.pure (some (if c then m1 else m0)))]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  obtain ⟨a, h1, hlt, rfl, hvalidKeys, hpkNe0⟩ := F.of_mem_support_coSetupProb hkeys
  have haZ : (a : ZMod (F.order d)) ≠ 0 := fun h0 => by
    have hdvd : F.order d ∣ a := (ZMod.natCast_eq_zero_iff a (F.order d)).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  set A := (a : ZMod (F.order d)) • F.generator d
  rw [← PMF.bind_const (ProbComp.eval (F.coReceiverProb n d c (F.encode d A)))
    (PMF.pure (some (if c then m1 else m0)))]
  refine PMF.bind_congr_on_support _ _ _ fun recvOpt hrecv => ?_
  have hrecv' := hrecv
  rw [F.coReceiverProb_eq_map_sampleNonzeroExp n d c (a : ZMod (F.order d)) haZ hq2,
    PMF.mem_support_map_iff] at hrecv'
  rcases hrecv' with ⟨k, _, rfl⟩
  have hvalidMsg : F.coValidReceiverMsg d (F.encode d A) _ = true :=
    (F.of_mem_support_coReceiverProb hrecv).2.2.2.1
  set k' := coSafeExp (a : ZMod (F.order d)) c (k : ZMod (F.order d))
  set msg := coReceiverMsg (F.generator d) A (if c then 1 else 0) k'
  have hvalidK : F.toPrimeOrderGroupFamily.coValidKeyPair d ⟨F.encode d A, encNat a⟩ = true :=
    hvalidKeys
  have hvalidM : F.coValidReceiverMsg d (F.encode d A) (F.encode d msg) = true := hvalidMsg
  dsimp only
  rw [coSenderEncOracle, hvalidK, hvalidM]
  simp only [Bool.and_self, ↓reduceIte, coReceiverDecOracle, ProbOracleComp.runState,
    ProbOracleComp.query, OracleComp.sumHandler, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
    encNat_apply, ofBits_bits, F.wordSub_encode]
  dsimp only [StateT.run, Bind.bind, StateT.bind, Functor.map, StateT.map, Pure.pure, StateT.pure]
  set k0 := F.smul (d, a, F.encode d msg)
  set k1 := F.smul (d, a, F.encode d (msg - A))
  have hagree : F.encode d (k' • A) = if c then k1 else k0 := by
    have heq := coSenderKey_coReceiverMsg (F.generator d) (a : ZMod (F.order d))
      (if c then (1 : ZMod (F.order d)) else 0) k' (if c then (1 : ZMod (F.order d)) else 0)
    rw [sub_self, zero_smul, add_zero] at heq
    cases c <;>
      simp only [Bool.false_eq_true, ↓reduceIte, k0, k1, coSenderKey, F.smul_encode, msg, A,
        zero_smul, sub_zero, one_smul] at heq ⊢ <;>
      exact congrArg (F.encode d) heq.symm
  rw [hagree]
  simp only [ProbComp.eval_freeMBind, eval_freeM_pure, PMF.bind_bind, PMF.pure_bind]
  cases c <;> exact hH k0 k1

/-- Running `coReceiverDecOracle` on the ciphertext returned by `coSenderEncOracle` against any
stateless random oracle `H` recovers `if c then m₁ else m₀` with probability `1` on every odd
prime-order group (`2 < F.order d`). -/
theorem coOT_complete_stateless (msgLen n : ℕ) (d : F.Desc) (hq2 : 2 < F.order d) (c : Bool)
    (H : List Bool → List Bool) {m0 m1 : List Bool}
    (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen) :
    ProbComp.eval (do
      let keys ← F.coSetupProb n d
      let recvOpt ← F.coReceiverProb n d c keys.publicKey
      match recvOpt with
      | none => return none
      | some recv =>
        let (ctOpt, _) ← (ProbOracleComp.runState
          (F.coSenderEncOracle msgLen d keys m0 m1 recv.message)
          (fun req s => pure (H req.2, s))).run ()
        match ctOpt with
        | none => return none
        | some ct =>
          let (out, _) ← (ProbOracleComp.runState
            (coReceiverDecOracle msgLen c recv.key ct)
            (fun req s => pure (H req.2, s))).run ()
          return some out) =
      PMF.pure (some (if c then m1 else m0)) := by
  refine F.coOT_complete_with msgLen n d hq2 c m0 m1 (fun req s => pure (H req.2, s)) ()
    fun k0 k1 => ?_
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  cases c
  · simp [Cslib.BitString.listXor_pair_self_left_of_length _ hm0]
  · simp [Cslib.BitString.listXor_pair_self_left_of_length _ hm1]

/-- Exact shared lazy-RO completeness: running setup, receiver, sender encryption, and receiver
decryption sequentially against one shared lazy random oracle (`coLazyROHandler msgLen`) from an
empty cache recovers `if c then m₁ else m₀` with probability `1` on every odd prime-order group
(`2 < F.order d`). -/
theorem coOT_complete_lazyRO (msgLen n : ℕ) (d : F.Desc) (hq2 : 2 < F.order d) (c : Bool)
    {m0 m1 : List Bool} (hm0 : m0.length = msgLen) (hm1 : m1.length = msgLen) :
    ProbComp.eval (do
      let keys ← F.coSetupProb n d
      let recvOpt ← F.coReceiverProb n d c keys.publicKey
      match recvOpt with
      | none => return none
      | some recv =>
        let (ctOpt, cache) ← (ProbOracleComp.runState
          (F.coSenderEncOracle msgLen d keys m0 m1 recv.message)
          (coLazyROHandler msgLen)).run []
        match ctOpt with
        | none => return none
        | some ct =>
          let (out, _) ← (ProbOracleComp.runState
            (coReceiverDecOracle msgLen c recv.key ct)
            (coLazyROHandler msgLen)).run cache
          return some out) =
      PMF.pure (some (if c then m1 else m0)) := by
  refine F.coOT_complete_with msgLen n d hq2 c m0 m1 (coLazyROHandler msgLen) [] fun k0 k1 => ?_
  simp only [coLazyROHandler, List.find?_nil]
  dsimp only [Bind.bind, Pure.pure]
  simp only [ProbComp.eval_freeMBind, eval_freeM_pure, PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (ProbComp.eval (Cslib.BitString.sampleList msgLen))
    (PMF.pure (some (if c then m1 else m0)))]
  refine congrArg ((ProbComp.eval (Cslib.BitString.sampleList msgLen)).bind ·) (funext fun p0 => ?_)
  by_cases h01 : k0 = k1
  · cases c <;> simp [h01, Cslib.BitString.ofFn_ofList, hm0, hm1]
  · have hne : (k0 == k1) = false := beq_false_of_ne h01
    have hne' : (k1 == k0) = false := beq_false_of_ne (Ne.symm h01)
    simp only [List.find?_cons, List.find?_nil, hne]
    simp only [ProbComp.eval_freeMBind, eval_freeM_pure, PMF.bind_bind, PMF.pure_bind]
    rw [← PMF.bind_const (ProbComp.eval (Cslib.BitString.sampleList msgLen))
      (PMF.pure (some (if c then m1 else m0)))]
    refine congrArg ((ProbComp.eval (Cslib.BitString.sampleList msgLen)).bind ·)
      (funext fun p1 => ?_)
    cases c <;> simp [hne', Cslib.BitString.ofFn_ofList, hm0, hm1]

private theorem coUnits_add_ne_zero {q : ℕ} [Fact q.Prime] {a v : (ZMod q)ˣ} (h : v ≠ -a) :
    (v : ZMod q) + a ≠ 0 := fun heq =>
  h (Units.ext (by
    have hv : (v : ZMod q) = -(a : ZMod q) := eq_neg_of_add_eq_zero_left heq
    simpa using hv))

private noncomputable def coUnitsShiftFun {q : ℕ} [Fact q.Prime] (a u : (ZMod q)ˣ) : (ZMod q)ˣ :=
  if h : u = a then -a
  else Units.mk0 ((u : ZMod q) - a) (sub_ne_zero.mpr fun heq => h (Units.ext heq))

private noncomputable def coUnitsShiftInv {q : ℕ} [Fact q.Prime] (a v : (ZMod q)ˣ) : (ZMod q)ˣ :=
  if h : v = -a then a else Units.mk0 ((v : ZMod q) + a) (coUnits_add_ne_zero h)

private theorem coUnitsShift_left_inv {q : ℕ} [Fact q.Prime] (a u : (ZMod q)ˣ) :
    coUnitsShiftInv a (coUnitsShiftFun a u) = u := by
  unfold coUnitsShiftFun coUnitsShiftInv
  by_cases h : u = a
  · simp [h]
  · have hne : Units.mk0 ((u : ZMod q) - a) (sub_ne_zero.mpr fun heq => h (Units.ext heq)) ≠ -a :=
      fun heq => u.ne_zero (by
        have hv : (u : ZMod q) - a = -(a : ZMod q) := by simpa using congrArg Units.val heq
        linear_combination hv)
    simp only [h, ↓reduceDIte, hne]
    exact Units.ext (by simp)

private theorem coUnitsShift_right_inv {q : ℕ} [Fact q.Prime] (a v : (ZMod q)ˣ) :
    coUnitsShiftFun a (coUnitsShiftInv a v) = v := by
  unfold coUnitsShiftFun coUnitsShiftInv
  by_cases h : v = -a
  · simp [h]
  · have hne : Units.mk0 ((v : ZMod q) + a) (coUnits_add_ne_zero h) ≠ a := fun heq =>
      v.ne_zero (by
        have hv : (v : ZMod q) + a = a := by simpa using congrArg Units.val heq
        linear_combination hv)
    simp only [h, ↓reduceDIte, hne]
    exact Units.ext (by simp)

private noncomputable def coUnitsShiftEquiv {q : ℕ} [Fact q.Prime] (a : (ZMod q)ˣ) :
    (ZMod q)ˣ ≃ (ZMod q)ˣ where
  toFun := coUnitsShiftFun a
  invFun := coUnitsShiftInv a
  left_inv := coUnitsShift_left_inv a
  right_inv := coUnitsShift_right_inv a

/-- **Statistical receiver privacy** against arbitrary (possibly malformed or identity) sender
messages `pkWord`: for every `n`, `d`, and `pkWord`, the distributions of
`Option.map COReceiverState.message` under `c = false` and `c = true` are within statistical
distance `2 / 2 ^ n` (and identical when `pkWord` is invalid, equals `encode d 0`, or
`F.order d = 2`). -/
theorem closeTo_coReceiverProb_message (n : ℕ) (d : F.Desc) (pkWord : List Bool) :
    CloseTo
      ((ProbComp.eval (F.coReceiverProb n d false pkWord)).map
        (Option.map COReceiverState.message))
      ((ProbComp.eval (F.coReceiverProb n d true pkWord)).map
        (Option.map COReceiverState.message))
      (2 / 2 ^ n : ℝ≥0∞) := by
  by_cases hcond : F.isElem (d, pkWord) && (pkWord != F.encode d 0) && decide (2 < F.order d)
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
    obtain ⟨⟨his, hne0⟩, hq2⟩ := hcond
    obtain ⟨A, _, rfl⟩ := F.exists_decode_eq_some_of_isElem his
    obtain ⟨a, rfl⟩ := F.smul_generator_surjective d A
    have ha : a ≠ 0 := fun ha0 => hne0 (by simp [ha0])
    let f (c : Bool) (k : ZMod (F.order d)) : Option (List Bool) :=
      some (F.encode d (coReceiverMsg (F.generator d) (a • F.generator d) (if c then 1 else 0)
        (coSafeExp a c k)))
    have hbranch (c : Bool) :
        CloseTo
          ((ProbComp.eval (F.coReceiverProb n d c (F.encode d (a • F.generator d)))).map
            (Option.map COReceiverState.message))
          ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
            fun u : (ZMod (F.order d))ˣ => f c (u : ZMod (F.order d)))
          (1 / 2 ^ n : ℝ≥0∞) := by
      have hmap :
          (ProbComp.eval (F.coReceiverProb n d c (F.encode d (a • F.generator d)))).map
              (Option.map COReceiverState.message) =
            ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
              (f c) := by
        rw [F.coReceiverProb_eq_map_sampleNonzeroExp n d c a ha hq2, PMF.map_comp, PMF.map_comp]
        rfl
      rw [hmap, show ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
          fun u : (ZMod (F.order d))ˣ => f c (u : ZMod (F.order d))) =
          ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val).map (f c) by
        rw [PMF.map_comp]
        rfl]
      simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat] using (F.closeTo_sampleNonzeroExp_units n d).map (f c)
    have hEq :
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
            (fun u : (ZMod (F.order d))ˣ => f false (u : ZMod (F.order d))) =
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
            (fun u : (ZMod (F.order d))ˣ => f true (u : ZMod (F.order d))) := by
      relabel_uniform (coUnitsShiftEquiv (Units.mk0 a ha)) with u
      dsimp only [f, coSafeExp, coReceiverMsg, coUnitsShiftEquiv]
      by_cases hu : u = Units.mk0 a ha
      · subst hu
        simp [coUnitsShiftFun, sub_eq_add_neg, add_smul]
      · have hua : (u : ZMod (F.order d)) ≠ a := fun h => hu (Units.ext h)
        have hne : (u : ZMod (F.order d)) - a ≠ -a := fun h => u.ne_zero (by linear_combination h)
        simp [coUnitsShiftFun, hu, hua, hne, ← add_smul]
    have htrans := (hbranch false).trans (hEq ▸ (hbranch true).symm)
    simpa only [← ENNReal.add_div, one_add_one_eq_two] using htrans
  · have hcf : (F.isElem (d, pkWord) && (pkWord != F.encode d 0) && decide (2 < F.order d)) =
        false := Bool.eq_false_iff.mpr hcond
    simp only [coReceiverProb, hcf, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le

/-- Any distinguisher `D : Option (List Bool) → ProbComp Bool` has distinguishing advantage at most
`2 / 2 ^ n` between the receiver's first messages for `c = false` and `c = true`, for any `n`, `d`,
and arbitrary (valid or malformed) `pkWord`. -/
theorem advantage_coReceiverProb_le (n : ℕ) (d : F.Desc) (pkWord : List Bool)
    (D : Option (List Bool) → ProbComp Bool) :
    (Game.advantage
      (ProbComp.eval (do
        let r ← F.coReceiverProb n d false pkWord
        D (r.map COReceiverState.message)))
      (ProbComp.eval (do
        let r ← F.coReceiverProb n d true pkWord
        D (r.map COReceiverState.message))) : ℝ) ≤ 2 / 2 ^ n := by
  have hbind (c : Bool) :
      ProbComp.eval (do
        let r ← F.coReceiverProb n d c pkWord
        D (r.map COReceiverState.message)) =
        ((ProbComp.eval (F.coReceiverProb n d c pkWord)).map
          (Option.map COReceiverState.message)).bind (fun x => ProbComp.eval (D x)) := by
    simp [PMF.bind_map, Function.comp_def]
  rw [hbind false, hbind true]
  have hc := Game.coe_advantage_bind_le_of_closeTo (F.closeTo_coReceiverProb_message n d pkWord)
    (fun x => ProbComp.eval (D x))
  have hnn : Game.advantage
      ((ProbComp.eval (F.coReceiverProb n d false pkWord)).map
        (Option.map COReceiverState.message) |>.bind fun x => ProbComp.eval (D x))
      ((ProbComp.eval (F.coReceiverProb n d true pkWord)).map
        (Option.map COReceiverState.message) |>.bind fun x => ProbComp.eval (D x)) ≤
      (2 / 2 ^ n : ℝ≥0) := by
    rw [← ENNReal.coe_le_coe]
    simpa [ENNReal.coe_div] using hc
  exact_mod_cast hnn

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
