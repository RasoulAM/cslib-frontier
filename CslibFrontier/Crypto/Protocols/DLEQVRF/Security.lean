/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified DDH Pseudorandomness for Word-Level DLEQ-VRF (Single-Challenge Non-Adaptive ROM)

This module formalizes a word-level Chaum-Pedersen DLEQ-VRF over prime-order group families with
a lazy word random oracle `dleqWordRO`, together with uniform strict (oracle-)PPT certificates for
its algorithms (`dleqVRFKeyGen`, `dleqVRFEval`, `dleqVRFVerify`, `dleqVRFSimProof`) and an
explicit certified DDH reduction `dleqVRFToDDH` (`isPPT_dleqVRFToDDH`).

Key generation (`dleqVRFKeyGen`) draws nonzero secret keys in `{1, ..., q - 1}` via
`PrimeOrderGroupFamily.sampleNonzeroExp`; evaluation (`dleqVRFEval`) rejects zero secret keys and
identity inputs, draws nonzero commitment nonces via `sampleNonzeroExp`, and derives nonzero
Fiat-Shamir scalar challenges via `dleqChallenge` (`ofBits cWord % (q - 1) + 1`); verification
(`dleqVRFVerify`) is parameterized over `DecodablePrimeOrderGroupFamily`, enforces canonical
non-identity group-element membership (`F.isElem` and `!= F.encode d 0`) on `pk`, `input`,
`output`, `proof.commitBase`, and `proof.commitInput`, and verifies the Chaum-Pedersen equations
in reconstructed-commitment form.

**Scope (original formalization over `PrimeOrderGroupFamily` / `DecodablePrimeOrderGroupFamily`,
not full adaptive VRF pseudorandomness).** `dleqVRFRealWordGame` and `dleqVRFRandomWordGame` model
**single-challenge, random-input, non-adaptive programmable-ROM pseudorandomness**:

* There is no VRF evaluation oracle on other inputs: the adversary receives only the single
  challenge `(d, pk, u, γ, proof)` where `u = b • g` is a random non-identity group element drawn
  via `F.sampleNonzeroExp n d`.
* There are no pre-challenge random-oracle queries: the distinguisher `A : OracleDistinguisher`
  executes after the honest proof (`dleqVRFRealWordGame`) or simulated proof
  (`dleqVRFRandomWordGame`) has populated the initially empty lazy random-oracle cache.
* Input-to-group hashing (`x ↦ H(x) ∈ G`) is not modeled; the challenge input is already the
  encoded group element `F.encode d u`.
* Soundness against wrong-output forgeries requires `chalLen n` large (see the fixed-group ROM
  soundness bounds in `CslibFrontier.Crypto.Protocols.DLEQVRF`); single-challenge non-adaptive
  pseudorandomness holds for every unary-polytime `chalLen` because the real proof is generated
  against an initially empty oracle cache, so programming never collides with an earlier query.

## Main definitions

* `Cslib.Crypto.Protocols.DLEQVRF.DLEQVRFKeyPair`,
  `Cslib.Crypto.Protocols.DLEQVRF.DLEQVRFProof`,
  `Cslib.Crypto.Protocols.DLEQVRF.DLEQVRFEvalOutput`,
  `Cslib.Crypto.Protocols.DLEQVRF.DLEQHashQuery`,
  `Cslib.Crypto.Protocols.DLEQVRF.DLEQVRFChallenge` and their generated encodings: word-level
  key pairs, Chaum-Pedersen proofs, evaluation outputs, domain-separated random-oracle queries, and
  adversary challenge inputs.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqWordRO`: lazy word random oracle memoizing independent
  `BitString.sampleList m` draws across arbitrary `List Bool` queries.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqChallenge`: nonzero Fiat-Shamir challenge derivation
  `ofBits cWord % (F.order d - 1) + 1 ∈ {1, ..., q - 1}`.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFKeyGen`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFEval`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerifyWithChallenge`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerify`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFSimProof`: fair-coin word-level nonzero key generation,
  ROM evaluation/proving, canonical membership-validated ROM verification over
  `DecodablePrimeOrderGroupFamily`, and non-identity witness-free proof simulation.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFRealWordGame`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFRandomWordGame`: single-challenge, random-input,
  non-adaptive programmable-ROM real and ideal-random pseudorandomness games.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFToDDH`: explicit `PrimeOrderGroupFamily.DDHDistinguisher`
  simulating the Chaum-Pedersen Fiat-Shamir proof and lazy random oracle without `sk`.

## Main results

* `Cslib.Crypto.Protocols.DLEQVRF.of_mem_support_dleqVRFKeyGen`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFEval_zero_sk`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFEval_encode_zero`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerifyWithChallenge_eq_true_iff`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerifyWithChallenge_output_eq_of_eq`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerify_eq_pure_false_of_forall_false`: support
  non-degeneracy, rejection of zero keys and identity inputs, canonical acceptance
  characterization, and fixed-proof word-level output uniqueness.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerify_of_eval`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerify_of_simProof`: honest proofs (for nonzero `sk` and
  `u`) and programmed simulated proofs (for nonzero `pk`, `u`, `γ`) verify with probability `1`
  against `dleqWordRO`.
* `Cslib.Crypto.Protocols.DLEQVRF.isPPTOn_dleqVRFKeyGen`,
  `Cslib.Crypto.Protocols.DLEQVRF.isOraclePPTOn_dleqVRFEval`,
  `Cslib.Crypto.Protocols.DLEQVRF.isOraclePPTOn_dleqVRFVerify`,
  `Cslib.Crypto.Protocols.DLEQVRF.isPPTOn_dleqVRFSimProof`: uniform strict-(oracle-)PPT
  certificates for the scheme algorithms and proof simulator.
* `Cslib.Crypto.Protocols.DLEQVRF.isPPT_dleqVRFToDDH`: uniform strict-PPT certificate for
  `dleqVRFToDDH` from `ComputableInPolyTime chalLen encUnary encUnary` and
  `IsOraclePPT encBool A`.
* `Cslib.Crypto.Protocols.DLEQVRF.advantage_dleqVRFRealWordGame_randomWordGame_le`: concrete
  advantage bound `≤ ddhAdvantage + 7 * expected_inv_order + 7 / 2 ^ n` for every
  `OracleDistinguisher`.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFWord_singleChallenge_pseudorandom_of_ddh`: asymptotic
  single-challenge, random-input, non-adaptive programmable-ROM pseudorandomness under
  `PrimeOrderGroupFamily.DDH`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6 and Definition 10.8, pp. 410-411)
  for the `PrimeOrderGroupFamily.DDH` assumption, and Section 19.5.2 (Figure 19.7 and Theorem
  19.10, pp. 777-778) for the Chaum-Pedersen protocol.
-/

public section

namespace Cslib.Crypto.Protocols.DLEQVRF

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Domain records and encodings -/

/-- A word-level DLEQ-VRF key pair: the nonzero secret exponent `1 ≤ secretKey < F.order d`
(stored as a natural number in binary) and the encoded public key word
`F.smul (d, secretKey, encode g)`. -/
structure DLEQVRFKeyPair where
  /-- Secret exponent `sk`. -/
  secretKey : ℕ
  /-- Encoded public key `sk • g`. -/
  publicKey : List Bool
  deriving DecidableEq

/-- Encoding of `DLEQVRFKeyPair`: framed binary `secretKey` followed by `publicKey`. -/
enc_structure encDLEQVRFKeyPair : DLEQVRFKeyPair where
  secretKey : encNat, publicKey : encBits

/-- A word-level Chaum-Pedersen DLEQ proof `(t₁, t₂, z)`: encoded non-identity commitments
`commitBase = r • g` and `commitInput = r • u`, and the canonical scalar response
`response < F.order d`. -/
structure DLEQVRFProof where
  /-- Encoded base commitment `r • g`. -/
  commitBase : List Bool
  /-- Encoded input commitment `r • u`. -/
  commitInput : List Bool
  /-- Scalar response `z = (r + c * sk) mod q`. -/
  response : ℕ
  deriving DecidableEq

/-- Encoding of `DLEQVRFProof`: framed `commitBase`, framed `commitInput`, then binary
`response`. -/
enc_structure encDLEQVRFProof : DLEQVRFProof where
  commitBase : encBits, commitInput : encBits, response : encNat

/-- Output of word-level DLEQ-VRF evaluation: the encoded pre-output `output = sk • u` together
with its Chaum-Pedersen proof `proof`. -/
structure DLEQVRFEvalOutput where
  /-- Encoded pre-output `γ = sk • u`. -/
  output : List Bool
  /-- Non-interactive Chaum-Pedersen DLEQ proof. -/
  proof : DLEQVRFProof
  deriving DecidableEq

/-- Encoding of `DLEQVRFEvalOutput`: framed `output` followed by `encDLEQVRFProof proof`. -/
enc_structure encDLEQVRFEvalOutput : DLEQVRFEvalOutput where
  output : encBits, proof : encDLEQVRFProof

/-- Domain-separated Chaum-Pedersen Fiat-Shamir random-oracle query bundling the public group
parameters `d`, statement `(input, publicKey, output)`, and commitments
`(commitBase, commitInput)`. -/
structure DLEQHashQuery (F : PrimeOrderGroupFamily) where
  /-- Public group parameters `d`. -/
  groupParameters : F.Desc
  /-- Encoded VRF input element `u`. -/
  input : List Bool
  /-- Encoded public key `pk`. -/
  publicKey : List Bool
  /-- Encoded VRF pre-output `γ`. -/
  output : List Bool
  /-- Encoded base commitment `t₁`. -/
  commitBase : List Bool
  /-- Encoded input commitment `t₂`. -/
  commitInput : List Bool

/-- Encoding of `DLEQHashQuery F`: framed tuple of `groupParameters`, `input`, `publicKey`,
`output`, `commitBase`, and `commitInput`. -/
enc_structure encDLEQHashQuery (F : PrimeOrderGroupFamily) : DLEQHashQuery F where
  groupParameters : F.encDesc, input : encBits, publicKey : encBits,
  output : encBits, commitBase : encBits, commitInput : encBits

/-- Challenge input given to a word-level DLEQ-VRF pseudorandomness distinguisher: group parameters
`d`, encoded public key `pk`, encoded input `u`, encoded challenge output `γ`, and proof `proof`. -/
structure DLEQVRFChallenge (F : PrimeOrderGroupFamily) where
  /-- Public group parameters `d`. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  publicKey : List Bool
  /-- Encoded challenge input `u`. -/
  input : List Bool
  /-- Encoded challenge output `γ` (`sk • u` in real, independent `rγ • g` in random). -/
  output : List Bool
  /-- Chaum-Pedersen proof (honest in real, simulated in random). -/
  proof : DLEQVRFProof

/-- Encoding of `DLEQVRFChallenge F`: framed tuple of `groupParameters`, `publicKey`, `input`,
`output`, and `encDLEQVRFProof proof`. -/
enc_structure encDLEQVRFChallenge (F : PrimeOrderGroupFamily) : DLEQVRFChallenge F where
  groupParameters : F.encDesc, publicKey : encBits, input : encBits,
  output : encBits, proof : encDLEQVRFProof

/-! ### Lazy word random oracle and word-level DLEQ-VRF algorithms -/

/-- Lazy word random oracle answering every `List Bool` query with a memoized uniform `m`-bit
string sampled by `BitString.sampleList m`. -/
@[expose] noncomputable def dleqWordRO (m : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  Cslib.memoize (fun _ => BitString.sampleList m) req.2

/-- Nonzero Fiat-Shamir scalar challenge `ofBits cWord % (F.order d - 1) + 1` in
`{1, ..., F.order d - 1}`, ensuring the challenge never vanishes modulo the prime order `q`. -/
@[expose] def dleqChallenge (F : PrimeOrderGroupFamily) (d : F.Desc) (cWord : List Bool) : ℕ :=
  ofBits cWord % (F.order d - 1) + 1

/-- Every derived scalar challenge `dleqChallenge F d cWord` lies in `{1, ..., F.order d - 1}`. -/
theorem dleqChallenge_pos_and_lt (F : PrimeOrderGroupFamily) (d : F.Desc) (cWord : List Bool) :
    1 ≤ dleqChallenge F d cWord ∧ dleqChallenge F d cWord < F.order d := by
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  have hlt : ofBits cWord % (F.order d - 1) < F.order d - 1 := Nat.mod_lt _ (by omega)
  simp only [dleqChallenge]
  omega

/-- Every derived scalar challenge `dleqChallenge F d cWord` is nonzero in `ZMod (F.order d)`. -/
theorem natCast_dleqChallenge_ne_zero (F : PrimeOrderGroupFamily) (d : F.Desc)
    (cWord : List Bool) :
    (dleqChallenge F d cWord : ZMod (F.order d)) ≠ 0 := by
  obtain ⟨h1, hlt⟩ := dleqChallenge_pos_and_lt F d cWord
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h1 hlt

/-- `dleqChallenge` is computable in polynomial time on computed descriptions and challenge
words. -/
@[fun_prop] theorem computableInPolyTime_dleqChallenge {F : PrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → F.Desc} {cWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hcWord : ComputableInPolyTime cWord encIn encBits) :
    ComputableInPolyTime (fun a => dleqChallenge F (d a) (cWord a)) encIn encNat := by
  realize_ppt [dleqChallenge]

/-- Fair-coin word-level key generation for the DLEQ-VRF over `F`: sample a nonzero secret exponent
`sk ← F.sampleNonzeroExp n d` in `{1, ..., F.order d - 1}` (within statistical distance `1 / 2 ^ n`
of uniform units `(ZMod (F.order d))ˣ`) and compute the non-identity encoded public key
`F.smul (d, sk, F.encode d (F.generator d))`. -/
@[expose] noncomputable def dleqVRFKeyGen (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp DLEQVRFKeyPair := do
  let sk ← F.sampleNonzeroExp n d
  return { secretKey := sk, publicKey := F.smul (d, sk, F.encode d (F.generator d)) }

/-- Fair-coin word-level ROM evaluation and Chaum-Pedersen proving for the DLEQ-VRF over `F`:
rejects zero secret keys (`sk % F.order d = 0`) and identity inputs (`input = F.encode d 0`) with
`none`; otherwise computes `pk = sk • g` and `output = sk • input`, samples a nonzero commitment
nonce `r ← F.sampleNonzeroExp n d`, queries the word random oracle at `encDLEQHashQuery` reading
`chalLen n` bits, derives nonzero `c = dleqChallenge F d cWord`, and returns `some` with
`response = (r + c * sk) % F.order d`. -/
@[expose] noncomputable def dleqVRFEval (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) (sk : ℕ) (input : List Bool) :
    FunctionOracleComp Unit (Option DLEQVRFEvalOutput) := do
  let q := F.order d
  let zeroWord := F.encode d 0
  if sk % q == 0 || input == zeroWord then
    return none
  else
    let pk := F.smul (d, sk, F.encode d (F.generator d))
    let output := F.smul (d, sk, input)
    let r ← ProbOracleComp.sample (F.sampleNonzeroExp n d)
    let commitBase := F.smul (d, r, F.encode d (F.generator d))
    let commitInput := F.smul (d, r, input)
    let query := encDLEQHashQuery F
      { groupParameters := d, input, publicKey := pk, output, commitBase, commitInput }
    let cWord ← List.take (chalLen n) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), query)
    let c := dleqChallenge F d cWord
    let response := (r + c * sk) % q
    return some { output, proof := { commitBase, commitInput, response } }

/-- Pure deterministic post-oracle check of word-level DLEQ-VRF verification over a
`DecodablePrimeOrderGroupFamily`: validates canonical non-identity subgroup membership (`F.isElem`
and `!= F.encode d 0`) for `pk`, `input`, `output`, `proof.commitBase`, and `proof.commitInput`,
checks canonical scalar range `proof.response < F.order d`, and verifies the Chaum-Pedersen
equations in reconstructed-commitment form `commitBase = z • g - c • pk` and
`commitInput = z • input - c • output` with nonzero challenge `c = dleqChallenge F d cWord`. -/
@[expose] def dleqVRFVerifyWithChallenge (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk input output : List Bool) (proof : DLEQVRFProof) (cWord : List Bool) : Bool :=
  let q := F.order d
  let zeroWord := F.encode d 0
  let c := dleqChallenge F.toPrimeOrderGroupFamily d cWord
  let negC := q - c % q
  let reconBase := F.add (d, F.smul (d, proof.response, F.encode d (F.generator d)),
    F.smul (d, negC, pk))
  let reconInput := F.add (d, F.smul (d, proof.response, input), F.smul (d, negC, output))
  F.isElem (d, pk) && (pk != zeroWord) &&
    F.isElem (d, input) && (input != zeroWord) &&
    F.isElem (d, output) && (output != zeroWord) &&
    F.isElem (d, proof.commitBase) && (proof.commitBase != zeroWord) &&
    F.isElem (d, proof.commitInput) && (proof.commitInput != zeroWord) &&
    decide (proof.response < q) &&
    decide (proof.commitBase = reconBase) &&
    decide (proof.commitInput = reconInput)

/-- Word-level ROM verification for the DLEQ-VRF over a `DecodablePrimeOrderGroupFamily`: queries
the random oracle at `encDLEQHashQuery` reading `chalLen n` bits and runs
`dleqVRFVerifyWithChallenge`. -/
@[expose] def dleqVRFVerify (F : DecodablePrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) (pk input output : List Bool) (proof : DLEQVRFProof) :
    FunctionOracleComp Unit Bool := do
  let query := encDLEQHashQuery F.toPrimeOrderGroupFamily
    { groupParameters := d, input, publicKey := pk, output,
      commitBase := proof.commitBase, commitInput := proof.commitInput }
  let cWord ← List.take (chalLen n) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), query)
  return dleqVRFVerifyWithChallenge F d pk input output proof cWord

/-- Fair-coin witness-free Chaum-Pedersen proof simulator on words: samples `z0 ← F.sampleExp n d`,
derives `c = dleqChallenge F d cWord` and `negC = F.order d - c % F.order d`, and returns the first
candidate among `z0`, `(z0 + 1) % q`, `(z0 + 2) % q` whose reconstructed commitments
`z • g - c • pk` and `z • input - c • output` are both non-identity. -/
@[expose] noncomputable def dleqVRFSimProof (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pk input output cWord : List Bool) : ProbComp DLEQVRFProof := do
  let z0 ← F.sampleExp n d
  let q := F.order d
  let c := dleqChallenge F d cWord
  let negC := q - c % q
  let zeroWord := F.encode d 0
  let mk (z : ℕ) : DLEQVRFProof :=
    { commitBase := F.add (d, F.smul (d, z, F.encode d (F.generator d)), F.smul (d, negC, pk))
      commitInput := F.add (d, F.smul (d, z, input), F.smul (d, negC, output))
      response := z }
  let p0 := mk z0
  let p1 := mk ((z0 + 1) % q)
  let p2 := mk ((z0 + 2) % q)
  return if (p0.commitBase != zeroWord) && (p0.commitInput != zeroWord) then p0
    else if (p1.commitBase != zeroWord) && (p1.commitInput != zeroWord) then p1
    else p2

private def simProofAt (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pk input output : List Bool) (negC z : ℕ) : DLEQVRFProof :=
  { commitBase := F.add (d, F.smul (d, z, F.encode d (F.generator d)), F.smul (d, negC, pk))
    commitInput := F.add (d, F.smul (d, z, input), F.smul (d, negC, output))
    response := z }

private def simProofNonzero (F : PrimeOrderGroupFamily) (d : F.Desc) (p : DLEQVRFProof) : Bool :=
  let zeroWord := F.encode d 0
  (p.commitBase != zeroWord) && (p.commitInput != zeroWord)

private def chooseSimProof (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pk input output cWord : List Bool) (z0 : ℕ) : DLEQVRFProof :=
  let q := F.order d
  let c := dleqChallenge F d cWord
  let negC := q - c % q
  let p0 := simProofAt F d pk input output negC z0
  let p1 := simProofAt F d pk input output negC ((z0 + 1) % q)
  let p2 := simProofAt F d pk input output negC ((z0 + 2) % q)
  if simProofNonzero F d p0 then p0 else if simProofNonzero F d p1 then p1 else p2

private theorem dleqVRFSimProof_eq_chooseSimProof (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pk input output cWord : List Bool) :
    dleqVRFSimProof F n d pk input output cWord =
      (F.sampleExp n d >>= fun z0 => pure (chooseSimProof F d pk input output cWord z0)) :=
  rfl

/-! ### Support non-degeneracy, canonical acceptance, and completeness -/

private theorem add_smul_sub_mod {F : PrimeOrderGroupFamily} (d : F.Desc) (z c : ℕ)
    (x y : F.Carrier d) :
    F.add (d, F.smul (d, z, F.encode d x), F.smul (d, F.order d - c % F.order d, F.encode d y)) =
      F.encode d ((z : ZMod (F.order d)) • x - (c : ZMod (F.order d)) • y) := by
  rw [F.smul_encode, F.smul_encode, F.add_encode, ZMod.natCast_sub_mod_eq_neg, neg_smul,
    sub_eq_add_neg]

private theorem smul_ne_zero_of_ne_zero {F : PrimeOrderGroupFamily} (d : F.Desc)
    {a : ZMod (F.order d)} {x : F.Carrier d} (ha : a ≠ 0) (hx : x ≠ 0) : a • x ≠ 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro h0
  exact hx (by simpa [ha] using congrArg (a⁻¹ • ·) h0)

/-- Every key pair in the support of `dleqVRFKeyGen F n d` has nonzero secret exponent
`1 ≤ kp.secretKey < F.order d` and non-identity canonical public key
`kp.publicKey = F.encode d ((kp.secretKey : ZMod q) • g) ≠ F.encode d 0`. -/
theorem of_mem_support_dleqVRFKeyGen (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {kp : DLEQVRFKeyPair} (hkp : kp ∈ (ProbComp.eval (dleqVRFKeyGen F n d)).support) :
    (1 ≤ kp.secretKey ∧ kp.secretKey < F.order d) ∧
      kp.publicKey = F.encode d ((kp.secretKey : ZMod (F.order d)) • F.generator d) ∧
      kp.publicKey ≠ F.encode d 0 := by
  dsimp only [dleqVRFKeyGen] at hkp
  supp_cases hkp with ⟨sk, hsk, rfl⟩
  have hrange := F.mem_support_sampleNonzeroExp n d hsk
  have hne : (sk : ZMod (F.order d)) ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hsk
  refine ⟨hrange, F.smul_encode d sk (F.generator d), ?_⟩
  rw [F.smul_encode]
  exact (F.encode_injective d).ne (smul_ne_zero_of_ne_zero d hne (F.generator_ne_zero d))

/-- `dleqVRFEval` rejects the zero secret key `sk = 0` immediately with `none`. -/
theorem dleqVRFEval_zero_sk (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) (input : List Bool) :
    dleqVRFEval F chalLen n d 0 input = pure none := by
  simp [dleqVRFEval]

/-- `dleqVRFEval` rejects the identity input `F.encode d 0` immediately with `none`. -/
theorem dleqVRFEval_encode_zero (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) (sk : ℕ) :
    dleqVRFEval F chalLen n d sk (F.encode d 0) = pure none := by
  simp [dleqVRFEval]

/-- **Canonical acceptance characterization of `dleqVRFVerifyWithChallenge`**: acceptance holds if
and only if `pk`, `input`, `output`, `proof.commitBase`, and `proof.commitInput` are canonical
encodings of non-identity elements of `F.Carrier d`, `proof.response < F.order d`, and the two
reconstructed Chaum-Pedersen equations hold with nonzero scalar challenge
`c = dleqChallenge F d cWord`. -/
theorem dleqVRFVerifyWithChallenge_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk input output : List Bool) (proof : DLEQVRFProof) (cWord : List Bool) :
    dleqVRFVerifyWithChallenge F d pk input output proof cWord = true ↔
      ∃ pk' u' γ' t₁' t₂' : F.Carrier d,
        pk = F.encode d pk' ∧ pk' ≠ 0 ∧
        input = F.encode d u' ∧ u' ≠ 0 ∧
        output = F.encode d γ' ∧ γ' ≠ 0 ∧
        proof.commitBase = F.encode d t₁' ∧ t₁' ≠ 0 ∧
        proof.commitInput = F.encode d t₂' ∧ t₂' ≠ 0 ∧
        proof.response < F.order d ∧
        let c : ZMod (F.order d) := dleqChallenge F.toPrimeOrderGroupFamily d cWord
        t₁' = (proof.response : ZMod (F.order d)) • F.generator d - c • pk' ∧
        t₂' = (proof.response : ZMod (F.order d)) • u' - c • γ' := by
  constructor
  · intro h
    simp only [dleqVRFVerifyWithChallenge, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpkE, hpk0⟩, huE⟩, hu0⟩, hγE⟩, hγ0⟩, ht1E⟩, ht10⟩, ht2E⟩, ht20⟩,
      hlt⟩, hbase⟩, hinput⟩
    obtain ⟨pk', _, rfl⟩ := F.exists_decode_eq_some_of_isElem hpkE
    obtain ⟨u', _, rfl⟩ := F.exists_decode_eq_some_of_isElem huE
    obtain ⟨γ', _, rfl⟩ := F.exists_decode_eq_some_of_isElem hγE
    obtain ⟨t₁', _, ht1eq⟩ := F.exists_decode_eq_some_of_isElem ht1E
    obtain ⟨t₂', _, ht2eq⟩ := F.exists_decode_eq_some_of_isElem ht2E
    rw [← ht1eq, add_smul_sub_mod] at hbase
    rw [← ht2eq, add_smul_sub_mod] at hinput
    exact ⟨pk', u', γ', t₁', t₂', rfl, fun h0 => hpk0 (congrArg (F.encode d) h0),
      rfl, fun h0 => hu0 (congrArg (F.encode d) h0),
      rfl, fun h0 => hγ0 (congrArg (F.encode d) h0),
      ht1eq.symm, fun h0 => ht10 (ht1eq.symm.trans (congrArg (F.encode d) h0)),
      ht2eq.symm, fun h0 => ht20 (ht2eq.symm.trans (congrArg (F.encode d) h0)),
      hlt, F.encode_injective d hbase, F.encode_injective d hinput⟩
  · rintro ⟨pk', u', γ', t₁', t₂', rfl, hpk0, rfl, hu0, rfl, hγ0, ht1, ht10, ht2, ht20, hlt,
      hbase, hinput⟩
    simp only [dleqVRFVerifyWithChallenge, ht1, ht2, F.isElem_encode,
      F.toPrimeOrderGroupFamily.bne_encode_zero, hpk0, hu0, hγ0, ht10, ht20, add_smul_sub_mod,
      hlt, ne_eq, not_false_eq_true, decide_true, Bool.and_self, Bool.true_and]
    simp only [hbase, hinput, decide_true, Bool.and_self]

/-- **Fixed-proof word-level output uniqueness**: for any `(pk, input, proof, cWord)` (including
all-`false` challenge words), at most one output word `output` can pass
`dleqVRFVerifyWithChallenge`, because the derived challenge `c = dleqChallenge F d cWord` is a
unit in `ZMod (F.order d)` and `F.encode d` is injective. -/
theorem dleqVRFVerifyWithChallenge_output_eq_of_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pk input output₁ output₂ : List Bool) (proof : DLEQVRFProof) (cWord : List Bool)
    (h₁ : dleqVRFVerifyWithChallenge F d pk input output₁ proof cWord = true)
    (h₂ : dleqVRFVerifyWithChallenge F d pk input output₂ proof cWord = true) :
    output₁ = output₂ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨_, u₁, γ₁, _, t₂₁, _, _, hu₁, _, rfl, _, _, _, ht₂₁, _, _, _, heq₁⟩ :=
    (dleqVRFVerifyWithChallenge_eq_true_iff F d pk input output₁ proof cWord).mp h₁
  obtain ⟨_, u₂, γ₂, _, t₂₂, _, _, hu₂, _, rfl, _, _, _, ht₂₂, _, _, _, heq₂⟩ :=
    (dleqVRFVerifyWithChallenge_eq_true_iff F d pk input output₂ proof cWord).mp h₂
  have hu : u₁ = u₂ := F.encode_injective d (hu₁.symm.trans hu₂)
  have ht₂ : t₂₁ = t₂₂ := F.encode_injective d (ht₂₁.symm.trans ht₂₂)
  subst hu
  subst ht₂
  have hc : (dleqChallenge F.toPrimeOrderGroupFamily d cWord : ZMod (F.order d)) ≠ 0 :=
    natCast_dleqChallenge_ne_zero F.toPrimeOrderGroupFamily d cWord
  have hsmul : (dleqChallenge F.toPrimeOrderGroupFamily d cWord : ZMod (F.order d)) • γ₁ =
      (dleqChallenge F.toPrimeOrderGroupFamily d cWord : ZMod (F.order d)) • γ₂ := by
    have h := heq₁.symm.trans heq₂
    exact sub_right_injective h
  have hγ : γ₁ = γ₂ := by
    simpa [hc] using congrArg
      ((dleqChallenge F.toPrimeOrderGroupFamily d cWord : ZMod (F.order d))⁻¹ • ·) hsmul
  rw [hγ]

private theorem run_dleqWordRO (m : ℕ) (q : List Bool)
    (cache : List (List Bool × List Bool)) :
    (dleqWordRO m ((), q)).run cache = Cslib.memoize (fun _ => BitString.sampleList m) q cache :=
  rfl

/-- Whenever `dleqVRFVerifyWithChallenge` rejects `(pk, input, output, proof)` on every challenge
word (for instance, when any word fails `F.isElem` or equals `F.encode d 0`, or when
`F.order d ≤ proof.response`), running `dleqVRFVerify` against `dleqWordRO` from any cache
evaluates to `PMF.pure false`. -/
theorem dleqVRFVerify_eq_pure_false_of_forall_false (F : DecodablePrimeOrderGroupFamily)
    (chalLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pk input output : List Bool) (proof : DLEQVRFProof)
    (cache : List (List Bool × List Bool))
    (hfalse : ∀ cWord, dleqVRFVerifyWithChallenge F d pk input output proof cWord = false) :
    ProbComp.eval (Prod.fst <$>
      ((dleqVRFVerify F chalLen n d pk input output proof).runState
        (dleqWordRO (chalLen n))).run cache) = PMF.pure false := by
  simp only [dleqVRFVerify, ProbComp.eval_map, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, _root_.PMF.pure_map, hfalse, PMF.bind_const]

private theorem runState_dleqVRFVerify_of_lookup (F : DecodablePrimeOrderGroupFamily)
    (chalLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pk input output : List Bool) (proof : DLEQVRFProof)
    (cache : List (List Bool × List Bool)) (w : List Bool)
    (hlook : cache.lookup (encDLEQHashQuery F.toPrimeOrderGroupFamily
      { groupParameters := d, input, publicKey := pk, output,
        commitBase := proof.commitBase, commitInput := proof.commitInput }) = some w) :
    ((dleqVRFVerify F chalLen n d pk input output proof).runState
        (dleqWordRO (chalLen n))).run cache =
      pure (dleqVRFVerifyWithChallenge F d pk input output proof (List.take (chalLen n) w),
        cache) := by
  simp only [dleqVRFVerify, rhl_inline, run_dleqWordRO, Cslib.memoize_of_some _ _ _ _ hlook]

private theorem eval_verify_honest_eq_true (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {sk r : ℕ} (hsk : sk % F.order d ≠ 0) (hr : 1 ≤ r ∧ r < F.order d)
    {u : F.Carrier d} (hu : u ≠ 0) (cWord : List Bool) :
    dleqVRFVerifyWithChallenge F d
      (F.encode d ((sk : ZMod (F.order d)) • F.generator d))
      (F.encode d u)
      (F.encode d ((sk : ZMod (F.order d)) • u))
      { commitBase := F.encode d ((r : ZMod (F.order d)) • F.generator d)
        commitInput := F.encode d ((r : ZMod (F.order d)) • u)
        response := (r + dleqChallenge F.toPrimeOrderGroupFamily d cWord * sk) % F.order d }
      cWord = true := by
  have hskZ : (sk : ZMod (F.order d)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hdvd => hsk (Nat.mod_eq_zero_of_dvd hdvd)
  have hrZ : (r : ZMod (F.order d)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hr.1 hr.2
  rw [dleqVRFVerifyWithChallenge_eq_true_iff]
  refine ⟨(sk : ZMod (F.order d)) • F.generator d, u, (sk : ZMod (F.order d)) • u,
    (r : ZMod (F.order d)) • F.generator d, (r : ZMod (F.order d)) • u,
    rfl, smul_ne_zero_of_ne_zero d hskZ (F.generator_ne_zero d),
    rfl, hu, rfl, smul_ne_zero_of_ne_zero d hskZ hu,
    rfl, smul_ne_zero_of_ne_zero d hrZ (F.generator_ne_zero d),
    rfl, smul_ne_zero_of_ne_zero d hrZ hu, Nat.mod_lt _ (F.prime_order d).pos, ?_, ?_⟩ <;>
  · simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, add_smul, mul_smul,
      add_sub_cancel_right]

/-- **Completeness of the word-level Chaum-Pedersen DLEQ-VRF**: for any nonzero secret exponent
(`sk % F.order d ≠ 0`), non-identity group input `u ≠ 0`, and initial random-oracle cache `cache`,
running `dleqVRFEval` on `F.encode d u` returns `some evalOut` that immediately passes
`dleqVRFVerify` against `dleqWordRO (chalLen n)` with probability `1`. -/
theorem dleqVRFVerify_of_eval (F : DecodablePrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) {sk : ℕ} (hsk : sk % F.order d ≠ 0) {u : F.Carrier d} (hu : u ≠ 0)
    (cache : List (List Bool × List Bool)) :
    ProbComp.eval (do
      let pk := F.encode d ((sk : ZMod (F.order d)) • F.generator d)
      let input := F.encode d u
      let (evalOut, cache') ←
        ((dleqVRFEval F.toPrimeOrderGroupFamily chalLen n d sk input).runState
          (dleqWordRO (chalLen n))).run cache
      match evalOut with
      | none => return false
      | some evalOut =>
        let (ok, _) ←
          ((dleqVRFVerify F chalLen n d pk input evalOut.output evalOut.proof).runState
            (dleqWordRO (chalLen n))).run cache'
        return ok) = PMF.pure true := by
  have hguard : ((sk % F.order d == 0) || (F.encode d u == F.encode d 0)) = false := by
    simp [hsk, (F.encode_injective d).ne hu]
  simp only [dleqVRFEval, hguard, Bool.false_eq_true, ↓reduceIte, rhl_inline, F.smul_encode]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r hr => ?_).trans
    (PMF.bind_const _ _)
  have hrr := F.mem_support_sampleNonzeroExp n d hr
  let pk := F.encode d ((sk : ZMod (F.order d)) • F.generator d)
  let input := F.encode d u
  let output := F.encode d ((sk : ZMod (F.order d)) • u)
  let commitBase := F.encode d ((r : ZMod (F.order d)) • F.generator d)
  let commitInput := F.encode d ((r : ZMod (F.order d)) • u)
  let query := encDLEQHashQuery F.toPrimeOrderGroupFamily
    { groupParameters := d, input, publicKey := pk, output, commitBase, commitInput }
  have hstep : ∀ (w : List Bool) (cache' : List (List Bool × List Bool)),
      cache'.lookup query = some w →
      ((dleqVRFVerify F chalLen n d pk input output
          { commitBase, commitInput,
            response := (r + dleqChallenge F.toPrimeOrderGroupFamily d
              (List.take (chalLen n) w) * sk) % F.order d }).runState
          (dleqWordRO (chalLen n))).run cache' =
        pure (true, cache') := fun w cache' hlk => by
    have h1 := runState_dleqVRFVerify_of_lookup F chalLen n d pk input output
      { commitBase, commitInput,
        response := (r + dleqChallenge F.toPrimeOrderGroupFamily d
          (List.take (chalLen n) w) * sk) % F.order d } cache' w hlk
    rw [h1, eval_verify_honest_eq_true F d hsk hrr hu]
  cases hlook : cache.lookup query with
  | some w =>
    rw [run_dleqWordRO, Cslib.memoize_of_some _ _ _ _ hlook, ProbComp.eval_pure,
      PMF.pure_bind, hstep w cache hlook]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
  | none =>
    rw [run_dleqWordRO, Cslib.memoize_of_none _ _ _ hlook, ProbComp.eval_bind, PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun w _ => ?_).trans
      (PMF.bind_const _ _)
    rw [ProbComp.eval_pure, PMF.pure_bind, hstep w _ (by simp [List.lookup])]
    simp only [ProbComp.eval_pure, PMF.pure_bind]

private theorem simProofNonzero_encode_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pk u γ : F.Carrier d) (cWord : List Bool) (z : ℕ) :
    simProofNonzero F d (simProofAt F d (F.encode d pk) (F.encode d u) (F.encode d γ)
        (F.order d - dleqChallenge F d cWord % F.order d) z) = true ↔
      (z : ZMod (F.order d)) • F.generator d - (dleqChallenge F d cWord : ZMod (F.order d)) • pk ≠
        0 ∧
      (z : ZMod (F.order d)) • u - (dleqChallenge F d cWord : ZMod (F.order d)) • γ ≠ 0 := by
  simp only [simProofNonzero, simProofAt, add_smul_sub_mod, F.bne_encode_zero, Bool.and_eq_true,
    decide_eq_true_eq]

private theorem zmod_eq_one_of_prime_eq_two {q : ℕ} [Fact q.Prime] (hq2 : q = 2)
    {a : ZMod q} (ha : a ≠ 0) : a = 1 := by
  have hlt := a.val_lt
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
  have hval : a.val = 1 := by omega
  rw [← ZMod.natCast_zmod_val a, hval, Nat.cast_one]

private theorem exists_good_shift_of_nonzero (F : PrimeOrderGroupFamily) (d : F.Desc)
    {pk u γ : F.Carrier d} (hpk : pk ≠ 0) (hu : u ≠ 0) (hγ : γ ≠ 0)
    (cWord : List Bool) (z0 : ℕ) :
    simProofNonzero F d (simProofAt F d (F.encode d pk) (F.encode d u) (F.encode d γ)
        (F.order d - dleqChallenge F d cWord % F.order d) z0) = true ∨
      simProofNonzero F d (simProofAt F d (F.encode d pk) (F.encode d u) (F.encode d γ)
        (F.order d - dleqChallenge F d cWord % F.order d) ((z0 + 1) % F.order d)) = true ∨
      simProofNonzero F d (simProofAt F d (F.encode d pk) (F.encode d u) (F.encode d γ)
        (F.order d - dleqChallenge F d cWord % F.order d) ((z0 + 2) % F.order d)) = true := by
  have hprime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let c : ZMod q := (dleqChallenge F d cWord : ZMod q)
  have hbad (z : ℕ) (hne : simProofNonzero F d (simProofAt F d (F.encode d pk) (F.encode d u)
      (F.encode d γ) (q - dleqChallenge F d cWord % q) z) ≠ true) :
      (z : ZMod q) • F.generator d = c • pk ∨ (z : ZMod q) • u = c • γ := by
    have h := mt (simProofNonzero_encode_iff F d pk u γ cWord z).mpr hne
    rwa [not_and_or, not_ne_iff, not_ne_iff, sub_eq_zero, sub_eq_zero] at h
  by_contra hnone
  push Not at hnone
  have h0 := hbad _ hnone.1
  have h1 := hbad _ hnone.2.1
  have h2 := hbad _ hnone.2.2
  have hshift {k : ℕ} (hk : (k : ZMod q) ≠ 0) (m : ℕ) : (m : ZMod q) ≠ ((m + k) % q : ℕ) := by
    simp only [ZMod.natCast_mod, Nat.cast_add]
    exact fun h => hk (by simpa using congrArg (· - (m : ZMod q)) h.symm)
  have h1ne : ((1 : ℕ) : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_one] using (one_ne_zero : (1 : ZMod q) ≠ 0)
  have hz01 : (z0 : ZMod q) ≠ ((z0 + 1) % q : ℕ) := hshift h1ne z0
  by_cases hq2 : q = 2
  · have hEq (x : F.Carrier d) (hx : x ≠ 0) : x = F.generator d := by
      obtain ⟨a, rfl⟩ := F.smul_generator_surjective d x
      have ha : a ≠ 0 := fun h => hx (by simp [h])
      simp [zmod_eq_one_of_prime_eq_two hq2 ha]
    rw [hEq pk hpk, hEq u hu, hEq γ hγ, or_self] at h0 h1
    exact hz01 (F.smul_generator_injective d (h0.trans h1.symm))
  · have hq3 : 3 ≤ q := by
      have := (F.prime_order d).two_le
      omega
    have h2ne : ((2 : ℕ) : ZMod q) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff 2 q).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hz02 : (z0 : ZMod q) ≠ ((z0 + 2) % q : ℕ) := hshift h2ne z0
    have hz12 : (((z0 + 1) % q : ℕ) : ZMod q) ≠ ((z0 + 2) % q : ℕ) := by
      simpa only [ZMod.natCast_mod, Nat.cast_add, add_assoc, Nat.cast_one, Nat.cast_ofNat,
        one_add_one_eq_two] using hshift h1ne (z0 + 1)
    have hiu := smul_left_injective (ZMod q) hu
    have hig := F.smul_generator_injective d
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hz01 (hig (h0.trans h1.symm))
    · exact hz01 (hig (h0.trans h1.symm))
    · exact hz02 (hig (h0.trans h2.symm))
    · exact hz12 (hiu (h1.trans h2.symm))
    · exact hz12 (hig (h1.trans h2.symm))
    · exact hz02 (hiu (h0.trans h2.symm))
    · exact hz01 (hiu (h0.trans h1.symm))
    · exact hz01 (hiu (h0.trans h1.symm))

private theorem verify_chooseSimProof_eq_true (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {pk u γ : F.Carrier d} (hpk : pk ≠ 0) (hu : u ≠ 0) (hγ : γ ≠ 0)
    (cWord : List Bool) {z0 : ℕ} (hz0 : z0 < F.order d) :
    dleqVRFVerifyWithChallenge F d (F.encode d pk) (F.encode d u) (F.encode d γ)
      (chooseSimProof F.toPrimeOrderGroupFamily d (F.encode d pk) (F.encode d u) (F.encode d γ)
        cWord z0) cWord = true := by
  have hgood := exists_good_shift_of_nonzero F.toPrimeOrderGroupFamily d hpk hu hγ cWord z0
  have hcheck (z : ℕ) (hlt : z < F.order d)
      (hg : simProofNonzero F.toPrimeOrderGroupFamily d
        (simProofAt F.toPrimeOrderGroupFamily d (F.encode d pk) (F.encode d u) (F.encode d γ)
          (F.order d - dleqChallenge F.toPrimeOrderGroupFamily d cWord % F.order d) z) = true) :
      dleqVRFVerifyWithChallenge F d (F.encode d pk) (F.encode d u) (F.encode d γ)
        (simProofAt F.toPrimeOrderGroupFamily d (F.encode d pk) (F.encode d u) (F.encode d γ)
          (F.order d - dleqChallenge F.toPrimeOrderGroupFamily d cWord % F.order d) z)
        cWord = true := by
    have ⟨hb, hi⟩ := (simProofNonzero_encode_iff F.toPrimeOrderGroupFamily d pk u γ cWord z).mp hg
    rw [dleqVRFVerifyWithChallenge_eq_true_iff]
    refine ⟨pk, u, γ, _, _, rfl, hpk, rfl, hu, rfl, hγ,
      add_smul_sub_mod d z _ (F.generator d) pk, hb,
      add_smul_sub_mod d z _ u γ, hi, hlt, rfl, rfl⟩
  dsimp only [chooseSimProof]
  split_ifs with h0 h1
  · exact hcheck z0 hz0 h0
  · exact hcheck ((z0 + 1) % F.order d) (Nat.mod_lt _ (F.prime_order d).pos) h1
  · have h2 : simProofNonzero F.toPrimeOrderGroupFamily d
        (simProofAt F.toPrimeOrderGroupFamily d (F.encode d pk) (F.encode d u) (F.encode d γ)
          (F.order d - dleqChallenge F.toPrimeOrderGroupFamily d cWord % F.order d)
          ((z0 + 2) % F.order d)) = true := by
      rcases hgood with hg0 | hg1 | hg2
      · exact absurd hg0 h0
      · exact absurd hg1 h1
      · exact hg2
    exact hcheck ((z0 + 2) % F.order d) (Nat.mod_lt _ (F.prime_order d).pos) h2

/-- Every simulated proof produced by `dleqVRFSimProof` on non-identity encoded group elements
`(pk, u, γ)` and challenge word `cWord` of length at most `chalLen n` verifies with probability
`1` when the lazy random oracle cache is programmed at its query with `cWord`. -/
theorem dleqVRFVerify_of_simProof (F : DecodablePrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) {pk u γ : F.Carrier d} (hpk : pk ≠ 0) (hu : u ≠ 0) (hγ : γ ≠ 0)
    (cWord : List Bool) (hc : cWord.length ≤ chalLen n)
    (cache : List (List Bool × List Bool)) :
    ProbComp.eval (do
      let pkWord := F.encode d pk
      let inputWord := F.encode d u
      let outputWord := F.encode d γ
      let proof ← dleqVRFSimProof F.toPrimeOrderGroupFamily n d pkWord inputWord outputWord cWord
      let query := encDLEQHashQuery F.toPrimeOrderGroupFamily
        { groupParameters := d, input := inputWord, publicKey := pkWord, output := outputWord,
          commitBase := proof.commitBase, commitInput := proof.commitInput }
      let (ok, _) ←
        ((dleqVRFVerify F chalLen n d pkWord inputWord outputWord proof).runState
          (dleqWordRO (chalLen n))).run ((query, cWord) :: cache)
      return ok) = PMF.pure true := by
  dsimp only
  rw [dleqVRFSimProof_eq_chooseSimProof]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun z0 hz0 => ?_).trans
    (PMF.bind_const _ _)
  have hzlt : z0 < F.order d := F.lt_order_of_mem_support_sampleExp hz0
  have hcons : ∀ q, ((q, cWord) :: cache).lookup q = some cWord := fun q => by simp [List.lookup]
  rw [runState_dleqVRFVerify_of_lookup F chalLen n d (F.encode d pk) (F.encode d u) (F.encode d γ)
      _ ((_, cWord) :: cache) cWord (hcons _),
    List.take_of_length_le hc, verify_chooseSimProof_eq_true F d hpk hu hγ cWord hzlt]
  simp only [ProbComp.eval_pure, PMF.pure_bind]

/-! ### Uniform strict-(oracle-)PPT certificates for the scheme algorithms -/

/-- `dleqVRFKeyGen` is uniform strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate]
theorem isPPTOn_dleqVRFKeyGen {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encDLEQVRFKeyPair (fun a => dleqVRFKeyGen F (n a) (d a)) := by
  realize_ppt [dleqVRFKeyGen]

/-- `dleqVRFEval` is uniform strict oracle-PPT whenever `chalLen`, `n`, `d`, `sk`, and `input`
are computable in polynomial time. -/
theorem isOraclePPTOn_dleqVRFEval {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {chalLen : ℕ → ℕ} {n : γ → ℕ} {d : γ → F.Desc} {sk : γ → ℕ} {input : γ → List Bool}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encNat)
    (hinput : ComputableInPolyTime input encIn encBits) :
    IsOraclePPTOn encIn (encOption encDLEQVRFEvalOutput)
      (fun a => dleqVRFEval F chalLen (n a) (d a) (sk a) (input a)) := by
  have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  realize_ppt [dleqVRFEval]

/-- `dleqVRFVerifyWithChallenge` is computable in polynomial time on computed inputs. -/
@[fun_prop] theorem computableInPolyTime_dleqVRFVerifyWithChallenge
    {F : DecodablePrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {pk input output cWord : γ → List Bool} {proof : γ → DLEQVRFProof}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hinput : ComputableInPolyTime input encIn encBits)
    (houtput : ComputableInPolyTime output encIn encBits)
    (hproof : ComputableInPolyTime proof encIn encDLEQVRFProof)
    (hcWord : ComputableInPolyTime cWord encIn encBits) :
    ComputableInPolyTime
      (fun a => dleqVRFVerifyWithChallenge F (d a) (pk a) (input a) (output a) (proof a) (cWord a))
      encIn encBool := by
  have h0 := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (F := F.toPrimeOrderGroupFamily) hd
  realize_ppt [dleqVRFVerifyWithChallenge]

/-- `dleqVRFVerify` is uniform strict oracle-PPT whenever `chalLen`, `n`, `d`, `pk`, `input`,
`output`, and `proof` are computable in polynomial time. -/
theorem isOraclePPTOn_dleqVRFVerify {F : DecodablePrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {chalLen : ℕ → ℕ} {n : γ → ℕ} {d : γ → F.Desc}
    {pk input output : γ → List Bool} {proof : γ → DLEQVRFProof}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hinput : ComputableInPolyTime input encIn encBits)
    (houtput : ComputableInPolyTime output encIn encBits)
    (hproof : ComputableInPolyTime proof encIn encDLEQVRFProof) :
    IsOraclePPTOn encIn encBool
      (fun a => dleqVRFVerify F chalLen (n a) (d a) (pk a) (input a) (output a) (proof a)) := by
  realize_ppt [dleqVRFVerify]

@[local fun_prop] private theorem computableInPolyTime_simProofAt
    {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {pk input output : γ → List Bool} {negC z : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hinput : ComputableInPolyTime input encIn encBits)
    (houtput : ComputableInPolyTime output encIn encBits)
    (hnegC : ComputableInPolyTime negC encIn encNat)
    (hz : ComputableInPolyTime z encIn encNat) :
    ComputableInPolyTime
      (fun a => simProofAt F (d a) (pk a) (input a) (output a) (negC a) (z a))
      encIn encDLEQVRFProof := by
  unfold simProofAt
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_simProofNonzero
    {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {p : γ → DLEQVRFProof}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hp : ComputableInPolyTime p encIn encDLEQVRFProof) :
    ComputableInPolyTime (fun a => simProofNonzero F (d a) (p a)) encIn encBool := by
  have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  unfold simProofNonzero
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_chooseSimProof
    {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {pk input output cWord : γ → List Bool} {z0 : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hinput : ComputableInPolyTime input encIn encBits)
    (houtput : ComputableInPolyTime output encIn encBits)
    (hcWord : ComputableInPolyTime cWord encIn encBits)
    (hz0 : ComputableInPolyTime z0 encIn encNat) :
    ComputableInPolyTime
      (fun a => chooseSimProof F (d a) (pk a) (input a) (output a) (cWord a) (z0 a))
      encIn encDLEQVRFProof := by
  realize_ppt [chooseSimProof]

/-- `dleqVRFSimProof` is uniform strict PPT whenever `n`, `d`, `pk`, `input`, `output`, and
`cWord` are computable in polynomial time. -/
@[program_certificate]
theorem isPPTOn_dleqVRFSimProof {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {pk input output cWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hinput : ComputableInPolyTime input encIn encBits)
    (houtput : ComputableInPolyTime output encIn encBits)
    (hcWord : ComputableInPolyTime cWord encIn encBits) :
    IsPPTOn encIn encDLEQVRFProof
      (fun a => dleqVRFSimProof F (n a) (d a) (pk a) (input a) (output a) (cWord a)) := by
  have hstep : IsPPTOn encIn encDLEQVRFProof
      (fun a => F.sampleExp (n a) (d a) >>= fun z0 =>
        pure (chooseSimProof F (d a) (pk a) (input a) (output a) (cWord a) z0)) := by
    realize_ppt
  exact hstep.congr fun a => by rw [dleqVRFSimProof_eq_chooseSimProof]

/-! ### Single-challenge, random-input, non-adaptive ROM games and certified DDH reduction -/

/-- Single-challenge, random-input, non-adaptive programmable-ROM real game for the word-level
DLEQ-VRF: draw `d ← setup n`, generate `(sk, pk)` via `dleqVRFKeyGen`, sample a random non-identity
group input `u = inputExp • g` via `F.sampleNonzeroExp n d`, run `dleqVRFEval` against
`dleqWordRO (chalLen n)` from the empty cache, and run `A` on `encDLEQVRFChallenge` with the
resulting lazy random-oracle cache. -/
@[expose] noncomputable def dleqVRFRealWordGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let keyPair ← dleqVRFKeyGen F n d
    let inputExp ← F.sampleNonzeroExp n d
    let input := F.encode d ((inputExp : ZMod (F.order d)) • F.generator d)
    let (evalOut, cache) ←
      ((dleqVRFEval F chalLen n d keyPair.secretKey input).runState
        (dleqWordRO (chalLen n))).run []
    match evalOut with
    | none => return false
    | some evalOut =>
      let challenge : DLEQVRFChallenge F :=
        { groupParameters := d, publicKey := keyPair.publicKey, input,
          output := evalOut.output, proof := evalOut.proof }
      let (guess, _) ←
        ((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run cache
      return guess

/-- Single-challenge, random-input, non-adaptive programmable-ROM ideal-random game for the
word-level DLEQ-VRF: draw `d ← setup n`, generate `(sk, pk)` via `dleqVRFKeyGen`, sample a random
non-identity group input `u = inputExp • g` via `F.sampleNonzeroExp n d` and an independent random
group element `γ = outputExp • g` via `F.sampleExp n d`, draw a uniform challenge word
`cWord ← BitString.sampleList (chalLen n)`, simulate a proof via `dleqVRFSimProof`, program the
lazy random oracle at the challenge query with `cWord`, and run `A` on `encDLEQVRFChallenge`. -/
@[expose] noncomputable def dleqVRFRandomWordGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let keyPair ← dleqVRFKeyGen F n d
    let inputExp ← F.sampleNonzeroExp n d
    let outputExp ← F.sampleExp n d
    let input := F.encode d ((inputExp : ZMod (F.order d)) • F.generator d)
    let output := F.encode d ((outputExp : ZMod (F.order d)) • F.generator d)
    let cWord ← BitString.sampleList (chalLen n)
    let proof ← dleqVRFSimProof F n d keyPair.publicKey input output cWord
    let query := encDLEQHashQuery F
      { groupParameters := d, input, publicKey := keyPair.publicKey, output,
        commitBase := proof.commitBase, commitInput := proof.commitInput }
    let challenge : DLEQVRFChallenge F :=
      { groupParameters := d, publicKey := keyPair.publicKey, input, output, proof }
    let (guess, _) ←
      ((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run
        [(query, cWord)]
    return guess

/-- Explicit `PrimeOrderGroupFamily.DDHDistinguisher` reducing single-challenge, random-input,
non-adaptive programmable-ROM DLEQ-VRF pseudorandomness to `F.DDH`: given `(d, pk, u, γ)`, sample
`cWord ← BitString.sampleList (chalLen n)` and a witness-free simulated proof via
`dleqVRFSimProof`, program the lazy word random oracle `dleqWordRO (chalLen n)` at the challenge
query with `cWord`, and run `A n (encDLEQVRFChallenge ...)`. Certified uniform strict PPT by
`isPPT_dleqVRFToDDH`. -/
noncomputable def dleqVRFToDDH (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) : F.DDHDistinguisher := fun n d pk u γ => do
  let pkWord := F.encode d pk
  let inputWord := F.encode d u
  let outputWord := F.encode d γ
  let cWord ← BitString.sampleList (chalLen n)
  let proof ← dleqVRFSimProof F n d pkWord inputWord outputWord cWord
  let query := encDLEQHashQuery F
    { groupParameters := d, input := inputWord, publicKey := pkWord, output := outputWord,
      commitBase := proof.commitBase, commitInput := proof.commitInput }
  let challenge : DLEQVRFChallenge F :=
    { groupParameters := d, publicKey := pkWord, input := inputWord, output := outputWord, proof }
  let (guess, _) ←
    ((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run
      [(query, cWord)]
  return guess

private structure DLEQRunInput where
  secParam : ℕ
  challengeWord : List Bool
  programmedQuery : List Bool
  programmedReply : List Bool

private enc_structure encDLEQRunInput : DLEQRunInput where
  secParam : encUnary, challengeWord : encBits,
  programmedQuery : encBits, programmedReply : encBits

private theorem isPPTOn_run_dleqWordRO {chalLen : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsPPTOn encDLEQRunInput (encProd encBool (encMemoCache encBits encBits)) fun x =>
      ((A x.secParam x.challengeWord).runState (dleqWordRO (chalLen x.secParam))).run
        [(x.programmedQuery, x.programmedReply)] := by
  have hsample : IsPPTOn encDLEQRunInput encBits
      fun x => BitString.sampleList (chalLen x.secParam) :=
    (hchal.comp (by fun_prop : ComputableInPolyTime DLEQRunInput.secParam
      encDLEQRunInput encUnary)).sampleList
  obtain ⟨cS, dS, hlenS⟩ := hsample.length_le
  refine hA.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (entryEncoding := encProd encBits encBits)
    (prepare := fun x : DLEQRunInput => (x.secParam, x.challengeWord))
    (initial := fun x : DLEQRunInput => [(x.programmedQuery, x.programmedReply)])
    (entryBound := fun x query => 2 * query.length + cS * ((encDLEQRunInput x).length + 1) ^ dS + 1)
    (by fun_prop) ?_ (by fun_prop) (by growth_poly) ?_
  · exact IsPPTOn.memoize
      (compute := fun (p : DLEQRunInput × (Unit × List Bool) × List (List Bool × List Bool)) _ =>
        BitString.sampleList (chalLen p.1.secParam))
      (hsample.preprocess (prepare := Prod.fst) (by fun_prop))
      (by fun_prop) (by fun_prop)
  · intro x req cache result hresult
    rw [dleqWordRO, ProbComp.eval_memoize] at hresult
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hresult with
      ⟨_, heq⟩ | ⟨_, hval, heq⟩
    · exact Or.inl heq
    · have hlen := hlenS x result.1 hval
      exact Or.inr ⟨(req.2, result.1), heq, by enc_len at hlen ⊢⟩

private structure DLEQChalStage (F : PrimeOrderGroupFamily) where
  ddh : F.DDHInput
  cWord : List Bool

private enc_structure encDLEQChalStage (F : PrimeOrderGroupFamily) : DLEQChalStage F where
  ddh : F.encDDHInput, cWord : encBits

private def mkRunInput (F : PrimeOrderGroupFamily)
    (x : F.DDHInput) (cWord : List Bool) (proof : DLEQVRFProof) : DLEQRunInput :=
  let pkWord := F.encode x.groupParameters x.leftPublic
  let inputWord := F.encode x.groupParameters x.rightPublic
  let outputWord := F.encode x.groupParameters x.candidateShared
  let query := encDLEQHashQuery F
    { groupParameters := x.groupParameters, input := inputWord, publicKey := pkWord,
      output := outputWord, commitBase := proof.commitBase, commitInput := proof.commitInput }
  let challenge : DLEQVRFChallenge F :=
    { groupParameters := x.groupParameters, publicKey := pkWord, input := inputWord,
      output := outputWord, proof }
  { secParam := x.secParam, challengeWord := encDLEQVRFChallenge F challenge,
    programmedQuery := query, programmedReply := cWord }

attribute [local fun_prop] PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime

private theorem computableInPolyTime_mkRunInput (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : DLEQChalStage F × DLEQVRFProof => mkRunInput F p.1.ddh p.1.cWord p.2)
      (encProd (encDLEQChalStage F) encDLEQVRFProof) encDLEQRunInput := by
  have hquery : ComputableInPolyTime (fun p : DLEQChalStage F × DLEQVRFProof =>
      encDLEQHashQuery F ⟨p.1.ddh.groupParameters,
        F.encode p.1.ddh.groupParameters p.1.ddh.rightPublic,
        F.encode p.1.ddh.groupParameters p.1.ddh.leftPublic,
        F.encode p.1.ddh.groupParameters p.1.ddh.candidateShared,
        p.2.commitBase, p.2.commitInput⟩)
      (encProd (encDLEQChalStage F) encDLEQVRFProof) encBits :=
    (by fun_prop : ComputableInPolyTime _ _ (encDLEQHashQuery F)).encoding_comp
  have hchall : ComputableInPolyTime (fun p : DLEQChalStage F × DLEQVRFProof =>
      encDLEQVRFChallenge F ⟨p.1.ddh.groupParameters,
        F.encode p.1.ddh.groupParameters p.1.ddh.leftPublic,
        F.encode p.1.ddh.groupParameters p.1.ddh.rightPublic,
        F.encode p.1.ddh.groupParameters p.1.ddh.candidateShared, p.2⟩)
      (encProd (encDLEQChalStage F) encDLEQVRFProof) encBits :=
    (by fun_prop : ComputableInPolyTime _ _ (encDLEQVRFChallenge F)).encoding_comp
  exact encDLEQRunInput_mk_polyTime (by fun_prop) hchall hquery (by fun_prop)

private noncomputable def runDLEQWordRO (chalLen : ℕ → ℕ) (A : OracleDistinguisher)
    (r : DLEQRunInput) : ProbComp Bool :=
  Prod.fst <$>
    ((A r.secParam r.challengeWord).runState (dleqWordRO (chalLen r.secParam))).run
      [(r.programmedQuery, r.programmedReply)]

private theorem isPPTOn_simAndRun {F : PrimeOrderGroupFamily} {chalLen : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsPPTOn (encDLEQChalStage F) encBool (fun s => do
      let r ← (fun proof => mkRunInput F s.ddh s.cWord proof) <$>
        dleqVRFSimProof F s.ddh.secParam s.ddh.groupParameters
          (F.encode s.ddh.groupParameters s.ddh.leftPublic)
          (F.encode s.ddh.groupParameters s.ddh.rightPublic)
          (F.encode s.ddh.groupParameters s.ddh.candidateShared) s.cWord
      runDLEQWordRO chalLen A r) := by
  have hsim : IsPPTOn (encDLEQChalStage F) encDLEQVRFProof
      fun s => dleqVRFSimProof F s.ddh.secParam s.ddh.groupParameters
        (F.encode s.ddh.groupParameters s.ddh.leftPublic)
        (F.encode s.ddh.groupParameters s.ddh.rightPublic)
        (F.encode s.ddh.groupParameters s.ddh.candidateShared) s.cWord := by
    realize_ppt
  exact (hsim.map_with (computableInPolyTime_mkRunInput F)).bind
    ((isPPTOn_run_dleqWordRO hchal hA).map (by fun_prop))

/-- `dleqVRFToDDH` is uniform strict PPT whenever `chalLen` is unary-polytime and `A` is uniform
strict oracle-PPT. -/
theorem isPPT_dleqVRFToDDH {F : PrimeOrderGroupFamily} {chalLen : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    (dleqVRFToDDH F chalLen A).IsPPT := by
  have hchalStep : IsPPTOn F.encDDHInput (encDLEQChalStage F)
      fun x => (DLEQChalStage.mk x) <$> BitString.sampleList (chalLen x.secParam) := by
    realize_ppt
  refine (hchalStep.bind (isPPTOn_simAndRun hchal hA)).congr fun x => ?_
  simp only [dleqVRFToDDH, runDLEQWordRO, mkRunInput, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-! ### Concrete and asymptotic DDH pseudorandomness bounds -/

private noncomputable def proofContinuation (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (d : F.Desc) (pk u γ : F.Carrier d)
    (cWord : List Bool) (proof : DLEQVRFProof) : Game :=
  let pkWord := F.encode d pk
  let inputWord := F.encode d u
  let outputWord := F.encode d γ
  let query := encDLEQHashQuery F
    { groupParameters := d, input := inputWord, publicKey := pkWord, output := outputWord,
      commitBase := proof.commitBase, commitInput := proof.commitInput }
  let challenge : DLEQVRFChallenge F :=
    { groupParameters := d, publicKey := pkWord, input := inputWord, output := outputWord, proof }
  (ProbComp.eval
    (((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run
      [(query, cWord)])).map Prod.fst

private noncomputable def simContinuation (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (d : F.Desc) (pk u γ : F.Carrier d)
    (cWord : List Bool) (z : ZMod (F.order d)) : Game :=
  let c : ZMod (F.order d) := dleqChallenge F d cWord
  proofContinuation F chalLen A n d pk u γ cWord
    { commitBase := F.encode d (z • F.generator d - c • pk)
      commitInput := F.encode d (z • u - c • γ)
      response := z.val }

private theorem advantage_dleqVRFToDDH_realIdeal_le (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (d : F.Desc) (sk b : ZMod (F.order d)) (hb : b ≠ 0) :
    Game.advantage
      (ProbComp.eval (dleqVRFToDDH F chalLen A n d
        (sk • F.generator d) (b • F.generator d) ((sk * b) • F.generator d)))
      ((BitString.uniformList (chalLen n)).bind fun cWord =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun z =>
          simContinuation F chalLen A n d
            (sk • F.generator d) (b • F.generator d) ((sk * b) • F.generator d) cWord z) ≤
      (F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  let pk := sk • F.generator d
  let u := b • F.generator d
  let γ := (sk * b) • F.generator d
  simp only [dleqVRFToDDH, dleqVRFSimProof_eq_chooseSimProof, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun cWord => ?_
  let chosen (z : ZMod (F.order d)) : Game := proofContinuation F chalLen A n d pk u γ cWord
    (chooseSimProof F d (F.encode d pk) (F.encode d u) (F.encode d γ) cWord z.val)
  rw [PMF.bind_congr_on_support (ProbComp.eval (F.sampleExp n d)) _ (fun z0 => chosen z0)
    fun z0 hz0 => by simp only [chosen, proofContinuation, pk, u, γ,
      ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hz0), PMF.map, Function.comp_def]]
  refine (Game.advantage_triangle _ _ _).trans
    ((add_le_add (F.advantage_bind_sampleExp_le n d chosen) ?_).trans_eq (add_comm _ _))
  refine (Game.advantage_bind_uniformOfFintype_of_notMem_le
    {(dleqChallenge F d cWord : ZMod (F.order d)) * sk} chosen _ fun z hz => ?_).trans_eq
    (by simp [ZMod.card])
  have hgood : simProofNonzero F d (simProofAt F d (F.encode d pk) (F.encode d u)
      (F.encode d γ) (F.order d - dleqChallenge F d cWord % F.order d) z.val) = true := by
    rw [simProofNonzero_encode_iff, ZMod.natCast_zmod_val]
    have hzsub := sub_ne_zero.mpr (by simpa using hz)
    exact ⟨by simpa only [pk, mul_smul, sub_smul] using
        smul_ne_zero_of_ne_zero d hzsub (F.generator_ne_zero d),
      by simpa only [u, γ, mul_smul, sub_smul] using
        smul_ne_zero_of_ne_zero d hzsub (smul_ne_zero_of_ne_zero d hb (F.generator_ne_zero d))⟩
  simp only [chosen, simContinuation, chooseSimProof, hgood, ↓reduceIte]
  simp only [simProofAt, add_smul_sub_mod, ZMod.natCast_zmod_val, pk, u, γ]

private theorem realWordGameAt_eq (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (d : F.Desc) :
    ProbComp.eval (do
      let keyPair ← dleqVRFKeyGen F n d
      let inputExp ← F.sampleNonzeroExp n d
      let input := F.encode d ((inputExp : ZMod (F.order d)) • F.generator d)
      let (evalOut, cache) ←
        ((dleqVRFEval F chalLen n d keyPair.secretKey input).runState
          (dleqWordRO (chalLen n))).run []
      match evalOut with
      | none => return false
      | some evalOut =>
        let challenge : DLEQVRFChallenge F :=
          { groupParameters := d, publicKey := keyPair.publicKey, input,
            output := evalOut.output, proof := evalOut.proof }
        let (guess, _) ←
          ((A n (encDLEQVRFChallenge F challenge)).runState (dleqWordRO (chalLen n))).run cache
        return guess) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun sk =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r =>
            (BitString.uniformList (chalLen n)).bind fun cWord =>
              simContinuation F chalLen A n d
                ((sk : ZMod (F.order d)) • F.generator d)
                ((b : ZMod (F.order d)) • F.generator d)
                (((sk : ZMod (F.order d)) * (b : ZMod (F.order d))) • F.generator d)
                cWord ((r : ZMod (F.order d)) +
                  (dleqChallenge F d cWord : ZMod (F.order d)) * sk) := by
  simp only [dleqVRFKeyGen, rhl_inline]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk =>
    PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  obtain ⟨hsk1, hsklt⟩ := F.mem_support_sampleNonzeroExp n d hsk
  have hb0 := smul_ne_zero_of_ne_zero d
    (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hb) (F.generator_ne_zero d)
  simp only [dleqVRFEval, Nat.mod_eq_of_lt hsklt, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hsk1),
    beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne hb0), Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, rhl_inline, run_dleqWordRO, Cslib.memoize_of_none _ _ [] rfl, F.smul_encode,
    BitString.eval_sampleList]
  refine congrArg (PMF.bind _) (funext fun r =>
    PMF.bind_congr_on_support _ _ _ fun cWord hcWord => ?_)
  simp only [simContinuation, proofContinuation,
    List.take_of_length_le (BitString.length_of_mem_support_uniformList hcWord).le,
    add_smul, mul_smul, add_sub_cancel_right, PMF.map, Function.comp_def]
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]

private theorem advantage_dleqVRFRealWordGame_ddhRealGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) :
    Game.advantage (dleqVRFRealWordGame F setup chalLen A n)
      (F.ddhRealGame setup (dleqVRFToDDH F chalLen A) n) ≤
      4 / 2 ^ n + 5 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  rw [F.ddhRealGame_eq]
  refine F.advantage_bind_le_add_mul_expected_inv_order (setup n) (4 / 2 ^ n) 5 _ _ fun d _ => ?_
  rw [realWordGameAt_eq]
  simp only [ddhRealExperiment, rhl_inline, ProbComp.eval_uniform]
  let realStep (sk b r : ZMod (F.order d)) := (BitString.uniformList (chalLen n)).bind fun cWord =>
    simContinuation F chalLen A n d (sk • F.generator d) (b • F.generator d)
      ((sk * b) • F.generator d) cWord (r + (dleqChallenge F d cWord : ZMod (F.order d)) * sk)
  let real (sk b : ZMod (F.order d)) :=
    (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r => realStep sk b r
  let ddh (sk b : ZMod (F.order d)) := ProbComp.eval (dleqVRFToDDH F chalLen A n d
    (sk • F.generator d) (b • F.generator d) ((sk * b) • F.generator d))
  have hmid : Game.advantage ((PMF.uniformOfFintype _).bind fun sk =>
      (PMF.uniformOfFintype _).bind (real sk))
      ((PMF.uniformOfFintype _).bind fun sk => (PMF.uniformOfFintype _).bind (ddh sk)) ≤
      3 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
    peel_binds sk
    have h0 : _ ≤ (F.order d : ℝ≥0)⁻¹ :=
      (Game.advantage_bind_uniformOfFintype_of_notMem_le {0} (real sk)
        (fun b => if b = 0 then ddh sk 0 else real sk b) fun b hb => by
          simp [Finset.mem_singleton.not.mp hb]).trans_eq (by simp [ZMod.card])
    have hnz : Game.advantage ((PMF.uniformOfFintype _).bind fun b =>
        if b = 0 then ddh sk 0 else real sk b) ((PMF.uniformOfFintype _).bind (ddh sk)) ≤
        2 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
      peel_binds b
      by_cases hb : b = 0
      · simp [hb, ddh]
      · simp only [hb, ↓reduceIte, real]
        have h1 := F.advantage_bind_sampleNonzeroExp_le n d (realStep sk b)
        have h2 : Game.advantage ((PMF.uniformOfFintype _).bind (realStep sk b)) (ddh sk b) ≤
            (F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
          simp only [realStep, ddh]
          rw [PMF.bind_comm, Game.advantage_comm]
          simp_rw [PMF.uniformOfFintype_bind_add_right]
          exact advantage_dleqVRFToDDH_realIdeal_le F chalLen A n d sk b hb
        game_trans using [h1, h2]
    game_trans using [h0, hnz]
  game_trans using [F.advantage_bind_sampleNonzeroExp_pair_le n d real, hmid]

private theorem advantage_dleqVRFRandomWordGame_ddhRandomGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) :
    Game.advantage (dleqVRFRandomWordGame F setup chalLen A n)
      (F.ddhRandomGame setup (dleqVRFToDDH F chalLen A) n) ≤
      3 / 2 ^ n + 2 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  rw [F.ddhRandomGame_eq]
  refine F.advantage_bind_le_add_mul_expected_inv_order (setup n) (3 / 2 ^ n) 2 _ _ fun d _ => ?_
  let k (sk b rγ : ZMod (F.order d)) := ProbComp.eval (dleqVRFToDDH F chalLen A n d
    (sk • F.generator d) (b • F.generator d) (rγ • F.generator d))
  let r (sk b : ZMod (F.order d)) := (ProbComp.eval (F.sampleExp n d)).bind fun c => k sk b c
  have h1 := F.advantage_bind_sampleNonzeroExp_pair_le n d r
  have h2 : Game.advantage ((PMF.uniformOfFintype _).bind fun sk => (PMF.uniformOfFintype _).bind
      fun b => r sk b) ((PMF.uniformOfFintype _).bind fun sk => (PMF.uniformOfFintype _).bind
      fun b => (PMF.uniformOfFintype _).bind (k sk b)) ≤ 1 / 2 ^ n := by
    peel_binds sk b
    exact F.advantage_bind_sampleExp_le n d (k sk b)
  simpa only [dleqVRFKeyGen, dleqVRFToDDH, ddhRandomExperiment, k, r, F.smul_encode,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
    using (Game.advantage_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Concrete single-challenge, random-input, non-adaptive programmable-ROM DLEQ-VRF
pseudorandomness bound under DDH**: for every `OracleDistinguisher` `A` (even unbounded), its
advantage between `dleqVRFRealWordGame` and `dleqVRFRandomWordGame` is at most the DDH advantage of
the certified reduction `dleqVRFToDDH F chalLen A` plus `7 * expected_inv_order + 7 / 2 ^ n`
(accounting for nonzero fair-coin exponent sampling and non-identity proof simulation). -/
theorem advantage_dleqVRFRealWordGame_randomWordGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (chalLen : ℕ → ℕ) (A : OracleDistinguisher) (n : ℕ) :
    Game.advantage (dleqVRFRealWordGame F setup chalLen A n)
      (dleqVRFRandomWordGame F setup chalLen A n) ≤
    Game.advantage (F.ddhRealGame setup (dleqVRFToDDH F chalLen A) n)
      (F.ddhRandomGame setup (dleqVRFToDDH F chalLen A) n) +
      7 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 7 / 2 ^ n := by
  game_trans using [advantage_dleqVRFRealWordGame_ddhRealGame_le F setup chalLen A n, le_rfl,
    advantage_dleqVRFRandomWordGame_ddhRandomGame_le F setup chalLen A n]

/-- **Single-challenge, random-input, non-adaptive programmable-ROM DLEQ-VRF pseudorandomness
under DDH** (original asymptotic statement over `PrimeOrderGroupFamily`, scoped to a single random
non-identity group input with no evaluation oracle on other inputs, no pre-challenge random-oracle
queries, and no input-to-group hash): whenever `F.DDH setup` holds and `chalLen` is unary-polytime,
every uniform strict oracle-PPT distinguisher `A` has negligible advantage between
`dleqVRFRealWordGame` and `dleqVRFRandomWordGame`. -/
theorem dleqVRFWord_singleChallenge_pseudorandom_of_ddh {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {chalLen : ℕ → ℕ}
    (hDDH : F.DDH setup) (hchal : ComputableInPolyTime chalLen encUnary encUnary) :
    Game.Indistinguishable (dleqVRFRealWordGame F setup chalLen)
      (dleqVRFRandomWordGame F setup chalLen) (IsOraclePPT encBool) := by
  intro A hA
  have hddh := hDDH _ (isPPT_dleqVRFToDDH hchal hA)
  have hord := hDDH.negligible_expected_inv_order
  negligible using advantage_dleqVRFRealWordGame_randomWordGame_le F setup chalLen A

end Cslib.Crypto.Protocols.DLEQVRF
