/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.DiffieHellman.Static
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.Pairing.SOK.Concrete
import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.Security
import CslibFrontier.Crypto.Computational.Signcryption.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.Signcryption.Security
import CslibFrontier.Crypto.Protocols.TripartiteDH
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

/-!
# Pairing, Diffie-Hellman, IBE, and signcryption tests
-/

set_option linter.privateModule false

/-!
## Tests for Joux One-Round Tripartite Diffie–Hellman Key Exchange

Tests for `CslibFrontier.Crypto.Protocols.TripartiteDH` over the shared `ZMod p` pairing fixture
(`CslibFrontierTests.Crypto.PrimeFieldGroups`):

* Positive non-vacuity: uniform strict PPT execution (`isPPTOn_jouxExecutionProb`), poly-time
  cross-group validation (`computableInPolyTime_validAlicePair`), three-party validated agreement
  (`jouxKeyExchangeProb_correct`, `aliceDeriveKey`, `bobDeriveKey`, `carolDeriveKey`), and
  nonzero support invariants for `jouxExecution`, `jouxExecutionProb`, and `jouxIdealKey`.
* Active man-in-the-middle support witness: a concrete `ZMod 7` execution in
  `jouxMitmExecution` with valid nonzero shares where Alice and Carol derive `some 3`, Bob derives
  `some 2 ≠ some 3`, and the attacker recovers both keys.
* Negative and boundary checks: rejection (`none`, never `some 0`) on asymmetric Alice pairs
  `(α₀ • g₀, 0)` and `(2 • g₀, 3 • g₁)` (keeping Bob and Carol synchronized at `none` and failing
  2-party `toKeyExchangeOutcome` agreement), identity share injection, zero secret exponents, and
  the `q = 2` prime-order boundary.
-/
namespace CslibFrontierTests.Crypto.TripartiteDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.TripartiteDH Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal Cslib.Crypto.KeyExchange

/-- Symmetric modular-multiplication pairing function on encoded bitstrings for `testPairing`. -/
private def testPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric `ZMod p` pairing family over `primeFields` for testing non-vacuity and concrete
executions. -/
private noncomputable abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, PrimeOrderGroupFamily.self])
    testPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [testPairEncoded, primeFields, PrimeOrderGroupFamily.self, ofBits_bits,
        ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Prime order `5` parameters in `testPairing`. -/
private noncomputable abbrev d5 : primeFields.Desc := ⟨5, by decide⟩

/-- Prime order `7` parameters in `testPairing`. -/
private noncomputable abbrev d7 : primeFields.Desc := ⟨7, by decide⟩

/-- Constant setup selecting `ZMod 7`. -/
private noncomputable def setup7 (_n : ℕ) : PMF primeFields.Desc := PMF.pure d7

/-- Concrete `ZMod 7` validated three-party agreement matching `testPairing`, together with PPT,
poly-time `ValidAlicePair`, and correctness witnesses for `jouxKeyExchangeProb`. -/
private theorem joux_zmod7_agreement_and_ppt :
    let u₀ := (3 : ZMod 7) • testPairing.G₀.generator d7
    let u₁ := (3 : ZMod 7) • testPairing.G₁.generator d7
    let v₀ := (4 : ZMod 7) • testPairing.G₀.generator d7
    let w₁ := (5 : ZMod 7) • testPairing.G₁.generator d7
    ValidAlicePair testPairing d7 u₀ u₁ ∧
      aliceDeriveKey testPairing d7 (3 : ZMod 7) v₀ w₁ = some (4 : ZMod 7) ∧
      bobDeriveKey testPairing d7 (4 : ZMod 7) u₀ u₁ w₁ = some (4 : ZMod 7) ∧
      carolDeriveKey testPairing d7 (5 : ZMod 7) u₀ u₁ v₀ = some (4 : ZMod 7) ∧
      (jouxKeyExchangeProb testPairing setup7).Correct ∧
      IsPPTOn encUnary (encJouxOutcome testPairing)
        (fun n => jouxExecutionProb testPairing n d7) ∧
      ComputableInPolyTime
        (fun t : JouxTranscript testPairing =>
          decide (ValidAlicePair testPairing t.groupParameters t.aliceZero t.aliceOne))
        (encJouxTranscript testPairing) encBool := by
  have hval : ValidAlicePair testPairing d7
      ((3 : ZMod 7) • testPairing.G₀.generator d7)
      ((3 : ZMod 7) • testPairing.G₁.generator d7) :=
    (validAlicePair_smul_generator testPairing d7 (3 : ZMod 7)).mpr (by decide)
  have hA : aliceDeriveKey testPairing d7 (3 : ZMod 7)
      ((4 : ZMod 7) • testPairing.G₀.generator d7)
      ((5 : ZMod 7) • testPairing.G₁.generator d7) = some (4 : ZMod 7) := by
    rw [aliceDeriveKey_eq_some_iff]
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]; decide
  have hB : bobDeriveKey testPairing d7 (4 : ZMod 7)
      ((3 : ZMod 7) • testPairing.G₀.generator d7)
      ((3 : ZMod 7) • testPairing.G₁.generator d7)
      ((5 : ZMod 7) • testPairing.G₁.generator d7) = some (4 : ZMod 7) := by
    rw [bobDeriveKey_eq_some_iff]
    refine ⟨by decide, by decide, hval, ?_⟩
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]; decide
  have hC : carolDeriveKey testPairing d7 (5 : ZMod 7)
      ((3 : ZMod 7) • testPairing.G₀.generator d7)
      ((3 : ZMod 7) • testPairing.G₁.generator d7)
      ((4 : ZMod 7) • testPairing.G₀.generator d7) = some (4 : ZMod 7) := by
    rw [carolDeriveKey_eq_some_iff]
    refine ⟨by decide, by decide, hval, ?_⟩
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]; decide
  have hppt := isPPTOn_jouxExecutionProb testPairing (ComputableInPolyTime.id' (encIn := encUnary))
    (ComputableInPolyTime.const d7)
  have hchk : ComputableInPolyTime
      (fun t : JouxTranscript testPairing =>
        decide (ValidAlicePair testPairing t.groupParameters t.aliceZero t.aliceOne))
      (encJouxTranscript testPairing) encBool :=
    computableInPolyTime_validAlicePair testPairing
      (encJouxTranscript_groupParameters_polyTime testPairing (.id' (encIn := _)))
      (encJouxTranscript_aliceZero_polyTime testPairing (.id' (encIn := _)))
      (encJouxTranscript_aliceOne_polyTime testPairing (.id' (encIn := _)))
  exact ⟨hval, hA, hB, hC, jouxKeyExchangeProb_correct testPairing setup7, hppt, hchk⟩

/-- Concrete `ZMod 7` active MitM execution witness in `jouxMitmExecution testPairing d7`:
at nonzero unit exponents `(α, β, γ, α', β') = (2, 5, 3, 2, 4)`, Alice and Carol share transcript
`acT` and key `some 3`, honest Bob sees transcript `bobT` and key `some 2 ≠ some 3`, and the
attacker recovers both nonzero keys. -/
private theorem joux_mitm_support_witness :
    let acT : JouxTranscript testPairing :=
      ⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7,
        (4 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩
    let bobT : JouxTranscript testPairing :=
      ⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7,
        (5 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩
    let outcome : JouxMitmOutcome testPairing :=
      { aliceView := ⟨acT, some (3 : ZMod 7)⟩
        bobView := ⟨bobT, some (2 : ZMod 7)⟩
        carolView := ⟨acT, some (3 : ZMod 7)⟩
        adversaryACKey := some (3 : ZMod 7)
        adversaryBobKey := some (2 : ZMod 7) }
    outcome ∈ (jouxMitmExecution testPairing d7).support ∧
      outcome.aliceView.key = some (3 : ZMod 7) ∧
      outcome.bobView.key = some (2 : ZMod 7) ∧
      outcome.carolView.key = some (3 : ZMod 7) ∧
      outcome.adversaryACKey = outcome.aliceView.key ∧
      outcome.adversaryBobKey = outcome.bobView.key ∧
      outcome.aliceView.key ≠ outcome.bobView.key := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, by decide⟩
  simp only [jouxMitmExecution, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff,
    PMF.mem_support_uniformOfFintype, true_and]
  have hmk : ∀ k : ZMod 7, k ≠ 0 → ∃ u : (ZMod 7)ˣ, (u : ZMod 7) = k := fun k hk => by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact ⟨Units.mk0 k hk, Units.val_mk0 hk⟩
  obtain ⟨u2, hu2⟩ := hmk 2 (by decide)
  obtain ⟨u5, hu5⟩ := hmk 5 (by decide)
  obtain ⟨u3, hu3⟩ := hmk 3 (by decide)
  obtain ⟨u4, hu4⟩ := hmk 4 (by decide)
  refine ⟨u2, u5, u3, u2, u4, ?_⟩
  rw [hu2, hu3, hu4, hu5]
  have hA (a b c r : ZMod 7) (ha : a ≠ 0) (hb : b • testPairing.G₀.generator d7 ≠ 0)
      (hc : c • testPairing.G₁.generator d7 ≠ 0) (hr : a * b * c = r) :
      aliceDeriveKey testPairing d7 a (b • testPairing.G₀.generator d7)
          (c • testPairing.G₁.generator d7) = some r :=
    (aliceDeriveKey_eq_some_iff ..).mpr ⟨ha, hb, hc, by
      rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
      change (a * (b * c)) • (1 : ZMod 7) = r
      rw [smul_eq_mul, mul_one, ← mul_assoc]; exact hr⟩
  have hB (b a c r : ZMod 7) (hb : b ≠ 0) (ha : a ≠ 0)
      (hc : c • testPairing.G₁.generator d7 ≠ 0) (hr : b * a * c = r) :
      bobDeriveKey testPairing d7 b (a • testPairing.G₀.generator d7)
          (a • testPairing.G₁.generator d7) (c • testPairing.G₁.generator d7) = some r :=
    (bobDeriveKey_eq_some_iff ..).mpr ⟨hb, hc,
      (validAlicePair_smul_generator testPairing d7 a).mpr ha, by
      rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
      change (b * (a * c)) • (1 : ZMod 7) = r
      rw [smul_eq_mul, mul_one, ← mul_assoc]; exact hr⟩
  have hC : carolDeriveKey testPairing d7 (3 : ZMod 7)
      ((2 : ZMod 7) • testPairing.G₀.generator d7) ((2 : ZMod 7) • testPairing.G₁.generator d7)
      ((4 : ZMod 7) • testPairing.G₀.generator d7) = some (3 : ZMod 7) :=
    (carolDeriveKey_eq_some_iff ..).mpr ⟨by decide, by decide,
      (validAlicePair_smul_generator testPairing d7 (2 : ZMod 7)).mpr (by decide), by
      rw [testPairing.pair_smul_generator_smul_generator, smul_smul]; decide⟩
  rw [hC, hB 4 2 3 3 (by decide) (by decide) (by decide) (by decide),
    hA 2 5 3 2 (by decide) (by decide) (by decide) (by decide)]
  exact congrArg₂
    (fun (kA kB : Option (ZMod 7)) => ({
      aliceView := ⟨⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7, (4 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩, kA⟩
      bobView := ⟨⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7, (5 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩, kB⟩
      carolView := ⟨⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7, (4 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩, some (3 : ZMod 7)⟩
      adversaryACKey := some (3 : ZMod 7)
      adversaryBobKey := some (2 : ZMod 7) } : JouxMitmOutcome testPairing))
    (hA 2 4 3 3 (by decide) (by decide) (by decide) (by decide)).symm
    (hB 5 2 3 2 (by decide) (by decide) (by decide) (by decide)).symm

/-- Universal nonzero-support and anti-collapse regression across every `PairingGroupFamily`:
honest `jouxExecution` and `jouxExecutionProb` outcomes always have valid transcripts, equal
non-identity `some` keys (never `none` or `some 0`), and `jouxIdealKey` excludes both `none` and
`some 0` while placing `some 2` in support on `ZMod 5`. -/
example (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    let t5 : JouxTranscript testPairing := ⟨d5, 2, 2, 3, 4⟩
    (∀ out ∈ (jouxExecution P d).support,
        out.transcript.IsValid ∧ out.aliceKey = out.bobKey ∧ out.bobKey = out.carolKey ∧
          out.aliceKey ≠ none ∧ out.aliceKey ≠ some 0) ∧
      (∀ out ∈ (ProbComp.eval (jouxExecutionProb P n d)).support,
        out.transcript.IsValid ∧ out.aliceKey = out.bobKey ∧ out.bobKey = out.carolKey ∧
          out.aliceKey ≠ none ∧ out.aliceKey ≠ some 0) ∧
      (∀ t : JouxTranscript P,
        (none : JouxKey P t) ∉ (jouxIdealKey P t).support ∧
          (some 0 : JouxKey P t) ∉ (jouxIdealKey P t).support) ∧
      some (2 : ZMod 5) ∈ (jouxIdealKey testPairing t5).support := by
  refine ⟨fun out hout => ?_, fun out hout => ?_, fun t => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨hv, hAB, hBC, k, hk, hk0⟩ := jouxExecution_support_valid P hout
    exact ⟨hv, hAB, hBC, by simp [hk], fun h0 => hk0 (Option.some.inj (hk.symm.trans h0))⟩
  · obtain ⟨hv, hAB, hBC, k, hk, hk0⟩ := jouxExecutionProb_support_valid P hout
    exact ⟨hv, hAB, hBC, by simp [hk], fun h0 => hk0 (Option.some.inj (hk.symm.trans h0))⟩
  · intro h
    obtain ⟨_, hEq, _⟩ := (mem_support_jouxIdealKey_iff P).mp h
    exact nomatch hEq
  · intro h
    obtain ⟨_, hEq, hk0⟩ := (mem_support_jouxIdealKey_iff P).mp h
    exact hk0 (Option.some.inj hEq).symm
  · exact (mem_support_jouxIdealKey_iff testPairing).mpr ⟨2, rfl, by decide⟩

/-- Negative witness blocking asymmetric Alice share desync and identity-share injection across
every `PairingGroupFamily` and concretely on `ZMod 5`: `(u₀, 0)` and nonzero mismatched
`(2 • g₀, 3 • g₁)` fail `ValidAlicePair` and cause Bob and Carol to abort together with `none`
(also failing 2-party `toKeyExchangeOutcome` agreement against Alice), and injecting `0` for any
peer share or secret exponent yields `none`. -/
example (P : PairingGroupFamily) (d : P.G₀.Desc) (α β γ : (ZMod (P.G₀.order d))ˣ) :
    let a : ZMod (P.G₀.order d) := α
    let b : ZMod (P.G₀.order d) := β
    let c : ZMod (P.G₀.order d) := γ
    let u₀ := a • P.G₀.generator d
    let v₀ := b • P.G₀.generator d
    let w₁ := c • P.G₁.generator d
    let desyncOutcome : JouxOutcome P :=
      { transcript := ⟨d, u₀, 0, v₀, w₁⟩
        aliceKey := aliceDeriveKey P d a v₀ w₁
        bobKey := bobDeriveKey P d b u₀ 0 w₁
        carolKey := carolDeriveKey P d c u₀ 0 v₀ }
    ¬ ValidAlicePair P d u₀ 0 ∧
      desyncOutcome.bobKey = none ∧
      desyncOutcome.carolKey = none ∧
      desyncOutcome.toKeyExchangeOutcome.aliceKey ≠ desyncOutcome.toKeyExchangeOutcome.bobKey ∧
      aliceDeriveKey P d a 0 w₁ = none ∧
      aliceDeriveKey P d a v₀ 0 = none ∧
      aliceDeriveKey P d 0 v₀ w₁ = none ∧
      bobDeriveKey P d b u₀ (a • P.G₁.generator d) 0 = none ∧
      carolDeriveKey P d c u₀ (a • P.G₁.generator d) 0 = none ∧
      ¬ ValidAlicePair testPairing d5 (2 : ZMod 5) (3 : ZMod 5) ∧
      bobDeriveKey testPairing d5 (4 : ZMod 5) (2 : ZMod 5) (3 : ZMod 5) (4 : ZMod 5) = none ∧
      carolDeriveKey testPairing d5 (4 : ZMod 5) (2 : ZMod 5) (3 : ZMod 5) (4 : ZMod 5) = none := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnv : ¬ ValidAlicePair P d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d) 0 :=
    fun h => h.2.1 rfl
  have hA : aliceDeriveKey P d α ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
      ((γ : ZMod (P.G₀.order d)) • P.G₁.generator d) =
      some ((α : ZMod (P.G₀.order d)) •
        P.pair d ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
          ((γ : ZMod (P.G₀.order d)) • P.G₁.generator d)) :=
    (aliceDeriveKey_eq_some_iff ..).mpr ⟨α.ne_zero,
      smul_ne_zero β.ne_zero (P.G₀.generator_ne_zero d),
      smul_ne_zero γ.ne_zero (P.G₁.generator_ne_zero d), rfl⟩
  have hB : bobDeriveKey P d β ((α : ZMod (P.G₀.order d)) • P.G₀.generator d) 0
      ((γ : ZMod (P.G₀.order d)) • P.G₁.generator d) = none := by
    simp only [bobDeriveKey, hnv, and_false, ↓reduceIte]
  have hC : carolDeriveKey P d γ ((α : ZMod (P.G₀.order d)) • P.G₀.generator d) 0
      ((β : ZMod (P.G₀.order d)) • P.G₀.generator d) = none := by
    simp only [carolDeriveKey, hnv, and_false, ↓reduceIte]
  have h5 : ¬ ValidAlicePair testPairing d5 (2 : ZMod 5) (3 : ZMod 5) := by
    rintro ⟨-, -, hpair⟩
    have hbad : (2 : ZMod 5) * 1 = (1 : ZMod 5) * 3 := by
      simpa only [testPairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply,
        primeFields, PrimeOrderGroupFamily.self] using hpair
    exact absurd hbad (by decide)
  refine ⟨hnv, hB, hC, ?_, by simp [aliceDeriveKey], by simp [aliceDeriveKey],
    by simp [aliceDeriveKey], by simp [bobDeriveKey], by simp [carolDeriveKey],
    h5, by simp [bobDeriveKey, h5], by simp [carolDeriveKey, h5]⟩
  simp only [JouxOutcome.toKeyExchangeOutcome, hA, hB, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Prime-order-`2` boundary witness: on `ZMod 2`, `(ZMod 2)ˣ = {1}` is a singleton, so
`jouxKeyExchange` and `jouxKeyExchangeProb` satisfy `EavSecureForTarget` with advantage `0` while
`DecisionBDH` fails via `DecisionBDH.negligible_inv_order`. -/
example :
    let d2 : PrimeFieldGroups.PrimeDesc := ⟨2, Nat.prime_two⟩
    (jouxKeyExchange testPairing fun _ => PMF.pure d2).EavSecureForTarget
        (encJouxTranscript testPairing) (encJouxKey testPairing)
        (fun _ => jouxIdealKey testPairing) ∧
      (jouxKeyExchangeProb testPairing fun _ => PMF.pure d2).EavSecureForTarget
        (encJouxTranscript testPairing) (encJouxKey testPairing)
        (fun _ => jouxIdealKey testPairing) ∧
      ¬ testPairing.DecisionBDH (fun _ => PMF.pure d2) := by
  let d2 : PrimeFieldGroups.PrimeDesc := ⟨2, Nat.prime_two⟩
  have hunif : PMF.uniformOfFintype (ZMod (testPairing.G₀.order d2))ˣ = PMF.pure 1 := by
    have huniq : ∀ u : (ZMod 2)ˣ, u = 1 := fun u => by decide +revert
    rw [← PMF.bind_pure (PMF.uniformOfFintype _)]
    exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure 1) fun u _ =>
      congrArg PMF.pure (huniq u)).trans (PMF.bind_const _ _)
  have hsamp (n : ℕ) :
      ProbComp.eval (testPairing.G₀.sampleNonzeroExp n d2) = PMF.pure 1 := by
    rw [← PMF.bind_pure (ProbComp.eval (testPairing.G₀.sampleNonzeroExp n d2))]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure 1) fun r hr => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨h1, hlt⟩ := testPairing.G₀.mem_support_sampleNonzeroExp n d2 hr
    exact congrArg PMF.pure (by change r < 2 at hlt; omega)
  have hA1 : aliceDeriveKey testPairing d2 (1 : ZMod 2)
      ((1 : ZMod 2) • testPairing.G₀.generator d2)
      ((1 : ZMod 2) • testPairing.G₁.generator d2) =
      some ((1 : ZMod 2) • testPairing.GT.generator d2) :=
    (aliceDeriveKey_eq_some_iff ..).mpr ⟨by decide, by decide, by decide,
      by rw [testPairing.pair_smul_generator_smul_generator, smul_smul]; decide⟩
  refine ⟨fun adv _ => negligible_of_le negligible_one_div_two_pow fun n => ?_,
    fun adv _ => negligible_of_le negligible_one_div_two_pow fun n => ?_, fun hDBDH => ?_⟩
  · have hEq : (jouxKeyExchange testPairing fun _ => PMF.pure d2).realGame adv n =
        (jouxKeyExchange testPairing fun _ => PMF.pure d2).idealGame
          (fun _ => jouxIdealKey testPairing) adv n := by
      simp only [KeyExchange.realGame, KeyExchange.idealGame, Game.withSetup, KeyExchange.realView,
        KeyExchange.idealView, jouxKeyExchange, jouxExecution, jouxIdealKey,
        JouxOutcome.toKeyExchangeOutcome, pmf_norm, hunif, Units.val_one, hA1]
    rw [hEq, Game.advantage_self]; exact zero_le
  · have hEq : (jouxKeyExchangeProb testPairing fun _ => PMF.pure d2).realGame adv n =
        (jouxKeyExchangeProb testPairing fun _ => PMF.pure d2).idealGame
          (fun _ => jouxIdealKey testPairing) adv n := by
      simp only [KeyExchange.realGame, KeyExchange.idealGame, Game.withSetup, KeyExchange.realView,
        KeyExchange.idealView, jouxKeyExchangeProb, jouxExecutionProb, jouxIdealKey,
        JouxOutcome.toKeyExchangeOutcome, pmf_norm, hsamp, hunif, Nat.cast_one, Units.val_one, hA1]
    rw [hEq, Game.advantage_self]; exact zero_le
  · exact not_negligible_const (c := ((2 : ℕ) : ℝ≥0)⁻¹) (by norm_num) hDBDH.negligible_inv_order

end CslibFrontierTests.Crypto.TripartiteDH

/-!
## Sakai–Kasahara identity-based encryption: checked instances

Non-vacuous concrete evaluations for
`Cslib.Crypto.SakaiKasaharaIBE` over prime order `ZMod 7` with multiplication as the bilinear
pairing:

1. **Positive prime-order regime (`ZMod 7`):** `DecidableEq` on `Ciphertext`, concrete `encrypt`
   output (`ct7 = ⟨5, 0⟩`), extracted key `extractKey 2 4 = 6`, exhaustive `decrypt`/`encrypt`
   completeness across all `(r, m)` at `(s = 2, id = 4)`, and exhaustive identity key uniqueness
   on `(s = 2, id = 4)`.
2. **Negative and degenerate boundaries:** forbidden identity `id = -2 = 5` (`u = 0` for all `r`,
   no key `sk : ZMod 7` decrypts or matches the pairing equation), wrong-identity failure,
   tampered `u`/`v` rejection, and `zeroPairing7` losing nondegeneracy and identity binding.
-/

section

namespace CslibFrontierTests.Crypto.SakaiKasaharaIBE

open Cslib.Crypto.SakaiKasaharaIBE

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Positive Prime-Order Regime (`ZMod 7`) -/

/-- Pairing parameters over `ZMod 7` with `g₁ = 1`, `g₂ = 3`, and multiplication as pairing. -/
def skParams7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Concrete ciphertext encrypting `m = 5` under master secret `2` to `id = 4` with `r = 3`. -/
def ct7 : Ciphertext (ZMod 7) (ZMod 7) :=
  skParams7.encrypt (skParams7.mpk 2) 4 3 5

private theorem extractKey7_eq (s id k : ZMod 7) (hk : (s + id) * k = 1) :
    skParams7.extractKey s id = k := by
  have hne : s + id ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hk
    exact absurd hk (by decide)
  have hinv : (s + id)⁻¹ = k :=
    mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hk])
  dsimp only [Params.extractKey, skParams7]
  rw [hinv, smul_eq_mul, mul_one]

/-- Concrete `encrypt` output (`DecidableEq` on `Ciphertext`), extracted key `6`, and decryption
across all `(r, m)` at `(s = 2, id = 4)`. -/
example :
    ct7 = ⟨5, 0⟩ ∧ ct7 ≠ ⟨5, 1⟩ ∧ skParams7.extractKey 2 4 = 6 ∧
      ∀ r m : ZMod 7,
        skParams7.decrypt (skParams7.extractKey 2 4)
          (skParams7.encrypt (skParams7.mpk 2) 4 r m) = m := by
  refine ⟨by decide, by decide, extractKey7_eq 2 4 6 (by decide), ?_⟩
  rw [extractKey7_eq 2 4 6 (by decide)]
  decide

/-- Exhaustive pairing characterization of `extractKey 2 4` on `ZMod 7`. -/
example :
    ∀ sk : ZMod 7,
      skParams7.pair sk (skParams7.mpk 2 + 4 • skParams7.g₂) =
          skParams7.pair skParams7.g₁ skParams7.g₂ ↔
        sk = skParams7.extractKey 2 4 := by
  rw [extractKey7_eq 2 4 6 (by decide)]
  decide

/-! ### 2. Negative and Degenerate Boundaries -/

/-- Forbidden identity `id = -2 = 5`: `ct.u` collapses to `0` for every `r`, no key `sk`
decrypts `r = 3` back to `5`, and no `sk` satisfies the identity pairing equation. -/
example :
    (∀ r : ZMod 7, (skParams7.encrypt (skParams7.mpk 2) 5 r 5).u = 0) ∧
      (∀ sk : ZMod 7, skParams7.decrypt sk (skParams7.encrypt (skParams7.mpk 2) 5 3 5) ≠ 5) ∧
      ¬ ∃ sk : ZMod 7,
          skParams7.pair sk (skParams7.mpk 2 + 5 • skParams7.g₂) =
            skParams7.pair skParams7.g₁ skParams7.g₂ := by
  decide

/-- Wrong-identity key failure for every valid key `id' ≠ 4` (`2 + id' ≠ 0`) and tampered
`u` / `v` rejection. -/
example :
    (∀ id' k' : ZMod 7, id' ≠ 4 → (2 + id') * k' = 1 →
        k' = skParams7.extractKey 2 id' ∧ skParams7.decrypt k' ct7 ≠ 5) ∧
      skParams7.decrypt (skParams7.extractKey 2 4) ⟨6, ct7.v⟩ ≠ 5 ∧
      skParams7.decrypt (skParams7.extractKey 2 4) ⟨ct7.u, 6⟩ ≠ 5 := by
  rw [extractKey7_eq 2 4 6 (by decide)]
  refine ⟨fun id' k' hne hk => ⟨(extractKey7_eq 2 id' k' hk).symm, ?_⟩,
    by decide, by decide⟩
  revert id' k' hne hk
  decide

/-- `skParams7` with the zero pairing. -/
private def zeroPairing7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { skParams7 with pair := 0 }

/-- With the zero pairing, nondegeneracy at `g₂` fails and wrong identity `1 ≠ 4` still decrypts
the ciphertext for `id = 4` back to `5`. -/
example :
    ¬ (∀ u : ZMod 7, zeroPairing7.pair u zeroPairing7.g₂ = 0 → u = 0) ∧
      zeroPairing7.decrypt (zeroPairing7.extractKey 2 1)
        (zeroPairing7.encrypt (zeroPairing7.mpk 2) 4 3 5) = 5 := by
  decide

/-! ### 3. Word-level `Scheme` / `Security` Checks -/

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing
open scoped NNReal

/-- Concrete word-level `skExtract`, `skEncryptWord`, and `skDecrypt` checks on
`biDecodablePrimePairing` at `d7`: honest extraction `(2 + 3)⁻¹ * 3 = 2` and decryption round-trip
(`m = 5`), plus rejection of forbidden identity `4 + 3 ≡ 0`, zero master key `s = 0` at `id = 0`,
non-canonical `idTag = 10`, zero randomness `rNat = 0`, and identity `pk.g₁Word = 0`. -/
example :
    skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 3 = some (2 : ℕ).bits ∧
      skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 4⟩ 3 = none ∧
      skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 0⟩ 0 = none ∧
      skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 10 = none ∧
      let pk := (skKeyGenPair biDecodablePrimePairing.toPairingGroupFamily d7 3 2).1
      let pkForb := (skKeyGenPair biDecodablePrimePairing.toPairingGroupFamily d7 3 4).1
      let pkZeroG1 : PublicKey biDecodablePrimePairing.toPairingGroupFamily :=
        ⟨d7, biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7), pk.pkWord⟩
      let mWord := biDecodablePrimePairing.GT.encode d7 (5 : ZMod 7)
      skEncryptWord biDecodablePrimePairing pkForb 3 4 mWord = none ∧
      skEncryptWord biDecodablePrimePairing pk 10 4 mWord = none ∧
      skEncryptWord biDecodablePrimePairing pk 3 0 mWord = none ∧
      skEncryptWord biDecodablePrimePairing pkZeroG1 3 4 mWord = none ∧
      (skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 3).bind
        (fun skWord => (skEncryptWord biDecodablePrimePairing pk 3 4 mWord).bind
          (skDecrypt biDecodablePrimePairing pk skWord)) = some mWord := by
  have hex := skExtract_eq_encode biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : (3 : ZMod 7) * ((2 : ZMod 7) + 3) = 1 := by decide
  have hc : ((2 : ZMod 7) + 3) ≠ 0 := by decide
  have hinv : ((2 : ZMod 7) + 3)⁻¹ = 3 := by
    rw [← one_mul ((2 : ZMod 7) + 3)⁻¹, ← h1, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  have hexVal : skExtract biDecodablePrimePairing.toPairingGroupFamily ⟨d7, 3, 2⟩ 3 =
      some (2 : ℕ).bits := by
    rw [hex]
    congr 1
    change PrimeFieldGroups.primeFields.encode d7
      (((2 : ZMod 7) + 3)⁻¹ * 3 • (1 : ZMod 7)) = (2 : ℕ).bits
    rw [smul_eq_mul, mul_one, mul_comm, hinv]
    decide
  refine ⟨hexVal, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [skEncryptWord_eq_none_iff]
    rintro ⟨-, -, -, -, -, -, -, hbase⟩
    apply hbase
    change PrimeFieldGroups.primeFields.add (d7,
        PrimeFieldGroups.primeFields.smul (d7, 4,
          PrimeFieldGroups.primeFields.encode d7 (1 : ZMod 7)),
        PrimeFieldGroups.primeFields.smul (d7, 3,
          PrimeFieldGroups.primeFields.encode d7 (1 : ZMod 7))) =
      PrimeFieldGroups.primeFields.encode d7 (0 : ZMod 7)
    rw [PrimeFieldGroups.primeFields.smul_encode, PrimeFieldGroups.primeFields.smul_encode,
      PrimeFieldGroups.primeFields.add_encode]
    exact congrArg (PrimeFieldGroups.primeFields.encode d7) (by decide)
  · rw [skEncryptWord_eq_none_iff]
    rintro ⟨-, -, -, -, hid, -⟩
    exact absurd hid (by decide)
  · rw [skEncryptWord_eq_none_iff]
    rintro ⟨-, -, -, -, -, hr0, -⟩
    exact absurd hr0 (by decide)
  · rw [skEncryptWord_eq_none_iff]
    rintro ⟨-, hg0, -⟩
    exact hg0 rfl
  · have hpk : (skKeyGenPair biDecodablePrimePairing.toPairingGroupFamily d7 3 2).1 =
        { desc := d7,
          g₁Word := biDecodablePrimePairing.G₀.encode d7
            ((3 : ZMod d7.val) • biDecodablePrimePairing.G₀.generator d7),
          pkWord := biDecodablePrimePairing.G₁.encode d7
            ((2 : ZMod d7.val) • biDecodablePrimePairing.G₁.generator d7) } := by
      unfold skKeyGenPair
      rw [biDecodablePrimePairing.G₀.smul_encode, biDecodablePrimePairing.G₁.smul_encode]
      simp only [Nat.cast_ofNat]
    have hdec := skDecrypt_skEncryptWord biDecodablePrimePairing d7 (β := (3 : ZMod 7))
      (by decide) (s := (2 : ZMod 7)) (by decide) (idTag := 3) (rNat := 4)
      (by decide) (by decide) (by decide) (5 : ZMod 7) hc
    simp only [Nat.cast_ofNat] at hdec hex
    dsimp only
    rw [hex, Option.bind_some, hpk]
    exact hdec

/-- Cofactor-2 regression (decrypt): on the shared `cofactor2PairingFamily`, `skDecrypt` rejects
order-2 torsion ciphertexts (`cofactor2TorsionWord`), zero-header ciphertexts, shifted non-subgroup
ciphertexts (`cofactor2ShiftedWord`), and torsion or zero secret keys, while recovering the
plaintext on honest keys and ciphertexts. -/
example (d : Cofactor2OddPrime)
    (pk : PublicKey cofactor2PairingFamily.toPairingGroupFamily)
    (skWord vWord : List Bool) (u m : ZMod d.val) (mPk : ZMod pk.desc.val) :
    let ctTorsion : CiphertextWord :=
      ⟨cofactor2TorsionWord pk.desc, cofactor2PairingFamily.GT.encode pk.desc mPk⟩
    let ctZero : CiphertextWord :=
      ⟨cofactor2PairingFamily.G₁.encode pk.desc (0 : ZMod pk.desc.val), vWord⟩
    let ctShifted : CiphertextWord := ⟨cofactor2ShiftedWord d u, vWord⟩
    let pkHonest := (skKeyGenPair cofactor2PairingFamily.toPairingGroupFamily d 1 1).1
    let ctHonest : CiphertextWord := ⟨cofactor2PairingFamily.G₁.encode d u, vWord⟩
    skDecrypt cofactor2PairingFamily pk skWord ctTorsion = none ∧
      skDecrypt cofactor2PairingFamily pk skWord ctZero = none ∧
      skDecrypt cofactor2PairingFamily pkHonest skWord ctShifted = none ∧
      ctShifted ≠ ctHonest ∧
      skDecrypt cofactor2PairingFamily pkHonest (cofactor2TorsionWord d) ctHonest = none ∧
      skDecrypt cofactor2PairingFamily pkHonest
        (cofactor2PairingFamily.G₀.encode d (0 : ZMod d.val)) ctHonest = none ∧
      (skExtract cofactor2PairingFamily.toPairingGroupFamily ⟨d, 1, 1⟩ 1).bind
        (fun skH => (skEncryptWord cofactor2PairingFamily pkHonest 1 1
          (cofactor2PairingFamily.GT.encode d m)).bind
          (skDecrypt cofactor2PairingFamily pkHonest skH)) =
        some (cofactor2PairingFamily.GT.encode d m) := by
  have hgt2 := d.property.2
  have htor := cofactor2TorsionWord_spec pk.desc
  have htor0 : cofactor2PairingFamily.isElem₀ (d, cofactor2TorsionWord d) = false :=
    (cofactor2TorsionWord_spec d).2
  have hsh := cofactor2ShiftedWord_spec d u
  have h1lt : 1 < cofactor2PairingFamily.G₀.order d := by
    change 1 < d.val
    omega
  have h1ne : (1 : ZMod d.val) ≠ 0 := by
    have : Fact d.val.Prime := ⟨d.property.1⟩
    exact one_ne_zero
  have h2ne : ((2 : ℕ) : ZMod d.val) ≠ 0 := by
    intro h2
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 d.val).mp h2)
    omega
  have h11ne : (1 : ZMod d.val) + (1 : ZMod d.val) ≠ 0 := by
    simpa [one_add_one_eq_two] using h2ne
  refine ⟨?_, ?_, ?_, fun h => hsh.1 (congrArg CiphertextWord.uWord h), ?_, ?_, ?_⟩
  · rw [skDecrypt_eq_none_iff]
    rintro ⟨-, -, -, -, -, -, hct1, -⟩
    exact Bool.noConfusion (hct1.symm.trans htor.2)
  · rw [skDecrypt_eq_none_iff]
    rintro ⟨-, -, -, -, -, -, -, hct0⟩
    exact hct0 rfl
  · rw [skDecrypt_eq_none_iff]
    rintro ⟨-, -, -, -, -, -, hct1, -⟩
    exact Bool.noConfusion (hct1.symm.trans hsh.2)
  · rw [skDecrypt_eq_none_iff]
    rintro ⟨-, -, -, -, hsk0, -⟩
    exact Bool.noConfusion (hsk0.symm.trans htor0)
  · rw [skDecrypt_eq_none_iff]
    rintro ⟨-, -, -, -, -, hskne, -⟩
    exact hskne rfl
  · have hex := skExtract_eq_encode cofactor2PairingFamily.toPairingGroupFamily ⟨d, 1, 1⟩ 1
      Nat.zero_lt_one h1lt Nat.zero_lt_one h1lt h1lt h2ne
    have hpk : (skKeyGenPair cofactor2PairingFamily.toPairingGroupFamily d 1 1).1 =
        { desc := d,
          g₁Word := cofactor2PairingFamily.G₀.encode d
            ((1 : ZMod d.val) • cofactor2PairingFamily.G₀.generator d),
          pkWord := cofactor2PairingFamily.G₁.encode d
            ((1 : ZMod d.val) • cofactor2PairingFamily.G₁.generator d) } := by
      unfold skKeyGenPair
      rw [cofactor2PairingFamily.G₀.smul_encode, cofactor2PairingFamily.G₁.smul_encode]
      simp only [Nat.cast_one]
    have hdec := skDecrypt_skEncryptWord cofactor2PairingFamily d h1ne (s := (1 : ZMod d.val)) h1ne
      (idTag := 1) (rNat := 1) h1lt Nat.zero_lt_one h1lt m (by simpa using h11ne)
    simp only [Nat.cast_one] at hex hdec
    dsimp only
    rw [hex, Option.bind_some, hpk]
    exact hdec

/-- Cofactor-2 regression (encrypt): on `cofactor2PairingFamily`, `skEncryptWord` rejects torsion
`pk.g₁Word = cofactor2TorsionWord d`, identity `pk.g₁Word = 0`, torsion `pk.pkWord`, and shifted
non-subgroup `pk.pkWord = cofactor2ShiftedWord d s`. -/
example (d : Cofactor2OddPrime)
    (pkWord mWord : List Bool) (s : ZMod d.val) (idTag rNat : ℕ) :
    let pkTorsionG1 : PublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2TorsionWord d, pkWord⟩
    let pkZeroG1 : PublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2PairingFamily.G₀.encode d (0 : ZMod d.val), pkWord⟩
    let pkTorsionPK : PublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2PairingFamily.G₀.encode d (1 : ZMod d.val), cofactor2TorsionWord d⟩
    let pkShiftedPK : PublicKey cofactor2PairingFamily.toPairingGroupFamily :=
      ⟨d, cofactor2PairingFamily.G₀.encode d (1 : ZMod d.val), cofactor2ShiftedWord d s⟩
    skEncryptWord cofactor2PairingFamily pkTorsionG1 idTag rNat mWord = none ∧
      skEncryptWord cofactor2PairingFamily pkZeroG1 idTag rNat mWord = none ∧
      skEncryptWord cofactor2PairingFamily pkTorsionPK idTag rNat mWord = none ∧
      skEncryptWord cofactor2PairingFamily pkShiftedPK idTag rNat mWord = none := by
  have htor := cofactor2TorsionWord_spec d
  have htor0 : cofactor2PairingFamily.isElem₀ (d, cofactor2TorsionWord d) = false := htor.2
  have hsh := cofactor2ShiftedWord_spec d s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact Bool.noConfusion (h.1.symm.trans htor0)
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact h.2.1 rfl
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact Bool.noConfusion (h.2.2.1.symm.trans htor.2)
  · rw [skEncryptWord_eq_none_iff]
    intro h
    exact Bool.noConfusion (h.2.2.1.symm.trans hsh.2)

/-- Universal non-canonical `idTag` and degenerate-key regression across every
`BiDecodablePairingGroupFamily`: `idTag + k * q` (`k ≥ 1`) is rejected by both `skExtract` and
`skEncryptWord`, zero-key extraction at `(sNat = 0, idTag = 0)` and `βNat = 0` is rejected, and
`rNat = 0` encryption is rejected. -/
example (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (βNat sNat idTag k rNat : ℕ)
    (hk : 1 ≤ k) (mWord : List Bool) :
    let q := P.G₀.order d
    let pair := skKeyGenPair P.toPairingGroupFamily d βNat sNat
    idTag + k * q ≠ idTag ∧
      skExtract P.toPairingGroupFamily pair.2 (idTag + k * q) = none ∧
      skEncryptWord P pair.1 (idTag + k * q) rNat mWord = none ∧
      skExtract P.toPairingGroupFamily ⟨d, βNat, 0⟩ 0 = none ∧
      skEncryptWord P (skKeyGenPair P.toPairingGroupFamily d βNat 0).1 0 rNat mWord = none ∧
      skExtract P.toPairingGroupFamily ⟨d, 0, sNat⟩ idTag = none ∧
      skEncryptWord P pair.1 idTag 0 mWord = none := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hge : P.G₀.order d ≤ idTag + k * P.G₀.order d := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [skExtract_eq_none_iff]
    rintro ⟨-, -, -, -, hid, -⟩
    exact Nat.not_lt_of_ge hge hid
  · rw [skEncryptWord_eq_none_iff]
    rintro ⟨-, -, -, -, hid, -⟩
    exact Nat.not_lt_of_ge hge hid
  · rw [skExtract_eq_none_iff]
    rintro ⟨-, -, hs0, -⟩
    exact Nat.lt_irrefl 0 hs0
  · rw [skEncryptWord_eq_none_iff]
    rintro ⟨-, -, -, hpk0, -⟩
    exact hpk0 (by simp only [skKeyGenPair, P.G₁.smul_encode, Nat.cast_zero, zero_smul]; rfl)
  · rw [skExtract_eq_none_iff]
    rintro ⟨hβ0, -⟩
    exact Nat.lt_irrefl 0 hβ0
  · rw [skEncryptWord_eq_none_iff]
    rintro ⟨-, -, -, -, -, hr0, -⟩
    exact Nat.lt_irrefl 0 hr0

/-- Universal nonzero-master-secret and `pk`-validation regression across every
`BiDecodablePairingGroupFamily`: `skKeyGen` never samples `s = 0` or `pk.pkWord = 0`, `skExtract`
and `skEncryptWord` reject `s = 0` for every `idTag` (including `0 < idTag < q`), and `skDecrypt`
rejects identity `pk.g₁Word` / `pk.pkWord` as well as malformed `⟨d7, [], []⟩` on
`biDecodablePrimePairing` and torsion `pk` words on `cofactor2PairingFamily`. -/
example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (βNat idTag rNat : ℕ)
    (g₁Word pkWord skWord mWord : List Bool) (ct : CiphertextWord) (dC : Cofactor2OddPrime) :
    (∀ pk sk, (pk, sk) ∈ (ProbComp.eval (skKeyGen P.toPairingGroupFamily n d)).support →
        0 < sk.sNat ∧ sk.sNat < P.G₀.order d ∧ pk.pkWord ≠ P.G₁.encode d 0) ∧
      skExtract P.toPairingGroupFamily ⟨d, βNat, 0⟩ idTag = none ∧
      skEncryptWord P (skKeyGenPair P.toPairingGroupFamily d βNat 0).1 idTag rNat mWord = none ∧
      skDecrypt P ⟨d, P.G₀.encode d 0, pkWord⟩ skWord ct = none ∧
      skDecrypt P ⟨d, g₁Word, P.G₁.encode d 0⟩ skWord ct = none ∧
      skDecrypt biDecodablePrimePairing ⟨d7, [], []⟩ skWord ct = none ∧
      skDecrypt cofactor2PairingFamily ⟨dC, cofactor2TorsionWord dC, pkWord⟩ skWord ct = none ∧
      skDecrypt cofactor2PairingFamily ⟨dC, g₁Word, cofactor2TorsionWord dC⟩ skWord ct = none := by
  have htor := (cofactor2TorsionWord_spec dC).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pk sk hk
    simp only [skKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff] at hk
    rcases hk with ⟨β, _, s, hs, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have ⟨hs1, hsq⟩ := P.G₀.mem_support_sampleNonzeroExp n d hs
    have hsne := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hs
    refine ⟨Nat.succ_le_iff.mp hs1, hsq, fun h0 => ?_⟩
    simp only [P.G₁.smul_encode] at h0
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    exact smul_ne_zero hsne (P.G₁.generator_ne_zero d) (P.G₁.encode_injective d h0)
  · exact (skExtract_eq_none_iff _ _ _).mpr fun ⟨_, _, hs0, _⟩ => Nat.lt_irrefl 0 hs0
  · exact (skEncryptWord_eq_none_iff _ _ _ _ _).mpr fun ⟨_, _, _, hpk0, _⟩ =>
      hpk0 (by simp only [skKeyGenPair, P.G₁.smul_encode, Nat.cast_zero, zero_smul]; rfl)
  · exact (skDecrypt_eq_none_iff _ _ _ _).mpr fun ⟨_, hg0, _⟩ => hg0 rfl
  · exact (skDecrypt_eq_none_iff _ _ _ _).mpr fun ⟨_, _, _, hpk0, _⟩ => hpk0 rfl
  · exact (skDecrypt_eq_none_iff _ _ _ _).mpr fun ⟨_, hg0, _⟩ => hg0 rfl
  · exact (skDecrypt_eq_none_iff _ _ _ _).mpr fun ⟨his0, _⟩ =>
      Bool.noConfusion (his0.symm.trans htor)
  · exact (skDecrypt_eq_none_iff _ _ _ _).mpr fun ⟨_, _, his1, _⟩ =>
      Bool.noConfusion (his1.symm.trans htor)

/-- Exact-uniform RO witness on `biDecodablePrimePairing` at `d7`: a fresh query to
`realLookupOrSample` or `realROHandler` produces each canonical tag `w < 7` with exact probability
`1 / 7` and `7` with probability `0`, repeated lookups return the cached tag deterministically,
target extraction sets `queriedTarget := true` without modifying the cache, and by contrast the
dyadic sampler `sampleExp 0 d7` is biased (`Pr[0] = 1 / 4 ≠ 1 / 7`). -/
example (idStar idWord : List Bool) (st : RealROMState) :
    let sk : SecretKey biDecodablePrimePairing.toPairingGroupFamily := ⟨d7, 3, 2⟩
    (∀ w < 7,
        ((realLookupOrSample biDecodablePrimePairing.toPairingGroupFamily d7 idWord []).map
          Prod.fst) w = (7 : ENNReal)⁻¹) ∧
      (∀ w < 7,
        ((realROHandler biDecodablePrimePairing.toPairingGroupFamily idStar sk (false, idWord)
          ⟨[], false⟩).map Prod.fst) (encNat w) = (7 : ENNReal)⁻¹) ∧
      ((realLookupOrSample biDecodablePrimePairing.toPairingGroupFamily d7 idWord []).map
          Prod.fst) 7 = 0 ∧
      realLookupOrSample biDecodablePrimePairing.toPairingGroupFamily d7 idWord [(idWord, 3)] =
        PMF.pure (3, [(idWord, 3)]) ∧
      realROHandler biDecodablePrimePairing.toPairingGroupFamily idStar sk (true, idStar) st =
        PMF.pure ([], ⟨st.cache, true⟩) ∧
      ProbComp.eval (biDecodablePrimePairing.G₀.sampleExp 0 d7) 0 = (4 : ENNReal)⁻¹ ∧
      (4 : ENNReal)⁻¹ ≠ (7 : ENNReal)⁻¹ := by
  have hfresh :
      (realLookupOrSample biDecodablePrimePairing.toPairingGroupFamily d7 idWord []).map Prod.fst =
        (PMF.uniformOfFintype (ZMod 7)).map ZMod.val := by
    simp only [realLookupOrSample, Cslib.memoize_nil, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_map, PMF.map_bind, Function.comp_apply, PMF.pure_map]
    rfl
  have hval (w : ℕ) (hw : w < 7) :
      ((PMF.uniformOfFintype (ZMod 7)).map ZMod.val) w = (7 : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single (w : ZMod 7) (fun z hz => by
      simp [show w ≠ z.val from fun h => hz (by rw [h, ZMod.natCast_zmod_val])])]
    simp [ZMod.val_natCast_of_lt hw, PMF.uniformOfFintype_apply]
  refine ⟨fun w hw => by rw [hfresh, hval w hw], fun w hw => ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · have hro : (realROHandler biDecodablePrimePairing.toPairingGroupFamily idStar ⟨d7, 3, 2⟩
        (false, idWord) ⟨[], false⟩).map Prod.fst =
        ((realLookupOrSample biDecodablePrimePairing.toPairingGroupFamily d7 idWord []).map
          Prod.fst).map encNat := by
      simp only [realROHandler, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        PMF.map_comp, Function.comp_def]
    rw [hro, PMF.map_apply, tsum_eq_single w (fun u hu => by simp [hu.symm])]
    simp [hfresh, hval w hw]
  · rw [hfresh, PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun z => by simp [(ZMod.val_lt z).ne']
  · simp [realLookupOrSample, Cslib.memoize_of_some]
  · simp [realROHandler]
  · rw [PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.map_apply]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
    have hw : 0 + (encNat (biDecodablePrimePairing.G₀.order d7)).length = 3 := by decide
    rw [hw, tsum_fintype]
    change (∑ b : Fin 8, if 0 = b.val % 7 then ((8 : ℕ) : ENNReal)⁻¹ else 0) = 4⁻¹
    rw [Fin.sum_univ_eight]
    norm_num
    rw [show (8 : ENNReal) = 2 * 4 by norm_num,
      ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Non-trivial input-reading `SelectiveIBEAdversaryOf (List Bool) Bool` witness querying channel
`false` in both `choose` and `guess`. -/
private def inputReadingSelectiveAdv : SelectiveIBEAdversaryOf (List Bool) Bool where
  target n := pure (true :: encUnary n, false :: encUnary n)
  choose _ st₀ mpk := do
    let reply ← List.take 16 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, st₀)
    return { msg₀ := List.take 16 mpk, msg₁ := reply, state := reply }
  guess _ st₁ ct := do
    let reply ← List.take 16 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, ct)
    return decide (reply = st₁)

/-- `inputReadingSelectiveAdv` satisfies `SelectiveIBEAdversaryOf.IsPPT encBits`, and its
`QDBDHI` reduction `qdbdhiAdversary` is uniform strict-PPT for every `CanonicalElemMembership`. -/
example : inputReadingSelectiveAdv.IsPPT encBits ∧
    ∀ (P : PairingGroupFamily) (cm : CanonicalElemMembership P.GT.toFamily) (bit : Bool),
      (qdbdhiAdversary P cm (fun n => n + 1) bit inputReadingSelectiveAdv).IsPPT := by
  have hA : inputReadingSelectiveAdv.IsPPT encBits := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [inputReadingSelectiveAdv]
      have _ : ComputableInPolyTime (fun n : ℕ => encUnary n) encUnary encBits :=
        ComputableInPolyTime.of_eq fun _ => rfl
      realize_ppt
    · dsimp only [inputReadingSelectiveAdv]
      realize_ppt
    · dsimp only [inputReadingSelectiveAdv, Encryption.encGuessInput]
      realize_ppt
  exact ⟨hA, fun P cm bit =>
    isPPT_qdbdhiAdversary P cm (fun n => n + 1) (by realize_ppt) bit inputReadingSelectiveAdv hA⟩

/-- Constant 0-query target-group selective adversary outputting challenge `(m₀, m₁)` and always
guessing `true`. -/
private def constTargetAdv (m₀ m₁ : List Bool) : SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([true], [])
  choose _ _ _ := pure { msg₀ := m₀, msg₁ := m₁, state := [] }
  guess _ _ _ := pure true

/-- Positive `CanonicalElemMembership` instantiation and guard-enforcement witness on
`biDecodablePrimePairing` with `primeDecodableFields.toCanonicalElemMembership`: exercises
`isPPTOn_skEncrypt`, `skSelectiveROMSecure_of_qdbdhi`, rejection of inadmissible `msg₀`
(`Nat.bits 7`) and inadmissible `msg₁` (`[false]`) with `PMF.pure false`, and non-trivial
acceptance (`≠ PMF.pure false`) of valid canonical target-group messages `(0, 1)` on `d7`. -/
example :
    let P := biDecodablePrimePairing
    let cm : CanonicalElemMembership P.GT.toFamily := primeDecodableFields.toCanonicalElemMembership
    let m0 := P.GT.encode d7 (0 : ZMod 7)
    let m1 := P.GT.encode d7 (1 : ZMod 7)
    IsPPTOn
        (encProd encUnary
          (encProd (encPublicKey P.toPairingGroupFamily) (encProd encNat encBits)))
        (encSilentOption encCiphertextWord)
        (fun input => skEncrypt P input.1 input.2.1 input.2.2.1 input.2.2.2) ∧
      (∀ (setup : ℕ → PMF P.G₀.Desc),
        (∀ deg : ℕ → ℕ, PolynomiallyBounded deg → P.toPairingGroupFamily.QDBDHI deg setup) →
        (∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
          (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) →
        SKSelectiveROMSecure P cm setup) ∧
      (∀ (bit : Bool) (n : ℕ),
        skSelectiveROMGame P cm (fun _ => PMF.pure d7) (constTargetAdv (Nat.bits 7) m1) bit n =
          PMF.pure false) ∧
      (∀ (bit : Bool) (n : ℕ),
        skSelectiveROMGame P cm (fun _ => PMF.pure d7) (constTargetAdv m1 [false]) bit n =
          PMF.pure false) ∧
      (∀ (bit : Bool) (n : ℕ),
        skSelectiveROMGame P cm (fun _ => PMF.pure d7) (constTargetAdv m0 m1) bit n ≠
          PMF.pure false) := by
  intro P cm m0 m1
  have hbad7 : cm.isElem d7 (Nat.bits 7) = false := by decide
  have hbadF : cm.isElem d7 [false] = false := by decide
  have hok0 : cm.isElem d7 m0 = true := cm.isElem_encode d7 0
  have hok1 : cm.isElem d7 m1 = true := cm.isElem_encode d7 1
  refine ⟨isPPTOn_skEncrypt P,
    fun setup hQ hlen => skSelectiveROMSecure_of_qdbdhi P cm setup hQ hlen,
    fun bit n => ?_, fun bit n => ?_, fun bit n hEq => ?_⟩
  · simp only [skSelectiveROMGame, constTargetAdv, ProbComp.eval_pure, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, hbad7, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  · simp only [skSelectiveROMGame, constTargetAdv, ProbComp.eval_pure, ProbOracleComp.runWith_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, hbadF, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  · obtain ⟨β, hβ⟩ := PMF.support_nonempty (ProbComp.eval (P.G₀.sampleNonzeroExp n d7))
    obtain ⟨s, hs⟩ := PMF.support_nonempty (ProbComp.eval (P.G₀.sampleNonzeroExp n d7))
    obtain ⟨r, hr⟩ := PMF.support_nonempty (ProbComp.eval (P.G₀.sampleNonzeroExp n d7))
    have hβne := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d7 hβ
    have hsne := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d7 hs
    have ⟨hr1, hrq⟩ := P.G₀.mem_support_sampleNonzeroExp n d7 hr
    have hne : (s : ZMod 7) + ((0 : ℕ) : ZMod 7) ≠ 0 := by simpa using hsne
    have hct := skEncryptWord_eq P d7 hβne hsne (by decide : 0 < P.G₀.order d7)
      (Nat.succ_le_iff.mp hr1) hrq (if bit then (1 : ZMod 7) else 0) hne
    have hmem : true ∈ (skSelectiveROMGame P cm (fun _ => PMF.pure d7)
        (constTargetAdv m0 m1) bit n).support := by
      simp only [skSelectiveROMGame, constTargetAdv, skKeyGen, skEncrypt, realLookupOrSample,
        Cslib.memoize_nil, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, hok0, hok1,
        Bool.and_self, ↓reduceIte, _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_map_iff,
        PMF.mem_support_uniformOfFintype, true_and]
      refine ⟨β, hβ, s, hs, 0, ⟨(0 : ZMod 7), rfl⟩, r, hr, ?_⟩
      have hm : (if bit = true then m1 else m0) =
          P.GT.encode d7 (if bit then (1 : ZMod 7) else 0) := by cases bit <;> rfl
      rw [hm]
      dsimp only [skKeyGenPair]
      rw [P.G₀.smul_encode, P.G₁.smul_encode, hct]
      simp only [Bool.not_false, Bool.and_self, _root_.PMF.mem_support_pure_iff]
    rw [hEq, PMF.support_pure] at hmem
    exact Bool.noConfusion hmem

/-- Backdoored word-level encryption that omits the target-group mask whenever
`mWord == P.pairEncoded (pk.desc, pk.g₁Word, pk.pkWord)`. -/
private def skEncryptWordBackdoor (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (idTag rNat : ℕ)
    (mWord : List Bool) : Option CiphertextWord :=
  match skEncryptWord P pk idTag rNat mWord with
  | none => none
  | some ct =>
    if mWord == P.pairEncoded (pk.desc, pk.g₁Word, pk.pkWord) then
      some ⟨ct.uWord, mWord⟩
    else
      some ct

/-- Selective-ID ROM `IND-sID-CPA` game with `skEncryptWordBackdoor` replacing `skEncrypt`. -/
private noncomputable def skSelectiveROMGameBackdoor (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (setup : ℕ → PMF P.G₀.Desc)
    (A : SelectiveIBEAdversaryOf (List Bool) Bool) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let (idStar, st₀) ← ProbComp.eval (A.target n)
  let (pk, sk) ← ProbComp.eval (skKeyGen P.toPairingGroupFamily n d)
  let (chOut, s₁) ← ProbOracleComp.runWith (realROHandler P.toPairingGroupFamily idStar sk)
    (A.choose n st₀ (encPublicKey P.toPairingGroupFamily pk)) ⟨[], false⟩
  if cm.isElem d chOut.msg₀ && cm.isElem d chOut.msg₁ then
    let (wStar, c₂) ← realLookupOrSample P.toPairingGroupFamily d idStar s₁.cache
    let mWord := if bit then chOut.msg₁ else chOut.msg₀
    let r ← ProbComp.eval (P.G₀.sampleNonzeroExp n pk.desc)
    match skEncryptWordBackdoor P pk wStar r mWord with
    | none => return false
    | some ct =>
      let (b', s₃) ← ProbOracleComp.runWith (realROHandler P.toPairingGroupFamily idStar sk)
        (A.guess n chOut.state (encCiphertextWord ct)) ⟨c₂, s₁.queriedTarget⟩
      return (b' && !s₃.queriedTarget)
  else
    return false

/-- 0-query target-group selective adversary breaking `skEncryptWordBackdoor`: extracts `(g₁', pk)`
from `mpk`, outputs `m₀ := P.pairEncoded (d n, g₁', pk)` and
`m₁ := P.GT.encode (d n) (P.GT.generator (d n))`, and checks `ct.vWord == m₀`. -/
private def backdoorTargetAdv (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) :
    SelectiveIBEAdversaryOf (List Bool) Bool where
  target _ := pure ([], [])
  choose n _ mpk :=
    let rest := dropDelimited mpk
    let m₀ := P.pairEncoded (d n, undelimit rest, dropDelimited rest)
    pure { msg₀ := m₀, msg₁ := P.GT.encode (d n) (P.GT.generator (d n)), state := m₀ }
  guess _ m₀ ct :=
    pure (dropDelimited ct == m₀)

private theorem isPPT_backdoorTargetAdv (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    (backdoorTargetAdv P d).IsPPT encBits := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [backdoorTargetAdv]
    realize_ppt
  · dsimp only [backdoorTargetAdv]
    realize_ppt
  · dsimp only [backdoorTargetAdv, Encryption.encGuessInput]
    have hbeq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => beq_eq_decide a b
    simp only [hbeq]
    realize_ppt

private theorem skKeyGenPair_pairEncoded (P : PairingGroupFamily) (d : P.G₀.Desc) (β s : ℕ) :
    let pk := (skKeyGenPair P d β s).1
    pk = ⟨d, P.G₀.encode d ((β : ZMod (P.G₀.order d)) • P.G₀.generator d),
      P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d)⟩ ∧
    P.pairEncoded (d, pk.g₁Word, pk.pkWord) =
      P.GT.encode d (((β : ZMod (P.G₀.order d)) * (s : ZMod (P.G₀.order d))) •
        P.GT.generator d) := by
  have hpk : (skKeyGenPair P d β s).1 =
      ⟨d, P.G₀.encode d ((β : ZMod (P.G₀.order d)) • P.G₀.generator d),
        P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d)⟩ := by
    simp [skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode]
  exact ⟨hpk, by simp [hpk, P.pairEncoded_encode, P.pair_generator, smul_smul, mul_comm]⟩

private theorem skSelectiveROMGameBackdoor_backdoorTargetAdv
    (P : BiDecodablePairingGroupFamily) (cm : CanonicalElemMembership P.GT.toFamily)
    (d : ℕ → P.G₀.Desc) (bit : Bool) (n : ℕ) :
    skSelectiveROMGameBackdoor P cm (fun k => PMF.pure (d k))
        (backdoorTargetAdv P.toPairingGroupFamily d) bit n =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun β =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun s =>
          let pk := (skKeyGenPair P.toPairingGroupFamily (d n) β s).1
          let m₀ := P.pairEncoded (d n, pk.g₁Word, pk.pkWord)
          let mWord := if bit then P.GT.encode (d n) (P.GT.generator (d n)) else m₀
          (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun z =>
            (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun r =>
              match skEncryptWordBackdoor P pk z.val r mWord with
              | none => PMF.pure false
              | some ct => PMF.pure (ct.vWord == m₀) := by
  unfold skSelectiveROMGameBackdoor backdoorTargetAdv skKeyGen
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    encPublicKey_apply, dropDelimited_encProd, undelimit_encProd_encBits, encBits_apply]
  refine PMF.bind_congr_on_support _ _ _ fun β _ =>
    PMF.bind_congr_on_support _ _ _ fun s _ => ?_
  have hm₀ := (skKeyGenPair_pairEncoded P.toPairingGroupFamily (d n) β s).2
  have hcm0 : cm.isElem (d n)
      (P.pairEncoded (d n, (skKeyGenPair P.toPairingGroupFamily (d n) β s).1.g₁Word,
        (skKeyGenPair P.toPairingGroupFamily (d n) β s).1.pkWord)) = true :=
    hm₀ ▸ cm.isElem_encode (d n) _
  simp only [hcm0, cm.isElem_encode, Bool.and_self, ↓reduceIte, realLookupOrSample,
    Cslib.memoize_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
    Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun z _ =>
    PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  cases skEncryptWordBackdoor P (skKeyGenPair P.toPairingGroupFamily (d n) β s).1 z.val r
      (if bit = true then P.GT.encode (d n) (P.GT.generator (d n))
        else P.pairEncoded (d n, (skKeyGenPair P.toPairingGroupFamily (d n) β s).1.g₁Word,
          (skKeyGenPair P.toPairingGroupFamily (d n) β s).1.pkWord)) with
  | none => rfl
  | some ct =>
    simp only [encCiphertextWord_apply, dropDelimited_encProd_encBits, Bool.not_false,
      Bool.and_true]

private theorem skEncryptWordBackdoor_eq_none_of_add_eq_zero (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (β s : ℕ) (z : ZMod (P.G₀.order d)) (r : ℕ) (mWord : List Bool)
    (hz : (s : ZMod (P.G₀.order d)) + (z.val : ZMod (P.G₀.order d)) = 0) :
    skEncryptWordBackdoor P (skKeyGenPair P.toPairingGroupFamily d β s).1 z.val r mWord =
      none := by
  have hbase0 : P.G₁.add (d, (skKeyGenPair P.toPairingGroupFamily d β s).1.pkWord,
      P.G₁.smul (d, z.val, P.G₁.toFamily.encode d (P.G₁.generator d))) = P.G₁.encode d 0 := by
    rw [(skKeyGenPair_pairEncoded P.toPairingGroupFamily d β s).1, P.G₁.smul_encode,
      P.G₁.add_encode, ← add_smul, hz, zero_smul]
  rw [skEncryptWordBackdoor, (skEncryptWord_eq_none_iff P _ z.val r mWord).mpr fun h =>
    h.2.2.2.2.2.2.2 hbase0]

private theorem skEncryptWord_keyGenPair_eq (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) {β s r : ℕ}
    (hβ : β ∈ (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).support)
    (hs : s ∈ (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).support)
    (hr : r ∈ (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).support)
    (z : ZMod (P.G₀.order d)) (m : P.GT.Carrier d)
    (hne : (s : ZMod (P.G₀.order d)) + (z.val : ZMod (P.G₀.order d)) ≠ 0) :
    skEncryptWord P (skKeyGenPair P.toPairingGroupFamily d β s).1 z.val r (P.GT.encode d m) =
      some ⟨P.G₁.encode d ((toParams P.toPairingGroupFamily d β).encrypt
        ((s : ZMod (P.G₀.order d)) • P.G₁.generator d) z.val r m).u,
        P.GT.encode d ((toParams P.toPairingGroupFamily d β).encrypt
          ((s : ZMod (P.G₀.order d)) • P.G₁.generator d) z.val r m).v⟩ := by
  have ⟨hr1, hrq⟩ := P.G₀.mem_support_sampleNonzeroExp n d hr
  have hct := skEncryptWord_eq P d
    (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hβ)
    (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hs)
    (ZMod.val_lt z) (Nat.succ_le_iff.mp hr1) hrq m hne
  dsimp only at hct
  rwa [← (skKeyGenPair_pairEncoded P.toPairingGroupFamily d β s).1] at hct

private theorem le_backdoor_false_succ_prob (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (d : ℕ → P.G₀.Desc) (n : ℕ) :
    1 - (P.G₀.order (d n) : ENNReal)⁻¹ ≤
      (skSelectiveROMGameBackdoor P cm (fun k => PMF.pure (d k))
        (backdoorTargetAdv P.toPairingGroupFamily d) false n) true := by
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  set q := P.G₀.order (d n)
  rw [skSelectiveROMGameBackdoor_backdoorTargetAdv]
  refine Probability.PMF.le_bind_apply_on_support _ fun β hβ =>
    Probability.PMF.le_bind_apply_on_support _ fun s hs => ?_
  have hm₀ := (skKeyGenPair_pairEncoded P.toPairingGroupFamily (d n) β s).2
  set pk := (skKeyGenPair P.toPairingGroupFamily (d n) β s).1
  set m₀ := P.pairEncoded (d n, pk.g₁Word, pk.pkWord)
  have hstep (z : ZMod q) (r : ℕ)
      (hr : r ∈ (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).support) :
      (match skEncryptWordBackdoor P pk z.val r m₀ with
      | none => PMF.pure false
      | some ct => PMF.pure (ct.vWord == m₀)) = PMF.pure (decide (z ≠ -(s : ZMod q))) := by
    by_cases hz : (s : ZMod q) + (z.val : ZMod q) = 0
    · rw [skEncryptWordBackdoor_eq_none_of_add_eq_zero P (d n) β s z r m₀ hz]
      have hzeq : z = -(s : ZMod q) := by
        rw [ZMod.natCast_zmod_val] at hz
        exact eq_neg_of_add_eq_zero_right hz
      simp [hzeq]
    · have hne : z ≠ -(s : ZMod q) := fun h =>
        hz (by rw [ZMod.natCast_zmod_val, h, add_neg_cancel])
      have hct := skEncryptWord_keyGenPair_eq P n (d n) hβ hs hr z
        (((β : ZMod q) * (s : ZMod q)) • P.GT.generator (d n)) hz
      rw [← hm₀] at hct
      dsimp only [m₀, pk] at hct ⊢
      simp only [skEncryptWordBackdoor, hct, show (skKeyGenPair _ _ _ _).1.desc = d n from rfl,
        beq_self_eq_true, ↓reduceIte, decide_eq_true hne]
  let g : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun z => PMF.pure (decide (z ≠ -(s : ZMod q)))
  have hbind : ((PMF.uniformOfFintype (ZMod q)).bind fun z =>
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun r =>
        match skEncryptWordBackdoor P pk z.val r m₀ with
        | none => PMF.pure false
        | some ct => PMF.pure (ct.vWord == m₀)) = g :=
    PMF.bind_congr_on_support _ _ _ fun z _ =>
      (PMF.bind_congr_on_support _ _ _ fun r hr => hstep z r hr).trans (PMF.bind_const _ _)
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hbind]
  have hfalse : g false ≤ (q : ENNReal)⁻¹ := by
    have heq : g false = ((PMF.uniformOfFintype (ZMod q)).bind fun z =>
        PMF.pure (decide (z = -(s : ZMod q)))) true := by
      simp only [g, PMF.bind_apply, PMF.pure_apply]
      refine tsum_congr fun z => by by_cases h : z = -(s : ZMod q) <;> simp [h]
    rw [heq]
    exact (Probability.PMF.uniformOfFintype_bind_pure_apply_true_le fun a ha b hb =>
      (decide_eq_true_eq.mp ha).trans (decide_eq_true_eq.mp hb).symm).trans_eq (by rw [ZMod.card])
  have htot : g true + g false = 1 := by
    simpa [tsum_fintype, Fintype.sum_bool] using PMF.tsum_coe g
  exact tsub_le_iff_right.mpr (htot ▸ add_le_add le_rfl hfalse)

private theorem backdoor_true_succ_prob_le (P : BiDecodablePairingGroupFamily)
    (cm : CanonicalElemMembership P.GT.toFamily) (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (skSelectiveROMGameBackdoor P cm (fun k => PMF.pure (d k))
      (backdoorTargetAdv P.toPairingGroupFamily d) true n) true ≤
      2 * ((P.G₀.order (d n) - 1 : ℕ) : ENNReal)⁻¹ + 2 * ((1 / 2 ^ n : ℝ≥0) : ENNReal) := by
  have hpr : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  set q := P.G₀.order (d n)
  let sμ := ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))
  let hit (β s r : ZMod q) : Bool := decide (β * s = 1) || decide (1 + r * β = β * s)
  let hitGame (μ : PMF (ZMod q)) : Game :=
    μ.bind fun β => sμ.bind fun s => μ.bind fun r => PMF.pure (hit β (s : ZMod q) r)
  calc (skSelectiveROMGameBackdoor P cm (fun k => PMF.pure (d k))
          (backdoorTargetAdv P.toPairingGroupFamily d) true n) true
      ≤ hitGame (sμ.map Nat.cast) true := by
        simp only [skSelectiveROMGameBackdoor_backdoorTargetAdv, hitGame, PMF.bind_map,
          Function.comp_def, ↓reduceIte]
        refine Probability.PMF.bind_apply_mono_on_support _ true fun β hβ =>
          Probability.PMF.bind_apply_mono_on_support _ true fun s hs => ?_
        have hm₀ := (skKeyGenPair_pairEncoded P.toPairingGroupFamily (d n) β s).2
        rw [PMF.bind_comm]
        refine Probability.PMF.bind_apply_mono_on_support _ true fun r hr =>
          Probability.PMF.bind_apply_le_on_support _ fun z _ => ?_
        by_cases hne : (s : ZMod q) + (z.val : ZMod q) = 0
        · simp [skEncryptWordBackdoor_eq_none_of_add_eq_zero P (d n) β s z r _ hne]
        · by_cases hhit : hit (β : ZMod q) s r = true
          · simpa only [hhit, PMF.pure_apply_self] using PMF.coe_le_one _ _
          · simp only [hit, Bool.or_eq_true, decide_eq_true_eq, not_or] at hhit
            have hct := skEncryptWord_keyGenPair_eq P n (d n) hβ hs hr z (P.GT.generator (d n)) hne
            have hneGT {x : ZMod q} (hx : x ≠ (β : ZMod q) * s) :
                P.GT.encode (d n) (x • P.GT.generator (d n)) ≠
                  P.GT.encode (d n) (((β : ZMod q) * s) • P.GT.generator (d n)) :=
              fun h => hx (P.GT.toFamily.smul_generator_injective (d n) (P.GT.encode_injective _ h))
            have h1 := one_smul (ZMod q) (P.GT.generator (d n)) ▸ hneGT (Ne.symm hhit.1)
            have h2 := (by rw [add_smul, one_smul] : (1 + (r : ZMod q) * β) • P.GT.generator (d n) =
              P.GT.generator (d n) + ((r : ZMod q) * β) • P.GT.generator (d n)) ▸ hneGT hhit.2
            simp [skEncryptWordBackdoor, hct, show (skKeyGenPair _ _ _ _).1.desc = d n from rfl,
              hm₀, beq_false_of_ne h1, beq_false_of_ne h2, Params.encrypt, toParams, map_smul,
              LinearMap.smul_apply, P.pair_generator, smul_smul]
    _ ≤ hitGame ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val) true +
          2 * ((1 / 2 ^ n : ℝ≥0) : ENNReal) := by
        have h1 := (P.G₀.closeTo_sampleNonzeroExp_units n (d n)).bind fun β _ =>
          (CloseTo.refl sμ).bind fun s _ => (P.G₀.closeTo_sampleNonzeroExp_units n (d n)).bind
            fun r _ => CloseTo.refl (PMF.pure (hit β (s : ZMod q) r))
        simpa only [PMF.toOuterMeasure_apply_singleton] using
          (h1.mono (le_of_eq (by ring : _ = 2 * ((1 / 2 ^ n : ℝ≥0) : ENNReal)))) {true}
    _ ≤ 2 * ((q - 1 : ℕ) : ENNReal)⁻¹ + 2 * ((1 / 2 ^ n : ℝ≥0) : ENNReal) := by
        refine add_le_add ?_ le_rfl
        simp only [hitGame, PMF.bind_map, Function.comp_def]
        rw [PMF.bind_comm]
        refine Probability.PMF.bind_apply_le_on_support _ fun s hs => ?_
        have hsne := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hs
        have hsplit (a b : Bool) :
            (PMF.pure (a || b)) true ≤ (PMF.pure a) true + (PMF.pure b) true := by
          cases a <;> cases b <;> simp
        refine (Probability.PMF.bind_apply_le_add_on_support _ true fun uβ _ =>
          Probability.PMF.bind_apply_le_add_on_support _ true fun ur _ => hsplit _ _).trans ?_
        rw [two_mul, ← Nat.totient_prime hpr.out, ← ZMod.card_units_eq_totient]
        refine add_le_add ?_ (Probability.PMF.bind_apply_le_on_support _ fun uβ _ =>
          Probability.PMF.uniformOfFintype_bind_pure_apply_true_le fun a ha b hb => Units.ext
            (mul_right_cancel₀ uβ.ne_zero (add_left_cancel ((decide_eq_true_eq.mp ha).trans
              (decide_eq_true_eq.mp hb).symm))))
        simp only [PMF.bind_const]
        exact Probability.PMF.uniformOfFintype_bind_pure_apply_true_le fun a ha b hb => Units.ext
          (mul_right_cancel₀ hsne ((decide_eq_true_eq.mp ha).trans (decide_eq_true_eq.mp hb).symm))

/-- Negative backdoor falsification witness: for every `BiDecodablePairingGroupFamily` `P`,
canonical target-group membership predicate `cm : CanonicalElemMembership P.GT.toFamily`, and
polynomial-time parameter schedule `d : ℕ → P.G₀.Desc` with `5 ≤ P.G₀.order (d n)`, the 0-query
strict-PPT target-group adversary `backdoorTargetAdv P.toPairingGroupFamily d` (outputting
`m₀ = P.pairEncoded (d n, pk.g₁Word, pk.pkWord)` and
`m₁ = P.GT.encode (d n) (P.GT.generator (d n))`) achieves advantage at least `19 / 80` for all
`n ≥ 5` against `skSelectiveROMGameBackdoor` (and concretely on `biDecodablePrimePairing` at `d7`),
refuting target-group `IND-sID-CPA` security of the backdoored game. -/
example (P : BiDecodablePairingGroupFamily) (cm : CanonicalElemMembership P.GT.toFamily)
    (d : ℕ → P.G₀.Desc) (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (hq : ∀ n, 5 ≤ P.G₀.order (d n)) :
    let adv := backdoorTargetAdv P.toPairingGroupFamily d
    let adv7 := backdoorTargetAdv biDecodablePrimePairing.toPairingGroupFamily (fun _ => d7)
    adv.IsPPT encBits ∧
      (∀ n st mpk, (adv.choose n st mpk).IsQueryBounded 0) ∧
      (∀ n st ct, (adv.guess n st ct).IsQueryBounded 0) ∧
      (∀ n, 5 ≤ n → (19 / 80 : ℝ≥0) ≤
        Game.advantage (skSelectiveROMGameBackdoor P cm (fun k => PMF.pure (d k)) adv false n)
          (skSelectiveROMGameBackdoor P cm (fun k => PMF.pure (d k)) adv true n)) ∧
      (¬ ∀ A : SelectiveIBEAdversaryOf (List Bool) Bool, A.IsPPT encBits →
        Negligible fun n =>
          Game.advantage (skSelectiveROMGameBackdoor P cm (fun k => PMF.pure (d k)) A false n)
            (skSelectiveROMGameBackdoor P cm (fun k => PMF.pure (d k)) A true n)) ∧
      (∀ n, 5 ≤ n → (19 / 80 : ℝ≥0) ≤
        Game.advantage
          (skSelectiveROMGameBackdoor biDecodablePrimePairing
            primeDecodableFields.toCanonicalElemMembership (fun _ => PMF.pure d7) adv7 false n)
          (skSelectiveROMGameBackdoor biDecodablePrimePairing
            primeDecodableFields.toCanonicalElemMembership (fun _ => PMF.pure d7) adv7 true n)) ∧
      (¬ ∀ A : SelectiveIBEAdversaryOf (List Bool) Bool, A.IsPPT encBits →
        Negligible fun n =>
          Game.advantage
            (skSelectiveROMGameBackdoor biDecodablePrimePairing
              primeDecodableFields.toCanonicalElemMembership (fun _ => PMF.pure d7) A false n)
            (skSelectiveROMGameBackdoor biDecodablePrimePairing
              primeDecodableFields.toCanonicalElemMembership (fun _ => PMF.pure d7) A true n)) := by
  have hadv : ∀ (Q : BiDecodablePairingGroupFamily)
      (cmQ : CanonicalElemMembership Q.GT.toFamily) (dQ : ℕ → Q.G₀.Desc),
      (∀ n, 5 ≤ Q.G₀.order (dQ n)) → ∀ n, 5 ≤ n → (19 / 80 : ℝ≥0) ≤
        Game.advantage
          (skSelectiveROMGameBackdoor Q cmQ (fun k => PMF.pure (dQ k))
            (backdoorTargetAdv Q.toPairingGroupFamily dQ) false n)
          (skSelectiveROMGameBackdoor Q cmQ (fun k => PMF.pure (dQ k))
            (backdoorTargetAdv Q.toPairingGroupFamily dQ) true n) := by
    intro Q cmQ dQ hqQ n hn
    have hF : (4 / 5 : ℝ≥0) ≤
        (skSelectiveROMGameBackdoor Q cmQ (fun k => PMF.pure (dQ k))
          (backdoorTargetAdv Q.toPairingGroupFamily dQ) false n).succProbability := by
      rw [Game.le_succProbability_iff_le_apply_true]
      refine le_trans ?_ (le_backdoor_false_succ_prob Q cmQ dQ n)
      have hinv : (Q.G₀.order (dQ n) : ENNReal)⁻¹ ≤ (5 : ENNReal)⁻¹ :=
        ENNReal.inv_le_inv.mpr (by exact_mod_cast hqQ n)
      have h45 : ((4 / 5 : ℝ≥0) : ENNReal) = 1 - (5 : ENNReal)⁻¹ := by
        refine ENNReal.eq_sub_of_add_eq (ENNReal.inv_ne_top.mpr (by norm_num)) ?_
        change ((4 / 5 : ℝ≥0) : ENNReal) + ((5 : ℝ≥0) : ENNReal)⁻¹ = ((1 : ℝ≥0) : ENNReal)
        rw [← ENNReal.coe_inv (by norm_num : (5 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
        exact congrArg ENNReal.ofNNReal (by norm_num)
      exact h45 ▸ tsub_le_tsub_left hinv 1
    have hT : (skSelectiveROMGameBackdoor Q cmQ (fun k => PMF.pure (dQ k))
          (backdoorTargetAdv Q.toPairingGroupFamily dQ) true n).succProbability ≤
        (9 / 16 : ℝ≥0) := by
      rw [Game.succProbability_le_iff_apply_true_le]
      refine (backdoor_true_succ_prob_le Q cmQ dQ n).trans ?_
      have hinv4 : ((Q.G₀.order (dQ n) - 1 : ℕ) : ENNReal)⁻¹ ≤ (4 : ENNReal)⁻¹ :=
        ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.sub_le_sub_right (hqQ n) 1)
      have hpow : ((1 / 2 ^ n : ℝ≥0) : ENNReal) ≤ ((1 / 2 ^ 5 : ℝ≥0) : ENNReal) :=
        ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn))
      refine (add_le_add (mul_le_mul_of_nonneg_left hinv4 zero_le)
        (mul_le_mul_of_nonneg_left hpow zero_le)).trans_eq ?_
      change ((2 : ℝ≥0) : ENNReal) * ((4 : ℝ≥0) : ENNReal)⁻¹ +
          ((2 : ℝ≥0) : ENNReal) * ((1 / 2 ^ 5 : ℝ≥0) : ENNReal) = ((9 / 16 : ℝ≥0) : ENNReal)
      rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
        ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
      exact congrArg ENNReal.ofNNReal (by norm_num)
    exact ((tsub_eq_of_eq_add (by norm_num : (4 / 5 : ℝ≥0) = 19 / 80 + 9 / 16)).symm ▸
      Game.tsub_le_advantage_of_le hF hT)
  have hbound := hadv P cm d hq
  have hbound7 := hadv biDecodablePrimePairing primeDecodableFields.toCanonicalElemMembership
    (fun _ => d7) (fun _ => by decide)
  refine ⟨isPPT_backdoorTargetAdv P.toPairingGroupFamily d hd,
    fun _ _ _ => OracleComp.IsCostBounded.pure _ 0,
    fun _ _ _ => OracleComp.IsCostBounded.pure _ 0,
    hbound,
    fun hsec => not_negligible_of_eventually_ge (c := (19 / 80 : ℝ≥0)) (by norm_num)
      (Filter.eventually_atTop.mpr ⟨5, hbound⟩)
      (hsec _ (isPPT_backdoorTargetAdv P.toPairingGroupFamily d hd)),
    hbound7,
    fun hsec => not_negligible_of_eventually_ge (c := (19 / 80 : ℝ≥0)) (by norm_num)
      (Filter.eventually_atTop.mpr ⟨5, hbound7⟩)
      (hsec _ (isPPT_backdoorTargetAdv biDecodablePrimePairing.toPairingGroupFamily (fun _ => d7)
        (ComputableInPolyTime.const d7)))⟩

end CslibFrontierTests.Crypto.SakaiKasaharaIBE

end

/-!
## Passive SOK key-exchange step: nonvacuity, nonzero hardening, and boundary checks

Concrete checks for `CslibFrontier.Crypto.Computational.Pairing.SOK` and
`CslibFrontier.Crypto.Computational.Pairing.SOK.Concrete` over `Pairing.primePairing`:

* **Fixed odd-prime `EavSecureForTarget` nonvacuity:** derives
  `not_sokKeyExchange_eavSecure_const` for every odd-prime group (`2 < P.G₀.order d`) via
  `expected_inv_order_le_sokKeyExchange_advantage`.
* **Nonzero support (`Pairing.d7`):** verifies nonzero support on `sokExecution`,
  `sokExecutionProb`, and `sokIdealKey` (including `2 ∈ support` and `0 ∉ support`).
* **Non-droppability boundary (`q = 2`):** shows that on the prime-order-`2` group `d2`,
  `sokKeyExchange` and `sokKeyExchangeProb` satisfy `EavSecureForTarget` with advantage `0`,
  witnessing that `2 < P.G₀.order d` cannot be dropped from the fixed-group refutations or the
  converse concrete DBDH transfer.
-/

namespace CslibFrontierTests.Crypto.SakaiOhgishiKasahara

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.KeyExchange CslibFrontierTests.Crypto
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Fixed odd-prime passive eavesdropper nonvacuity -/

open scoped KeyExchange in
/-- On any constant odd-prime group `d` (`2 < P.G₀.order d`), passive security of `sokKeyExchange`
fails because `sokGeneratorTester` achieves inverse-order distinguishing advantage. -/
theorem not_sokKeyExchange_eavSecure_const (P : PairingGroupFamily) (d : P.G₀.Desc)
    (hodd : 2 < P.G₀.order d) :
    ¬ (P.sokKeyExchange fun _ => PMF.pure d).EavSecureForTarget
        P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro hsec
  have hneg := hsec P.sokGeneratorTester P.isPPT_sokGeneratorTester
  have hsum : (∑' d', (PMF.pure d) d' * (P.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
    simp [PMF.pure_apply]
  have hgap : ∀ n : ℕ, (P.G₀.order d : ℝ≥0)⁻¹ ≤
      2 * Game.advantage ((P.sokKeyExchange fun _ => PMF.pure d).realGame P.sokGeneratorTester n)
        ((P.sokKeyExchange fun _ => PMF.pure d).idealGame
          (fun _ => P.sokIdealKey) P.sokGeneratorTester n) := fun n =>
    hsum ▸ P.expected_inv_order_le_sokKeyExchange_advantage (fun _ => PMF.pure d) n
      fun d' hd' => (PMF.mem_support_pure_iff _ _).mp hd' ▸ hodd
  exact not_negligible_const
    (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    (negligible_of_le (hneg.const_mul 2) hgap)

/-! ### Positive and negative regression tests for nonzero SOK sampling -/

/-- Every supported outcome of `sokExecution` and `sokExecutionProb` has strictly non-identity
master public keys, identity shares, and derived keys; `sokIdealKey` excludes `0`. -/
private theorem sok_support_all_nonzero (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    (∀ out ∈ (P.sokExecution d).support,
      out.transcript.masterPubZero ≠ 0 ∧ out.transcript.masterPubOne ≠ 0 ∧
      out.transcript.aliceShare ≠ 0 ∧ out.transcript.bobShare ≠ 0 ∧
      out.aliceKey ≠ 0 ∧ out.bobKey ≠ 0) ∧
    (∀ out ∈ (ProbComp.eval (P.sokExecutionProb n d)).support,
      out.transcript.masterPubZero ≠ 0 ∧ out.transcript.masterPubOne ≠ 0 ∧
      out.transcript.aliceShare ≠ 0 ∧ out.transcript.bobShare ≠ 0 ∧
      out.aliceKey ≠ 0 ∧ out.bobKey ≠ 0) ∧
    (∀ t : P.SOKTranscript, (0 : P.SOKKey t) ∉ (P.sokIdealKey t).support) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hmk : ∀ α β γ : (ZMod (P.G₀.order d))ˣ,
      (α : ZMod (P.G₀.order d)) • P.G₀.generator d ≠ 0 ∧
      (α : ZMod (P.G₀.order d)) • P.G₁.generator d ≠ 0 ∧
      (β : ZMod (P.G₀.order d)) • P.G₀.generator d ≠ 0 ∧
      (γ : ZMod (P.G₀.order d)) • P.G₁.generator d ≠ 0 ∧
      ((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d ≠ 0 := fun α β γ =>
    ⟨smul_ne_zero α.ne_zero (P.G₀.generator_ne_zero d),
     smul_ne_zero α.ne_zero (P.G₁.generator_ne_zero d),
     smul_ne_zero β.ne_zero (P.G₀.generator_ne_zero d),
     smul_ne_zero γ.ne_zero (P.G₁.generator_ne_zero d),
     smul_ne_zero (mul_ne_zero (mul_ne_zero α.ne_zero β.ne_zero) γ.ne_zero)
       (P.GT.generator_ne_zero d)⟩
  refine ⟨fun out hout => ?_, fun out hout => ?_, fun t h0 => ?_⟩
  · obtain ⟨α, β, γ, rfl⟩ := P.mem_support_sokExecution hout
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmk α β γ
    exact ⟨h1, h2, h3, h4, h5, h5⟩
  · obtain ⟨α, β, γ, rfl⟩ := P.mem_support_sokExecutionProb hout
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmk α β γ
    exact ⟨h1, h2, h3, h4, h5, h5⟩
  · exact (P.mem_support_sokIdealKey_iff.mp h0) rfl

-- Concrete `ZMod 7` positive and negative checks on `Pairing.primePairing`: `sokIdealKey` places
-- `2` in support while excluding `0`, and both `sokExecution` and `sokExecutionProb` produce
-- equal non-identity session keys on every supported run.
example :
    let P := Pairing.primePairing
    let d := Pairing.d7
    let t : P.SOKTranscript := ⟨d, (2 : ZMod 7), (2 : ZMod 7), (3 : ZMod 7), (5 : ZMod 7)⟩
    (2 : ZMod 7) ∈ (P.sokIdealKey t).support ∧
      (0 : ZMod 7) ∉ (P.sokIdealKey t).support ∧
      (∀ out ∈ (P.sokExecution d).support,
        out.aliceKey = out.bobKey ∧ out.aliceKey ≠ 0) ∧
      (∀ out ∈ (ProbComp.eval (P.sokExecutionProb 4 d)).support,
        out.aliceKey = out.bobKey ∧ out.aliceKey ≠ 0) := by
  refine ⟨Pairing.primePairing.mem_support_sokIdealKey_iff.mpr (by decide),
    (sok_support_all_nonzero Pairing.primePairing 4 Pairing.d7).2.2 _,
    fun out hout => ⟨Pairing.primePairing.sokKeyExchange_correct (fun _ => PMF.pure Pairing.d7) 4
      out (by simp [sokKeyExchange, hout]),
      (sok_support_all_nonzero Pairing.primePairing 4 Pairing.d7).1 out hout |>.2.2.2.2.1⟩,
    fun out hout => ⟨Pairing.primePairing.sokKeyExchangeProb_correct (fun _ => PMF.pure Pairing.d7)
      4 out (by simp [sokKeyExchangeProb, hout]),
      (sok_support_all_nonzero Pairing.primePairing 4 Pairing.d7).2.1 out hout |>.2.2.2.2.1⟩⟩

/-- Concrete prime-order-`2` descriptor witnessing that `2 < P.G₀.order d` is non-droppable on
the fixed-group SOK refutations and converse concrete DBDH transfer. -/
private abbrev d2 : PrimeFieldGroups.PrimeDesc := ⟨2, Nat.prime_two⟩

-- At `q = 2`, `(ZMod 2)ˣ` is a singleton `{1}`, so both `sokKeyExchange` and `sokKeyExchangeProb`
-- have identical real and ideal views (`realGame = idealGame`, hence `EavSecureForTarget` and
-- `Game.IndistinguishableWithin ... (fun _ _ => 0)` hold with advantage `0`, while
-- `expected_inv_order_le_two_mul_advantage_dbdh` gives DBDH advantage at least `1 / 4`), showing
-- that `2 < P.G₀.order d` cannot be dropped from `not_sokKeyExchange_eavSecure_const`,
-- `not_sokKeyExchangeProb_eavSecure_const`, `not_sokKeyExchangeProb_controlWithin_lt`, or
-- `dbdh_controlWithin_of_sokKeyExchangeProb`.
example :
    (Pairing.primePairing.sokKeyExchange fun _ => PMF.pure d2).EavSecureForTarget
        Pairing.primePairing.encSOKTranscript Pairing.primePairing.encSOKKey
        (fun _ => Pairing.primePairing.sokIdealKey) ∧
      (Pairing.primePairing.sokKeyExchangeProb fun _ => PMF.pure d2).EavSecureForTarget
        Pairing.primePairing.encSOKTranscript Pairing.primePairing.encSOKKey
        (fun _ => Pairing.primePairing.sokIdealKey) := by
  have hunif : PMF.uniformOfFintype (ZMod (Pairing.primePairing.G₀.order d2))ˣ = PMF.pure 1 := by
    have huniq : ∀ u : (ZMod 2)ˣ, u = 1 := fun u => by decide +revert
    rw [← PMF.bind_pure (PMF.uniformOfFintype _)]
    exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure 1) fun u _ =>
      congrArg PMF.pure (huniq u)).trans (PMF.bind_const _ _)
  have hsamp (n : ℕ) :
      ProbComp.eval (Pairing.primePairing.G₀.sampleNonzeroExp n d2) = PMF.pure 1 := by
    rw [← PMF.bind_pure (ProbComp.eval (Pairing.primePairing.G₀.sampleNonzeroExp n d2))]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure 1) fun r hr => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨h1, hlt⟩ := Pairing.primePairing.G₀.mem_support_sampleNonzeroExp n d2 hr
    exact congrArg PMF.pure (by change r < 2 at hlt; omega)
  refine ⟨fun adv _ => negligible_of_le negligible_one_div_two_pow fun n => ?_,
    fun adv _ => negligible_of_le negligible_one_div_two_pow fun n => ?_⟩
  · have hEq : (Pairing.primePairing.sokKeyExchange fun _ => PMF.pure d2).realGame adv n =
        (Pairing.primePairing.sokKeyExchange fun _ => PMF.pure d2).idealGame
          (fun _ => Pairing.primePairing.sokIdealKey) adv n := by
      simp only [KeyExchange.realGame, KeyExchange.idealGame, Game.withSetup, KeyExchange.realView,
        KeyExchange.idealView, sokKeyExchange, sokExecution, sokIdealKey, pmf_norm, hunif,
        Units.val_one, one_smul, bilinearOfSmulGenerator_apply, mul_one]
    rw [hEq, Game.advantage_self]
    exact zero_le
  · have hEq : (Pairing.primePairing.sokKeyExchangeProb fun _ => PMF.pure d2).realGame adv n =
        (Pairing.primePairing.sokKeyExchangeProb fun _ => PMF.pure d2).idealGame
          (fun _ => Pairing.primePairing.sokIdealKey) adv n := by
      simp only [KeyExchange.realGame, KeyExchange.idealGame, Game.withSetup, KeyExchange.realView,
        KeyExchange.idealView, sokKeyExchangeProb, sokExecutionProb, sokIdealKey, pmf_norm,
        hsamp, hunif, Units.val_one, Nat.cast_one, one_smul, bilinearOfSmulGenerator_apply, mul_one]
    rw [hEq, Game.advantage_self]
    exact zero_le

end CslibFrontierTests.Crypto.SakaiOhgishiKasahara

section SakaiOhgishiKasaharaConcrete

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Probability
  Cslib.Probability.ControlTime CslibFrontierTests.Crypto
open scoped NNReal ENNReal

example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {εDBDH : ℕ → ControlProfile → ℝ≥0}
    (hDBDH : Game.IndistinguishableWithin (P.dbdhRealGame setup) (P.dbdhRandomGame setup)
      (WithinDBDHControl P) εDBDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εDBDH n B) :
    (P.sokKeyExchangeProb setup).EavSecureForTarget P.encSOKTranscript P.encSOKKey
      fun _ => P.sokIdealKey := by
  obtain ⟨kGlue, sGlue, c, d, -, -, B₀, hB₀, htr⟩ := P.sokKeyExchangeProb_controlWithin_of_dbdh
  refine eavSecure_of_withinSOKEavControl (htr hDBDH) fun B hB => ?_
  exact ((hneg _ (polynomiallyBounded_prepareSteps hB)).add
    ((hneg B₀ hB₀).const_mul 14)).add (negligible_const_div_two_pow 6)

example (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {εSOK : ℕ → ControlProfile → ℝ≥0}
    (hodd : ∀ n, ∀ d ∈ (setup n).support, 2 < P.G₀.order d)
    (hSOK : Game.IndistinguishableWithin
      (P.sokKeyExchangeProb setup).realGame
      ((P.sokKeyExchangeProb setup).idealGame fun _ => P.sokIdealKey)
      (WithinSOKEavControl P) εSOK)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εSOK n B) :
    P.DecisionBDH setup := by
  obtain ⟨kGlue, sGlue, c, d, -, -, B₀, hB₀, htr⟩ := P.dbdh_controlWithin_of_sokKeyExchangeProb
  refine dbdh_of_controlWithin (htr hodd hSOK) fun B hB => ?_
  exact ((hneg _ (polynomiallyBounded_prepareSteps hB)).add
    ((hneg B₀ hB₀).const_mul 14)).add (negligible_const_div_two_pow 34)

example :
    ∃ B₀ : ControlProfile, PolynomiallyBounded B₀.profile ∧
      (∀ n, Pairing.primePairing.WithinSOKEavControl n B₀ Pairing.primePairing.sokGeneratorTester) ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε 6 B₀ ≤ 1 / 30 →
        ¬ Game.IndistinguishableWithin
          (Pairing.primePairing.sokKeyExchangeProb (fun _ => PMF.pure Pairing.d7)).realGame
          ((Pairing.primePairing.sokKeyExchangeProb (fun _ => PMF.pure Pairing.d7)).idealGame
            fun _ => Pairing.primePairing.sokIdealKey)
          (WithinSOKEavControl Pairing.primePairing) ε := by
  obtain ⟨B₀, hB₀, hw⟩ := Pairing.primePairing.exists_withinSOKEavControl_sokGeneratorTester
  refine ⟨B₀, hB₀, hw, fun {ε} hε => ?_⟩
  refine Pairing.primePairing.not_sokKeyExchangeProb_controlWithin_lt
    (fun _ => PMF.pure Pairing.d7)
    (fun d' hd' => (PMF.mem_support_pure_iff _ _).mp hd' ▸ (by decide : 2 < 7)) (hw 6) ?_
  have hsum :
      (∑' d', (PMF.pure Pairing.d7) d' * (Pairing.primePairing.G₀.order d' : ℝ≥0∞)⁻¹).toNNReal =
        (7 : ℝ≥0)⁻¹ := by
    rw [tsum_eq_single Pairing.d7 fun _ hx => by
      simp only [PMF.pure_apply, hx, ↓reduceIte, zero_mul]]
    simp only [PMF.pure_apply, ↓reduceIte, one_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    rfl
  rw [hsum]
  have hnum : 2 * (1 / 30 : ℝ≥0) + 4 / 2 ^ 6 < (7 : ℝ≥0)⁻¹ := by norm_num
  exact lt_of_le_of_lt
    (add_le_add (mul_le_mul_of_nonneg_left hε zero_le_two) le_rfl) hnum

end SakaiOhgishiKasaharaConcrete

/-!
## Static Diffie–Hellman and ElGamal key recovery: checked instances and probes

Concrete checks for `CslibFrontier/Crypto/Computational/DiffieHellman/Static.lean` under module
encapsulation:

* In any `ZMod q`-module `G`, every 0-query static-DH adversary wins `sdhExperiment` with
  probability `1 / q` (`sdhAdvantage_of_isQueryBounded_zero`).
* In `ZMod 5` with generator `1`, the 1-query SDH adversary `queryOneSDH 5` wins with probability
  `1`, and `sdhToElGamalKeyRecovery` turns it into a 1-query ElGamal key-recovery adversary with
  advantage `1` whose queries all have second component `0`; `dlToSDH` and
  `elGamalKeyRecoveryToSDH` preserve advantages and query budgets on concrete instances.
* Probe 1 shows that negating the first ciphertext component (`(-v, 0)` for `(1 / v, 1)`) is
  essential: querying `(v, 0)` instead returns a different reply from `sdhOracle` at `α = 1, v = 1`
  and drops the advantage of `queryOneSDH 5` from `1` to `1 / 5`.
* Probe 2 shows that the `+ 1` query in `isQueryBounded_elGamalKeyRecoveryToSDH` (`Q + 1`) is
  needed because `ElGamalKeyRecoveryAdversary` receives the public key `α • g` whereas
  `SDHAdversary` receives no initial group element: `zeroQueryKeyRecovery` makes `0` decryption
  queries and wins with probability `1` (and `elGamalKeyRecoveryToSDH 1` turns it into a 1-query
  SDH adversary with advantage `1`), whereas every 0-query SDH adversary in `ZMod 5` wins with
  probability `1 / 5 ≠ 1`.
-/
namespace CslibFrontierTests.Crypto.StaticDH

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal ENNReal

section General

variable {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G]

/-- Every 0-query SDH adversary in a `ZMod q`-module wins with probability `1 / q`. -/
private theorem sdhAdvantage_of_isQueryBounded_zero (A : SDHAdversary G q)
    (h : A.IsQueryBounded 0) :
    sdhAdvantage q A = (q : ℝ≥0)⁻¹ := by
  classical
  have hno : A.QueriesSatisfy fun _ => False :=
    OracleComp.IsCostBounded.of_le h fun r => by cases r <;> simp
  have hrun (α : ZMod q) : ProbComp.eval (A.run (sdhOracle q α)) =
      ProbComp.eval (A.run (sdhOracle q 0)) :=
    hno.eval_run_congr fun _ hq => hq.elim
  simp only [sdhAdvantage, Experiment.succProbability, sdhExperiment, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, hrun]
  rw [Game.succProbability, PMF.bind_comm, PMF.bind_apply]
  simp only [PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]

end General

/-! ### Concrete checks in `ZMod 5` with generator `1` -/

/-- The 1-query SDH adversary in `ZMod q` that queries `1` and returns the reply `α • 1 = α`. -/
private def queryOneSDH (q : ℕ) : SDHAdversary (ZMod q) q :=
  ProbOracleComp.query (spec := SDHSpec (ZMod q)) 1

private theorem isQueryBounded_queryOneSDH (q : ℕ) : (queryOneSDH q).IsQueryBounded 1 :=
  ProbOracleComp.IsQueryBounded.query 1

private theorem sdhAdvantage_queryOneSDH (q : ℕ) [NeZero q] :
    sdhAdvantage q (queryOneSDH q) = 1 := by
  simp only [sdhAdvantage, Experiment.succProbability, sdhExperiment, queryOneSDH,
    ProbOracleComp.run_query, sdhOracle, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    smul_eq_mul, mul_one, decide_true, PMF.bind_const]
  simp [Game.succProbability]

-- In `ZMod 5` with generator `1`, `sdhToElGamalKeyRecovery (queryOneSDH 5)` recovers the secret
-- key with probability `1` using `1` decryption query, and its converse `elGamalKeyRecoveryToSDH`
-- has SDH advantage `1` with budget `2 = 1 + 1`.
example :
    elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) (sdhToElGamalKeyRecovery (queryOneSDH 5)) = 1 ∧
      sdhAdvantage 5
        (elGamalKeyRecoveryToSDH (1 : ZMod 5) (sdhToElGamalKeyRecovery (queryOneSDH 5))) = 1 ∧
      (elGamalKeyRecoveryToSDH (1 : ZMod 5)
        (sdhToElGamalKeyRecovery (queryOneSDH 5))).IsQueryBounded 2 ∧
      ∀ u : ZMod 5, (sdhToElGamalKeyRecovery (queryOneSDH 5) u).IsQueryBounded 1 ∧
        (sdhToElGamalKeyRecovery (queryOneSDH 5) u).QueriesSatisfy (fun ct => ct.2 = 0) :=
  ⟨by rw [elGamalKeyRecoveryAdvantage_sdhToElGamalKeyRecovery, sdhAdvantage_queryOneSDH],
    by rw [sdhAdvantage_elGamalKeyRecoveryToSDH,
        elGamalKeyRecoveryAdvantage_sdhToElGamalKeyRecovery, sdhAdvantage_queryOneSDH],
    isQueryBounded_elGamalKeyRecoveryToSDH (1 : ZMod 5)
      (isQueryBounded_sdhToElGamalKeyRecovery (isQueryBounded_queryOneSDH 5)),
    fun u => ⟨isQueryBounded_sdhToElGamalKeyRecovery (isQueryBounded_queryOneSDH 5) u,
      queriesSatisfy_sdhToElGamalKeyRecovery (queryOneSDH 5) u⟩⟩

-- In `ZMod 5`, `dlToSDH 1 pure` wins `sdhExperiment` with probability `1` and makes `1` query.
example :
    sdhAdvantage 5 (dlToSDH (1 : ZMod 5) pure) = 1 ∧
      (dlToSDH (1 : ZMod 5) pure).IsQueryBounded 1 ∧
      (dlToSDH (1 : ZMod 5) pure).QueriesSatisfy (· = (1 : ZMod 5)) := by
  refine ⟨?_, isQueryBounded_dlToSDH 1 pure, queriesSatisfy_dlToSDH 1 pure⟩
  simp only [sdhAdvantage_dlToSDH, dlAdvantage, Experiment.succProbability, dlExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, smul_eq_mul, mul_one, decide_true,
    PMF.bind_const]
  simp [Game.succProbability]

/-! ### Probes for algebraic choice and query budget -/

-- Probe 1: negating the first ciphertext component (`(-v, 0)` for `(1 / v, 1)`) is essential.
-- Without negation, querying `(v, 0)` returns `-(α • v)` instead of `α • v` (`α = 1, v = 1`),
-- and a reduction querying `(v, 0)` on `queryOneSDH 5` wins only when `-α = α` (`α = 0`), with
-- probability `1 / 5` instead of `1`.
example :
    ProbComp.eval (elGamalDecryptOracle 5 (1 : ZMod 5) ((1 : ZMod 5), (0 : ZMod 5))) ≠
      ProbComp.eval (sdhOracle 5 (1 : ZMod 5) (1 : ZMod 5)) := by
  intro h
  have h1 := congrArg (fun p => p (1 : ZMod 5)) h
  have hne : (1 : ZMod 5) ≠ -1 := by decide
  simp [elGamalDecryptOracle, sdhOracle, hne] at h1

/-- A faulty key-recovery reduction that queries `(v, 0)` without negating `v`. -/
private def unnegatedReduction {q : ℕ} {G : Type} [AddCommGroup G] (A : SDHAdversary G q) :
    ElGamalKeyRecoveryAdversary G q :=
  fun _ => ProbOracleComp.simulate (fun v => ProbOracleComp.query (v, 0)) A

example :
    elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) (unnegatedReduction (queryOneSDH 5)) = 1 / 5 := by
  have hiff (α : ZMod 5) : (-α = α) ↔ (0 : ZMod 5) = α := by decide +revert
  simp only [elGamalKeyRecoveryAdvantage, Experiment.succProbability, elGamalKeyRecoveryExperiment,
    unnegatedReduction, queryOneSDH, ProbOracleComp.run_simulate, ProbOracleComp.run_query,
    elGamalDecryptOracle, zero_sub, smul_eq_mul, mul_one,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind, hiff]
  rw [Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div, Nat.cast_ofNat]

-- Probe 2: the extra query in `isQueryBounded_elGamalKeyRecoveryToSDH` (`Q + 1`) is needed
-- because `ElGamalKeyRecoveryAdversary` receives the public key `u = α • g` as input whereas
-- `SDHAdversary` receives no input: in `ZMod 5`, `zeroQueryKeyRecovery` makes `0` decryption
-- queries and wins with probability `1` (and `elGamalKeyRecoveryToSDH 1` turns it into a 1-query
-- SDH adversary with advantage `1`), whereas every 0-query SDH adversary in `ZMod 5` has
-- advantage `1 / 5 ≠ 1`.
private def zeroQueryKeyRecovery : ElGamalKeyRecoveryAdversary (ZMod 5) 5 :=
  fun u => pure u

example :
    (∀ u : ZMod 5, (zeroQueryKeyRecovery u).IsQueryBounded 0) ∧
      elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) zeroQueryKeyRecovery = 1 ∧
      (elGamalKeyRecoveryToSDH (1 : ZMod 5) zeroQueryKeyRecovery).IsQueryBounded 1 ∧
      sdhAdvantage 5 (elGamalKeyRecoveryToSDH (1 : ZMod 5) zeroQueryKeyRecovery) = 1 ∧
      ∀ A : SDHAdversary (ZMod 5) 5, A.IsQueryBounded 0 →
        sdhAdvantage 5 A = 1 / 5 ∧ sdhAdvantage 5 A ≠ 1 := by
  have hwin : elGamalKeyRecoveryAdvantage 5 (1 : ZMod 5) zeroQueryKeyRecovery = 1 := by
    simp only [elGamalKeyRecoveryAdvantage, Experiment.succProbability,
      elGamalKeyRecoveryExperiment, zeroQueryKeyRecovery, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, smul_eq_mul, mul_one, decide_true,
      PMF.bind_const]
    simp [Game.succProbability]
  refine ⟨fun u => OracleComp.IsCostBounded.pure u 0, hwin,
    isQueryBounded_elGamalKeyRecoveryToSDH (1 : ZMod 5)
      (fun u => OracleComp.IsCostBounded.pure u 0),
    by rw [sdhAdvantage_elGamalKeyRecoveryToSDH, hwin],
    fun A hA => ?_⟩
  have hAeq : sdhAdvantage 5 A = 1 / 5 := by
    rw [sdhAdvantage_of_isQueryBounded_zero 5 A hA, one_div, Nat.cast_ofNat]
  refine ⟨hAeq, ?_⟩
  rw [hAeq]
  norm_num

/-- External `module` clients can unfold all three explicit static-DH / ElGamal key-recovery
reductions in `DiffieHellman/Static.lean` by definitional equality. -/
example {G : Type} [AddCommGroup G] {q : ℕ} (g : G) (A : G → ProbComp (ZMod q))
    (S : SDHAdversary G q) (B : ElGamalKeyRecoveryAdversary G q) (u : G) :
    (dlToSDH g A =
        (do
          let v ← ProbOracleComp.query (spec := SDHSpec G) g
          ProbOracleComp.sample (A v))) ∧
      (sdhToElGamalKeyRecovery S u =
        ProbOracleComp.simulate (fun v => ProbOracleComp.query (-v, 0)) S) ∧
      (elGamalKeyRecoveryToSDH g B =
        (do
          let v ← ProbOracleComp.query (spec := SDHSpec G) g
          ProbOracleComp.simulate
            (fun ct : G × G => do
              let w ← ProbOracleComp.query (spec := SDHSpec G) ct.1
              return ct.2 - w)
            (B v))) :=
  ⟨rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.StaticDH

/-!
## Tests for Fixed-Group Algebraic Core of Zheng Signcryption (SDSS1 and SDSS2)

Executable `decide` checks, two-fork key extraction, and negative/forgery boundary witnesses for
`Cslib.Crypto.Protocols.Signcryption`:

1. **Completeness and `DecidableEq (Ciphertext _ _)` over `ZMod 7`:** `signcrypt1`/`unsigncrypt1`
   (`ct1Sample = ⟨0, 0, 4⟩`, `m = 4`) and `signcrypt2`/`unsigncrypt2` (`ct2Sample = ⟨1, 1, 3⟩`
   with `r = 1 ≠ 0`, `m = 5`) roundtrip concretely while distinguishing distinct ciphertexts.
2. **Two-fork sender extraction over `ZMod 7`:** equal recovered keys on distinct transcripts
   extract `xA = 3` (`3 • 2 = 6`) via `extractSK1` (`(0, 4)`, `(1, 3)`) and `extractSK2`
   (`(1, 3)`, `(3, 4)`).
3. **Negative and forgery boundaries:** zero-denominator collapses (`m = 1` for `SDSS1`, `m = 6` for
   `SDSS2`), keyless `c.s = 0` forgery `⟨4 + kdf7 0, hash7 0 4, 0⟩` rejection on both
   `unsigncrypt1` and `unsigncrypt2`, `yA`-independent `c.r = 0` rejection on `unsigncrypt2`,
   wrong-sender (`yA' = 2 • 2 ≠ 3 • 2`) and wrong-recipient (`xB' = 2 ≠ 5`) rejection, tampered
   `ct`/`r`/`s` rejection, and `g = 0` key degeneracy.
-/

namespace CslibFrontierTests.Crypto.Signcryption

open Cslib.Crypto.Protocols.Signcryption

section

/-- Toy hash function `H7 K m = 2 * K + m + 1` over `ZMod 7`. -/
def hash7 (K m : ZMod 7) : ZMod 7 :=
  2 * K + m + 1

/-- Toy KDF `kdf7 K = 3 * K` over `ZMod 7`. -/
def kdf7 (K : ZMod 7) : ZMod 7 :=
  3 * K

/-- Sample `SDSS1` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 4`). -/
def ct1Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 4

/-- Sample `SDSS2` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 5`,
with nonzero commitment `r = 1`). -/
def ct2Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 5

/-- `SDSS1` and `SDSS2` concrete completeness, recovered key checks, and `Ciphertext`
`DecidableEq` checks over `ZMod 7`. -/
theorem sdss_completeness_and_decidable_eq :
    recoverKey1 (2 : ZMod 7) (3 • 2) 5 ct1Sample.r ct1Sample.s = (1 : ZMod 7) ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ct1Sample = some 4 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5 ct2Sample.r ct2Sample.s = (1 : ZMod 7) ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ct2Sample = some 5 ∧
      (ct1Sample = ⟨0, 0, 4⟩) ∧
      (ct2Sample = ⟨1, 1, 3⟩) ∧
      (ct1Sample ≠ ⟨0, 0, 5⟩) := by
  decide +kernel

/-- Two-fork extraction recovers `xA = 3` (`3 • 2 = 6`) for both `SDSS1` and `SDSS2` over
`ZMod 7`. -/
theorem two_fork_sender_extraction :
    recoverKey1 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 4 =
        recoverKey1 (q := 7) (2 : ZMod 7) (3 • 2) 5 1 3 ∧
      extractSK1 (q := 7) 0 4 1 3 = 3 ∧
      extractSK1 (q := 7) 0 4 1 3 • (2 : ZMod 7) = 3 • 2 ∧
      recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 1 3 =
        recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 3 4 ∧
      extractSK2 (q := 7) 1 3 3 4 = 3 ∧
      extractSK2 (q := 7) 1 3 3 4 • (2 : ZMod 7) = 3 • 2 := by
  decide +kernel

/-- Sharp negative boundaries: zero-denominator collapses (`m = 1` for `SDSS1`, `m = 6` for
`SDSS2`), `c.s = 0` keyless forgery rejection on both schemes, `c.r = 0` rejection on `SDSS2`,
wrong-sender (`yA' = 2 • 2`) and wrong-recipient (`xB' = 2`) rejection, tampered `ct`/`r`/`s`,
and `g = 0` degeneracy. -/
theorem negative_boundaries :
    (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      recoverKey1 (2 : ZMod 7) (3 • 2) 5
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).r
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1) = none ∧
      (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).r
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6) = none ∧
      recoverKey1 (2 : ZMod 7) (3 • 2) 5 (hash7 0 4) 0 = 0 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5 (hash7 0 4) 0 = 0 ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨4 + kdf7 0, hash7 0 4, 0⟩ = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨4 + kdf7 0, hash7 0 4, 0⟩ = none ∧
      recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 1 = 5 • 2 ∧
      hash7 (5 • (2 : ZMod 7)) 0 = 0 ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨0 + kdf7 (5 • (2 : ZMod 7)), 0, 1⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (2 • 2) 5 ct1Sample = none ∧
      unsigncrypt2 hash7 kdf7 2 (2 • 2) 5 ct2Sample = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 2 ct1Sample = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 2 ct2Sample = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct + 1, ct1Sample.r, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r + 1, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r, ct1Sample.s + 1⟩ = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨ct2Sample.ct + 1, ct2Sample.r, ct2Sample.s⟩ = none ∧
      recoverKey1 (0 : ZMod 7) (3 • 0) 5 ct1Sample.r ct1Sample.s = 0 ∧
      recoverKey2 (0 : ZMod 7) (3 • 0) 5 ct2Sample.r ct2Sample.s = 0 := by
  decide +kernel

/-- Concrete word-level two-fork extractor evaluations over `primeFields`: `ZMod 7` recovers
`encNat 3` on both `SDSS1` (`⟨0, 4, 1, 3⟩`) and `SDSS2` (`⟨1, 3, 3, 4⟩`), while at `q = 2`
degenerate equal-denominator transcripts return `encNat 0` (matching `ZMod.inv_zero`). -/
example :
    let d7 : CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields.Desc := ⟨7, by decide⟩
    let d2 : CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields.Desc := ⟨2, by decide⟩
    sdss1ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨0, 4, 1, 3⟩) 0 (d7, []) = pure (Turing.MultiTapeTM.encNat 3) ∧
      sdss2ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨1, 3, 3, 4⟩) 0 (d7, []) = pure (Turing.MultiTapeTM.encNat 3) ∧
      sdss1ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨0, 1, 1, 1⟩) 0 (d2, []) = pure (Turing.MultiTapeTM.encNat 0) ∧
      sdss2ExtractDLAdversaryWord CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields
        (fun _ _ => pure ⟨1, 1, 1, 1⟩) 0 (d2, []) = pure (Turing.MultiTapeTM.encNat 0) := by
  simp only [sdss1ExtractDLAdversaryWord, sdss2ExtractDLAdversaryWord, sdss1ExtractDLAdversary,
    sdss2ExtractDLAdversary, ForkTranscriptWord.toForkTranscript, extractSK1, extractSK2,
    map_pure, pure_bind]
  refine ⟨congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide +kernel),
    congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide +kernel),
    congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide +kernel),
    congrArg (fun k => pure (Turing.MultiTapeTM.encNat k)) (by decide +kernel)⟩

end

end CslibFrontierTests.Crypto.Signcryption

/-!
## Tests for Word-Level Zheng Signcryption (`SDSS1` / `SDSS2`) and One-Time ROM IND-CPA

Exercises `CslibFrontier.Crypto.Computational.Signcryption.Scheme` and
`CslibFrontier.Crypto.Computational.Signcryption.Security` through ordinary `import`:

1. **Concrete `d23` word-level `SDSS1`/`SDSS2` completeness and rejection boundaries:** positive
   round-trips via `run_unsigncryptOracle_eq` and `run_unsigncryptOracle_signcryptOracleProb`, plus
   negative rejection checks via `run_unsigncryptOracle_reject`, `run_signcryptOracleProb_reject`,
   `run_signcryptOracleProb_sdss2_r_pos`, and `signcryptWithCoinsDet_eq_none_iff` (identity keys
   `F.encode d 0`, zero/multiple-of-`q` secret keys and nonces, vanishing `signcryptDen`, `c.s = 0`,
   `SDSS2` `r % q = 0` / `c.r = 0` versus `SDSS1` `r = 0` acceptance, out-of-subgroup and
   out-of-range `yAWord`/`yBWord`, mismatched plaintext and ciphertext lengths, and non-canonical
   malleated scalars `r + 11` / `s + 11` congruent modulo `q = 11`), together with universal
   regression checks across every `DecodablePrimeOrderGroupFamily` and both variants.
2. **Certified one-time ROM adversary (`toySigncryptAdversary`):** bounded `.kdf`/`.hash` queries
   with uniform strict-PPT certificate `isPPT_toySigncryptAdversary`.
3. **Zero-key neutralization and universal constant-setup refutation:** `signcryptZeroKeyAdversary`
   has exact advantage `0` (`advantage_signcryptROMGame_zeroKey_eq_zero`), while
   `signcryptUnitNonceAdversary` refutes `SigncryptROMOneTimeINDCPA` on `fun _ => PMF.pure d23`
   with `msgLen _ := 1` (`not_signcryptROMOneTimeINDCPA_constSetup`).
-/
namespace CslibFrontierTests.Crypto.SigncryptionSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Signcryption Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- The Schnorr subgroup of order `11` in `(ZMod 23)ˣ`, generated by `2`. -/
private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Toy `4`-bit KDF on `d23`: takes the first 4 bits of the canonical element encoding. -/
private def toyKDF4 (x : schnorrDecodableGroups.Carrier d23) : BitString 4 :=
  BitString.ofList 4 (schnorrDecodableGroups.encode d23 x)

/-- Toy hash function on `d23` returning `1 : ZMod (order d23)`. -/
private def toyH1 (_p : schnorrDecodableGroups.Carrier d23 × List Bool) :
    ZMod (schnorrDecodableGroups.order d23) :=
  1

private theorem d23_word_boundaries (m4 : BitString 4) :
    let g := schnorrDecodableGroups.generator d23
    let yA := ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) • g
    let yB := ((5 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) • g
    let oracle : SigncryptOp × List Bool → ProbComp (List Bool) :=
      fun req => (pure (signcryptROAnswer schnorrDecodableGroups d23 toyKDF4 toyH1 req) :
        ProbComp (List Bool))
    let H := fun K (u : BitString 4) => toyH1 (K, List.ofFn u)
    let raw1 := Protocols.Signcryption.signcrypt1 H toyKDF4 yB
      ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23))
      ((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) m4
    let raw2 := Protocols.Signcryption.signcrypt2 H toyKDF4 yB
      ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23))
      ((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) m4
    let ct1 : SigncryptCiphertext := { ct := List.ofFn raw1.ct, r := raw1.r.val, s := raw1.s.val }
    let ct2 : SigncryptCiphertext := { ct := List.ofFn raw2.ct, r := raw2.r.val, s := raw2.s.val }
    let ct1BadR : SigncryptCiphertext := { ct1 with r := ct1.r + 11 }
    let ct1BadS : SigncryptCiphertext := { ct1 with s := ct1.s + 11 }
    (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (schnorrDecodableGroups.encode d23 yA) 5 ct1).run oracle = pure (some (List.ofFn m4)) ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (schnorrDecodableGroups.encode d23 yA) 5 { ct1 with s := 0 }).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23
        (schnorrDecodableGroups.encode d23 yA) 5 { ct2 with r := 0 }).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (5 : ℕ).bits 5 ct1).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (schnorrDecodableGroups.encode d23 yA) 5 { ct1 with ct := [true] }).run oracle =
        pure none ∧
      (ct1BadR ≠ ct1 ∧
        ct1BadR.r % schnorrDecodableGroups.order d23 = ct1.r % schnorrDecodableGroups.order d23 ∧
        (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
          (schnorrDecodableGroups.encode d23 yA) 5 ct1BadR).run oracle = pure none) ∧
      (ct1BadS ≠ ct1 ∧
        ct1BadS.s % schnorrDecodableGroups.order d23 = ct1.s % schnorrDecodableGroups.order d23 ∧
        (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
          (schnorrDecodableGroups.encode d23 yA) 5 ct1BadS).run oracle = pure none) := by
  intro g yA yB oracle H raw1 raw2 ct1 ct2 ct1BadR ct1BadS
  have hord : schnorrDecodableGroups.order d23 = 11 := rfl
  have h4ne : ((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by rw [hord]; omega), ZMod.val_zero] at hv
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : NeZero (schnorrDecodableGroups.order d23) :=
      ⟨(schnorrDecodableGroups.prime_order d23).ne_zero⟩
    have hyAne : yA ≠ 0 := by
      intro h0
      have h3 : ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) = 0 :=
        schnorrDecodableGroups.smul_generator_injective d23 (by simpa [yA] using h0)
      have hv := congrArg ZMod.val h3
      rw [ZMod.val_natCast_of_lt (by rw [hord]; omega), ZMod.val_zero] at hv
      omega
    rw [run_unsigncryptOracle_eq schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 toyKDF4 toyH1
      yA hyAne 5 (by rw [hord]; omega) ct1 (by simp [ct1]) (ZMod.val_lt raw1.r)
      (ZMod.val_lt raw1.s)]
    have hprotEq :
        (⟨BitString.ofList 4 ct1.ct,
          ((ct1.r : ℕ) : ZMod (schnorrDecodableGroups.order d23)),
          ((ct1.s : ℕ) : ZMod (schnorrDecodableGroups.order d23))⟩ :
          Protocols.Signcryption.Ciphertext (BitString 4) (schnorrDecodableGroups.order d23)) =
          raw1 := by
      ext1
      · simpa [ct1] using BitString.ofList_ofFn raw1.ct
      · simp [ct1]
      · simp [ct1]
    have hden : H (((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) • yB) m4 +
        ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) ≠ 0 := by
      change (1 : ZMod (schnorrDecodableGroups.order d23)) + (3 : ℕ) ≠ 0
      have hsum : (1 : ZMod (schnorrDecodableGroups.order d23)) + (3 : ℕ) = (4 : ℕ) := by
        norm_cast
      rw [hsum]
      exact h4ne
    have hcomp := Protocols.Signcryption.unsigncrypt1_signcrypt1 H toyKDF4
      (schnorrDecodableGroups.generator d23) ((3 : ℕ) : ZMod (schnorrDecodableGroups.order d23))
      ((5 : ℕ) : ZMod (schnorrDecodableGroups.order d23))
      ((4 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) m4 h4ne hden
    rw [hprotEq]
    change (pure (Option.map List.ofFn _) : ProbComp (Option (List Bool))) =
      pure (some (List.ofFn m4))
    rw [hcomp]
    rfl
  · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
      5 { ct1 with s := 0 } (by simp)
  · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23 oracle _
      5 { ct2 with r := 0 } (by simp)
  · have his : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
      (schnorrDecodableGroups_isElem _).trans (by decide)
    exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
      5 ct1 (Or.inl his)
  · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
      5 { ct1 with ct := [true] } (by simp)
  · refine ⟨fun h => ?_, by simp [ct1BadR, hord], ?_⟩
    · have hr := congrArg SigncryptCiphertext.r h
      dsimp only [ct1BadR] at hr
      omega
    · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
        5 ct1BadR (by simp [ct1BadR, hord])
  · refine ⟨fun h => ?_, by simp [ct1BadS, hord], ?_⟩
    · have hs := congrArg SigncryptCiphertext.s h
      dsimp only [ct1BadS] at hs
      omega
    · exact run_unsigncryptOracle_reject schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 oracle _
        5 ct1BadS (by simp [ct1BadS, hord])

/-- Concrete `d23` zero-key, zero-nonce, zero-denominator rejection checks and positive `SDSS1` /
`SDSS2` round-trip witnesses. -/
theorem d23_zero_key_nonce_and_roundtrip (m4 : BitString 4) :
    let F := schnorrDecodableGroups.toPrimeOrderGroupFamily
    let g := schnorrDecodableGroups.generator d23
    let yA := ((3 : ℕ) : ZMod (F.order d23)) • g
    let yB := ((5 : ℕ) : ZMod (F.order d23)) • g
    let oracle : SigncryptOp × List Bool → ProbComp (List Bool) :=
      fun req => (pure (signcryptROAnswer schnorrDecodableGroups d23 toyKDF4 toyH1 req) :
        ProbComp (List Bool))
    let ctDummy : SigncryptCiphertext := ⟨List.ofFn m4, 1, 1⟩
    (⟨F.encode d23 0, 0⟩ ∉ (ProbComp.eval (signcryptKeyGenProb F 8 d23)).support) ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (F.encode d23 0) 5 ctDummy).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23
        (F.encode d23 0) 5 ctDummy).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        (F.encode d23 yA) 0 ctDummy).run oracle = pure none ∧
      (unsigncryptOracle schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23
        (F.encode d23 yA) 11 ctDummy).run oracle = pure none ∧
      (signcryptOracleProb schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 (F.encode d23 0) 3
        (List.ofFn m4)).run oracle = pure none ∧
      (signcryptOracleProb schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23 (F.encode d23 yB) 0
        (List.ofFn m4)).run oracle = pure none ∧
      signcryptWithCoinsDet F .sdss1 4 d23 3 4 [false, false, false, false] 8 (List.ofFn m4) =
        none ∧
      signcryptWithCoinsDet F .sdss2 4 d23 3 4 [false, false, false, false] 7 (List.ofFn m4) =
        none ∧
      (∀ v c, some c ∈ (ProbComp.eval ((signcryptOracleProb schnorrDecodableGroups v (fun _ => 4)
          8 d23 (F.encode d23 yB) 3 (List.ofFn m4)).run oracle)).support →
        0 < c.s ∧ c.s < F.order d23 ∧
          (unsigncryptOracle schnorrDecodableGroups v (fun _ => 4) 8 d23
            (F.encode d23 yA) 5 c).run oracle = pure (some (List.ofFn m4))) := by
  intro F g yA yB oracle ctDummy
  have hord : schnorrDecodableGroups.order d23 = 11 := rfl
  have hdenZero (v : Variant) (r : ℕ)
      (hz : ((signcryptDen F v d23 r 3 : ℕ) : ZMod (F.order d23)) = 0) :
      signcryptDen F v d23 r 3 = 0 := by
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (signcryptDen_lt F v d23 r 3), ZMod.val_zero] at hv
    exact hv
  have hden1 : signcryptDen F .sdss1 d23 8 3 = 0 := hdenZero .sdss1 8 (by
    rw [natCast_signcryptDen]
    change (8 : ZMod 11) + 3 = 0
    decide)
  have hden2 : signcryptDen F .sdss2 d23 7 3 = 0 := hdenZero .sdss2 7 (by
    rw [natCast_signcryptDen]
    change (1 : ZMod 11) + 3 * 7 = 0
    decide)
  refine ⟨fun h0 => (mem_support_signcryptKeyGenProb h0).2.2.2 rfl,
    run_unsigncryptOracle_reject _ .sdss1 _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)),
    run_unsigncryptOracle_reject _ .sdss2 _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)),
    run_unsigncryptOracle_reject _ .sdss1 _ _ _ _ _ _ _ (by simp),
    run_unsigncryptOracle_reject _ .sdss2 _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by
      rw [hord])))),
    run_signcryptOracleProb_reject _ .sdss1 _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)),
    run_signcryptOracleProb_reject _ .sdss2 _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by simp)))),
    (signcryptWithCoinsDet_eq_none_iff F .sdss1 4 d23 3 4 _ 8 _).mpr
      (Or.inr (Or.inr (Or.inl hden1))),
    (signcryptWithCoinsDet_eq_none_iff F .sdss2 4 d23 3 4 _ 7 _).mpr
      (Or.inr (Or.inr (Or.inl hden2))),
    fun v c hc => ?_⟩
  have hs := run_signcryptOracleProb_s_pos schnorrDecodableGroups v (fun _ => 4) 8 d23 oracle
    (F.encode d23 yB) (List.ofFn m4) 3 hc
  have hrt := run_unsigncryptOracle_signcryptOracleProb schnorrDecodableGroups v (fun _ => 4) 8 d23
    toyKDF4 toyH1 3 5 (List.ofFn m4) (by simpa only [yB, g, F] using hc)
  exact ⟨hs.1, hs.2, hrt⟩

/-- Universal regression check across every `DecodablePrimeOrderGroupFamily` and both variants
(`SDSS1` / `SDSS2`): zero keys, identity public keys, non-canonical receiver keys, wrong message
lengths, zero nonces, `SDSS2` zero hash residues (`r % q = 0`), and vanishing denominators are
unconditionally rejected, and every accepted `signcryptOracleProb` output has `0 < c.s < q` (plus
`0 < c.r < q` for `SDSS2`). -/
theorem universal_signcryption_zero_key_nonce_rejected
    (F : DecodablePrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (oracle : SigncryptOp × List Bool → ProbComp (List Bool))
    (yAWord yBWord m pad : List Bool) (xA xB k r t : ℕ) (c : SigncryptCiphertext) :
    (⟨F.encode d 0, 0⟩ ∉
        (ProbComp.eval (signcryptKeyGenProb F.toPrimeOrderGroupFamily n d)).support) ∧
      (unsigncryptOracle F v msgLen n d (F.encode d 0) xB c).run oracle = pure none ∧
      (unsigncryptOracle F v msgLen n d yAWord 0 c).run oracle = pure none ∧
      (signcryptOracleProb F v msgLen n d (F.encode d 0) xA m).run oracle = pure none ∧
      (signcryptOracleProb F v msgLen n d yBWord 0 m).run oracle = pure none ∧
      (F.isElem (d, yBWord) = false →
        (signcryptOracleProb F v msgLen n d yBWord xA m).run oracle = pure none ∧
          (signcryptOracleWithNonce F v msgLen n d yBWord xA m k).run oracle = pure none) ∧
      (m.length ≠ msgLen n →
        signcryptWithCoinsDet F.toPrimeOrderGroupFamily v (msgLen n) d xA k pad r m = none ∧
          (signcryptOracleProb F v msgLen n d yBWord xA m).run oracle = pure none ∧
          (signcryptOracleWithNonce F v msgLen n d yBWord xA m k).run oracle = pure none) ∧
      signcryptWithCoinsDet F.toPrimeOrderGroupFamily .sdss2 (msgLen n) d xA k pad
        (t * F.order d) m = none ∧
      (some c ∈ (ProbComp.eval ((signcryptOracleProb F v msgLen n d yBWord xA m).run
          oracle)).support → 0 < c.s ∧ c.s < F.order d) ∧
      (some c ∈ (ProbComp.eval ((signcryptOracleProb F .sdss2 msgLen n d yBWord xA m).run
          oracle)).support → 0 < c.r ∧ c.r < F.order d) ∧
      (signcryptDen F.toPrimeOrderGroupFamily v d (r % F.order d) xA = 0 →
        signcryptWithCoinsDet F.toPrimeOrderGroupFamily v (msgLen n) d xA k pad r m = none) :=
  ⟨fun h0 => (mem_support_signcryptKeyGenProb h0).2.2.2 rfl,
    run_unsigncryptOracle_reject F v msgLen n d oracle (F.encode d 0) xB c (by simp),
    run_unsigncryptOracle_reject F v msgLen n d oracle yAWord 0 c (by simp),
    run_signcryptOracleProb_reject F v msgLen n d oracle (F.encode d 0) m xA (Or.inr (Or.inl rfl)),
    run_signcryptOracleProb_reject F v msgLen n d oracle yBWord m 0
      (Or.inr (Or.inr (Or.inl (by simp)))),
    fun hyB => ⟨run_signcryptOracleProb_reject F v msgLen n d oracle yBWord m xA (Or.inl hyB),
      by simp [signcryptOracleWithNonce, hyB]⟩,
    fun hlen =>
      ⟨(signcryptWithCoinsDet_eq_none_iff F.toPrimeOrderGroupFamily v (msgLen n) d xA k pad r m).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr hlen)))),
        run_signcryptOracleProb_reject F v msgLen n d oracle yBWord m xA
          (Or.inr (Or.inr (Or.inr hlen))),
        by simp [signcryptOracleWithNonce, hlen]⟩,
    (signcryptWithCoinsDet_eq_none_iff F.toPrimeOrderGroupFamily .sdss2 (msgLen n) d xA k pad
      (t * F.order d) m).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.mul_mod_left _ _⟩)))),
    fun hc => run_signcryptOracleProb_s_pos F v msgLen n d oracle yBWord m xA hc,
    fun hc => run_signcryptOracleProb_sdss2_r_pos F msgLen n d oracle yBWord m xA hc,
    fun hden => (signcryptWithCoinsDet_eq_none_iff F.toPrimeOrderGroupFamily v (msgLen n) d
      xA k pad r m).mpr (Or.inr (Or.inr (Or.inl hden)))⟩

/-- Concrete `d23` regression tests for `SDSS2` zero-hash rejection (versus `SDSS1` zero-hash
acceptance and round-trip), non-canonical/out-of-subgroup receiver key rejection, and wrong
message length rejection. -/
theorem d23_sdss2_zero_r_nonElem_and_msgLen_boundaries (m4 : BitString 4) :
    let F := schnorrDecodableGroups.toPrimeOrderGroupFamily
    let g := schnorrDecodableGroups.generator d23
    let yA := ((3 : ℕ) : ZMod (F.order d23)) • g
    let yB := ((5 : ℕ) : ZMod (F.order d23)) • g
    let toyH0 : schnorrDecodableGroups.Carrier d23 × List Bool →
        ZMod (schnorrDecodableGroups.order d23) := fun _ => 0
    let ro0 : SigncryptOp × List Bool → ProbComp (List Bool) :=
      fun req => (pure (signcryptROAnswer schnorrDecodableGroups d23 toyKDF4 toyH0 req) :
        ProbComp (List Bool))
    let roNil : SigncryptOp × List Bool → ProbComp (List Bool) := fun _ => pure []
    (∀ c, some c ∉ (ProbComp.eval ((signcryptOracleProb schnorrDecodableGroups .sdss2
        (fun _ => 4) 8 d23 (F.encode d23 yB) 3 (List.ofFn m4)).run ro0)).support) ∧
      (∀ c, some c ∉ (ProbComp.eval ((signcryptOracleProb schnorrDecodableGroups .sdss2
        (fun _ => 4) 8 d23 (F.encode d23 yB) 3 (List.ofFn m4)).run roNil)).support) ∧
      (∃ c, c.r = 0 ∧ some c ∈ (ProbComp.eval ((signcryptOracleProb schnorrDecodableGroups .sdss1
          (fun _ => 4) 8 d23 (F.encode d23 yB) 3 (List.ofFn m4)).run ro0)).support ∧
        (unsigncryptOracle schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
          (F.encode d23 yA) 5 c).run ro0 = pure (some (List.ofFn m4))) ∧
      (∀ v, (signcryptOracleProb schnorrDecodableGroups v (fun _ => 4) 8 d23 (5 : ℕ).bits 3
          (List.ofFn m4)).run ro0 = pure none) ∧
      (∀ v, (signcryptOracleWithNonce schnorrDecodableGroups v (fun _ => 4) 8 d23 (24 : ℕ).bits 3
          (List.ofFn m4) 4).run ro0 = pure none) ∧
      (∀ v, (signcryptOracleProb schnorrDecodableGroups v (fun _ => 4) 8 d23 (F.encode d23 yB) 3
          [true]).run ro0 = pure none) ∧
      (∀ v, signcryptWithCoinsDet F v 4 d23 3 4 [false, false, false, false] 1
          [true, false, true, false, true] = none) := by
  intro F g yA yB toyH0 ro0 roNil
  have hyBne : yB ≠ 0 := fun h0 => by
    have h5 : ((5 : ℕ) : ZMod (schnorrDecodableGroups.order d23)) = 0 :=
      schnorrDecodableGroups.smul_generator_injective d23 (by simpa only [yB, zero_smul] using h0)
    have hv := congrArg ZMod.val h5
    rw [ZMod.val_natCast_of_lt (by decide), ZMod.val_zero] at hv
    omega
  have his5 : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have his24 : schnorrDecodableGroups.isElem (d23, (24 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_,
    fun v => run_signcryptOracleProb_reject _ v _ _ _ _ _ _ _ (Or.inl his5),
    fun v => by simp [signcryptOracleWithNonce, his24],
    fun v => run_signcryptOracleProb_reject _ v _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (by simp)))),
    fun v => (signcryptWithCoinsDet_eq_none_iff F v 4 d23 3 4 _ 1 _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (by simp)))))⟩
  · rw [run_signcryptOracleProb_eq schnorrDecodableGroups .sdss2 (fun _ => 4) 8 d23 toyKDF4 toyH0
      yB hyBne 3 (by decide) (List.ofFn m4) (by simp)] at hc
    simp only [toyH0, true_and, or_true, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff]
      at hc
    rcases hc with ⟨_, _, hnone⟩
    cases hnone
  · dsimp only [signcryptOracleProb] at hc
    split_ifs at hc with houter
    · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hc
      rcases hc with ⟨k, _, hwith⟩
      dsimp only [signcryptOracleWithNonce, roNil] at hwith
      split_ifs at hwith with hinner
      · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
          ProbOracleComp.run_pure, map_pure, pure_bind, List.take_nil,
          show ofBits [] = 0 from rfl,
          (signcryptWithCoinsDet_eq_none_iff schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss2
            4 d23 3 k [] 0 (List.ofFn m4)).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hwith
        cases hwith
      · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hwith
        cases hwith
    · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
      cases hc
  · obtain ⟨k, hk⟩ := PMF.support_nonempty
      (ProbComp.eval (schnorrDecodableGroups.toPrimeOrderGroupFamily.sampleNonzeroExp 8 d23))
    have hden : signcryptDen F .sdss1 d23 0 3 ≠ 0 := fun h0 => by
      have hcast := natCast_signcryptDen F .sdss1 d23 0 3
      rw [h0, Nat.cast_zero] at hcast
      have hne : (0 : ZMod 11) ≠ 0 + 3 := by decide
      exact hne hcast
    let c0 := Protocols.Signcryption.signcrypt1
      (fun K (u : BitString 4) => toyH0 (K, List.ofFn u)) toyKDF4 yB
      ((3 : ℕ) : ZMod (F.order d23)) (k : ZMod (F.order d23)) (BitString.ofList 4 (List.ofFn m4))
    let c : SigncryptCiphertext := ⟨List.ofFn c0.ct, c0.r.val, c0.s.val⟩
    have hc : some c ∈ (ProbComp.eval ((signcryptOracleProb schnorrDecodableGroups .sdss1
        (fun _ => 4) 8 d23 (F.encode d23 yB) 3 (List.ofFn m4)).run ro0)).support := by
      rw [run_signcryptOracleProb_eq schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23 toyKDF4 toyH0
        yB hyBne 3 (by decide) (List.ofFn m4) (by simp),
        ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨k, hk, by simp [toyH0, hden, c, c0, F]⟩
    exact ⟨c, by simp [c, c0, Protocols.Signcryption.signcrypt1, toyH0], hc,
      run_unsigncryptOracle_signcryptOracleProb schnorrDecodableGroups .sdss1 (fun _ => 4) 8 d23
        toyKDF4 toyH0 3 5 (List.ofFn m4) (by simpa only [yB, g, F] using hc)⟩

/-- Toy word-level outsider one-time ROM IND-CPA adversary making bounded `.kdf`/`.hash` queries
in `choose` and one bounded `.kdf` query in `guess`. -/
private def toySigncryptAdversary :
    WordSigncryptAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily where
  choose n pks := do
    let k ← List.take 4 <$> ProbOracleComp.query (.kdf, List.take n pks.senderPublicKey)
    let h ← List.take n <$> ProbOracleComp.query (.hash, List.take n pks.receiverPublicKey)
    return ⟨[false, false, false, false], [true, true, true, true], k ++ h⟩
  guess input := do
    let probe ← List.take 4 <$> ProbOracleComp.query (.kdf, List.take 4 input.ciphertext.ct)
    return input.state == probe

private theorem isPPT_toySigncryptChoose :
    IsOraclePPTOn
      (encProd encUnary (encSigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily))
      encSigncryptChoice (fun x => toySigncryptAdversary.choose x.1 x.2) := by
  have hkdf : IsOraclePPTOn (Operation := SigncryptOp)
      (encProd encUnary (encSigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily))
      encBits (fun x => List.take 4 <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.kdf, List.take x.1 x.2.senderPublicKey)) :=
    IsOraclePPTOn.query_take SigncryptOp.kdf (by polytime) (by polytime)
  have hhash : IsOraclePPTOn (Operation := SigncryptOp)
      (encProd (encProd encUnary
        (encSigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily)) encBits)
      encBits (fun p => List.take p.1.1 <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.hash, List.take p.1.1 p.1.2.receiverPublicKey)) :=
    IsOraclePPTOn.query_take SigncryptOp.hash (by polytime) (by polytime)
  have hmk : ComputableInPolyTime
      (fun q : ((ℕ × SigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily) ×
        List Bool) × List Bool =>
          (⟨[false, false, false, false], [true, true, true, true],
            q.1.2 ++ q.2⟩ : SigncryptChoice))
      (encProd (encProd (encProd encUnary
        (encSigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily)) encBits) encBits)
      encSigncryptChoice := by
    realize_ppt
  have htail := hhash.map_with
    (f := fun p h => (⟨[false, false, false, false], [true, true, true, true],
      p.2 ++ h⟩ : SigncryptChoice))
    hmk
  exact (hkdf.bind_with
    (second := fun x k =>
      (fun h => (⟨[false, false, false, false], [true, true, true, true],
        k ++ h⟩ : SigncryptChoice)) <$>
        (List.take x.1 <$> ProbOracleComp.query (.hash, List.take x.1 x.2.receiverPublicKey)))
    htail).congr fun _ _ _ _ => by simp [toySigncryptAdversary, bind_pure_comp]

private theorem isPPT_toySigncryptGuess :
    IsOraclePPTOn
      (encSigncryptGuessInput schnorrDecodableGroups.toPrimeOrderGroupFamily)
      encBool toySigncryptAdversary.guess := by
  have hq : IsOraclePPTOn (Operation := SigncryptOp)
      (encSigncryptGuessInput schnorrDecodableGroups.toPrimeOrderGroupFamily) encBits
      (fun input => List.take 4 <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.kdf, List.take 4 input.ciphertext.ct)) :=
    IsOraclePPTOn.query_take SigncryptOp.kdf (by polytime) (by polytime)
  exact (hq.map_with (f := fun input probe => input.state == probe) (by polytime)).congr
    fun _ _ _ _ => by simp [toySigncryptAdversary, bind_pure_comp]

private theorem isPPT_toySigncryptAdversary : toySigncryptAdversary.IsPPT :=
  ⟨isPPT_toySigncryptChoose, isPPT_toySigncryptGuess⟩

example : WordSigncryptAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily :=
  toySigncryptAdversary

example : toySigncryptAdversary.IsPPT := isPPT_toySigncryptAdversary

example : ¬ SigncryptROMOneTimeINDCPA schnorrDecodableGroups .sdss1
    (fun _ => PMF.pure d23) (fun _ => 1) ∧
    ¬ SigncryptROMOneTimeINDCPA schnorrDecodableGroups .sdss2
      (fun _ => PMF.pure d23) (fun _ => 1) :=
  ⟨not_signcryptROMOneTimeINDCPA_constSetup schnorrDecodableGroups .sdss1 d23
      (ComputableInPolyTime.const 1) (Filter.Eventually.of_forall fun _ => le_rfl).frequently
      (Or.inl rfl),
    not_signcryptROMOneTimeINDCPA_constSetup schnorrDecodableGroups .sdss2 d23
      (ComputableInPolyTime.const 1) (Filter.Eventually.of_forall fun _ => le_rfl).frequently
      (Or.inr (by decide))⟩

/-! ### Concrete and finite-control signcryption security checks -/

section ConcreteTests

open Cslib.Probability Cslib.Encoding Turing.MultiTapeTM
open scoped NNReal ENNReal

private def d47 : schnorrDecodableGroups.Desc :=
  ({ modulus := 47
     order := 23
     generatorResidue := 2
     prime_modulus := by decide
     prime_order := by decide
     one_lt_generator := by decide
     generator_lt := by decide
     generator_pow := by decide } : SchnorrGroup.Desc)

-- Non-vacuous concrete `< 1` regimes on `d47` (`q = 23`, `n = 10`) at the exact trivial-solver
-- values `45 / 529` (`wordZeroCDHSolver` at `(1, 2)`) and `990 / 12167` (zero-element DDH at
-- `(0, 1)`), plus positive `unitNonce` gap, ciphertext-reading `0`-query, and accepted `[] = []`
-- `msgLen = 0` checks.
example :
    signcryptConcreteError 1 2 10 (23 : ℝ≥0)⁻¹ (45 / 529) < 1 ∧
      signcryptConcreteError 0 1 10 (23 : ℝ≥0)⁻¹ (990 / 12167 + (23 : ℝ≥0)⁻¹) < 1 ∧
      0 < (23 : ℝ≥0)⁻¹ - 1 / (2 : ℝ≥0) ^ 10 ∧
      0 < ((21 : ℝ≥0) / (23 * 22)) - 1 / (2 : ℝ≥0) ^ 10 ∧
      Game.advantage
        (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d47) (fun _ => 1)
          { choose := fun _ _ => pure ⟨[false], [true], []⟩
            guess := fun inp => pure (inp.ciphertext.ct.headD false) }
          false 10)
        (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d47) (fun _ => 1)
          { choose := fun _ _ => pure ⟨[false], [true], []⟩
            guess := fun inp => pure (inp.ciphertext.ct.headD false) }
          true 10) = 0 ∧
      Game.advantage
        (signcryptROMGame schnorrDecodableGroups .sdss2
          (fun _ => PMF.pure d47) (fun _ => 0)
          { choose := fun _ _ => pure ⟨[], [], []⟩
            guess := fun inp => pure (decide (inp.ciphertext.r == 0)) }
          false 10)
        (signcryptROMGame schnorrDecodableGroups .sdss2
          (fun _ => PMF.pure d47) (fun _ => 0)
          { choose := fun _ _ => pure ⟨[], [], []⟩
            guess := fun inp => pure (decide (inp.ciphertext.r == 0)) }
          true 10) = 0 := by
  have hQ₁ : ∀ d ∈ (PMF.pure d47).support, ∀ yA yB : schnorrDecodableGroups.Carrier d,
      (({ choose := fun _ _ => pure ⟨[false], [true], []⟩,
          guess := fun inp => pure (inp.ciphertext.ct.headD false) } :
          WordSigncryptAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily).choose 10
        ⟨d, schnorrDecodableGroups.encode d yA,
          schnorrDecodableGroups.encode d yB⟩).IsQueryBounded 0 :=
    fun _ _ _ _ => .pure _ 0
  have hQ₂ : ∀ d ∈ (PMF.pure d47).support,
      ∀ (yA yB : schnorrDecodableGroups.Carrier d) (sStar rStar : ℕ) (ctStar : List Bool)
        (oracle : SigncryptOp × List Bool →
          StateT (RandomOracle.Cache fun (_ : SigncryptOp × List Bool) => List Bool) PMF
            (List Bool))
        (choice : SigncryptChoice)
        (cache₁ : RandomOracle.Cache fun (_ : SigncryptOp × List Bool) => List Bool),
        sStar < schnorrDecodableGroups.order d →
        rStar < schnorrDecodableGroups.order d →
        ctStar.length = 1 →
        (choice, cache₁) ∈
          (ProbOracleComp.runWith oracle (pure ⟨[false], [true], []⟩)
            (fun (_ : SigncryptOp × List Bool) => none)).support →
        (pure (ctStar.headD false) : FunctionOracleComp SigncryptOp Bool).IsQueryBounded 0 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .pure _ 0
  refine ⟨by simp only [signcryptConcreteError]; norm_num,
    by simp only [signcryptConcreteError]; norm_num,
    by norm_num,
    by norm_num,
    advantage_signcryptROMGame_zeroQuery schnorrDecodableGroups .sdss1
      (fun _ => PMF.pure d47) (fun _ => 1) _ 10 hQ₁ hQ₂,
    advantage_signcryptROMGame_msgLen_zero schnorrDecodableGroups
      .sdss2 (fun _ => PMF.pure d47)
      { choose := fun _ _ => pure ⟨[], [], []⟩
        guess := fun inp => pure (decide (inp.ciphertext.r == 0)) } rfl⟩

-- Non-trivial `(0, 1)`-query CDH and DDH bounds on `signcryptUnitNonceAdversary` at `d47`.
example :
    (signcryptROMGame schnorrDecodableGroups .sdss1
        (fun _ => PMF.pure d47) (fun _ => 1)
        (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
        false 10).advantage
        (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d47) (fun _ => 1)
          (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          true 10) ≤
      signcryptConcreteError 0 1 10 (23 : ℝ≥0)⁻¹
        (Game.succProbability (schnorrDecodableGroups.cdhWordGame (fun _ => PMF.pure d47)
          (signcryptToWordCDHAdversary schnorrDecodableGroups .sdss1 (fun _ => 1)
            (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
              (fun _ => 1))) 10)) ∧
      (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d47) (fun _ => 1)
          (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          false 10).advantage
          (signcryptROMGame schnorrDecodableGroups .sdss1
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
              (fun _ => 1))
            true 10) ≤
        signcryptConcreteError 0 1 10 (23 : ℝ≥0)⁻¹
          (Game.advantage
            (schnorrDecodableGroups.ddhRealGame (fun _ => PMF.pure d47)
              (schnorrDecodableGroups.cdhToDDHDistinguisher
                (signcryptToCDHAdversary schnorrDecodableGroups .sdss1 (fun _ => 1)
                  (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
                    (fun _ => 1)))) 10)
            (schnorrDecodableGroups.ddhRandomGame (fun _ => PMF.pure d47)
              (schnorrDecodableGroups.cdhToDDHDistinguisher
                (signcryptToCDHAdversary schnorrDecodableGroups .sdss1 (fun _ => 1)
                  (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
                    (fun _ => 1)))) 10) + (23 : ℝ≥0)⁻¹) := by
  let F := schnorrDecodableGroups.toPrimeOrderGroupFamily
  let adv := signcryptUnitNonceAdversary F (fun _ => 1)
  have hQ₁ : ∀ d ∈ (PMF.pure d47).support, ∀ yA yB : schnorrDecodableGroups.Carrier d,
      (adv.choose 10 ⟨d, schnorrDecodableGroups.encode d yA,
        schnorrDecodableGroups.encode d yB⟩).IsQueryBounded 0 := fun d _ yA yB =>
    (isQueryBounded_signcryptUnitNonceAdversary F (fun _ => 1) 10
      ⟨d, schnorrDecodableGroups.encode d yA, schnorrDecodableGroups.encode d yB⟩
      ⟨10, ⟨d47, [], []⟩, ⟨[], 0, 0⟩, []⟩).1
  have hQ₂ : ∀ d ∈ (PMF.pure d47).support,
      ∀ (yA yB : schnorrDecodableGroups.Carrier d) (sStar rStar : ℕ) (ctStar : List Bool)
        (oracle : SigncryptOp × List Bool →
          StateT (RandomOracle.Cache fun (_ : SigncryptOp × List Bool) => List Bool) PMF
            (List Bool))
        (choice : SigncryptChoice)
        (cache₁ : RandomOracle.Cache fun (_ : SigncryptOp × List Bool) => List Bool),
        sStar < schnorrDecodableGroups.order d → rStar < schnorrDecodableGroups.order d →
        ctStar.length = 1 →
        (choice, cache₁) ∈ (ProbOracleComp.runWith oracle (adv.choose 10 ⟨d,
          schnorrDecodableGroups.encode d yA, schnorrDecodableGroups.encode d yB⟩)
          (fun (_ : SigncryptOp × List Bool) => none)).support →
        (adv.guess ⟨10, ⟨d, schnorrDecodableGroups.encode d yA,
          schnorrDecodableGroups.encode d yB⟩, ⟨ctStar, rStar, sStar⟩,
          choice.state⟩).IsQueryBounded 1 :=
    fun d _ yA yB sStar rStar ctStar _ choice _ _ _ _ _ =>
      (isQueryBounded_signcryptUnitNonceAdversary F (fun _ => 1) 10 ⟨d47, [], []⟩
        ⟨10, ⟨d, schnorrDecodableGroups.encode d yA, schnorrDecodableGroups.encode d yB⟩,
          ⟨ctStar, rStar, sStar⟩, choice.state⟩).2
  have havg : (∑' d, PMF.pure d47 d * (schnorrDecodableGroups.order d : ℝ≥0∞)⁻¹).toNNReal =
      (23 : ℝ≥0)⁻¹ := by
    rw [tsum_eq_single d47 (fun d hd => by simp [PMF.pure_apply, hd])]
    simp [PMF.pure_apply, show schnorrDecodableGroups.order d47 = 23 from rfl,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  have hcdh := advantage_signcryptROMGame_cdhWord_le_nnreal schnorrDecodableGroups .sdss1
    (fun _ => PMF.pure d47) (fun _ => 1) adv 10 0 1 hQ₁ hQ₂
  have hddh := advantage_signcryptROMGame_ddh_le_nnreal schnorrDecodableGroups .sdss1
    (fun _ => PMF.pure d47) (fun _ => 1) adv 10 0 1 hQ₁ hQ₂
  rw [havg] at hcdh hddh
  exact ⟨hcdh, hddh⟩

-- Zero-key neutralization, unit-nonce exact/lower bounds, and insider breaks on `d47` and `d23`.
example :
    (signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1)).IsPPT ∧
      (((signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
          (fun _ => 1)).choose 10 ⟨d23, [], []⟩).IsQueryBounded 0 ∧
        ((signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
          (fun _ => 1)).guess ⟨10, ⟨d23, [], []⟩, ⟨[], 0, 0⟩, []⟩).IsQueryBounded 1) ∧
      Game.advantage
        (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1)
          (signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          false 10)
        (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1)
          (signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          true 10) = 0 ∧
      (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
          (fun _ => 1)).IsPPT ∧
      Game.advantage
        (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1)
          (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          false 10)
        (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1)
          (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily (fun _ => 1))
          true 10) =
        (((10 : ℕ) : ℝ≥0) / 11) *
          ((schnorrDecodableGroups.sampleNonzeroExp 10 d23).eval 1).toNNReal ∧
      ((21 : ℝ≥0) / (23 * 22)) - 1 / 2 ^ 10 ≤
        Game.advantage
          (signcryptROMGame schnorrDecodableGroups .sdss2
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
              (fun _ => 1))
            false 10)
          (signcryptROMGame schnorrDecodableGroups .sdss2
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
              (fun _ => 1))
            true 10) ∧
      (1 - (23 : ℝ≥0)⁻¹) ≤
        Game.advantage
          (signcryptInsiderROMGame schnorrDecodableGroups .sdss1
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptInsiderAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
              (fun _ => 1)) false 10)
          (signcryptInsiderROMGame schnorrDecodableGroups .sdss1
            (fun _ => PMF.pure d47) (fun _ => 1)
            (signcryptInsiderAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily .sdss1
              (fun _ => 1)) true 10) ∧
      ¬ SigncryptInsiderROMOneTimeINDCPA schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d23) (fun _ => 1) ∧
      ¬ SigncryptInsiderROMOneTimeINDCPA schnorrDecodableGroups .sdss2
          (fun _ => PMF.pure d47) (fun _ => 1) := by
  have hm10 : (1 : ℕ) ≤ (fun _ : ℕ => 1) 10 := le_rfl
  have hmFreq : ∃ᶠ n in Filter.atTop, 1 ≤ (fun _ : ℕ => 1) n :=
    (Filter.Eventually.of_forall fun _ => le_rfl).frequently
  have hun := @inv_order_sub_le_advantage_signcryptROMGame_unitNonce
    schnorrDecodableGroups .sdss2 (fun _ => PMF.pure d47)
    (fun _ => 1) 10 hm10
  rw [tsum_eq_single d47 (fun d hd => by simp [PMF.pure_apply, hd])] at hun
  simp only [PMF.pure_apply, ↓reduceIte, one_mul, ENNReal.toNNReal_div, ENNReal.toNNReal_mul,
    show schnorrDecodableGroups.order d47 = 23 from rfl, Nat.reduceSub, Nat.cast_ofNat] at hun
  have hins := @advantage_signcryptInsiderROMGame_ge
    schnorrDecodableGroups .sdss1 (fun _ => PMF.pure d47)
    (fun _ => 1) 10 hm10
  rw [tsum_eq_single d47 (fun d hd => by simp [PMF.pure_apply, hd])] at hins
  simp only [PMF.pure_apply, ↓reduceIte, one_mul, ENNReal.toNNReal_inv,
    show schnorrDecodableGroups.order d47 = 23 from rfl] at hins
  exact ⟨isPPT_signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
      (ComputableInPolyTime.const 1),
    isQueryBounded_signcryptZeroKeyAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
      (fun _ => 1) 10 ⟨d23, [], []⟩ ⟨10, ⟨d23, [], []⟩, ⟨[], 0, 0⟩, []⟩,
    advantage_signcryptROMGame_zeroKey_eq_zero schnorrDecodableGroups
      .sdss1 (fun _ => PMF.pure d23) (fun _ => 1) 10,
    isPPT_signcryptUnitNonceAdversary schnorrDecodableGroups.toPrimeOrderGroupFamily
      (ComputableInPolyTime.const 1),
    @advantage_signcryptROMGame_unitNonce_eq schnorrDecodableGroups .sdss1
      d23 (fun _ => 1) 10 hm10,
    hun,
    hins,
    not_signcryptInsiderROMOneTimeINDCPA schnorrDecodableGroups .sdss1
      (fun _ => PMF.pure d23) (ComputableInPolyTime.const 1) hmFreq (Or.inl rfl),
    not_signcryptInsiderROMOneTimeINDCPA schnorrDecodableGroups .sdss2
      (fun _ => PMF.pure d47) (ComputableInPolyTime.const 1) hmFreq
      (Or.inr (Filter.Eventually.of_forall fun _ d hd => by
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
        subst hd
        decide))⟩

-- Concrete `(2, 1)`-query `(t, q)` CDH compilation on multi-query `toySigncryptAdversary` at `d47`.
example :
    Game.advantage
        (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d47) (fun _ => 4) toySigncryptAdversary false 10)
        (signcryptROMGame schnorrDecodableGroups .sdss1
          (fun _ => PMF.pure d47) (fun _ => 4) toySigncryptAdversary true 10) ≤
      signcryptConcreteError 2 1 10 (23 : ℝ≥0)⁻¹
        (Game.succProbability (schnorrDecodableGroups.cdhWordGame (fun _ => PMF.pure d47)
          (signcryptToWordCDHAdversary schnorrDecodableGroups .sdss1 (fun _ => 4)
            toySigncryptAdversary) 10)) := by
  obtain ⟨_, ht₁, hc₁⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp isPPT_toySigncryptChoose
  obtain ⟨c₁, d₁, hle₁⟩ := ht₁.exists_le
  have hbE : ∀ d ∈ (PMF.pure d47).support, ∀ x : schnorrDecodableGroups.Carrier d,
      (schnorrDecodableGroups.encode d x).length ≤ (encNat 47).length := by
    intro d hd x
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    have his : SchnorrGroup.isElem (d47, schnorrDecodableGroups.encode d47 x) = true :=
      (SchnorrGroup.isElem_eq_true_iff d47 _).mpr ⟨x, rfl⟩
    simp only [SchnorrGroup.isElem, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at his
    rw [← his.1]
    exact length_encNat_mono his.2.2.1.le
  have hq₁ : ∀ x : ℕ × SigncryptPublicKeys schnorrDecodableGroups.toPrimeOrderGroupFamily,
      (toySigncryptAdversary.choose x.1 x.2).IsQueryBounded 2 := fun x => by
    have hqK := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : SigncryptOp × List Bool => List Bool)
      (.kdf, List.take x.1 x.2.senderPublicKey)
    have hqH := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : SigncryptOp × List Bool => List Bool)
      (.hash, List.take x.1 x.2.receiverPublicKey)
    dsimp only [toySigncryptAdversary]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    exact (hqK.bind fun _ => hqH.bind fun _ => .pure _ 0).mono (by omega)
  have hq₂ : ∀ p : SigncryptGuessInput schnorrDecodableGroups.toPrimeOrderGroupFamily,
      (toySigncryptAdversary.guess p).IsQueryBounded 1 := fun p => by
    have hqK := ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : SigncryptOp × List Bool => List Bool)
      (.kdf, List.take 4 p.ciphertext.ct)
    dsimp only [toySigncryptAdversary]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    exact (hqK.bind fun _ => .pure _ 0).mono (by omega)
  have hcomp := advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn
    schnorrDecodableGroups .sdss1 (fun _ => PMF.pure d47) (fun _ => 4) toySigncryptAdversary
    (n := 10) (descLen := (schnorrDecodableGroups.encDesc d47).length)
    (elemLen := (encNat 47).length) (ordLen := (encNat 23).length)
    (t₁ := fun m => c₁ * (m + 1) ^ d₁) (q₁ := fun _ => 2) (q₂ := fun _ => 1)
    (fun d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact le_rfl)
    hbE
    (fun d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      simp [show schnorrDecodableGroups.order d47 = 23 from rfl])
    ⟨hc₁.mono hle₁, hq₁⟩ hq₂
  dsimp only at hcomp
  rw [ControlTime.stepEnvelope_const, ControlTime.stepEnvelope_const] at hcomp
  rw [tsum_eq_single d47 (fun d hd => by simp [PMF.pure_apply, hd])] at hcomp
  simpa only [PMF.pure_apply, ↓reduceIte, one_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat,
    Nat.cast_ofNat, show schnorrDecodableGroups.order d47 = 23 from rfl] using hcomp

end ConcreteTests

end CslibFrontierTests.Crypto.SigncryptionSecurity
