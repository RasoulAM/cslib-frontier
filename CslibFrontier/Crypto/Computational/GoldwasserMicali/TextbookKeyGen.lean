/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.GoldwasserMicali
public import CslibFrontier.Foundations.Data.Nat.ChineseRemainder
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ChineseRemainder
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Textbook Goldwasser-Micali `QNR_N^{+1}` key generation and IND-CPA security

Formalizes the strict-PPT textbook Goldwasser-Micali key generator over general distinct odd primes
`p ≠ q` (`ModulusDesc`, without restricting to Blum moduli `p ≡ q ≡ 3 (mod 4)`) and its single-bit
and bitwise multi-bit chosen-plaintext security steps toward #5293 from `QuadraticResiduosityHard`
alone, parameterized by a modulus generator `gen : ℕ → ProbComp ModulusDesc` (native prime-pair
modulus generation remains tracked in #5293 §3; after [KatzLindell2020], Section 15.4.4,
Construction 15.28 and Theorem 15.29, locator not verified, #5578):

* **Fail-closed per-prime rejection sampling** (`isNonresidueModPrime`, `sampleNonresidueModPrime`):
  for an odd prime `p > 2`, Euler's criterion tests non-squareness in `(ZMod p)ˣ` via
  `2 < p ∧ p % 2 = 1 ∧ 0 < a < p ∧ a ^ ((p - 1) / 2) mod p = p - 1`
  (`isNonresidueModPrime_eq_true_iff`, `isNonresidueModPrime_one`). Because `(p - 1) / 2` of the
  `(p - 1)` units are quadratic nonresidues and `2 ^ (p.size - 1) ≤ p - 1`, a single
  `(encNat p).length`-bit fair-coin block accepts with probability at least `1 / 4` and has zero
  conditional modular bias. Running `3 * (n + 1)` blocks (`sampleNonresidueModPrime`) returns
  `Option ℕ` with no fallback value: `some z` in support always satisfies
  `isNonresidueModPrime p z = true`
  (`isNonresidueModPrime_of_some_mem_support_sampleNonresidueModPrime`), failure `none` occurs with
  probability at most `(27 / 64) ^ (n + 1) ≤ 1 / 2 ^ (n + 1)`
  (`eval_sampleNonresidueModPrime_none_le`), and sampling is uniformly strict PPT
  (`isPPTOn_sampleNonresidueModPrime`).
* **Fail-closed Chinese remainder recombination** (`textbookPublicKey`, `textbookKeyGenOpt`,
  `textbookKeyGen`): recombining accepted `(z_p, z_q)` modulo `(p, q)` via `Cslib.crtCombine` and
  `BinaryGcd.modInv p q` produces a residue `< p * q` matching
  `(Cslib.ForMathlib.ZMod.unitsChineseRemainder _).symm` in `positiveNonresidues p q` (`QNR_N^{+1}`;
  `crtCombine_modInv_eq_unitsChineseRemainder_symm_val`, `exists_posNonresidue_crtCombine`,
  `KeyDesc.ofNonresidues`). `textbookKeyGenOpt` propagates `none` whenever either per-prime sampler
  fails (never substituting a quadratic residue or factorable key), so every emitted `some keys` is
  a genuine `KeyDesc` (`exists_keyDesc_of_some_mem_support_textbookKeyGenOpt`) with deterministic
  decryption (`decrypt_encrypt_of_some_mem_support_textbookKeyGenOpt`). `textbookKeyGen` totalizes
  `textbookKeyGenOpt` by mapping `none` to the explicitly invalid sentinel `([], [])`, which
  `encrypt` and `decrypt` reject fail-closed.
* **Statistical closeness and correctness**: for every modulus sampler `gen : ℕ → ProbComp
  ModulusDesc`, `(ProbComp.eval (textbookKeyGen gen n)).map Prod.fst` is within `1 / 2 ^ n`
  statistical distance (`CloseTo`) of the exact uniform law `qrIdealEnsemble`
  (`closeTo_textbookKeyGen_publicKeyLaw`), `textbookKeyGenOpt` returns `none` with probability at
  most `1 / 2 ^ n` (`eval_textbookKeyGenOpt_none_le`), and round-trip decryption succeeds up to
  `1 / 2 ^ n` (`toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le`,
  `closeTo_decrypt_encrypt_textbookKeyGen`, `closeTo_decryptWord_encryptWord_textbookKeyGen`).
* **Single-bit and multi-bit IND-CPA steps from `QuadraticResiduosityHard` alone**: combining
  `closeTo_textbookKeyGen_publicKeyLaw` with `advantage_idealPublicKeyGame_le_qr` and
  `advantage_idealPublicKeyWordGame_le_qr` proves quantitative bounds with no prime bit-length lower
  bound (`advantage_textbookGame_le_qr`, `advantage_textbookWordGame_le_qr`) with factor-`2` QR
  loss independent of message length, yielding single-bit `Encryption.INDCPA`
  (`indcpa_textbookGoldwasserMicali`) and multi-bit `Encryption.WordINDCPA`
  (`wordINDCPA_textbookGoldwasserMicali`) without any Blum-modulus or ideal-key hypothesis.

## Main definitions

* `Cslib.Crypto.GoldwasserMicali.isNonresidueModPrime`: Euler-criterion nonresidue test modulo an
  odd prime `p > 2`.
* `Cslib.Crypto.GoldwasserMicali.sampleNonresidueModPrime`: fail-closed `3 * (n + 1)`-trial
  fair-bit block-rejection strict-PPT nonresidue sampler returning `Option ℕ`.
* `Cslib.Crypto.GoldwasserMicali.textbookPublicKey`,
  `Cslib.Crypto.GoldwasserMicali.textbookKeyGenOpt`,
  `Cslib.Crypto.GoldwasserMicali.textbookKeyGen`: CRT public-key encoder, fail-closed `Option`
  textbook key generator, and empty-sentinel totalized key generator.
* `Cslib.Crypto.GoldwasserMicali.KeyDesc.ofNonresidues`: valid `KeyDesc` constructed from accepted
  per-prime nonresidues (`@[expose]`, `KeyDesc.ofNonresidues_toModulusDesc`,
  `KeyDesc.ofNonresidues_z`).

## Main results

* `Cslib.Crypto.GoldwasserMicali.isNonresidueModPrime_one`,
  `Cslib.Crypto.GoldwasserMicali.isNonresidueModPrime_eq_true_iff`,
  `Cslib.Crypto.GoldwasserMicali.isNonresidueModPrime_of_some_mem_support_sampleNonresidueModPrime`,
  `Cslib.Crypto.GoldwasserMicali.eval_sampleNonresidueModPrime_none_le`: Euler's criterion,
  accepted-draw soundness, and `1 / 2 ^ (n + 1)` rejection-failure bound for
  `sampleNonresidueModPrime`.
* `Cslib.Crypto.GoldwasserMicali.crtCombine_modInv_eq_unitsChineseRemainder_symm_val`,
  `Cslib.Crypto.GoldwasserMicali.exists_posNonresidue_crtCombine`: unit-CRT and
  `positiveNonresidues` characterizations of `Cslib.crtCombine` with `BinaryGcd.modInv`.
* `Cslib.Crypto.GoldwasserMicali.computableInPolyTime_isNonresidueModPrime`,
  `Cslib.Crypto.GoldwasserMicali.isPPTOn_sampleNonresidueModPrime`,
  `Cslib.Crypto.GoldwasserMicali.isPPTOn_textbookKeyGenOpt`,
  `Cslib.Crypto.GoldwasserMicali.isPPTOn_textbookKeyGen`: polynomial-time and uniform strict-PPT
  certificates.
* `Cslib.Crypto.GoldwasserMicali.exists_keyDesc_of_some_mem_support_textbookKeyGenOpt`,
  `Cslib.Crypto.GoldwasserMicali.decrypt_encrypt_of_some_mem_support_textbookKeyGenOpt`,
  `Cslib.Crypto.GoldwasserMicali.eval_textbookKeyGenOpt_none_le`,
  `Cslib.Crypto.GoldwasserMicali.decrypt_encrypt_of_isNonresidueModPrime`,
  `Cslib.Crypto.GoldwasserMicali.decryptWord_encryptWord_of_isNonresidueModPrime`,
  `Cslib.Crypto.GoldwasserMicali.toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le`,
  `Cslib.Crypto.GoldwasserMicali.closeTo_decrypt_encrypt_textbookKeyGen`,
  `Cslib.Crypto.GoldwasserMicali.closeTo_decryptWord_encryptWord_textbookKeyGen`: fail-closed
  key-validity, deterministic conditional correctness, and statistical round-trip correctness.
* `Cslib.Crypto.GoldwasserMicali.closeTo_textbookKeyGen_publicKeyLaw`: `1 / 2 ^ n` statistical
  closeness between `(ProbComp.eval (textbookKeyGen gen n)).map Prod.fst` and `qrIdealEnsemble`.
* `Cslib.Crypto.GoldwasserMicali.advantage_textbookGame_le_qr`,
  `Cslib.Crypto.GoldwasserMicali.indcpa_textbookGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.length_textbookPublicKey_le`,
  `Cslib.Crypto.GoldwasserMicali.advantage_textbookWordGame_le_qr`,
  `Cslib.Crypto.GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali`: quantitative bounds and
  asymptotic single-bit and multi-bit IND-CPA security from `QuadraticResiduosityHard` alone.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 15.4.4 (Construction 15.28 and Theorem 15.29; locator not verified).
-/

public section

namespace Cslib.Crypto.GoldwasserMicali

open Cslib.ForMathlib.ZMod Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Euler-criterion nonresidue test and fail-closed fair-bit rejection sampler -/

/-- Euler-criterion test for quadratic nonresidues modulo an odd prime `p > 2`: returns `true` when
`2 < p`, `p` is odd, `0 < a < p`, and `a ^ ((p - 1) / 2) mod p = p - 1`. -/
@[expose] def isNonresidueModPrime (p a : ℕ) : Bool :=
  decide (2 < p) && decide (p % 2 = 1) && decide (0 < a) && decide (a < p) &&
    (powMod p a ((p - 1) / 2) == p - 1)

/-- `1` is never accepted by `isNonresidueModPrime p` for any `p : ℕ`. -/
@[simp, scoped grind =]
theorem isNonresidueModPrime_one (p : ℕ) : isNonresidueModPrime p 1 = false := by
  by_cases hp : 2 < p
  · have hpow : powMod p 1 ((p - 1) / 2) = 1 := by
      rw [powMod_of_ne_zero (by omega), one_pow, Nat.mod_eq_of_lt (by omega)]
    simp only [isNonresidueModPrime, hpow, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    exact Or.inr (by omega)
  · simp [isNonresidueModPrime, hp]

/-- Fail-closed strict-PPT sampler for a quadratic nonresidue modulo `p` at security parameter `n`:
runs `3 * (n + 1)` independent `(encNat p).length`-bit fair-coin rejection blocks testing
`isNonresidueModPrime p ∘ BitString.binaryValue`, returning `none` if all blocks reject. -/
@[expose] noncomputable def sampleNonresidueModPrime (n p : ℕ) : ProbComp (Option ℕ) :=
  ProbComp.sampleSeededTrials
    (natPredRejectionSpec (encNat p).length (isNonresidueModPrime p)) (3 * (n + 1))

/-- Every `some z` in the support of `sampleNonresidueModPrime n p` passes
`isNonresidueModPrime p`. -/
theorem isNonresidueModPrime_of_some_mem_support_sampleNonresidueModPrime {n p z : ℕ}
    (hz : some z ∈ (ProbComp.eval (sampleNonresidueModPrime n p)).support) :
    isNonresidueModPrime p z = true := by
  rw [sampleNonresidueModPrime, ProbComp.eval_sampleSeededTrials, BlockRejectionSpec.runTrials,
    PMF.mem_support_map_iff] at hz
  obtain ⟨w, _, hw⟩ := hz
  exact pred_of_decodeTrials_natPredRejectionSpec_eq_some hw

/-- For an odd prime `p`, `isNonresidueModPrime p a` holds iff `a` is the canonical natural
representative of a non-square unit in `(ZMod p)ˣ`. -/
theorem isNonresidueModPrime_eq_true_iff {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℕ) :
    isNonresidueModPrime p a = true ↔
      ∃ u : (ZMod p)ˣ, ¬ IsSquare u ∧ u.val.val = a := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two (by omega))
  have h1p : Fact (1 < p) := ⟨by omega⟩
  have hhalf : (p - 1) / 2 = p / 2 := by omega
  have hneg1 : (-1 : ZMod p).val = p - 1 := by
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]
  simp only [isNonresidueModPrime, decide_eq_true hp, decide_eq_true hp_odd, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, powMod_of_ne_zero hp0, hhalf]
  constructor
  · rintro ⟨⟨ha_pos, ha_lt⟩, hpow⟩
    have ha_ne : (a : ZMod p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_zero] at hval
      omega
    let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne
    refine ⟨u, ?_, ZMod.val_natCast_of_lt ha_lt⟩
    rintro ⟨r, hu_eq⟩
    have hu1 : u ^ (p / 2) = 1 :=
      (ZMod.euler_criterion_units p u).mp ⟨r, by rw [hu_eq, sq]⟩
    have hcast : ((a ^ (p / 2) % p : ℕ) : ZMod p) = 1 := by
      rw [ZMod.natCast_mod, Nat.cast_pow]
      exact congrArg Units.val hu1
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_one, hpow] at hval
    omega
  · rintro ⟨u, hnotsq, rfl⟩
    have hu_pos : 0 < u.val.val := Nat.pos_of_ne_zero fun h0 =>
      u.ne_zero ((ZMod.val_eq_zero u.val).mp h0)
    refine ⟨⟨hu_pos, u.val.val_lt⟩, ?_⟩
    have hne1 : u ^ (p / 2) ≠ 1 := by
      intro h1
      obtain ⟨r, hr⟩ := (ZMod.euler_criterion_units p u).mpr h1
      exact hnotsq ⟨r, by rw [← hr, sq]⟩
    have hm1 : (u.val : ZMod p) ^ (p / 2) = -1 :=
      (ZMod.pow_div_two_eq_neg_one_or_one p u.ne_zero).resolve_left fun h1 =>
        hne1 (Units.ext (by rwa [Units.val_pow_eq_pow_val]))
    have hmod : ((u.val.val ^ (p / 2) % p : ℕ) : ZMod p) = -1 := by
      rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, hm1]
    have hval := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), hneg1] at hval

/-! ### Polynomial-time Chinese remainder recombination (`Cslib.crtCombine` + `BinaryGcd.modInv`) -/

/-- Encoded Goldwasser-Micali public key `⟨p * q, crtCombine p q (z_p % p) z_q (modInv p q)⟩` built
from prime factors `(p, q)` and per-prime residues `(z_p, z_q)`. -/
@[expose] def textbookPublicKey (p q z_p z_q : ℕ) : List Bool :=
  encProd encNat encNat (p * q, crtCombine p q (z_p % p) z_q (BinaryGcd.modInv p q))

/-- Fail-closed textbook Goldwasser-Micali key generator (after [KatzLindell2020], Section 15.4.4,
Construction 15.28, locator not verified, #5578): draws `d ← gen n` and independently samples
`z_p?, z_q?` via fail-closed rejection sampling (`sampleNonresidueModPrime`), returning
`some (textbookPublicKey d.p d.q z_p z_q, encProd encNat encNat (d.p, d.q))` iff both samplers
accept and `none` otherwise (never emitting a fallback key). -/
noncomputable def textbookKeyGenOpt (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (Option (List Bool × List Bool)) := do
  let d ← gen n
  let z_p? ← sampleNonresidueModPrime n d.p
  let z_q? ← sampleNonresidueModPrime n d.q
  return match z_p?, z_q? with
    | some z_p, some z_q =>
        some (textbookPublicKey d.p d.q z_p z_q, encProd encNat encNat (d.p, d.q))
    | _, _ => none

/-- Totalized textbook Goldwasser-Micali key generator mapping `textbookKeyGenOpt` failure `none`
to the explicitly invalid empty sentinel `([], [])` (rejected by `validPublicKey` and
`validSecretKey`, failing closed in `encrypt` and `decrypt`). -/
noncomputable def textbookKeyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) :=
  (·.getD ([], [])) <$> textbookKeyGenOpt gen n

/-- Every `some keys` in the support of `textbookKeyGenOpt gen n` arises from a supported
`ModulusDesc` and accepted per-prime nonresidues `(z_p, z_q)`. -/
private theorem exists_of_some_mem_support_textbookKeyGenOpt
    {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : some keys ∈ (ProbComp.eval (textbookKeyGenOpt gen n)).support) :
    ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ z_p z_q : ℕ,
      isNonresidueModPrime d.p z_p = true ∧ isNonresidueModPrime d.q z_q = true ∧
      keys = (textbookPublicKey d.p d.q z_p z_q, encProd encNat encNat (d.p, d.q)) := by
  supp_cases hkeys [textbookKeyGenOpt] with ⟨d, hd, zp?, hzp, zq?, hzq, heq⟩
  cases zp? with
  | none => cases heq
  | some z_p =>
    cases zq? with
    | none => cases heq
    | some z_q =>
      exact ⟨d, hd, z_p, z_q,
        isNonresidueModPrime_of_some_mem_support_sampleNonresidueModPrime hzp,
        isNonresidueModPrime_of_some_mem_support_sampleNonresidueModPrime hzq,
        Option.some.inj heq⟩

/-- Every key pair in the support of `textbookKeyGen gen n` is either the explicitly invalid empty
sentinel `([], [])` or arises from a supported `ModulusDesc` and accepted per-prime nonresidues
`(z_p, z_q)`. -/
theorem exists_of_mem_support_textbookKeyGen {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (textbookKeyGen gen n)).support) :
    keys = ([], []) ∨
      ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ z_p z_q : ℕ,
        isNonresidueModPrime d.p z_p = true ∧ isNonresidueModPrime d.q z_q = true ∧
        keys = (textbookPublicKey d.p d.q z_p z_q, encProd encNat encNat (d.p, d.q)) := by
  rw [textbookKeyGen, ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨o, ho, rfl⟩ := hkeys
  cases o with
  | none => exact Or.inl rfl
  | some k => exact Or.inr (exists_of_some_mem_support_textbookKeyGenOpt ho)

/-- On canonical natural representatives of `(u_p, u_q) : (ZMod d.p)ˣ × (ZMod d.q)ˣ`,
`crtCombine d.p d.q (u_p.val.val % d.p) u_q.val.val (BinaryGcd.modInv d.p d.q)` computes the
canonical natural representative of
`(Cslib.ForMathlib.ZMod.unitsChineseRemainder hcop).symm (u_p, u_q)`. -/
theorem crtCombine_modInv_eq_unitsChineseRemainder_symm_val (d : ModulusDesc)
    (hcop : d.p.Coprime d.q) (u_p : (ZMod d.p)ˣ) (u_q : (ZMod d.q)ˣ) :
    crtCombine d.p d.q (u_p.val.val % d.p) u_q.val.val (BinaryGcd.modInv d.p d.q) =
      ((unitsChineseRemainder hcop).symm (u_p, u_q)).val.val := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  rw [Nat.mod_eq_of_lt u_p.val.val_lt]
  exact crtCombine_modInv_units_val hcop u_p u_q

/-- Combining accepted per-prime nonresidues `(z_p, z_q)` via `Cslib.crtCombine` and
`BinaryGcd.modInv` yields the canonical natural representative of an element of
`positiveNonresidues d.p d.q` (`QNR_N^{+1}`). -/
theorem exists_posNonresidue_crtCombine (d : ModulusDesc) {z_p z_q : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true) :
    ∃ u ∈ @positiveNonresidues d.p d.q ⟨d.prime_p⟩ ⟨d.prime_q⟩,
      u.val.val = crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q) := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  obtain ⟨u_p, hnsq_p, rfl⟩ := (isNonresidueModPrime_eq_true_iff d.two_lt_p z_p).mp hp
  obtain ⟨u_q, hnsq_q, rfl⟩ := (isNonresidueModPrime_eq_true_iff d.two_lt_q z_q).mp hq
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  let u := (unitsChineseRemainder hcop).symm (u_p, u_q)
  refine ⟨u, ?_, (crtCombine_modInv_eq_unitsChineseRemainder_symm_val d hcop u_p u_q).symm⟩
  rw [mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop d.two_lt_p d.two_lt_q u,
    (unitsChineseRemainder hcop).apply_symm_apply]
  exact ⟨hnsq_p, hnsq_q⟩

/-- Construct a valid `KeyDesc` (`z ∈ QNR_N^{+1}`) from `d : ModulusDesc` and any pair `(z_p, z_q)`
passing `isNonresidueModPrime`. -/
@[expose]
def KeyDesc.ofNonresidues (d : ModulusDesc) {z_p z_q : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true) :
    KeyDesc where
  toModulusDesc := d
  z := crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q)
  exists_posNonresidue := exists_posNonresidue_crtCombine d hp hq

/-- Underlying modulus descriptor of `KeyDesc.ofNonresidues d hp hq`. -/
@[simp, scoped grind =]
theorem KeyDesc.ofNonresidues_toModulusDesc (d : ModulusDesc) {z_p z_q : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true) :
    (KeyDesc.ofNonresidues d hp hq).toModulusDesc = d :=
  rfl

/-- Public nonresidue `z` of `KeyDesc.ofNonresidues d hp hq`. -/
@[simp, scoped grind =]
theorem KeyDesc.ofNonresidues_z (d : ModulusDesc) {z_p z_q : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true) :
    (KeyDesc.ofNonresidues d hp hq).z =
      crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q) :=
  rfl

/-- Every `some keys` emitted by `textbookKeyGenOpt gen n` arises from a genuine `KeyDesc`. -/
theorem exists_keyDesc_of_some_mem_support_textbookKeyGenOpt {gen : ℕ → ProbComp ModulusDesc}
    {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : some keys ∈ (ProbComp.eval (textbookKeyGenOpt gen n)).support) :
    ∃ k : KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q)) := by
  obtain ⟨d, _, z_p, z_q, hp, hq, rfl⟩ := exists_of_some_mem_support_textbookKeyGenOpt hkeys
  exact ⟨KeyDesc.ofNonresidues d hp hq, rfl⟩

/-- Every `some keys` emitted by `textbookKeyGenOpt gen n` satisfies deterministic decryption
completeness with zero error. -/
theorem decrypt_encrypt_of_some_mem_support_textbookKeyGenOpt {gen : ℕ → ProbComp ModulusDesc}
    {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : some keys ∈ (ProbComp.eval (textbookKeyGenOpt gen n)).support) (m : Bool)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = some m := by
  obtain ⟨k, rfl⟩ := exists_keyDesc_of_some_mem_support_textbookKeyGenOpt hkeys
  dsimp only at hct ⊢
  exact k.decrypt_encrypt m hct

/-! ### Polynomial-time and uniform strict-PPT certificates -/

attribute [local fun_prop] computableInPolyTime_powMod

/-- `isNonresidueModPrime` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_isNonresidueModPrime {α : Type} {input : α ↪ List Bool}
    {p a : α → ℕ} (hp : ComputableInPolyTime p input encNat)
    (ha : ComputableInPolyTime a input encNat) :
    ComputableInPolyTime (fun x => isNonresidueModPrime (p x) (a x)) input encBool := by
  realize_ppt [isNonresidueModPrime]

attribute [local fun_prop] computableInPolyTime_isNonresidueModPrime

/-- `sampleNonresidueModPrime` is uniformly strict PPT for a unary security parameter and binary
modulus, outputting `encSilentOption encNat`. -/
theorem isPPTOn_sampleNonresidueModPrime {α : Type} {input : α ↪ List Bool}
    {n p : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hp : ComputableInPolyTime p input encNat) :
    IsPPTOn input (encSilentOption encNat) (fun x => sampleNonresidueModPrime (n x) (p x)) := by
  refine isPPTOn_sampleSeededTrials (by realize_ppt) (by realize_ppt [natPredRejectionSpec]) ?_
  refine ComputableInPolyTime.ite (by realize_ppt) ?_ (.const none)
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encNat).comp (by realize_ppt)) (.const none)

attribute [local fun_prop] isPPTOn_sampleNonresidueModPrime

/-- `textbookKeyGenOpt gen` is uniformly strict PPT whenever the modulus sampler `gen` is. -/
theorem isPPTOn_textbookKeyGenOpt {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encSilentOption (encProd encBits encBits)) (textbookKeyGenOpt gen) := by
  have _ := computableInPolyTime_modulusDesc_p
  have _ := computableInPolyTime_modulusDesc_q
  have _ := @ComputableInPolyTime.optionIsSome
  have _ := @ComputableInPolyTime.optionGetD
  have _ := ComputableInPolyTime.optionSome (encProd encBits encBits)
  have h : IsPPTOn encUnary (encSilentOption (encProd encBits encBits)) fun n => do
      let d ← gen n
      let z_p? ← sampleNonresidueModPrime n d.p
      let z_q? ← sampleNonresidueModPrime n d.q
      return if z_p?.isSome && z_q?.isSome then
        some (textbookPublicKey d.p d.q (z_p?.getD 0) (z_q?.getD 0),
          encProd encNat encNat (d.p, d.q))
      else none := by
    realize_ppt [textbookPublicKey]
  refine h.congr fun n => ?_
  simp only [textbookKeyGenOpt, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun zp? =>
    congrArg (PMF.bind _) (funext fun zq? => ?_)))
  cases zp? <;> cases zq? <;> rfl

/-- `textbookKeyGen gen` is uniformly strict PPT whenever the modulus sampler `gen` is. -/
theorem isPPTOn_textbookKeyGen {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (textbookKeyGen gen) := by
  have hopt := isPPTOn_textbookKeyGenOpt hgen
  have _ := @ComputableInPolyTime.optionGetD
  exact (hopt.map (by realize_ppt)).congr fun n => rfl

/-! ### Rejection-sampling law, `1 / 2 ^ n` closeness to `qrIdealEnsemble`, and correctness -/

open Classical in
private def primeNonresidues (p : ℕ) [NeZero p] : Finset (ZMod p)ˣ :=
  Finset.univ.filter fun u => ¬ IsSquare u

private theorem mem_primeNonresidues {p : ℕ} [NeZero p] {u : (ZMod p)ˣ} :
    u ∈ primeNonresidues p ↔ ¬ IsSquare u := by
  classical
  simp [primeNonresidues]

private theorem two_mul_card_primeNonresidues {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    2 * (primeNonresidues p).card = p - 1 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  rw [primeNonresidues, card_nonsquares_units p hp, two_mul_card_squares_units p hp,
    hcard]

private theorem card_primeNonresidues {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (primeNonresidues p).card = (p - 1) / 2 := by
  have h := two_mul_card_primeNonresidues hp
  omega

private theorem primeNonresidues_nonempty {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (primeNonresidues p).Nonempty := by
  rw [← Finset.card_pos, card_primeNonresidues hp]
  omega

private noncomputable def primeNonresidueLaw (p : ℕ) [Fact p.Prime] (hp : 2 < p) : PMF ℕ :=
  letI : Nonempty (primeNonresidues p) := (primeNonresidues_nonempty hp).to_subtype
  (PMF.uniformOfFintype (primeNonresidues p)).map fun u => u.val.val.val

private theorem primeNonresidues_injOn (p : ℕ) [NeZero p] :
    Set.InjOn (fun u : (ZMod p)ˣ => u.val.val) (primeNonresidues p) :=
  fun _ _ _ _ huv => Units.ext (ZMod.val_injective p huv)

private theorem primeNonresidues_lt_two_pow {p : ℕ} [NeZero p] :
    ∀ u ∈ primeNonresidues p, u.val.val < 2 ^ (encNat p).length := fun u _ => by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact lt_trans u.val.val_lt (Nat.lt_size_self p)

private theorem isNonresidueModPrime_iff_mem {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℕ) :
    isNonresidueModPrime p a = true ↔ ∃ u ∈ primeNonresidues p, u.val.val = a := by
  rw [isNonresidueModPrime_eq_true_iff hp]
  simp only [mem_primeNonresidues]

private theorem rejectProb_qnrRejectionSpec_le {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (natPredRejectionSpec (encNat p).length (isNonresidueModPrime p)).rejectProb ≤
      ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hsize_ge : 2 ≤ p.size := Nat.lt_size.mpr (by omega : 2 ^ 1 ≤ p)
  have hpow_le : 2 ^ (p.size - 1) ≤ p - 1 := two_pow_pred_le_prime_sub_one Fact.out hp le_rfl
  have htwo_card := two_mul_card_primeNonresidues hp
  have hfour : 2 ^ (encNat p).length ≤ 4 * (primeNonresidues p).card := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hsplit : 2 ^ p.size = 2 * 2 ^ (p.size - 1) := by
      conv_lhs => rw [show p.size = (p.size - 1) + 1 by omega, pow_succ']
    omega
  simpa using rejectProb_natPredRejectionSpec_le (primeNonresidues_injOn p)
    primeNonresidues_lt_two_pow (isNonresidueModPrime_iff_mem hp) (k := 4) (by norm_num) hfour

private theorem rejectProb_qnrRejectionSpec_pow_le {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    (natPredRejectionSpec (encNat p).length (isNonresidueModPrime p)).rejectProb ^
      (3 * (n + 1)) ≤ ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [pow_mul, ← one_div_pow, ENNReal.coe_pow]
  refine pow_le_pow_left ((pow_le_pow_left (rejectProb_qnrRejectionSpec_le hp) 3).trans ?_) _
  rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem closeTo_sampleNonresidueModPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleNonresidueModPrime n p))
      ((primeNonresidueLaw p hp).map some) ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have : Nonempty (primeNonresidues p) := (primeNonresidues_nonempty hp).to_subtype
  rw [sampleNonresidueModPrime, ProbComp.eval_sampleSeededTrials]
  exact ((natPredRejectionSpec (encNat p).length
    (isNonresidueModPrime p)).closeTo_runTrials_map_some
      (singleLaw_natPredRejectionSpec_eq_mul (primeNonresidues_injOn p)
        primeNonresidues_lt_two_pow (isNonresidueModPrime_iff_mem hp))
      (3 * (n + 1))).mono (rejectProb_qnrRejectionSpec_pow_le hp n)

/-- At security parameter `n`, `sampleNonresidueModPrime n p` returns `none` with probability at
most `1 / 2 ^ (n + 1)`. -/
theorem eval_sampleNonresidueModPrime_none_le {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    (ProbComp.eval (sampleNonresidueModPrime n p)) none ≤ ↑(1 / 2 ^ (n + 1) : ℝ≥0) := by
  rw [sampleNonresidueModPrime, ProbComp.eval_sampleSeededTrials, BlockRejectionSpec.runTrials_none]
  exact rejectProb_qnrRejectionSpec_pow_le hp n

private theorem one_div_two_pow_succ_add (n : ℕ) :
    ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) =
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.coe_add]
  congr 1
  rw [pow_succ]
  ring

private def textbookPublicKeyOfOpts (p q : ℕ) : Option ℕ → Option ℕ → List Bool
  | some z_p, some z_q => textbookPublicKey p q z_p z_q
  | _, _ => []

/-- Statistical closeness of `textbookKeyGen gen` to `qrIdealEnsemble` (after [KatzLindell2020],
Section 15.4.4, Construction 15.28, locator not verified): for any modulus sampler
`gen : ℕ → ProbComp ModulusDesc` (without any Blum or bit-length hypothesis), the public-key
marginal of `textbookKeyGen gen n` is within `1 / 2 ^ n` statistical distance (`CloseTo`) of the
exact uniform `QNR_N^{+1}` law `qrIdealEnsemble (fun k => ProbComp.eval (gen k)) n`. -/
theorem closeTo_textbookKeyGen_publicKeyLaw (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    CloseTo ((ProbComp.eval (textbookKeyGen gen n)).map Prod.fst)
      (qrIdealEnsemble (fun k => ProbComp.eval (gen k)) n) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hperModulus (d : ModulusDesc) :
      CloseTo
        ((ProbComp.eval (sampleNonresidueModPrime n d.p)).bind fun zp? =>
          (ProbComp.eval (sampleNonresidueModPrime n d.q)).map fun zq? =>
            textbookPublicKeyOfOpts d.p d.q zp? zq?)
        ((PMF.uniformOfFintype (positiveNonresidues d.p d.q)).map fun z =>
          encProd encNat encNat (d.p * d.q, z.val.val.val))
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have : Nonempty (primeNonresidues d.p) := (primeNonresidues_nonempty d.two_lt_p).to_subtype
    have : Nonempty (primeNonresidues d.q) := (primeNonresidues_nonempty d.two_lt_q).to_subtype
    have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    let e : primeNonresidues d.p × primeNonresidues d.q ≃ positiveNonresidues d.p d.q :=
      { toFun := fun pq =>
          ⟨(unitsChineseRemainder hcop).symm (pq.1.val, pq.2.val), by
            rw [mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop
                d.two_lt_p d.two_lt_q,
              (unitsChineseRemainder hcop).apply_symm_apply]
            exact ⟨mem_primeNonresidues.mp pq.1.property, mem_primeNonresidues.mp pq.2.property⟩⟩
        invFun := fun u =>
          have hu := (mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop
            d.two_lt_p d.two_lt_q u.val).mp u.property
          (⟨(unitsChineseRemainder hcop u.val).1, mem_primeNonresidues.mpr hu.1⟩,
           ⟨(unitsChineseRemainder hcop u.val).2, mem_primeNonresidues.mpr hu.2⟩)
        left_inv := fun ⟨⟨u_p, _⟩, ⟨u_q, _⟩⟩ => by
          ext <;> simp [(unitsChineseRemainder hcop).apply_symm_apply]
        right_inv := fun ⟨u, _⟩ => by
          ext
          exact congrArg Units.val ((unitsChineseRemainder hcop).symm_apply_apply u) }
    have hideal_eq :
        (((primeNonresidueLaw d.p d.two_lt_p).map some).bind fun zp? =>
          ((primeNonresidueLaw d.q d.two_lt_q).map some).map fun zq? =>
            textbookPublicKeyOfOpts d.p d.q zp? zq?) =
        ((PMF.uniformOfFintype (positiveNonresidues d.p d.q)).map fun z =>
          encProd encNat encNat (d.p * d.q, z.val.val.val)) := by
      simp only [primeNonresidueLaw, PMF.bind_map, PMF.map_comp, Function.comp_def,
        textbookPublicKeyOfOpts, textbookPublicKey]
      have hbody (u_p : primeNonresidues d.p) :
          (PMF.uniformOfFintype (primeNonresidues d.q)).map (fun u_q : primeNonresidues d.q =>
            encProd encNat encNat
              (d.p * d.q, crtCombine d.p d.q (u_p.val.val.val % d.p) u_q.val.val.val
                (BinaryGcd.modInv d.p d.q))) =
          (PMF.uniformOfFintype (primeNonresidues d.q)).bind fun u_q : primeNonresidues d.q =>
            PMF.pure (encProd encNat encNat (d.p * d.q, (e (u_p, u_q)).val.val.val)) := by
        simp only [PMF.map,
          crtCombine_modInv_eq_unitsChineseRemainder_symm_val d hcop u_p.val]
        rfl
      simp_rw [hbody]
      exact Probability.PMF.uniformOfFintype_bind_bind_equiv e
        (fun z => PMF.pure (encProd encNat encNat (d.p * d.q, z.val.val.val)))
    rw [← hideal_eq, ← one_div_two_pow_succ_add n]
    exact CloseTo.bind (closeTo_sampleNonresidueModPrime d.two_lt_p n) fun zp? _ =>
      (closeTo_sampleNonresidueModPrime d.two_lt_q n).map _
  have hrew : (ProbComp.eval (textbookKeyGen gen n)).map Prod.fst =
      (ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (sampleNonresidueModPrime n d.p)).bind fun zp? =>
          (ProbComp.eval (sampleNonresidueModPrime n d.q)).map fun zq? =>
            textbookPublicKeyOfOpts d.p d.q zp? zq? := by
    simp only [textbookKeyGen, textbookKeyGenOpt, pmf_norm, PMF.map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun zp? =>
      congrArg (PMF.bind _) (funext fun zq? => ?_)))
    cases zp? <;> cases zq? <;> rfl
  rw [hrew]
  exact CloseTo.bind_right (ProbComp.eval (gen n)) fun d _ => hperModulus d

/-! ### Conditional deterministic and statistical decryption correctness -/

/-- Deterministic conditional correctness for 1-bit encryption: whenever `z_p` and `z_q` satisfy
`isNonresidueModPrime` for `d : ModulusDesc`, every supported ciphertext of `encrypt` under
`textbookPublicKey d.p d.q z_p z_q` decrypts to `some m`. -/
theorem decrypt_encrypt_of_isNonresidueModPrime (d : ModulusDesc) {z_p z_q n : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true)
    (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (textbookPublicKey d.p d.q z_p z_q) m)).support) :
    decrypt (encProd encNat encNat (d.p, d.q)) ct = some m := by
  let k := KeyDesc.ofNonresidues d hp hq
  have hpk : textbookPublicKey d.p d.q z_p z_q = encProd encNat encNat (k.modulus, k.z) := rfl
  have hsk : encProd encNat encNat (d.p, d.q) = encProd encNat encNat (k.p, k.q) := rfl
  rw [hpk] at hct
  rw [hsk]
  exact k.decrypt_encrypt m hct

/-- Deterministic conditional correctness for bitwise multi-bit encryption: whenever `z_p` and
`z_q` satisfy `isNonresidueModPrime` for `d : ModulusDesc`, every supported ciphertext of
`encryptWord` under `textbookPublicKey d.p d.q z_p z_q` decrypts to `some bits`. -/
theorem decryptWord_encryptWord_of_isNonresidueModPrime (d : ModulusDesc) {z_p z_q n : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptWord n (textbookPublicKey d.p d.q z_p z_q) bits)).support) :
    decryptWord (encProd encNat encNat (d.p, d.q)) ct = some bits := by
  let k := KeyDesc.ofNonresidues d hp hq
  have hpk : textbookPublicKey d.p d.q z_p z_q = encProd encNat encNat (k.modulus, k.z) := rfl
  have hsk : encProd encNat encNat (d.p, d.q) = encProd encNat encNat (k.p, k.q) := rfl
  rw [hpk] at hct
  rw [hsk]
  exact k.decryptWord_encryptWord bits hct

/-- `textbookKeyGenOpt gen n` fails (`none`) with probability at most `1 / 2 ^ n`. -/
theorem eval_textbookKeyGenOpt_none_le (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    (ProbComp.eval (textbookKeyGenOpt gen n)) none ≤ ↑(1 / 2 ^ n : ℝ≥0) := by
  have hper (d : ModulusDesc) :
      ((ProbComp.eval (sampleNonresidueModPrime n d.p)).bind fun zp? =>
        (ProbComp.eval (sampleNonresidueModPrime n d.q)).bind fun zq? =>
          PMF.pure (match zp?, zq? with
            | some z_p, some z_q =>
                some (textbookPublicKey d.p d.q z_p z_q, encProd encNat encNat (d.p, d.q))
            | _, _ => none)) none ≤ ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← PMF.toOuterMeasure_apply_singleton, ← one_div_two_pow_succ_add n]
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {none} {none}
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) ?_).trans
      (add_le_add (by
        rw [PMF.toOuterMeasure_apply_singleton]
        exact eval_sampleNonresidueModPrime_none_le d.two_lt_p n) le_rfl)
    intro zp? _ hzp_good
    cases zp? with
    | none => exact absurd rfl hzp_good
    | some z_p =>
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {none} {none} 0 ?_).trans ?_
      · intro zq? _ hzq_good
        cases zq? with
        | none => exact absurd rfl hzq_good
        | some z_q => simp [PMF.toOuterMeasure_pure_apply]
      · rw [add_zero, PMF.toOuterMeasure_apply_singleton]
        exact eval_sampleNonresidueModPrime_none_le d.two_lt_q n
  simp only [textbookKeyGenOpt, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_apply]
  refine (tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (hper d) zero_le).trans_eq ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Over `keys ← textbookKeyGen gen n`, the probability that `keys` fails to arise from a valid
`KeyDesc` (`z ∈ QNR_N^{+1}`) is at most `1 / 2 ^ n`. Outside that `1 / 2 ^ n` rejection tail
(where `textbookKeyGen` emits the invalid empty sentinel `([], [])`), every 1-bit and multi-bit
encryption under `keys.1` decrypts deterministically with zero error under `keys.2`. -/
theorem toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le
    (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    (ProbComp.eval (textbookKeyGen gen n)).toOuterMeasure
      {keys | ¬ ∃ k : KeyDesc,
        keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))} ≤
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let bad : Set (List Bool × List Bool) :=
    {keys | ¬ ∃ k : KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
  change (ProbComp.eval (textbookKeyGen gen n)).toOuterMeasure bad ≤ _
  rw [textbookKeyGen, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  refine (le_trans ?_ (eval_textbookKeyGenOpt_none_le gen n))
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun o => ?_
  cases o with
  | none =>
    rw [Set.indicator_of_mem (Set.mem_singleton_self none)]
    exact Set.indicator_le_self' (fun _ _ => zero_le) none
  | some keys =>
    rw [Set.indicator_of_notMem (s := {none}) (by simp)]
    by_cases hmem : some keys ∈ (ProbComp.eval (textbookKeyGenOpt gen n)).support
    · obtain ⟨k, hk⟩ := exists_keyDesc_of_some_mem_support_textbookKeyGenOpt hmem
      have hnot : some keys ∉ (·.getD ([], [])) ⁻¹' bad := fun hbad => hbad ⟨k, hk⟩
      rw [Set.indicator_of_notMem hnot]
    · rw [PMF.mem_support_iff, not_not] at hmem
      exact (Set.indicator_le_self' (fun _ _ => zero_le) (some keys)).trans_eq hmem

private theorem closeTo_roundTrip_textbookKeyGen {Msg Out : Type}
    (encProg : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decFn : List Bool → List Bool → Out)
    (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) (msg : Msg) (expected : Out)
    (hcorrect : ∀ (k : KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval (encProg n (encProd encNat encNat (k.modulus, k.z)) msg)).support →
      decFn (encProd encNat encNat (k.p, k.q)) ct = expected) :
    CloseTo
      (ProbComp.eval (do
        let keys ← textbookKeyGen gen n
        let ct ← encProg n keys.1 msg
        return decFn keys.2 ct))
      (PMF.pure expected) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let good : Set (List Bool × List Bool) :=
    {keys | ∃ k : KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
  rw [ProbComp.eval_bind, closeTo_pure_iff]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le
    (ProbComp.eval (textbookKeyGen gen n))
    (fun keys => ProbComp.eval (do let ct ← encProg n keys.1 msg; return decFn keys.2 ct))
    good {expected}ᶜ 0 ?_).trans ?_
  · rintro keys _ ⟨k, hkeq⟩
    obtain ⟨hpk, hsk⟩ := Prod.ext_iff.mp hkeq
    rw [nonpos_iff_eq_zero]
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun out hout hm => ?_
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨ct, hct, hout_eq⟩ := hout
    rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hout_eq
    rw [hpk] at hct
    exact hm (by rw [hout_eq, hsk, hcorrect k hct]; rfl)
  · rw [add_zero]
    exact toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n

/-- Statistical round-trip decryption correctness for 1-bit Goldwasser-Micali under
`textbookKeyGen gen`: for every message bit `m`, generating keys and encrypting `m` decrypts to
`some m` up to at most `1 / 2 ^ n` statistical distance (`CloseTo`). -/
theorem closeTo_decrypt_encrypt_textbookKeyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    (m : Bool) :
    CloseTo
      (ProbComp.eval (do
        let keys ← textbookKeyGen gen n
        let ct ← encrypt n keys.1 m
        return decrypt keys.2 ct))
      (PMF.pure (some m)) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
  closeTo_roundTrip_textbookKeyGen encrypt decrypt gen n m (some m) fun k _ hct =>
    k.decrypt_encrypt m hct

/-- Statistical round-trip decryption correctness for bitwise multi-bit Goldwasser-Micali under
`textbookKeyGen gen`: for every bit word `bits`, generating keys and encrypting `bits` with
`encryptWord` decrypts via `decryptWord` to `some bits` up to at most `1 / 2 ^ n` statistical
distance (`CloseTo`). -/
theorem closeTo_decryptWord_encryptWord_textbookKeyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    (bits : List Bool) :
    CloseTo
      (ProbComp.eval (do
        let keys ← textbookKeyGen gen n
        let ct ← encryptWord n keys.1 bits
        return decryptWord keys.2 ct))
      (PMF.pure (some bits)) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
  closeTo_roundTrip_textbookKeyGen encryptWord decryptWord gen n bits (some bits) fun k _ hct =>
    k.decryptWord_encryptWord bits hct

/-! ### Single-bit and multi-bit IND-CPA security from `QuadraticResiduosityHard` alone -/

/-- Quantitative single-bit IND-CPA step for `(textbookKeyGen gen, encrypt)` (after
[KatzLindell2020], Section 15.4.4, Theorem 15.29, locator not verified): with no prime bit-length
lower bound, every adversary's IND-CPA advantage is at most twice `qrDistinguisher adversary`'s QR
advantage plus `3 / 2 ^ n` (`1 / 2 ^ n` from unit rejection sampling and `2 / 2 ^ n` from capped
`QNR_N^{+1}` key generation). -/
theorem advantage_textbookGame_le_qr {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (adversary : Encryption.Adversary) :
    Encryption.advantage (Encryption.game (textbookKeyGen gen) encrypt adversary) n ≤
      2 * Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n) +
      3 / 2 ^ n := by
  let ideal (bit : Bool) :=
    Encryption.publicKeyGame (qrIdealEnsemble (fun k => ProbComp.eval (gen k)) n)
      encrypt adversary bit n
  have hhop (bit : Bool) :
      Game.advantage
        (ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary bit n))
        (ideal bit) ≤ 1 / 2 ^ n := by
    rw [Encryption.eval_game_eq_publicKeyGame]
    exact Game.advantage_bind_le_of_closeTo (closeTo_textbookKeyGen_publicKeyLaw gen n) _
  game_trans using [hhop false, advantage_idealPublicKeyGame_le_qr adversary, hhop true]

/-- Single-bit IND-CPA step toward #5293 for textbook Goldwasser-Micali encryption
(`textbookKeyGen gen`, `encrypt`) from `QuadraticResiduosityHard` alone, parameterized by a modulus
generator `gen : ℕ → ProbComp ModulusDesc` (native modulus generation tracked in #5293 §3; after
[KatzLindell2020], Section 15.4.4, Construction 15.28 and Theorem 15.29, locator not verified,
#5578). Let `gen` draw distinct odd primes (`ModulusDesc`, with no Blum restriction or separate
prime bit-length lower bound). If quadratic residuosity is hard relative to `gen`, then
`(textbookKeyGen gen, encrypt)` satisfies `Encryption.INDCPA` against all uniform strict-PPT
adversaries. Neither indistinguishability of keys from an ideal law nor computability of `gen` is
assumed. -/
theorem indcpa_textbookGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.INDCPA (textbookKeyGen gen) encrypt := by
  intro adversary hA
  have hD := hQR (qrDistinguisher adversary) (isPPTOn_qrDistinguisher hA)
  negligible using fun n => advantage_textbookGame_le_qr adversary

/-- Encoded bit length of `textbookPublicKey p q z_p z_q` in terms of an upper bound `B` on
`p.size` and `q.size`, valid for all `z_p, z_q : ℕ` whenever `0 < p` and `0 < q`. -/
theorem length_textbookPublicKey_le {p q B : ℕ} (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hp : p.size ≤ B) (hq : q.size ≤ B) (z_p z_q : ℕ) :
    (textbookPublicKey p q z_p z_q).length ≤ 6 * B + 1 := by
  have hmul : p * q < 2 ^ (2 * B) := by
    calc p * q < 2 ^ B * 2 ^ B := Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)
      _ = 2 ^ (2 * B) := by rw [two_mul, pow_add]
  have hlt : crtCombine p q (z_p % p) z_q (BinaryGcd.modInv p q) < p * q :=
    crtCombine_lt (Nat.mod_lt _ hp_pos) hq_pos _ _
  have hsizeN : (p * q).bits.length ≤ 2 * B :=
    Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr hmul
  have hsizeZ : (crtCombine p q (z_p % p) z_q (BinaryGcd.modInv p q)).bits.length ≤ 2 * B :=
    Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr (lt_trans hlt hmul)
  simp only [textbookPublicKey, encProd_apply, List.length_append, length_delimit, encNat_apply]
  omega

/-- Quantitative multi-bit IND-CPA step for `(textbookKeyGen gen, encryptWord)` on bounded-length
words (after [KatzLindell2020], Section 15.4.4, locator not verified, #5578): via lossy
quadratic-residue public keys and with no prime bit-length lower bound, bitwise encryption of
equal-length words of length at most `maxLen n` reduces to `QuadraticResiduosityHard` with
**factor-`2` loss** (independent of `maxLen n`) plus `(maxLen n + 2) / 2 ^ n`. -/
theorem advantage_textbookWordGame_le_qr (maxLen : ℕ → ℕ) {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (adversary : Encryption.WordAdversary) :
    Encryption.advantage
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord adversary)
        n ≤
      2 * Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k)) (qrWordDistinguisher maxLen adversary) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k)) (qrWordDistinguisher maxLen adversary) n) +
      (maxLen n + 2 : ℝ≥0) / 2 ^ n := by
  let ideal (bit : Bool) :=
    publicKeyWordGame maxLen (qrIdealEnsemble (fun k => ProbComp.eval (gen k)) n) adversary bit n
  have hhop (bit : Bool) :
      Game.advantage
        (ProbComp.eval
          (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen)
            encryptWord adversary bit n))
        (ideal bit) ≤ 1 / 2 ^ n := by
    rw [Encryption.eval_gameOn_eq_publicKeyGameOn]
    exact Game.advantage_bind_le_of_closeTo (closeTo_textbookKeyGen_publicKeyLaw gen n) _
  game_trans [ideal false, ideal true] using
    [hhop false, advantage_idealPublicKeyWordGame_le_qr maxLen adversary, hhop true]

/-- Length-bounded bitwise `Encryption.INDCPAOn` for `(textbookKeyGen gen, encryptWord)` for any
unary polynomial-time length cap `maxLen`, from `QuadraticResiduosityHard` with no Blum restriction
or prime-size bounds. -/
theorem indcpaOn_validBoundedWords_textbookGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {maxLen : ℕ → ℕ} (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    Encryption.INDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (textbookKeyGen gen) encryptWord := by
  intro adversary hadversary
  have hD := hQR (qrWordDistinguisher maxLen adversary)
    (isPPTOn_qrWordDistinguisher hmax hadversary)
  negligible using fun n => advantage_textbookWordGame_le_qr maxLen adversary

/-- Multi-bit IND-CPA step toward #5293 for textbook bitwise Goldwasser-Micali encryption
(`textbookKeyGen gen`, `encryptWord`) from `QuadraticResiduosityHard` alone, parameterized by a
modulus generator `gen : ℕ → ProbComp ModulusDesc` (native modulus generation tracked in #5293 §3;
after [KatzLindell2020], Section 15.4.4, Construction 15.28 and Theorem 15.29, locator not
verified, #5578). Let `gen` draw distinct odd primes (`ModulusDesc`, with no Blum restriction or
separate prime bit-length lower bound) whose bit-lengths are at most `sizeBound n` for a
polynomially bounded function `sizeBound` (for example `fun n => n + c`, or the output cap of any
uniform strict-PPT `gen`). If quadratic residuosity is hard relative to `gen`, then
`(textbookKeyGen gen, encryptWord)` satisfies `Encryption.WordINDCPA` against all uniform
strict-PPT word adversaries, with factor-`2` QR reduction loss independent of message length
(`advantage_textbookWordGame_le_qr`). -/
theorem wordINDCPA_textbookGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (textbookKeyGen gen) encryptWord := by
  have hpkBound : PolynomiallyBounded (fun n => 6 * sizeBound n + 1) := by fun_prop
  exact Encryption.wordINDCPA_of_indcpaOn_validBoundedWords hpkBound
    (fun n keys hkeys => by
      rcases exists_of_mem_support_textbookKeyGen hkeys with rfl | ⟨d, hd, z_p, z_q, _, _, rfl⟩
      · simp
      · exact length_textbookPublicKey_le d.prime_p.pos d.prime_q.pos
          (hupper n d hd).1 (hupper n d hd).2 z_p z_q)
    fun _ hmax => indcpaOn_validBoundedWords_textbookGoldwasserMicali hQR hmax

end Cslib.Crypto.GoldwasserMicali
