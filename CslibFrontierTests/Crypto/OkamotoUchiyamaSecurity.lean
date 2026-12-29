/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.OkamotoUchiyama.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.ChineseRemainder
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Okamoto–Uchiyama Key Generation and Security

Concrete executable `decide` checks, a data-carrying randomized Bertrand modulus sampler
(`BertrandModulus`, `bertrandGen`) satisfying `hsize` with preserved prime-order and bit-length
bounds and non-degenerate support, and assumption non-vacuity witnesses (`not_pSubgroupHard_const`
and `not_pSubgroupHard_of_deterministic_isPPTOn`) for
`CslibFrontier.Crypto.Computational.OkamotoUchiyama.KeyGen` and
`CslibFrontier.Crypto.Computational.OkamotoUchiyama.Security`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OkamotoUchiyamaSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.OkamotoUchiyama
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Executable Decision Checks -/

example :
    isValidBase 3 5 2 = true ∧
    isValidBase 3 5 17 = false ∧
    isValidBase 3 5 19 = false ∧
    isValidBase 5 7 2 = true := by decide

example :
    validMessages 0 (publicKeyOf 45 2 17) 0 2 = true ∧
    validMessages 0 (publicKeyOf 45 2 17) 3 0 = false := by decide

example :
    decrypt (secretKeyOf 3 5 2)
      (encNat (powMod 45 2 2 * powMod 45 (powMod 45 2 45) 7 % 45)) = some (encNat 2) := by
  decide

example :
    decrypt (secretKeyOf 5 7 2)
      (mulCiphertexts (publicKeyOf 175 2 (powMod 175 2 175))
        (encNat (powMod 175 2 2 * powMod 175 (powMod 175 2 175) 3 % 175))
        (encNat (powMod 175 2 1 * powMod 175 (powMod 175 2 175) 5 % 175))) = some (encNat 3) := by
  decide

example :
    extractPrimeP 3 15 = 3 ∧
    extractPrimeP 15 3 = 3 ∧
    extractPrimeP 5 35 = 5 := by decide

example :
    psEulerTest 45 17 3 15 = true ∧
    psEulerTest 45 17 3 14 = false ∧
    psEulerTest 45 19 3 15 = true ∧
    psEulerTest 45 2 3 15 = false := by decide

/-! ### Regression Checks: Ciphertext, Secret-Key Framing, and Randomness Validation -/

/-- Replace the terminating `false` of `delimit w` with `true` (malformed delimiter framing). -/
private def delimitMalleated : List Bool → List Bool
  | [] => [true]
  | b :: w => true :: b :: delimitMalleated w

private theorem delimitMalleated_ne_delimit_append :
    ∀ (w rest : List Bool), delimitMalleated w ≠ delimit w ++ rest
  | [], rest => by
    intro h
    simp [delimitMalleated, delimit] at h
  | b :: w, rest => fun h => by
    simp only [delimitMalleated, delimit_cons, List.cons_append, List.cons.injEq, true_and] at h
    exact delimitMalleated_ne_delimit_append w rest h

/-- Concrete `decide +kernel` positive and negative checks for validated decryption: honest
ciphertexts decrypt to `some`, while non-unit (`0`, `p`, `k * p`, `q`, `N`, and in-range mod-`p^2`
shift `2 + 3 * 5 ^ 2 = 77 < 175` with `7 ∣ 77`), out-of-range (`N`, `c + N`, and mod-`p^2` shift
`2 + 7 * 5 ^ 2 = 177 ≥ 175`), trailing-`false` ciphertexts, malformed secret-key framings (`[]`,
`[true]`, `[false]`, `[false, false]`, `delimitMalleated`, trailing `false`), and invalid key
parameters (`g = 0`, `8^2 ≡ 1 mod 9`, `p = q`, `p ≤ 2`, non-unit `g = 14`) are rejected with
`none`. -/
theorem decrypt_validation_concrete :
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 2) = some (encNat 1) ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 0) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 3) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 6) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 5) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 45) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat (2 + 45)) = none ∧
    decryptOpt 0 (secretKeyOf 5 7 2) (encNat (2 + 3 * 5 ^ 2)) = none ∧
    decryptOpt 0 (secretKeyOf 5 7 2) (encNat (2 + 7 * 5 ^ 2)) = none ∧
    decrypt (secretKeyOf 3 5 2) (encNat 2 ++ [false]) = none ∧
    decryptOpt 0 (secretKeyOf 3 5 2) (encNat 2 ++ [false]) = none ∧
    decrypt [] (encNat 2) = none ∧
    decrypt [true] (encNat 2) = none ∧
    decrypt [false] (encNat 2) = none ∧
    decrypt [false, false] (encNat 2) = none ∧
    decrypt (delimitMalleated (encNat 3)) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 2 ++ [false]) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 0) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 8) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 3 2) (encNat 2) = none ∧
    decrypt (secretKeyOf 2 5 3) (encNat 2) = none ∧
    decrypt (secretKeyOf 5 7 14) (encNat 2) = none := by
  decide +kernel

/-- Universal rejection of non-unit and out-of-range ciphertexts across every valid `d : Desc`:
`0`, `d.p`, `k * d.p`, `d.q`, `d.modulus`, `c + k * d.modulus` (`1 ≤ k`), and
`c + k * d.p ^ 2` (`d.q ≤ k`) all return `none` under `decryptOpt`. -/
theorem decryptOpt_rejects_nonunit_and_out_of_range (d : Desc) (n c k : ℕ) :
    let sk := secretKeyOf d.p d.q d.gVal
    decryptOpt n sk (encNat 0) = none ∧
    decryptOpt n sk (encNat d.p) = none ∧
    decryptOpt n sk (encNat (k * d.p)) = none ∧
    decryptOpt n sk (encNat d.q) = none ∧
    decryptOpt n sk (encNat d.modulus) = none ∧
    (1 ≤ k → decryptOpt n sk (encNat (c + k * d.modulus)) = none) ∧
    (d.q ≤ k → decryptOpt n sk (encNat (c + k * d.p ^ 2)) = none) := by
  intro sk
  have hp2 : 2 < d.p := d.bp.prop.two_lt_fst
  have hq2 : 2 < d.q := d.bp.prop.two_lt_snd
  have hNpos : 0 < d.modulus := mul_pos (pow_pos (by omega) 2) (by omega)
  have hsk (x : ℕ) : decryptOpt n sk (encNat x) = (decryptNat d.p d.q d.gVal x).map encNat := by
    simp only [decryptOpt, decrypt, sk, secretKeyOf, undelimit_encProd, dropDelimited_encProd,
      ofBits_encNat, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hnot_gcd_p (m : ℕ) : Nat.gcd (m * d.p) d.modulus ≠ 1 := by
    intro h1
    have hpN : d.p ∣ d.modulus := by
      refine ⟨d.p * d.q, ?_⟩
      simp only [Desc.modulus, modulus, sq]
      ring
    exact d.bp.prop.prime_fst.not_dvd_one (h1 ▸ Nat.dvd_gcd (dvd_mul_left d.p m) hpN)
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hk => ?_, fun hk => ?_⟩
  · rw [hsk, decryptNat]
    simp
  · rw [hsk, decryptNat]
    have h1 : Nat.gcd d.p d.modulus ≠ 1 := by simpa only [one_mul] using hnot_gcd_p 1
    simp [h1]
  · rw [hsk, decryptNat]
    simp [hnot_gcd_p k]
  · rw [hsk, decryptNat]
    simp [show d.q ≠ 1 by omega]
  · rw [hsk, decryptNat]
    simp [Desc.modulus]
  · rw [hsk, decryptNat]
    have hge : ¬ (c + k * d.modulus < d.modulus) := by nlinarith
    simp [Desc.modulus, hge]
  · rw [hsk, decryptNat]
    have hge : ¬ (c + k * d.p ^ 2 < d.modulus) := by
      have hmul : d.modulus ≤ k * d.p ^ 2 := by
        simpa only [Desc.modulus, modulus, mul_comm (d.p ^ 2) d.q] using
          Nat.mul_le_mul_right (d.p ^ 2) hk
      omega
    simp [hge]

/-- Universal trailing-`false` ciphertext rejection: `ct ++ [false]` is rejected with `none` by
both `decrypt` and `decryptOpt` for every `sk` and `ct`. -/
theorem decrypt_rejects_trailing_false (n : ℕ) (sk ct : List Bool) :
    decrypt sk (ct ++ [false]) = none ∧ decryptOpt n sk (ct ++ [false]) = none := by
  have hne : (encNat (ofBits (ct ++ [false])) == ct ++ [false]) = false :=
    beq_false_of_ne fun h => by
      have hof : ofBits (ct ++ [false]) = ofBits ct := by
        simp only [ofBits, List.foldr_append]
        rfl
      have hlen := length_encNat_ofBits_le ct
      rw [← hof, h, List.length_append, List.length_singleton] at hlen
      omega
  have hdec : decrypt sk (ct ++ [false]) = none := by
    simp only [decrypt, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hdec, hdec⟩

/-- Universal malformed secret-key framing rejection: `[]`, `[true]`, `[false]`,
`delimitMalleated (encNat p)`, and 2-tuple `encProd encNat encNat (p, 0)` are all rejected with
`none` by `decrypt` and `decryptOpt` for every `n`, `p`, and `ct`. -/
theorem decrypt_rejects_malformed_sk (n p : ℕ) (ct : List Bool) :
    decrypt [] ct = none ∧
    decrypt [true] ct = none ∧
    decrypt [false] ct = none ∧
    decrypt (delimitMalleated (encNat p)) ct = none ∧
    decryptOpt n (delimitMalleated (encNat p)) ct = none ∧
    decrypt (encProd encNat encNat (p, 0)) ct = none := by
  have hmal :
      (encProd encNat (encProd encNat encNat)
          (ofBits (undelimit (delimitMalleated (encNat p))),
            ofBits (undelimit (dropDelimited (delimitMalleated (encNat p)))),
            ofBits (dropDelimited (dropDelimited (delimitMalleated (encNat p))))) ==
        delimitMalleated (encNat p)) = false := by
    refine beq_false_of_ne fun h => ?_
    have hund : undelimit (delimitMalleated (encNat p)) = encNat p := by
      clear h
      induction encNat p with
      | nil => rfl
      | cons b w ih => simp only [delimitMalleated, undelimit_true_cons_cons, ih]
    rw [hund, ofBits_encNat] at h
    exact delimitMalleated_ne_delimit_append (encNat p) _ h.symm
  have h2tup :
      (encProd encNat (encProd encNat encNat)
          (ofBits (undelimit (encProd encNat encNat (p, 0))),
            ofBits (undelimit (dropDelimited (encProd encNat encNat (p, 0)))),
            ofBits (dropDelimited (dropDelimited (encProd encNat encNat (p, 0))))) ==
        encProd encNat encNat (p, 0)) = false := by
    refine beq_false_of_ne fun h => ?_
    rw [undelimit_encProd, dropDelimited_encProd, ofBits_encNat] at h
    have h0 : encNat 0 = [] := rfl
    have hu0 : ofBits (undelimit []) = 0 := rfl
    have hd0 : ofBits (dropDelimited []) = 0 := rfl
    simp only [h0, hu0, hd0, encProd_apply, List.append_nil] at h
    have hlen := congrArg List.length h
    have hdel : (delimit ([] : List Bool)).length = 1 := rfl
    simp only [List.length_append, hdel] at hlen
    omega
  have hnil : decrypt [] ct = none := by
    change (if ((encProd encNat (encProd encNat encNat) (0, 0, 0) == []) &&
        (encNat (ofBits ct) == ct)) then _ else none) = none
    have hf : (encProd encNat (encProd encNat encNat) (0, 0, 0) == []) = false := by decide
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have htrue : decrypt [true] ct = none := by
    change (if ((encProd encNat (encProd encNat encNat) (0, 0, 0) == [true]) &&
        (encNat (ofBits ct) == ct)) then _ else none) = none
    have hf : (encProd encNat (encProd encNat encNat) (0, 0, 0) == [true]) = false := by decide
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hfalse : decrypt [false] ct = none := by
    change (if ((encProd encNat (encProd encNat encNat) (0, 0, 0) == [false]) &&
        (encNat (ofBits ct) == ct)) then _ else none) = none
    have hf : (encProd encNat (encProd encNat encNat) (0, 0, 0) == [false]) = false := by decide
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hnil, htrue, hfalse, ?_, ?_, ?_⟩
  · simp only [decrypt, hmal, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [decryptOpt, decrypt, hmal, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [decrypt, h2tup, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Universal nonzero randomness support in `encrypt`: every ciphertext in the support of
`encrypt n pk m` arises from strictly positive randomness `1 ≤ r < d.modulus`, and `r = 0` never
lies in the shifted randomness sampler's support. -/
theorem encrypt_support_nonzero_randomness (d : Desc) (n m : ℕ) :
    let pk := publicKeyOf d.modulus d.gVal d.publicH
    (∀ ct ∈ (ProbComp.eval (encrypt n pk m)).support,
      ∃ r : ℕ, 1 ≤ r ∧ r < d.modulus ∧
        ct = encNat (powMod d.modulus d.gVal m * powMod d.modulus d.publicH r % d.modulus)) ∧
    0 ∉ (ProbComp.eval
      ((· + 1) <$> ProbComp.sampleModNat (n + (encNat d.modulus).length)
        (d.modulus - 1))).support := by
  intro pk
  refine ⟨fun ct hct => ?_, fun h0 => ?_⟩
  · dsimp only [pk] at hct
    obtain ⟨r, hr1, hrN, rfl⟩ := exists_of_mem_support_encrypt d.isValidOUPublicKey_pk hct
    exact ⟨r, hr1, hrN, rfl⟩
  · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at h0
    obtain ⟨rRaw, _, hr0⟩ := h0
    omega

/-! ### Randomized Bertrand Prime Modulus Family Satisfying `hsize` Unconditionally -/

/-- Data-carrying finite subtype of Bertrand-bounded odd prime pairs preserving `2 ^ n < d.p`,
`d.p < d.q`, `n ≤ d.p.size`, and polynomial bit-length bounds without `Prop` erasure. -/
private abbrev BertrandModulus (n : ℕ) : Type :=
  { d : ModulusDesc //
    max 2 (2 ^ n) < d.p ∧ d.p ≤ 2 * max 2 (2 ^ n) ∧
    2 * max 2 (2 ^ n) < d.q ∧ d.q ≤ 4 * max 2 (2 ^ n) }

private instance (n : ℕ) : Nonempty (BertrandModulus n) := by
  let k := max 2 (2 ^ n)
  obtain ⟨p, hp, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  obtain ⟨q, hq, h2kq, hq4k⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * k) (by omega)
  refine ⟨⟨⟨p, q, hp, hq, by omega, by omega, by omega⟩, hkp, hp2k, h2kq, ?_⟩⟩
  change q ≤ 4 * k
  omega

private noncomputable instance (n : ℕ) : Fintype (BertrandModulus n) := by
  let f : BertrandModulus n → Fin (2 * max 2 (2 ^ n) + 1) × Fin (4 * max 2 (2 ^ n) + 1) :=
    fun b =>
      (⟨b.val.p, by have := b.property.2.1; omega⟩,
       ⟨b.val.q, by have := b.property.2.2.2; omega⟩)
  refine Fintype.ofInjective f fun a b hab => ?_
  have hp : a.val.p = b.val.p := congrArg (fun x => x.1.val) hab
  have hq : a.val.q = b.val.q := congrArg (fun x => x.2.val) hab
  exact Subtype.ext (ModulusDesc.toPair.injective (Prod.ext hp hq))

/-- Randomized uniform Bertrand modulus sampler over `BertrandModulus n`. -/
private noncomputable def bertrandGen (n : ℕ) : ProbComp ModulusDesc :=
  Subtype.val <$> ProbComp.uniform (BertrandModulus n)

private theorem bertrandGen_bounds (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (bertrandGen n)).support,
      2 ^ n < d.p ∧ d.p < d.q ∧ n ≤ d.p.size ∧ n ≤ d.q.size ∧
        d.p.size ≤ n + 3 ∧ d.q.size ≤ n + 4 := by
  intro d hd
  simp only [bertrandGen, ProbComp.eval_map, ProbComp.eval_uniform, PMF.mem_support_map_iff] at hd
  rcases hd with ⟨b, -, rfl⟩
  obtain ⟨hkp, hp2k, h2kq, hq4k⟩ := b.property
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hp2n : 2 ^ n < b.val.p := lt_of_le_of_lt (le_max_right 2 (2 ^ n)) hkp
  have hp_lt_q : b.val.p < b.val.q := lt_of_le_of_lt hp2k h2kq
  refine ⟨hp2n, hp_lt_q, (Nat.lt_size.mpr hp2n.le).le,
    (Nat.lt_size.mpr (hp2n.trans hp_lt_q).le).le, Nat.size_le.mpr ?_, Nat.size_le.mpr ?_⟩
  · rw [pow_add]
    omega
  · rw [pow_add]
    omega

private theorem size_bertrandGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (bertrandGen n)).support, n ≤ d.p.size :=
  fun d hd => (bertrandGen_bounds n d hd).2.2.1

/-- Positive witness preserving `2 ^ n < d.p`, `d.p < d.q`, and polynomial prime bit-lengths on the
support of `bertrandGen n`, together with non-degeneracy (`∃ d₁ ≠ d₂`) at `n = 2`. -/
example (n : ℕ) :
    (∀ d ∈ (ProbComp.eval (bertrandGen n)).support,
      2 ^ n < d.p ∧ d.p < d.q ∧ d.p.size ≤ n + 3 ∧ d.q.size ≤ n + 4) ∧
    (∃ d₁ ∈ (ProbComp.eval (bertrandGen 2)).support,
      ∃ d₂ ∈ (ProbComp.eval (bertrandGen 2)).support, d₁ ≠ d₂) := by
  let b₁ : BertrandModulus 2 :=
    ⟨⟨5, 11, by norm_num, by norm_num, by decide, by decide, by decide⟩,
      by decide, by decide, by decide, by decide⟩
  let b₂ : BertrandModulus 2 :=
    ⟨⟨7, 11, by norm_num, by norm_num, by decide, by decide, by decide⟩,
      by decide, by decide, by decide, by decide⟩
  refine ⟨fun d hd => ?_, b₁.val, ?_, b₂.val, ?_, fun h => ?_⟩
  · obtain ⟨hp2n, hpq, -, -, hps, hqs⟩ := bertrandGen_bounds n d hd
    exact ⟨hp2n, hpq, hps, hqs⟩
  · simp only [bertrandGen, ProbComp.eval_map, ProbComp.eval_uniform, PMF.mem_support_map_iff]
    exact ⟨b₁, Probability.PMF.mem_support_uniformOfFintype b₁, rfl⟩
  · simp only [bertrandGen, ProbComp.eval_map, ProbComp.eval_uniform, PMF.mem_support_map_iff]
    exact ⟨b₂, Probability.PMF.mem_support_uniformOfFintype b₂, rfl⟩
  · have hp := congrArg ModulusDesc.p h
    norm_num [b₁, b₂] at hp

/-- At randomized `bertrandGen`, `PSubgroupHard` is the sole premise of `PSubgroupHard.indcpaOn`. -/
theorem bertrand_indcpaOn (hPS : PSubgroupHard fun n => ProbComp.eval (bertrandGen n)) :
    Encryption.INDCPAOn validMessages encNat (keyGenFromModulus bertrandGen) encrypt :=
  hPS.indcpaOn size_bertrandGen

/-! ### Non-Vacuity: `PSubgroupHard` Fails on Constant and Deterministic-PPT Modulus Samplers -/

/-- Negative witness: `PSubgroupHard` fails on any deterministic polynomial-time modulus generator
`gen` (`∀ n, ProbComp.eval (gen n) = PMF.pure (d n)`), because rerunning `gen n` factors
`modulus (d n).p (d n).q` with probability `1`. -/
private theorem not_pSubgroupHard_of_deterministic_isPPTOn {gen : ℕ → ProbComp ModulusDesc}
    {d : ℕ → ModulusDesc} (hgen : IsPPTOn encUnary encModulusDesc gen)
    (hdet : ∀ n, ProbComp.eval (gen n) = PMF.pure (d n)) :
    ¬ PSubgroupHard (fun n => ProbComp.eval (gen n)) := by
  intro hPS
  have hfac := hPS.modulusFactoringHard
  let F : ℕ → ℕ → ProbComp (ℕ × ℕ) := fun n _ =>
    (fun m : ModulusDesc => (m.p, m.p * m.q)) <$> gen n
  have hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) (fun p => F p.1 p.2) := by
    have hproj : ComputableInPolyTime (fun m : ModulusDesc => (m.p, m.p * m.q))
        encModulusDesc (encProd encNat encNat) := by
      have _ := computableInPolyTime_modulusDesc_p
      have _ := computableInPolyTime_modulusDesc_q
      realize_ppt
    exact (hgen.preprocess (by realize_ppt)).map hproj
  have hneg := hfac F hF
  have heval (n : ℕ) :
      modulusFactoringGame (fun k => (ProbComp.eval (gen k)).map fun m => modulus m.p m.q) F n =
        PMF.pure true := by
    have hp1 : 1 < (d n).p := (d n).prime_p.one_lt
    have hq1 : 1 < (d n).q := (d n).prime_q.one_lt
    have hpq1 : 1 < (d n).p * (d n).q := by nlinarith
    have hmul : (d n).p * ((d n).p * (d n).q) = modulus (d n).p (d n).q := by
      unfold modulus
      ring
    simp [modulusFactoringGame, F, hdet, hp1, hpq1, hmul]
  simp only [heval] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

/-- `PSubgroupHard` fails on any constant modulus distribution `fun _ => PMF.pure d` as an immediate
instance of `not_pSubgroupHard_of_deterministic_isPPTOn`. -/
theorem not_pSubgroupHard_const (d : ModulusDesc) : ¬ PSubgroupHard (fun _ => PMF.pure d) :=
  not_pSubgroupHard_of_deterministic_isPPTOn (gen := fun _ => pure d) (d := fun _ => d)
    (ComputableInPolyTime.const d).isPPTOn (fun _ => ProbComp.eval_pure d)

/-- Non-constant deterministic PPT instance of `not_pSubgroupHard_of_deterministic_isPPTOn`. -/
example (d₀ d₁ : ModulusDesc) :
    ¬ PSubgroupHard (fun n => ProbComp.eval (pure (if n = 0 then d₀ else d₁))) :=
  not_pSubgroupHard_of_deterministic_isPPTOn (d := fun n => if n = 0 then d₀ else d₁)
    (by
      have h0 : ComputableInPolyTime (fun _ : ℕ => d₀) encUnary encModulusDesc :=
        ComputableInPolyTime.const d₀
      have h1 : ComputableInPolyTime (fun _ : ℕ => d₁) encUnary encModulusDesc :=
        ComputableInPolyTime.const d₁
      realize_ppt)
    (fun _ => ProbComp.eval_pure _)

/-! ### Regression Checks: Mod-`p` / Mod-`q` Trivial-Base Rejection and Non-Degenerate `h ≠ 1` -/

/-- Boundary checks across `0`, `1`, `2`, `(p = 3, q = 5)` (`N = 45`), `(p = 3, q = 19)`
(`N = 171`, where `2 ^ 171 ≡ 170 = N - 1`), and the Wieferich prime `(p = 1093, q = 5)`
(`2 ^ 1092 ≡ 1 (mod 1093 ^ 2)`):
- `isValidBase` rejects `0`, `1`, mod-`q` trivial bases (`11, 31, 41 ≡ 1 (mod 5)`), mod-`p` trivial
  bases (`4, 7 ≡ 1 (mod 3)`), `h = N - 1` bases (`14, 29` mod `45` and `2` mod `171`), and
  Wieferich base `2` at `p = 1093`, while accepting the exact `4` valid bases `{2, 23, 32, 38}`
  modulo `45`, the switched fallback base `137` at `(3, 19)` (with `137 ^ 171 ≡ 134 (mod 171)`, a
  nontrivial order-2 square root of `1` modulo `171` since `134 ^ 2 % 171 = 1`, which remains
  accepted because only `h ∈ {1, N - 1}` is excluded), and the Wieferich-adjusted CRT base at
  `(1093, 5)`.
- At `p = 1, q = 5`, `(validBaseUnits 1 5).card = 0` whereas `isValidBase 1 5 2 = true`, witnessing
  that `1 < p` in `mem_validBaseUnits_iff_isValidBase` cannot be dropped. -/
theorem validBase_boundaries_and_wieferich_concrete :
    isValidBase 0 0 0 = false ∧
    isValidBase 0 5 2 = false ∧
    isValidBase 3 0 2 = false ∧
    isValidBase 2 3 2 = false ∧
    isValidBase 3 5 0 = false ∧
    isValidBase 3 5 1 = false ∧
    isValidBase 3 5 4 = false ∧
    isValidBase 3 5 7 = false ∧
    isValidBase 3 5 11 = false ∧
    isValidBase 3 5 14 = false ∧
    isValidBase 3 5 29 = false ∧
    isValidBase 3 5 31 = false ∧
    isValidBase 3 5 41 = false ∧
    decrypt (secretKeyOf 3 5 31) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 11) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 29) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 4) (encNat 2) = none ∧
    (Finset.range 45).filter (fun g => isValidBase 3 5 g = true) = {2, 23, 32, 38} ∧
    (validBaseUnits 3 5).card = 4 ∧
    (validBaseUnits 1 5).card = 0 ∧
    isValidBase 1 5 2 = true ∧
    powMod 171 2 171 = 170 ∧
    isValidBase 3 19 2 = false ∧
    isValidBase 3 19 137 = true ∧
    powMod 171 137 171 = 134 ∧
    powMod (1093 ^ 2) 2 1092 = 1 ∧
    isValidBase 1093 5 2 = false ∧
    isValidBase 1093 5
      (crtCombine (1093 ^ 2) 5 (2 * (1 + 1093)) 2 (BinaryGcd.modInv (1093 ^ 2) 5)) = true := by
  decide +kernel

/-- Every base `g` accepted by `isValidBase d.p d.q` has `Nat.gcd (g - 1) N = 1`, nontrivial
residues `g % p ≠ 1` and `g % q ≠ 1`, nontrivial subgroup generator
`h = powMod N g N ∉ {1, N - 1}`, and induces a valid public key. -/
theorem isValidBase_coprime_sub_one_and_powMod_ne_one (d : ModulusDesc) {g : ℕ}
    (hg : isValidBase d.p d.q g = true) :
    Nat.gcd (g - 1) (modulus d.p d.q) = 1 ∧
      g % d.p ≠ 1 ∧ g % d.q ≠ 1 ∧
      powMod (modulus d.p d.q) g (modulus d.p d.q) ≠ 1 ∧
      powMod (modulus d.p d.q) g (modulus d.p d.q) ≠ modulus d.p d.q - 1 ∧
      isValidOUPublicKey
        (publicKeyOf (modulus d.p d.q) g (powMod (modulus d.p d.q) g (modulus d.p d.q))) =
        true := by
  obtain ⟨hg0, _, _, hcop1, _, hpow_neg1⟩ := isValidBase_iff.mp hg
  have hpN : d.p ∣ modulus d.p d.q := ⟨d.p * d.q, by unfold modulus; ring⟩
  have hqN : d.q ∣ modulus d.p d.q := ⟨d.p ^ 2, by unfold modulus; ring⟩
  have hmod_ne {r : ℕ} (hr : r.Prime) (hrN : r ∣ modulus d.p d.q) : g % r ≠ 1 := fun h1 => by
    have hdiv := Nat.div_add_mod g r
    rw [h1] at hdiv
    have hdvd : r ∣ g - 1 := ⟨g / r, by omega⟩
    exact hr.not_dvd_one (hcop1 ▸ Nat.dvd_gcd hdvd hrN)
  exact ⟨hcop1, hmod_ne d.prime_p hpN, hmod_ne d.prime_q hqN,
    powMod_modulus_ne_one_of_isValidBase hg, hpow_neg1,
    isValidOUPublicKey_of_isValidBase hg⟩

/-- The former weak CRT fallback base `g₀ ≡ 1 + p (mod p ^ 2), 1 (mod q)` is universally rejected
by `isValidBase` and excluded from both `sampleValidBase` and `validBaseUnits`. -/
theorem weakCrtBase_rejected_and_excluded (d : ModulusDesc) (n : ℕ) :
    let g₀ := crtCombine (d.p ^ 2) d.q (1 + d.p) 1 (BinaryGcd.modInv (d.p ^ 2) d.q)
    isValidBase d.p d.q g₀ = false ∧
      g₀ ∉ (ProbComp.eval (sampleValidBase n d.p d.q)).support ∧
      ∀ u ∈ validBaseUnits d.p d.q, (u.val : ZMod (modulus d.p d.q)).val ≠ g₀ := by
  intro g₀
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have hinv : (BinaryGcd.modInv (d.p ^ 2) d.q : ZMod d.q) * (d.p ^ 2 : ℕ) = 1 := by
    have hm := BinaryGcd.mul_modInv_modEq_one d.prime_q.pos (modulus_coprime_parts d)
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, mul_comm] at hm
  have hmod_q : g₀ % d.q = 1 := by
    have hm := crtCombine_modEq_right d.prime_q.pos hinv (1 + d.p) 1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt d.prime_q.one_lt] at hm
  have hfalse : isValidBase d.p d.q g₀ = false :=
    Bool.eq_false_iff.mpr fun hv =>
      (isValidBase_coprime_sub_one_and_powMod_ne_one d hv).2.2.1 hmod_q
  refine ⟨hfalse, fun hmem => ?_, fun u hu heq => ?_⟩
  · exact Bool.false_ne_true (hfalse ▸ isValidBase_of_mem_support_sampleValidBase d n hmem)
  · have hv := (mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u).mp hu
    rw [heq] at hv
    exact Bool.false_ne_true (hfalse ▸ hv)

/-- Every public key in the support of `keyGenFromModulus gen n` or `publicKeyLaw` satisfies
`isValidOUPublicKey`, `Nat.gcd (g - 1) N = 1`, `h ≠ 1`, and `h ≠ N - 1`. -/
theorem keyGenFromModulus_and_publicKeyLaw_publicH_ne_one
    (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    (∀ keys ∈ (ProbComp.eval (keyGenFromModulus gen n)).support,
      let N := pkModulus keys.1
      let g := ofBits (undelimit (dropDelimited keys.1))
      let h := ofBits (dropDelimited (dropDelimited keys.1))
      isValidOUPublicKey keys.1 = true ∧ Nat.gcd (g - 1) N = 1 ∧ h ≠ 1 ∧ h ≠ N - 1) ∧
    (∀ pk ∈ (publicKeyLaw (fun k => ProbComp.eval (gen k)) n).support,
      let N := pkModulus pk
      let g := ofBits (undelimit (dropDelimited pk))
      let h := ofBits (dropDelimited (dropDelimited pk))
      isValidOUPublicKey pk = true ∧ Nat.gcd (g - 1) N = 1 ∧ h ≠ 1 ∧ h ≠ N - 1) := by
  refine ⟨fun keys hkeys => ?_, fun pk hpk => ?_⟩
  · obtain ⟨d, _, g, hg, hk⟩ := exists_of_mem_support_keyGenFromModulus gen n hkeys
    have hk1 : keys.1 =
        publicKeyOf (modulus d.p d.q) g (powMod (modulus d.p d.q) g (modulus d.p d.q)) :=
      congrArg Prod.fst hk
    rw [hk1]
    obtain ⟨hcop1, _, _, hh1, hhn1, hvpk⟩ := isValidBase_coprime_sub_one_and_powMod_ne_one d hg
    refine ⟨hvpk, ?_⟩
    simp only [pkModulus, publicKeyOf, undelimit_encProd, dropDelimited_encProd, ofBits_encNat]
    exact ⟨hcop1, hh1, hhn1⟩
  · unfold publicKeyLaw at hpk
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hpk
    obtain ⟨d, _, u, _, rfl⟩ := hpk
    have hg := (mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u.val).mp u.property
    obtain ⟨hcop1, _, _, hh1, hhn1, _⟩ := isValidBase_coprime_sub_one_and_powMod_ne_one d hg
    refine ⟨isValidOUPublicKey_of_mem_validBaseUnits d u.property, ?_⟩
    simp only [pkModulus, undelimit_publicKeyOf, dropDelimited_publicKeyOf, undelimit_encProd,
      dropDelimited_encProd, ofBits_encNat]
    exact ⟨hcop1, hh1, hhn1⟩

/-! ### Regression Checks: Public-Key Framing, Coprimality, and `h ∉ {1, N - 1}` Validation -/

/-- Concrete `decide +kernel` positive and negative checks for `isValidOUPublicKey`: accepts honest
public keys `(45, 2, 17)` and `(175, 2, 2 ^ 175 mod 175)`, while rejecting malformed framings (`[]`,
`[true]`, `[false]`, `delimitMalleated`, 2-tuple, trailing `false`), small moduli (`N ≤ 2`), invalid
generators (`g ∈ {0, 1, N - 1, N}`, non-unit `g = 15`, `gcd(g - 1, N) = 5` at `g = 11`), and
degenerate or non-unit subgroup bases (`h ∈ {0, 1, N - 1, N}`, non-unit `h = 15`). -/
theorem isValidOUPublicKey_validation_concrete :
    isValidOUPublicKey (publicKeyOf 45 2 17) = true ∧
    isValidOUPublicKey (publicKeyOf 175 2 (powMod 175 2 175)) = true ∧
    isValidOUPublicKey [] = false ∧
    isValidOUPublicKey [true] = false ∧
    isValidOUPublicKey [false] = false ∧
    isValidOUPublicKey (delimitMalleated (encNat 45)) = false ∧
    isValidOUPublicKey (encProd encNat encNat (45, 2)) = false ∧
    isValidOUPublicKey (publicKeyOf 45 2 17 ++ [false]) = false ∧
    isValidOUPublicKey (publicKeyOf 0 1 1) = false ∧
    isValidOUPublicKey (publicKeyOf 1 1 1) = false ∧
    isValidOUPublicKey (publicKeyOf 2 1 1) = false ∧
    isValidOUPublicKey (publicKeyOf 45 0 17) = false ∧
    isValidOUPublicKey (publicKeyOf 45 1 17) = false ∧
    isValidOUPublicKey (publicKeyOf 45 44 17) = false ∧
    isValidOUPublicKey (publicKeyOf 45 45 17) = false ∧
    isValidOUPublicKey (publicKeyOf 45 11 17) = false ∧
    isValidOUPublicKey (publicKeyOf 45 15 17) = false ∧
    isValidOUPublicKey (publicKeyOf 45 2 0) = false ∧
    isValidOUPublicKey (publicKeyOf 45 2 1) = false ∧
    isValidOUPublicKey (publicKeyOf 45 2 44) = false ∧
    isValidOUPublicKey (publicKeyOf 45 2 45) = false ∧
    isValidOUPublicKey (publicKeyOf 45 2 15) = false := by
  decide +kernel

/-- Universal public-key rejection in `encrypt`: `h = 1` (deterministic bypass), `h = N - 1`
(order-2 collapse), `h = 0`, empty `pk = []`, and trailing-`false` `publicKeyOf N g h ++ [false]`
all fail `isValidOUPublicKey`, return failure sentinel `pure []` in `encrypt`, and decrypt to `none`
under every `sk`; by contrast, any valid `pk` emits strictly non-empty ciphertexts, separating
`encrypt n (pk ++ [false]) m` from `encrypt n pk m`. -/
theorem encrypt_rejects_malicious_and_unframed_pk (n N g h m : ℕ) (sk : List Bool) :
    encrypt n (publicKeyOf N g 1) m = pure [] ∧
    encrypt n (publicKeyOf N g (N - 1)) m = pure [] ∧
    encrypt n (publicKeyOf N g 0) m = pure [] ∧
    encrypt n [] m = pure [] ∧
    encrypt n (publicKeyOf N g h ++ [false]) m = pure [] ∧
    decrypt sk [] = none ∧
    (isValidOUPublicKey (publicKeyOf N g h) = true →
      (∀ ct ∈ (ProbComp.eval (encrypt n (publicKeyOf N g h) m)).support, ct ≠ []) ∧
      ProbComp.eval (encrypt n (publicKeyOf N g h ++ [false]) m) ≠
        ProbComp.eval (encrypt n (publicKeyOf N g h) m)) := by
  have hfalse_of (p : List Bool) (hnot : ¬ isValidOUPublicKey p = true) :
      encrypt n p m = pure [] :=
    encrypt_of_isValidOUPublicKey_eq_false n (Bool.eq_false_iff.mpr hnot) m
  have hdec_nil : decrypt sk [] = none := by
    dsimp only [decrypt]
    split_ifs with hc
    · simp [decryptNat, show ofBits [] = 0 from rfl]
    · rfl
  have htrail : ¬ isValidOUPublicKey (publicKeyOf N g h ++ [false]) = true := fun hv => by
    have hfr := (isValidOUPublicKey_iff.mp hv).1
    have h1 : undelimit (publicKeyOf N g h ++ [false]) = encNat N := by
      simp only [publicKeyOf, encProd_apply, List.append_assoc, undelimit_delimit_append]
    have h2 : dropDelimited (publicKeyOf N g h ++ [false]) =
        delimit (encNat g) ++ (encNat h ++ [false]) := by
      simp only [publicKeyOf, encProd_apply, List.append_assoc, dropDelimited_delimit_append]
    have h3 : undelimit (delimit (encNat g) ++ (encNat h ++ [false])) = encNat g :=
      undelimit_delimit_append _ _
    have h4 : dropDelimited (delimit (encNat g) ++ (encNat h ++ [false])) = encNat h ++ [false] :=
      dropDelimited_delimit_append _ _
    have h5 : ofBits (encNat h ++ [false]) = h := by
      simp only [ofBits, List.foldr_append]
      exact ofBits_encNat h
    rw [h1, h2, h3, h4, h5, ofBits_encNat, ofBits_encNat] at hfr
    have hlen := congrArg List.length hfr
    simp [publicKeyOf] at hlen
  refine ⟨hfalse_of _ fun hv => ?_, hfalse_of _ fun hv => ?_, hfalse_of _ fun hv => ?_,
    hfalse_of _ (by decide), hfalse_of _ htrail, hdec_nil, fun hv => ?_⟩
  · have := (isValidOUPublicKey_iff.mp hv).2.2.2.2.2.2.1
    simp only [publicKeyOf, dropDelimited_encProd, ofBits_encNat] at this
    omega
  · have := (isValidOUPublicKey_iff.mp hv).2.2.2.2.2.2.2.1
    simp only [publicKeyOf, undelimit_encProd, dropDelimited_encProd, ofBits_encNat] at this
    omega
  · have := (isValidOUPublicKey_iff.mp hv).2.2.2.2.2.2.1
    simp only [publicKeyOf, dropDelimited_encProd, ofBits_encNat] at this
    omega
  · have hnonempty :
        ∀ ct ∈ (ProbComp.eval (encrypt n (publicKeyOf N g h) m)).support, ct ≠ [] := by
      intro ct hct hnil
      obtain ⟨r, _, _, hct_eq⟩ := exists_of_mem_support_encrypt hv hct
      have hv' := isValidOUPublicKey_iff.mp hv
      simp only [publicKeyOf, undelimit_encProd, dropDelimited_encProd, ofBits_encNat] at hv'
      have hcop : Nat.Coprime (powMod N g m * powMod N h r % N) N :=
        (ZMod.coprime_mod_iff_coprime _ _).mpr
          ((coprime_powMod hv'.2.2.2.2.1 m).mul_left (coprime_powMod hv'.2.2.2.2.2.2.2.2 r))
      have h0 : powMod N g m * powMod N h r % N = 0 :=
        encNat.injective (hct_eq.symm.trans hnil)
      rw [h0, Nat.coprime_zero_left] at hcop
      have hN2 := hv'.2.1
      omega
    refine ⟨hnonempty, fun heq => ?_⟩
    have hmem : ([] : List Bool) ∈ (ProbComp.eval (encrypt n (publicKeyOf N g h) m)).support := by
      rw [← heq, hfalse_of _ htrail, ProbComp.eval_pure, PMF.support_pure]
      exact rfl
    exact hnonempty [] hmem rfl

end CslibFrontierTests.Crypto.OkamotoUchiyamaSecurity
