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
import Mathlib.NumberTheory.Bertrand

/-!
# Tests for Okamoto–Uchiyama Key Generation and Security

Concrete executable `decide` checks, bounded Bertrand witness satisfiability for `hsize`, and the
assumption non-vacuity witness `not_pSubgroupHard_const` for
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
  have hN1 : 1 < d.modulus := by
    have hp := d.bp.prop.two_lt_fst
    have hq := d.bp.prop.two_lt_snd
    unfold Desc.modulus modulus
    nlinarith
  refine ⟨fun ct hct => ?_, fun h0 => ?_⟩
  · dsimp only [pk, publicKeyOf] at hct
    obtain ⟨r, hr1, hrN, rfl⟩ := exists_of_mem_support_encrypt hct
    exact ⟨r, hr1, hrN hN1, rfl⟩
  · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at h0
    obtain ⟨rRaw, _, hr0⟩ := h0
    omega

/-! ### Bounded Bertrand Prime Witness Satisfying `hsize` Unconditionally -/

/-- Unconditional Bertrand witness giving distinct odd primes `2 < p < q` with `2 ^ n < p`,
hence `n ≤ d.p.size`. -/
theorem exists_bounded_ouModulusDesc (n : ℕ) :
    ∃ d : ModulusDesc, n ≤ d.p.size := by
  let k := max 2 (2 ^ n)
  have hk_ne : k ≠ 0 := by omega
  obtain ⟨p, hp, hkp, _⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  obtain ⟨q, hq, hpq, _⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hp2n : 2 ^ n < p := lt_of_le_of_lt (le_max_right 2 (2 ^ n)) hkp
  have hp_gt2 : 2 < p := lt_of_le_of_lt (le_max_left 2 (2 ^ n)) hkp
  have hq_gt2 : 2 < q := lt_trans hp_gt2 hpq
  exact ⟨⟨p, q, hp, hq, hpq.ne, hp_gt2, hq_gt2⟩, (Nat.lt_size.mpr hp2n.le).le⟩

/-- Noncomputable Bertrand modulus sampler witnessing joint satisfiability of `hsize`. -/
noncomputable def bertrandGen (n : ℕ) : ProbComp ModulusDesc :=
  pure (exists_bounded_ouModulusDesc n).choose

theorem size_bertrandGen (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (bertrandGen n)).support, n ≤ d.p.size := by
  intro d hd
  simp only [bertrandGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  exact (exists_bounded_ouModulusDesc n).choose_spec

/-- At `bertrandGen`, `PSubgroupHard` is the sole premise of `PSubgroupHard.indcpaOn`. -/
theorem bertrand_indcpaOn (hPS : PSubgroupHard fun n => ProbComp.eval (bertrandGen n)) :
    Encryption.INDCPAOn validMessages encNat (keyGenFromModulus bertrandGen) encrypt :=
  hPS.indcpaOn size_bertrandGen

/-! ### Non-Vacuity: `PSubgroupHard` Fails on Constant Modulus Distributions -/

/-- `PSubgroupHard` fails on any constant modulus distribution `fun _ => PMF.pure d` because
`PSubgroupHard.modulusFactoringHard` would make factoring `modulus d.p d.q` hard. -/
theorem not_pSubgroupHard_const (d : ModulusDesc) : ¬ PSubgroupHard (fun _ => PMF.pure d) := by
  intro h
  have hfac := h.modulusFactoringHard
  have hneg := hfac (fun _ _ => pure (d.p, d.p * d.q))
    (ComputableInPolyTime.const (d.p, d.p * d.q)).isPPTOn
  have hp1 : 1 < d.p := d.prime_p.one_lt
  have hq1 : 1 < d.q := d.prime_q.one_lt
  have hpq1 : 1 < d.p * d.q := by nlinarith
  have hmul : d.p * (d.p * d.q) = modulus d.p d.q := by
    unfold modulus
    ring
  have heval (n : ℕ) :
      modulusFactoringGame (fun k => (PMF.pure d).map fun d' => modulus d'.p d'.q)
        (fun _ _ => pure (d.p, d.p * d.q)) n = PMF.pure true := by
    simp [modulusFactoringGame, hp1, hpq1, hmul]
  simp only [heval] at hneg
  exact not_negligible_const (by simp [Game.succProbability]) hneg

/-! ### Regression Checks: Mod-`p` / Mod-`q` Trivial-Base Rejection and Non-Degenerate `h ≠ 1` -/

/-- Boundary checks across `0`, `1`, `2`, `(p = 3, q = 5)` (`N = 45`), and the Wieferich prime
`(p = 1093, q = 5)` (`2 ^ 1092 ≡ 1 (mod 1093 ^ 2)`):
- `isValidBase` rejects `0`, `1`, mod-`q` trivial bases (`11, 31, 41 ≡ 1 (mod 5)`), mod-`p` trivial
  bases (`4, 7 ≡ 1 (mod 3)`), and Wieferich base `2` at `p = 1093`, while accepting the exact
  `6 = (3 - 1) * (3 - 2) * (5 - 2)` valid bases `{2, 14, 23, 29, 32, 38}` modulo `45` and the
  Wieferich-adjusted CRT base at `(1093, 5)`.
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
    isValidBase 3 5 31 = false ∧
    isValidBase 3 5 41 = false ∧
    decrypt (secretKeyOf 3 5 31) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 11) (encNat 2) = none ∧
    decrypt (secretKeyOf 3 5 4) (encNat 2) = none ∧
    (Finset.range 45).filter (fun g => isValidBase 3 5 g = true) = {2, 14, 23, 29, 32, 38} ∧
    (validBaseUnits 3 5).card = 6 ∧
    (validBaseUnits 1 5).card = 0 ∧
    isValidBase 1 5 2 = true ∧
    powMod (1093 ^ 2) 2 1092 = 1 ∧
    isValidBase 1093 5 2 = false ∧
    isValidBase 1093 5
      (crtCombine (1093 ^ 2) 5 (2 * (1 + 1093)) 2 (BinaryGcd.modInv (1093 ^ 2) 5)) = true := by
  decide +kernel

private theorem mod_ne_zero_and_ne_one_of_coprime {r g : ℕ} (hr : r.Prime) (hg0 : 0 < g)
    (hcg : Nat.Coprime g r) (hcg1 : Nat.Coprime (g - 1) r) :
    (g : ZMod r) ≠ 0 ∧ (g : ZMod r) ≠ 1 := by
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · exact hr.not_dvd_one (hcg ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff g r).mp h0) (dvd_refl r))
  · have hsub : ((g - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub hg0, h1, Nat.cast_one, sub_self]
    exact hr.not_dvd_one
      (hcg1 ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff (g - 1) r).mp hsub) (dvd_refl r))

private theorem dvd_sub_one_of_zmod_pow_prime_pow {r s g k : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hg0 : 0 < g) (hcg : Nat.Coprime g r) (hcg1 : Nat.Coprime (g - 1) r)
    (hpow : (g : ZMod r) ^ (s ^ k) = 1) : s ≤ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨hne0, hne1⟩ := mod_ne_zero_and_ne_one_of_coprime hr hg0 hcg hcg1
  let u : (ZMod r)ˣ := Units.mk0 (g : ZMod r) hne0
  have hu1 : u ≠ 1 := fun h => hne1 (congrArg Units.val h)
  have hupow : u ^ (s ^ k) = 1 := Units.ext (by simpa [u] using hpow)
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hs).mp (orderOf_dvd_of_pow_eq_one hupow)
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero] at hi
    exact hu1 (orderOf_eq_one_iff.mp hi)
  have hs_dvd : s ∣ r - 1 := by
    have hcard : Fintype.card (ZMod r)ˣ = r - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hr]
    exact dvd_trans (hi ▸ dvd_pow_self s (by omega)) (hcard ▸ orderOf_dvd_card (x := u))
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hs_dvd

/-- Every base `g` accepted by `isValidBase d.p d.q` has `Nat.gcd (g - 1) N = 1`, nontrivial
residues `g % p ≠ 1` and `g % q ≠ 1`, and nontrivial subgroup generator
`h = powMod N g N ≠ 1`. -/
theorem isValidBase_coprime_sub_one_and_powMod_ne_one (d : ModulusDesc) {g : ℕ}
    (hg : isValidBase d.p d.q g = true) :
    Nat.gcd (g - 1) (modulus d.p d.q) = 1 ∧
      g % d.p ≠ 1 ∧ g % d.q ≠ 1 ∧
      powMod (modulus d.p d.q) g (modulus d.p d.q) ≠ 1 := by
  obtain ⟨hg0, _, hcop, hcop1, _⟩ := isValidBase_iff.mp hg
  have hpN : d.p ∣ modulus d.p d.q := ⟨d.p * d.q, by unfold modulus; ring⟩
  have hqN : d.q ∣ modulus d.p d.q := ⟨d.p ^ 2, by unfold modulus; ring⟩
  have hcp : Nat.Coprime g d.p := Nat.Coprime.coprime_dvd_right hpN hcop
  have hcp1 : Nat.Coprime (g - 1) d.p := Nat.Coprime.coprime_dvd_right hpN hcop1
  have hcq : Nat.Coprime g d.q := Nat.Coprime.coprime_dvd_right hqN hcop
  have hcq1 : Nat.Coprime (g - 1) d.q := Nat.Coprime.coprime_dvd_right hqN hcop1
  have hmod_p : g % d.p ≠ 1 := fun h1 =>
    (mod_ne_zero_and_ne_one_of_coprime d.prime_p hg0 hcp hcp1).2
      (by rw [← ZMod.natCast_mod, h1, Nat.cast_one])
  have hmod_q : g % d.q ≠ 1 := fun h1 =>
    (mod_ne_zero_and_ne_one_of_coprime d.prime_q hg0 hcq hcq1).2
      (by rw [← ZMod.natCast_mod, h1, Nat.cast_one])
  refine ⟨hcop1, hmod_p, hmod_q, fun hpow => ?_⟩
  have hN0 : modulus d.p d.q ≠ 0 := (modulus_pos d.prime_p.pos d.prime_q.pos).ne'
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  rw [powMod_of_ne_zero hN0] at hpow
  have hpowZ : (g : ZMod (modulus d.p d.q)) ^ modulus d.p d.q = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  have hp_pow : (g : ZMod d.p) ^ (d.q ^ 1) = 1 := by
    have h := congrArg (ZMod.castHom hpN (ZMod d.p)) hpowZ
    simpa only [modulus, sq, mul_assoc, pow_mul, map_pow, map_natCast, map_one,
      ZMod.pow_card, pow_one] using h
  have hq_pow : (g : ZMod d.q) ^ (d.p ^ 2) = 1 := by
    have h := congrArg (ZMod.castHom hqN (ZMod d.q)) hpowZ
    simp only [map_pow, map_natCast, map_one] at h
    rw [show modulus d.p d.q = d.q * d.p ^ 2 by unfold modulus; ring, pow_mul, ZMod.pow_card] at h
    exact h
  have hqp := dvd_sub_one_of_zmod_pow_prime_pow d.prime_p d.prime_q hg0 hcp hcp1 hp_pow
  have hpq := dvd_sub_one_of_zmod_pow_prime_pow d.prime_q d.prime_p hg0 hcq hcq1 hq_pow
  have := d.two_lt_p
  omega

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

/-- Every public key in the support of `keyGenFromModulus gen n` or `publicKeyLaw` has
`Nat.gcd (g - 1) N = 1` and `h ≠ 1`. -/
theorem keyGenFromModulus_and_publicKeyLaw_publicH_ne_one
    (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    (∀ keys ∈ (ProbComp.eval (keyGenFromModulus gen n)).support,
      let N := pkModulus keys.1
      let g := ofBits (undelimit (dropDelimited keys.1))
      let h := ofBits (dropDelimited (dropDelimited keys.1))
      Nat.gcd (g - 1) N = 1 ∧ h ≠ 1) ∧
    (∀ pk ∈ (publicKeyLaw (fun k => ProbComp.eval (gen k)) n).support,
      let N := pkModulus pk
      let g := ofBits (undelimit (dropDelimited pk))
      let h := ofBits (dropDelimited (dropDelimited pk))
      Nat.gcd (g - 1) N = 1 ∧ h ≠ 1) := by
  refine ⟨fun keys hkeys => ?_, fun pk hpk => ?_⟩
  · obtain ⟨d, _, g, hg, rfl⟩ := exists_of_mem_support_keyGenFromModulus gen n hkeys
    obtain ⟨hcop1, _, _, hh⟩ := isValidBase_coprime_sub_one_and_powMod_ne_one d hg
    simpa [publicKeyOf, pkModulus] using ⟨hcop1, hh⟩
  · unfold publicKeyLaw at hpk
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hpk
    obtain ⟨d, _, u, _, rfl⟩ := hpk
    have hg := (mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u.val).mp u.property
    obtain ⟨hcop1, _, _, hh⟩ := isValidBase_coprime_sub_one_and_powMod_ne_one d hg
    simpa [publicKeyOf, pkModulus] using ⟨hcop1, hh⟩

end CslibFrontierTests.Crypto.OkamotoUchiyamaSecurity
