/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.DigitExtract
public import CslibFrontier.Foundations.Data.Polynomial.ChenHan
public import CslibFrontier.Init

/-!
# BFV Digit Extraction with Chen-Han Lifting Polynomials

Instantiates the generic BFV digit-extraction framework in
`CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean` with the falling-factorial Newton
lowest-digit-retention polynomials `Cslib.ForMathlib.Polynomial.chenHanLiftPoly` from
`CslibFrontier/Foundations/Data/Polynomial/ChenHan.lean`, which realize the degree upper bound
`(k - 1) * (p - 1) + 1` of [ChenHan2018], Section 3.2, Lemma 3 (EUROCRYPT 2018, LNCS 10820,
pp. 315-337; Cryptology ePrint Archive, Report 2018/067) and are proved degree-minimal in
`ChenHan.lean`:

1. **Circuit and noise bound** (`bfvDigitExtractChenHan`, `bfvDigitExtractChenHanNoise`): iterates
   `r` digit-stripping steps using `chenHanLiftPoly p (e + j + 1)` for descending
   `j = r - 1, …, 0` (precisions `e + r, …, e + 1`, degrees `(e + j) * (p - 1) + 1`).
2. **Correctness and library-original comparison against Beigel-Tarui**
   (`bfvDigitExtractChenHan_phase_and_noise_le`, `bfvDigitExtractChenHan_decrypt_eq`,
   `bfvDigitExtractChenHanNoise_le_beigelTarui`): establishes exact decryption to
   `((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1` and proves (library-original; not in [ChenHan2018], which
   compares against S. Halevi and V. Shoup, *Bootstrapping for HElib*, EUROCRYPT 2015, LNCS 9056,
   pp. 641-670, Cryptology ePrint Archive, Report 2014/873, Section 5.3, Corollary 5.5) that the
   computable worst-case `ℓ_∞` noise bound never exceeds the [BeigelTarui1994]-based bound
   `bfvDigitExtractNoise` for any `p` and `e`.

## Scope

Deterministic algebraic and worst-case `ℓ_∞` noise bounds for constant plaintexts `u • 1` under
`p ^ (e + r) ∣ q`, directly instantiating `bfvDigitExtractWith` and `bfvDigitExtractNoiseWith`
without baby-step / giant-step evaluation, linear `CoeffToSlot` / `SlotToCoeff` layers, RNS
variants, security reductions, or runtime certificates. Only the existence of lowest-digit-removal
polynomials of degree at most `(k - 1) * (p - 1) + 1` and their use in prime-power digit extraction
are from [ChenHan2018], Section 3.2, Lemma 3; the explicit falling-factorial Newton polynomial
construction, degree minimality in `ChenHan.lean`, and noise comparison against
`bfvDigitExtractNoise` are library-original.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractChenHan`: `r`-step BFV digit extraction instantiated with
  `Cslib.ForMathlib.Polynomial.chenHanLiftPoly`.
* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractChenHanNoise`: computable worst-case `ℓ_∞` noise bound at
  degree `(k - 1) * (p - 1) + 1` (proved minimal in `ChenHan.lean`).

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractChenHan_zero`: zero-step identity.
* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractChenHan_phase_and_noise_le`: phase invariant and noise
  bound for `bfvDigitExtractChenHan`.
* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractChenHan_decrypt_eq`: decryption correctness when
  `2 * p ^ e * bfvDigitExtractChenHanNoise d q p e r P B_in < q`.
* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractChenHanNoise_le_beigelTarui`: library-original comparison
  `bfvDigitExtractChenHanNoise d q p e r P B_in ≤ bfvDigitExtractNoise d q p e r P B_in` for all
  `p e : ℕ`.

## References

Background references only.

* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], EUROCRYPT 2018, LNCS 10820, pp. 315-337, Springer, 2018; Cryptology
  ePrint Archive, Report 2018/067, Section 3.2, Lemma 3: existence of lowest-digit-removal
  polynomials of degree at most `(k - 1) * (p - 1) + 1` and prime-power digit extraction (comparing
  against S. Halevi and V. Shoup, *Bootstrapping for HElib*, EUROCRYPT 2015, LNCS 9056,
  pp. 641-670, Cryptology ePrint Archive, Report 2014/873, Section 5.3, Corollary 5.5; no degree
  lower bound or Beigel-Tarui comparison).
* [R. Beigel and J. Tarui, *On ACC*][BeigelTarui1994], Computational Complexity 4(4), pp. 350-366,
  1994: background for the baseline bound `bfvDigitExtractNoise` compared in
  `bfvDigitExtractChenHanNoise_le_beigelTarui` (not cited in [ChenHan2018]).
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial

/-- `r`-step iterative BFV digit extraction instantiated with the lifting polynomials
`chenHanLiftPoly p` of degree at most `(k - 1) * (p - 1) + 1` at precision `p ^ k`. -/
@[expose] noncomputable def bfvDigitExtractChenHan (d q p e : ℕ) :
    ℕ → (P : LeveledParams q) → KeySwitchKey d q P.ksLen → Ciphertext d q → Ciphertext d q :=
  bfvDigitExtractWith (chenHanLiftPoly p) d q p e

/-- Zero-step Chen-Han BFV digit extraction is the identity on ciphertexts. -/
@[simp] theorem bfvDigitExtractChenHan_zero (d q p e : ℕ) (P : LeveledParams q)
    (rlk : KeySwitchKey d q P.ksLen) (ct : Ciphertext d q) :
    bfvDigitExtractChenHan d q p e 0 P rlk ct = ct :=
  bfvDigitExtractWith_zero (chenHanLiftPoly p) d q p e P rlk ct

/-- Computable worst-case `ℓ_∞` noise bound for `bfvDigitExtractChenHan`, composing `hornerNoise`
at degree `(k - 1) * (p - 1) + 1` across `r` steps. -/
@[expose] def bfvDigitExtractChenHanNoise (d q p e : ℕ) : ℕ → LeveledParams q → ℕ → ℕ :=
  bfvDigitExtractNoiseWith (fun k => (k - 1) * (p - 1) + 1) d q p e

/-- Phase invariant and worst-case `ℓ_∞` noise bound for `bfvDigitExtractChenHan`. -/
theorem bfvDigitExtractChenHan_phase_and_noise_le {d q p e : ℕ} [NeZero q] (hp : p.Prime)
    (P : LeveledParams q) (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q P.ksLen)
    (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs : ∀ i, |s.coeffs i| ≤ P.secretBd)
    (hrlk : IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ P.kskBd) :
    ∀ (r u B_in : ℕ) (ct : Ciphertext d q), p ^ (e + r) ∣ q →
      (∃ v : Negacyclic ℤ d,
        PhaseRel (p ^ (e + r)) (castPoly s) ct
          (plainLift ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))) v ∧
        ∀ i, |v.coeffs i| ≤ B_in) →
      ∃ v_out : Negacyclic ℤ d,
        PhaseRel (p ^ e) (castPoly s) (bfvDigitExtractChenHan d q p e r P rlk ct)
          (plainLift (((u / p ^ r : ℕ) : ZMod (p ^ e)) • (1 : Negacyclic (ZMod (p ^ e)) d)))
          v_out ∧
        ∀ i, |v_out.coeffs i| ≤ bfvDigitExtractChenHanNoise d q p e r P B_in :=
  bfvDigitExtractWith_phase_and_noise_le hp
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    P s rlk e_rlk hs hrlk he_rlk

/-- Decryption correctness of `bfvDigitExtractChenHan`: for prime `p`, `p ^ (e + r) ∣ q`, valid
relinearization key (when `r ≠ 0`), and
`2 * p ^ e * bfvDigitExtractChenHanNoise d q p e r P B_in < q`,
`bfvDigitExtractChenHan` decrypts to `((u / p ^ r : ℕ) : ZMod (p ^ e)) • 1` modulo `p ^ e`. -/
theorem bfvDigitExtractChenHan_decrypt_eq {d q p e r u B_in : ℕ} (hp : p.Prime)
    (P : LeveledParams q) (s : Negacyclic ℤ d) (rlk : KeySwitchKey d q P.ksLen)
    (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs : r ≠ 0 → ∀ i, |s.coeffs i| ≤ P.secretBd)
    (hrlk : r ≠ 0 → IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : r ≠ 0 → ∀ j i, |(e_rlk j).coeffs i| ≤ P.kskBd)
    (hdvd : p ^ (e + r) ∣ q) (ct : Ciphertext d q)
    (hin : ∃ v : Negacyclic ℤ d,
      PhaseRel (p ^ (e + r)) (castPoly s) ct
        (plainLift ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))) v ∧
      ∀ i, |v.coeffs i| ≤ B_in)
    (hdec : 2 * p ^ e * bfvDigitExtractChenHanNoise d q p e r P B_in < q) :
    decrypt (p ^ e) (castPoly s) (bfvDigitExtractChenHan d q p e r P rlk ct) =
      ((u / p ^ r : ℕ) : ZMod (p ^ e)) • (1 : Negacyclic (ZMod (p ^ e)) d) :=
  bfvDigitExtractWith_decrypt_eq hp
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    P s rlk e_rlk hs hrlk he_rlk hdvd ct hin hdec

/-- Library-original noise comparison: for all `p` and `e`, Chen-Han digit extraction achieves a
worst-case `ℓ_∞` noise bound no larger than the Beigel-Tarui-based bound `bfvDigitExtractNoise`. -/
theorem bfvDigitExtractChenHanNoise_le_beigelTarui {d q p e : ℕ} (r : ℕ)
    (P : LeveledParams q) (B_in : ℕ) :
    bfvDigitExtractChenHanNoise d q p e r P B_in ≤ bfvDigitExtractNoise d q p e r P B_in := by
  rw [bfvDigitExtractNoise_eq_with]
  refine bfvDigitExtractNoiseWith_mono (fun ℓ hℓ => ?_) r P le_rfl
  by_cases hp1 : p ≤ 1
  · simp [show p - 1 = 0 by omega]
  · by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      simp
    · have h2p : 2 ≤ p := by omega
      have h2ℓ : 2 ≤ ℓ := by omega
      refine le_trans ?_ (le_max_right 1 _)
      zify [show 1 ≤ p by omega, show 1 ≤ ℓ by omega, show 1 ≤ 2 * ℓ by omega]
      nlinarith

/-! ### Independent Boundary Witnesses -/

private lemma witChenHan_decrypt {q ksLen p e r u : ℕ} (hp : p.Prime)
    (hks : q ≤ 2 ^ (ksLen * 4)) (hdvd : p ^ (e + r) ∣ q)
    (hdec : 2 * p ^ e * bfvDigitExtractChenHanNoise 2 q p e r ⟨4, ksLen, 1, 1, hks⟩ 1 < q) :
    let P : LeveledParams q := ⟨4, ksLen, 1, 1, hks⟩
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let msk : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
    let e_rlk : Fin ksLen → Negacyclic ℤ 2 := fun _ => s
    let rlk : KeySwitchKey 2 q ksLen := ⟨fun j =>
      ⟨msk, msk * castPoly s + (2 ^ (j.val * 4) : ZMod q) • (castPoly s ^ 2) +
        castPoly (e_rlk j)⟩⟩
    let ct : Ciphertext 2 q :=
      encrypt (p ^ (e + r)) (castPoly s) msk s ((u : ZMod (p ^ (e + r))) • 1)
    decrypt (p ^ e) (castPoly s) (bfvDigitExtractChenHan 2 q p e r P rlk ct) =
      ((u / p ^ r : ℕ) : ZMod (p ^ e)) • (1 : Negacyclic (ZMod (p ^ e)) 2) := by
  intro P s msk e_rlk rlk ct
  have hs : ∀ i : Fin 2, |s.coeffs i| ≤ P.secretBd := fun i => by
    change |s.coeffs i| ≤ (1 : ℤ)
    fin_cases i <;> decide
  have hrlk : IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk := fun j => by
    simp only [rlk, Ciphertext.phase]
    ring
  have hin : ∃ v : Negacyclic ℤ 2,
      PhaseRel (p ^ (e + r)) (castPoly s) ct
        (plainLift ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) 2))) v ∧
      ∀ i, |v.coeffs i| ≤ (1 : ℕ) :=
    ⟨s, by simp [PhaseRel, ct], hs⟩
  exact bfvDigitExtractChenHan_decrypt_eq hp P s rlk e_rlk (fun _ => hs) (fun _ => hrlk)
    (fun _ _ => hs) hdvd ct hin hdec

-- W1 (`p = 3, e = 1, r = 1`, `p ^ 2 = 9`): optimal degree `3 < 6`, exact decrypt at `u = 5`, and
-- strict concrete noise improvement over Beigel–Tarui `bfvDigitExtractNoise`.
private example :
    let q := 9 * 2 ^ 48
    let P : LeveledParams q := ⟨4, 13, 1, 1, by norm_num⟩
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let msk : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
    let e_rlk : Fin 13 → Negacyclic ℤ 2 := fun _ => s
    let rlk : KeySwitchKey 2 q 13 := ⟨fun j =>
      ⟨msk, msk * castPoly s + (2 ^ (j.val * 4) : ZMod q) • (castPoly s ^ 2) +
        castPoly (e_rlk j)⟩⟩
    let ct : Ciphertext 2 q := encrypt 9 (castPoly s) msk s ((5 : ZMod 9) • 1)
    (chenHanLiftPoly 3 2).natDegree = 3 ∧
      (chenHanLiftPoly 3 2).natDegree < (2 * 2 - 1) * (3 - 1) ∧
      bfvDigitExtractChenHanNoise 2 q 3 1 1 P 1 < bfvDigitExtractNoise 2 q 3 1 1 P 1 ∧
      decrypt 3 (castPoly s) (bfvDigitExtractChenHan 2 q 3 1 1 P rlk ct) =
        (1 : ZMod 3) • (1 : Negacyclic (ZMod 3) 2) := by
  intro q P s msk e_rlk rlk ct
  have hdec : 2 * 3 ^ 1 * bfvDigitExtractChenHanNoise 2 q 3 1 1 P 1 < q := by decide +kernel
  have hlt : bfvDigitExtractChenHanNoise 2 q 3 1 1 P 1 < bfvDigitExtractNoise 2 q 3 1 1 P 1 := by
    decide +kernel
  exact ⟨natDegree_chenHanLiftPoly_eq (by decide) (by decide),
    natDegree_chenHanLiftPoly_lt_beigelTarui (by decide) (by decide), hlt,
    witChenHan_decrypt (p := 3) (e := 1) (r := 1) (u := 5) (q := q) (ksLen := 13) (by decide)
      (by norm_num [q]) (by norm_num [q]) hdec⟩

-- W2 (`p = 2, e = 2, r = 1`, `p ^ 3 = 8`): optimal degree `3 < 5` and exact decrypt at `u = 5`.
private example :
    let q := 2 ^ 48
    let P : LeveledParams q := ⟨4, 12, 1, 1, by norm_num⟩
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let msk : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![3, 5]
    let e_rlk : Fin 12 → Negacyclic ℤ 2 := fun _ => s
    let rlk : KeySwitchKey 2 q 12 := ⟨fun j =>
      ⟨msk, msk * castPoly s + (2 ^ (j.val * 4) : ZMod q) • (castPoly s ^ 2) +
        castPoly (e_rlk j)⟩⟩
    let ct : Ciphertext 2 q := encrypt 8 (castPoly s) msk s ((5 : ZMod 8) • 1)
    (chenHanLiftPoly 2 3).natDegree = 3 ∧
      (chenHanLiftPoly 2 3).natDegree < (2 * 3 - 1) * (2 - 1) ∧
      decrypt 4 (castPoly s) (bfvDigitExtractChenHan 2 q 2 2 1 P rlk ct) =
        (2 : ZMod 4) • (1 : Negacyclic (ZMod 4) 2) := by
  intro q P s msk e_rlk rlk ct
  have hdec : 2 * 2 ^ 2 * bfvDigitExtractChenHanNoise 2 q 2 2 1 P 1 < q := by decide +kernel
  exact ⟨natDegree_chenHanLiftPoly_eq Nat.prime_two (by decide),
    natDegree_chenHanLiftPoly_lt_beigelTarui Nat.prime_two (by decide),
    witChenHan_decrypt (p := 2) (e := 2) (r := 1) (u := 5) (q := q) (ksLen := 12) Nat.prime_two
      (by norm_num [q]) (by norm_num [q]) hdec⟩

-- W3: optimality lower bound at `p = 3, e = 2` (no polynomial of degree `≤ 2` lifts `x % 3` mod
-- `9`) and universal `r = 0` identity boundary.
private example :
    (¬ ∃ P : Polynomial ℤ, P.natDegree ≤ 2 ∧ ∀ x : ℤ, P.eval x ≡ x % 3 [ZMOD 9]) ∧
      ∀ (d q p e : ℕ) (P : LeveledParams q) (rlk : KeySwitchKey d q P.ksLen)
        (ct : Ciphertext d q), bfvDigitExtractChenHan d q p e 0 P rlk ct = ct := by
  refine ⟨?_, fun _ _ _ _ _ _ _ => bfvDigitExtractChenHan_zero _ _ _ _ _ _ _⟩
  rintro ⟨P, hdeg, hmod⟩
  have hlb := le_natDegree_of_eval_modEq_mod (p := 3) (e := 2) (by decide) (by decide) hmod
  omega

end Cslib.Crypto.RLWE.BFV
