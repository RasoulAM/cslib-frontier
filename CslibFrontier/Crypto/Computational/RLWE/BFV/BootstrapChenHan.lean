/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Bootstrap
public import CslibFrontier.Crypto.Computational.RLWE.BFV.DigitExtractChenHan
public import CslibFrontier.Foundations.Data.Polynomial.ChenHan
public import CslibFrontier.Init

import Mathlib.Tactic.NormNum

/-!
# End-to-End BFV Bootstrapping with Chen-Han Lifting Polynomials

Instantiates the generic full-polynomial BFV bootstrapping framework in
`CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean` with the falling-factorial Newton
lowest-digit-retention polynomials `Cslib.ForMathlib.Polynomial.chenHanLiftPoly` from
`CslibFrontier/Foundations/Data/Polynomial/ChenHan.lean` (realizing the degree bound
`(ℓ - 1) * (p - 1) + 1` of [ChenHan2018], Section 3.2, Lemma 3, and proved degree-minimal in
`ChenHan.lean`), reusing the library-original digit-extraction noise dominance bound from
`CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtractChenHan.lean`:

1. **Definitions** (`bfvBootstrapChenHanNoise`, `bfvBootstrapCoeffChenHan`,
   `bfvBootstrapChenHan`): specializes `bfvBootstrapNoiseWith`, `bfvBootstrapCoeffWith`, and
   `bfvBootstrapWith` to `chenHanLiftPoly p` and degree bound `fun ℓ => (ℓ - 1) * (p - 1) + 1`.
2. **Correctness and library-original noise dominance**
   (`bfvBootstrapCoeffChenHan_phase_and_noise_le`, `bfvBootstrapChenHan_phase_and_noise_le`,
   `bfvBootstrapChenHan_decrypt_eq`, `bfvBootstrapChenHanNoise_le_beigelTarui`): transfers
   single-coefficient and full-polynomial `PhaseRel` invariants, exact decryption under
   `2 * p ^ e * bfvBootstrapChenHanNoise ... < Q`, and universal noise dominance over the
   [BeigelTarui1994]-based `bfvBootstrapNoise` for all `d, Q, p, e, r` (library-original;
   [ChenHan2018] contains no degree lower bound or Beigel-Tarui comparison).

## Scope

Deterministic algebraic and worst-case `ℓ_∞` noise bounds for prime-power plaintext moduli
`p ^ e` with `r` noise-extraction digits and target ciphertext modulus `Q` satisfying
`p ^ (e + r) ∣ Q`. Only the existence of degree `≤ (ℓ - 1) * (p - 1) + 1` lowest-digit-removal
polynomials ([ChenHan2018], Section 3.2, Lemma 3) and their FV/BGV bootstrapping application are
from [ChenHan2018]; the explicit falling-factorial Newton construction, degree minimality in
`ChenHan.lean`, and noise comparison against `bfvBootstrapNoise` are library-original. As in
`CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean`, the modulus-switching margin
`hmargin` is unsatisfiable at `r = 0` (and at `p = 2, r = 1`). Packed-slot `CoeffToSlot` /
`SlotToCoeff`, RNS/NTT execution, probabilistic noise tails, and circular-security reductions are
out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvBootstrapChenHanNoise`: computable worst-case `ℓ_∞` noise bound for
  `bfvBootstrapChenHan` at degree `(ℓ - 1) * (p - 1) + 1` (proved minimal in `ChenHan.lean`).
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapCoeffChenHan`: `@[expose]` single-coefficient BFV bootstrapping
  instantiated with `Cslib.ForMathlib.Polynomial.chenHanLiftPoly`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapChenHan`: `@[expose]` full-polynomial BFV bootstrapping
  instantiated with `Cslib.ForMathlib.Polynomial.chenHanLiftPoly`.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvBootstrapCoeffChenHan_phase_and_noise_le`: single-coefficient `PhaseRel`
  invariant and `ℓ_∞` noise bound for `bfvBootstrapCoeffChenHan`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapChenHan_phase_and_noise_le`: full-polynomial `PhaseRel`
  invariant and `ℓ_∞` noise bound for `bfvBootstrapChenHan`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapChenHan_decrypt_eq`: exact decryption correctness for
  `bfvBootstrapChenHan`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapChenHanNoise_le_beigelTarui`: library-original comparison
  `bfvBootstrapChenHanNoise d Q p e r B_bk P ≤ bfvBootstrapNoise d Q p e r B_bk P` for all
  `d, Q, p, e, r, B_bk, P`.

## References

Background references only.

* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], EUROCRYPT 2018, LNCS 10820, pp. 315-337, Springer, 2018; Cryptology
  ePrint Archive, Report 2018/067, Section 3.2, Lemma 3: existence of lowest-digit-removal
  polynomials of degree at most `(ℓ - 1) * (p - 1) + 1` and FV/BGV bootstrapping background (no
  degree lower bound or Beigel-Tarui comparison).
* [R. Beigel and J. Tarui, *On ACC*][BeigelTarui1994], Computational Complexity 4(4), pp. 350-366,
  1994: background for `bfvBootstrapNoise` compared in `bfvBootstrapChenHanNoise_le_beigelTarui`
  (not cited in [ChenHan2018]).
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial

/-! ### 1. Chen-Han Full-Polynomial BFV Bootstrapping -/

/-- Computable worst-case `ℓ_∞` noise bound for `bfvBootstrapChenHan` at degree
`(ℓ - 1) * (p - 1) + 1`. -/
@[expose] def bfvBootstrapChenHanNoise (d Q p e r B_bk : ℕ) (P : LeveledParams Q) : ℕ :=
  bfvBootstrapNoiseWith (fun ℓ => (ℓ - 1) * (p - 1) + 1) d Q p e r B_bk P

/-- Single-coefficient BFV bootstrapping instantiated with the lifting polynomials
`chenHanLiftPoly p`. -/
@[expose] noncomputable def bfvBootstrapCoeffChenHan {d q_in Q : ℕ} (p e r : ℕ)
    (P : LeveledParams Q)
    (rlk : KeySwitchKey d Q P.ksLen) (bk : Fin d → Ciphertext d Q)
    (ct_in : Ciphertext d q_in) (i : Fin d) : Ciphertext d Q :=
  bfvBootstrapCoeffWith (chenHanLiftPoly p) p e r P rlk bk ct_in i

/-- Full-polynomial BFV bootstrapping instantiated with the lifting polynomials
`chenHanLiftPoly p`. -/
@[expose] noncomputable def bfvBootstrapChenHan {d q_in Q : ℕ} (p e r : ℕ) (P : LeveledParams Q)
    (rlk : KeySwitchKey d Q P.ksLen) (bk : Fin d → Ciphertext d Q)
    (ct_in : Ciphertext d q_in) : Ciphertext d Q :=
  bfvBootstrapWith (chenHanLiftPoly p) p e r P rlk bk ct_in

/-- Single-coefficient `PhaseRel` invariant and `ℓ_∞` noise bound for
`bfvBootstrapCoeffChenHan`. -/
theorem bfvBootstrapCoeffChenHan_phase_and_noise_le {d q_in Q p e r B_in B_bk : ℕ} [NeZero Q]
    (hq : 0 < q_in) (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ d)
    (rlk : KeySwitchKey d Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs_out : ∀ k, |s_out.coeffs k| ≤ P.secretBd)
    (hrlk : IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ P.kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, PhaseRel (p ^ (e + r)) (castPoly s_out) (bk j)
      (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (m : Negacyclic (ZMod (p ^ e)) d) (v_in : Negacyclic ℤ d)
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift m) v_in)
    (i : Fin d) (hv : |v_in.coeffs i| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ)) :
    ∃ v_i : Negacyclic ℤ d,
      PhaseRel (p ^ e) (castPoly s_out) (bfvBootstrapCoeffChenHan p e r P rlk bk ct_in i)
        (plainLift (m.coeffs i • (1 : Negacyclic (ZMod (p ^ e)) d))) v_i ∧
      ∀ k, |v_i.coeffs k| ≤
        bfvDigitExtractChenHanNoise d Q p e r P (bfvHomCoeffPhaseNoise d p e r B_bk) :=
  bfvBootstrapCoeffWith_phase_and_noise_le hq hp
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd P s_in s_out rlk e_rlk hs_out hrlk he_rlk bk e_bk hbk he_bk ct_in m v_in hphase i hv
    hmargin

/-- Full-polynomial `PhaseRel` invariant and `ℓ_∞` noise bound for `bfvBootstrapChenHan`. -/
theorem bfvBootstrapChenHan_phase_and_noise_le {d q_in Q p e r B_in B_bk : ℕ} [NeZero Q]
    (hq : 0 < q_in) (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ d)
    (rlk : KeySwitchKey d Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs_out : ∀ k, |s_out.coeffs k| ≤ P.secretBd)
    (hrlk : IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ P.kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, PhaseRel (p ^ (e + r)) (castPoly s_out) (bk j)
      (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (m : Negacyclic (ZMod (p ^ e)) d) (v_in : Negacyclic ℤ d)
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift m) v_in)
    (hv : ∀ k, |v_in.coeffs k| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ)) :
    ∃ v_out : Negacyclic ℤ d,
      PhaseRel (p ^ e) (castPoly s_out) (bfvBootstrapChenHan p e r P rlk bk ct_in)
        (plainLift m) v_out ∧
      ∀ k, |v_out.coeffs k| ≤ bfvBootstrapChenHanNoise d Q p e r B_bk P :=
  bfvBootstrapWith_phase_and_noise_le hq hp
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd P s_in s_out rlk e_rlk hs_out hrlk he_rlk bk e_bk hbk he_bk ct_in m v_in hphase hv
    hmargin

/-- Exact decryption correctness for full-polynomial `bfvBootstrapChenHan` under valid
relinearization and bootstrapping keys, `hmargin`, `p ^ (e + r) ∣ Q`, and
`2 * p ^ e * bfvBootstrapChenHanNoise d Q p e r B_bk P < Q`. -/
theorem bfvBootstrapChenHan_decrypt_eq {d q_in Q p e r B_in B_bk : ℕ}
    (hq : 0 < q_in) (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ d)
    (rlk : KeySwitchKey d Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs_out : ∀ k, |s_out.coeffs k| ≤ P.secretBd)
    (hrlk : IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ P.kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, PhaseRel (p ^ (e + r)) (castPoly s_out) (bk j)
      (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (m : Negacyclic (ZMod (p ^ e)) d) (v_in : Negacyclic ℤ d)
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift m) v_in)
    (hv : ∀ k, |v_in.coeffs k| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvBootstrapChenHanNoise d Q p e r B_bk P < Q) :
    decrypt (p ^ e) (castPoly s_out) (bfvBootstrapChenHan p e r P rlk bk ct_in) = m :=
  bfvBootstrapWith_decrypt_eq hq hp
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hdvd P s_in s_out rlk e_rlk hs_out hrlk he_rlk bk e_bk hbk he_bk ct_in m v_in hphase hv
    hmargin hQ

/-- Library-original noise comparison: for all `d, Q, p, e, r, B_bk, P`, Chen-Han full-polynomial
BFV bootstrapping achieves a worst-case `ℓ_∞` noise bound no larger than the Beigel-Tarui-based
`bfvBootstrapNoise`. -/
theorem bfvBootstrapChenHanNoise_le_beigelTarui {d Q p e r B_bk : ℕ} (P : LeveledParams Q) :
    bfvBootstrapChenHanNoise d Q p e r B_bk P ≤ bfvBootstrapNoise d Q p e r B_bk P :=
  Nat.mul_le_mul_left d
    (bfvDigitExtractChenHanNoise_le_beigelTarui r P (bfvHomCoeffPhaseNoise d p e r B_bk))

/-! ### 2. Concrete Non-Degenerate and Boundary Witnesses -/

-- W1: Non-degenerate Chen–Han key-switching BFV bootstrapping (`d = 2, p = 3, e = 1, r = 2`,
-- `q_in = 31` with `q_in % 3 = 1`, `Q = 27 * 2 ^ 72`, `b = 16, ksLen = 5`, `s_in ≠ s_out`,
-- non-constant `m = 1 + 2 * X`, nonzero masks and errors): Chen–Han satisfies
-- `2 * 3 * bfvBootstrapChenHanNoise < Q` and decrypts exactly while Beigel–Tarui's bound exceeds
-- `Q` (`Q ≤ 2 * 3 * bfvBootstrapNoise`).
private example :
    let Q := 27 * 2 ^ 72
    let P : LeveledParams Q := ⟨16, 5, 1, 1, by norm_num⟩
    let q_in := 31
    let s_in : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let s_out : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let m : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let msk_in : Negacyclic (ZMod q_in) 2 := Negacyclic.ofCoeffs ![3, 5]
    let msk : Negacyclic (ZMod Q) 2 := castPoly (Negacyclic.ofCoeffs ![(3 : ℤ), 5])
    let rlk : KeySwitchKey 2 Q 5 :=
      kskEncrypt 16 (castPoly s_out) (castPoly s_out ^ 2) (fun _ => msk) (fun _ => s_in)
    let bk : Fin 2 → Ciphertext 2 Q := fun j =>
      encrypt 27 (castPoly s_out) msk s_in ((s_in.coeffs j : ZMod 27) • 1)
    let ct_in : Ciphertext 2 q_in := encrypt 3 (castPoly s_in) msk_in s_in m
    s_in ≠ s_out ∧ q_in % 3 = 1 ∧ m.coeffs 0 ≠ m.coeffs 1 ∧
      2 * 3 ^ 1 * bfvBootstrapChenHanNoise 2 Q 3 1 2 1 P < Q ∧
      Q ≤ 2 * 3 ^ 1 * bfvBootstrapNoise 2 Q 3 1 2 1 P ∧
      decrypt 3 (castPoly s_out) (bfvBootstrapChenHan 3 1 2 P rlk bk ct_in) = m := by
  intro Q P q_in s_in s_out m msk_in msk rlk bk ct_in
  have hs_in : ∀ k : Fin 2, |s_in.coeffs k| ≤ (1 : ℕ) := fun k => by fin_cases k <;> decide
  have hs_out : ∀ k : Fin 2, |s_out.coeffs k| ≤ (1 : ℕ) := fun k => by fin_cases k <;> decide
  have hQ_ch : 2 * 3 ^ 1 * bfvBootstrapChenHanNoise 2 Q 3 1 2 1 P < Q := by decide +kernel
  have hQ_bt : Q ≤ 2 * 3 ^ 1 * bfvBootstrapNoise 2 Q 3 1 2 1 P := by decide +kernel
  have hmargin :
      (3 ^ (1 + 2) : ℚ) / q_in * (1 : ℕ) +
        ((3 ^ 2 * (q_in % 3 ^ 1) * (3 ^ 1 - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin 2, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((3 ^ 2 - 1) / 2 : ℕ) := by
    rw [Fin.sum_univ_two]
    dsimp only [q_in, s_in]
    norm_num
  have hrlk : IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk (fun _ => s_in) :=
    isKSK_kskEncrypt 16 (castPoly s_out) (castPoly s_out ^ 2) (fun _ => msk) (fun _ => s_in)
  have hbk : ∀ j : Fin 2, PhaseRel 27 (castPoly s_out) (bk j)
      (plainLift ((s_in.coeffs j : ZMod 27) • (1 : Negacyclic (ZMod 27) 2))) s_in :=
    fun j => phase_encrypt 27 (castPoly s_out) msk s_in _
  exact ⟨by decide, by decide, by decide, hQ_ch, hQ_bt,
    bfvBootstrapChenHan_decrypt_eq (e := 1) (r := 2) (B_in := 1) (B_bk := 1)
      (by decide : 0 < q_in) (by decide : Nat.Prime 3) (by norm_num [Q]) P s_in s_out rlk
      (fun _ => s_in) hs_out hrlk (fun _ => hs_in) bk (fun _ => s_in) hbk (fun _ => hs_in)
      ct_in m s_in (phase_encrypt 3 (castPoly s_in) msk_in s_in m) hs_in hmargin hQ_ch⟩

-- W2: Closed boundary witnesses for `d = 0` (zero noise bound) and `r = 0` (noise dominance and
-- unsatisfiability of `hmargin` when `0 < q_in`).
private example :
    let P : LeveledParams 1 := ⟨1, 1, 1, 1, by decide⟩
    let s_in : Negacyclic ℤ 0 := 0
    bfvBootstrapChenHanNoise 0 1 3 1 2 0 P = 0 ∧
      bfvBootstrapChenHanNoise 0 1 3 1 0 0 P ≤ bfvBootstrapNoise 0 1 3 1 0 0 P ∧
      ¬ ((3 ^ (1 + 0) : ℚ) / 1 * 0 +
          ((3 ^ 0 * (1 % 3 ^ 1) * (3 ^ 1 - 1) : ℕ) : ℚ) / 1 +
          (1 + ∑ l : Fin 0, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((3 ^ 0 - 1) / 2 : ℕ)) := by
  intro P s_in
  exact ⟨by simp [bfvBootstrapChenHanNoise, bfvBootstrapNoiseWith],
    bfvBootstrapChenHanNoise_le_beigelTarui P, by norm_num⟩

end Cslib.Crypto.RLWE.BFV
