/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Bootstrap
public import CslibFrontier.Foundations.Data.Polynomial.ChenHan
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# BGV Digit Extraction and Bootstrapping with Chen-Han Lifting Polynomials

Instantiates the generic BGV digit-extraction and full-polynomial bootstrapping framework in
`CslibFrontier/Crypto/Computational/RLWE/BGV/Bootstrap.lean` with the falling-factorial Newton
lowest-digit-retention polynomials `Cslib.ForMathlib.Polynomial.chenHanLiftPoly` from
`CslibFrontier/Foundations/Data/Polynomial/ChenHan.lean` (realizing the degree bound
`(ℓ - 1) * (p - 1) + 1` of [ChenHan2018], Section 3.2, Lemma 3, and proved degree-minimal in
`ChenHan.lean`):

1. **Digit extraction** (`bgvDigitExtractChenHan`, `bgvDigitExtractChenHan_zero`,
   `bgvDigitExtractChenHanNoise`, `bgvDigitExtractChenHan_phase_and_noise_le`,
   `bgvDigitExtractChenHanNoise_le_beigelTarui`): iterates `r` digit-stripping steps via
   `bgvDigitExtractWith (chenHanLiftPoly p)` at degree `(ℓ - 1) * (p - 1) + 1`, guarding `hq`,
   `hrlk`, and `he_rlk` sharply on `r ≠ 0 →`, together with a library-original noise comparison
   against the [BeigelTarui1994]-based `bgvDigitExtractNoise`.
2. **Full-polynomial bootstrapping** (`bgvBootstrapChenHan`, `bgvBootstrapChenHanNoise`,
   `bgvBootstrapChenHan_phase_and_noise_le`, `bgvBootstrapChenHan_decrypt_eq`,
   `bgvBootstrapChenHanNoise_le_beigelTarui`): instantiates `bgvBootstrapWith` and
   `bgvBootstrapNoiseWith` with `chenHanLiftPoly p` and `(ℓ - 1) * (p - 1) + 1`, proving exact
   decryption under `hmargin`, `Nat.Coprime p Q`, and `2 * bgvBootstrapChenHanNoise ... < Q`, plus
   library-original universal noise dominance over the [BeigelTarui1994]-based `bgvBootstrapNoise`
   ([ChenHan2018] contains no degree lower bound or Beigel-Tarui comparison).

## Scope

Deterministic algebraic and worst-case `ℓ_∞` noise bounds for prime-power plaintext moduli
`p ^ e` with `r` noise-extraction digits and target ciphertext modulus `Q` satisfying
`Nat.Coprime p Q`, reusing `bgvDigitExtractWith` and `bgvBootstrapWith`. Only the existence of
degree `≤ (ℓ - 1) * (p - 1) + 1` lowest-digit-removal polynomials ([ChenHan2018], Section 3.2,
Lemma 3) and their FV/BGV bootstrapping application are from [ChenHan2018]; the explicit
falling-factorial Newton construction, degree minimality in `ChenHan.lean`, and noise comparisons
against `bgvDigitExtractNoise` / `bgvBootstrapNoise` are library-original. As in
`CslibFrontier/Crypto/Computational/RLWE/BGV/Bootstrap.lean`, the modulus-switching margin
`hmargin` is unsatisfiable at `r = 0` when `0 < q₀` (and at `p = 2, r = 1`); packed-slot
`CoeffToSlot` / `SlotToCoeff`, RNS/NTT execution, probabilistic noise tails, and circular-security
reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvDigitExtractChenHan`: `r`-step BGV digit extraction instantiated with
  `Cslib.ForMathlib.Polynomial.chenHanLiftPoly`.
* `Cslib.Crypto.RLWE.BGV.bgvDigitExtractChenHanNoise`: computable worst-case `ℓ_∞` noise bound
  for `bgvDigitExtractChenHan` at degree `(ℓ - 1) * (p - 1) + 1` (proved minimal in `ChenHan.lean`).
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapChenHan`: full-polynomial BGV bootstrapping instantiated with
  `Cslib.ForMathlib.Polynomial.chenHanLiftPoly`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapChenHanNoise`: computable worst-case `ℓ_∞` noise bound for
  `bgvBootstrapChenHan` at degree `(ℓ - 1) * (p - 1) + 1` (proved minimal in `ChenHan.lean`).

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvDigitExtractChenHan_zero`: zero-step identity.
* `Cslib.Crypto.RLWE.BGV.bgvDigitExtractChenHan_phase_and_noise_le`: phase invariant and `ℓ_∞`
  noise bound for `bgvDigitExtractChenHan`.
* `Cslib.Crypto.RLWE.BGV.bgvDigitExtractChenHanNoise_le_beigelTarui`: library-original comparison
  `bgvDigitExtractChenHanNoise ≤ bgvDigitExtractNoise` for all `p ≠ 1` and all `e, r`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapChenHan_phase_and_noise_le`: full-polynomial phase invariant
  and `ℓ_∞` noise bound for `bgvBootstrapChenHan`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapChenHan_decrypt_eq`: exact decryption correctness for
  `bgvBootstrapChenHan`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapChenHanNoise_le_beigelTarui`: library-original comparison
  `bgvBootstrapChenHanNoise ≤ bgvBootstrapNoise` for all `p, e, r`.

## References

Background references only.

* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], EUROCRYPT 2018, LNCS 10820, pp. 315-337, Springer, 2018; Cryptology
  ePrint Archive, Report 2018/067, Section 3.2, Lemma 3: existence of lowest-digit-removal
  polynomials of degree at most `(ℓ - 1) * (p - 1) + 1` and FV/BGV bootstrapping background (no
  degree lower bound or Beigel-Tarui comparison).
* [R. Beigel and J. Tarui, *On ACC*][BeigelTarui1994], Computational Complexity 4(4), pp. 350-366,
  1994: background for `bgvDigitExtractNoise` and `bgvBootstrapNoise` compared in
  `bgvDigitExtractChenHanNoise_le_beigelTarui` and `bgvBootstrapChenHanNoise_le_beigelTarui` (not
  cited in [ChenHan2018]).
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial

/-! ### 1. Chen-Han BGV Digit Extraction -/

/-- `r`-step BGV digit extraction instantiated with the lifting polynomials `chenHanLiftPoly p` of
degree at most `(ℓ - 1) * (p - 1) + 1` at precision `p ^ ℓ`. -/
@[expose] noncomputable def bgvDigitExtractChenHan {d Q : ℕ} (p e b ksLen : ℕ)
    (rlk : KeySwitchKey d Q ksLen) : ℕ → Ciphertext d Q → Ciphertext d Q :=
  bgvDigitExtractWith (chenHanLiftPoly p) p e b ksLen rlk

/-- Zero-step Chen-Han BGV digit extraction is the identity on ciphertexts. -/
@[simp] theorem bgvDigitExtractChenHan_zero {d Q : ℕ} (p e b ksLen : ℕ)
    (rlk : KeySwitchKey d Q ksLen) (ct : Ciphertext d Q) :
    bgvDigitExtractChenHan p e b ksLen rlk 0 ct = ct :=
  bgvDigitExtractWith_zero (chenHanLiftPoly p) p e b ksLen rlk ct

/-- Computable worst-case `ℓ_∞` noise bound for `bgvDigitExtractChenHan` at degree
`(ℓ - 1) * (p - 1) + 1`. -/
@[expose] def bgvDigitExtractChenHanNoise (d p e T_max b ksLen kskBd : ℕ) : ℕ → ℕ → ℕ :=
  bgvDigitExtractNoiseWith (fun ℓ => (ℓ - 1) * (p - 1) + 1) d p e T_max b ksLen kskBd

/-- Phase invariant and `ℓ_∞` noise bound for `bgvDigitExtractChenHan` (guarded sharply on
`r ≠ 0 →` for `hp`, `hcop`, `hq`, `hrlk`, `he_rlk`, and `hdvd`). -/
theorem bgvDigitExtractChenHan_phase_and_noise_le {d Q p e T_max b ksLen kskBd : ℕ}
    (s : Negacyclic (ZMod Q) d) (rlk : KeySwitchKey d Q ksLen)
    (e_rlk : Fin ksLen → Negacyclic ℤ d)
    (r u B : ℕ) (ct : Ciphertext d Q) (v : Negacyclic ℤ d)
    (hp : r ≠ 0 → p.Prime)
    (hcop : r ≠ 0 → Nat.Coprime p Q)
    (hq : r ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (hrlk : r ≠ 0 → IsKSK b s (s ^ 2) rlk fun j => (T_max : ℤ) • e_rlk j)
    (he_rlk : r ≠ 0 → ∀ j k, |(e_rlk j).coeffs k| ≤ kskBd)
    (hdvd : r ≠ 0 → p ^ (e + r) ∣ T_max)
    (hph : ct.phase s = castPoly v)
    (hm : castPoly (q := p ^ (e + r)) v =
      castPoly (q := p ^ (e + r)) ((u : ℤ) • (1 : Negacyclic ℤ d)))
    (hv : ∀ k, |v.coeffs k| ≤ B) :
    ∃ v' : Negacyclic ℤ d,
      (bgvDigitExtractChenHan p e b ksLen rlk r ct).phase s = castPoly v' ∧
      castPoly (q := p ^ e) v' =
        castPoly (q := p ^ e) (((u / p ^ r : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) ∧
      ∀ k, |v'.coeffs k| ≤ bgvDigitExtractChenHanNoise d p e T_max b ksLen kskBd r B := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨v, by simpa only [bgvDigitExtractChenHan_zero] using hph,
      by simpa using hm, by simpa [bgvDigitExtractChenHanNoise, bgvDigitExtractNoiseWith] using hv⟩
  · rw [bgvDigitExtractChenHan]
    exact bgvDigitExtractWith_phase_and_noise_le
      (fun _ _ x => eval_chenHanLiftPoly_modEq (hp hr) x)
      (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
      s rlk e_rlk r u B ct v (fun _ => (hp hr).two_le) hcop hq hrlk he_rlk hdvd hph hm hv

private theorem bgvDigitExtractNoiseWith_zero_base (degBd₁ degBd₂ : ℕ → ℕ)
    (d e T_max b ksLen kskBd : ℕ) :
    ∀ (r B : ℕ), bgvDigitExtractNoiseWith degBd₁ d 0 e T_max b ksLen kskBd r B ≤
      bgvDigitExtractNoiseWith degBd₂ d 0 e T_max b ksLen kskBd r B
  | 0, _ => le_rfl
  | r + 1, _ => by
      simp only [bgvDigitExtractNoiseWith, Nat.div_zero]
      exact bgvDigitExtractNoiseWith_zero_base degBd₁ degBd₂ d e T_max b ksLen kskBd r 0

private theorem chenHan_deg_le_beigelTarui {p ℓ : ℕ} (hp : 2 ≤ p) (hℓ : 1 ≤ ℓ) :
    (ℓ - 1) * (p - 1) + 1 ≤ (2 * ℓ - 1) * (p - 1) := by
  have h1 : (2 * ℓ - 1) * (p - 1) = (ℓ - 1) * (p - 1) + ℓ * (p - 1) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have h2 : 1 ≤ ℓ * (p - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Library-original noise comparison: for all `p ≠ 1` and all `e, r`, Chen-Han BGV digit extraction
has a worst-case `ℓ_∞` noise bound no larger than the Beigel-Tarui-based `bgvDigitExtractNoise`. -/
theorem bgvDigitExtractChenHanNoise_le_beigelTarui {d p e T_max b ksLen kskBd : ℕ}
    (hp : p ≠ 1) (r B : ℕ) :
    bgvDigitExtractChenHanNoise d p e T_max b ksLen kskBd r B ≤
      bgvDigitExtractNoise d p e T_max b ksLen kskBd r B := by
  rw [bgvDigitExtractNoise_eq_with]
  match p with
  | 0 => exact bgvDigitExtractNoiseWith_zero_base _ _ d e T_max b ksLen kskBd r B
  | 1 => exact absurd rfl hp
  | p + 2 =>
    exact bgvDigitExtractNoiseWith_mono
      (fun ℓ hℓ => chenHan_deg_le_beigelTarui (by omega) (by omega)) r le_rfl

/-! ### 2. Chen-Han Full-Polynomial BGV Bootstrapping -/

/-- Full-polynomial BGV bootstrapping instantiated with `chenHanLiftPoly p`. -/
@[expose] noncomputable def bgvBootstrapChenHan {d q_in q₀ Q : ℕ} (p e r b ksLen : ℕ)
    (rlk : KeySwitchKey d Q ksLen) (bk : Fin d → Ciphertext d Q)
    (ct_in : Ciphertext d q_in) : Ciphertext d Q :=
  bgvBootstrapWith (q₀ := q₀) (chenHanLiftPoly p) p e r b ksLen rlk bk ct_in

/-- Computable worst-case `ℓ_∞` noise bound for `bgvBootstrapChenHan` at degree
`(ℓ - 1) * (p - 1) + 1`. -/
@[expose] def bgvBootstrapChenHanNoise (d p e r b ksLen kskBd B_bk q₀ : ℕ) : ℕ :=
  bgvBootstrapNoiseWith (fun ℓ => (ℓ - 1) * (p - 1) + 1) d p e r b ksLen kskBd B_bk q₀

/-- Full-polynomial phase invariant and `ℓ_∞` noise bound for `bgvBootstrapChenHan` (guarded
sharply on `r ≠ 0 →` for `hcop`, `hQ_len`, `hrlk`, and `he_rlk`). -/
theorem bgvBootstrapChenHan_phase_and_noise_le
    {d q_in q₀ Q p e r b ksLen kskBd B_s B_in B_bk : ℕ}
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀) (hp : p.Prime)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : r ≠ 0 → Nat.Coprime p Q)
    (hQ_len : r ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (s_in s_out : Negacyclic ℤ d) (hs_in : ∀ k, |s_in.coeffs k| ≤ B_s)
    (rlk : KeySwitchKey d Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ d)
    (hrlk : r ≠ 0 → IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
      (fun j => (p ^ (e + r) : ℤ) • e_rlk j))
    (he_rlk : r ≠ 0 → ∀ j k, |(e_rlk j).coeffs k| ≤ kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, (bk j).phase (castPoly s_out) =
      castPoly (centerLiftPoly ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d)) + (p ^ (e + r) : ℤ) • e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (v_in : Negacyclic ℤ d) (m : Negacyclic (ZMod (p ^ e)) d)
    (hph : ct_in.phase (castPoly (q := q_in) s_in) = castPoly (q := q_in) v_in)
    (hm : castPoly (q := p ^ e) v_in = m) (hv_in : ∀ k, |v_in.coeffs k| ≤ B_in)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + ∑ l : Fin d, |s_in.coeffs l|) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ)) :
    ∃ v_out : Negacyclic ℤ d,
      (bgvBootstrapChenHan (q₀ := q₀) p e r b ksLen rlk bk ct_in).phase (castPoly s_out) =
        castPoly v_out ∧
      castPoly (q := p ^ e) v_out = m ∧
      ∀ k, |v_out.coeffs k| ≤ bgvBootstrapChenHanNoise d p e r b ksLen kskBd B_bk q₀ := by
  rw [bgvBootstrapChenHan]
  exact bgvBootstrapWith_phase_and_noise_le hq_in hq₀ hp.two_le
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hmod hcop hQ_len s_in s_out hs_in rlk e_rlk hrlk he_rlk bk e_bk hbk he_bk
    ct_in v_in m hph hm hv_in hmargin

/-- Exact decryption correctness for full-polynomial `bgvBootstrapChenHan` under valid
`p ^ (e + r)`-scaled relinearization and bootstrapping keys (when `r ≠ 0`),
`q₀ ≡ q_in [MOD p ^ e]`, `Nat.Coprime p Q`, `hmargin`, and
`2 * bgvBootstrapChenHanNoise ... < Q`. -/
theorem bgvBootstrapChenHan_decrypt_eq {d q_in q₀ Q p e r b ksLen kskBd B_s B_in B_bk : ℕ}
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀) (hp : p.Prime)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : r ≠ 0 → Nat.Coprime p Q)
    (hQ_len : r ≠ 0 → Q ≤ 2 ^ (ksLen * b))
    (s_in s_out : Negacyclic ℤ d) (hs_in : ∀ k, |s_in.coeffs k| ≤ B_s)
    (rlk : KeySwitchKey d Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ d)
    (hrlk : r ≠ 0 → IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
      (fun j => (p ^ (e + r) : ℤ) • e_rlk j))
    (he_rlk : r ≠ 0 → ∀ j k, |(e_rlk j).coeffs k| ≤ kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, (bk j).phase (castPoly s_out) =
      castPoly (centerLiftPoly ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d)) + (p ^ (e + r) : ℤ) • e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (v_in : Negacyclic ℤ d) (m : Negacyclic (ZMod (p ^ e)) d)
    (hph : ct_in.phase (castPoly (q := q_in) s_in) = castPoly (q := q_in) v_in)
    (hm : castPoly (q := p ^ e) v_in = m) (hv_in : ∀ k, |v_in.coeffs k| ≤ B_in)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + ∑ l : Fin d, |s_in.coeffs l|) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvBootstrapChenHanNoise d p e r b ksLen kskBd B_bk q₀ < Q) :
    decrypt (p ^ e) (castPoly s_out)
      (bgvBootstrapChenHan (q₀ := q₀) p e r b ksLen rlk bk ct_in) = m := by
  rw [bgvBootstrapChenHan]
  exact bgvBootstrapWith_decrypt_eq hq_in hq₀ hp.two_le
    (fun _ _ x => eval_chenHanLiftPoly_modEq hp x)
    (fun ℓ _ => natDegree_chenHanLiftPoly_le p ℓ)
    hmod hcop hQ_len s_in s_out hs_in rlk e_rlk hrlk he_rlk bk e_bk hbk he_bk
    ct_in v_in m hph hm hv_in hmargin hQ

/-- Library-original noise comparison: for all `p, e, r`, Chen-Han full-polynomial BGV
bootstrapping achieves a worst-case `ℓ_∞` noise bound no larger than the Beigel-Tarui-based
`bgvBootstrapNoise` (`p = 0` divides by `0`, `p = 1` zeroes the `ZMod 1` factor, and `2 ≤ p` follows
from `chenHan_deg_le_beigelTarui`). -/
theorem bgvBootstrapChenHanNoise_le_beigelTarui {d p e r b ksLen kskBd B_bk q₀ : ℕ} :
    bgvBootstrapChenHanNoise d p e r b ksLen kskBd B_bk q₀ ≤
      bgvBootstrapNoise d p e r b ksLen kskBd B_bk q₀ := by
  rw [bgvBootstrapNoise_eq_with]
  match p with
  | 0 =>
    exact Nat.mul_le_mul_left d (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (bgvDigitExtractNoiseWith_zero_base _ _ d e _ b ksLen kskBd r _)) _)
  | 1 =>
    have h0 : ((q₀ : ZMod (1 ^ e)).valMinAbs) = 0 := by
      have : Subsingleton (ZMod (1 ^ e)) := by
        rw [one_pow]
        infer_instance
      rw [Subsingleton.elim (q₀ : ZMod (1 ^ e)) 0, ZMod.valMinAbs_zero]
    simp only [bgvBootstrapChenHanNoise, bgvBootstrapNoiseWith, h0,
      Int.natAbs_zero, zero_mul, add_zero, le_refl]
  | p + 2 =>
    exact bgvBootstrapNoiseWith_mono
      (fun ℓ hℓ => chenHan_deg_le_beigelTarui (by omega) (by omega))

/-! ### 3. Concrete Non-Degenerate and Boundary Witnesses -/

private theorem witCH_hQ_ok : 2 * bgvBootstrapChenHanNoise 2 2 2 3 32 67 1 1 33 < 2 ^ 2144 - 1 := by
  let B1 := (1552 + bgvHornerNoise 2 32 32 32 67 1 1552 6) / 2
  let B2 := (B1 + bgvHornerNoise 2 16 32 32 67 1 B1 5) / 2
  let B3 := (B2 + bgvHornerNoise 2 8 32 32 67 1 B2 4) / 2
  have h1 : B1 < 2 ^ 102 := by
    dsimp only [B1]
    norm_num [bgvHornerNoise]
  have hKT {T : ℕ} (hT : T / 2 ≤ 16) : 32 * 67 * 2 * (2 ^ 32 - 1) * 1 + T / 2 ≤ 2 ^ 45 :=
    (Nat.add_le_add (by simp : 32 * 67 * 2 * (2 ^ 32 - 1) * 1 ≤ 32 * 67 * 2 * 2 ^ 32) hT).trans
      (by norm_num)
  have h2 : B2 < 2 ^ 519 := bgvHornerNoise_div_two_lt_pow (d := 2) (T := 16) (T_max := 32)
    (b := 32) (ksLen := 67) (kskBd := 1) (m := 102) (a := 107) (n := 5) (k := 519) (kT := 3)
    (kd := 1) (kKT := 45) (by decide) (by decide) (hKT (by decide)) (by decide) h1 (by decide)
    (by decide)
  have h3 : B3 < 2 ^ 2083 := bgvHornerNoise_div_two_lt_pow (d := 2) (T := 8) (T_max := 32)
    (b := 32) (ksLen := 67) (kskBd := 1) (m := 519) (a := 523) (n := 4) (k := 2083) (kT := 2)
    (kd := 1) (kKT := 45) (by decide) (by decide) (hKT (by decide)) (by decide) h2 (by decide)
    (by decide)
  have h194 : 194 ≤ 2 ^ 2083 :=
    (by decide : 194 ≤ 2 ^ 8).trans (pow_le_pow_right₀ (by decide) (by decide : 8 ≤ 2083))
  have heq : bgvBootstrapChenHanNoise 2 2 2 3 32 67 1 1 33 = 2 * (194 + B3) := by
    dsimp only [bgvBootstrapChenHanNoise, bgvBootstrapNoiseWith, bgvDigitExtractNoiseWith,
      B3, B2, B1]
    norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow]
    rw [show bgvHomLinearPhaseNoise 2 32 32 1 = 1552 by norm_num [bgvHomLinearPhaseNoise],
      show bgvHomLinearPhaseNoise 2 4 32 1 = 194 by norm_num [bgvHomLinearPhaseNoise],
      show (33 : ZMod 4).valMinAbs.natAbs = 1 by decide, one_mul]
  have hfin : 2 * bgvBootstrapChenHanNoise 2 2 2 3 32 67 1 1 33 ≤ 2 ^ 2086 := by
    rw [heq]
    calc 2 * (2 * (194 + B3)) ≤ 2 * (2 * (2 ^ 2083 + 2 ^ 2083)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 (Nat.add_le_add h194 h3.le))
      _ = 2 ^ 2086 := by
          rw [← two_mul, ← mul_assoc, ← mul_assoc, show 2 * 2 * 2 = 2 ^ 3 by decide, ← pow_add]
  have hgap : 2 ^ 2086 + 2 ^ 2086 ≤ 2 ^ 2144 := by
    calc 2 ^ 2086 + 2 ^ 2086 = 2 ^ (2086 + 1) := by rw [← two_mul, ← pow_succ']
      _ ≤ 2 ^ 2144 := pow_le_pow_right₀ (by decide) (by decide)
  have hgt1 : 1 < 2 ^ 2086 :=
    (by decide : 1 < 2 ^ 1).trans_le (pow_le_pow_right₀ (by decide) (by decide : 1 ≤ 2086))
  omega

private theorem witCH_noise_lt :
    bgvBootstrapChenHanNoise 2 2 2 3 32 67 1 1 33 < bgvBootstrapNoise 2 2 2 3 32 67 1 1 33 := by
  rw [bgvBootstrapNoise_eq_with]
  dsimp only [bgvBootstrapChenHanNoise, bgvBootstrapNoiseWith, bgvDigitExtractNoiseWith]
  norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reducePow]
  have hB0 : bgvHomLinearPhaseNoise 2 32 32 1 = 1552 := by norm_num [bgvHomLinearPhaseNoise]
  have hq0 : (33 : ZMod 4).valMinAbs.natAbs = 1 := by decide
  rw [hB0, hq0, one_mul, one_mul]
  have hstep1 : (1552 + bgvHornerNoise 2 32 32 32 67 1 1552 6) / 2 <
      (1552 + bgvHornerNoise 2 32 32 32 67 1 1552 10) / 2 := by
    have h6 : bgvHornerNoise 2 32 32 32 67 1 1552 6 + 2 ≤
        bgvHornerNoise 2 32 32 32 67 1 1552 10 := by norm_num [bgvHornerNoise]
    omega
  have hstep_lt {T B₁ B₂ n₁ n₂ : ℕ} (hT : 2 ≤ T) (hB : B₁ < B₂) (hn : n₁ ≤ n₂) (h1 : 1 ≤ n₁) :
      (B₁ + bgvHornerNoise 2 T 32 32 67 1 B₁ n₁) / 2 <
        (B₂ + bgvHornerNoise 2 T 32 32 67 1 B₂ n₂) / 2 := by
    have hlt := (bgvHornerNoise_lt_of_lt (d := 2) (T_max := 32) (b := 32) (ksLen := 67)
      (kskBd := 1) (by decide) hT hB h1).trans_le (bgvHornerNoise_mono hn)
    omega
  have hstep2 := hstep_lt (T := 16) (n₁ := 5) (n₂ := 8) (by decide) hstep1 (by decide) (by decide)
  have hstep3 := hstep_lt (T := 8) (n₁ := 4) (n₂ := 6) (by decide) hstep2 (by decide) (by decide)
  omega

-- W1: Non-degenerate Chen–Han BGV bootstrapping (`d = 2, p = 2, e = 2, r = 3, q_in = 257, q₀ = 33`,
-- `q₀ ≡ q_in [MOD 4]`, odd `Q = 2 ^ 2144 - 1`, `b = 32, ksLen = 67`): strictly lower degree
-- (`5 < 9` at `ℓ = 5`), strictly smaller noise bound than Beigel–Tarui, and exact decryption of
-- non-constant `m = 1 + 2 * X` under ternary secret `s = 1 - X` and nonzero noise `e_in = s`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let m : Negacyclic (ZMod 4) 2 := Negacyclic.ofCoeffs ![1, 2]
    let msk_in : Negacyclic (ZMod 257) 2 := Negacyclic.ofCoeffs ![3, 5]
    let ct_in : Ciphertext 2 257 := encrypt 4 (castPoly s) msk_in s m
    let P (Q : ℕ) : Prop :=
      let msk : Negacyclic (ZMod Q) 2 := castPoly (Negacyclic.ofCoeffs ![(3 : ℤ), 5])
      let rlk : KeySwitchKey 2 Q 67 :=
        kskEncrypt 32 (castPoly s) (castPoly s ^ 2) (fun _ => msk) (fun _ => (32 : ℤ) • s)
      let bk : Fin 2 → Ciphertext 2 Q := fun j =>
        encrypt 32 (castPoly s) msk s ((s.coeffs j : ZMod 32) • 1)
      (chenHanLiftPoly 2 5).natDegree = 5 ∧
        (chenHanLiftPoly 2 5).natDegree < (2 * 5 - 1) * (2 - 1) ∧
        bgvBootstrapChenHanNoise 2 2 2 3 32 67 1 1 33 <
          bgvBootstrapNoise 2 2 2 3 32 67 1 1 33 ∧
        decrypt 4 (castPoly s) (bgvBootstrapChenHan (q₀ := 33) 2 2 3 32 67 rlk bk ct_in) = m
    P (2 ^ 2144 - 1) := by
  intro s m msk_in ct_in P
  suffices h : ∀ Q : ℕ, 2 * bgvBootstrapChenHanNoise 2 2 2 3 32 67 1 1 33 < Q →
      Nat.Coprime 2 Q → Q ≤ 2 ^ (67 * 32) → P Q from
    h (2 ^ 2144 - 1) witCH_hQ_ok
      (Nat.coprime_two_left.mpr ⟨2 ^ 2143 - 1, by
        have : 0 < 2 ^ 2143 := pow_pos (by decide) 2143
        rw [show (2144 : ℕ) = 2143 + 1 from rfl, pow_succ']
        omega⟩)
      (by
        rw [show 67 * 32 = 2144 from rfl]
        exact Nat.sub_le _ _)
  intro Q hQ_ok hcop hQ_len
  have hs : ∀ k : Fin 2, |s.coeffs k| ≤ (1 : ℕ) := fun k => by fin_cases k <;> decide
  have hmargin :
      2 * (2 ^ 3 : ℤ) * ((2 * (33 : ℤ) * (6 : ℕ) +
        (257 : ℤ) * (2 ^ 2 : ℤ) * (1 + (2 : ℤ) * (1 : ℕ))) / (2 * (257 : ℤ))) +
        (33 : ℤ) * (1 + ∑ l : Fin 2, |s.coeffs l|) ≤
        2 * (33 : ℤ) * ((2 ^ 3 - 1) / 2 : ℕ) := by
    rw [Fin.sum_univ_two]
    norm_num [s]
  have hv_in : ∀ k : Fin 2, |(centerLiftPoly m + (4 : ℤ) • s).coeffs k| ≤ (6 : ℕ) :=
    fun k => by fin_cases k <;> decide
  refine ⟨natDegree_chenHanLiftPoly_eq Nat.prime_two (by decide),
    natDegree_chenHanLiftPoly_lt_beigelTarui Nat.prime_two (by decide), witCH_noise_lt,
    bgvBootstrapChenHan_decrypt_eq (q_in := 257) (q₀ := 33) (Q := Q) (p := 2) (e := 2) (r := 3)
      (b := 32) (ksLen := 67) (kskBd := 1) (B_s := 1) (B_in := 6) (B_bk := 1)
      (by decide) (by decide) Nat.prime_two (by decide) (fun _ => hcop) (fun _ => hQ_len)
      s s hs _ (fun _ => s)
      (fun _ => isKSK_kskEncrypt 32 (castPoly s) (castPoly s ^ 2) _ _) (fun _ _ => hs)
      _ (fun _ => s) (fun j => phase_encrypt 32 (castPoly s) _ s _) (fun _ => hs) ct_in
      (centerLiftPoly m + (4 : ℤ) • s) m (phase_encrypt 4 (castPoly s) msk_in s m)
      (by
        rw [map_add, castPoly_centerLiftPoly]
        ext k
        fin_cases k <;> decide)
      hv_in hmargin hQ_ok⟩

-- W2: Boundary witness at `r = 0`: `bgvDigitExtractChenHan` is the identity and
-- `bgvDigitExtractChenHan_phase_and_noise_le` holds for arbitrary `p`/`T_max`/`rlk`/`e_rlk`/
-- `kskBd`/`b`/`ksLen` (without `p.Prime` or `Nat.Coprime p Q`); `hmargin` is unsatisfiable at
-- `r = 0` when `0 < q₀`.
private example {d q_in q₀ Q p e T_max b ksLen kskBd B_s B_in u B : ℕ}
    (hq₀ : 0 < q₀)
    (s : Negacyclic (ZMod Q) d) (s_in : Negacyclic ℤ d)
    (rlk : KeySwitchKey d Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ d)
    (ct : Ciphertext d Q) (v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly v)
    (hm : castPoly (q := p ^ e) v = castPoly (q := p ^ e) ((u : ℤ) • (1 : Negacyclic ℤ d)))
    (hv : ∀ k, |v.coeffs k| ≤ B) :
    bgvDigitExtractChenHan p e b ksLen rlk 0 ct = ct ∧
      (∃ v' : Negacyclic ℤ d,
        (bgvDigitExtractChenHan p e b ksLen rlk 0 ct).phase s = castPoly v' ∧
        castPoly (q := p ^ e) v' = castPoly (q := p ^ e) ((u : ℤ) • (1 : Negacyclic ℤ d)) ∧
        ∀ k, |v'.coeffs k| ≤ bgvDigitExtractChenHanNoise d p e T_max b ksLen kskBd 0 B) ∧
      ¬ (2 * (p ^ 0 : ℤ) * ((2 * (q₀ : ℤ) * B_in +
          (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
          (q₀ : ℤ) * (1 + ∑ l : Fin d, |s_in.coeffs l|) ≤
          2 * (q₀ : ℤ) * ((p ^ 0 - 1) / 2 : ℕ)) := by
  refine ⟨bgvDigitExtractChenHan_zero p e b ksLen rlk ct, ?_, ?_⟩
  · simpa only [add_zero, pow_zero, Nat.div_one] using
      bgvDigitExtractChenHan_phase_and_noise_le (T_max := T_max) s rlk e_rlk 0 u B ct v
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        hph (by rwa [add_zero]) hv
  · intro h
    have hnn : 0 ≤ (2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ)) :=
      Int.ediv_nonneg (by positivity) (by positivity)
    have hsum : 0 ≤ ∑ l : Fin d, |s_in.coeffs l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [pow_zero, Nat.sub_self, Nat.zero_div, Nat.cast_zero, mul_zero] at h
    linarith [mul_nonneg (Int.natCast_nonneg q₀) hsum]

end Cslib.Crypto.RLWE.BGV
