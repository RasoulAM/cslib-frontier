/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.CenterLift
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FHEWBlindRotate
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID.Fintype
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Analysis for AP/FHEW Blind Rotation and PBS

Companion to `CslibFrontier/Crypto/Computational/RLWE/TFHE/FHEWBlindRotate.lean`, defining
randomized AP/FHEW bootstrapping-key generation, blind-rotation and PBS failure games,
active-digit tail union bounds, independent sub-Gaussian specializations, and exact `= 1`
half-modulus shift failure over arbitrary ring dimensions `d`, arbitrary moduli `q`, and arbitrary
integer/modular LWE secrets (background: [DucasMicciancio2015], [MicciancioPolyakov2021],
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [Hoeffding1963],
[Vershynin2018]).

1. **Key law and failure games** (`apBootKeyLaw`, `apBlindRotateFailureGame`, `apPBSFailureGame`):
   samples `APBootKey` entries independently across `(i, j, u) : Fin n × Fin r × Fin (B_r - 1)`
   via `PMF.piFin` and `rgswEncrypt`, defines the `centerLiftPoly` blind-rotation error-budget
   failure game (for fixed `(a, b, tv)` and arbitrary modular secret `s_in`), and defines the
   end-to-end `apPBS` decoding-failure game (with uniform LWE mask `a_in` and `lweKskLaw`).
2. **Active-digit tail union bounds and sub-Gaussian specializations**
   (`succProbability_apBlindRotateFailureGame_le`,
   `succProbability_apBlindRotateFailureGame_le_of_subgaussian`,
   `succProbability_apPBSFailureGame_le`,
   `succProbability_apPBSFailureGame_le_of_subgaussian`): because `apBlindRotateAcc` reads only
   the single entry `u = Radix.digit B_r (a i).val j.val` at active positions (`0 < u ∧ u < B_r`),
   `apBlindRotateFailureGame` charges strictly `apActiveDigits B_r r a` entries (independent of
   `B_r - 1` and strictly smaller than `n * r` whenever any digit is zero), while
   `apPBSFailureGame` bounds `apActiveDigits ≤ n * r` (still independent of `B_r - 1`) and drops
   secret-weight, bootstrapping-key, and key-switching-key tails when `n = 0`.
3. **Exact `= 1` shift failure** (`succProbability_apPBSFailureGame_shift_eq_one`): shifting any
   `B_in`-supported input error law by `⌊q / 2⌋` forces decoding failure with probability `1`
   whenever `outMsg ≠ -outMsg` and the noise budget holds.

## Scope

* All upper bounds feed the deterministic worst-case guarantees of `phase_apBlindRotate` and
  `apPBS_decode_correct` through `PMF.toOuterMeasure_piFin_exists_le`,
  `toOuterMeasure_lweKskLaw_bind_le`, `exists_abs_scaled_div_sub_le`,
  `exists_halfModulus_scaled_le`, and `modulusSwitch_neg_scaled_add_eq`.
* **Active-digit entrywise peeling:** active-entry congruence proves the blind-rotation output
  depends only on active entries `bk.keys i j ⟨u - 1, _⟩`, so inactive bootstrapping-key entries
  contribute `0` tail mass in `apBlindRotateFailureGame`. In `apPBSFailureGame` (where `a_in` is
  uniform over `Fin n → ZMod q`), conditioning on `a_in` and applying `apActiveDigits_le` bounds
  the key-tail multiplicity by `n * r` (independent of `B_r - 1`). No adaptive variance-based
  blind-rotation bound is proved here.
* **Boundary behavior:** neither `apBlindRotateFailureGame` nor `apPBSFailureGame` short-circuits
  to `PMF.pure false` on non-zero-error regimes (`n = 0`, `r = 0`, `B_r ≤ 1`, or `p = 1`).
  `apBlindRotateFailureGame` carries no `[NeZero d]` and no secret-key tail `δ_s`, guarding
  `hq_g`, `hB_out`, `hbk`, and `hsub_bk` on `d ≠ 0 →` and active digits (with `hq_g` and `hB_out`
  additionally guarded on `apActiveDigits B_r r a ≠ 0 →`).
  `apPBSFailureGame` inherits `[NeZero d] [NeZero q]` from `apPBS`; its upper bounds guard all
  premises on `p ≠ 1 →` and guard `hq_g`, `hq_ks`, `hs`, `hbk`, `hksk`, `hsub_bk`, `hsub_ks`,
  `hbk_supp`, and `hksk_supp` on `n ≠ 0 →` (under `[NeZero d]`, `hpow` forces `r ≠ 0 ∧ 1 < B_r`
  whenever `n ≠ 0`).
* **Total-division convention:** sub-Gaussian theorems impose no positivity premise on `σ_bk` or
  `σ_ks : ℝ≥0`; at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, yielding the trivial
  per-coordinate bound `2 * exp 0 = 2`.
* All `Game` and key-law definitions are `noncomputable`. Computational hardness assumptions,
  circular security, and runtime certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.apBootKeyLaw`: independent `PMF.piFin` sampling law for `APBootKey`.
* `Cslib.Crypto.RLWE.TFHE.apBlindRotateFailureGame`: `centerLiftPoly` error-budget failure game
  for `apBlindRotate`.
* `Cslib.Crypto.RLWE.TFHE.apPBSFailureGame`: end-to-end decoding-failure game for `apPBS`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_apBlindRotateFailureGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_apBlindRotateFailureGame_le_of_subgaussian`:
  active-digit tail union bound and independent sub-Gaussian specialization for
  `apBlindRotateFailureGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_apPBSFailureGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_apPBSFailureGame_le_of_subgaussian`:
  tail union bound and independent sub-Gaussian specialization for `apPBSFailureGame`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_apPBSFailureGame_shift_eq_one`: exact `= 1` failure
  under a `⌊q / 2⌋` input error shift when `outMsg ≠ -outMsg`.

## References

Background references only.

* [L. Ducas and D. Micciancio, *FHEW: Bootstrapping Homomorphic Encryption in Less Than a
  Second*][DucasMicciancio2015], EUROCRYPT 2015, Part I, LNCS 9056, pp. 617–640.
* [D. Micciancio and Y. Polyakov, *Bootstrapping in FHEW-like
  Cryptosystems*][MicciancioPolyakov2021], WAHC 2021, pp. 17–28.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Negacyclic
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. AP/FHEW Bootstrapping-Key Law and Failure Games -/

/-- Independent `PMF.piFin` sampling distribution for `APBootKey` under RLWE secret `S` and
arbitrary modular secret `s_in : Fin n → ZMod (2 * d)`: each `(i, j, u)` draws uniform masks
`(a₀, a₁)` and an error pair from `bkErrLaw i j u`, encrypting
`X^{((u + 1) * B_r ^ j * (s_in i).val) % (2 * d)}` via `rgswEncrypt`. -/
@[expose] noncomputable def apBootKeyLaw {n d q ℓ B_r r : ℕ} [NeZero q] (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod (2 * d))
    (bkErrLaw : Fin n → Fin r → Fin (B_r - 1) →
      PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d))) :
    PMF (APBootKey n d q ℓ B_r r) :=
  (Probability.PMF.piFin fun i =>
    Probability.PMF.piFin fun j =>
      Probability.PMF.piFin fun u => do
        let a₀ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
        let a₁ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
        let err ← bkErrLaw i j u
        pure (rgswEncrypt b_g S
          (negacyclicMonomial (((u.val + 1) * B_r ^ j.val * (s_in i).val) % (2 * d)))
          a₀ a₁ err.1 err.2)).map APBootKey.mk

/-- Probabilistic error-budget failure game for `apBlindRotate`: samples `s_in ← sInLaw`,
`S ← sRLWELaw`, and `bk ← apBootKeyLaw`, runs `apBlindRotate` on fixed `(a, b, tv)`, and checks
whether any coefficient of the `centerLiftPoly`-lifted phase error exceeds `B_out`. -/
@[expose] noncomputable def apBlindRotateFailureGame {n d q ℓ B_r r : ℕ} [NeZero q]
    (b_g B_out : ℕ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d)
    (sInLaw : PMF (Fin n → ZMod (2 * d))) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : Fin n → Fin r → Fin (B_r - 1) →
      PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d))) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let bk ← apBootKeyLaw b_g S s_in bkErrLaw
  let diff := (apBlindRotate b_g bk a b tv).phase S -
    negacyclicMonomial (2 * d - (b - a ⬝ᵥ s_in).val) * tv
  pure (decide (∃ idx : Fin d, (B_out : ℤ) < |(centerLiftPoly diff).coeffs idx|))

/-- Probabilistic decoding-failure game for arbitrary-secret `apPBS`: samples integer secret
`s_in ← sInLaw`, RLWE secret `S ← sRLWELaw`, uniform mask `a_in`, input error `e_in ← inErrLaw`,
bootstrapping key `bk ← apBootKeyLaw`, and key-switching key `ksk ← lweKskLaw`; encrypts
`m.val * (q / (2 * d)) + e_in`, runs `apPBS`, and checks whether `ZMod.modulusSwitch p` differs
from `outMsg`. -/
@[expose] noncomputable def apPBSFailureGame {n d q ℓ_br ℓ_ks B_r r p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : Fin n → Fin r → Fin (B_r - 1) →
      PMF ((Fin ℓ_br → Negacyclic ℤ d) × (Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let bk ← apBootKeyLaw b_g S (fun i => (s_in i : ZMod (2 * d))) bkErrLaw
  let ksk ← lweKskLaw b_ks (fun i => (s_in i : ZMod q)) S.coeffs kskErrLaw
  let ct_in := lweEncrypt (fun i => (s_in i : ZMod q)) a_in
    (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
  let ct_out := apPBS b_g b_ks bk ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (fun i => (s_in i : ZMod q))) ≠ outMsg))

/-! ### 2. Active-Digit Peeling Helpers -/

private theorem foldl_congr_step {α : Type*} {m : ℕ} (f g : α → Fin m → α) (init : α)
    (h : ∀ x j, f x j = g x j) : Fin.foldl m f init = Fin.foldl m g init := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, h]
    exact congrArg (g · (Fin.last k)) (ih _ _ fun x j => h x j.castSucc)

private theorem apBlindRotateAcc_congr_active {n d q ℓ B_r r : ℕ} (b_g : ℕ)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (acc₀ : Ciphertext d q)
    (bk₁ bk₂ : APBootKey n d q ℓ B_r r)
    (h : ∀ (i : Fin n) (j : Fin r)
        (hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r),
      bk₁.keys i j ⟨Radix.digit B_r (a i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩ =
      bk₂.keys i j ⟨Radix.digit B_r (a i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩) :
    apBlindRotateAcc b_g bk₁ a b acc₀ = apBlindRotateAcc b_g bk₂ a b acc₀ := by
  unfold apBlindRotateAcc
  refine foldl_congr_step _ _ _ fun acc i => foldl_congr_step _ _ _ fun acc' j => ?_
  by_cases hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r
  · simp only [hu, h i j hu]
  · simp only [hu, ↓reduceDIte]

private theorem apActiveDigits_eq_zero_of_trivial {n d B_r r : ℕ} (a : Fin n → ZMod (2 * d))
    (h : n = 0 ∨ r = 0 ∨ B_r ≤ 1) : apActiveDigits B_r r a = 0 := by
  rcases h with rfl | rfl | hB
  · simp [apActiveDigits]
  · simp [apActiveDigits]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    dsimp only
    rw [ite_eq_right (by omega)]

private theorem apActive_params_of_ne_zero {n d B_r r : ℕ} {a : Fin n → ZMod (2 * d)}
    (hne : apActiveDigits B_r r a ≠ 0) : n ≠ 0 ∧ r ≠ 0 ∧ 1 < B_r :=
  ⟨fun h => hne (apActiveDigits_eq_zero_of_trivial _ (Or.inl h)),
    fun h => hne (apActiveDigits_eq_zero_of_trivial _ (Or.inr (Or.inl h))),
    by_contra fun h => hne (apActiveDigits_eq_zero_of_trivial _ (Or.inr (Or.inr (by omega))))⟩

private theorem apPBSNoiseBound_active_le {n d B_r r : ℕ} (a : Fin n → ZMod (2 * d))
    (b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks : ℕ) :
    apPBSNoiseBound (apActiveDigits B_r r a) d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks ≤
      apPBSNoiseBound (n * r) d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks := by
  have hle := apActiveDigits_le B_r r a
  unfold apPBSNoiseBound pbsNoiseBound
  split_ifs <;> try omega
  gcongr

private theorem exists_isAPBootKey_of_active {n d q ℓ B_r r : ℕ}
    (b_g B_rgsw : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod (2 * d))
    (a : Fin n → ZMod (2 * d))
    (keys : Fin n → Fin r → Fin (B_r - 1) → RGSWCiphertext d q ℓ)
    (hall : ∀ i j (hu : 0 < Radix.digit B_r (a i).val j.val ∧
        Radix.digit B_r (a i).val j.val < B_r),
      let u : Fin (B_r - 1) :=
        ⟨Radix.digit B_r (a i).val j.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩
      ∃ e₀ e₁ : Fin ℓ → Negacyclic ℤ d,
        IsRGSW b_g S (negacyclicMonomial (((u.val + 1) * B_r ^ j.val * (s_in i).val) % (2 * d)))
          (keys i j u) e₀ e₁ ∧
        (∀ k idx, |(e₀ k).coeffs idx| ≤ B_rgsw) ∧ (∀ k idx, |(e₁ k).coeffs idx| ≤ B_rgsw)) :
    ∃ (bk' : APBootKey n d q ℓ B_r r)
      (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ → Negacyclic ℤ d),
      (∀ i j (hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r),
        keys i j ⟨Radix.digit B_r (a i).val j.val - 1, by omega⟩ =
          bk'.keys i j ⟨Radix.digit B_r (a i).val j.val - 1, by omega⟩) ∧
      IsAPBootKey b_g S s_in bk' e₀ e₁ ∧
      (∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw) ∧
      (∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw) := by
  let dummy (i : Fin n) (j : Fin r) (u : Fin (B_r - 1)) : RGSWCiphertext d q ℓ :=
    rgswEncrypt b_g S
      (negacyclicMonomial (((u.val + 1) * B_r ^ j.val * (s_in i).val) % (2 * d))) 0 0 0 0
  let bk' : APBootKey n d q ℓ B_r r := ⟨fun i j u =>
    if hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r then
      if u.val = Radix.digit B_r (a i).val j.val - 1 then keys i j u else dummy i j u
    else dummy i j u⟩
  have hvalid (i : Fin n) (j : Fin r) (u : Fin (B_r - 1)) :
      ∃ e₀ e₁ : Fin ℓ → Negacyclic ℤ d,
        IsRGSW b_g S (negacyclicMonomial (((u.val + 1) * B_r ^ j.val * (s_in i).val) % (2 * d)))
          (bk'.keys i j u) e₀ e₁ ∧
        (∀ k idx, |(e₀ k).coeffs idx| ≤ B_rgsw) ∧ (∀ k idx, |(e₁ k).coeffs idx| ≤ B_rgsw) := by
    by_cases hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r
    · by_cases heq : u.val = Radix.digit B_r (a i).val j.val - 1
      · have hu_eq : u = ⟨Radix.digit B_r (a i).val j.val - 1, by omega⟩ := Fin.ext heq
        dsimp only [bk']
        rw [dite_eq_left hu, ite_eq_left heq, hu_eq]
        exact hall i j hu
      · exact ⟨0, 0, by
          dsimp only [bk']
          rw [dite_eq_left hu, ite_eq_right heq]
          exact isRGSW_rgswEncrypt b_g S _ 0 0 0 0, fun _ _ => by simp, fun _ _ => by simp⟩
    · exact ⟨0, 0, by
        dsimp only [bk']
        rw [dite_eq_right hu]
        exact isRGSW_rgswEncrypt b_g S _ 0 0 0 0, fun _ _ => by simp, fun _ _ => by simp⟩
  choose e₀ e₁ hrgsw he₀ he₁ using hvalid
  exact ⟨bk', e₀, e₁, fun i j hu => by simp [bk', hu], hrgsw, he₀, he₁⟩

private theorem toOuterMeasure_rgswEncrypt_bad_le {d q ℓ : ℕ} [NeZero q]
    (b_g B_rgsw : ℕ) (S : Negacyclic (ZMod q) d) (msg : Negacyclic (ZMod q) d)
    (errLaw : PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d))) (δ : ℝ≥0)
    (hbk : errLaw.toOuterMeasure
      {err | ¬ ∀ c idx, |(err.1 c).coeffs idx| ≤ B_rgsw ∧ |(err.2 c).coeffs idx| ≤ B_rgsw} ≤
        (δ : ℝ≥0∞)) :
    (do
      let a₀ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
      let a₁ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
      let err ← errLaw
      pure (rgswEncrypt b_g S msg a₀ a₁ err.1 err.2)).toOuterMeasure
      {c | ¬ ∃ e₀ e₁ : Fin ℓ → Negacyclic ℤ d,
        IsRGSW b_g S msg c e₀ e₁ ∧
        (∀ k idx, |(e₀ k).coeffs idx| ≤ B_rgsw) ∧ (∀ k idx, |(e₁ k).coeffs idx| ≤ B_rgsw)} ≤
      (δ : ℝ≥0∞) := by
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a₀ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a₁ => ?_
  rw [show (do
        let err ← errLaw
        pure (rgswEncrypt b_g S msg a₀ a₁ err.1 err.2)) =
      errLaw.map fun err => rgswEncrypt b_g S msg a₀ a₁ err.1 err.2 from PMF.bind_pure_comp _ _,
    PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.OuterMeasure.mono _ fun err herr => ?_).trans hbk
  rw [Set.mem_preimage, Set.mem_ofPred_eq] at herr
  exact fun hall => herr ⟨err.1, err.2, isRGSW_rgswEncrypt _ _ _ a₀ a₁ _ _,
    fun k idx => (hall k idx).1, fun k idx => (hall k idx).2⟩

private theorem toOuterMeasure_apBootKeyLaw_active_bind_le {n d q ℓ B_r r : ℕ} [NeZero q]
    (b_g B_rgsw : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod (2 * d))
    (a : Fin n → ZMod (2 * d))
    (bkErrLaw : Fin n → Fin r → Fin (B_r - 1) →
      PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d)))
    (δ_bk : Fin n → Fin r → Fin (B_r - 1) → ℝ≥0) (δ_rest : ℝ≥0) (ev : Set Bool)
    (cont : APBootKey n d q ℓ B_r r → PMF Bool)
    (hbk : ∀ (i : Fin n) (j : Fin r) (hu : 0 < Radix.digit B_r (a i).val j.val ∧
        Radix.digit B_r (a i).val j.val < B_r),
      let u : Fin (B_r - 1) :=
        ⟨Radix.digit B_r (a i).val j.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩
      (bkErrLaw i j u).toOuterMeasure
        {err | ¬ ∀ c idx, |(err.1 c).coeffs idx| ≤ B_rgsw ∧ |(err.2 c).coeffs idx| ≤ B_rgsw} ≤
        δ_bk i j u)
    (hgood : ∀ bk : APBootKey n d q ℓ B_r r,
      (∃ (bk' : APBootKey n d q ℓ B_r r)
        (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ → Negacyclic ℤ d),
        (∀ i j (hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r),
          bk.keys i j ⟨Radix.digit B_r (a i).val j.val - 1,
            Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩ =
          bk'.keys i j ⟨Radix.digit B_r (a i).val j.val - 1,
            Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩) ∧
        IsAPBootKey b_g S s_in bk' e₀ e₁ ∧
        (∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw) ∧
        (∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw)) →
      (cont bk).toOuterMeasure ev ≤ δ_rest) :
    let δ_sum : ℝ≥0 := ∑ i : Fin n, ∑ j : Fin r,
      if hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r then
        δ_bk i j ⟨Radix.digit B_r (a i).val j.val - 1,
          Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩
      else 0
    ((apBootKeyLaw b_g S s_in bkErrLaw).bind cont).toOuterMeasure ev ≤
      (δ_sum : ℝ≥0∞) + δ_rest := by
  intro δ_sum
  let goodEntry (i : Fin n) (j : Fin r) (u : Fin (B_r - 1)) (c : RGSWCiphertext d q ℓ) : Prop :=
    ∃ e₀ e₁ : Fin ℓ → Negacyclic ℤ d,
      IsRGSW b_g S (negacyclicMonomial (((u.val + 1) * B_r ^ j.val * (s_in i).val) % (2 * d)))
        c e₀ e₁ ∧
      (∀ k idx, |(e₀ k).coeffs idx| ≤ B_rgsw) ∧ (∀ k idx, |(e₁ k).coeffs idx| ≤ B_rgsw)
  let goodAll (keys : Fin n → Fin r → Fin (B_r - 1) → RGSWCiphertext d q ℓ) : Prop :=
    ∀ i j (hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r),
      goodEntry i j ⟨Radix.digit B_r (a i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩
        (keys i j ⟨Radix.digit B_r (a i).val j.val - 1,
          Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩)
  let keyLaw (i : Fin n) (j : Fin r) (u : Fin (B_r - 1)) : PMF (RGSWCiphertext d q ℓ) := do
    let a₀ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
    let a₁ ← PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)
    let err ← bkErrLaw i j u
    pure (rgswEncrypt b_g S
      (negacyclicMonomial (((u.val + 1) * B_r ^ j.val * (s_in i).val) % (2 * d)))
      a₀ a₁ err.1 err.2)
  have htail : (Probability.PMF.piFin fun i => Probability.PMF.piFin fun j =>
      Probability.PMF.piFin fun u => keyLaw i j u).toOuterMeasure {keys | ¬ goodAll keys} ≤
      (δ_sum : ℝ≥0∞) := by
    let badRow (i : Fin n) (j : Fin r) (row : Fin (B_r - 1) → RGSWCiphertext d q ℓ) : Prop :=
      ∃ hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r,
        ¬ goodEntry i j ⟨Radix.digit B_r (a i).val j.val - 1, by omega⟩
          (row ⟨Radix.digit B_r (a i).val j.val - 1, by omega⟩)
    refine ((Probability.PMF.piFin fun i => Probability.PMF.piFin fun j =>
      Probability.PMF.piFin fun u => keyLaw i j u).toOuterMeasure.mono
      (s₂ := {keys | ∃ i, keys i ∈ {mat | ∃ j, mat j ∈ {row | badRow i j row}}})
      fun keys hk => by
        simpa only [Set.mem_ofPred_eq, goodAll, badRow, not_forall] using hk).trans
      ((Probability.PMF.toOuterMeasure_piFin_exists_le _ _).trans ?_)
    dsimp only [δ_sum]
    push_cast
    refine Finset.sum_le_sum fun i _ =>
      (Probability.PMF.toOuterMeasure_piFin_exists_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r
    · let u : Fin (B_r - 1) :=
        ⟨Radix.digit B_r (a i).val j.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩
      rw [dite_eq_left hu]
      have hsingle :
          (keyLaw i j u).toOuterMeasure {c | ¬ goodEntry i j u c} ≤ (δ_bk i j u : ℝ≥0∞) :=
        toOuterMeasure_rgswEncrypt_bad_le b_g B_rgsw S
          (negacyclicMonomial (((u.val + 1) * B_r ^ j.val * (s_in i).val) % (2 * d)))
          (bkErrLaw i j u) (δ_bk i j u) (hbk i j hu)
      have hev := PMF.piFin_map_eval (fun u' => keyLaw i j u') u
      rw [← hev, PMF.toOuterMeasure_map_apply] at hsingle
      refine (MeasureTheory.OuterMeasure.mono _ fun row hrow => ?_).trans hsingle
      obtain ⟨_, hbad⟩ := hrow
      exact hbad
    · rw [dite_eq_right hu]
      have hemp : {row | badRow i j row} = ∅ := by
        ext row
        exact ⟨fun ⟨h, _⟩ => hu h, False.elim⟩
      rw [hemp]
      simp
  rw [apBootKeyLaw, PMF.bind_map]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le _ _ goodAll ev htail fun keys hall =>
    hgood ⟨keys⟩ (exists_isAPBootKey_of_active b_g B_rgsw S s_in a keys hall)

private theorem rgswErrLaw_subgaussian_tail_le {d ℓ : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0) (B_rgsw : ℕ)
    (hsub : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ idx).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => (rgswErrPoly₀ val ω, rgswErrPoly₁ val ω)).toOuterMeasure
        {err | ¬ ∀ c idx, |(err.1 c).coeffs idx| ≤ B_rgsw ∧ |(err.2 c).coeffs idx| ≤ B_rgsw} ≤
      Real.toNNReal ((2 * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  refine (Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B_rgsw hsub _ _
    fun ω hω hall => absurd (fun c idx => ⟨hall ⟨false, c, idx⟩, hall ⟨true, c, idx⟩⟩) hω).trans_eq
    ?_
  simp only [card_rgswCoeffIdx, Nat.cast_mul, Nat.cast_ofNat]

private theorem sum_active_le_mul {n d B_r r : ℕ} (a : Fin n → ZMod (2 * d)) (δ : ℝ≥0) :
    (∑ i : Fin n, ∑ j : Fin r,
      if 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r
      then δ else 0) = (apActiveDigits B_r r a : ℝ≥0) * δ := by
  simp only [apActiveDigits, Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ite_mul, one_mul, zero_mul]

private theorem abs_centerLift_of_bound {n d q ℓ B_r r : ℕ} (b_g B_rgsw B_out : ℕ)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d)
    (hpow : (∃ i, a i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_pos : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → 0 < q)
    (hq_g : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (hB_out : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → 2 * B_out < q)
    (hbr_bd : apActiveDigits B_r r a * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw) ≤ B_out)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod (2 * d))
    (bk : APBootKey n d q ℓ B_r r)
    (bk' : APBootKey n d q ℓ B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ → Negacyclic ℤ d)
    (hcongr : ∀ i j (hu : 0 < Radix.digit B_r (a i).val j.val ∧
        Radix.digit B_r (a i).val j.val < B_r),
      bk.keys i j ⟨Radix.digit B_r (a i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩ =
      bk'.keys i j ⟨Radix.digit B_r (a i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩)
    (hbk' : IsAPBootKey b_g S s_in bk' e₀ e₁)
    (he₀ : ∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw)
    (he₁ : ∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw) :
    ¬ ∃ idx : Fin d, (B_out : ℤ) <
      |(centerLiftPoly ((apBlindRotate b_g bk a b tv).phase S -
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ s_in).val) * tv)).coeffs idx| := by
  rintro ⟨idx, hlt⟩
  have hd : d ≠ 0 := fun h0 => (h0 ▸ idx).elim0
  obtain ⟨e_br, hph, hbd⟩ := phase_apBlindRotate b_g B_rgsw a b hpow hq_pos hq_g S s_in bk'
    e₀ e₁ (fun _ => hbk') (fun _ => he₀) (fun _ => he₁) tv
  have hdiff : (apBlindRotate b_g bk a b tv).phase S -
      negacyclicMonomial (2 * d - (b - a ⬝ᵥ s_in).val) * tv = castPoly e_br := by
    rw [apBlindRotate, apBlindRotateAcc_congr_active b_g a b ⟨0, tv⟩ bk bk' hcongr,
      ← apBlindRotate, hph, add_sub_cancel_left]
  rw [hdiff] at hlt
  by_cases hact : apActiveDigits B_r r a = 0
  · have hzero : e_br = 0 := Negacyclic.ext (funext fun k =>
      abs_nonpos_iff.mp (by simpa only [hact, Nat.cast_zero, zero_mul] using hbd k))
    rw [hzero, map_zero] at hlt
    have h0 : |(centerLiftPoly (0 : Negacyclic (ZMod q) d)).coeffs idx| = 0 := by
      simp [coeffs_centerLiftPoly]
    rw [h0] at hlt
    exact absurd hlt (not_lt_of_ge (Int.natCast_nonneg B_out))
  · have he_le (k : Fin d) : |e_br.coeffs k| ≤ (B_out : ℤ) :=
      (hbd k).trans (by exact_mod_cast hbr_bd)
    have hcl : centerLiftPoly (castPoly (q := q) e_br) = e_br :=
      centerLiftPoly_castPoly_eq fun k => lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (he_le k) zero_le_two) (by exact_mod_cast hB_out hd hact)
    rw [hcl] at hlt
    exact (not_lt_of_ge (he_le idx)) hlt

/-! ### 3. Main Theorems: Active-Digit Union Bounds, Sub-Gaussian Tails, and Shift Failure -/

/-- **Active-digit tail union bound for `apBlindRotateFailureGame`**: charges strictly the
`apActiveDigits B_r r a` active entries read by `apBlindRotate`, with no secret-key tail `δ_s`, no
`[NeZero d]`, and `hq_g`, `hB_out`, `hbk` guarded on `d ≠ 0 → apActiveDigits B_r r a ≠ 0 →`. -/
theorem succProbability_apBlindRotateFailureGame_le {n d q ℓ B_r r : ℕ} [NeZero q]
    (b_g B_rgsw B_out : ℕ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d)
    (sInLaw : PMF (Fin n → ZMod (2 * d))) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (bkErrLaw : Fin n → Fin r → Fin (B_r - 1) →
      PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d)))
    (δ_bk : Fin n → Fin r → Fin (B_r - 1) → ℝ≥0)
    (hpow : (∃ i, a i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_g : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (hB_out : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → 2 * B_out < q)
    (hbr_bd : apActiveDigits B_r r a * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw) ≤ B_out)
    (hbk : d ≠ 0 → ∀ (i : Fin n) (j : Fin r) (hu : 0 < Radix.digit B_r (a i).val j.val ∧
        Radix.digit B_r (a i).val j.val < B_r),
      let u : Fin (B_r - 1) :=
        ⟨Radix.digit B_r (a i).val j.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩
      (bkErrLaw i j u).toOuterMeasure
        {err | ¬ ∀ c idx, |(err.1 c).coeffs idx| ≤ B_rgsw ∧ |(err.2 c).coeffs idx| ≤ B_rgsw} ≤
        δ_bk i j u) :
    (apBlindRotateFailureGame b_g B_out a b tv sInLaw sRLWELaw bkErrLaw).succProbability ≤
      if d ≠ 0 then
        ∑ i : Fin n, ∑ j : Fin r,
          if hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r then
            δ_bk i j ⟨Radix.digit B_r (a i).val j.val - 1,
              Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩
          else 0
      else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold apBlindRotateFailureGame
  by_cases hd : d = 0
  · subst hd
    rw [ite_eq_right (not_not.mpr rfl), ENNReal.coe_zero]
    refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by simp
  · rw [ite_eq_left hd]
    refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in =>
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S => ?_
    dsimp only [Bind.bind, Monad.toBind, PMF.instMonad]
    refine (toOuterMeasure_apBootKeyLaw_active_bind_le b_g B_rgsw S s_in a bkErrLaw δ_bk 0 {true}
      _ (hbk hd) fun bk ⟨bk', e₀, e₁, hcongr, hbk', he₀, he₁⟩ => by
        rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply,
          decide_eq_false (abs_centerLift_of_bound b_g B_rgsw B_out a b tv hpow
            (fun _ _ => NeZero.pos q) hq_g hB_out hbr_bd S s_in bk bk' e₀ e₁ hcongr hbk'
            he₀ he₁)]
        simp).trans_eq (by rw [ENNReal.coe_zero, add_zero])

/-- **Independent sub-Gaussian specialization for `apBlindRotateFailureGame`**: failure probability
is at most `apActiveDigits B_r r a * (2 * ℓ * d) * (2 * exp (-(B_rgsw + 1)² / (2 * σ_bk²)))`
(strictly smaller than `n * r` whenever any digit is zero, independent of `B_r - 1`, and unguarded
in `σ_bk : ℝ≥0`, with `hsub_bk` scoped strictly to active entries). -/
theorem succProbability_apBlindRotateFailureGame_le_of_subgaussian {n d q ℓ B_r r : ℕ} [NeZero q]
    {Ω_bk : Type*} [Finite Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    (b_g B_rgsw B_out : ℕ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d)
    (sInLaw : PMF (Fin n → ZMod (2 * d))) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (val_bk : Ω_bk → ℤ)
    (μ_bk : Fin n → Fin r → Fin (B_r - 1) → RGSWCoeffIdx d ℓ → PMF Ω_bk) (σ_bk : ℝ≥0)
    (hsub_bk : d ≠ 0 → ∀ (i : Fin n) (j : Fin r)
        (hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r)
        (idx : RGSWCoeffIdx d ℓ),
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2)
        (μ_bk i j ⟨Radix.digit B_r (a i).val j.val - 1,
          Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩ idx).toMeasure)
    (hpow : (∃ i, a i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_g : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (hB_out : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → 2 * B_out < q)
    (hbr_bd : apActiveDigits B_r r a * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw) ≤ B_out) :
    (apBlindRotateFailureGame b_g B_out a b tv sInLaw sRLWELaw
      (fun i j u => (Probability.PMF.pi (μ_bk i j u)).map fun ω =>
        (rgswErrPoly₀ val_bk ω, rgswErrPoly₁ val_bk ω))).succProbability ≤
      Real.toNNReal (((apActiveDigits B_r r a * (2 * ℓ * d) : ℕ) : ℝ) *
        (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) := by
  let δ_e : ℝ≥0 := Real.toNNReal ((2 * ℓ * d : ℝ) *
    (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
  refine (succProbability_apBlindRotateFailureGame_le b_g B_rgsw B_out a b tv sInLaw sRLWELaw _
    (fun _ _ _ => δ_e) hpow hq_g hB_out hbr_bd fun hd i j hu =>
      rgswErrLaw_subgaussian_tail_le val_bk _ σ_bk B_rgsw (hsub_bk hd i j hu)).trans ?_
  split_ifs
  · have hsum : (∑ i : Fin n, ∑ j : Fin r,
        if _hu : 0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r
        then δ_e else 0) = (apActiveDigits B_r r a : ℝ≥0) * δ_e := by
      simpa only [dite_eq_ite] using sum_active_le_mul a δ_e
    rw [hsum]
    refine le_of_eq (NNReal.eq ?_)
    simp only [NNReal.coe_mul, NNReal.coe_natCast, δ_e]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  · exact zero_le

private theorem toOuterMeasure_apPBS_bind_le {n d q ℓ_br ℓ_ks B_r r p : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : Fin n → Fin r → Fin (B_r - 1) →
      PMF ((Fin ℓ_br → Negacyclic ℤ d) × (Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (badS : Set (Fin n → ℤ)) (badIn : Set ℤ)
    (δ_s δ_in δ_bk δ_ksk : ℝ≥0) (ev : Set Bool)
    (hs : n ≠ 0 → sInLaw.toOuterMeasure badS ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : n ≠ 0 → ∀ i j u,
      (bkErrLaw i j u).toOuterMeasure
        {err | ¬ ∀ c idx, |(err.1 c).coeffs idx| ≤ B_rgsw ∧ |(err.2 c).coeffs idx| ≤ B_rgsw} ≤
        δ_bk)
    (hksk : n ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j c, |err j c| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ s_in S a_in e_in bk ksk, (n ≠ 0 → s_in ∉ badS) → e_in ∉ badIn →
      (∃ (bk' : APBootKey n d q ℓ_br B_r r)
        (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ_br → Negacyclic ℤ d),
        (∀ i j (hu : 0 < Radix.digit B_r ((lweModSwitch (2 * d)
            (lweEncrypt (fun i => (s_in i : ZMod q)) a_in
              (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))).mask i).val j.val ∧
            Radix.digit B_r ((lweModSwitch (2 * d)
              (lweEncrypt (fun i => (s_in i : ZMod q)) a_in
                (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))).mask i).val j.val < B_r),
          bk.keys i j ⟨Radix.digit B_r ((lweModSwitch (2 * d)
            (lweEncrypt (fun i => (s_in i : ZMod q)) a_in
              (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))).mask i).val j.val - 1,
            Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩ =
          bk'.keys i j ⟨Radix.digit B_r ((lweModSwitch (2 * d)
            (lweEncrypt (fun i => (s_in i : ZMod q)) a_in
              (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))).mask i).val j.val - 1,
            Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩) ∧
        (n ≠ 0 →
          IsAPBootKey b_g S (fun i => (s_in i : ZMod (2 * d))) bk' e₀ e₁ ∧
          (∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw) ∧
          (∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw))) →
      (n ≠ 0 → ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk ∧
        ∀ j c, |e_ksk j c| ≤ B_lweks) →
      decide (ZMod.modulusSwitch p
        ((apPBS b_g b_ks bk ksk f (lweEncrypt (fun i => (s_in i : ZMod q)) a_in
          (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))).phase
          (fun i => (s_in i : ZMod q))) ≠ outMsg) ∉ ev) :
    (apPBSFailureGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
      outMsg).toOuterMeasure ev ≤
      ((δ_in + if n ≠ 0 then δ_s + ((n * r : ℕ) : ℝ≥0) * δ_bk + δ_ksk else 0 :
        ℝ≥0) : ℝ≥0∞) := by
  unfold apPBSFailureGame
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_right (not_not.mpr rfl), add_zero]
    refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in =>
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ (· ∉ badIn) ev
        (δ := δ_in) (err := 0) (by simpa only [not_not, Set.ofPred_mem_eq] using hin)
        fun e_in he_in =>
          PMF.toOuterMeasure_bind_le _ _ _ fun bk =>
          PMF.toOuterMeasure_bind_le _ _ _ fun ksk => by
            dsimp only
            rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply,
              ite_eq_right (hgood s_in S a_in e_in bk ksk (fun h => (h rfl).elim) he_in
                ⟨bk, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun h => (h rfl).elim⟩
                fun h => (h rfl).elim)]
            exact le_rfl).trans_eq (by simp)
  · rw [ite_eq_left hn]
    have hinner s_in S a_in e_in (hs_in : s_in ∉ badS) (he_in : e_in ∉ badIn) :
        ((apBootKeyLaw b_g S (fun i => (s_in i : ZMod (2 * d))) bkErrLaw).bind fun bk =>
          (lweKskLaw b_ks (fun i => (s_in i : ZMod q)) S.coeffs kskErrLaw).bind fun ksk =>
          PMF.pure (decide (ZMod.modulusSwitch p
            ((apPBS b_g b_ks bk ksk f (lweEncrypt (fun i => (s_in i : ZMod q)) a_in
              (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))).phase
              (fun i => (s_in i : ZMod q))) ≠ outMsg))).toOuterMeasure ev ≤
          ((((n * r : ℕ) : ℝ≥0) * δ_bk + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
      let ct_in := lweEncrypt (fun i => (s_in i : ZMod q)) a_in
        (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
      let a_ms := (lweModSwitch (2 * d) ct_in).mask
      refine (toOuterMeasure_apBootKeyLaw_active_bind_le b_g B_rgsw S _ a_ms bkErrLaw
        (fun _ _ _ => δ_bk) δ_ksk ev _ (fun i j _ => hbk hn i j _)
        fun bk ⟨bk', e₀, e₁, hcongr, hbk', he₀, he₁⟩ =>
          toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks _ S.coeffs kskErrLaw δ_ksk ev _
            (hksk hn) fun ksk hksk_ex => by
              rw [PMF.toOuterMeasure_pure_apply,
                ite_eq_right (hgood s_in S a_in e_in bk ksk (fun _ => hs_in) he_in
                  ⟨bk', e₀, e₁, hcongr, fun _ => ⟨hbk', he₀, he₁⟩⟩ fun _ => hksk_ex)]).trans ?_
      have hsum : (∑ i : Fin n, ∑ j : Fin r,
          if _hu : 0 < Radix.digit B_r (a_ms i).val j.val ∧ Radix.digit B_r (a_ms i).val j.val < B_r
          then δ_bk else 0) = (apActiveDigits B_r r a_ms : ℝ≥0) * δ_bk := by
        simpa only [dite_eq_ite] using sum_active_le_mul a_ms δ_bk
      rw [hsum, ← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.mpr (add_le_add
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (apActiveDigits_le B_r r a_ms)) zero_le)
        le_rfl)
    refine (ThresholdFHE.toOuterMeasure_bind_tail_le sInLaw _ (· ∉ badS) ev
        (δ := δ_s) (err := δ_in + (((n * r : ℕ) : ℝ≥0) * δ_bk + δ_ksk))
        (by simpa only [not_not, Set.ofPred_mem_eq] using hs hn) fun s_in hs_in =>
      PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ (· ∉ badIn) ev
        (δ := δ_in) (err := ((n * r : ℕ) : ℝ≥0) * δ_bk + δ_ksk)
        (by simpa only [not_not, Set.ofPred_mem_eq] using hin)
        fun e_in he_in => hinner s_in S a_in e_in hs_in he_in).trans_eq ?_
    congr 1
    ring

private theorem apPBS_congr_active {n d q ℓ_br ℓ_ks B_r r : ℕ} [NeZero d]
    (b_g b_ks : ℕ) (ct_in : LWECiphertext n q) (f : ZMod (2 * d) → ZMod q)
    (bk bk' : APBootKey n d q ℓ_br B_r r) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hcongr : ∀ i j (hu : 0 < Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val ∧
        Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val < B_r),
      bk.keys i j ⟨Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩ =
      bk'.keys i j ⟨Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩) :
    apPBS b_g b_ks bk ksk f ct_in = apPBS b_g b_ks bk' ksk f ct_in := by
  simp only [apPBS, apBlindRotate]
  rw [apBlindRotateAcc_congr_active b_g _ _ { mask := 0, body := testPoly f } bk bk' hcongr]

private theorem apPBS_phase_of_congr {n d q ℓ_br ℓ_ks B_r r : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ) (ct_in : LWECiphertext n q)
    (hpow : (∃ i, (lweModSwitch (2 * d) ct_in).mask i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ℤ)
    (bk bk' : APBootKey n d q ℓ_br B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ_br → Negacyclic ℤ d)
    (hcongr : ∀ i j (hu : 0 < Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val ∧
        Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val < B_r),
      bk.keys i j ⟨Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩ =
      bk'.keys i j ⟨Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩)
    (hbk' : n ≠ 0 →
      IsAPBootKey b_g S (fun i => (s_in i : ZMod (2 * d))) bk' e₀ e₁ ∧
      (∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw) ∧
      (∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : n ≠ 0 →
      IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk ∧
      ∀ j c, |e_ksk j c| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (μ_q : ℤ)
    (hct : ct_in.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q)) :
    ∃ (μ_ms e_out : ℤ),
      |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤ (1 + ((∑ i : Fin n, (s_in i).natAbs : ℕ) : ℚ)) / 2 ∧
      (apPBS b_g b_ks bk ksk f ct_in).phase (fun i => (s_in i : ZMod q)) =
        f (μ_ms : ZMod (2 * d)) + (e_out : ZMod q) ∧
      |e_out| ≤ (apPBSNoiseBound (n * r) d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  have hmono := apPBSNoiseBound_active_le (B_r := B_r) (r := r) (lweModSwitch (2 * d) ct_in).mask
    b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
  rw [apPBS_congr_active b_g b_ks ct_in f bk bk' ksk hcongr]
  obtain ⟨μ_ms, e_out, _, hms_bd, hph, hbd⟩ := apPBS_phase b_g b_ks B_rgsw B_lweks ct_in hpow
    (fun h => hq_g (apActive_params_of_ne_zero h).1)
    (fun h => hq_ks (apActive_params_of_ne_zero h).1)
    S s_in bk' e₀ e₁
    (fun h => (hbk' (apActive_params_of_ne_zero h).1).1)
    (fun h => (hbk' (apActive_params_of_ne_zero h).1).2.1)
    (fun h => (hbk' (apActive_params_of_ne_zero h).1).2.2)
    ksk e_ksk (fun h => (hksk (apActive_params_of_ne_zero h).1).1)
    (fun h => (hksk (apActive_params_of_ne_zero h).1).2) f hf μ_q hct
  exact ⟨μ_ms, e_out, hms_bd, hph, hbd.trans (Int.ofNat_le.mpr hmono)⟩

private theorem apPBS_decode_of_congr {n d q ℓ_br ℓ_ks B_r r p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ) (ct_in : LWECiphertext n q)
    (hpow : (∃ i, (lweModSwitch (2 * d) ct_in).mask i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ℤ)
    (bk bk' : APBootKey n d q ℓ_br B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ_br → Negacyclic ℤ d)
    (hcongr : ∀ i j (hu : 0 < Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val ∧
        Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val < B_r),
      bk.keys i j ⟨Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩ =
      bk'.keys i j ⟨Radix.digit B_r ((lweModSwitch (2 * d) ct_in).mask i).val j.val - 1,
        Nat.sub_lt_sub_right (Nat.succ_le_of_lt hu.1) hu.2⟩)
    (hbk' : n ≠ 0 →
      IsAPBootKey b_g S (fun i => (s_in i : ZMod (2 * d))) bk' e₀ e₁ ∧
      (∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw) ∧
      (∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : n ≠ 0 →
      IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk ∧
      ∀ j c, |e_ksk j c| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct_in.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + ((∑ i : Fin n, (s_in i).natAbs : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * apPBSNoiseBound (n * r) d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((apPBS b_g b_ks bk ksk f ct_in).phase (fun i => (s_in i : ZMod q))) = outMsg := by
  have hmono := apPBSNoiseBound_active_le (B_r := B_r) (r := r) (lweModSwitch (2 * d) ct_in).mask
    b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
  rw [apPBS_congr_active b_g b_ks ct_in f bk bk' ksk hcongr]
  exact apPBS_decode_correct b_g b_ks B_rgsw B_lweks ct_in hpow
    (fun h => hq_g (apActive_params_of_ne_zero h).1)
    (fun h => hq_ks (apActive_params_of_ne_zero h).1)
    S s_in bk' e₀ e₁
    (fun h => (hbk' (apActive_params_of_ne_zero h).1).1)
    (fun h => (hbk' (apActive_params_of_ne_zero h).1).2.1)
    (fun h => (hbk' (apActive_params_of_ne_zero h).1).2.2)
    ksk e_ksk (fun h => (hksk (apActive_params_of_ne_zero h).1).1)
    (fun h => (hksk (apActive_params_of_ne_zero h).1).2) f hf m μ_q tol outMsg
    hct htol hflat hfm ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hmono) _).trans_lt hbudget)

/-- **Tail union bound for `apPBSFailureGame`**: collapses to `0` at `p = 1`, bounds active
bootstrapping-key multiplicity by `n * r` (independent of `B_r - 1`), and drops the secret-weight,
bootstrapping-key, and key-switching-key tails when `n = 0` (under `[NeZero d]`, `hpow` forces
`r ≠ 0 ∧ 1 < B_r` whenever `n ≠ 0`). -/
theorem succProbability_apPBSFailureGame_le {n d q ℓ_br ℓ_ks B_r r p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : Fin n → Fin r → Fin (B_r - 1) →
      PMF ((Fin ℓ_br → Negacyclic ℤ d) × (Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (δ_s δ_in δ_bk δ_ksk : ℝ≥0)
    (hpow : p ≠ 1 → n ≠ 0 → 2 * d ≤ B_r ^ r)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hf : p ≠ 1 → IsNegacyclicLUT d q f)
    (hflat : p ≠ 1 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : p ≠ 1 → f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : p ≠ 1 →
      2 * p * apPBSNoiseBound (n * r) d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (hs : p ≠ 1 → n ≠ 0 → sInLaw.toOuterMeasure {s | ¬ ∑ i : Fin n, (s i).natAbs ≤ W} ≤ δ_s)
    (hin : p ≠ 1 → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : p ≠ 1 → n ≠ 0 → ∀ i j u,
      (bkErrLaw i j u).toOuterMeasure
        {err | ¬ ∀ c idx, |(err.1 c).coeffs idx| ≤ B_rgsw ∧ |(err.2 c).coeffs idx| ≤ B_rgsw} ≤
        δ_bk)
    (hksk : p ≠ 1 → n ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j c, |err j c| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (apPBSFailureGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
      outMsg).succProbability ≤
      if p ≠ 1 then
        δ_in + if n ≠ 0 then δ_s + ((n * r : ℕ) : ℝ≥0) * δ_bk + δ_ksk else 0
      else 0 := by
  by_cases hp1 : p = 1
  · subst hp1
    have hgame : apPBSFailureGame b_g b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw f m
        outMsg = PMF.pure false := by
      unfold apPBSFailureGame
      have hf1 : ∀ x y : ZMod 1, decide (x ≠ y) = false :=
        fun x y => decide_eq_false fun h => h (Subsingleton.elim x y)
      simp only [hf1]
      ext b
      simp [PMF.pure_apply]
    simp [hgame, Game.succProbability, PMF.pure_apply]
  · rw [ite_eq_left hp1]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    refine toOuterMeasure_apPBS_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw inErrLaw bkErrLaw
      kskErrLaw f m outMsg _ _ δ_s δ_in δ_bk δ_ksk {true} (hs hp1) (hin hp1)
      (hbk hp1) (hksk hp1)
      fun s_in S a_in e_in bk ksk hs_in he_in ⟨bk', e₀, e₁, hcongr, hbk'⟩ hksk_opt => ?_
    have hwt : ∑ i : Fin n, (s_in i).natAbs ≤ W := by
      by_cases hn : n = 0
      · subst hn
        simp
      · exact not_not.mp (hs_in hn)
    let e_ksk : Fin d → Fin ℓ_ks → ℤ :=
      if h : n ≠ 0 then (hksk_opt h).choose else fun _ _ => 0
    have htol :
        |(2 * d : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ℚ) - (m.val : ℚ)| ≤
          2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
      have hsc := abs_scaled_div_sub_le (q := q) (p := 2 * d) m.val e_in
      have heq : |(e_in : ℚ)| ≤ (B_in : ℚ) := by exact_mod_cast not_not.mp he_in
      have hnn : (0 : ℚ) ≤ 2 * (d : ℚ) / q :=
        div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) (Nat.cast_nonneg q)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hsc
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      exact hsc.trans (add_le_add (mul_le_mul_of_nonneg_left heq hnn) le_rfl)
    have hdec := apPBS_decode_of_congr b_g b_ks B_rgsw B_lweks
      (lweEncrypt (fun i => (s_in i : ZMod q)) a_in
        (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))
      (fun ⟨i, _⟩ => hpow hp1 (Nat.ne_of_gt (Nat.pos_of_ne_zero fun h => (h ▸ i).elim0)))
      (hq_g hp1) (hq_ks hp1) S s_in bk bk' e₀ e₁ hcongr hbk' ksk e_ksk
      (fun h => by simpa only [e_ksk, dite_eq_left h] using (hksk_opt h).choose_spec)
      f (hf hp1) m ((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in)
      (2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q) outMsg
      (phase_lweEncrypt _ _ _) htol
      (fun δ hδ => hflat hp1 δ (hδ.trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr hwt)) (by norm_num)))))
      (hfm hp1) (hbudget hp1)
    rw [Set.mem_singleton_iff, decide_eq_true_eq]
    exact not_not.mpr hdec

/-- **Independent sub-Gaussian specialization for `apPBSFailureGame`**: charges
`n * r * (2 * ℓ_br * d)` RGSW error coefficients (independent of `B_r - 1`) and `d * ℓ_ks`
key-switching error coefficients, with unguarded variance proxies `σ_bk, σ_ks : ℝ≥0`. -/
theorem succProbability_apPBSFailureGame_le_of_subgaussian {n d q ℓ_br ℓ_ks B_r r p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] {Ω_bk Ω_ks : Type*}
    [Finite Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ)
    (μ_bk : Fin n → Fin r → Fin (B_r - 1) → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (δ_s δ_in : ℝ≥0)
    (hsub_bk : p ≠ 1 → n ≠ 0 → ∀ i j u idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i j u idx).toMeasure)
    (hsub_ks : p ≠ 1 → n ≠ 0 → ∀ jc,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jc).toMeasure)
    (hpow : p ≠ 1 → n ≠ 0 → 2 * d ≤ B_r ^ r)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hf : p ≠ 1 → IsNegacyclicLUT d q f)
    (hflat : p ≠ 1 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : p ≠ 1 → f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : p ≠ 1 →
      2 * p * apPBSNoiseBound (n * r) d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (hs : p ≠ 1 → n ≠ 0 → sInLaw.toOuterMeasure {s | ¬ ∑ i : Fin n, (s i).natAbs ≤ W} ≤ δ_s)
    (hin : p ≠ 1 → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (apPBSFailureGame b_g b_ks sInLaw sRLWELaw inErrLaw
      (fun i j u => (Probability.PMF.pi (μ_bk i j u)).map fun ω =>
        (rgswErrPoly₀ val_bk ω, rgswErrPoly₁ val_bk ω))
      ((Probability.PMF.pi μ_ks).map fun ω j c => val_ks (ω (j, c))) f m
      outMsg).succProbability ≤
      if p ≠ 1 then
        δ_in +
          if n ≠ 0 then
            δ_s +
              Real.toNNReal (((n * r * (2 * ℓ_br * d) : ℕ) : ℝ) *
                (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
              Real.toNNReal ((d * ℓ_ks : ℝ) *
                (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
          else 0
      else 0 := by
  let δ_e : ℝ≥0 := Real.toNNReal ((2 * ℓ_br * d : ℝ) *
    (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
  have hmul : ((n * r : ℕ) : ℝ≥0) * δ_e = Real.toNNReal (((n * r * (2 * ℓ_br * d) : ℕ) : ℝ) *
      (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) := by
    refine NNReal.eq ?_
    simp only [NNReal.coe_mul, NNReal.coe_natCast, δ_e]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [← hmul]
  exact succProbability_apPBSFailureGame_le b_g b_ks W B_in B_rgsw B_lweks sInLaw sRLWELaw
    inErrLaw _ _ f m outMsg δ_s δ_in δ_e _ hpow hq_g hq_ks hf hflat hfm hbudget hs hin
    (fun hp hn i j u =>
      rgswErrLaw_subgaussian_tail_le val_bk _ σ_bk B_rgsw (hsub_bk hp hn i j u))
    (fun hp hn => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_lweks (hsub_ks hp hn))

/-- **Exact `= 1` failure of `apPBSFailureGame` under a half-modulus input error shift `⌊q / 2⌋`**:
holds whenever `outMsg ≠ -outMsg` and the noise budget holds, proving the budget/shift threshold
is necessary. -/
theorem succProbability_apPBSFailureGame_shift_eq_one {n d q ℓ_br ℓ_ks B_r r p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] (b_g b_ks W B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (errLaw : PMF ℤ)
    (bkErrLaw : Fin n → Fin r → Fin (B_r - 1) →
      PMF ((Fin ℓ_br → Negacyclic ℤ d) × (Fin ℓ_br → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hpow : n ≠ 0 → 2 * d ≤ B_r ^ r)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hs_supp : n ≠ 0 → ∀ s ∈ sInLaw.support, ∑ i : Fin n, (s i).natAbs ≤ W)
    (he_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : n ≠ 0 → ∀ i j u err, err ∈ (bkErrLaw i j u).support →
      ∀ c idx, |(err.1 c).coeffs idx| ≤ B_rgsw ∧ |(err.2 c).coeffs idx| ≤ B_rgsw)
    (hksk_supp : n ≠ 0 → ∀ err ∈ kskErrLaw.support,
      ∀ j c, |err j c| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) +
          (d : ℚ) * ((q % 2 : ℕ) : ℚ)) / q + (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget :
      2 * p * apPBSNoiseBound (n * r) d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    (apPBSFailureGame b_g b_ks sInLaw sRLWELaw (errLaw.map (· + ((q / 2 : ℕ) : ℤ)))
      bkErrLaw kskErrLaw f m outMsg).succProbability = 1 := by
  let : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (toOuterMeasure_apPBS_bind_le b_g b_ks B_rgsw B_lweks sInLaw sRLWELaw
    (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw kskErrLaw f m outMsg
    {s | ¬ ∑ i : Fin n, (s i).natAbs ≤ W}
    {e | ¬ |e - ((q / 2 : ℕ) : ℤ)| ≤ (B_in : ℤ)} 0 0 0 0 {false}
    (fun hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hs_supp hn))
    (ThresholdFHE.toOuterMeasure_shift_le_zero errLaw ((q / 2 : ℕ) : ℤ) he_supp)
    (fun hn i j u => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hbk_supp hn i j u))
    (fun hn => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp hn))
    fun s_in S a_in e_in bk ksk hs_in he_in ⟨bk', e₀, e₁, hcongr, hbk'⟩ hksk_opt => ?_
    ).trans_eq (by simp)
  have hwt : ∑ i : Fin n, (s_in i).natAbs ≤ W := by
    by_cases hn : n = 0
    · subst hn
      simp
    · exact not_not.mp (hs_in hn)
  let e_ksk : Fin d → Fin ℓ_ks → ℤ :=
    if h : n ≠ 0 then (hksk_opt h).choose else fun _ _ => 0
  let ct_in := lweEncrypt (fun i => (s_in i : ZMod q)) a_in
    (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
  have he₀ : |e_in - ((q / 2 : ℕ) : ℤ)| ≤ (B_in : ℤ) := not_not.mp he_in
  have hμ_eq : (m.val : ℤ) * (q / (2 * d) : ℕ) + e_in =
      ((m.val * (q / (2 * d)) : ℕ) : ℤ) + ((e_in - ((q / 2 : ℕ) : ℤ)) + ((q / 2 : ℕ) : ℤ)) := by
    push_cast
    ring
  obtain ⟨μ_ms, e_out, hms_bd, hph, hbd⟩ := apPBS_phase_of_congr b_g b_ks B_rgsw B_lweks ct_in
    (fun ⟨i, _⟩ => hpow (Nat.ne_of_gt (Nat.pos_of_ne_zero fun h => (h ▸ i).elim0)))
    hq_g hq_ks S s_in bk bk' e₀ e₁ hcongr hbk' ksk e_ksk
    (fun h => by simpa only [e_ksk, dite_eq_left h] using (hksk_opt h).choose_spec)
    f hf ((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in) (phase_lweEncrypt _ _ _)
  have hscaled : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ℚ) -
        (((m + (d : ZMod (2 * d))).val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤
      (2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) +
        (d : ℚ) * ((q % 2 : ℕ) : ℚ)) / q := by
    have hh := exists_halfModulus_scaled_le (d := d) (q := q) m he₀
    rw [← hμ_eq] at hh
    exact hh
  obtain ⟨δ, hδ, hμ⟩ := exists_offset_mod_eq (M := 2 * d) μ_ms (m + (d : ZMod (2 * d)))
    ((2 * d : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ℚ))
    ((2 * (d : ℚ) * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) +
      (d : ℚ) * ((q % 2 : ℕ) : ℚ)) / q)
    ((1 + ((∑ i : Fin n, (s_in i).natAbs : ℕ) : ℚ)) / 2) hms_bd
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hscaled)
  have hfl : f (m + (d : ZMod (2 * d)) + (δ : ZMod (2 * d))) = -f m := by
    rw [add_right_comm, hf, hflat δ (hδ.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr hwt)) (by norm_num))))]
  rw [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hph, hμ, hfl, hfm,
    modulusSwitch_neg_scaled_add_eq outMsg hbd hbudget]
  exact hne.symm

/-! ### 4. Concrete Non-Binary, Non-Power-of-Two, and Boundary Witnesses -/

private abbrev fhewNWitQ : ℕ := 2 ^ 18

private def fhewNWitLUT (x : ZMod 12) : ZMod fhewNWitQ :=
  if x.val < 6 then ((3 * (fhewNWitQ / 4) : ℕ) : ZMod fhewNWitQ)
  else ((1 * (fhewNWitQ / 4) : ℕ) : ZMod fhewNWitQ)

private theorem isNegLUT_fhewNWitLUT : IsNegacyclicLUT 6 fhewNWitQ fhewNWitLUT := by
  intro x
  fin_cases x <;> decide

private theorem fhewNWitLUT_flat (δ : ℤ) (hδ : |(δ : ℚ)| < 3) :
    fhewNWitLUT (3 + (δ : ZMod 12)) = fhewNWitLUT 3 := by
  have h : |δ| < 3 := by exact_mod_cast hδ
  have ⟨h1, h2⟩ := abs_lt.mp h
  have : δ = -2 ∨ δ = -1 ∨ δ = 0 ∨ δ = 1 ∨ δ = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

-- W1a (Non-binary arbitrary secrets, non-power-of-two `d = 6`, `B_r = 4`, even `q = 2 ^ 18`,
-- active zero-digit skipping `apActiveDigits = 2 < 6`, sub-Gaussian `σ = 1` via `ExpBounds`):
-- proves strict non-vacuity `< 1` for both `apBlindRotateFailureGame` and `apPBSFailureGame`.
private example :
    let sLaw : PMF (Fin 3 → ℤ) :=
      (PMF.uniformOfFintype Bool).map fun flag => if flag then ![2, -1, 1] else ![1, 2, -1]
    let eInLaw : PMF ℤ := (PMF.uniformOfFintype Bool).map fun x => if x then 1 else -1
    let a : Fin 3 → ZMod 12 := ![4, 0, 2]
    let coin (x : Bool) : ℤ := if x then 1 else -1
    let bkLaw : Fin 3 → Fin 2 → Fin (4 - 1) →
        PMF ((Fin 9 → Negacyclic ℤ 6) × (Fin 9 → Negacyclic ℤ 6)) :=
      fun _ _ _ =>
        (Probability.PMF.pi fun _ : RGSWCoeffIdx 6 9 => PMF.uniformOfFintype Bool).map fun ω =>
          (rgswErrPoly₀ coin ω, rgswErrPoly₁ coin ω)
    let kskLaw := (Probability.PMF.pi fun _ : Fin 6 × Fin 9 => PMF.uniformOfFintype Bool).map
      fun ω j c => coin (ω (j, c))
    apActiveDigits (d := 6) 4 2 a = 2 ∧
    apActiveDigits (d := 6) 4 2 a < 3 * 2 ∧
    (apBlindRotateFailureGame 2 9720 a 1 (negacyclicMonomial 0)
      (sLaw.map fun s i => (s i : ZMod 12))
      (PMF.uniformOfFintype (Negacyclic (ZMod fhewNWitQ) 6)) bkLaw).succProbability < 1 ∧
    (apPBSFailureGame 2 2 sLaw (PMF.uniformOfFintype (Negacyclic (ZMod fhewNWitQ) 6))
      eInLaw bkLaw kskLaw fhewNWitLUT 3 (3 : ZMod 4)).succProbability < 1 := by
  intro sLaw eInLaw a coin bkLaw kskLaw
  have hact : apActiveDigits (d := 6) 4 2 a = 2 := by decide
  have hexp : Real.exp (-(128 : ℝ)) ≤ (1 / 2 : ℝ) ^ 128 :=
    Real.exp_le_half_pow 128 (by norm_num)
  have hbr : (apBlindRotateFailureGame 2 9720 a 1 (negacyclicMonomial 0)
      (sLaw.map fun s i => (s i : ZMod 12))
      (PMF.uniformOfFintype (Negacyclic (ZMod fhewNWitQ) 6)) bkLaw).succProbability < 1 := by
    have hle := succProbability_apBlindRotateFailureGame_le_of_subgaussian
      (n := 3) (d := 6) (q := fhewNWitQ) (ℓ := 9) (B_r := 4) (r := 2) (Ω_bk := Bool)
      2 15 9720 a 1 (negacyclicMonomial 0)
      (sLaw.map fun s i => (s i : ZMod 12))
      (PMF.uniformOfFintype (Negacyclic (ZMod fhewNWitQ) 6)) coin
      (fun _ _ _ _ => PMF.uniformOfFintype Bool) 1
      (fun _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ => by norm_num) (fun _ _ => by norm_num [fhewNWitQ])
      (fun _ _ => by norm_num [fhewNWitQ]) (by
        rw [hact]
        norm_num)
    refine lt_of_le_of_lt hle ?_
    rw [← NNReal.coe_lt_coe, hact]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity),
      show -(16 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -128 by norm_num]
    linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 216 * 2),
      (by norm_num : (216 * 2 : ℝ) * (1 / 2 : ℝ) ^ 128 < 1)]
  have hpbs : (apPBSFailureGame 2 2 sLaw (PMF.uniformOfFintype (Negacyclic (ZMod fhewNWitQ) 6))
      eInLaw bkLaw kskLaw fhewNWitLUT 3 (3 : ZMod 4)).succProbability < 1 := by
    have hle := succProbability_apPBSFailureGame_le_of_subgaussian
      (n := 3) (d := 6) (q := fhewNWitQ) (ℓ_br := 9) (ℓ_ks := 9) (B_r := 4) (r := 2) (p := 4)
      (Ω_bk := Bool) (Ω_ks := Bool) 2 2 4 1 15 15 sLaw
      (PMF.uniformOfFintype (Negacyclic (ZMod fhewNWitQ) 6)) eInLaw coin
      (fun _ _ _ _ => PMF.uniformOfFintype Bool) 1 coin (fun _ => PMF.uniformOfFintype Bool) 1
      fhewNWitLUT 3 (3 : ZMod 4) 0 0
      (fun _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num [fhewNWitQ])
      (fun _ _ => by norm_num [fhewNWitQ]) (fun _ => isNegLUT_fhewNWitLUT)
      (fun _ δ hδ => fhewNWitLUT_flat δ (hδ.trans_lt (by
        rw [show ((3 : ZMod 12).val : ℚ) = 3 by decide]
        norm_num [fhewNWitQ])))
      (fun _ => by decide) (fun _ => by simp [apPBSNoiseBound, pbsNoiseBound, fhewNWitQ])
      (fun _ _ => (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun s hs => by
        obtain ⟨flag, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
        cases flag <;> decide))
      (fun _ => (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
        obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
        cases x <;> decide))
    refine lt_of_le_of_lt hle ?_
    rw [ite_eq_left (by decide : (4 : ℕ) ≠ 1), ite_eq_left (by decide : 3 ≠ 0)]
    rw [← NNReal.coe_lt_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      show -(16 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -128 by norm_num]
    linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ (648 + 54) * 2),
      (by norm_num : ((648 + 54) * 2 : ℝ) * (1 / 2 : ℝ) ^ 128 < 1)]
  exact ⟨hact, by omega, hbr, hpbs⟩

-- W1b (Exact `= 1` half-modulus shift failure under non-binary secrets `![2, -1, 1]` /
-- `![1, 2, -1]`, non-power-of-two `d = 6`, `B_r = 4`, even `q = 2 ^ 18`, and active `±1` errors).
private example :
    let sLaw : PMF (Fin 3 → ℤ) :=
      (PMF.uniformOfFintype Bool).map fun flag => if flag then ![2, -1, 1] else ![1, 2, -1]
    let eInLaw : PMF ℤ := (PMF.uniformOfFintype Bool).map fun x => if x then 1 else -1
    let coin (x : Bool) : ℤ := if x then 1 else -1
    let bkLaw : Fin 3 → Fin 2 → Fin (4 - 1) →
        PMF ((Fin 9 → Negacyclic ℤ 6) × (Fin 9 → Negacyclic ℤ 6)) :=
      fun _ _ _ =>
        (Probability.PMF.pi fun _ : RGSWCoeffIdx 6 9 => PMF.uniformOfFintype Bool).map fun ω =>
          (rgswErrPoly₀ coin ω, rgswErrPoly₁ coin ω)
    let kskLaw := (Probability.PMF.pi fun _ : Fin 6 × Fin 9 => PMF.uniformOfFintype Bool).map
      fun ω j c => coin (ω (j, c))
    (apPBSFailureGame 2 2 sLaw (PMF.uniformOfFintype (Negacyclic (ZMod fhewNWitQ) 6))
      (eInLaw.map (· + ((fhewNWitQ / 2 : ℕ) : ℤ))) bkLaw kskLaw fhewNWitLUT 3
      (3 : ZMod 4)).succProbability = 1 := by
  intro sLaw eInLaw coin bkLaw kskLaw
  exact succProbability_apPBSFailureGame_shift_eq_one 2 2 4 1 1 1 sLaw _ eInLaw bkLaw kskLaw
    (fun _ => by norm_num) (fun _ => by norm_num [fhewNWitQ]) (fun _ => by norm_num [fhewNWitQ])
    (fun _ s hs => by
      obtain ⟨flag, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
      cases flag <;> decide)
    (fun e he => by
      obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      cases x <;> decide)
    (fun _ _ _ _ err herr c idx => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
      constructor
      · rw [coeffs_rgswErrPoly₀]
        cases ω ⟨false, c, idx⟩ <;> decide
      · rw [coeffs_rgswErrPoly₁]
        cases ω ⟨true, c, idx⟩ <;> decide)
    (fun _ err herr j c => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
      dsimp only
      cases ω (j, c) <;> decide)
    fhewNWitLUT isNegLUT_fhewNWitLUT 3 (3 : ZMod 4) (by decide) (by decide)
    (fun δ hδ => fhewNWitLUT_flat δ (hδ.trans_lt (by
      rw [show ((3 : ZMod 12).val : ℚ) = 3 by decide]
      norm_num [fhewNWitQ])))
    (by simp [apPBSNoiseBound, pbsNoiseBound, fhewNWitQ])

-- Negative witness for `apBlindRotateFailureGame`: deterministic unit error on `bodyPart`
-- exceeds `B_out = 0` with probability `1` regardless of the random masks `(a₀, a₁)`.
private example :
    (apBlindRotateFailureGame (n := 1) (d := 1) (q := 17) (ℓ := 1) (B_r := 2) (r := 1)
      5 0 ![1] 0 1 (PMF.pure ![0]) (PMF.pure 0)
      (fun _ _ _ => PMF.pure (fun _ => 0, fun _ => 1))).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold apBlindRotateFailureGame apBootKeyLaw
  dsimp only [Bind.bind, Monad.toBind, PMF.instMonad]
  rw [PMF.pure_bind, PMF.pure_bind, PMF.bind_map]
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le _ _
    (fun keys => ∃ a₀ a₁, keys 0 0 0 =
      rgswEncrypt 5 0 1 a₀ a₁ (fun _ => 0) (fun _ => 1))
    {false} (δ := 0) (err := 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun keys hk => by
      have h0 := (PMF.mem_support_piFin_iff _ _).mp hk 0
      have h1 := (PMF.mem_support_piFin_iff _ _).mp h0 0
      have h2 := (PMF.mem_support_piFin_iff _ _).mp h1 0
      rw [PMF.mem_support_bind_iff] at h2
      obtain ⟨a₀, _, h2⟩ := h2
      rw [PMF.mem_support_bind_iff] at h2
      obtain ⟨a₁, _, h2⟩ := h2
      refine ⟨a₀, a₁, ?_⟩
      simpa [PMF.pure_bind, PMF.mem_support_pure_iff, negacyclicMonomial_zero] using h2)
    fun keys ⟨a₀, a₁, hkey⟩ => by
      dsimp only [Function.comp_apply]
      rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
      have hne : ∃ idx : Fin 1, ((0 : ℕ) : ℤ) <
          |(centerLiftPoly ((apBlindRotate 5 ⟨keys⟩ ![1] 0 1).phase 0 -
            negacyclicMonomial (2 * 1 - (0 - (![1] : Fin 1 → ZMod 2) ⬝ᵥ ![0]).val) * 1)).coeffs
            idx| := by
        refine ⟨0, ?_⟩
        have hmon : negacyclicMonomial (R := ZMod 17) (d := 1) 2 = 1 := by
          ext i
          fin_cases i
          decide
        have hstep : apBlindRotate 5 ⟨keys⟩ ![1] 0 1 =
            rgswExternalProduct 5 1 (rgswEncrypt 5 0 1 a₀ a₁ (fun _ => 0) (fun _ => 1)) ⟨0, 1⟩ := by
          simp only [apBlindRotate, apBlindRotateAcc, Fin.foldl_succ_last, Fin.foldl_zero,
            Fin.last_zero, Matrix.cons_val_zero, Radix.digit_eq_div_pow_mod, Fin.val_zero,
            pow_zero, Nat.div_one, show (1 : ZMod 2).val = 1 by decide,
            show (1 : ℕ) % 2 = 1 by decide, show (0 < 1 ∧ 1 < 2) by decide,
            materializeCiphertext_eq, Ciphertext.mulConst, mul_zero,
            show (2 * 1 - (0 : ZMod 2).val) = 2 by decide, hmon, mul_one]
          rw [dite_eq_left (by decide), show (⟨1 - 1, _⟩ : Fin (2 - 1)) = 0 from rfl, hkey]
        have hph := phase_rgswExternalProduct 5 1 (by decide : 17 ≤ 2 ^ (1 * 5)) 0 1 _
          (fun _ => 0) (fun _ => 1) (isRGSW_rgswEncrypt 5 0 1 a₀ a₁ _ _) ⟨0, 1⟩
        have hval : (centerLiftPoly ((apBlindRotate 5 ⟨keys⟩ ![1] 0 1).phase 0 -
            negacyclicMonomial (2 * 1 - (0 - (![1] : Fin 1 → ZMod 2) ⬝ᵥ ![0]).val) * 1)).coeffs
            0 = 1 := by
          rw [hstep, hph, show (2 * 1 - (0 - (![1] : Fin 1 → ZMod 2) ⬝ᵥ ![0]).val) = 2 by decide,
            hmon]
          simp only [Ciphertext.phase, mul_zero, one_mul, rgswExtNoise, dotProduct,
            Fin.sum_univ_one, zero_add, mul_one, coeffs_centerLiftPoly]
          decide
        rw [hval]
        decide
      rw [decide_eq_true hne]
      simp).trans_eq (by simp)

-- W2 (Boundary witnesses: `n = 0` for `apBlindRotateFailureGame`, `n = 2, r = 0, B_r = 0` at
-- `p = 1` and `n = 0, r = 0, B_r = 0` at `p = 4` for `apPBSFailureGame`, all with `σ = 0` / zero
-- tails; `σ = 0` is hypothesis-dischargeability only, not bound strength).
private example :
    (apBlindRotateFailureGame (n := 0) (d := 6) (q := 17) (ℓ := 0) (B_r := 0) (r := 0)
      0 0 Fin.elim0 0 0 (PMF.pure Fin.elim0) (PMF.pure 0) (fun i => i.elim0)).succProbability ≤
      0 ∧
    (apPBSFailureGame (n := 2) (d := 6) (q := 2 ^ 16) (ℓ_br := 0) (ℓ_ks := 0) (B_r := 0) (r := 0)
      (p := 1) 0 0 (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (fun _ => Fin.elim0) (PMF.pure 0)
      (fun _ => 0) 0 0).succProbability ≤ 0 ∧
    (apPBSFailureGame (n := 0) (d := 6) (q := 2 ^ 16) (ℓ_br := 0) (ℓ_ks := 0) (B_r := 0) (r := 0)
      (p := 4) 0 0 (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure 0) (fun i => i.elim0) (PMF.pure 0)
      (fun x => if x.val < 6 then ((3 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
        else ((1 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))) 3 (3 : ZMod 4)).succProbability ≤ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := succProbability_apBlindRotateFailureGame_le_of_subgaussian
      (n := 0) (d := 6) (q := 17) (ℓ := 0) (B_r := 0) (r := 0) (Ω_bk := Bool)
      0 0 0 Fin.elim0 0 0 (PMF.pure Fin.elim0) (PMF.pure 0)
      (fun x => if x then 1 else -1) (fun i => i.elim0) 0
      (fun _ i => i.elim0)
      (fun ⟨i, _⟩ => i.elim0) (fun _ h => (h (by simp [apActiveDigits])).elim)
      (fun _ h => (h (by simp [apActiveDigits])).elim) (by simp [apActiveDigits])
    have heq : (fun (i : Fin 0) (j : Fin 0) (u : Fin (0 - 1)) =>
        (Probability.PMF.pi (Fin.elim0 (α := Fin 0 → Fin (0 - 1) → RGSWCoeffIdx 6 0 → PMF Bool)
          i j u)).map fun ω =>
          (rgswErrPoly₀ (fun x : Bool => if x then 1 else -1) ω,
            rgswErrPoly₁ (fun x : Bool => if x then 1 else -1) ω)) =
        fun (i : Fin 0) => i.elim0 := funext fun i => i.elim0
    rw [heq] at h
    exact h.trans (by simp [apActiveDigits])
  · exact (succProbability_apPBSFailureGame_le
      (n := 2) (d := 6) (q := 2 ^ 16) (ℓ_br := 0) (ℓ_ks := 0) (B_r := 0) (r := 0) (p := 1)
      0 0 0 0 0 0 (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (fun _ => Fin.elim0) (PMF.pure 0)
      (fun _ => 0) 0 0 0 0 0 0
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim)).trans (by simp)
  · exact (succProbability_apPBSFailureGame_le
      (n := 0) (d := 6) (q := 2 ^ 16) (ℓ_br := 0) (ℓ_ks := 0) (B_r := 0) (r := 0) (p := 4)
      0 0 0 0 0 0 (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure 0) (fun i => i.elim0) (PMF.pure 0)
      (fun x => if x.val < 6 then ((3 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
        else ((1 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))) 3 (3 : ZMod 4) 1 0 0 0
      (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
      (fun _ x => by fin_cases x <;> decide)
      (fun _ δ hδ => by
        rw [show ((3 : ZMod 12).val : ℚ) = 3 by decide] at hδ
        have ⟨h1, h2⟩ := abs_le.mp (show |(δ : ℚ)| ≤ 3 / 4 by
          norm_num at hδ
          linarith)
        have h0 : δ = 0 := by
          by_contra hc
          rcases lt_or_gt_of_ne hc with hlt | hgt
          · linarith [show (δ : ℚ) ≤ -1 by exact_mod_cast (by omega : δ ≤ -1)]
          · linarith [show (1 : ℚ) ≤ δ by exact_mod_cast (by omega : 1 ≤ δ)]
        subst h0
        simp)
      (fun _ => by decide) (fun _ => by simp [apPBSNoiseBound])
      (fun _ h => (h rfl).elim) (fun _ => by simp)
      (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)).trans (by simp)

end Cslib.Crypto.RLWE.TFHE
