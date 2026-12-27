/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BSGSLinear
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games for Multi-Key Packed BSGS Linear Transforms

Extends `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinear.lean` with probabilistic
1-round smudged decoding-error games, tail union bounds, sub-Gaussian exponential tail corollaries,
and exact `= 1` failure-sharpness theorems under input-noise shifts for multi-key BGV, BFV, and
CKKS baby-step / giant-step (BSGS) diagonal linear transforms (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [Hoeffding1963], [SmartVercauteren2014], [Vershynin2018]):

1. **Shift-`0`-skipping BSGS rotation-key laws (`mkBsgsBabyKeysLaw`, `mkBsgsGiantKeysLaw`)**:
   samples `mkAutKeysLaw` independently via `Probability.PMF.pi` only at nonzero baby steps
   `1 ≤ j < n₁` (`g = Nat.powMod 5 j (2 * 2 ^ m)`) and nonzero giant steps `1 ≤ i < n₂`
   (`g = Nat.powMod 5 (i * n₁) (2 * 2 ^ m)`), filling shift `0` with `PMF.pure fun _ => ⟨fun _ =>
   ⟨0, 0⟩⟩` so no phantom tail term is charged at `j = 0` or `i = 0`.
2. **Multi-key BGV BSGS decoding-error game (`mkBsgsBGVDecodeErrorGame`)**: short-circuits to
   `PMF.pure false` only when `t = 1` (subsingleton `ZMod 1`); executes honestly for all `n` (incl.
   `n = 0`), `m` (incl. `m = 0`), `t ≠ 1` (incl. `t = 0`), `n₁`, and `n₂`. Tests whether
   `bgvDecrypt` after `mkBsgsDiag` differs from `bsgsPoly (fun i j => castPoly (diagPt i j)) m_in`.
3. **Multi-key BFV BSGS decoding-error game (`mkBsgsBFVDecodeErrorGame`)**: short-circuits to
   `PMF.pure false` only when `t = 1`; integer-modulus counterpart using
   `BFV.delta q t • BFV.plainLift m_in + e` and `bfvDecrypt`.
4. **Multi-key CKKS BSGS decoding-error game (`mkBsgsCKKSDecodeErrorGame`)**: short-circuits to
   `PMF.pure false` only when `m = 0` (empty `Fin (2 ^ 0 / 2)`); executes honestly for `n = 0` and
   tests whether some slot `r : Fin (2 ^ m / 2)` of `mkCKKSDecrypt` after `mkBsgsDiag` exceeds
   `ε` from `M.mulVec z r`.

## Scope

* Reuses `mkBsgsDiag`, `mkBsgsKsNoiseBound`, and `mkBsgsDiag_ckksDecrypt_error_le` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinear.lean`, `bgvDecrypt_correct` and
  `bfvDecrypt_correct_int`, `mkAutKeysLaw`, `toOuterMeasure_mkAutKeyTable_bad_le`, and
  `toOuterMeasure_mkSingleEnc_bind_le` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Noise.lean`,
  `RLWE.toOuterMeasure_polyOfCoeffLaw_le` / `RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le` from
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`,
  `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Noise.lean`,
  `BGV.phase_encrypt_add_shift`, and `BFV.phase_encrypt_add_shift`.
* All decoding-error games leave `secretLaw` unconstrained and take `[NeZero q]` because
  `PMF.uniformOfFintype` requires a finite carrier on `ZMod q`. Games are `noncomputable` `PMF`s
  over fixed non-adaptive parameters (`diagPt`, `m_in` / `v_msg`, `z`) with no PPT witness.
  Active tail and sub-Gaussian hypotheses are sharply guarded: `ht : t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 →
  0 < t` in BGV/BFV (so `t = 0` is excluded when `t ≠ 1 ∧ n₁ ≠ 0 ∧ n₂ ≠ 0`), `n ≠ 0 →` on
  `hq_decomp` / `hδb` / `hδg` (incl. `shift_eq_one`), `n₁ ≠ 0 → n₂ ≠ 0 →` on `hδe`, and `q ≠ 1 →`
  on error-law / sub-Gaussian hypotheses (and on CKKS `hdiag_bd` alongside `n ≠ 0 →`) because
  `ZMod 1` is a `Subsingleton`, making all error laws inert for every `ℓ` at `q = 1` (while `2 ≤ q
  ≤ 2 ^ (ℓ * b)` derives `ℓ ≠ 0` whenever `q ≠ 1` and `n ≠ 0 ∧ (1 < n₁ ∨ 1 < n₂)`). BGV/BFV `ht`,
  `hdiag_bd`, and `hdec` remain unguarded at `q = 1` so `B_diag = 0` is forced, and BGV/BFV
  `_shift_eq_one` already force `2 ≤ q` from `hneq`, `hdiag_bd`, and `hdec`. No theorem assumes
  `[Fact t.Prime]`. Sub-Gaussian parameters `σ_* : ℝ≥0` take no positivity hypothesis, allowing
  `σ_* = 0` (where Lean's division yields `exp 0 = 1`, giving per-coordinate tail `2`).
* All runtime and complexity properties follow
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinear.lean`; no asymptotic runtime
  claim or computational RLWE security proof is made. Cross-row slot swaps, RNS decompositions,
  hoisting, and adaptive multi-query games are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkBsgsBabyKeysLaw`: shift-`0`-skipping sampling law for `n₁`
  multi-key baby-step rotation keys.
* `Cslib.Crypto.RLWE.MultiKey.mkBsgsGiantKeysLaw`: shift-`0`-skipping sampling law for `n₂`
  multi-key giant-step rotation keys.
* `Cslib.Crypto.RLWE.MultiKey.mkBsgsBGVDecodeErrorGame`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsBFVDecodeErrorGame`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsCKKSDecodeErrorGame`: 1-round smudged decoding-error games
  for multi-key BGV, BFV, and CKKS `mkBsgsDiag`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBsgsBGVDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBsgsBGVDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBsgsBGVDecodeErrorGame_shift_eq_one`: BGV tail
  union bound, sub-Gaussian specialization, and exact `= 1` shift-failure sharpness.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBsgsBFVDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBsgsBFVDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBsgsBFVDecodeErrorGame_shift_eq_one`: BFV tail
  union bound, sub-Gaussian specialization, and exact `= 1` shift-failure sharpness.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBsgsCKKSDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBsgsCKKSDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkBsgsCKKSDecodeErrorGame_shift_eq_one`: CKKS tail
  union bound, sub-Gaussian specialization, and exact `= 1` shift-failure sharpness.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, LNCS 7417, pp. 850–867, Springer, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
  Variables*][Hoeffding1963], Journal of the American Statistical Association 58(301), pp. 13–30,
  1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, 71(1), pp. 57–81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Shift-`0`-Skipping BSGS Rotation-Key Sampling Laws and Tail Peelers -/

/-- Sampling law for `n₁` multi-key baby-step rotation keys at noise scale `η`: uses a zero dummy
table at index `0` (skipped by `mkRotStep`) and independently draws `mkAutKeysLaw` at
`Nat.powMod 5 j.val (2 * 2 ^ m)` for each `1 ≤ j < n₁`. -/
@[expose] noncomputable def mkBsgsBabyKeysLaw {n m q ℓ n₁ : ℕ} [NeZero q] (η b : ℕ)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) :
    PMF (Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ) :=
  Probability.PMF.pi fun j =>
    if h : j.val = 0 then _root_.PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
    else mkAutKeysLaw η b (Nat.powMod 5 j.val (2 * 2 ^ m)) (odd_powMod_five m j.val) s
      (babyErrLaw ⟨j.val - 1, by omega⟩)

/-- Sampling law for `n₂` multi-key giant-step rotation keys at noise scale `η`: uses a zero dummy
table at index `0` (skipped by `mkRotStep`) and independently draws `mkAutKeysLaw` at
`Nat.powMod 5 (i.val * n₁) (2 * 2 ^ m)` for each `1 ≤ i < n₂`. -/
@[expose] noncomputable def mkBsgsGiantKeysLaw {n m q ℓ n₂ : ℕ} [NeZero q] (η b n₁ : ℕ)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) :
    PMF (Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ) :=
  Probability.PMF.pi fun i =>
    if h : i.val = 0 then _root_.PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
    else mkAutKeysLaw η b (Nat.powMod 5 (i.val * n₁) (2 * 2 ^ m))
      (odd_powMod_five m (i.val * n₁)) s (giantErrLaw ⟨i.val - 1, by omega⟩)

private theorem ell_ne_zero_of_q_ne_one {q ℓ b : ℕ} [NeZero q] (hq1 : q ≠ 1)
    (hqd : q ≤ 2 ^ (ℓ * b)) : ℓ ≠ 0 := fun h0 => by
  have hq0 : q ≠ 0 := NeZero.ne q
  simp only [h0, zero_mul, pow_zero] at hqd
  omega

private theorem bsgs_bdiag_zero_of_pos {m n₁ n₂ B_diag k : ℕ}
    (hn₁0 : n₁ ≠ 0) (hn₂0 : n₂ ≠ 0) (hk : 0 < k)
    (hzero : n₂ * n₁ * 2 ^ m * B_diag * k = 0) : B_diag = 0 := by
  by_contra hB
  exact (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hn₂0)
    (Nat.pos_of_ne_zero hn₁0)) (pow_pos two_pos m)) (Nat.pos_of_ne_zero hB)) hk).ne' hzero

private theorem bfv_bdiag_zero_of_q_eq_one {m t n₁ n₂ b ℓ B_ksk B_diag B_e B_sm n : ℕ}
    (ht2 : 2 ≤ t) (hn₁0 : n₁ ≠ 0) (hn₂0 : n₂ ≠ 0)
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_diag * B_e +
        mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + n * B_sm) +
      (1 % t) * (n₂ * n₁ * 2 ^ m * B_diag * (t - 1))) < 1) : B_diag = 0 :=
  bsgs_bdiag_zero_of_pos (m := m) (B_diag := B_diag) hn₁0 hn₂0 (k := t - 1) (by omega)
    (by have h : (1 % t) * (n₂ * n₁ * 2 ^ m * B_diag * (t - 1)) = 0 := by omega
        simpa [Nat.mod_eq_of_lt (by omega : 1 < t)] using h)

private theorem bsgs_eq_zero_of_B_diag_zero {m t n₁ n₂ B_diag : ℕ}
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag) (hB0 : B_diag = 0)
    (x : Negacyclic (ZMod t) (2 ^ m)) :
    bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) x = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    have hd0 : diagPt i j = 0 := Negacyclic.ext (funext fun l =>
      abs_nonpos_iff.mp (by simpa [hB0] using hdiag_bd i j l))
    simp [hd0]

private theorem toOuterMeasure_mkBsgsKeys_bind_le {n m q ℓ K B_ksk : ℕ} [NeZero q]
    (hq1 : q ≠ 1) (η b : ℕ) (hqd : n ≠ 0 → 1 < K → q ≤ 2 ^ (ℓ * b))
    (step : ℕ → ℕ) (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (keyErrLaw : Fin (K - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (ev : Set Bool) (cont : (Fin K → Fin n → KeySwitchKey (2 ^ m) q ℓ) → PMF Bool)
    {δ errRest : ℝ≥0}
    (hδ : n ≠ 0 → 1 < K → ∀ r : Fin (K - 1),
      (keyErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ δ)
    (hgood : ∀ keys, (∃ e : Fin K → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m),
      (∀ idx : Fin K, idx.val ≠ 0 → ∀ p,
        IsKSK b (s p) (galoisAutomorph (5 ^ step idx.val) (Odd.pow odd_five) (s p))
          (keys idx p) fun k => (η : ℤ) • e idx p k) ∧
      ∀ idx : Fin K, idx.val ≠ 0 → ∀ p k l, |(e idx p k).coeffs l| ≤ (B_ksk : ℤ)) →
      (cont keys).toOuterMeasure ev ≤ errRest) :
    ((Probability.PMF.pi fun idx : Fin K =>
      if h : idx.val = 0 then _root_.PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
      else mkAutKeysLaw η b (Nat.powMod 5 (step idx.val) (2 * 2 ^ m))
        (odd_powMod_five m (step idx.val)) s (keyErrLaw ⟨idx.val - 1, by omega⟩)).bind
      cont).toOuterMeasure ev ≤
      (((if n ≠ 0 ∧ 1 < K then ((K - 1 : ℕ) : ℝ≥0) * δ else 0) + errRest : ℝ≥0) : ℝ≥0∞) := by
  let goodKey (idx : Fin K) (rk : Fin n → KeySwitchKey (2 ^ m) q ℓ) : Prop :=
    idx.val ≠ 0 → ∃ e : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m),
      (∀ p, IsKSK b (s p) (galoisAutomorph (5 ^ step idx.val) (Odd.pow odd_five) (s p))
        (rk p) fun k => (η : ℤ) • e p k) ∧
      ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)
  let laws (idx : Fin K) : PMF (Fin n → KeySwitchKey (2 ^ m) q ℓ) :=
    if h : idx.val = 0 then _root_.PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
    else mkAutKeysLaw η b (Nat.powMod 5 (step idx.val) (2 * 2 ^ m))
      (odd_powMod_five m (step idx.val)) s (keyErrLaw ⟨idx.val - 1, by omega⟩)
  rw [ENNReal.coe_add]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le (Probability.PMF.pi laws) cont
    {keys | ∀ idx, goodKey idx (keys idx)} ev (errRest : ℝ≥0∞) fun keys _ hkeys =>
      hgood keys ⟨fun idx => if h : idx.val = 0 then fun _ _ => 0 else (hkeys idx h).choose,
        fun idx hidx p => by simpa only [hidx, ↓reduceDIte] using (hkeys idx hidx).choose_spec.1 p,
        fun idx hidx p k l => by
          simpa only [hidx, ↓reduceDIte] using (hkeys idx hidx).choose_spec.2 p k l⟩).trans
    (add_le_add ?_ le_rfl)
  refine (MeasureTheory.OuterMeasure.mono _ (fun _ h => not_forall.mp h)).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le laws fun idx => {rk | ¬ goodKey idx rk}).trans ?_)
  have hterm (idx : Fin K) : (laws idx).toOuterMeasure {rk | ¬ goodKey idx rk} ≤
      if idx.val = 0 then 0 else ((if n = 0 then 0 else δ : ℝ≥0) : ℝ≥0∞) := by
    by_cases h0 : idx.val = 0
    · simp only [laws, h0, ↓reduceDIte, ↓reduceIte, PMF.toOuterMeasure_pure_apply]
      rw [ite_eq_right (fun hb => hb fun hne => absurd h0 hne)]
    · have hlt : 1 < K := by omega
      simp only [laws, h0, ↓reduceDIte, ↓reduceIte]
      have hbad := toOuterMeasure_mkAutKeyTable_bad_le (B_rot := B_ksk) η b
        (Nat.powMod 5 (step idx.val) (2 * 2 ^ m)) (odd_powMod_five m (step idx.val)) s
        (keyErrLaw ⟨idx.val - 1, by omega⟩) fun hn _ => hδ hn hlt ⟨idx.val - 1, by omega⟩
      have hsubk : {rk | ¬ goodKey idx rk} ⊆
          {rk | ¬ ∃ e : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m),
            (∀ p, IsKSK b (s p) (galoisAutomorph (Nat.powMod 5 (step idx.val) (2 * 2 ^ m))
              (odd_powMod_five m (step idx.val)) (s p)) (rk p) fun k => (η : ℤ) • e p k) ∧
            ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} := fun rk hrk he =>
        hrk fun _ => by simpa only [galoisAutomorph_powMod_five] using he
      by_cases hn0 : n = 0
      · simp only [hn0, true_or, ↓reduceIte, ENNReal.coe_zero] at hbad ⊢
        exact (MeasureTheory.OuterMeasure.mono _ hsubk).trans hbad
      · have hℓ0 := ell_ne_zero_of_q_ne_one hq1 (hqd hn0 hlt)
        simp only [hn0, hℓ0, or_self, ↓reduceIte] at hbad ⊢
        exact (MeasureTheory.OuterMeasure.mono _ hsubk).trans hbad
  refine (Finset.sum_le_sum fun idx _ => hterm idx).trans_eq ?_
  by_cases hact : n ≠ 0 ∧ 1 < K
  · simp only [hact.1, ↓reduceIte, show n ≠ 0 ∧ 1 < K from hact]
    rw [sum_ite_val_eq_zero, nsmul_eq_mul]
    simp [hact.1]
  · simp only [hact, ↓reduceIte, ENNReal.coe_zero]
    exact Finset.sum_eq_zero fun idx _ => by
      by_cases h0 : idx.val = 0
      · simp [h0]
      · simp [h0, show n = 0 from not_not.mp fun hn0 => hact ⟨hn0, by omega⟩]

private theorem toOuterMeasure_mkBsgsGame_le {n m q ℓ n₁ n₂ B_ksk B_sm : ℕ} [NeZero q]
    (hq1 : q ≠ 1) (η b : ℕ) (hqd : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (goodE : Negacyclic ℤ (2 ^ m) → Prop)
    (ev : Set Bool) (δ_baby δ_giant δ_e : ℝ≥0)
    (hδb : n ≠ 0 → 1 < n₁ → ∀ r,
      (babyErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ δ_baby)
    (hδg : n ≠ 0 → 1 < n₂ → ∀ r,
      (giantErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ δ_giant)
    (hδe : errLaw.toOuterMeasure {e | ¬ goodE e} ≤ δ_e)
    (pred : (Fin n → Negacyclic (ZMod q) (2 ^ m)) →
      (Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ) →
      (Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ) →
      (Fin n → Negacyclic (ZMod q) (2 ^ m)) → Negacyclic ℤ (2 ^ m) →
      (Fin n → Negacyclic ℤ (2 ^ m)) → Bool)
    (hgood : ∀ s babyKeys giantKeys
      (e_baby : Fin n₁ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
      (e_giant : Fin n₂ → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)) a e e_sm,
      (∀ j : Fin n₁, j.val ≠ 0 → ∀ p,
        IsKSK b (s p) (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (s p))
          (babyKeys j p) fun k => (η : ℤ) • e_baby j p k) →
      (∀ j : Fin n₁, j.val ≠ 0 → ∀ p k l, |(e_baby j p k).coeffs l| ≤ (B_ksk : ℤ)) →
      (∀ i : Fin n₂, i.val ≠ 0 → ∀ p,
        IsKSK b (s p) (galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) (s p))
          (giantKeys i p) fun k => (η : ℤ) • e_giant i p k) →
      (∀ i : Fin n₂, i.val ≠ 0 → ∀ p k l, |(e_giant i p k).coeffs l| ≤ (B_ksk : ℤ)) →
      goodE e → (∀ p l, |(e_sm p).coeffs l| ≤ (B_sm : ℤ)) →
      pred s babyKeys giantKeys a e e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (mkBsgsBabyKeysLaw η b s babyErrLaw).bind fun babyKeys =>
        (mkBsgsGiantKeysLaw η b n₁ s giantErrLaw).bind fun giantKeys =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                _root_.PMF.pure (pred s babyKeys giantKeys a e e_sm)).toOuterMeasure ev ≤
      (((if n ≠ 0 ∧ 1 < n₁ then ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby else 0) +
        ((if n ≠ 0 ∧ 1 < n₂ then ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant else 0) + δ_e) :
        ℝ≥0) : ℝ≥0∞) :=
  Probability.PMF.toOuterMeasure_bind_le secretLaw _ ev fun s =>
    toOuterMeasure_mkBsgsKeys_bind_le (B_ksk := B_ksk) hq1 η b (fun hn h => hqd hn (Or.inl h))
      id s babyErrLaw ev _ hδb fun babyKeys ⟨e_baby, hbk, hbb⟩ =>
    toOuterMeasure_mkBsgsKeys_bind_le (B_ksk := B_ksk) hq1 η b (fun hn h => hqd hn (Or.inr h))
      (· * n₁) s giantErrLaw ev _ hδg fun giantKeys ⟨e_giant, hgk, hgb⟩ =>
    toOuterMeasure_mkSingleEnc_bind_le (B_sm := B_sm) errLaw goodE ev δ_e hδe _
      fun a e e_sm he hsm =>
        hgood s babyKeys giantKeys e_baby e_giant a e e_sm hbk hbb hgk hgb he hsm

private theorem toOuterMeasure_mkBsgsZeroDim_le {n m q ℓ n₁ n₂ B_sm : ℕ} [NeZero q]
    (η b : ℕ) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (pred : (Fin n → Negacyclic (ZMod q) (2 ^ m)) →
      (Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ) →
      (Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ) →
      (Fin n → Negacyclic (ZMod q) (2 ^ m)) → Negacyclic ℤ (2 ^ m) →
      (Fin n → Negacyclic ℤ (2 ^ m)) → Bool)
    (hgood : ∀ s babyKeys giantKeys a e e_sm,
      (∀ p l, |(e_sm p).coeffs l| ≤ (B_sm : ℤ)) →
      pred s babyKeys giantKeys a e e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (mkBsgsBabyKeysLaw η b s babyErrLaw).bind fun babyKeys =>
        (mkBsgsGiantKeysLaw η b n₁ s giantErrLaw).bind fun giantKeys =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                _root_.PMF.pure (pred s babyKeys giantKeys a e e_sm)).toOuterMeasure ev ≤ 0 :=
  Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun babyKeys =>
      Probability.PMF.toOuterMeasure_bind_le _ _ _ fun giantKeys =>
        toOuterMeasure_mkSingleEnc_bind_le (B_sm := B_sm) errLaw (fun _ => True) ev 0
          (by simp) _ fun a e e_sm _ hsm => hgood s babyKeys giantKeys a e e_sm hsm

private theorem bsgs_dims_of_ne_zero {m t n₁ n₂ B_diag : ℕ}
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (x : Negacyclic (ZMod t) (2 ^ m))
    (hneq : bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) x ≠ 0) :
    n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ B_diag ≠ 0 ∧ t ≠ 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h
    exact hneq (by simp [bsgsPoly])
  · subst h
    exact hneq (by simp [bsgsPoly])
  · exact hneq (bsgs_eq_zero_of_B_diag_zero diagPt hdiag_bd h x)
  · subst h
    exact hneq (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _))

private theorem mkCKKSDecrypt_q_eq_one {n d : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (ct : MKCiphertext n d 1) (shares : Fin n → Negacyclic (ZMod 1) d) (r : Fin (d / 2)) :
    mkCKKSDecrypt hd Δ ct shares r = 0 := by
  rw [mkCKKSDecrypt_eq,
    show mkCombine ct shares = 0 from Negacyclic.ext (funext fun _ => Subsingleton.elim _ _),
    show centerLiftPoly (0 : Negacyclic (ZMod 1) d) = 0 from
      Negacyclic.ext (funext fun l => by simp [centerLiftPoly]),
    decode_apply, map_zero, map_zero, Pi.zero_apply, mul_zero]

private theorem mkBsgs_ckks_q_one_bound {n m n₁ n₂ b ℓ B_ksk B_diag B_e B_sm : ℕ}
    (hn : n₂ * n₁ = 2 ^ m / 2)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      embedInt (pow_ne_zero m two_ne_zero) (diagPt i j) r =
        M (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (v : Negacyclic ℤ (2 ^ m)) {Δ M_z E_m B_M : ℝ} (hΔ : 0 < Δ)
    (hBM : ∀ r : Fin (2 ^ m / 2), ∑ c : Fin (2 ^ m / 2), ‖M r c‖ ≤ B_M)
    (z : Fin (2 ^ m / 2) → ℂ) (hMz : ∀ r : Fin (2 ^ m / 2), ‖z r‖ ≤ M_z)
    (hE : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) v r - (Δ : ℂ) * z r‖ ≤ E_m)
    (hnowrap : Δ * (B_M * M_z) + B_M * (E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
      (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) +
      (n : ℝ) * (B_sm : ℝ) < ((1 : ℕ) : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    ‖(0 : ℂ) - M.mulVec z r‖ ≤
      (B_M * (E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) + ((2 ^ m : ℕ) : ℝ) *
        ((mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) + (n : ℝ) * (B_sm : ℝ))) /
        Δ := by
  have hBM0 : 0 ≤ B_M := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hBM r)
  have hnw0 : Δ * (B_M * M_z) + B_M * E_m +
      (mkBsgsKsNoiseBound 0 (2 ^ m) 0 0 0 0 n₁ n₂ : ℝ) + ((0 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) <
      ((1 : ℕ) : ℝ) / 2 := by
    have hnn : 0 ≤ B_M * (((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
        (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) + (n : ℝ) * (B_sm : ℝ) := by
      positivity
    simp only [Nat.cast_one, mkBsgsKsNoiseBound, mkAutomorphNoiseBound, zero_mul, mul_zero,
      Nat.cast_zero, add_zero] at hnowrap ⊢
    change Δ * (B_M * M_z) + B_M * (E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
        (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) +
        (n : ℝ) * (B_sm : ℝ) < 1 / 2 at hnowrap
    linarith
  have hdec := mkBsgsDiag_ckksDecrypt_error_le (n := 0) (q := 1) hn 0 0 0 0 0 hΔ
    (fun h => absurd rfl h) Fin.elim0 (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun _ _ p => p.elim0) (fun _ _ p => p.elim0)
    (fun _ _ p => p.elim0) (fun _ _ p => p.elim0) diagPt (fun h => absurd rfl h) M hM hBM
    ⟨Fin.elim0, castPoly v⟩ v z Fin.elim0 (by simp [MKCiphertext.phase]) hMz hE
    (fun p => p.elim0) hnw0 r
  dsimp only at hdec
  rw [mkCKKSDecrypt_q_eq_one] at hdec
  refine hdec.trans (div_le_div_of_nonneg_right ?_ hΔ.le)
  have hnn : 0 ≤ B_M * (((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) + ((2 ^ m : ℕ) : ℝ) *
      ((mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) + (n : ℝ) * (B_sm : ℝ)) := by
    positivity
  have h0 : mkBsgsKsNoiseBound 0 (2 ^ m) 0 0 0 0 n₁ n₂ = 0 := by
    simp [mkBsgsKsNoiseBound, mkAutomorphNoiseBound]
  rw [h0]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  linarith

/-! ### 2. Multi-Key BGV BSGS Decoding-Error Games -/

/-- Probabilistic 1-round smudged decoding-error `Game` for multi-key BGV `mkBsgsDiag`:
short-circuits to `PMF.pure false` only when `t = 1` (subsingleton `ZMod 1`); executes honestly for
all `n` (incl. `n = 0`), `m` (incl. `m = 0`), `t ≠ 1` (incl. `t = 0`), `n₁`, and `n₂`. Tests
whether `bgvDecrypt` after `mkBsgsDiag` differs from
`bsgsPoly (fun i j => castPoly (diagPt i j)) m_in`. -/
@[expose] noncomputable def mkBsgsBGVDecodeErrorGame {n m t q ℓ n₁ n₂ : ℕ} [NeZero q]
    (b B_sm : ℕ) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (m_in : Negacyclic (ZMod t) (2 ^ m)) : Game :=
  if t = 1 then _root_.PMF.pure false
  else
    secretLaw.bind fun s =>
      (mkBsgsBabyKeysLaw t b s babyErrLaw).bind fun babyKeys =>
        (mkBsgsGiantKeysLaw t b n₁ s giantErrLaw).bind fun giantKeys =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                let ct : MKCiphertext n (2 ^ m) q :=
                  ⟨a, (∑ p, a p * s p) + castPoly (centerLiftPoly m_in + (t : ℤ) • e)⟩
                let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
                _root_.PMF.pure (decide (bgvDecrypt t ct'
                    (fun p => mkPartial t ct' p (s p) (e_sm p)) ≠
                  bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) m_in))

/-- Guarded tail union bound for `mkBsgsBGVDecodeErrorGame`: collapses to `0` at `t = 1` or `q = 1`;
for `t ≠ 1 ∧ q ≠ 1`, executes honestly on `n = 0`, `m = 0`, and `n₁ = 0 ∨ n₂ = 0`, charging
`(n₁ - 1) * δ_baby` only when `n ≠ 0 ∧ n₂ ≠ 0 ∧ 1 < n₁`, `(n₂ - 1) * δ_giant` only when
`n ≠ 0 ∧ n₁ ≠ 0 ∧ 1 < n₂`, and `δ_e` only when `n₁ ≠ 0 ∧ n₂ ≠ 0`. -/
theorem succProbability_mkBsgsBGVDecodeErrorGame_le {n m t q ℓ n₁ n₂ b B_ksk B_diag B_e B_sm : ℕ}
    [NeZero q] (ht : t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < t)
    (hq_decomp : t ≠ 1 → n ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : t ≠ 1 → ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hdec : t ≠ 1 →
      2 * (n₂ * n₁ * 2 ^ m * B_diag * (t / 2 + t * B_e) +
        t * mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + t * n * B_sm) < q)
    {δ_baby δ_giant δ_e : ℝ≥0}
    (hδb : t ≠ 1 → q ≠ 1 → n ≠ 0 → n₂ ≠ 0 → 1 < n₁ → ∀ r,
      (babyErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ δ_baby)
    (hδg : t ≠ 1 → q ≠ 1 → n ≠ 0 → n₁ ≠ 0 → 1 < n₂ → ∀ r,
      (giantErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ δ_giant)
    (hδe : t ≠ 1 → q ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkBsgsBGVDecodeErrorGame b B_sm secretLaw babyErrLaw giantErrLaw errLaw diagPt
      m_in).succProbability ≤
      if t = 1 ∨ q = 1 then 0 else
        (if n ≠ 0 ∧ n₂ ≠ 0 ∧ 1 < n₁ then ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby else 0) +
        (if n ≠ 0 ∧ n₁ ≠ 0 ∧ 1 < n₂ then ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant else 0) +
        (if n₁ ≠ 0 ∧ n₂ ≠ 0 then δ_e else 0) := by
  by_cases ht1 : t = 1
  · simp [mkBsgsBGVDecodeErrorGame, ht1, Game.succProbability_pure_false]
  simp only [mkBsgsBGVDecodeErrorGame, ht1, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases h12 : n₁ = 0 ∨ n₂ = 0
  · refine (toOuterMeasure_mkBsgsZeroDim_le (B_sm := B_sm) t b secretLaw babyErrLaw giantErrLaw
      errLaw {true} _ fun s babyKeys giantKeys a e e_sm hsm => ?_).trans_eq
      (by rcases h12 with rfl | rfl <;> simp)
    have hbd : 2 * (0 + t * n * B_sm) < q := Nat.lt_of_le_of_lt
      (by rcases h12 with rfl | rfl <;> simp) (hdec ht1)
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    rcases h12 with rfl | rfl <;> exact bgvDecrypt_correct (B_v := 0) s _ 0 _ e_sm
      (by simp [mkBsgsDiag, MKCiphertext.phase, materializePoly_eq])
      (by simp [bsgsPoly]) (by simp) hsm hbd
  push Not at h12
  obtain ⟨hn₁0, hn₂0⟩ := h12
  have htpos : 0 < t := ht ht1 hn₁0 hn₂0
  let : NeZero t := ⟨htpos.ne'⟩
  by_cases hq1 : q = 1
  · subst hq1
    have hdec1 := hdec ht1
    have hB0 := bsgs_bdiag_zero_of_pos (m := m) (B_diag := B_diag) hn₁0 hn₂0
      (k := t / 2 + t * B_e) (Nat.add_pos_left (Nat.div_pos (by omega) two_pos) _) (by omega)
    refine (toOuterMeasure_mkBsgsZeroDim_le (B_sm := B_sm) t b secretLaw babyErrLaw giantErrLaw
      errLaw {true} _ fun _ _ _ _ _ e_sm hsm => ?_).trans_eq (by simp)
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact bgvDecrypt_correct (B_v := 0) _ _ 0 _ e_sm
      (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _))
      (by rw [map_zero, bsgs_eq_zero_of_B_diag_zero diagPt (hdiag_bd ht1) hB0]) (by simp) hsm
      (by omega)
  refine (toOuterMeasure_mkBsgsGame_le (B_ksk := B_ksk) (B_sm := B_sm) hq1 t b
    (fun hn => hq_decomp ht1 hn hn₁0 hn₂0) secretLaw babyErrLaw giantErrLaw errLaw
    (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {true} δ_baby δ_giant δ_e
    (fun hn => hδb ht1 hq1 hn hn₂0) (fun hn => hδg ht1 hq1 hn hn₁0) (hδe ht1 hq1 hn₁0 hn₂0) _
    fun s babyKeys giantKeys e_baby e_giant a e e_sm hbk hbb hgk hgb he hsm => ?_).trans_eq
    (by simp [hq1, hn₁0, hn₂0, add_assoc])
  let ct : MKCiphertext n (2 ^ m) q :=
    ⟨a, (∑ p, a p * s p) + castPoly (centerLiftPoly m_in + (t : ℤ) • e)⟩
  let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkBsgsDiag_phase_and_noise_le b ℓ t B_ksk B_diag
    (fun _ _ _ _ => Nat.pos_of_ne_zero (NeZero.ne q)) (fun hn => hq_decomp ht1 hn)
    s babyKeys giantKeys e_baby e_giant (fun _ => hbk) (fun _ => hgk)
    (fun _ => hbb) (fun _ => hgb) diagPt (fun _ i j _ => hdiag_bd ht1 i j) ct
    (centerLiftPoly m_in + (t : ℤ) • e) (fun _ _ => by simp [ct, MKCiphertext.phase])
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
  exact bgvDecrypt_correct s ct'
    (bsgsPoly diagPt (centerLiftPoly m_in + (t : ℤ) • e) + (t : ℤ) • e_ks)
    (bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) m_in) e_sm hph_out
    (by rw [map_add, castPoly_smul_self, add_zero, mapPoly_bsgsPoly, map_add,
          castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (fun l => by
      simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add, Nat.cast_mul]
      exact (abs_add_le _ _).trans (add_le_add
        (SlotBatching.abs_bsgsPoly_le (hdiag_bd ht1) (BGV.abs_encrypt_phase_le m_in he) l)
        (BGV.abs_natSmul_coeffs_le hbd_ks l))) hsm (hdec ht1)

/-- Sub-Gaussian specialization of `succProbability_mkBsgsBGVDecodeErrorGame_le`, allowing
`σ_baby, σ_giant, σ_e = 0` without positivity hypotheses. -/
theorem succProbability_mkBsgsBGVDecodeErrorGame_le_of_subgaussian
    {n m t q ℓ n₁ n₂ b B_ksk B_diag B_e B_sm : ℕ} [NeZero q]
    {Ω_baby Ω_giant Ω_e : Type*}
    [Finite Ω_baby] [Finite Ω_giant] [Finite Ω_e]
    [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (ht : t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < t)
    (hq_decomp : t ≠ 1 → n ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_baby : Ω_baby → ℤ)
    (μ_baby : Fin (n₁ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_baby) (σ_baby : ℝ≥0)
    (hsub_baby : t ≠ 1 → q ≠ 1 → n ≠ 0 → n₂ ≠ 0 → 1 < n₁ → ∀ r pkl,
      HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby r pkl).toMeasure)
    (val_giant : Ω_giant → ℤ)
    (μ_giant : Fin (n₂ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_giant) (σ_giant : ℝ≥0)
    (hsub_giant : t ≠ 1 → q ≠ 1 → n ≠ 0 → n₁ ≠ 0 → 1 < n₂ → ∀ r pkl,
      HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant r pkl).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : t ≠ 1 → q ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : t ≠ 1 → ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hdec : t ≠ 1 →
      2 * (n₂ * n₁ * 2 ^ m * B_diag * (t / 2 + t * B_e) +
        t * mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + t * n * B_sm) < q) :
    let tail (c B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (mkBsgsBGVDecodeErrorGame b B_sm secretLaw
      (fun r => (Probability.PMF.pi (μ_baby r)).map fun ω p k =>
        Negacyclic.ofCoeffs fun l => val_baby (ω ((p, k), l)))
      (fun r => (Probability.PMF.pi (μ_giant r)).map fun ω p k =>
        Negacyclic.ofCoeffs fun l => val_giant (ω ((p, k), l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      diagPt m_in).succProbability ≤
      if t = 1 ∨ q = 1 then 0 else
        (if n ≠ 0 ∧ n₂ ≠ 0 ∧ 1 < n₁ then
          ((n₁ - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_ksk σ_baby else 0) +
        (if n ≠ 0 ∧ n₁ ≠ 0 ∧ 1 < n₂ then
          ((n₂ - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_ksk σ_giant else 0) +
        (if n₁ ≠ 0 ∧ n₂ ≠ 0 then tail (2 ^ m) B_e σ_e else 0) :=
  succProbability_mkBsgsBGVDecodeErrorGame_le ht hq_decomp secretLaw _ _ _ diagPt
    hdiag_bd m_in hdec
    (fun ht1 hq1 hn0 hn₂0 h1 r => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_baby r) val_baby σ_baby B_ksk
          (hsub_baby ht1 hq1 hn0 hn₂0 h1 r))
    (fun ht1 hq1 hn0 hn₁0 h1 r => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_giant r) val_giant σ_giant B_ksk
          (hsub_giant ht1 hq1 hn0 hn₁0 h1 r))
    (fun ht1 hq1 hn₁0 hn₂0 =>
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e ht1 hq1 hn₁0 hn₂0))

/-- Exact `= 1` failure sharpness for `mkBsgsBGVDecodeErrorGame` (valid including at `n = 0` and
`m = 0`): shifting `errLaw` by `((q / t : ℕ) : ℤ) • u_sh` (with `‖u_sh‖_∞ ≤ 1`) forces every
supported execution to fail whenever `bsgsPoly (castPoly ∘ diagPt) ((q : ZMod t) • u_sh) ≠ 0`. -/
theorem succProbability_mkBsgsBGVDecodeErrorGame_shift_eq_one
    {n m t q ℓ n₁ n₂ b B_ksk B_diag B_e B_sm : ℕ} [NeZero q]
    (hq_decomp : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (m_in : Negacyclic (ZMod t) (2 ^ m)) (u_sh : Negacyclic ℤ (2 ^ m))
    (hush : ∀ l, |u_sh.coeffs l| ≤ 1)
    (hneq : bsgsPoly (fun i j => castPoly (q := t) (diagPt i j))
      ((q : ZMod t) • castPoly (q := t) u_sh) ≠ 0)
    (hdec : 2 * (n₂ * n₁ * 2 ^ m * B_diag * (t / 2 + t * B_e + q % t) +
      t * mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + t * n * B_sm) < q)
    (hδb : n ≠ 0 → 1 < n₁ → ∀ r,
      (babyErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ 0)
    (hδg : n ≠ 0 → 1 < n₂ → ∀ r,
      (giantErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ (2 ^ m) := ((q / t : ℕ) : ℤ) • u_sh
    (mkBsgsBGVDecodeErrorGame b B_sm secretLaw babyErrLaw giantErrLaw
      (errLaw.map (· + e_shift)) diagPt m_in).succProbability = 1 := by
  obtain ⟨hn₁0, hn₂0, hBd, ht1⟩ := bsgs_dims_of_ne_zero diagPt hdiag_bd _ hneq
  have ht2 : 2 ≤ t := by
    by_contra hle
    have ht0 : t = 0 := by omega
    subst ht0
    have hprod : 1 ≤ n₂ * n₁ * 2 ^ m * B_diag :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hn₂0)
        (Nat.pos_of_ne_zero hn₁0)) (pow_pos two_pos m)) (Nat.pos_of_ne_zero hBd)
    simp only [Nat.zero_div, zero_mul, add_zero, zero_add, Nat.mod_zero] at hdec
    nlinarith
  have hq1 : q ≠ 1 := fun h1 => by
    subst h1
    have hdec1 := hdec
    exact absurd (bsgs_bdiag_zero_of_pos (m := m) hn₁0 hn₂0 (k := t / 2 + t * B_e + 1 % t)
      (Nat.add_pos_left (Nat.add_pos_left (Nat.div_pos ht2 two_pos) _) _) (by omega)) hBd
  let : NeZero t := ⟨by omega⟩
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkBsgsBGVDecodeErrorGame
  simp only [ht1, ↓reduceIte, _root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkBsgsGame_le (B_ksk := B_ksk) (B_sm := B_sm) hq1 t b hq_decomp
    secretLaw babyErrLaw giantErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {false} 0 0 0
    hδb hδg hδe _
    fun s babyKeys giantKeys e_baby e_giant a e e_sm hbk hbb hgk hgb he hsm => ?_).trans_eq
    (by simp)
  obtain ⟨hph0, hmv, hvb⟩ := BGV.phase_encrypt_add_shift (0 : Negacyclic (ZMod q) (2 ^ m)) 0
    e u_sh he hush m_in
  let ct : MKCiphertext n (2 ^ m) q :=
    ⟨a, (∑ p, a p * s p) + castPoly (centerLiftPoly m_in + (t : ℤ) • (e + e_shift))⟩
  let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkBsgsDiag_phase_and_noise_le b ℓ t B_ksk B_diag
    (fun _ _ _ _ => Nat.pos_of_ne_zero (NeZero.ne q)) (fun hn _ _ => hq_decomp hn)
    s babyKeys giantKeys e_baby e_giant (fun _ => hbk) (fun _ => hgk)
    (fun _ => hbb) (fun _ => hgb) diagPt (fun _ i j _ => hdiag_bd i j) ct _ fun _ _ => by
      rw [show ct.phase s = (BGV.encrypt t 0 0 (e + e_shift) m_in).phase 0 by
            simp [ct, MKCiphertext.phase, BGV.phase_encrypt]]
      exact hph0
  have hbgv := bgvDecrypt_correct s ct' _
    (castPoly (q := t) (bsgsPoly diagPt
      (centerLiftPoly m_in + (t : ℤ) • e - ((q % t : ℕ) : ℤ) • u_sh))) e_sm hph_out
    (by rw [map_add, castPoly_smul_self, add_zero])
    (fun l => by
      simp only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add, Nat.cast_mul]
      exact (abs_add_le _ _).trans (add_le_add (SlotBatching.abs_bsgsPoly_le hdiag_bd hvb l)
        (BGV.abs_natSmul_coeffs_le hbd_ks l))) hsm hdec
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  intro heq
  rw [hbgv, mapPoly_bsgsPoly, hmv] at heq
  have hsub : bsgsPoly (fun i j => castPoly (q := t) (diagPt i j))
      (m_in - (q : ZMod t) • castPoly u_sh) =
      bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) m_in -
      bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) ((q : ZMod t) • castPoly u_sh) := by
    simp only [bsgsPoly, map_sub, mul_sub, Finset.sum_sub_distrib]
  exact hneq (sub_eq_self.mp (hsub ▸ heq))

/-! ### 3. Multi-Key BFV BSGS Decoding-Error Games -/

/-- Probabilistic 1-round smudged decoding-error `Game` for multi-key BFV `mkBsgsDiag`:
short-circuits to `PMF.pure false` only when `t = 1`; executes honestly for all `n` (incl. `n = 0`),
`m` (incl. `m = 0`), `t ≠ 1` (incl. `t = 0`), `n₁`, and `n₂`. Tests whether `bfvDecrypt` after
`mkBsgsDiag` differs from `bsgsPoly (fun i j => castPoly (diagPt i j)) m_in`. -/
@[expose] noncomputable def mkBsgsBFVDecodeErrorGame {n m t q ℓ n₁ n₂ : ℕ} [NeZero q]
    (b B_sm : ℕ) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (m_in : Negacyclic (ZMod t) (2 ^ m)) : Game :=
  if t = 1 then _root_.PMF.pure false
  else
    secretLaw.bind fun s =>
      (mkBsgsBabyKeysLaw 1 b s babyErrLaw).bind fun babyKeys =>
        (mkBsgsGiantKeysLaw 1 b n₁ s giantErrLaw).bind fun giantKeys =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                let ct : MKCiphertext n (2 ^ m) q :=
                  ⟨a, (∑ p, a p * s p) +
                    castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + e)⟩
                let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
                _root_.PMF.pure (decide (bfvDecrypt t ct'
                    (fun p => mkPartial 1 ct' p (s p) (e_sm p)) ≠
                  bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) m_in))

/-- Guarded tail union bound for `mkBsgsBFVDecodeErrorGame`: collapses to `0` at `t = 1` or `q = 1`;
for `t ≠ 1 ∧ q ≠ 1`, executes honestly on `n = 0`, `m = 0`, and `n₁ = 0 ∨ n₂ = 0`, charging
`(n₁ - 1) * δ_baby` only when `n ≠ 0 ∧ n₂ ≠ 0 ∧ 1 < n₁`, `(n₂ - 1) * δ_giant` only when
`n ≠ 0 ∧ n₁ ≠ 0 ∧ 1 < n₂`, and `δ_e` only when `n₁ ≠ 0 ∧ n₂ ≠ 0`. -/
theorem succProbability_mkBsgsBFVDecodeErrorGame_le {n m t q ℓ n₁ n₂ b B_ksk B_diag B_e B_sm : ℕ}
    [NeZero q] (ht : t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < t)
    (hq_decomp : t ≠ 1 → n ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : t ≠ 1 → ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hdec : t ≠ 1 →
      2 * (t * (n₂ * n₁ * 2 ^ m * B_diag * B_e +
          mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + n * B_sm) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_diag * (t - 1))) < q)
    {δ_baby δ_giant δ_e : ℝ≥0}
    (hδb : t ≠ 1 → q ≠ 1 → n ≠ 0 → n₂ ≠ 0 → 1 < n₁ → ∀ r,
      (babyErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ δ_baby)
    (hδg : t ≠ 1 → q ≠ 1 → n ≠ 0 → n₁ ≠ 0 → 1 < n₂ → ∀ r,
      (giantErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ δ_giant)
    (hδe : t ≠ 1 → q ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkBsgsBFVDecodeErrorGame b B_sm secretLaw babyErrLaw giantErrLaw errLaw diagPt
      m_in).succProbability ≤
      if t = 1 ∨ q = 1 then 0 else
        (if n ≠ 0 ∧ n₂ ≠ 0 ∧ 1 < n₁ then ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby else 0) +
        (if n ≠ 0 ∧ n₁ ≠ 0 ∧ 1 < n₂ then ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant else 0) +
        (if n₁ ≠ 0 ∧ n₂ ≠ 0 then δ_e else 0) := by
  by_cases ht1 : t = 1
  · simp [mkBsgsBFVDecodeErrorGame, ht1, Game.succProbability_pure_false]
  simp only [mkBsgsBFVDecodeErrorGame, ht1, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases h12 : n₁ = 0 ∨ n₂ = 0
  · refine (toOuterMeasure_mkBsgsZeroDim_le (B_sm := B_sm) 1 b secretLaw babyErrLaw giantErrLaw
      errLaw {true} _ fun s babyKeys giantKeys a e e_sm hsm => ?_).trans_eq
      (by rcases h12 with rfl | rfl <;> simp)
    have hbd : 2 * (t * (0 + n * B_sm) + (q % t) * 0) < q := Nat.lt_of_le_of_lt
      (by rcases h12 with rfl | rfl <;> simp [Nat.mul_le_mul_left]) (hdec ht1)
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    rcases h12 with rfl | rfl <;>
      exact (bfvDecrypt_correct_int (B_m := 0) (B_v := 0) s _ 0 0 e_sm
        (by simp [mkBsgsDiag, MKCiphertext.phase, materializePoly_eq])
        (by simp) (by simp) hsm hbd).trans (by simp [bsgsPoly])
  push Not at h12
  obtain ⟨hn₁0, hn₂0⟩ := h12
  let : NeZero t := ⟨(ht ht1 hn₁0 hn₂0).ne'⟩
  by_cases hq1 : q = 1
  · subst hq1
    have hB0 := bfv_bdiag_zero_of_q_eq_one
      (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne t)) (Ne.symm ht1)) hn₁0 hn₂0 (hdec ht1)
    refine (toOuterMeasure_mkBsgsZeroDim_le (B_sm := B_sm) 1 b secretLaw babyErrLaw giantErrLaw
      errLaw {true} _ fun _ _ _ _ _ e_sm hsm => ?_).trans_eq (by simp)
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact (bfvDecrypt_correct_int (B_m := 0) (B_v := 0) _ _ 0 0 e_sm
      (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)) (by simp) (by simp) hsm
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by
        simp only [zero_add, mul_zero, add_zero]
        exact (Nat.mul_le_mul_left t (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)))
        (hdec ht1))).trans
      ((map_zero _).trans (bsgs_eq_zero_of_B_diag_zero diagPt (hdiag_bd ht1) hB0 m_in).symm)
  refine (toOuterMeasure_mkBsgsGame_le (B_ksk := B_ksk) (B_sm := B_sm) hq1 1 b
    (fun hn => hq_decomp ht1 hn hn₁0 hn₂0) secretLaw babyErrLaw giantErrLaw errLaw
    (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {true} δ_baby δ_giant δ_e
    (fun hn => hδb ht1 hq1 hn hn₂0) (fun hn => hδg ht1 hq1 hn hn₁0) (hδe ht1 hq1 hn₁0 hn₂0) _
    fun s babyKeys giantKeys e_baby e_giant a e e_sm hbk hbb hgk hgb he hsm => ?_).trans_eq
    (by simp [hq1, hn₁0, hn₂0, add_assoc])
  let ct : MKCiphertext n (2 ^ m) q :=
    ⟨a, (∑ p, a p * s p) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + e)⟩
  let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkBsgsDiag_phase_and_noise_le b ℓ 1 B_ksk B_diag
    (fun _ _ _ _ => Nat.pos_of_ne_zero (NeZero.ne q)) (fun hn => hq_decomp ht1 hn)
    s babyKeys giantKeys e_baby e_giant (fun _ => hbk) (fun _ => hgk)
    (fun _ => hbb) (fun _ => hgb) diagPt (fun _ i j _ => hdiag_bd ht1 i j) ct
    ((BFV.delta q t : ℤ) • BFV.plainLift m_in + e) (fun _ _ => by simp [ct, MKCiphertext.phase])
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
  rw [bfvDecrypt_correct_int s ct' (bsgsPoly diagPt (BFV.plainLift m_in))
    (bsgsPoly diagPt e + e_ks) e_sm
    (by
      simpa only [Nat.cast_one, one_smul, bsgsPoly, map_add, map_zsmul, mul_add, mul_smul_comm,
        Finset.sum_add_distrib, Finset.smul_sum, add_assoc] using hph_out)
    (SlotBatching.abs_bsgsPoly_le (hdiag_bd ht1) (BFV.abs_plainLift_le m_in))
    (fun l => by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
        (abs_add_le _ _).trans (add_le_add (SlotBatching.abs_bsgsPoly_le (hdiag_bd ht1) he l)
          (hbd_ks l))) hsm (hdec ht1), mapPoly_bsgsPoly, BFV.castPoly_plainLift]

/-- Sub-Gaussian specialization of `succProbability_mkBsgsBFVDecodeErrorGame_le`, allowing
`σ_baby, σ_giant, σ_e = 0` without positivity hypotheses. -/
theorem succProbability_mkBsgsBFVDecodeErrorGame_le_of_subgaussian
    {n m t q ℓ n₁ n₂ b B_ksk B_diag B_e B_sm : ℕ} [NeZero q]
    {Ω_baby Ω_giant Ω_e : Type*}
    [Finite Ω_baby] [Finite Ω_giant] [Finite Ω_e]
    [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (ht : t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < t)
    (hq_decomp : t ≠ 1 → n ≠ 0 → n₁ ≠ 0 → n₂ ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_baby : Ω_baby → ℤ)
    (μ_baby : Fin (n₁ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_baby) (σ_baby : ℝ≥0)
    (hsub_baby : t ≠ 1 → q ≠ 1 → n ≠ 0 → n₂ ≠ 0 → 1 < n₁ → ∀ r pkl,
      HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby r pkl).toMeasure)
    (val_giant : Ω_giant → ℤ)
    (μ_giant : Fin (n₂ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_giant) (σ_giant : ℝ≥0)
    (hsub_giant : t ≠ 1 → q ≠ 1 → n ≠ 0 → n₁ ≠ 0 → 1 < n₂ → ∀ r pkl,
      HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant r pkl).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : t ≠ 1 → q ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : t ≠ 1 → ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hdec : t ≠ 1 →
      2 * (t * (n₂ * n₁ * 2 ^ m * B_diag * B_e +
          mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + n * B_sm) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_diag * (t - 1))) < q) :
    let tail (c B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (mkBsgsBFVDecodeErrorGame b B_sm secretLaw
      (fun r => (Probability.PMF.pi (μ_baby r)).map fun ω p k =>
        Negacyclic.ofCoeffs fun l => val_baby (ω ((p, k), l)))
      (fun r => (Probability.PMF.pi (μ_giant r)).map fun ω p k =>
        Negacyclic.ofCoeffs fun l => val_giant (ω ((p, k), l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      diagPt m_in).succProbability ≤
      if t = 1 ∨ q = 1 then 0 else
        (if n ≠ 0 ∧ n₂ ≠ 0 ∧ 1 < n₁ then
          ((n₁ - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_ksk σ_baby else 0) +
        (if n ≠ 0 ∧ n₁ ≠ 0 ∧ 1 < n₂ then
          ((n₂ - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_ksk σ_giant else 0) +
        (if n₁ ≠ 0 ∧ n₂ ≠ 0 then tail (2 ^ m) B_e σ_e else 0) :=
  succProbability_mkBsgsBFVDecodeErrorGame_le ht hq_decomp secretLaw _ _ _ diagPt
    hdiag_bd m_in hdec
    (fun ht1 hq1 hn0 hn₂0 h1 r => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_baby r) val_baby σ_baby B_ksk
          (hsub_baby ht1 hq1 hn0 hn₂0 h1 r))
    (fun ht1 hq1 hn0 hn₁0 h1 r => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_giant r) val_giant σ_giant B_ksk
          (hsub_giant ht1 hq1 hn0 hn₁0 h1 r))
    (fun ht1 hq1 hn₁0 hn₂0 =>
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e ht1 hq1 hn₁0 hn₂0))

/-- Exact `= 1` failure sharpness for `mkBsgsBFVDecodeErrorGame` (valid including at `n = 0` and
`m = 0`): shifting `errLaw` by `(BFV.delta q t : ℤ) • BFV.plainLift δm` forces every supported
execution to fail whenever `bsgsPoly (castPoly ∘ diagPt) δm ≠ 0`. -/
theorem succProbability_mkBsgsBFVDecodeErrorGame_shift_eq_one
    {n m t q ℓ n₁ n₂ b B_ksk B_diag B_e B_sm : ℕ} [NeZero t] [NeZero q]
    (hq_decomp : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ B_diag)
    (m_in δm : Negacyclic (ZMod t) (2 ^ m))
    (hneq : bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) δm ≠ 0)
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_diag * (B_e + q % t) +
        mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ + n * B_sm) +
      (q % t) * (n₂ * n₁ * 2 ^ m * B_diag * (t - 1))) < q)
    (hδb : n ≠ 0 → 1 < n₁ → ∀ r,
      (babyErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ 0)
    (hδg : n ≠ 0 → 1 < n₂ → ∀ r,
      (giantErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (mkBsgsBFVDecodeErrorGame b B_sm secretLaw babyErrLaw giantErrLaw
      (errLaw.map (· + e_shift)) diagPt m_in).succProbability = 1 := by
  obtain ⟨hn₁0, hn₂0, hBd, ht1⟩ := bsgs_dims_of_ne_zero diagPt hdiag_bd _ hneq
  have ht2 : 2 ≤ t := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne t)) ht1.symm
  have hq1 : q ≠ 1 := fun h1 => by
    subst h1
    exact absurd (bfv_bdiag_zero_of_q_eq_one ht2 hn₁0 hn₂0 hdec) hBd
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkBsgsBFVDecodeErrorGame
  simp only [ht1, ↓reduceIte, _root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkBsgsGame_le (B_ksk := B_ksk) (B_sm := B_sm) hq1 1 b hq_decomp
    secretLaw babyErrLaw giantErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {false} 0 0 0
    hδb hδg hδe _
    fun s babyKeys giantKeys e_baby e_giant a e e_sm hbk hbb hgk hgb he hsm => ?_).trans_eq
    (by simp)
  obtain ⟨hph0, hvb⟩ := BFV.phase_encrypt_add_shift (0 : Negacyclic (ZMod q) (2 ^ m)) 0
    e he m_in δm
  let ct : MKCiphertext n (2 ^ m) q :=
    ⟨a, (∑ p, a p * s p) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + (e + e_shift))⟩
  let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkBsgsDiag_phase_and_noise_le b ℓ 1 B_ksk B_diag
    (fun _ _ _ _ => Nat.pos_of_ne_zero (NeZero.ne q)) (fun hn _ _ => hq_decomp hn)
    s babyKeys giantKeys e_baby e_giant (fun _ => hbk) (fun _ => hgk)
    (fun _ => hbb) (fun _ => hgb) diagPt (fun _ i j _ => hdiag_bd i j) ct _ fun _ _ => by
      rw [show ct.phase s = (BFV.encrypt t 0 0 (e + e_shift) m_in).phase 0 by
            simp [ct, MKCiphertext.phase, BFV.phase_encrypt]]
      exact hph0
  have hbfv := bfvDecrypt_correct_int s ct' (bsgsPoly diagPt (BFV.plainLift (m_in + δm)))
    (bsgsPoly diagPt (e - ((q % t : ℕ) : ℤ) • BFV.addWrap m_in δm) + e_ks) e_sm
    (by
      have hlin : bsgsPoly diagPt ((BFV.delta q t : ℤ) • BFV.plainLift (m_in + δm) +
            (e - ((q % t : ℕ) : ℤ) • BFV.addWrap m_in δm)) =
          (BFV.delta q t : ℤ) • bsgsPoly diagPt (BFV.plainLift (m_in + δm)) +
          bsgsPoly diagPt (e - ((q % t : ℕ) : ℤ) • BFV.addWrap m_in δm) := by
        simp only [bsgsPoly, map_add, map_zsmul, mul_add, mul_smul_comm, Finset.sum_add_distrib,
          Finset.smul_sum]
      simpa only [Nat.cast_one, one_smul, hlin, add_assoc] using hph_out)
    (SlotBatching.abs_bsgsPoly_le hdiag_bd (BFV.abs_plainLift_le (m_in + δm)))
    (fun l => by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
        (abs_add_le _ _).trans (add_le_add (SlotBatching.abs_bsgsPoly_le hdiag_bd hvb l)
          (hbd_ks l))) hsm hdec
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  intro heq
  rw [hbfv, mapPoly_bsgsPoly, BFV.castPoly_plainLift] at heq
  have hadd : bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) (m_in + δm) =
      bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) m_in +
      bsgsPoly (fun i j => castPoly (q := t) (diagPt i j)) δm := by
    simp only [bsgsPoly, map_add, mul_add, Finset.sum_add_distrib]
  exact hneq (add_eq_left.mp (hadd ▸ heq))

/-! ### 4. Multi-Key CKKS BSGS Decoding-Error Games -/

/-- Probabilistic 1-round smudged approximate decoding-error `Game` for multi-key CKKS
`mkBsgsDiag`: short-circuits to `PMF.pure false` only when `m = 0` (empty `Fin (2 ^ 0 / 2)`);
executes honestly for `n = 0` and tests whether some slot `r` of `mkCKKSDecrypt` after
`mkBsgsDiag` exceeds `ε` from `M.mulVec z r`. -/
@[expose] noncomputable def mkBsgsCKKSDecodeErrorGame {n m q ℓ n₁ n₂ : ℕ} [NeZero q]
    (b B_sm : ℕ) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (v_msg : Negacyclic ℤ (2 ^ m)) (Δ : ℝ) (z : Fin (2 ^ m / 2) → ℂ) (ε : ℝ) : Game :=
  if m = 0 then _root_.PMF.pure false
  else
    secretLaw.bind fun s =>
      (mkBsgsBabyKeysLaw 1 b s babyErrLaw).bind fun babyKeys =>
        (mkBsgsGiantKeysLaw 1 b n₁ s giantErrLaw).bind fun giantKeys =>
          (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
            errLaw.bind fun e =>
              (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                let ct : MKCiphertext n (2 ^ m) q :=
                  ⟨a, (∑ p, a p * s p) + castPoly (v_msg + e)⟩
                let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
                let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
                  (fun p => mkPartial 1 ct' p (s p) (e_sm p))
                _root_.PMF.pure (decide (∃ r : Fin (2 ^ m / 2), ε < ‖dec r - M.mulVec z r‖))

/-- Guarded tail union bound for `mkBsgsCKKSDecodeErrorGame`: collapses to `0` at `m = 0` or
`q = 1`; for `m ≠ 0 ∧ q ≠ 1`, executes honestly at `n = 0`, charging `(n₁ - 1) * δ_baby` only when
`n ≠ 0 ∧ 1 < n₁`, `(n₂ - 1) * δ_giant` only when `n ≠ 0 ∧ 1 < n₂`, and `δ_e` unconditionally. -/
theorem succProbability_mkBsgsCKKSDecodeErrorGame_le {n m q ℓ n₁ n₂ b B_ksk B_diag B_e B_sm : ℕ}
    [NeZero q] (hm_eq : m ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hq_decomp : m ≠ 0 → n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : m ≠ 0 → q ≠ 1 → n ≠ 0 → ∀ i j, j.val ≠ 0 → ∀ l, |(diagPt i j).coeffs l| ≤ B_diag)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ (hn : n₂ * n₁ = 2 ^ m / 2) (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      embedInt (pow_ne_zero m two_ne_zero) (diagPt i j) r =
        M (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (v_msg : Negacyclic ℤ (2 ^ m)) {Δ M_z E_m B_M ε : ℝ} (hΔ : m ≠ 0 → 0 < Δ)
    (hBM : ∀ r : Fin (2 ^ m / 2), ∑ c : Fin (2 ^ m / 2), ‖M r c‖ ≤ B_M)
    (z : Fin (2 ^ m / 2) → ℂ) (hMz : ∀ r : Fin (2 ^ m / 2), ‖z r‖ ≤ M_z)
    (hE : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) v_msg r - (Δ : ℂ) * z r‖ ≤ E_m)
    (hnowrap : m ≠ 0 →
      Δ * (B_M * M_z) + B_M * (E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
        (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hε : m ≠ 0 →
      (B_M * (E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) + ((2 ^ m : ℕ) : ℝ) *
        ((mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) + (n : ℝ) * (B_sm : ℝ))) /
        Δ ≤ ε)
    {δ_baby δ_giant δ_e : ℝ≥0}
    (hδb : m ≠ 0 → q ≠ 1 → n ≠ 0 → 1 < n₁ → ∀ r,
      (babyErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ δ_baby)
    (hδg : m ≠ 0 → q ≠ 1 → n ≠ 0 → 1 < n₂ → ∀ r,
      (giantErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ δ_giant)
    (hδe : m ≠ 0 → q ≠ 1 → errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkBsgsCKKSDecodeErrorGame b B_sm secretLaw babyErrLaw giantErrLaw errLaw diagPt M v_msg Δ z
      ε).succProbability ≤
      if m = 0 ∨ q = 1 then 0 else
        (if n ≠ 0 ∧ 1 < n₁ then ((n₁ - 1 : ℕ) : ℝ≥0) * δ_baby else 0) +
        (if n ≠ 0 ∧ 1 < n₂ then ((n₂ - 1 : ℕ) : ℝ≥0) * δ_giant else 0) + δ_e := by
  by_cases hm0 : m = 0
  · simp [mkBsgsCKKSDecodeErrorGame, hm0, Game.succProbability_pure_false]
  have hn : n₂ * n₁ = 2 ^ m / 2 := hm_eq hm0
  simp only [mkBsgsCKKSDecodeErrorGame, hm0, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hq1 : q = 1
  · subst hq1
    refine (toOuterMeasure_mkBsgsZeroDim_le (B_sm := B_sm) 1 b secretLaw babyErrLaw giantErrLaw
      errLaw {true} _ fun s babyKeys giantKeys a e e_sm _ => ?_).trans_eq (by simp)
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
    intro r
    rw [mkCKKSDecrypt_q_eq_one]
    exact (mkBsgs_ckks_q_one_bound hn diagPt M (hM hn) v_msg (hΔ hm0) hBM z hMz hE (hnowrap hm0)
      r).trans (hε hm0)
  refine (toOuterMeasure_mkBsgsGame_le (B_ksk := B_ksk) (B_sm := B_sm) hq1 1 b (hq_decomp hm0)
    secretLaw babyErrLaw giantErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {true}
    δ_baby δ_giant δ_e (hδb hm0 hq1) (hδg hm0 hq1) (hδe hm0 hq1) _
    fun s babyKeys giantKeys e_baby e_giant a e e_sm hbk hbb hgk hgb he hsm => ?_).trans_eq
    (by simp [hq1, add_assoc])
  have hE' (r : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e) r - (Δ : ℂ) * z r‖ ≤
        E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ) := by
    rw [map_add, Pi.add_apply, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (hE r)
      (norm_embedInt_le (pow_ne_zero m two_ne_zero) e (fun l => by exact_mod_cast he l) r))
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
  exact fun r => (mkBsgsDiag_ckksDecrypt_error_le hn b ℓ B_ksk B_diag B_sm (hΔ hm0)
    (hq_decomp hm0) s babyKeys giantKeys e_baby e_giant
    (fun j hj p => by simpa only [Nat.cast_one, one_smul] using hbk j hj p)
    (fun i hi p => by simpa only [Nat.cast_one, one_smul] using hgk i hi p)
    hbb hgb diagPt (hdiag_bd hm0 hq1) M (hM hn) hBM
    ⟨a, (∑ p, a p * s p) + castPoly (v_msg + e)⟩ (v_msg + e) z e_sm
    (by simp [MKCiphertext.phase]) hMz hE' hsm (hnowrap hm0) r).trans (hε hm0)

/-- Sub-Gaussian specialization of `succProbability_mkBsgsCKKSDecodeErrorGame_le`, allowing
`σ_baby, σ_giant, σ_e = 0` without positivity hypotheses. -/
theorem succProbability_mkBsgsCKKSDecodeErrorGame_le_of_subgaussian
    {n m q ℓ n₁ n₂ b B_ksk B_diag B_e B_sm : ℕ} [NeZero q]
    {Ω_baby Ω_giant Ω_e : Type*}
    [Finite Ω_baby] [Finite Ω_giant] [Finite Ω_e]
    [MeasurableSpace Ω_baby] [MeasurableSingletonClass Ω_baby]
    [MeasurableSpace Ω_giant] [MeasurableSingletonClass Ω_giant]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (hm_eq : m ≠ 0 → n₂ * n₁ = 2 ^ m / 2)
    (hq_decomp : m ≠ 0 → n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_baby : Ω_baby → ℤ)
    (μ_baby : Fin (n₁ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_baby) (σ_baby : ℝ≥0)
    (hsub_baby : m ≠ 0 → q ≠ 1 → n ≠ 0 → 1 < n₁ → ∀ r pkl,
      HasSubgaussianMGF (fun x => (val_baby x : ℝ)) (σ_baby ^ 2) (μ_baby r pkl).toMeasure)
    (val_giant : Ω_giant → ℤ)
    (μ_giant : Fin (n₂ - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_giant) (σ_giant : ℝ≥0)
    (hsub_giant : m ≠ 0 → q ≠ 1 → n ≠ 0 → 1 < n₂ → ∀ r pkl,
      HasSubgaussianMGF (fun x => (val_giant x : ℝ)) (σ_giant ^ 2) (μ_giant r pkl).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : m ≠ 0 → q ≠ 1 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : m ≠ 0 → q ≠ 1 → n ≠ 0 → ∀ i j, j.val ≠ 0 → ∀ l, |(diagPt i j).coeffs l| ≤ B_diag)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ (hn : n₂ * n₁ = 2 ^ m / 2) (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      embedInt (pow_ne_zero m two_ne_zero) (diagPt i j) r =
        M (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (v_msg : Negacyclic ℤ (2 ^ m)) {Δ M_z E_m B_M ε : ℝ} (hΔ : m ≠ 0 → 0 < Δ)
    (hBM : ∀ r : Fin (2 ^ m / 2), ∑ c : Fin (2 ^ m / 2), ‖M r c‖ ≤ B_M)
    (z : Fin (2 ^ m / 2) → ℂ) (hMz : ∀ r : Fin (2 ^ m / 2), ‖z r‖ ≤ M_z)
    (hE : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) v_msg r - (Δ : ℂ) * z r‖ ≤ E_m)
    (hnowrap : m ≠ 0 →
      Δ * (B_M * M_z) + B_M * (E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
        (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hε : m ≠ 0 →
      (B_M * (E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) + ((2 ^ m : ℕ) : ℝ) *
        ((mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) + (n : ℝ) * (B_sm : ℝ))) /
        Δ ≤ ε) :
    let tail (c B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (mkBsgsCKKSDecodeErrorGame b B_sm secretLaw
      (fun r => (Probability.PMF.pi (μ_baby r)).map fun ω p k =>
        Negacyclic.ofCoeffs fun l => val_baby (ω ((p, k), l)))
      (fun r => (Probability.PMF.pi (μ_giant r)).map fun ω p k =>
        Negacyclic.ofCoeffs fun l => val_giant (ω ((p, k), l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      diagPt M v_msg Δ z ε).succProbability ≤
      if m = 0 ∨ q = 1 then 0 else
        (if n ≠ 0 ∧ 1 < n₁ then
          ((n₁ - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_ksk σ_baby else 0) +
        (if n ≠ 0 ∧ 1 < n₂ then
          ((n₂ - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_ksk σ_giant else 0) +
        tail (2 ^ m) B_e σ_e :=
  succProbability_mkBsgsCKKSDecodeErrorGame_le hm_eq hq_decomp secretLaw _ _ _ diagPt hdiag_bd
    M hM v_msg hΔ hBM z hMz hE hnowrap hε
    (fun hm0 hq1 hn0 h1 r => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_baby r) val_baby σ_baby B_ksk
          (hsub_baby hm0 hq1 hn0 h1 r))
    (fun hm0 hq1 hn0 h1 r => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_giant r) val_giant σ_giant B_ksk
          (hsub_giant hm0 hq1 hn0 h1 r))
    (fun hm0 hq1 => RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hm0 hq1))

/-- Exact `= 1` failure sharpness for `mkBsgsCKKSDecodeErrorGame` (valid including at `n = 0` and
`q = 1`): shifting `errLaw` by `e_shift` (so `v_msg + e_shift` approximates `Δ * z'` within `E_m`)
forces every supported sample to fail at slot `r₀` whenever
`ε + E_out / Δ < ‖M.mulVec z' r₀ - M.mulVec z r₀‖`. -/
theorem succProbability_mkBsgsCKKSDecodeErrorGame_shift_eq_one
    {n m q ℓ n₁ n₂ b B_ksk B_diag B_e B_sm : ℕ} [NeZero q] (hn : n₂ * n₁ = 2 ^ m / 2)
    (hq_decomp : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (babyErrLaw : Fin (n₁ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (giantErrLaw : Fin (n₂ - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_bd : q ≠ 1 → n ≠ 0 → ∀ i j, j.val ≠ 0 → ∀ l, |(diagPt i j).coeffs l| ≤ B_diag)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      embedInt (pow_ne_zero m two_ne_zero) (diagPt i j) r =
        M (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩))
    (v_msg e_shift : Negacyclic ℤ (2 ^ m)) {Δ M_z' E_m B_M ε : ℝ} (hΔ : 0 < Δ)
    (hBM : ∀ r : Fin (2 ^ m / 2), ∑ c : Fin (2 ^ m / 2), ‖M r c‖ ≤ B_M)
    (z z' : Fin (2 ^ m / 2) → ℂ) (hMz' : ∀ r : Fin (2 ^ m / 2), ‖z' r‖ ≤ M_z')
    (hE' : ∀ r, ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e_shift) r - (Δ : ℂ) * z' r‖ ≤ E_m)
    (hnowrap : Δ * (B_M * M_z') + B_M * (E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) +
      (mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) +
      (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (r₀ : Fin (2 ^ m / 2))
    (hshift : ε + (B_M * (E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) + ((2 ^ m : ℕ) : ℝ) *
        ((mkBsgsKsNoiseBound n (2 ^ m) b ℓ B_ksk B_diag n₁ n₂ : ℝ) + (n : ℝ) * (B_sm : ℝ))) / Δ <
      ‖M.mulVec z' r₀ - M.mulVec z r₀‖)
    (hδb : q ≠ 1 → n ≠ 0 → 1 < n₁ → ∀ r,
      (babyErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ 0)
    (hδg : q ≠ 1 → n ≠ 0 → 1 < n₂ → ∀ r,
      (giantErrLaw r).toOuterMeasure {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B_ksk : ℤ)} ≤ 0)
    (hδe : q ≠ 1 → errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    (mkBsgsCKKSDecodeErrorGame b B_sm secretLaw babyErrLaw giantErrLaw
      (errLaw.map (· + e_shift)) diagPt M v_msg Δ z ε).succProbability = 1 := by
  have hm0 : m ≠ 0 := fun h0 => by
    subst h0
    exact Nat.not_lt_zero _ r₀.isLt
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkBsgsCKKSDecodeErrorGame
  simp only [hm0, ↓reduceIte, _root_.PMF.bind_map, Function.comp_def]
  by_cases hq1 : q = 1
  · subst hq1
    refine toOuterMeasure_mkBsgsZeroDim_le (B_sm := B_sm) 1 b secretLaw babyErrLaw giantErrLaw
      errLaw {false} _ fun s babyKeys giantKeys a e e_sm _ => ?_
    have hdec := mkBsgs_ckks_q_one_bound hn diagPt M hM (v_msg + e_shift) hΔ hBM z' hMz' hE'
      hnowrap r₀
    have hgt : ε < ‖(0 : ℂ) - M.mulVec z r₀‖ := CKKS.norm_sub_triangle_of_lt hdec hshift
    exact fun hf => (decide_eq_false_iff_not.mp (Set.mem_singleton_iff.mp hf))
      ⟨r₀, by simpa only [mkCKKSDecrypt_q_eq_one] using hgt⟩
  refine (toOuterMeasure_mkBsgsGame_le (B_ksk := B_ksk) (B_sm := B_sm) hq1 1 b hq_decomp
    secretLaw babyErrLaw giantErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {false} 0 0 0
    (hδb hq1) (hδg hq1) (hδe hq1) _
    fun s babyKeys giantKeys e_baby e_giant a e e_sm hbk hbb hgk hgb he hsm => ?_).trans_eq
    (by simp)
  have hE'' (r : Fin (2 ^ m / 2)) :
      ‖embedInt (pow_ne_zero m two_ne_zero) ((v_msg + e_shift) + e) r - (Δ : ℂ) * z' r‖ ≤
        E_m + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ) := by
    rw [map_add, Pi.add_apply, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (hE' r)
      (norm_embedInt_le (pow_ne_zero m two_ne_zero) e (fun l => by exact_mod_cast he l) r))
  let ct : MKCiphertext n (2 ^ m) q := ⟨a, (∑ p, a p * s p) + castPoly (v_msg + (e + e_shift))⟩
  let ct' := mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct
  let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
    (fun p => mkPartial 1 ct' p (s p) (e_sm p)) r₀
  have hdec := mkBsgsDiag_ckksDecrypt_error_le hn b ℓ B_ksk B_diag B_sm hΔ hq_decomp
    s babyKeys giantKeys e_baby e_giant
    (fun j hj p => by simpa only [Nat.cast_one, one_smul] using hbk j hj p)
    (fun i hi p => by simpa only [Nat.cast_one, one_smul] using hgk i hi p)
    hbb hgb diagPt (hdiag_bd hq1) M hM hBM ct ((v_msg + e_shift) + e) z' e_sm
    (by
      rw [MKCiphertext.phase, add_sub_cancel_left]
      congr 1
      abel) hMz' hE'' hsm hnowrap r₀
  have hgt : ε < ‖dec - M.mulVec z r₀‖ := CKKS.norm_sub_triangle_of_lt hdec hshift
  exact fun hf => (decide_eq_false_iff_not.mp (Set.mem_singleton_iff.mp hf)) ⟨r₀, hgt⟩

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private def witBsCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem witBsCoin_poly_tail_zero {d : ℕ} :
    ((Probability.PMF.pi fun _ : Fin d => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun l => witBsCoin (ω l)).toOuterMeasure
        {e | ¬ ∀ l, |e.coeffs l| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
    obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
    exact fun l => by cases h : ω l <;> simp [witBsCoin, h]

private theorem witBsCoin_mat_tail_zero {n ℓ d B : ℕ} (hB : 1 ≤ B) :
    ((Probability.PMF.pi fun _ : (Fin n × Fin ℓ) × Fin d =>
        Probability.PMF.uniformOfFintype Bool).map
      fun ω p k => Negacyclic.ofCoeffs fun l => witBsCoin (ω ((p, k), l))).toOuterMeasure
        {e | ¬ ∀ p k l, |(e p k).coeffs l| ≤ (B : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
    obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
    exact fun p k l => by cases h : ω ((p, k), l) <;> simp [witBsCoin, h] <;> omega

private theorem witBs_tail_lt_one {k₁ k₂ c d : ℕ} (h : 2 * ((k₁ + k₂) * c + d) < 2 ^ 18) :
    let tail (a : ℕ) := Real.toNNReal ((a : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
    (k₁ : ℝ≥0) * tail c + (k₂ : ℝ≥0) * tail c + tail d < 1 := by
  have hinv : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 := by
    rw [NNReal.coe_one]
    exact Real.exp_le_half_pow 18 (by norm_num)
  have hr : (2 : ℝ) * (((k₁ : ℝ) + k₂) * c + d) < (2 : ℝ) ^ 18 := by exact_mod_cast h
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one] at hinv ⊢
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2))
    (Nat.cast_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2))
    (Nat.cast_nonneg d)
  norm_num at hr h1 h2 ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) k₁, Nat.cast_nonneg (α := ℝ) k₂]

private def witBsCRT : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 3) :=
  ![![1, 1], ![Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0], 0]]

private theorem witBsCRT_bd (i j : Fin 2) (l : Fin (2 ^ 3)) :
    |(witBsCRT i j).coeffs l| ≤ (1 : ℕ) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> decide

private def witBsCKKSDiag : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 3) :=
  ![![(10 : ℤ) • 1, (3 : ℤ) • 1],
    ![Negacyclic.ofCoeffs ![0, 2, 0, 0, 0, 0, 0, 0], (1 : ℤ) • 1]]

private theorem witBsCKKSDiag_bd (i j : Fin 2) (l : Fin (2 ^ 3)) :
    |(witBsCKKSDiag i j).coeffs l| ≤ (10 : ℕ) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> decide

-- W1a: Non-degenerate `n = 2, m = 3, d = 8, n₁ = n₂ = 2, t = 17, q = 2 ^ 32, b = 1, ℓ = 32`,
-- fair `±1` Rademacher coins (`σ = 1, B = 5`): `< 1` sub-Gaussian tail for BGV and BFV.
private example :
    let q : ℕ := 2 ^ 32
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let kLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 32) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω p k =>
        Negacyclic.ofCoeffs fun l => witBsCoin (ω ((p, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witBsCoin (ω l)
    let mIn : Negacyclic (ZMod 17) (2 ^ 3) := Negacyclic.ofCoeffs ![1, 2, 0, 3, 4, 1, 2, 1]
    (mkBsgsBGVDecodeErrorGame (q := q) 1 1 sLaw (fun _ => kLaw) (fun _ => kLaw) eLaw witBsCRT
      mIn).succProbability < 1 ∧
    (mkBsgsBFVDecodeErrorGame (q := q) 1 1 sLaw (fun _ => kLaw) (fun _ => kLaw) eLaw witBsCRT
      mIn).succProbability < 1 := by
  intro q sLaw kLaw eLaw mIn
  have hlt := witBs_tail_lt_one (k₁ := 1) (k₂ := 1) (c := 2 * 32 * 2 ^ 3) (d := 2 ^ 3) (by decide)
  have hbgv := succProbability_mkBsgsBGVDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 32) (n₁ := 2) (n₂ := 2) (b := 1) (B_ksk := 5)
    (B_diag := 1) (B_e := 5) (B_sm := 1) (fun _ _ _ => by decide) (fun _ _ _ _ _ => by decide)
    sLaw witBsCoin (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBsCoin (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBsCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBsCRT (fun _ => witBsCRT_bd) mIn (fun _ => by decide)
  have hbfv := succProbability_mkBsgsBFVDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 32) (n₁ := 2) (n₂ := 2) (b := 1) (B_ksk := 5)
    (B_diag := 1) (B_e := 5) (B_sm := 1) (fun _ _ _ => by decide) (fun _ _ _ _ _ => by decide)
    sLaw witBsCoin (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBsCoin (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBsCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witBsCRT (fun _ => witBsCRT_bd) mIn (fun _ => by decide)
  have hlt' : (if 17 = 1 ∨ q = 1 then (0 : ℝ≥0) else
      (if 2 ≠ 0 ∧ 2 ≠ 0 ∧ 1 < 2 then ((2 - 1 : ℕ) : ℝ≥0) *
        Real.toNNReal (((2 * 32 * 2 ^ 3 : ℕ) : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) else 0) +
      (if 2 ≠ 0 ∧ 2 ≠ 0 ∧ 1 < 2 then ((2 - 1 : ℕ) : ℝ≥0) *
        Real.toNNReal (((2 * 32 * 2 ^ 3 : ℕ) : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) else 0) +
      (if 2 ≠ 0 ∧ 2 ≠ 0 then Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) else 0)) < 1 := by
    simpa only [show (17 = 1 ∨ q = 1) = False by decide, show (2 ≠ 0 ∧ 2 ≠ 0 ∧ 1 < 2) = True
      by decide, show (2 ≠ 0 ∧ 2 ≠ 0) = True by decide, ↓reduceIte, Nat.add_sub_cancel] using hlt
  exact ⟨lt_of_le_of_lt hbgv hlt', lt_of_le_of_lt hbfv hlt'⟩

-- W1b: Exact `= 1` shift failure for multi-key BGV and BFV `mkBsgsDiag` at the same parameters
-- (`q % 17 = 1 ≠ 0`, `u_sh = 1`, `δm = 1`).
private example :
    let q : ℕ := 2 ^ 32
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let kLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 32) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω p k =>
        Negacyclic.ofCoeffs fun l => witBsCoin (ω ((p, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witBsCoin (ω l)
    let mIn : Negacyclic (ZMod 17) (2 ^ 3) := Negacyclic.ofCoeffs ![1, 2, 0, 3, 4, 1, 2, 1]
    (mkBsgsBGVDecodeErrorGame (q := q) 1 1 sLaw (fun _ => kLaw) (fun _ => kLaw)
      (eLaw.map (· + ((q / 17 : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ 3))))
      witBsCRT mIn).succProbability = 1 ∧
    (mkBsgsBFVDecodeErrorGame (q := q) 1 1 sLaw (fun _ => kLaw) (fun _ => kLaw)
      (eLaw.map (· + (BFV.delta q 17 : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod 17) (2 ^ 3))))
      witBsCRT mIn).succProbability = 1 := by
  intro q sLaw kLaw eLaw mIn
  have hneq1 : bsgsPoly (fun i j => castPoly (q := 17) (witBsCRT i j))
      (1 : Negacyclic (ZMod 17) (2 ^ 3)) ≠ 0 := fun h0 => by
    have hc := congrFun (congrArg Negacyclic.coeffs h0) 0
    exact absurd hc (by decide)
  refine ⟨succProbability_mkBsgsBGVDecodeErrorGame_shift_eq_one
      (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 32) (n₁ := 2) (n₂ := 2) (b := 1) (B_ksk := 5)
      (B_diag := 1) (B_e := 1) (B_sm := 1) (fun _ _ => by decide) sLaw (fun _ => kLaw)
      (fun _ => kLaw) eLaw witBsCRT witBsCRT_bd mIn 1 Negacyclic.abs_one_coeffs_le
      (by
        simpa only [show (q : ZMod 17) = 1 by decide, one_smul, map_one] using hneq1)
      (by decide) (fun _ _ _ => witBsCoin_mat_tail_zero (by decide))
      (fun _ _ _ => witBsCoin_mat_tail_zero (by decide)) witBsCoin_poly_tail_zero,
    succProbability_mkBsgsBFVDecodeErrorGame_shift_eq_one
      (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 32) (n₁ := 2) (n₂ := 2) (b := 1) (B_ksk := 5)
      (B_diag := 1) (B_e := 1) (B_sm := 1) (fun _ _ => by decide) sLaw (fun _ => kLaw)
      (fun _ => kLaw) eLaw witBsCRT witBsCRT_bd mIn 1 hneq1 (by decide)
      (fun _ _ _ => witBsCoin_mat_tail_zero (by decide))
      (fun _ _ _ => witBsCoin_mat_tail_zero (by decide)) witBsCoin_poly_tail_zero⟩

private theorem witBsCKKS_hBM (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hdef : M = Matrix.of fun r c =>
      let k := c - r
      embedInt (pow_ne_zero 3 two_ne_zero)
        (witBsCKKSDiag ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)
        (r + ⟨k.val / 2 * 2, by omega⟩))
    (r : Fin 4) : ∑ c : Fin 4, ‖M r c‖ ≤ 16 := by
  let dVal : Fin 4 → ℝ := ![10, 3, 2, 1]
  have hk (k : Fin 4) : ∑ t : Fin 8, ‖(mapPoly (Int.castRingHom ℂ)
      (witBsCKKSDiag ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)).coeffs t‖ ≤ dVal k := by
    fin_cases k <;> norm_num [Fin.sum_univ_eight, witBsCKKSDiag, dVal, coeffs_mapPoly]
  subst hdef
  refine (Finset.sum_le_sum fun c _ => (embedInt_apply (pow_ne_zero 3 two_ne_zero) _ _ ▸
    norm_canonicalEmbed_le_sum 8 (pow_ne_zero 3 two_ne_zero) _ _).trans (hk (c - r))).trans ?_
  fin_cases r <;> norm_num [Fin.sum_univ_four, dVal]

-- W1c: Non-degenerate `n = 2, m = 3, d = 8, n₁ = n₂ = 2, q = 2 ^ 48, b = 1, ℓ = 48, Δ = 2 ^ 30`,
-- fair `±1` Rademacher coins (`σ = 1, B = 5`): `< 1` sub-Gaussian tail and exact `= 1` shift fail.
private example :
    let hd := pow_ne_zero 3 two_ne_zero
    let q : ℕ := 2 ^ 48
    let Δ : ℝ := 2 ^ 30
    let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r c =>
      let k := c - r
      embedInt hd (witBsCKKSDiag ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩)
        (r + ⟨k.val / 2 * 2, by omega⟩)
    let z : Fin 4 → ℂ := ![3, -1, 2, 0]
    let zShift : Fin 4 → ℂ := ![1, 0, 0, 0]
    let vMsg := encode (m := 3) (by decide) Δ z
    let eShift := encode (m := 3) (by decide) Δ zShift
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let kLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 48) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω p k =>
        Negacyclic.ofCoeffs fun l => witBsCoin (ω ((p, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witBsCoin (ω l)
    (mkBsgsCKKSDecodeErrorGame (q := q) 1 1 sLaw (fun _ => kLaw) (fun _ => kLaw) eLaw
      witBsCKKSDiag M vMsg Δ z (1 / 100)).succProbability < 1 ∧
    (mkBsgsCKKSDecodeErrorGame (q := q) 1 1 sLaw (fun _ => kLaw) (fun _ => kLaw)
      (eLaw.map (· + eShift)) witBsCKKSDiag M vMsg Δ z (1 / 100)).succProbability = 1 := by
  intro hd q Δ M z zShift vMsg eShift sLaw kLaw eLaw
  have hM (_ : 2 * 2 = 2 ^ 3 / 2) (i j : Fin 2) (r : Fin 4) : embedInt hd (witBsCKKSDiag i j) r =
      M (r - ⟨i.val * 2, by omega⟩) (r + ⟨j.val, by omega⟩) := by
    have hcr : (r + ⟨j.val, by omega⟩ : Fin 4) - (r - ⟨i.val * 2, by omega⟩) =
        ⟨i.val * 2 + j.val, by omega⟩ := by fin_cases i <;> fin_cases j <;> fin_cases r <;> decide
    simp [M, hcr, show (i.val * 2 + j.val) / 2 = i.val by omega,
      show (i.val * 2 + j.val) % 2 = j.val by omega]
  have hBM : ∀ r : Fin 4, ∑ c : Fin 4, ‖M r c‖ ≤ 16 := witBsCKKS_hBM M rfl
  let z' : Fin 4 → ℂ := ![4, -1, 2, 0]
  have hE r : ‖embedInt hd vMsg r - (Δ : ℂ) * z r‖ ≤ 4 :=
    (norm_embedInt_encode_sub_le (m := 3) (by decide) Δ z r).trans (by norm_num)
  have hE' r : ‖embedInt hd (vMsg + eShift) r - (Δ : ℂ) * z' r‖ ≤ 8 := by
    have hsp : z' r = z r + zShift r := by
      fin_cases r <;> simp [z, zShift, z']
      norm_num
    rw [map_add, Pi.add_apply, hsp, mul_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (hE r) ((norm_embedInt_encode_sub_le (m := 3)
      (by decide) Δ zShift r).trans (by norm_num : _ ≤ (4 : ℝ)))).trans_eq (by norm_num))
  have hgap : ‖M.mulVec z' 0 - M.mulVec z 0‖ = 10 := by
    have hsub : M.mulVec z' 0 - M.mulVec z 0 = M 0 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, z, z', Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (4 : ℂ) = 3 + 1 by norm_num, mul_add, mul_one]
      abel
    rw [hsub]
    norm_num [M, witBsCKKSDiag, embedInt_apply]
  have hlt := witBs_tail_lt_one (k₁ := 1) (k₂ := 1) (c := 2 * 48 * 2 ^ 3) (d := 2 ^ 3) (by decide)
  have hle := succProbability_mkBsgsCKKSDecodeErrorGame_le_of_subgaussian (n := 2) (m := 3) (q := q)
    (ℓ := 48) (n₁ := 2) (n₂ := 2) (b := 1) (B_ksk := 5) (B_diag := 10) (B_e := 5) (B_sm := 1)
    (fun _ => rfl) (fun _ _ _ => by decide) sLaw witBsCoin
    (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) witBsCoin
    (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) witBsCoin
    (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) witBsCKKSDiag
    (fun _ _ _ i j _ => witBsCKKSDiag_bd i j) M hM vMsg (Δ := Δ) (M_z := 3) (E_m := 4) (B_M := 16)
    (ε := 1 / 100) (fun _ => by norm_num [Δ]) hBM z
    (fun k => by
      fin_cases k <;> simp [z]
      norm_num) hE
    (fun _ => by norm_num [Δ, mkBsgsKsNoiseBound, mkAutomorphNoiseBound])
    (fun _ => by norm_num [Δ, mkBsgsKsNoiseBound, mkAutomorphNoiseBound])
  have heq := succProbability_mkBsgsCKKSDecodeErrorGame_shift_eq_one (n := 2) (m := 3) (q := q)
    (ℓ := 48) (n₁ := 2) (n₂ := 2) (b := 1) (B_ksk := 5) (B_diag := 10) (B_e := 1) (B_sm := 1)
    rfl (fun _ _ => by decide) sLaw (fun _ => kLaw) (fun _ => kLaw) eLaw witBsCKKSDiag
    (fun _ _ i j _ => witBsCKKSDiag_bd i j) M (hM rfl) vMsg eShift (Δ := Δ) (M_z' := 4) (E_m := 8)
    (B_M := 16) (ε := 1 / 100) (by norm_num [Δ]) hBM z z' (fun k => by
      fin_cases k <;> simp [z']
      norm_num) hE'
    (by norm_num [Δ, mkBsgsKsNoiseBound, mkAutomorphNoiseBound]) ⟨0, by decide⟩
    (by rw [show (⟨0, by decide⟩ : Fin (2 ^ 3 / 2)) = (0 : Fin 4) from rfl, hgap]
        norm_num [Δ, mkBsgsKsNoiseBound, mkAutomorphNoiseBound])
    (fun _ _ _ _ => witBsCoin_mat_tail_zero (by decide))
    (fun _ _ _ _ => witBsCoin_mat_tail_zero (by decide)) (fun _ => witBsCoin_poly_tail_zero)
  exact ⟨lt_of_le_of_lt hle (by
      simpa only [show (3 = 0 ∨ q = 1) = False by decide,
        show (2 ≠ 0 ∧ 1 < 2) = True by decide, ↓reduceIte, Nat.add_sub_cancel] using hlt),
    heq⟩

-- W2a: Genuine `= 0` boundaries (`t = 1` for BGV/BFV, `m = 0` for CKKS), plus rotation-free
-- `n = 2, n₁ = n₂ = 1, m = 1, b = ℓ = 0` CKKS (`< 1`).
private example
    (s1 : PMF (Fin 2 → Negacyclic (ZMod 17) (2 ^ 0)))
    (k1 : Fin 1 → PMF (Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 0)))
    (e1 : PMF (Negacyclic ℤ (2 ^ 0))) (d1 : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 0))
    (st : PMF (Fin 2 → Negacyclic (ZMod 17) (2 ^ 2)))
    (kt : Fin 1 → PMF (Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 2)))
    (et : PMF (Negacyclic ℤ (2 ^ 2))) (dt : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2))
    (mt : Negacyclic (ZMod 1) (2 ^ 2))
    (s2 : PMF (Fin 2 → Negacyclic (ZMod (2 ^ 20)) (2 ^ 1)))
    (k2 : Fin 0 → PMF (Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 1)))
    (M2 : Matrix (Fin 1) (Fin 1) ℂ) (hM2 : M2 = 1) :
    let eCoin := (Probability.PMF.pi fun _ : Fin (2 ^ 1) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witBsCoin (ω l)
    (mkBsgsBGVDecodeErrorGame 0 0 st kt kt et dt mt).succProbability = 0 ∧
    (mkBsgsBFVDecodeErrorGame 0 0 st kt kt et dt mt).succProbability = 0 ∧
    (mkBsgsCKKSDecodeErrorGame 0 0 s1 k1 k1 e1 d1 (fun _ _ => 0) 0 1 (fun _ => 0) 0).succProbability
      = 0 ∧
    (mkBsgsCKKSDecodeErrorGame (n := 2) (m := 1) (q := 2 ^ 20) (ℓ := 0) (n₁ := 1) (n₂ := 1) 0 1
      s2 k2 k2 eCoin (fun _ _ => 1) M2 (encode (m := 1) (by decide) (2 ^ 10) ![1]) (2 ^ 10) ![1]
      (1 / 10)).succProbability < 1 := by
  intro eCoin
  subst hM2
  have hlt := witBs_tail_lt_one (k₁ := 0) (k₂ := 0) (c := 0) (d := 2 ^ 1) (by decide)
  have hckks := succProbability_mkBsgsCKKSDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 1) (q := 2 ^ 20) (ℓ := 0) (n₁ := 1) (n₂ := 1) (b := 0) (B_ksk := 0)
    (B_diag := 0) (B_e := 5) (B_sm := 1) (fun _ => rfl) (fun _ _ h => by omega) s2
    (fun _ : Bool => 0) (fun r => r.elim0) 0 (fun _ _ h => by omega)
    (fun _ : Bool => 0) (fun r => r.elim0) 0 (fun _ _ h => by omega)
    witBsCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => 1) (fun _ _ _ _ j hj _ => absurd (Nat.lt_one_iff.mp j.isLt) hj)
    1 (fun _ i j r => by
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      have hr : r = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
      subst hi
      subst hj
      subst hr
      simp [map_one, Matrix.one_apply])
    (encode (m := 1) (by decide) (2 ^ 10) ![1]) (Δ := 2 ^ 10) (M_z := 1) (E_m := 4) (B_M := 1)
    (ε := 1 / 10) (fun _ => by norm_num)
    (fun r => by
      have hr : r = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
      subst hr
      have hsub : (Finset.univ : Finset (Fin (2 ^ 1 / 2))) = {⟨0, by decide⟩} := by
        ext x
        simp [Fin.ext_iff]
      rw [hsub]
      simp [Matrix.one_apply]) ![1]
    (fun k => by
      have hk : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      subst hk
      norm_num)
    (fun r => (norm_embedInt_encode_sub_le (m := 1) (by decide) (2 ^ 10) ![1] r).trans
      (by norm_num))
    (fun _ => by norm_num [mkBsgsKsNoiseBound])
    (fun _ => by norm_num [mkBsgsKsNoiseBound])
  exact ⟨by simp [mkBsgsBGVDecodeErrorGame, Game.succProbability_pure_false],
    by simp [mkBsgsBFVDecodeErrorGame, Game.succProbability_pure_false],
    by simp [mkBsgsCKKSDecodeErrorGame, Game.succProbability_pure_false],
    lt_of_le_of_lt hckks (by simpa using hlt)⟩

-- W2b: Isolated `n = 0` boundaries (`m = 2, n₁ = 2, n₂ = 1, b = 0, ℓ = 1, q = 2 ^ 20`) for BGV,
-- BFV, and CKKS with arbitrary unbounded `s0` and `kB`, omitting `hq_decomp` and `hδb`.
private example
    (s0 : PMF (Fin 0 → Negacyclic (ZMod (2 ^ 20)) (2 ^ 2)))
    (kB : Fin 1 → PMF (Fin 0 → Fin 1 → Negacyclic ℤ (2 ^ 2)))
    (kG : Fin 0 → PMF (Fin 0 → Fin 1 → Negacyclic ℤ (2 ^ 2))) :
    let eCoin := (Probability.PMF.pi fun _ : Fin (2 ^ 2) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witBsCoin (ω l)
    let M : Matrix (Fin (2 ^ 2 / 2)) (Fin (2 ^ 2 / 2)) ℂ := Matrix.of fun _ _ => 1
    let z : Fin (2 ^ 2 / 2) → ℂ := ![1, 0]
    (mkBsgsBGVDecodeErrorGame (n := 0) (m := 2) (t := 5) (q := 2 ^ 20) (ℓ := 1) (n₁ := 2) (n₂ := 1)
      0 0 s0 kB kG eCoin (fun _ _ => 1) 1).succProbability = 0 ∧
    (mkBsgsBFVDecodeErrorGame (n := 0) (m := 2) (t := 5) (q := 2 ^ 20) (ℓ := 1) (n₁ := 2) (n₂ := 1)
      0 0 s0 kB kG eCoin (fun _ _ => 1) 1).succProbability = 0 ∧
    (mkBsgsCKKSDecodeErrorGame (n := 0) (m := 2) (q := 2 ^ 20) (ℓ := 1) (n₁ := 2) (n₂ := 1) 0 0
      s0 kB kG eCoin (fun _ _ => 1) M (encode (m := 2) (by decide) (2 ^ 12) z) (2 ^ 12) z
      (1 / 10)).succProbability = 0 := by
  intro eCoin M z
  have hbgv := succProbability_mkBsgsBGVDecodeErrorGame_le
    (n := 0) (m := 2) (t := 5) (q := 2 ^ 20) (ℓ := 1) (n₁ := 2) (n₂ := 1) (b := 0) (B_ksk := 0)
    (B_diag := 1) (B_e := 1) (B_sm := 0) (δ_baby := 0) (δ_giant := 0) (δ_e := 0)
    (fun _ _ _ => by decide) (fun _ h => absurd rfl h) s0 kB kG eCoin (fun _ _ => 1)
    (fun _ _ _ l => Negacyclic.abs_one_coeffs_le l) 1 (fun _ => by decide)
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ _ => witBsCoin_poly_tail_zero)
  have hbfv := succProbability_mkBsgsBFVDecodeErrorGame_le
    (n := 0) (m := 2) (t := 5) (q := 2 ^ 20) (ℓ := 1) (n₁ := 2) (n₂ := 1) (b := 0) (B_ksk := 0)
    (B_diag := 1) (B_e := 1) (B_sm := 0) (δ_baby := 0) (δ_giant := 0) (δ_e := 0)
    (fun _ _ _ => by decide) (fun _ h => absurd rfl h) s0 kB kG eCoin (fun _ _ => 1)
    (fun _ _ _ l => Negacyclic.abs_one_coeffs_le l) 1 (fun _ => by decide)
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ _ => witBsCoin_poly_tail_zero)
  have hckks := succProbability_mkBsgsCKKSDecodeErrorGame_le
    (n := 0) (m := 2) (q := 2 ^ 20) (ℓ := 1) (n₁ := 2) (n₂ := 1) (b := 0) (B_ksk := 0)
    (B_diag := 0) (B_e := 1) (B_sm := 0) (δ_baby := 0) (δ_giant := 0) (δ_e := 0)
    (fun _ => rfl) (fun _ h => absurd rfl h) s0 kB kG eCoin (fun _ _ => 1)
    (fun _ _ h => absurd rfl h) M (fun _ _ _ _ => by simp [M])
    (encode (m := 2) (by decide) (2 ^ 12) z) (Δ := 2 ^ 12) (M_z := 1) (E_m := 4) (B_M := 2)
    (ε := 1 / 10) (fun _ => by norm_num)
    (fun r => by norm_num [M, Fin.sum_univ_two]) z
    (fun k => by
      fin_cases k <;> simp [z])
    (fun r => (norm_embedInt_encode_sub_le (m := 2) (by decide) (2 ^ 12) z r).trans
      (by norm_num))
    (fun _ => by norm_num [mkBsgsKsNoiseBound, mkAutomorphNoiseBound])
    (fun _ => by norm_num [mkBsgsKsNoiseBound, mkAutomorphNoiseBound])
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h) (fun _ _ => witBsCoin_poly_tail_zero)
  exact ⟨nonpos_iff_eq_zero.mp (by simpa using hbgv),
    nonpos_iff_eq_zero.mp (by simpa using hbfv),
    nonpos_iff_eq_zero.mp (by simpa using hckks)⟩

-- W2c: Isolated `q = 1, ℓ = 1` boundaries (`n = 2, m = 2, n₁ = 2, n₂ = 1, b = 0`) for BGV, BFV,
-- and CKKS with arbitrary unbounded `sQ`, `kBQ`, `kGQ`, `eQ`, exercising `q ≠ 1 →` (incl. CKKS
-- `hdiag_bd` with nonzero `diagPt := fun _ _ => 1` and `B_diag := 0`).
private example
    (sQ : PMF (Fin 2 → Negacyclic (ZMod 1) (2 ^ 2)))
    (kBQ : Fin 1 → PMF (Fin 2 → Fin 1 → Negacyclic ℤ (2 ^ 2)))
    (kGQ : Fin 0 → PMF (Fin 2 → Fin 1 → Negacyclic ℤ (2 ^ 2)))
    (eQ : PMF (Negacyclic ℤ (2 ^ 2))) :
    let M : Matrix (Fin (2 ^ 2 / 2)) (Fin (2 ^ 2 / 2)) ℂ := Matrix.of fun _ _ => 1
    (mkBsgsBGVDecodeErrorGame (n := 2) (m := 2) (t := 5) (q := 1) (ℓ := 1) (n₁ := 2) (n₂ := 1)
      0 0 sQ kBQ kGQ eQ (fun _ _ => 0) 1).succProbability = 0 ∧
    (mkBsgsBFVDecodeErrorGame (n := 2) (m := 2) (t := 5) (q := 1) (ℓ := 1) (n₁ := 2) (n₂ := 1)
      0 0 sQ kBQ kGQ eQ (fun _ _ => 0) 1).succProbability = 0 ∧
    (mkBsgsCKKSDecodeErrorGame (n := 2) (m := 2) (q := 1) (ℓ := 1) (n₁ := 2) (n₂ := 1) 0 0
      sQ kBQ kGQ eQ (fun _ _ => 1) M 0 1 (fun _ => 0) 0).succProbability = 0 := by
  intro M
  have hbgv := succProbability_mkBsgsBGVDecodeErrorGame_le
    (n := 2) (m := 2) (t := 5) (q := 1) (ℓ := 1) (n₁ := 2) (n₂ := 1) (b := 0) (B_ksk := 0)
    (B_diag := 0) (B_e := 0) (B_sm := 0) (δ_baby := 0) (δ_giant := 0) (δ_e := 0)
    (fun _ _ _ => by decide) (fun _ _ _ _ _ => by decide) sQ kBQ kGQ eQ (fun _ _ => 0)
    (fun _ _ _ _ => by simp) 1 (fun _ => by decide)
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
  have hbfv := succProbability_mkBsgsBFVDecodeErrorGame_le
    (n := 2) (m := 2) (t := 5) (q := 1) (ℓ := 1) (n₁ := 2) (n₂ := 1) (b := 0) (B_ksk := 0)
    (B_diag := 0) (B_e := 0) (B_sm := 0) (δ_baby := 0) (δ_giant := 0) (δ_e := 0)
    (fun _ _ _ => by decide) (fun _ _ _ _ _ => by decide) sQ kBQ kGQ eQ (fun _ _ => 0)
    (fun _ _ _ _ => by simp) 1 (fun _ => by decide)
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
  have hckks := succProbability_mkBsgsCKKSDecodeErrorGame_le
    (n := 2) (m := 2) (q := 1) (ℓ := 1) (n₁ := 2) (n₂ := 1) (b := 0) (B_ksk := 0)
    (B_diag := 0) (B_e := 0) (B_sm := 0) (δ_baby := 0) (δ_giant := 0) (δ_e := 0)
    (fun _ => rfl) (fun _ _ _ => by decide) sQ kBQ kGQ eQ (fun _ _ => 1)
    (fun _ h => absurd rfl h) M (fun _ _ _ _ => by simp [M])
    0 (Δ := 1) (M_z := 0) (E_m := 0) (B_M := 2) (ε := 0)
    (fun _ => by norm_num) (fun r => by norm_num [M, Fin.sum_univ_two]) (fun _ => 0)
    (fun _ => by simp) (fun _ => by simp)
    (fun _ => by norm_num [mkBsgsKsNoiseBound, mkAutomorphNoiseBound])
    (fun _ => by norm_num [mkBsgsKsNoiseBound, mkAutomorphNoiseBound])
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
  exact ⟨nonpos_iff_eq_zero.mp (by simpa using hbgv),
    nonpos_iff_eq_zero.mp (by simpa using hbfv),
    nonpos_iff_eq_zero.mp (by simpa using hckks)⟩

end Cslib.Crypto.RLWE.MultiKey
