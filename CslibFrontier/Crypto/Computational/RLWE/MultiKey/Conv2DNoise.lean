/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Conv2D
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Conv2DNoise
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games for Multi-Key Packed 2D Convolution

Extends `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Conv2D.lean` with probabilistic
1-round smudged decoding-error games, tail union bounds, sub-Gaussian exponential tail corollaries,
and exact `= 1` failure-sharpness theorems under input-noise shifts for depth-0 packed multi-key
BGV, BFV, and CKKS one-sided zero-padded 2D cross-correlation (`mkSlotConv2D`) (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [Hoeffding1963],
[SmartVercauteren2014], [Vershynin2018]):

1. **Shared active rotation-key sampling law (`mkSlotConv2DRotKeysLaw`)**: samples only the
   `slotConv2DActiveCount H W kH kW - 1` active nonzero rotation-key tables indexed by
   `SlotBatching.Conv2DActiveKey H W kH kW` via `MultiKey.mkAutKeysLaw` under `Probability.PMF.pi`,
   filling `(0, 0)` and out-of-bounds taps with zero keys.
2. **Multi-key BGV 2D convolution game (`mkSlotConv2DBGVDecodeErrorGame`)**: short-circuits to
   `PMF.pure false` only when `t = 1` (subsingleton `ZMod 1`); otherwise samples `s ← secretLaw`,
   active nonzero rotation-key tables (`mkSlotConv2DRotKeysLaw` at scale `η = t`), uniform masks
   `a`, input noise `e ← errLaw`, and `n` independent smudging polynomials, runs `mkSlotConv2D`,
   and checks whether `bgvDecrypt` differs from
   `conv2DPlainPoly H W (fun dr dc => castPoly (mask dr dc)) m_in`.
3. **Multi-key BFV 2D convolution game (`mkSlotConv2DBFVDecodeErrorGame`)**: same structure at
   scale `η = 1` over `BFV.delta q t • BFV.plainLift m_in + e`, checking whether `bfvDecrypt`
   differs from `conv2DPlainPoly H W (fun dr dc => castPoly (mask dr dc)) m_in`.
4. **Multi-key CKKS 2D convolution game (`mkSlotConv2DCKKSDecodeErrorGame`)**: short-circuits to
   `PMF.pure false` only when `m = 0` (empty slot index `Fin 0`); otherwise samples `s`, active
   nonzero rotation-key tables at scale `η = 1`, uniform masks, input noise, and `n` smudging
   polynomials, runs `mkSlotConv2D`, and checks whether some slot of `mkCKKSDecrypt` deviates from
   `pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0` by strictly more than `ε`.

## Scope

* Reuses `mkSlotConv2D`, `mkSlotConv2DNoise`, `mkSlotConv2DCkksErr`, `mkSlotConv2D_bgvDecrypt_eq`,
  `mkSlotConv2D_bfvDecrypt_eq`, and `mkSlotConv2D_ckksDecrypt_error_le` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Conv2D.lean`, `mkAutKeysLaw`,
  `toOuterMeasure_mkAutKeyTable_bad_le`, and `toOuterMeasure_mkSingleEnc_bind_le` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Noise.lean`, `SlotBatching.Conv2DActiveKey` and
  `SlotBatching.card_conv2DActiveKey` from
  `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2DNoise.lean`,
  `CKKS.norm_sub_triangle_of_lt` from
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/RelinWindowNoise.lean`,
  `ThresholdFHE.toOuterMeasure_bind_tail_le` and `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp`
  from `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Noise.lean`,
  `RLWE.toOuterMeasure_polyOfCoeffLaw_le` / `toOuterMeasure_polyMatrixOfCoeffLaw_le` from
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`, and `Real.exp_le_half_pow` from
  `CslibFrontier/Foundations/Analysis/SpecialFunctions/ExpBounds.lean`.
* All BGV and BFV theorems operate directly in `Negacyclic (ZMod t) (2 ^ m)` without requiring
  `t.Prime` or a primitive root `ζ`. All games leave `secretLaw` unconstrained (no secret norm
  bound `B_s`). `[NeZero q]` is required by uniform mask sampling.
* Games short-circuit only on genuinely zero-error codomains (`t = 1` for BGV/BFV; `m = 0` for
  CKKS) — never on `n = 0`, `m = 0` (BGV/BFV), `t = 0` (BGV/BFV), or
  `slotConv2DActiveCount H W kH kW = 0` (where `mkPartial` still adds smudging noise `e_sm` that can
  wrap mod `q` when `n ≠ 0`).
* On BGV/BFV tail bounds, `ht : t ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < t` and `hmask`
  remain unguarded at `q = 1` (since `t = 0` or `B_mask ≥ 1` allows `target ≠ 0` while
  `bgvDecrypt` / `bfvDecrypt = 0`); `hbudget` is guarded on `t ≠ 1 →`; `hq_decomp` is guarded on
  `t ≠ 1 → n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW →`; `hδe` / `hsub_e` are guarded on
  `t ≠ 1 → q ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 →`; and `hδrot` / `hsub_rot` are guarded on
  `t ≠ 1 → q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 →` (omitting `ℓ ≠ 0 →`, which follows
  from `2 ≤ q ≤ 2 ^ (ℓ * b)`). At `q = 1`, `ZMod 1` is a `Subsingleton` and `hbudget` forces
  `B_mask = 0` when `slotConv2DActiveCount ≠ 0`, collapsing BGV/BFV upper bounds to `0` on
  `t = 1 ∨ q = 1`.
* On CKKS tail bounds, `hq_decomp` is guarded on `n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW →`,
  `hmask_bd` on `q ≠ 1 → n ≠ 0 →`, `hΔ_m`/`hΔ_x`/`hnowrap`/`hε` on `m ≠ 0 →`, `hδrot`/`hsub_rot` on
  `q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 →` (omitting `ℓ ≠ 0 →`), and `hE_msg` on
  `slotConv2DActiveCount H W kH kW ≠ 0 →` (which already implies `m ≠ 0` via `hHW`). On CKKS
  `_le_of_subgaussian`, `hsub_e` is guarded on `q ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 →` and
  the bound collapses to `0` on `m = 0 ∨ q = 1` (since `hE_msg` supplies a valid integer message at
  `n := 0`). On CKKS `_le` and `_shift_eq_one`, `hδe` stays unguarded at `q = 1` (since it is the
  only hypothesis linking `v_msg + e` to `img` / `img'`), while CKKS `_le` drops the `δ_rot` term at
  `q = 1`.
* BGV `shift_eq_one` omits `[NeZero t]` (derivable from `hmask`, `hδ_ne`, and `hbudget`), whereas
  BFV `shift_eq_one` retains `[NeZero t]` (since `t = 0` yields `t - 1 = 0` and `bfvDecrypt 0 = 0`).
  Both BGV and BFV `shift_eq_one` force `2 ≤ q`, allow `n = 0`, and omit `ℓ ≠ 0 →` on `hδrot` and
  `slotConv2DActiveCount ≠ 0 →` on `hδe`. CKKS `shift_eq_one` allows `n = 0`, guards `hmask_bd` on
  `q ≠ 1 → n ≠ 0 →` and `hδrot` on `q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 →`, and
  retains `slotConv2DActiveCount ≠ 0 →` on `hδe` (reachable when `ε < 0`).
* Sub-Gaussian corollaries require no positivity guards on `σ_rot, σ_e : ℝ≥0`: at `σ = 0`, Lean's
  real division yields `-(B + 1) ^ 2 / 0 = 0`, so `2 * exp 0 = 2`, giving a valid trivial upper
  bound.
* Computational RLWE/KDM security, adaptive `IND-CPA^D`, multi-channel strided layers, RNS
  decomposition, and bootstrapping are out of scope. All `PMF`-valued laws and `Game`s are
  `noncomputable`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DRotKeysLaw`: sampling law for active nonzero multi-key
  rotation-key tables indexed by `SlotBatching.Conv2DActiveKey H W kH kW`.
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DBGVDecodeErrorGame`: 1-round smudged decoding-error
  `Game` for multi-key BGV `mkSlotConv2D`.
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DBFVDecodeErrorGame`: 1-round smudged decoding-error
  `Game` for multi-key BFV `mkSlotConv2D`.
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DCKKSDecodeErrorGame`: 1-round smudged approximate
  decoding-error `Game` for multi-key CKKS `mkSlotConv2D`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkSlotConv2DBGVDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkSlotConv2DBGVDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkSlotConv2DBGVDecodeErrorGame_shift_eq_one`: BGV
  tail union bound, sub-Gaussian specialization, and exact `= 1` overflow-shift sharpness.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkSlotConv2DBFVDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkSlotConv2DBFVDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkSlotConv2DBFVDecodeErrorGame_shift_eq_one`: BFV
  tail union bound, sub-Gaussian specialization, and exact `= 1` overflow-shift sharpness.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkSlotConv2DCKKSDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkSlotConv2DCKKSDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkSlotConv2DCKKSDecodeErrorGame_shift_eq_one`: CKKS
  tail union bound, sub-Gaussian specialization, and exact `= 1` shift sharpness.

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
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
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

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Crypto.RLWE.SlotBatching
open Cslib.Probability ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Shared Active Rotation-Key Law and Outer-Measure Peeler -/

/-- Sampling law for the `slotConv2DActiveCount H W kH kW - 1` active nonzero multi-key rotation
key tables at noise scale `η`, indexed by `SlotBatching.Conv2DActiveKey H W kH kW` via
`mkAutKeysLaw` and filling `(0, 0)` and out-of-bounds taps with zero keys. -/
@[expose] noncomputable def mkSlotConv2DRotKeysLaw {n m q ℓ H W kH kW : ℕ} [NeZero q] (η b : ℕ)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) :
    PMF (Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ) :=
  (Probability.PMF.pi fun p : Conv2DActiveKey H W kH kW =>
    mkAutKeysLaw η b (5 ^ (p.val.fst.val * W + p.val.snd.val)) (Odd.pow odd_five) s
      (rotErrLaw p)).map
    fun rk dr dc =>
      if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then rk ⟨(dr, dc), h⟩
      else fun _ => ⟨fun _ => ⟨0, 0⟩⟩

private theorem toOuterMeasure_mkSlotConv2DRotKeys_bad_le {n m q ℓ b B_rot H W kH kW : ℕ}
    [NeZero q] (η : ℕ) (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (δ_rot : ℝ≥0)
    (hδrot : 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ℓ ≠ 0 → ∀ p,
      (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot) :
    (Probability.PMF.pi fun p : Conv2DActiveKey H W kH kW =>
      mkAutKeysLaw η b (5 ^ (p.val.fst.val * W + p.val.snd.val)) (Odd.pow odd_five) s
        (rotErrLaw p)).toOuterMeasure
      {rks | ¬ ∀ p, ∃ e : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m),
        (∀ i, IsKSK b (s i) (galoisAutomorph (5 ^ (p.val.fst.val * W + p.val.snd.val))
          (Odd.pow odd_five) (s i)) (rks p i) fun j => (η : ℤ) • e i j) ∧
        ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤
      ((if 1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0 ∧ ℓ ≠ 0 then
          ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * δ_rot else 0 : ℝ≥0) : ℝ≥0∞) := by
  let goodAt (p : Conv2DActiveKey H W kH kW) (rk : Fin n → KeySwitchKey (2 ^ m) q ℓ) : Prop :=
    ∃ e : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m),
      (∀ i, IsKSK b (s i) (galoisAutomorph (5 ^ (p.val.fst.val * W + p.val.snd.val))
        (Odd.pow odd_five) (s i)) (rk i) fun j => (η : ℤ) • e i j) ∧
      ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)
  have hsub : {rks : Conv2DActiveKey H W kH kW → Fin n → KeySwitchKey (2 ^ m) q ℓ |
      ¬ ∀ p, goodAt p (rks p)} ⊆ {rks | ∃ p, ¬ goodAt p (rks p)} :=
    fun _ h => not_forall.mp h
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ fun p => {rk | ¬ goodAt p rk}).trans ?_)
  have hstep : ∀ p : Conv2DActiveKey H W kH kW,
      (mkAutKeysLaw η b (5 ^ (p.val.fst.val * W + p.val.snd.val)) (Odd.pow odd_five) s
        (rotErrLaw p)).toOuterMeasure {rk | ¬ goodAt p rk} ≤
        ((if n = 0 ∨ ℓ = 0 then 0 else δ_rot : ℝ≥0) : ℝ≥0∞) := fun p =>
    toOuterMeasure_mkAutKeyTable_bad_le (B_rot := B_rot) η b _ _ s (rotErrLaw p)
      (fun hn0 hℓ0 =>
        hδrot (active_count_gt_one p.val.fst p.val.snd p.property.1 p.property.2.1 p.property.2.2)
          hn0 hℓ0 p)
  refine (Finset.sum_le_sum fun p _ => hstep p).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, card_conv2DActiveKey, nsmul_eq_mul]
  by_cases hgt : 1 < slotConv2DActiveCount H W kH kW
  · by_cases hn0 : n = 0
    · simp [hgt, hn0]
    · by_cases hℓ0 : ℓ = 0
      · simp [hgt, hn0, hℓ0]
      · simp [hgt, hn0, hℓ0, ENNReal.coe_mul, ENNReal.coe_natCast]
  · have hsub0 : slotConv2DActiveCount H W kH kW - 1 = 0 := by omega
    simp [hgt, hsub0]

private theorem toOuterMeasure_mkSlotConv2D_bind_le {n m q ℓ b B_rot B_sm H W kH kW : ℕ}
    [NeZero q] (η : ℕ) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (goodE : Negacyclic ℤ (2 ^ m) → Prop)
    (ev : Set Bool) (δ_rot δ_e : ℝ≥0)
    (hδrot : 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ℓ ≠ 0 → ∀ p,
      (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : slotConv2DActiveCount H W kH kW ≠ 0 → errLaw.toOuterMeasure {e | ¬ goodE e} ≤ δ_e)
    (pred : (Fin n → Negacyclic (ZMod q) (2 ^ m)) →
      (Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ) →
      (Fin n → Negacyclic (ZMod q) (2 ^ m)) → Negacyclic ℤ (2 ^ m) →
      (Fin n → Negacyclic ℤ (2 ^ m)) → Bool)
    (hgood : ∀ s rotKeys (e_rot : Fin kH → Fin kW → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
      a e e_sm,
      (∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 → ∀ i,
        IsKSK b (s i) (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (s i))
          (rotKeys dr dc i) fun j => (η : ℤ) • e_rot dr dc i j) →
      (∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
        ∀ i j l, |(e_rot dr dc i j).coeffs l| ≤ (B_rot : ℤ)) →
      (slotConv2DActiveCount H W kH kW ≠ 0 → goodE e) →
      (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      pred s rotKeys a e e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (mkSlotConv2DRotKeysLaw η b s rotErrLaw).bind fun rotKeys =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          errLaw.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (pred s rotKeys a e e_sm)).toOuterMeasure ev ≤
      (((if 1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0 ∧ ℓ ≠ 0 then
          ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * δ_rot else 0) +
        (if slotConv2DActiveCount H W kH kW ≠ 0 then δ_e else 0) : ℝ≥0) : ℝ≥0∞) := by
  refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ ev fun s => ?_
  rw [mkSlotConv2DRotKeysLaw, _root_.PMF.bind_map, Function.comp_def, ENNReal.coe_add]
  refine ThresholdFHE.toOuterMeasure_bind_tail_le
    (Probability.PMF.pi fun p : Conv2DActiveKey H W kH kW =>
      mkAutKeysLaw η b (5 ^ (p.val.fst.val * W + p.val.snd.val)) (Odd.pow odd_five) s
        (rotErrLaw p))
    _ _ ev (toOuterMeasure_mkSlotConv2DRotKeys_bad_le η s rotErrLaw δ_rot hδrot) fun rks hrks => ?_
  choose eP he_ksk he_bd using hrks
  let eFull : Fin kH → Fin kW → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m) := fun dr dc =>
    if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then eP ⟨(dr, dc), h⟩ else 0
  let rkFull : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ := fun dr dc =>
    if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then rks ⟨(dr, dc), h⟩
    else fun _ => ⟨fun _ => ⟨0, 0⟩⟩
  have hact_ok : ∀ (dr : Fin kH) (dc : Fin kW), dr.val < H ∧ dc.val < W →
      dr.val * W + dc.val ≠ 0 → ∀ i,
        IsKSK b (s i) (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (s i))
          (rkFull dr dc i) fun j => (η : ℤ) • eFull dr dc i j :=
    fun dr dc h1 h2 i => by
      have h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 := ⟨h1.1, h1.2, h2⟩
      dsimp only [rkFull, eFull]
      rw [dite_eq_left h, dite_eq_left h]
      exact he_ksk ⟨(dr, dc), h⟩ i
  have hbd_ok : ∀ (dr : Fin kH) (dc : Fin kW), dr.val < H ∧ dc.val < W →
      dr.val * W + dc.val ≠ 0 → ∀ i j l, |(eFull dr dc i j).coeffs l| ≤ (B_rot : ℤ) :=
    fun dr dc h1 h2 i j l => by
      have h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 := ⟨h1.1, h1.2, h2⟩
      dsimp only [eFull]
      rw [dite_eq_left h]
      exact he_bd ⟨(dr, dc), h⟩ i j l
  by_cases ha0 : slotConv2DActiveCount H W kH kW = 0
  · simp only [ha0, ne_eq, not_true_eq_false, ↓reduceIte, ENNReal.coe_zero]
    refine Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a =>
      Probability.PMF.toOuterMeasure_bind_le _ _ ev fun e =>
        (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b hb => ?_).le
    rw [_root_.PMF.mem_support_bind_iff] at hb
    obtain ⟨e_sm, hsm, hbe⟩ := hb
    rw [_root_.PMF.mem_support_pure_iff] at hbe
    rw [hbe]
    exact hgood s rkFull eFull a e e_sm hact_ok hbd_ok
      (fun h => absurd ha0 h) (mem_support_iid_polyUniform hsm)
  · simp only [ha0, ne_eq, not_false_eq_true, ↓reduceIte]
    exact toOuterMeasure_mkSingleEnc_bind_le (B_sm := B_sm) errLaw goodE ev δ_e (hδe ha0) _
      fun a e e_sm he hsm =>
        hgood s rkFull eFull a e e_sm hact_ok hbd_ok (fun _ => he) hsm

private theorem active_ell_iff_of_q_ne_one {n q ℓ b H W kH kW : ℕ} [NeZero q] (hq1 : q ≠ 1)
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b)) :
    (1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0 ∧ ℓ ≠ 0) ↔
      (1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0) :=
  ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hℓ0 => by
    have h2q : 2 ≤ q := by
      have := NeZero.ne q
      omega
    have hd := hq_decomp h2 h1
    simp [hℓ0] at hd
    omega⟩⟩

private theorem active_of_conv2DPlainPoly_ne_zero {t m H W kH kW : ℕ}
    {mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)} {δ : Negacyclic (ZMod t) (2 ^ m)}
    (hne : conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc)) δ ≠ 0) :
    t ≠ 1 ∧ slotConv2DActiveCount H W kH kW ≠ 0 :=
  ⟨fun h1 => by
      subst h1
      exact hne (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)),
    fun h0 => hne (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      ite_eq_right fun ⟨h1, h2⟩ => Nat.mul_ne_zero (by omega) (by omega) h0)⟩

private theorem mkCombine_q_one_eq_zero {n d : ℕ} (ct : MKCiphertext n d 1)
    (shares : Fin n → Negacyclic (ZMod 1) d) : mkCombine ct shares = 0 :=
  Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)

private theorem mkCKKSDecrypt_q_one_eq_zero {n m : ℕ} (Δ : ℝ) (ct : MKCiphertext n (2 ^ m) 1)
    (shares : Fin n → Negacyclic (ZMod 1) (2 ^ m)) (j : Fin (2 ^ m / 2)) :
    mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct shares j = 0 := by
  simp [mkCKKSDecrypt_eq, mkCombine_q_one_eq_zero, centerLiftPoly]

private theorem conv2DPlainPoly_eq_zero_of_mask_zero {t m H W kH kW : ℕ}
    {mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)}
    (hmask : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ (0 : ℤ))
    (m_in : Negacyclic (ZMod t) (2 ^ m)) :
    conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc)) m_in = 0 :=
  Finset.sum_eq_zero fun dr _ => Finset.sum_eq_zero fun dc _ => by
    split_ifs with h
    · have hm0 : mask dr dc = 0 := Negacyclic.ext (funext fun l =>
        abs_nonpos_iff.mp (hmask dr dc h l))
      simp [hm0]
    · rfl

private theorem toOuterMeasure_mkSlotConv2D_le_zero_of_supp {n m q ℓ b B_sm H W kH kW : ℕ}
    [NeZero q] (η : ℕ) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (ev : Set Bool)
    (pred : (Fin n → Negacyclic (ZMod q) (2 ^ m)) →
      (Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ) →
      (Fin n → Negacyclic (ZMod q) (2 ^ m)) → Negacyclic ℤ (2 ^ m) →
      (Fin n → Negacyclic ℤ (2 ^ m)) → Bool)
    (hfalse : ∀ s rks a e e_sm, e ∈ errLaw.support → pred s rks a e e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (mkSlotConv2DRotKeysLaw η b s rotErrLaw).bind fun rotKeys =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          errLaw.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (pred s rotKeys a e e_sm)).toOuterMeasure ev ≤ 0 := by
  refine Probability.PMF.toOuterMeasure_bind_le _ _ ev fun s =>
    Probability.PMF.toOuterMeasure_bind_le _ _ ev fun rks =>
      Probability.PMF.toOuterMeasure_bind_le _ _ ev fun a => ?_
  refine (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun x hx => ?_).le
  rw [_root_.PMF.mem_support_bind_iff] at hx
  obtain ⟨e, he, hx⟩ := hx
  rw [_root_.PMF.mem_support_bind_iff] at hx
  obtain ⟨e_sm, -, hx⟩ := hx
  rw [_root_.PMF.mem_support_pure_iff] at hx
  intro hx_ev
  rw [hx] at hx_ev
  exact hfalse s rks a e e_sm he hx_ev

/-! ### 2. Multi-Key BGV 2D Convolution Decoding-Error Games -/

/-- Probabilistic 1-round smudged decoding-error `Game` for multi-key BGV `mkSlotConv2D`:
short-circuits to `PMF.pure false` only when `t = 1` (subsingleton `ZMod 1`); otherwise samples
secrets `s`, active nonzero rotation-key tables (`mkSlotConv2DRotKeysLaw` at scale `η = t`),
uniform masks `a`, input noise `e`, and `n` smudging polynomials, and tests whether `bgvDecrypt`
fails to recover `conv2DPlainPoly H W (fun dr dc => castPoly (mask dr dc)) m_in`. -/
@[expose] noncomputable def mkSlotConv2DBGVDecodeErrorGame {n m t q ℓ H W kH kW : ℕ} [NeZero q]
    (b B_sm : ℕ) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (m_in : Negacyclic (ZMod t) (2 ^ m)) : Game :=
  if t = 1 then _root_.PMF.pure false
  else
    let target := conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc)) m_in
    secretLaw.bind fun s =>
      (mkSlotConv2DRotKeysLaw t b s rotErrLaw).bind fun rotKeys =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          errLaw.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              let ct : MKCiphertext n (2 ^ m) q :=
                ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly m_in + (t : ℤ) • e)⟩
              let ct' := mkSlotConv2D b ℓ H W rotKeys mask ct
              _root_.PMF.pure (decide
                (bgvDecrypt t ct' (fun i => mkPartial t ct' i (s i) (e_sm i)) ≠ target))

/-- Guarded tail union bound for `mkSlotConv2DBGVDecodeErrorGame`: collapses to `0` at `t = 1` or
`q = 1`; otherwise (requiring `0 < t` when `slotConv2DActiveCount H W kH kW ≠ 0`), charges
`(slotConv2DActiveCount H W kH kW - 1) * δ_rot` when `1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0`,
and `δ_e` when `slotConv2DActiveCount H W kH kW ≠ 0`, leaving `secretLaw` unconstrained. -/
theorem succProbability_mkSlotConv2DBGVDecodeErrorGame_le
    {n m t q ℓ b B_rot B_mask B_e B_sm H W kH kW : ℕ} [NeZero q]
    (ht : t ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < t)
    (hq_decomp : t ≠ 1 → n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : t ≠ 1 → ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : t ≠ 1 →
      2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t / 2 + t * B_e)) +
        t * mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW + t * n * B_sm) < q)
    {δ_rot δ_e : ℝ≥0}
    (hδrot : t ≠ 1 → q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ∀ p,
      (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : t ≠ 1 → q ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkSlotConv2DBGVDecodeErrorGame b B_sm secretLaw rotErrLaw errLaw mask
      m_in).succProbability ≤
      if t = 1 ∨ q = 1 then 0 else
        (if 1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0 then
          ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * δ_rot else 0) +
        (if slotConv2DActiveCount H W kH kW ≠ 0 then δ_e else 0) := by
  by_cases ht1 : t = 1
  · simp [mkSlotConv2DBGVDecodeErrorGame, ht1, Game.succProbability_pure_false]
  by_cases hq1 : q = 1
  · subst hq1
    have htgt : conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc)) m_in = 0 := by
      by_cases ha0 : slotConv2DActiveCount H W kH kW = 0
      · by_contra hne
        exact (active_of_conv2DPlainPoly_ne_zero hne).2 ha0
      · have hB0 : B_mask = 0 := by
          have ht2 : 2 ≤ t := by
            have := ht ht1 ha0
            omega
          have h0 : slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t / 2 + t * B_e)) = 0 := by
            have := hbudget ht1
            omega
          have hne : slotConv2DActiveCount H W kH kW ≠ 0 ∧ 2 ^ m ≠ 0 ∧ t / 2 + t * B_e ≠ 0 :=
            ⟨ha0, pow_ne_zero m two_ne_zero, by omega⟩
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h hne.1
          rcases mul_eq_zero.mp h with h | h
          · exact (mul_eq_zero.mp h).resolve_left hne.2.1
          · exact absurd h hne.2.2
        exact conv2DPlainPoly_eq_zero_of_mask_zero (fun dr dc h l => by
          simpa [hB0] using hmask ht1 dr dc h l) m_in
    simp only [ht1, or_true, ↓reduceIte, mkSlotConv2DBGVDecodeErrorGame]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    exact toOuterMeasure_mkSlotConv2D_le_zero_of_supp t secretLaw rotErrLaw errLaw {true} _
      fun _ _ _ _ _ _ => by
        simp only [bgvDecrypt, BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero,
          mkCombine_q_one_eq_zero, centerLiftPoly, htgt, decide_eq_true_eq, not_not,
          Set.mem_singleton_iff]
        have hz : ({ coeffs := fun i =>
            ((0 : Negacyclic (ZMod 1) (2 ^ m)).coeffs i).valMinAbs } : Negacyclic ℤ (2 ^ m)) = 0 :=
          Negacyclic.ext (funext fun i => by simp [Negacyclic.coeffs_zero])
        rw [hz, map_zero]
  simp only [mkSlotConv2DBGVDecodeErrorGame, ht1, hq1, or_self, ↓reduceIte]
  rw [if_congr (active_ell_iff_of_q_ne_one hq1 (hq_decomp ht1)).symm rfl rfl]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  exact toOuterMeasure_mkSlotConv2D_bind_le (B_rot := B_rot) (B_sm := B_sm) t secretLaw
    rotErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {true} δ_rot δ_e
    (fun hgt hn0 _ => hδrot ht1 hq1 hgt hn0) (hδe ht1 hq1) _
    fun s rotKeys e_rot a e e_sm hrot he_rot he hsm => by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
      exact mkSlotConv2D_bgvDecrypt_eq (hq_decomp ht1) s rotKeys e_rot hrot he_rot mask (hmask ht1)
        ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly m_in + (t : ℤ) • e)⟩
        (centerLiftPoly m_in + (t : ℤ) • e) m_in e_sm (fun _ => by simp [MKCiphertext.phase])
        (fun _ => by
          rw [map_add, castPoly_centerLiftPoly,
            show castPoly (q := t) ((t : ℤ) • e) = 0 from castPoly_smul_self e, add_zero])
        (fun ha =>
          have : NeZero t := ⟨(ht ht1 ha).ne'⟩
          BGV.abs_encrypt_phase_le m_in (he ha)) hsm (hbudget ht1)

/-- Sub-Gaussian exponential tail corollary for `mkSlotConv2DBGVDecodeErrorGame`: requires no
positivity guards on `σ_rot, σ_e : ℝ≥0`. -/
theorem succProbability_mkSlotConv2DBGVDecodeErrorGame_le_of_subgaussian
    {n m t q ℓ b B_rot B_mask B_e B_sm H W kH kW : ℕ} [NeZero q]
    {Ω_rot Ω_e : Type*} [Finite Ω_rot] [Finite Ω_e]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (ht : t ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < t)
    (hq_decomp : t ≠ 1 → n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_rot : Ω_rot → ℤ)
    (μ_rot : Conv2DActiveKey H W kH kW → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (hsub_rot : t ≠ 1 → q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ∀ p ikl,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot p ikl).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : t ≠ 1 → q ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : t ≠ 1 → ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : t ≠ 1 →
      2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t / 2 + t * B_e)) +
        t * mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW + t * n * B_sm) < q) :
    let tail (c B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (mkSlotConv2DBGVDecodeErrorGame b B_sm secretLaw
      (fun p => (Probability.PMF.pi (μ_rot p)).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_rot (ω ((i, k), l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      mask m_in).succProbability ≤
      if t = 1 ∨ q = 1 then 0 else
        (if 1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0 then
          ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_rot σ_rot
        else 0) +
        (if slotConv2DActiveCount H W kH kW ≠ 0 then tail (2 ^ m) B_e σ_e else 0) :=
  succProbability_mkSlotConv2DBGVDecodeErrorGame_le ht hq_decomp secretLaw _ _ mask hmask m_in
    hbudget
    (fun ht1 hq1 hgt hn0 p => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot p) val_rot σ_rot B_rot
          (hsub_rot ht1 hq1 hgt hn0 p))
    (fun ht1 hq1 ha0 =>
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e ht1 hq1 ha0))

private theorem bgv_shift_t_ne_zero {n m t q ℓ b B_rot B_mask B_e B_sm H W kH kW : ℕ}
    {mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)}
    (ha0 : slotConv2DActiveCount H W kH kW ≠ 0)
    (hmask : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (hδ_ne : conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc))
      ((q : ZMod t) • (1 : Negacyclic (ZMod t) (2 ^ m))) ≠ 0)
    (hbudget :
      2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t / 2 + t * B_e + q % t)) +
        t * mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW + t * n * B_sm) < q) :
    t ≠ 0 := fun h0 => by
  subst h0
  have hBpos : 1 ≤ B_mask := Nat.pos_of_ne_zero fun hB0 =>
    hδ_ne (conv2DPlainPoly_eq_zero_of_mask_zero (fun dr dc h l => by
      simpa [hB0] using hmask dr dc h l) _)
  simp only [Nat.mod_zero, Nat.zero_div, zero_mul, add_zero, zero_add] at hbudget
  have hq_le : q ≤ slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * q) := by
    calc q = 1 * (1 * 1 * q) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pos_of_ne_zero ha0)
        (Nat.mul_le_mul (Nat.mul_le_mul Nat.one_le_two_pow hBpos) le_rfl)
  omega

/-- Exact `= 1` overflow-shift sharpness for `mkSlotConv2DBGVDecodeErrorGame`: shifting `errLaw` by
`((q / t : ℕ) : ℤ) • 1` when `conv2DPlainPoly H W (castPoly ∘ mask) ((q : ZMod t) • 1) ≠ 0`
shifts the decrypted output away from the target, forcing failure probability `1` (including at
`n = 0`). -/
theorem succProbability_mkSlotConv2DBGVDecodeErrorGame_shift_eq_one
    {n m t q ℓ b B_rot B_mask B_e B_sm H W kH kW : ℕ} [NeZero q]
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hδ_ne : conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc))
      ((q : ZMod t) • (1 : Negacyclic (ZMod t) (2 ^ m))) ≠ 0)
    (hbudget :
      2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t / 2 + t * B_e + q % t)) +
        t * mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW + t * n * B_sm) < q)
    (hδrot : 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ∀ p,
      (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ (2 ^ m) := ((q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ m))
    (mkSlotConv2DBGVDecodeErrorGame b B_sm secretLaw rotErrLaw (errLaw.map (· + e_shift)) mask
      m_in).succProbability = 1 := by
  obtain ⟨ht1, ha0⟩ := active_of_conv2DPlainPoly_ne_zero hδ_ne
  have : NeZero t := ⟨bgv_shift_t_ne_zero ha0 hmask hδ_ne hbudget⟩
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkSlotConv2DBGVDecodeErrorGame
  simp only [ht1, ↓reduceIte, _root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkSlotConv2D_bind_le (B_rot := B_rot) (B_sm := B_sm) t secretLaw
    rotErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {false} 0 0
    (fun hgt hn0 _ => hδrot hgt hn0) (fun _ => hδe) _
    fun s rotKeys e_rot a e e_sm hrot he_rot he hsm => ?_).trans_eq (by simp)
  obtain ⟨hph0, hmv, hvb⟩ := BGV.phase_encrypt_add_shift (0 : Negacyclic (ZMod q) (2 ^ m)) 0 e 1
    (he ha0) Negacyclic.abs_one_coeffs_le m_in
  have hdec := mkSlotConv2D_bgvDecrypt_eq hq_decomp s rotKeys e_rot hrot he_rot mask hmask
    ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly m_in + (t : ℤ) • (e + e_shift))⟩
    _ (m_in - (q : ZMod t) • castPoly 1) e_sm
    (fun _ => by
      rw [MKCiphertext.phase]
      dsimp only
      rw [add_sub_cancel_left]
      exact (BGV.phase_encrypt t (0 : Negacyclic (ZMod q) (2 ^ m)) 0 (e + e_shift) m_in).symm.trans
        hph0)
    (fun _ => hmv) (fun _ => hvb) hsm hbudget
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  intro heq
  rw [hdec, map_one, conv2DPlainPoly, conv2DPlainPoly] at heq
  have hsub :
      (∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then
          castPoly (q := t) (mask dr dc) *
            galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five)
              (m_in - (q : ZMod t) • (1 : Negacyclic (ZMod t) (2 ^ m)))
        else 0) =
      (∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then
          castPoly (q := t) (mask dr dc) *
            galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) m_in
        else 0) -
      conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc))
        ((q : ZMod t) • (1 : Negacyclic (ZMod t) (2 ^ m))) := by
    rw [conv2DPlainPoly]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun dr _ => Finset.sum_congr rfl fun dc _ => ?_
    split_ifs <;> simp [map_sub, mul_sub]
  rw [hsub] at heq
  exact hδ_ne (sub_eq_self.mp heq)

/-! ### 3. Multi-Key BFV 2D Convolution Decoding-Error Games -/

/-- Probabilistic 1-round smudged decoding-error `Game` for multi-key BFV `mkSlotConv2D`:
short-circuits to `PMF.pure false` only when `t = 1` (subsingleton `ZMod 1`); otherwise samples
secrets `s`, active nonzero rotation-key tables (`mkSlotConv2DRotKeysLaw` at scale `η = 1`),
uniform masks `a`, input noise `e`, and `n` smudging polynomials, and tests whether `bfvDecrypt`
fails to recover `conv2DPlainPoly H W (fun dr dc => castPoly (mask dr dc)) m_in`. -/
@[expose] noncomputable def mkSlotConv2DBFVDecodeErrorGame {n m t q ℓ H W kH kW : ℕ} [NeZero q]
    (b B_sm : ℕ) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (m_in : Negacyclic (ZMod t) (2 ^ m)) : Game :=
  if t = 1 then _root_.PMF.pure false
  else
    let target := conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc)) m_in
    secretLaw.bind fun s =>
      (mkSlotConv2DRotKeysLaw 1 b s rotErrLaw).bind fun rotKeys =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          errLaw.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              let ct : MKCiphertext n (2 ^ m) q :=
                ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + e)⟩
              let ct' := mkSlotConv2D b ℓ H W rotKeys mask ct
              _root_.PMF.pure (decide
                (bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i)) ≠ target))

/-- Guarded tail union bound for `mkSlotConv2DBFVDecodeErrorGame`: collapses to `0` at `t = 1` or
`q = 1`; otherwise (requiring `0 < t` when `slotConv2DActiveCount H W kH kW ≠ 0`), charges
`(slotConv2DActiveCount H W kH kW - 1) * δ_rot` when `1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0`,
and `δ_e` when `slotConv2DActiveCount H W kH kW ≠ 0`, leaving `secretLaw` unconstrained. -/
theorem succProbability_mkSlotConv2DBFVDecodeErrorGame_le
    {n m t q ℓ b B_rot B_mask B_e B_sm H W kH kW : ℕ} [NeZero q]
    (ht : t ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < t)
    (hq_decomp : t ≠ 1 → n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : t ≠ 1 → ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : t ≠ 1 →
      2 * (t * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * B_e) +
          mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW + n * B_sm) +
        (q % t) * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t - 1)))) < q)
    {δ_rot δ_e : ℝ≥0}
    (hδrot : t ≠ 1 → q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ∀ p,
      (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : t ≠ 1 → q ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkSlotConv2DBFVDecodeErrorGame b B_sm secretLaw rotErrLaw errLaw mask
      m_in).succProbability ≤
      if t = 1 ∨ q = 1 then 0 else
        (if 1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0 then
          ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * δ_rot else 0) +
        (if slotConv2DActiveCount H W kH kW ≠ 0 then δ_e else 0) := by
  by_cases ht1 : t = 1
  · simp [mkSlotConv2DBFVDecodeErrorGame, ht1, Game.succProbability_pure_false]
  by_cases hq1 : q = 1
  · subst hq1
    have htgt : conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc)) m_in = 0 := by
      by_cases ha0 : slotConv2DActiveCount H W kH kW = 0
      · by_contra hne
        exact (active_of_conv2DPlainPoly_ne_zero hne).2 ha0
      · have hB0 : B_mask = 0 := by
          have ht2 : 2 ≤ t := by
            have := ht ht1 ha0
            omega
          have h0 : (1 % t) * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t - 1))) =
              0 := by
            have := hbudget ht1
            omega
          have hm1 : 1 % t = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1, one_mul] at h0
          have hne : slotConv2DActiveCount H W kH kW ≠ 0 ∧ 2 ^ m ≠ 0 ∧ t - 1 ≠ 0 :=
            ⟨ha0, pow_ne_zero m two_ne_zero, by omega⟩
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h hne.1
          rcases mul_eq_zero.mp h with h | h
          · exact (mul_eq_zero.mp h).resolve_left hne.2.1
          · exact absurd h hne.2.2
        exact conv2DPlainPoly_eq_zero_of_mask_zero (fun dr dc h l => by
          simpa [hB0] using hmask ht1 dr dc h l) m_in
    simp only [ht1, or_true, ↓reduceIte, mkSlotConv2DBFVDecodeErrorGame]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    exact toOuterMeasure_mkSlotConv2D_le_zero_of_supp 1 secretLaw rotErrLaw errLaw {true} _
      fun s rks a e e_sm _ => by
        let ct : MKCiphertext n (2 ^ m) 1 :=
          ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta 1 t : ℤ) • BFV.plainLift m_in + e)⟩
        let ct' := mkSlotConv2D b ℓ H W rks mask ct
        have h0 : bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i)) = 0 :=
          Negacyclic.ext (funext fun l => by
            simp [bfvDecrypt, BFV.decrypt, Ciphertext.phase, mkCombine_q_one_eq_zero,
              Negacyclic.coeffs_zero, ZMod.modulusSwitch])
        simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
        exact h0.trans htgt.symm
  simp only [mkSlotConv2DBFVDecodeErrorGame, ht1, hq1, or_self, ↓reduceIte]
  rw [if_congr (active_ell_iff_of_q_ne_one hq1 (hq_decomp ht1)).symm rfl rfl]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  exact toOuterMeasure_mkSlotConv2D_bind_le (B_rot := B_rot) (B_sm := B_sm) 1 secretLaw
    rotErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {true} δ_rot δ_e
    (fun hgt hn0 _ => hδrot ht1 hq1 hgt hn0) (hδe ht1 hq1) _
    fun s rotKeys e_rot a e e_sm hrot he_rot he hsm => by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
      exact mkSlotConv2D_bfvDecrypt_eq (ht ht1) (hq_decomp ht1) s rotKeys e_rot
        (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot mask (hmask ht1)
        ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + e)⟩
        m_in e e_sm (fun _ => by simp [MKCiphertext.phase]) he hsm (hbudget ht1)

/-- Sub-Gaussian exponential tail corollary for `mkSlotConv2DBFVDecodeErrorGame`: requires no
positivity guards on `σ_rot, σ_e : ℝ≥0`. -/
theorem succProbability_mkSlotConv2DBFVDecodeErrorGame_le_of_subgaussian
    {n m t q ℓ b B_rot B_mask B_e B_sm H W kH kW : ℕ} [NeZero q]
    {Ω_rot Ω_e : Type*} [Finite Ω_rot] [Finite Ω_e]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (ht : t ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < t)
    (hq_decomp : t ≠ 1 → n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_rot : Ω_rot → ℤ)
    (μ_rot : Conv2DActiveKey H W kH kW → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (hsub_rot : t ≠ 1 → q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ∀ p ikl,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot p ikl).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : t ≠ 1 → q ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : t ≠ 1 → ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : t ≠ 1 →
      2 * (t * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * B_e) +
          mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW + n * B_sm) +
        (q % t) * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t - 1)))) < q) :
    let tail (c B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (mkSlotConv2DBFVDecodeErrorGame b B_sm secretLaw
      (fun p => (Probability.PMF.pi (μ_rot p)).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_rot (ω ((i, k), l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      mask m_in).succProbability ≤
      if t = 1 ∨ q = 1 then 0 else
        (if 1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0 then
          ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_rot σ_rot
        else 0) +
        (if slotConv2DActiveCount H W kH kW ≠ 0 then tail (2 ^ m) B_e σ_e else 0) :=
  succProbability_mkSlotConv2DBFVDecodeErrorGame_le ht hq_decomp secretLaw _ _ mask hmask m_in
    hbudget
    (fun ht1 hq1 hgt hn0 p => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot p) val_rot σ_rot B_rot
          (hsub_rot ht1 hq1 hgt hn0 p))
    (fun ht1 hq1 ha0 =>
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e ht1 hq1 ha0))

/-- Exact `= 1` overflow-shift sharpness for `mkSlotConv2DBFVDecodeErrorGame`: shifting `errLaw` by
`(BFV.delta q t : ℤ) • BFV.plainLift δm` when `conv2DPlainPoly H W (castPoly ∘ mask) δm ≠ 0`
shifts the decrypted output away from the target, forcing failure probability `1` (including at
`n = 0`). -/
theorem succProbability_mkSlotConv2DBFVDecodeErrorGame_shift_eq_one
    {n m t q ℓ b B_rot B_mask B_e B_sm H W kH kW : ℕ} [NeZero t] [NeZero q]
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (m_in δm : Negacyclic (ZMod t) (2 ^ m))
    (hδ_ne : conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc)) δm ≠ 0)
    (hbudget :
      2 * (t * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (B_e + q % t)) +
          mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW + n * B_sm) +
        (q % t) * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t - 1)))) < q)
    (hδrot : 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ∀ p,
      (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (mkSlotConv2DBFVDecodeErrorGame b B_sm secretLaw rotErrLaw (errLaw.map (· + e_shift)) mask
      m_in).succProbability = 1 := by
  obtain ⟨ht1, ha0⟩ := active_of_conv2DPlainPoly_ne_zero hδ_ne
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkSlotConv2DBFVDecodeErrorGame
  simp only [ht1, ↓reduceIte, _root_.PMF.bind_map, Function.comp_def]
  refine (toOuterMeasure_mkSlotConv2D_bind_le (B_rot := B_rot) (B_sm := B_sm) 1 secretLaw
    rotErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {false} 0 0
    (fun hgt hn0 _ => hδrot hgt hn0) (fun _ => hδe) _
    fun s rotKeys e_rot a e e_sm hrot he_rot he hsm => ?_).trans_eq (by simp)
  obtain ⟨hv_ph, hv_bd⟩ := BFV.phase_encrypt_add_shift (0 : Negacyclic (ZMod q) (2 ^ m)) 0 e
    (he ha0) m_in δm
  have hdec := mkSlotConv2D_bfvDecrypt_eq (fun _ => Nat.pos_of_ne_zero (NeZero.ne t)) hq_decomp s
    rotKeys e_rot
    (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot mask hmask
    ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + (e + e_shift))⟩
    (m_in + δm) _ e_sm
    (fun _ => by simpa [e_shift, MKCiphertext.phase, BFV.encrypt, Ciphertext.phase] using hv_ph)
    (fun _ => hv_bd) hsm hbudget
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  intro heq
  rw [hdec, conv2DPlainPoly_add] at heq
  exact hδ_ne (add_eq_left.mp heq)

/-! ### 4. Multi-Key CKKS 2D Convolution Decoding-Error Games -/

open Classical in
/-- Probabilistic 1-round smudged approximate decoding-error `Game` for multi-key CKKS
`mkSlotConv2D`: short-circuits to `PMF.pure false` only when `m = 0` (empty slot index `Fin 0`);
otherwise samples secrets `s`, active nonzero rotation-key tables (`mkSlotConv2DRotKeysLaw` at
scale `η = 1`), uniform masks `a`, input noise `e`, and `n` smudging polynomials, and returns
`true` iff some slot of `mkCKKSDecrypt` deviates from
`pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0` by strictly more than `ε`. -/
@[expose] noncomputable def mkSlotConv2DCKKSDecodeErrorGame {n m q ℓ H W kH kW : ℕ} [NeZero q]
    (hHW : H * W = 2 ^ m / 2) (b B_sm : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (v_msg : Negacyclic ℤ (2 ^ m)) (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    (Δ_m Δ_x ε : ℝ) : Game :=
  if m = 0 then _root_.PMF.pure false
  else
    let target := pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0
    secretLaw.bind fun s =>
      (mkSlotConv2DRotKeysLaw 1 b s rotErrLaw).bind fun rotKeys =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          errLaw.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              let ct : MKCiphertext n (2 ^ m) q := ⟨a, (∑ i, a i * s i) + castPoly (v_msg + e)⟩
              let ct' := mkSlotConv2D b ℓ H W rotKeys mask ct
              let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) (Δ_m * Δ_x) ct'
                (fun i => mkPartial 1 ct' i (s i) (e_sm i))
              _root_.PMF.pure (decide (∃ j : Fin (2 ^ m / 2), ε < ‖dec j - target j‖))

private theorem ckks_zero_err_of_q_one {n m ℓ b B_rot B_mask B_sm H W kH kW : ℕ}
    (hHW : H * W = 2 ^ m / 2)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    (v_in : Negacyclic ℤ (2 ^ m))
    {Δ_m Δ_x B_x E_m E_in : ℝ} (hΔ_m : 0 < Δ_m) (hΔ_x : 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hvin : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hnowrap :
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      (Δ_m * Δ_x) * (K_norm * B_x) +
        (Δ_m * K_norm * E_in +
          (slotConv2DActiveCount H W kH kW : ℝ) * (Δ_x * B_x * E_m + E_m * E_in) +
          (mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW : ℝ)) +
        (n : ℝ) * (B_sm : ℝ) < ((1 : ℕ) : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖ ≤
      mkSlotConv2DCkksErr n (2 ^ m) b ℓ B_rot B_mask B_sm H W kernel Δ_m Δ_x B_x E_m E_in /
        (Δ_m * Δ_x) := by
  have hdec := mkSlotConv2D_ckksDecrypt_error_le (n := 0) (q := 1) (b := b) (ℓ := ℓ)
    (B_ksk := B_rot) (B_mask := B_mask) (B_sm := B_sm) hHW (fun h => absurd rfl h)
    Fin.elim0 (fun _ _ => Fin.elim0) (fun _ _ => Fin.elim0)
    (fun _ _ _ _ i => i.elim0) (fun _ _ _ _ i => i.elim0)
    mask (fun h => absurd rfl h) kernel img hΔ_m hΔ_x hmask_approx
    ⟨Fin.elim0, 0⟩ v_in Fin.elim0
    (fun _ => Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)) hvin himg
    (fun i => i.elim0)
    (by
      dsimp only at hnowrap ⊢
      have h0 : mkSlotConv2DNoise 0 (2 ^ m) b ℓ B_rot B_mask H W kH kW = 0 := by
        simp [mkSlotConv2DNoise, mkAutomorphNoiseBound]
      have h1 : (0 : ℝ) ≤ (mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW : ℝ) :=
        Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (n : ℝ) * (B_sm : ℝ) := by positivity
      simp only [h0, Nat.cast_zero, add_zero, zero_mul] at hnowrap ⊢
      linarith) j
  let ct0 := mkSlotConv2D b ℓ H W (fun _ _ => Fin.elim0) mask (⟨Fin.elim0, 0⟩ : MKCiphertext 0 _ 1)
  have hzero := mkCKKSDecrypt_q_one_eq_zero (Δ_m * Δ_x) ct0
    (fun p => mkPartial 1 ct0 p (Fin.elim0 p) (Fin.elim0 p)) j
  change ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) (Δ_m * Δ_x) ct0
      (fun p => mkPartial 1 ct0 p (Fin.elim0 p) (Fin.elim0 p)) j -
      pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖ ≤ _ at hdec
  rw [hzero, zero_sub, norm_neg] at hdec
  refine hdec.trans (div_le_div_of_nonneg_right ?_ (mul_pos hΔ_m hΔ_x).le)
  unfold mkSlotConv2DCkksErr ckksConv2DApproxErrBound
  have hs : slotConv2DNoise (2 ^ m) b ℓ 0 B_mask H W kH kW ≤
      slotConv2DNoise (2 ^ m) b ℓ (n * B_rot) B_mask H W kH kW := by
    unfold slotConv2DNoise
    gcongr
    exact Nat.zero_le _
  have hs' : ((2 ^ m : ℕ) : ℝ) * (slotConv2DNoise (2 ^ m) b ℓ 0 B_mask H W kH kW : ℝ) ≤
      ((2 ^ m : ℕ) : ℝ) * (slotConv2DNoise (2 ^ m) b ℓ (n * B_rot) B_mask H W kH kW : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (Nat.cast_nonneg _)
  have hsm : (0 : ℝ) ≤ (2 ^ m : ℕ) * ((n : ℝ) * (B_sm : ℝ)) := by positivity
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  linarith

/-- Guarded tail union bound for `mkSlotConv2DCKKSDecodeErrorGame`: collapses to `0` at `m = 0`;
for `m ≠ 0`, charges `(slotConv2DActiveCount H W kH kW - 1) * δ_rot` when
`q ≠ 1 ∧ 1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0`, and `δ_e` when
`slotConv2DActiveCount H W kH kW ≠ 0`, leaving `secretLaw` unconstrained. -/
theorem succProbability_mkSlotConv2DCKKSDecodeErrorGame_le
    {n m q ℓ b B_rot B_mask B_sm H W kH kW : ℕ} [NeZero q]
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : q ≠ 1 → n ≠ 0 → ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (v_msg : Negacyclic ℤ (2 ^ m)) (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_in ε : ℝ} (hΔ_m : m ≠ 0 → 0 < Δ_m) (hΔ_x : m ≠ 0 → 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hnowrap : m ≠ 0 →
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      (Δ_m * Δ_x) * (K_norm * B_x) +
        (Δ_m * K_norm * E_in +
          (slotConv2DActiveCount H W kH kW : ℝ) * (Δ_x * B_x * E_m + E_m * E_in) +
          (mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW : ℝ)) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hε : m ≠ 0 →
      mkSlotConv2DCkksErr n (2 ^ m) b ℓ B_rot B_mask B_sm H W kernel Δ_m Δ_x B_x E_m E_in /
        (Δ_m * Δ_x) ≤ ε)
    {δ_rot δ_e : ℝ≥0}
    (hδrot : q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ∀ p,
      (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : slotConv2DActiveCount H W kH kW ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e) j -
          (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in} ≤ δ_e) :
    (mkSlotConv2DCKKSDecodeErrorGame hHW b B_sm secretLaw rotErrLaw errLaw mask v_msg kernel img
      Δ_m Δ_x ε).succProbability ≤
      if m = 0 then 0 else
        (if q ≠ 1 ∧ 1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0 then
          ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * δ_rot else 0) +
        (if slotConv2DActiveCount H W kH kW ≠ 0 then δ_e else 0) := by
  by_cases hm0 : m = 0
  · simp [mkSlotConv2DCKKSDecodeErrorGame, hm0, Game.succProbability_pure_false]
  by_cases hq1 : q = 1
  · subst hq1
    simp only [mkSlotConv2DCKKSDecodeErrorGame, hm0, ne_eq, not_true_eq_false, false_and,
      ↓reduceIte, zero_add]
    by_cases hbad : ∃ e₀, slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e₀) j -
          (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in
    · obtain ⟨e₀, he₀⟩ := hbad
      refine (Game.succProbability_le_of_toOuterMeasure_true_le
        (toOuterMeasure_mkSlotConv2D_le_zero_of_supp 1 secretLaw rotErrLaw errLaw {true} _
          fun _ _ _ _ _ _ => ?_)).trans zero_le
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
      intro j
      rw [mkCKKSDecrypt_q_one_eq_zero, zero_sub, norm_neg]
      exact (ckks_zero_err_of_q_one hHW mask kernel img (v_msg + e₀) (hΔ_m hm0) (hΔ_x hm0)
        hmask_approx he₀ himg (hnowrap hm0) j).trans (hε hm0)
    · have ha0 : slotConv2DActiveCount H W kH kW ≠ 0 := fun h0 => hbad ⟨0, fun h => absurd h0 h⟩
      simp only [ha0]
      have h1 : (1 : ℝ≥0) ≤ δ_e := by
        have huniv : {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ j : Fin (2 ^ m / 2),
            ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e) j -
              (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in} = Set.univ :=
          Set.eq_univ_of_forall fun e he => hbad ⟨e, fun _ => he⟩
        have hm := hδe ha0
        rw [huniv, _root_.PMF.toOuterMeasure_apply] at hm
        simp only [Set.indicator_univ, _root_.PMF.tsum_coe] at hm
        exact_mod_cast hm
      refine (Game.succProbability_le_of_toOuterMeasure_true_le ?_).trans h1
      rw [_root_.PMF.toOuterMeasure_apply]
      calc ∑' x, ({true} : Set Bool).indicator _ x
          ≤ ∑' x, _ := tsum_le_tsum fun x => Set.indicator_le_self _ _ x
        _ = 1 := _root_.PMF.tsum_coe _
  simp only [mkSlotConv2DCKKSDecodeErrorGame, hm0, hq1, ne_eq, not_false_eq_true, true_and,
    ↓reduceIte]
  rw [if_congr (active_ell_iff_of_q_ne_one hq1 hq_decomp).symm rfl rfl]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  exact toOuterMeasure_mkSlotConv2D_bind_le (B_rot := B_rot) (B_sm := B_sm) 1 secretLaw
    rotErrLaw errLaw
    (fun e => ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e) j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    {true} δ_rot δ_e (fun hgt hn0 _ => hδrot hq1 hgt hn0) hδe _
    fun s rotKeys e_rot a e e_sm hrot he_rot he hsm => by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
      exact fun j => (mkSlotConv2D_ckksDecrypt_error_le hHW hq_decomp s rotKeys e_rot
        (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot mask (hmask_bd hq1) kernel img
        (hΔ_m hm0) (hΔ_x hm0) hmask_approx
        ⟨a, (∑ i, a i * s i) + castPoly (v_msg + e)⟩ (v_msg + e) e_sm
        (fun _ => by simp [MKCiphertext.phase]) he himg hsm (hnowrap hm0) j).trans (hε hm0)

/-- Sub-Gaussian exponential tail corollary for `mkSlotConv2DCKKSDecodeErrorGame`: collapses to
`0` at `m = 0` or `q = 1` and requires no positivity guards on `σ_rot, σ_e : ℝ≥0`. -/
theorem succProbability_mkSlotConv2DCKKSDecodeErrorGame_le_of_subgaussian
    {n m q ℓ b B_rot B_mask B_e B_sm H W kH kW : ℕ} [NeZero q]
    {Ω_rot Ω_e : Type*} [Finite Ω_rot] [Finite Ω_e]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_rot : Ω_rot → ℤ)
    (μ_rot : Conv2DActiveKey H W kH kW → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (hsub_rot : q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ∀ p ikl,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot p ikl).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : q ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : q ≠ 1 → n ≠ 0 → ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (v_msg : Negacyclic ℤ (2 ^ m)) (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_msg ε : ℝ} (hΔ_m : m ≠ 0 → 0 < Δ_m) (hΔ_x : m ≠ 0 → 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hE_msg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_msg j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_msg)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hnowrap : m ≠ 0 →
      let E_in := E_msg + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      (Δ_m * Δ_x) * (K_norm * B_x) +
        (Δ_m * K_norm * E_in +
          (slotConv2DActiveCount H W kH kW : ℝ) * (Δ_x * B_x * E_m + E_m * E_in) +
          (mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW : ℝ)) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hε : m ≠ 0 →
      mkSlotConv2DCkksErr n (2 ^ m) b ℓ B_rot B_mask B_sm H W kernel Δ_m Δ_x B_x E_m
        (E_msg + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)) / (Δ_m * Δ_x) ≤ ε) :
    let tail (c B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (mkSlotConv2DCKKSDecodeErrorGame hHW b B_sm secretLaw
      (fun p => (Probability.PMF.pi (μ_rot p)).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_rot (ω ((i, k), l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      mask v_msg kernel img Δ_m Δ_x ε).succProbability ≤
      if m = 0 ∨ q = 1 then 0 else
        (if 1 < slotConv2DActiveCount H W kH kW ∧ n ≠ 0 then
          ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_rot σ_rot
        else 0) +
        (if slotConv2DActiveCount H W kH kW ≠ 0 then tail (2 ^ m) B_e σ_e else 0) := by
  by_cases hm0 : m = 0
  · simp [mkSlotConv2DCKKSDecodeErrorGame, hm0, Game.succProbability_pure_false]
  by_cases hq1 : q = 1
  · subst hq1
    simp only [hm0, or_true, ↓reduceIte, mkSlotConv2DCKKSDecodeErrorGame]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    exact toOuterMeasure_mkSlotConv2D_le_zero_of_supp 1 secretLaw _ _ {true} _ fun _ _ _ _ _ _ => by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
      intro j
      rw [mkCKKSDecrypt_q_one_eq_zero, zero_sub, norm_neg]
      exact (ckks_zero_err_of_q_one hHW mask kernel img v_msg (hΔ_m hm0) (hΔ_x hm0) hmask_approx
        (fun ha0 l => (hE_msg ha0 l).trans (le_add_of_nonneg_right (by positivity)))
        himg (hnowrap hm0) j).trans (hε hm0)
  simp only [hm0, hq1, or_self, ne_eq, ↓reduceIte]
  have hle := succProbability_mkSlotConv2DCKKSDecodeErrorGame_le hHW hq_decomp secretLaw _ _ mask
    hmask_bd v_msg kernel img hΔ_m hΔ_x hmask_approx himg hnowrap hε
    (fun hq' hgt hn0 p => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot p) val_rot σ_rot B_rot
          (hsub_rot hq' hgt hn0 p))
    (fun ha0 => by
      have hsub : {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ j : Fin (2 ^ m / 2),
          ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e) j -
            (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤
            E_msg + ((2 ^ m : ℕ) : ℝ) * (B_e : ℝ)} ⊆
          {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} := fun e he hbd => he fun j => by
        rw [map_add, Pi.add_apply, add_sub_right_comm]
        exact (norm_add_le _ _).trans (add_le_add (hE_msg ha0 j)
          (norm_embedInt_le (pow_ne_zero m two_ne_zero) e (fun i => by exact_mod_cast hbd i) j))
      exact (MeasureTheory.OuterMeasure.mono _ hsub).trans
        (RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hq1 ha0)))
  simpa only [hm0, hq1, ne_eq, not_false_eq_true, true_and, mul_assoc, ↓reduceIte] using hle

/-- Exact `= 1` failure sharpness for `mkSlotConv2DCKKSDecodeErrorGame`: shifting `errLaw` by
`e_shift` (so `v_msg + e_shift + e` approximates `Δ_x * pack2D hHW (fun _ => img') 0` within `E_in`)
forces every supported sample to fail whenever `ε + mkSlotConv2DCkksErr ... / (Δ_m * Δ_x)` is
strictly below the slot-`j₀` output shift (including at `n = 0`). -/
theorem succProbability_mkSlotConv2DCKKSDecodeErrorGame_shift_eq_one
    {n m q ℓ b B_rot B_mask B_sm H W kH kW : ℕ} [NeZero q]
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : q ≠ 1 → n ≠ 0 → ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (v_msg e_shift : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img img' : Fin H → Fin W → ℂ) (j₀ : Fin (2 ^ m / 2))
    {Δ_m Δ_x B_x E_m E_in ε : ℝ} (hΔ_m : 0 < Δ_m) (hΔ_x : 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (himg' : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img' r c‖ ≤ B_x)
    (hnowrap :
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      (Δ_m * Δ_x) * (K_norm * B_x) +
        (Δ_m * K_norm * E_in +
          (slotConv2DActiveCount H W kH kW : ℝ) * (Δ_x * B_x * E_m + E_m * E_in) +
          (mkSlotConv2DNoise n (2 ^ m) b ℓ B_rot B_mask H W kH kW : ℝ)) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (hshift :
      ε + mkSlotConv2DCkksErr n (2 ^ m) b ℓ B_rot B_mask B_sm H W kernel Δ_m Δ_x B_x E_m E_in /
          (Δ_m * Δ_x) <
        ‖pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img')) 0 j₀ -
          pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j₀‖)
    (hδrot : q ≠ 1 → 1 < slotConv2DActiveCount H W kH kW → n ≠ 0 → ∀ p,
      (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ 0)
    (hδe : slotConv2DActiveCount H W kH kW ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e_shift + e) j -
          (Δ_x : ℂ) * pack2D hHW (fun _ => img') 0 j‖ ≤ E_in} ≤ 0) :
    (mkSlotConv2DCKKSDecodeErrorGame hHW b B_sm secretLaw rotErrLaw (errLaw.map (· + e_shift)) mask
      v_msg kernel img Δ_m Δ_x ε).succProbability = 1 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (one_le_of_fin_half j₀)
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold mkSlotConv2DCKKSDecodeErrorGame
  simp only [hm0, ↓reduceIte, _root_.PMF.bind_map, Function.comp_def]
  by_cases hq1 : q = 1
  · subst hq1
    refine toOuterMeasure_mkSlotConv2D_le_zero_of_supp 1 secretLaw rotErrLaw errLaw {false} _
      fun _ _ _ e _ he => ?_
    have hvin : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e_shift + e) j -
          (Δ_x : ℂ) * pack2D hHW (fun _ => img') 0 j‖ ≤ E_in := fun ha0 => by
      by_contra hnot
      have hpos : (0 : ℝ≥0∞) < errLaw e :=
        pos_iff_ne_zero.mpr ((_root_.PMF.mem_support_iff errLaw e).mp he)
      have hsub : ({e} : Set (Negacyclic ℤ (2 ^ m))) ⊆
          {e' | ¬ ∀ j : Fin (2 ^ m / 2),
            ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e_shift + e') j -
              (Δ_x : ℂ) * pack2D hHW (fun _ => img') 0 j‖ ≤ E_in} :=
        Set.singleton_subset_iff.mpr hnot
      have hle : errLaw e ≤ errLaw.toOuterMeasure {e' | ¬ ∀ j : Fin (2 ^ m / 2),
          ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e_shift + e') j -
            (Δ_x : ℂ) * pack2D hHW (fun _ => img') 0 j‖ ≤ E_in} :=
        calc errLaw e = errLaw.toOuterMeasure {e} :=
              (_root_.PMF.toOuterMeasure_apply_singleton errLaw e).symm
          _ ≤ errLaw.toOuterMeasure {e' | ¬ ∀ j : Fin (2 ^ m / 2),
              ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e_shift + e') j -
                (Δ_x : ℂ) * pack2D hHW (fun _ => img') 0 j‖ ≤ E_in} :=
              MeasureTheory.OuterMeasure.mono _ hsub
      exact not_lt_of_ge (hle.trans (hδe ha0)) hpos
    have hdec := ckks_zero_err_of_q_one hHW mask kernel img' (v_msg + e_shift + e) hΔ_m hΔ_x
      hmask_approx hvin himg' hnowrap j₀
    have hdec' : ‖(0 : ℂ) -
        pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img')) 0 j₀‖ ≤
        mkSlotConv2DCkksErr n (2 ^ m) b ℓ B_rot B_mask B_sm H W kernel Δ_m Δ_x B_x E_m E_in /
          (Δ_m * Δ_x) := by
      simpa only [zero_sub, norm_neg] using hdec
    have hgt := CKKS.norm_sub_triangle_of_lt hdec' hshift
    exact fun hf => (decide_eq_false_iff_not.mp (Set.mem_singleton_iff.mp hf))
      ⟨j₀, by simpa only [mkCKKSDecrypt_q_one_eq_zero] using hgt⟩
  refine (toOuterMeasure_mkSlotConv2D_bind_le (B_rot := B_rot) (B_sm := B_sm) 1 secretLaw
    rotErrLaw errLaw
    (fun e => ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e_shift + e) j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img') 0 j‖ ≤ E_in)
    {false} 0 0 (fun hgt hn0 _ => hδrot hq1 hgt hn0) hδe _
    fun s rotKeys e_rot a e e_sm hrot he_rot he hsm => ?_).trans_eq (by simp)
  have hdec := mkSlotConv2D_ckksDecrypt_error_le hHW hq_decomp s rotKeys e_rot
    (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot mask (hmask_bd hq1) kernel img' hΔ_m
    hΔ_x hmask_approx ⟨a, (∑ i, a i * s i) + castPoly (v_msg + (e + e_shift))⟩
    (v_msg + e_shift + e) e_sm
    (fun _ => by
      simp only [MKCiphertext.phase, add_sub_cancel_left]
      rw [add_assoc, add_comm e e_shift, ← add_assoc])
    he himg' hsm hnowrap j₀
  have hgt := CKKS.norm_sub_triangle_of_lt hdec hshift
  exact fun hf => (decide_eq_false_iff_not.mp (Set.mem_singleton_iff.mp hf)) ⟨j₀, hgt⟩

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private def witC2DCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem witC2DCoin_poly_tail_zero {d : ℕ} :
    ((Probability.PMF.pi fun _ : Fin d => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun l => witC2DCoin (ω l)).toOuterMeasure
        {e | ¬ ∀ l, |e.coeffs l| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
    obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
    exact fun l => by cases h : ω l <;> simp [witC2DCoin, h]

private theorem witC2DCoin_mat_tail_zero {n ℓ d : ℕ} :
    ((Probability.PMF.pi fun _ : (Fin n × Fin ℓ) × Fin d =>
        Probability.PMF.uniformOfFintype Bool).map
      fun ω i k => Negacyclic.ofCoeffs fun l => witC2DCoin (ω ((i, k), l))).toOuterMeasure
        {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
    obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
    exact fun i j l => by cases h : ω ((i, j), l) <;> simp [witC2DCoin, h]

private theorem witC2D_tail_lt_one {k c d : ℕ} (h : 2 * (k * c + d) < 2 ^ 18) :
    let tail (a : ℕ) := Real.toNNReal ((a : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
    ((k : ℝ≥0) * tail c) + tail d < 1 := by
  have hinv : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 := by
    rw [NNReal.coe_one]
    exact Real.exp_le_half_pow 18 (by norm_num)
  have hsum_r : ((k : ℝ) * c + d) * (2 * (1 / 2 : ℝ) ^ 18) < 1 := by
    have hr : (2 : ℝ) * ((k : ℝ) * c + d) < (2 : ℝ) ^ 18 := by exact_mod_cast h
    norm_num at hr ⊢
    linarith
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one] at hinv ⊢
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2))
    (Nat.cast_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2))
    (Nat.cast_nonneg d)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem witC2D_one_mask_ne_zero {t c : ℕ} (hc : ¬ t ∣ 4 * c) :
    conv2DPlainPoly (m := 3) (kH := 2) (kW := 2) 2 2
      (fun _ _ => castPoly (q := t) (1 : Negacyclic ℤ (2 ^ 3)))
      ((c : ZMod t) • (1 : Negacyclic (ZMod t) (2 ^ 3))) ≠ 0 := by
  intro heq
  have hsum : conv2DPlainPoly (m := 3) (kH := 2) (kW := 2) 2 2
      (fun _ _ => castPoly (q := t) (1 : Negacyclic ℤ (2 ^ 3)))
      ((c : ZMod t) • (1 : Negacyclic (ZMod t) (2 ^ 3))) =
      ((4 * c : ℕ) : ZMod t) • (1 : Negacyclic (ZMod t) (2 ^ 3)) := by
    have hc_eq : (c : ZMod t) • (1 : Negacyclic (ZMod t) (2 ^ 3)) =
        ((c : ℕ) : Negacyclic (ZMod t) (2 ^ 3)) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_one]
    simp only [conv2DPlainPoly, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, show 0 < 2 by decide,
      show 1 < 2 by decide, and_self, ↓reduceIte, map_one, one_mul, hc_eq, map_natCast]
    rw [← Nat.cast_add, ← Nat.cast_add, ← nsmul_one, ← Nat.cast_smul_eq_nsmul (ZMod t)]
    congr 2
    ring
  rw [hsum] at heq
  exact BGV.sub_natSmul_ne_self_of_not_dvd (0 : Negacyclic (ZMod t) (2 ^ 3)) 1 ⟨0, by decide⟩
    (by simp [Negacyclic.coeffs_one]) hc (by rw [heq, sub_zero])

-- W1a: Non-degenerate `n = 2, m = 3, d = 8, H = W = kH = kW = 2, t = 17, q = 2 ^ 30, b = 1`,
-- `ℓ = 30, B_sm = 1`, fair `±1` Rademacher coins (`σ = 1, B = 5`): `< 1` sub-Gaussian tail for
-- both BGV and BFV `mkSlotConv2D`.
private example :
    let q : ℕ := 2 ^ 30
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 30) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witC2DCoin (ω ((i, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witC2DCoin (ω l)
    let mask : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 3) := fun _ _ => 1
    let mIn : Negacyclic (ZMod 17) (2 ^ 3) := Negacyclic.ofCoeffs ![1, 2, 0, 3, 4, 1, 2, 1]
    (mkSlotConv2DBGVDecodeErrorGame (q := q) (H := 2) (W := 2) 1 1 sLaw (fun _ => rLaw) eLaw mask
      mIn).succProbability < 1 ∧
    (mkSlotConv2DBFVDecodeErrorGame (q := q) (H := 2) (W := 2) 1 1 sLaw (fun _ => rLaw) eLaw mask
      mIn).succProbability < 1 := by
  intro q sLaw rLaw eLaw mask mIn
  have hlt := witC2D_tail_lt_one (k := 3) (c := 2 * 30 * 2 ^ 3) (d := 2 ^ 3) (by decide)
  have hbgv := succProbability_mkSlotConv2DBGVDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 30) (b := 1) (B_rot := 5) (B_mask := 1) (B_e := 5)
    (B_sm := 1) (H := 2) (W := 2) (kH := 2) (kW := 2)
    (fun _ _ => by decide) (fun _ _ _ => by decide)
    sLaw witC2DCoin (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witC2DCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) mask
    (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) mIn
    (fun _ => by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound, q])
  have hbfv := succProbability_mkSlotConv2DBFVDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 30) (b := 1) (B_rot := 5) (B_mask := 1) (B_e := 5)
    (B_sm := 1) (H := 2) (W := 2) (kH := 2) (kW := 2)
    (fun _ _ => by decide) (fun _ _ _ => by decide)
    sLaw witC2DCoin (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witC2DCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) mask
    (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) mIn
    (fun _ => by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound, q])
  exact ⟨lt_of_le_of_lt (by
      simpa only [(show (17 : ℕ) ≠ 1 by decide), (show q ≠ 1 by decide), or_self,
        (show 1 < slotConv2DActiveCount 2 2 2 2 by decide),
        (show slotConv2DActiveCount 2 2 2 2 ≠ 0 by decide),
        (show slotConv2DActiveCount 2 2 2 2 - 1 = 3 by decide), (show (2 : ℕ) ≠ 0 by decide),
        and_self, ne_eq, not_false_eq_true, ↓reduceIte]
        using hbgv) hlt,
    lt_of_le_of_lt (by
      simpa only [(show (17 : ℕ) ≠ 1 by decide), (show q ≠ 1 by decide), or_self,
        (show 1 < slotConv2DActiveCount 2 2 2 2 by decide),
        (show slotConv2DActiveCount 2 2 2 2 ≠ 0 by decide),
        (show slotConv2DActiveCount 2 2 2 2 - 1 = 3 by decide), (show (2 : ℕ) ≠ 0 by decide),
        and_self, ne_eq, not_false_eq_true, ↓reduceIte]
        using hbfv) hlt⟩

-- W1b: Exact `= 1` overflow-shift failure for both BGV (`q % 17 = 13 ≠ 0`) and BFV
-- `mkSlotConv2D` at `n = 2, m = 3, H = W = kH = kW = 2, t = 17, q = 2 ^ 30, b = 1, ℓ = 30`.
private example :
    let q : ℕ := 2 ^ 30
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 30) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witC2DCoin (ω ((i, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witC2DCoin (ω l)
    let mask : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 3) := fun _ _ => 1
    let mIn : Negacyclic (ZMod 17) (2 ^ 3) := Negacyclic.ofCoeffs ![1, 2, 0, 3, 4, 1, 2, 1]
    let eBGV : Negacyclic ℤ (2 ^ 3) := ((q / 17 : ℕ) : ℤ) • 1
    let eBFV : Negacyclic ℤ (2 ^ 3) :=
      (BFV.delta q 17 : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod 17) (2 ^ 3))
    (mkSlotConv2DBGVDecodeErrorGame (q := q) (H := 2) (W := 2) 1 1 sLaw (fun _ => rLaw)
      (eLaw.map (· + eBGV)) mask mIn).succProbability = 1 ∧
    (mkSlotConv2DBFVDecodeErrorGame (q := q) (H := 2) (W := 2) 1 1 sLaw (fun _ => rLaw)
      (eLaw.map (· + eBFV)) mask mIn).succProbability = 1 := by
  intro q sLaw rLaw eLaw mask mIn eBGV eBFV
  exact ⟨succProbability_mkSlotConv2DBGVDecodeErrorGame_shift_eq_one
      (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 30) (b := 1) (B_rot := 1) (B_mask := 1) (B_e := 1)
      (B_sm := 1) (H := 2) (W := 2) (kH := 2) (kW := 2) (fun _ _ => by decide)
      sLaw (fun _ => rLaw) eLaw mask (fun _ _ _ => Negacyclic.abs_one_coeffs_le) mIn
      (witC2D_one_mask_ne_zero (t := 17) (c := q) (by decide))
      (by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound, q])
      (fun _ _ _ => witC2DCoin_mat_tail_zero) witC2DCoin_poly_tail_zero,
    succProbability_mkSlotConv2DBFVDecodeErrorGame_shift_eq_one
      (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 30) (b := 1) (B_rot := 1) (B_mask := 1) (B_e := 1)
      (B_sm := 1) (H := 2) (W := 2) (kH := 2) (kW := 2) (fun _ _ => by decide)
      sLaw (fun _ => rLaw) eLaw mask (fun _ _ _ => Negacyclic.abs_one_coeffs_le) mIn 1
      (by simpa only [Nat.cast_one, one_smul] using
        witC2D_one_mask_ne_zero (t := 17) (c := 1) (by decide))
      (by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound, q])
      (fun _ _ _ => witC2DCoin_mat_tail_zero) witC2DCoin_poly_tail_zero⟩

private theorem pack2D_const_zero {α : Type*} [Zero α] {m H W : ℕ} (hHW : H * W = 2 ^ m / 2)
    (row : Fin 2) (j : Fin (2 ^ m / 2)) :
    pack2D hHW (fun _ _ _ => (0 : α)) row j = 0 := by
  have hj : j = Fin.cast hHW (finProdFinEquiv (finProdFinEquiv.symm (finCongr hHW.symm j))) := by
    apply Fin.ext
    simp only [finCongr_apply, finProdFinEquiv_symm_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      Fin.coe_modNat, Fin.coe_divNat]
    exact (Nat.mod_add_div j.val W).symm
  rw [hj, pack2D_apply]

private theorem witC2D_ckks_setup :
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let Δ : ℝ := 2 ^ 28
    let kernel : Fin 2 → Fin 2 → ℂ := fun dr dc => if dr.val = 0 ∧ dc.val = 0 then 1 else 0
    let img : Fin 2 → Fin 2 → ℂ := fun _ _ => 0
    let imgShift : Fin 2 → Fin 2 → ℂ := fun r c => if r.val = 0 ∧ c.val = 0 then 1 else 0
    let mask : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 3) := fun dr dc =>
      encode (m := 3) (by decide) Δ (conv2DMaskSlots hHW (fun _ => kernel) dr dc 0)
    let vMsg := encode (m := 3) (by decide) Δ (pack2D hHW (fun _ => img) 0)
    let eShift := encode (m := 3) (by decide) Δ (pack2D hHW (fun _ => imgShift) 0)
    (∑ dr : Fin 2, ∑ dc : Fin 2, if dr.val < 2 ∧ dc.val < 2 then ‖kernel dr dc‖ else 0) = 1 ∧
    (∀ dr dc, dr.val < 2 ∧ dc.val < 2 → ∀ j,
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (mask dr dc) j -
        (Δ : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ (4 : ℝ)) ∧
    (∀ dr dc, dr.val < 2 ∧ dc.val < 2 → dr.val * 2 + dc.val ≠ 0 → ∀ l,
      |(mask dr dc).coeffs l| ≤ (268435460 : ℕ)) ∧
    (∀ j, ‖embedInt (pow_ne_zero 3 two_ne_zero) vMsg j -
      (Δ : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ 4) ∧
    (∀ e, (∀ l, |e.coeffs l| ≤ (1 : ℤ)) → ∀ j,
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (vMsg + eShift + e) j -
        (Δ : ℂ) * pack2D hHW (fun _ => imgShift) 0 j‖ ≤ 16) := by
  intro hHW Δ kernel img imgShift mask vMsg eShift
  have hma dr dc (_ : dr.val < 2 ∧ dc.val < 2) j :
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (mask dr dc) j -
        (Δ : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ (4 : ℝ) :=
    (norm_embedInt_encode_sub_le (m := 3) (by decide) Δ _ j).trans (by norm_num)
  have hE0 j : ‖embedInt (pow_ne_zero 3 two_ne_zero) vMsg j -
      (Δ : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ 4 :=
    (norm_embedInt_encode_sub_le (m := 3) (by decide) Δ _ j).trans (by norm_num)
  refine ⟨by norm_num [Fin.sum_univ_two, kernel], hma, ?_, hE0, ?_⟩
  · intro dr dc _ _ l
    have hM j : ‖conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ 1 := by
      rw [show j = Fin.cast hHW (finProdFinEquiv (finProdFinEquiv.symm (finCongr hHW.symm j)))
        from Fin.ext (Nat.mod_add_div j.val 2).symm, conv2DMaskSlots_apply]
      split_ifs
      · fin_cases dr <;> fin_cases dc <;> norm_num [kernel]
      · norm_num
    exact_mod_cast (abs_coeffs_int_le_of_approx (m := 3) (by decide) (Δ := Δ) (M := 1) (E := 4)
      (by norm_num [Δ]) (mask dr dc) _ hM (hma dr dc ⟨dr.isLt, dc.isLt⟩) l).trans
      (by norm_num [Δ] : Δ * 1 + 4 ≤ ((268435460 : ℕ) : ℝ))
  · intro e he j
    have he1 : ‖embedInt (pow_ne_zero 3 two_ne_zero) e j‖ ≤ 8 :=
      (norm_embedInt_le (pow_ne_zero 3 two_ne_zero) e (B := (1 : ℝ))
        (fun i => by exact_mod_cast he i) j).trans (by norm_num)
    have h2 := (norm_embedInt_encode_sub_le (m := 3) (by decide) Δ
      (pack2D hHW (fun _ => imgShift) 0) j).trans (by norm_num : _ ≤ (4 : ℝ))
    have h0 : ‖embedInt (pow_ne_zero 3 two_ne_zero) vMsg j‖ ≤ 4 := by
      simpa only [img, pack2D_const_zero hHW 0 j, mul_zero, sub_zero] using hE0 j
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, show embedInt _ vMsg j + embedInt _ eShift j +
      embedInt _ e j - (Δ : ℂ) * pack2D hHW (fun _ => imgShift) 0 j =
      embedInt _ vMsg j + (embedInt _ eShift j - (Δ : ℂ) * pack2D hHW (fun _ => imgShift) 0 j) +
      embedInt _ e j by ring]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h0 h2))
      he1).trans_eq (by norm_num))

-- W1c: Non-degenerate `n = 2, m = 3, d = 8, H = W = kH = kW = 2, q = 2 ^ 72, b = 1, ℓ = 72`,
-- `Δ_m = Δ_x = 2 ^ 28, B_sm = 1`, fair `±1` Rademacher coins (`σ = 1, B = 5`): `< 1` sub-Gaussian
-- tail for CKKS `mkSlotConv2D`.
private example :
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let q : ℕ := 2 ^ 72
    let Δ : ℝ := 2 ^ 28
    let kernel : Fin 2 → Fin 2 → ℂ := fun dr dc => if dr.val = 0 ∧ dc.val = 0 then 1 else 0
    let img : Fin 2 → Fin 2 → ℂ := fun _ _ => 0
    let mask : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 3) := fun dr dc =>
      encode (m := 3) (by decide) Δ (conv2DMaskSlots hHW (fun _ => kernel) dr dc 0)
    let vMsg := encode (m := 3) (by decide) Δ (pack2D hHW (fun _ => img) 0)
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 72) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witC2DCoin (ω ((i, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witC2DCoin (ω l)
    (mkSlotConv2DCKKSDecodeErrorGame hHW 1 1 sLaw (fun _ => rLaw) eLaw mask vMsg kernel img
      Δ Δ (1 / 100)).succProbability < 1 := by
  intro hHW q Δ kernel img mask vMsg sLaw rLaw eLaw
  obtain ⟨hK, hma, hmb, hE0, -⟩ := witC2D_ckks_setup
  have hlt := witC2D_tail_lt_one (k := 3) (c := 2 * 72 * 2 ^ 3) (d := 2 ^ 3) (by decide)
  have hle := succProbability_mkSlotConv2DCKKSDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 3) (q := q) (ℓ := 72) (b := 1) (B_rot := 5) (B_mask := 268435460) (B_e := 5)
    (B_sm := 1) hHW (fun _ _ => by decide) sLaw witC2DCoin
    (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witC2DCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    mask (fun _ _ => hmb) vMsg kernel img (Δ_m := Δ) (Δ_x := Δ) (B_x := 0) (E_m := 4) (E_msg := 4)
    (ε := 1 / 100) (fun _ => by norm_num [Δ]) (fun _ => by norm_num [Δ]) hma (fun _ => hE0)
    (fun _ _ _ => by norm_num [img])
    (fun _ => by
      dsimp only
      rw [hK]
      norm_num [q, Δ, slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound])
    (fun _ => by
      unfold mkSlotConv2DCkksErr ckksConv2DApproxErrBound
      rw [hK]
      norm_num [Δ, slotConv2DActiveCount, slotConv2DNoise])
  exact lt_of_le_of_lt (by
    simpa only [(show (3 : ℕ) ≠ 0 by decide), (show q ≠ 1 by decide), or_self,
      (show 1 < slotConv2DActiveCount 2 2 2 2 by decide),
      (show slotConv2DActiveCount 2 2 2 2 ≠ 0 by decide),
      (show slotConv2DActiveCount 2 2 2 2 - 1 = 3 by decide), (show (2 : ℕ) ≠ 0 by decide),
      and_self, ne_eq, not_false_eq_true, ↓reduceIte]
      using hle) hlt

-- W1d: Exact `= 1` shift failure for CKKS `mkSlotConv2D` at the same parameters as W1c.
private example :
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let q : ℕ := 2 ^ 72
    let Δ : ℝ := 2 ^ 28
    let kernel : Fin 2 → Fin 2 → ℂ := fun dr dc => if dr.val = 0 ∧ dc.val = 0 then 1 else 0
    let img : Fin 2 → Fin 2 → ℂ := fun _ _ => 0
    let imgShift : Fin 2 → Fin 2 → ℂ := fun r c => if r.val = 0 ∧ c.val = 0 then 1 else 0
    let mask : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 3) := fun dr dc =>
      encode (m := 3) (by decide) Δ (conv2DMaskSlots hHW (fun _ => kernel) dr dc 0)
    let vMsg := encode (m := 3) (by decide) Δ (pack2D hHW (fun _ => img) 0)
    let eShift := encode (m := 3) (by decide) Δ (pack2D hHW (fun _ => imgShift) 0)
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 72) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witC2DCoin (ω ((i, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witC2DCoin (ω l)
    (mkSlotConv2DCKKSDecodeErrorGame hHW 1 1 sLaw (fun _ => rLaw) (eLaw.map (· + eShift)) mask
      vMsg kernel img Δ Δ (1 / 100)).succProbability = 1 := by
  intro hHW q Δ kernel img imgShift mask vMsg eShift sLaw rLaw eLaw
  obtain ⟨hK, hma, hmb, -, hE'⟩ := witC2D_ckks_setup
  have hsep : ‖pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => imgShift)) 0 ⟨0, by decide⟩ -
      pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 ⟨0, by decide⟩‖ = 1 := by
    rw [show (⟨0, by decide⟩ : Fin (2 ^ 3 / 2)) = Fin.cast hHW (finProdFinEquiv (0, 0)) from rfl,
      pack2D_apply, pack2D_apply]
    norm_num [conv2DZeroPad, Fin.sum_univ_two, kernel, img, imgShift]
  exact succProbability_mkSlotConv2DCKKSDecodeErrorGame_shift_eq_one
    (n := 2) (m := 3) (q := q) (ℓ := 72) (b := 1) (B_rot := 1) (B_mask := 268435460) (B_sm := 1)
    hHW (fun _ _ => by decide) sLaw (fun _ => rLaw) eLaw mask (fun _ _ => hmb) vMsg eShift
    kernel img imgShift ⟨0, by decide⟩ (B_x := 1) (E_m := 4) (E_in := 16)
    (by norm_num [Δ]) (by norm_num [Δ]) hma
    (fun _ r c => by fin_cases r <;> fin_cases c <;> norm_num [imgShift])
    (by
      dsimp only
      rw [hK]
      norm_num [q, Δ, slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound])
    (by
      rw [hsep]
      unfold mkSlotConv2DCkksErr ckksConv2DApproxErrBound
      rw [hK]
      norm_num [Δ, slotConv2DActiveCount, slotConv2DNoise])
    (fun _ _ _ _ => witC2DCoin_mat_tail_zero)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
      obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
      exact hE' _ fun l => by cases h : ω l <;> simp [witC2DCoin, h])

-- W2a: Boundary witnesses — genuine zero-error codomains (`t = 1` for BGV/BFV, `m = 0` for CKKS),
-- rotation-free `1 × 1` CKKS (`b = ℓ = 0`, arbitrary `rotErrLaw`), and empty kernel `kH = 0`
-- (`n = 1`, `B_sm = 1`, non-short-circuited `active = 0`).
private example :
    (∀ (sT1 : PMF (Fin 2 → Negacyclic (ZMod 1) (2 ^ 2)))
      (rT1 : Conv2DActiveKey 2 2 2 2 → PMF (Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 2)))
      (eT1 : PMF (Negacyclic ℤ (2 ^ 2))) (msk : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2))
      (mT1 : Negacyclic (ZMod 1) (2 ^ 2)),
      (mkSlotConv2DBGVDecodeErrorGame (q := 1) 0 0 sT1 rT1 eT1 msk mT1).succProbability = 0 ∧
      (mkSlotConv2DBFVDecodeErrorGame (q := 1) 0 0 sT1 rT1 eT1 msk mT1).succProbability = 0) ∧
    (∀ (sM0 : PMF (Fin 2 → Negacyclic (ZMod 1) (2 ^ 0)))
      (rM0 : Conv2DActiveKey 0 0 2 2 → PMF (Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 0)))
      (eM0 : PMF (Negacyclic ℤ (2 ^ 0))) (msk : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 0))
      (vM0 : Negacyclic ℤ (2 ^ 0)) (kM0 : Fin 2 → Fin 2 → ℂ) (iM0 : Fin 0 → Fin 0 → ℂ) (ε : ℝ),
      (mkSlotConv2DCKKSDecodeErrorGame (q := 1) (by decide) 0 0 sM0 rM0 eM0 msk vM0 kM0 iM0
        1 1 ε).succProbability = 0) ∧
    (∀ (sL1 : PMF (Fin 1 → Negacyclic (ZMod 4099) (2 ^ 1)))
      (rL1 : Conv2DActiveKey 1 1 1 1 → PMF (Fin 1 → Fin 0 → Negacyclic ℤ (2 ^ 1)))
      (eL1 : PMF (Negacyclic ℤ (2 ^ 1))) (δ_e : ℝ≥0),
      eL1.toOuterMeasure {e | ¬ ∀ j : Fin (2 ^ 1 / 2),
        ‖embedInt (pow_ne_zero 1 two_ne_zero) (0 + e) j - 0‖ ≤ 0} ≤ δ_e →
      (mkSlotConv2DCKKSDecodeErrorGame (q := 4099) (by decide) 0 0 sL1 rL1 eL1 (fun _ _ => 0) 0
        (fun _ _ => 0) (fun _ _ => 0) 1 1 0).succProbability ≤ δ_e) ∧
    (∀ (sE0 : PMF (Fin 1 → Negacyclic (ZMod (2 ^ 10)) (2 ^ 2)))
      (rE0 : Conv2DActiveKey 2 2 0 2 → PMF (Fin 1 → Fin 0 → Negacyclic ℤ (2 ^ 2)))
      (eE0 : PMF (Negacyclic ℤ (2 ^ 2))) (msk0 : Fin 0 → Fin 2 → Negacyclic ℤ (2 ^ 2))
      (mE0 : Negacyclic (ZMod 17) (2 ^ 2)),
      (mkSlotConv2DBGVDecodeErrorGame (q := 2 ^ 10) 0 1 sE0 rE0 eE0 msk0 mE0).succProbability ≤ 0 ∧
      (mkSlotConv2DBFVDecodeErrorGame (q := 2 ^ 10) 0 1 sE0 rE0 eE0 msk0 mE0).succProbability ≤
        0) := by
  refine ⟨fun _ _ _ _ _ => by simp [mkSlotConv2DBGVDecodeErrorGame,
      mkSlotConv2DBFVDecodeErrorGame, Game.succProbability_pure_false],
    fun _ _ _ _ _ _ _ _ => by simp [mkSlotConv2DCKKSDecodeErrorGame,
      Game.succProbability_pure_false],
    fun sL1 rL1 eL1 δ_e hδe => ?_, fun sE0 rE0 eE0 msk0 mE0 => ?_⟩
  · simpa [slotConv2DActiveCount] using
      succProbability_mkSlotConv2DCKKSDecodeErrorGame_le (n := 1) (m := 1) (q := 4099) (ℓ := 0)
        (b := 0) (B_rot := 0) (B_mask := 0) (B_sm := 0) (H := 1) (W := 1) (kH := 1) (kW := 1)
        (by decide) (fun _ h => by simp [slotConv2DActiveCount] at h) sL1 rL1 eL1 (fun _ _ => 0)
        (fun _ _ _ _ _ _ _ => by simp) 0 (fun _ _ => 0) (fun _ _ => 0) (Δ_m := 1) (Δ_x := 1)
        (B_x := 0) (E_m := 0) (E_in := 0) (ε := 0) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ _ _ j => by simp [conv2DMaskSlots, pack2D_const_zero]) (fun _ _ _ => by simp)
        (fun _ => by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound])
        (fun _ => by norm_num [mkSlotConv2DCkksErr, ckksConv2DApproxErrBound, slotConv2DActiveCount,
          slotConv2DNoise])
        (δ_rot := 0) (δ_e := δ_e) (fun _ h _ => by simp [slotConv2DActiveCount] at h)
        (fun _ => by simpa only [pack2D_const_zero, mul_zero, sub_zero] using hδe)
  · exact ⟨(succProbability_mkSlotConv2DBGVDecodeErrorGame_le (n := 1) (m := 2) (t := 17)
        (q := 2 ^ 10) (ℓ := 0) (b := 0) (B_rot := 0) (B_mask := 0) (B_e := 0) (B_sm := 1)
        (H := 2) (W := 2) (kH := 0) (kW := 2) (fun _ _ => by decide)
        (fun _ _ h => by simp [slotConv2DActiveCount] at h) sE0 rE0 eE0 msk0
        (fun _ dr => dr.elim0) mE0
        (fun _ => by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise])
        (δ_rot := 0) (δ_e := 0) (fun _ _ h _ => by simp [slotConv2DActiveCount] at h)
        (fun _ _ h => absurd (by simp [slotConv2DActiveCount]) h)).trans_eq (by
          simp [slotConv2DActiveCount]),
      (succProbability_mkSlotConv2DBFVDecodeErrorGame_le (n := 1) (m := 2) (t := 17)
        (q := 2 ^ 10) (ℓ := 0) (b := 0) (B_rot := 0) (B_mask := 0) (B_e := 0) (B_sm := 1)
        (H := 2) (W := 2) (kH := 0) (kW := 2) (fun _ _ => by decide)
        (fun _ _ h => by simp [slotConv2DActiveCount] at h) sE0 rE0 eE0 msk0
        (fun _ dr => dr.elim0) mE0
        (fun _ => by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise])
        (δ_rot := 0) (δ_e := 0) (fun _ _ h _ => by simp [slotConv2DActiveCount] at h)
        (fun _ _ h => absurd (by simp [slotConv2DActiveCount]) h)).trans_eq (by
          simp [slotConv2DActiveCount])⟩

-- W2b: Non-trivial `n = 0` upper bounds for BGV, BFV, and CKKS isolating `n ≠ 0 →` from both
-- `active ≤ 1` and `ℓ = 0` (`m = 2, kH = kW = 2, b = 0, ℓ = 1, q = 2 ^ 10`, with `H = W = 2`
-- [`active = 4`] for BGV/BFV and `H = 1, W = 2` [`active = 2`] for CKKS; `¬ 2 ^ 10 ≤ 2 ^ (1 * 0)`,
-- arbitrary `rotErrLaw`).
private example :
    ∀ (rN0 : Conv2DActiveKey 2 2 2 2 → PMF (Fin 0 → Fin 1 → Negacyclic ℤ (2 ^ 2)))
      (rC0 : Conv2DActiveKey 1 2 2 2 → PMF (Fin 0 → Fin 1 → Negacyclic ℤ (2 ^ 2)))
      (mN0 : Negacyclic (ZMod 17) (2 ^ 2)),
      let sN0 := PMF.pure (Fin.elim0 : Fin 0 → Negacyclic (ZMod (2 ^ 10)) (2 ^ 2))
      let eN0 := PMF.pure (0 : Negacyclic ℤ (2 ^ 2))
      ¬ (2 ^ 10 ≤ 2 ^ (1 * 0)) ∧
      (mkSlotConv2DBGVDecodeErrorGame (q := 2 ^ 10) 0 0 sN0 rN0 eN0 (fun _ _ => 0)
        mN0).succProbability ≤ 0 ∧
      (mkSlotConv2DBFVDecodeErrorGame (q := 2 ^ 10) 0 0 sN0 rN0 eN0 (fun _ _ => 0)
        mN0).succProbability ≤ 0 ∧
      (mkSlotConv2DCKKSDecodeErrorGame (q := 2 ^ 10) (by decide : 1 * 2 = 2 ^ 2 / 2) 0 0 sN0
        rC0 eN0 (fun _ _ => 0) 0 (fun _ _ => 0) (fun _ _ => 0)
        1 1 0).succProbability ≤ 0 := by
  intro rN0 rC0 mN0 sN0 eN0
  have he0 : eN0.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (0 : ℤ)} ≤ 0 :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ he => by
      rw [_root_.PMF.support_pure, Set.mem_singleton_iff] at he
      subst he
      simp
  have heC : eN0.toOuterMeasure {e | ¬ ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) (0 + e) j -
        ((1 : ℝ) : ℂ) * pack2D (by decide : 1 * 2 = 2 ^ 2 / 2) (fun _ _ _ => 0) 0 j‖ ≤ 0} ≤ 0 :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ he => by
      rw [_root_.PMF.support_pure, Set.mem_singleton_iff] at he
      subst he
      simp [pack2D_const_zero]
  exact ⟨by decide,
    (succProbability_mkSlotConv2DBGVDecodeErrorGame_le (n := 0) (m := 2) (t := 17)
      (q := 2 ^ 10) (ℓ := 1) (b := 0) (B_rot := 0) (B_mask := 0) (B_e := 0) (B_sm := 0)
      (H := 2) (W := 2) (kH := 2) (kW := 2) (fun _ _ => by decide)
      (fun _ h => absurd rfl h) sN0 rN0 eN0 (fun _ _ => 0) (fun _ _ _ _ _ => by simp) mN0
      (fun _ => by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound])
      (δ_rot := 0) (δ_e := 0) (fun _ _ _ h => absurd rfl h) (fun _ _ _ => he0)).trans_eq (by simp),
    (succProbability_mkSlotConv2DBFVDecodeErrorGame_le (n := 0) (m := 2) (t := 17)
      (q := 2 ^ 10) (ℓ := 1) (b := 0) (B_rot := 0) (B_mask := 0) (B_e := 0) (B_sm := 0)
      (H := 2) (W := 2) (kH := 2) (kW := 2) (fun _ _ => by decide)
      (fun _ h => absurd rfl h) sN0 rN0 eN0 (fun _ _ => 0) (fun _ _ _ _ _ => by simp) mN0
      (fun _ => by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound])
      (δ_rot := 0) (δ_e := 0) (fun _ _ _ h => absurd rfl h) (fun _ _ _ => he0)).trans_eq (by simp),
    (succProbability_mkSlotConv2DCKKSDecodeErrorGame_le (n := 0) (m := 2) (q := 2 ^ 10) (ℓ := 1)
      (b := 0) (B_rot := 0) (B_mask := 0) (B_sm := 0) (H := 1) (W := 2) (kH := 2) (kW := 2)
      (by decide) (fun h => absurd rfl h) sN0 _ eN0 (fun _ _ => 0) (fun _ h => absurd rfl h)
      0 (fun _ _ => 0) (fun _ _ => 0) (Δ_m := 1) (Δ_x := 1) (B_x := 0) (E_m := 0) (E_in := 0)
      (ε := 0) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ _ _ _ => by simp [conv2DMaskSlots, pack2D_const_zero]) (fun _ _ _ => by simp)
      (fun _ => by norm_num [slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound])
      (fun _ => by norm_num [mkSlotConv2DCkksErr, ckksConv2DApproxErrBound, slotConv2DActiveCount,
        slotConv2DNoise])
      (δ_rot := 0) (δ_e := 0) (fun _ _ h => absurd rfl h) (fun _ => heC)).trans_eq (by simp)⟩

end Cslib.Crypto.RLWE.MultiKey
