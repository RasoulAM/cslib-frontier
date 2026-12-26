/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Conv2D
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Decoding-Error Games for Packed Homomorphic 2D Convolution

Extends `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2D.lean` with probabilistic
decoding-error games, sub-Gaussian tail bounds, and exact `= 1` noise-shift failure sharpness for
packed depth-0 one-sided zero-padded 2D cross-correlation in both BFV (`c = 1`) and BGV (`c = t`)
over the `2 × (2 ^ m / 2)` CRT slot encoding (`batchEquiv`) (background:
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [Hoeffding1963], [SmartVercauteren2014], [Vershynin2018]):

1. **Active rotation-key index type and law (`Conv2DActiveKey`, `card_conv2DActiveKey`,
   `conv2DRotKeyLaw`)**: indexes exactly the `slotConv2DActiveCount H W kH kW - 1` active nonzero
   rotation offsets `(dr, dc)` with `dr < H ∧ dc < W ∧ dr * W + dc ≠ 0` (skipping shift `0` and
   out-of-bounds taps) and samples their `c`-scaled keys independently via `RLWE.kskLaw`.
2. **Unified BFV and BGV decoding-error games (`bfvConv2DDecodeErrorGame`,
   `bgvConv2DDecodeErrorGame`)**: each samples a secret `s` from `sRLWELaw`, a uniform mask `a`,
   input error `v` from `inErrLaw`, and rotation keys from `conv2DRotKeyLaw`; encrypts
   `pack2D hHW img`, runs `slotConv2D`, decrypts across all `2 × H × W` slots, and outputs `true`
   iff the decoded grid differs from `expected`.
3. **General tail bounds, sub-Gaussian corollaries, and exact `= 1` shifts**:
   - `succProbability_{bfv,bgv}Conv2DDecodeErrorGame_le`: sharp union bound charging `δ_in` only
     when `slotConv2DActiveCount H W kH kW ≠ 0` and `ℓ * δ_rot p` only over `Conv2DActiveKey`.
   - `succProbability_{bfv,bgv}Conv2DDecodeErrorGame_le_of_subgaussian`: exponential tail bound
     via `RLWE.toOuterMeasure_polyOfCoeffLaw_le` with no positivity guard on `σ_*` and `hsub_in`
     guarded by `slotConv2DActiveCount H W kH kW ≠ 0 →`.
   - `succProbability_{bfv,bgv}Conv2DDecodeErrorGame_shift_eq_one`: exact `= 1` failure sharpness
     at the true output `conv2DZeroPad K img` under a `BFV.delta`-scaled shift (BFV) or a
     `q / t`-scaled shift via `BGV.phase_encrypt_add_shift` (BGV).

## Scope

* Reuses `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2D.lean`
  (`bfv_batchEquiv_decrypt_slotConv2D`, `bgv_batchEquiv_decrypt_slotConv2D`),
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean`
  (`toOuterMeasure_pi_scaledKskLaw_bind_le`), and
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean` (`toOuterMeasure_polyOfCoeffLaw_le`).
* `[NeZero q]` is required by `PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))` and
  `RLWE.kskLaw`; `hq_decomp` is guarded by `1 < slotConv2DActiveCount H W kH kW →`, and `hin`,
  `hsub_in`, and `hdec` are guarded by `slotConv2DActiveCount H W kH kW ≠ 0 →`.
* In sub-Gaussian corollaries, if `σ = 0`, Lean's real division yields `-(B + 1)² / 0 = 0`, so
  `2 * exp 0 = 2`, giving a valid trivial upper bound.
* Computational RLWE/KDM security, circular key privacy, multi-channel strided convolutions, and
  CKKS variants are out of scope. All `PMF`-valued laws and `Game`s are `noncomputable`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.Conv2DActiveKey`: subtype of active nonzero rotation offsets
  `(dr, dc)` with `dr < H ∧ dc < W ∧ dr * W + dc ≠ 0`.
* `Cslib.Crypto.RLWE.SlotBatching.conv2DRotKeyLaw`: `c`-scaled product law over active nonzero
  rotation keys (`c = 1` for BFV, `c = t` for BGV), filling inactive and shift-`0` slots with
  zero keys.
* `Cslib.Crypto.RLWE.SlotBatching.bfvConv2DDecodeErrorGame`,
  `Cslib.Crypto.RLWE.SlotBatching.bgvConv2DDecodeErrorGame`: packed BFV and BGV decoding-error
  `Game`s for `slotConv2D` over all `2 × H × W` slots.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.card_conv2DActiveKey`: cardinality
  `Fintype.card (Conv2DActiveKey H W kH kW) = slotConv2DActiveCount H W kH kW - 1`.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvConv2DDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvConv2DDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bfvConv2DDecodeErrorGame_shift_eq_one`: BFV
  union bound, sub-Gaussian tail, and exact `= 1` shift failure.
* `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvConv2DDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvConv2DDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.SlotBatching.succProbability_bgvConv2DDecodeErrorGame_shift_eq_one`: BGV
  union bound, sub-Gaussian tail, and exact `= 1` shift failure.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850–867.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open Probability ProbabilityTheory
open scoped BigOperators NNReal

/-! ### 1. Active Rotation-Key Index Type and Key Law -/

/-- Active nonzero rotation offsets `(dr, dc)` sampled by `conv2DRotKeyLaw`: skips out-of-bounds
offsets (`dr ≥ H ∨ dc ≥ W`) and the shift-`0` identity offset `(0, 0)`. -/
abbrev Conv2DActiveKey (H W kH kW : ℕ) : Type :=
  {p : Fin kH × Fin kW // p.1.val < H ∧ p.2.val < W ∧ p.1.val * W + p.2.val ≠ 0}

/-- Exact number of active nonzero rotation keys: `slotConv2DActiveCount H W kH kW - 1`. -/
theorem card_conv2DActiveKey (H W kH kW : ℕ) :
    Fintype.card (Conv2DActiveKey H W kH kW) = slotConv2DActiveCount H W kH kW - 1 := by
  have hact : (Finset.univ.filter fun p : Fin kH × Fin kW => p.1.val < H ∧ p.2.val < W).card =
      slotConv2DActiveCount H W kH kW := by
    have hprod : (Finset.univ.filter fun p : Fin kH × Fin kW => p.1.val < H ∧ p.2.val < W) =
        (Finset.univ.filter fun dr : Fin kH => dr.val < H) ×ˢ
          (Finset.univ.filter fun dc : Fin kW => dc.val < W) := by
      ext ⟨dr, dc⟩
      simp
    rw [hprod, Finset.card_product, Fin.card_filter_val_lt, Fin.card_filter_val_lt]
    rfl
  rw [Fintype.card_subtype]
  by_cases h0 : slotConv2DActiveCount H W kH kW = 0
  · simp only [slotConv2DActiveCount, Nat.mul_eq_zero] at h0
    have hempty : (Finset.univ.filter fun p : Fin kH × Fin kW =>
        p.1.val < H ∧ p.2.val < W ∧ p.1.val * W + p.2.val ≠ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ ⟨h1, h2, _⟩ => by omega
    rw [hempty, Finset.card_empty,
      show slotConv2DActiveCount H W kH kW = 0 from Nat.mul_eq_zero.mpr h0]
  · simp only [slotConv2DActiveCount, Nat.mul_eq_zero, not_or] at h0
    let p0 : Fin kH × Fin kW := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hp0 : p0 ∈ Finset.univ.filter fun p : Fin kH × Fin kW => p.1.val < H ∧ p.2.val < W := by
      simp [p0, show 0 < H by omega, show 0 < W by omega]
    have herase : (Finset.univ.filter fun p : Fin kH × Fin kW =>
          p.1.val < H ∧ p.2.val < W ∧ p.1.val * W + p.2.val ≠ 0) =
        (Finset.univ.filter fun p : Fin kH × Fin kW => p.1.val < H ∧ p.2.val < W).erase p0 := by
      ext ⟨dr, dc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Prod.ext_iff, Fin.ext_iff, p0]
      constructor
      · rintro ⟨h1, h2, hnz⟩
        exact ⟨fun ⟨hd1, hd2⟩ => hnz (by simp [hd1, hd2]), h1, h2⟩
      · rintro ⟨hne, h1, h2⟩
        refine ⟨h1, h2, fun hz => hne ⟨?_, by omega⟩⟩
        have := Nat.eq_zero_of_add_eq_zero_right hz
        exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
    rw [herase, Finset.card_erase_of_mem hp0, hact]

/-- Product distribution over only the active nonzero `c`-scaled rotation keys (`c = 1` for BFV,
`c = t` for BGV) for `slotConv2D`; shift-`0` and out-of-bounds slots receive the zero key
`⟨fun _ => ⟨0, 0⟩⟩`. -/
@[expose] noncomputable def conv2DRotKeyLaw {m q : ℕ} [NeZero q] (b ℓ c H W kH kW : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ) :=
  (Probability.PMF.pi fun p : Conv2DActiveKey H W kH kW =>
    kskLaw ℓ b ((rotErrLaw p).map fun e => castPoly (q := q) ((c : ℤ) • e)) s
      (galoisAutomorph (5 ^ (p.val.1.val * W + p.val.2.val)) (Odd.pow odd_five) s)).map
    fun ks dr dc =>
      if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then
        ks ⟨(dr, dc), h⟩
      else ⟨fun _ => ⟨0, 0⟩⟩

/-! ### 2. BFV and BGV Decoding-Error Games and Shared Peel Helper -/

/-- Decoding-error `Game` for packed BFV `slotConv2D`: samples `s`, uniform `a`, input noise `v`,
and unscaled (`c = 1`) active rotation keys, encrypts `pack2D hHW img`, evaluates `slotConv2D`,
and returns `true` iff any of the `2 × H × W` decoded slots differs from `expected`. -/
@[expose] noncomputable def bfvConv2DDecodeErrorGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    {H W kH kW : ℕ} (hHW : H * W = 2 ^ m / 2) (b ℓ : ℕ)
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (K : Fin 2 → Fin kH → Fin kW → ZMod t)
    (img expected : Fin 2 → Fin H → Fin W → ZMod t) : Game :=
  sRLWELaw.bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
      inErrLaw.bind fun v =>
        (conv2DRotKeyLaw b ℓ 1 H W kH kW s rotErrLaw).map fun rotKeys =>
          let ct := BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img))
          let out := slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) ct
          decide ((fun row r c => batchEquiv hm ζ hprim (BFV.decrypt t s out) row
            (Fin.cast hHW (finProdFinEquiv (r, c)))) ≠ expected)

/-- Decoding-error `Game` for packed BGV `slotConv2D`: samples `s`, uniform `a`, input noise `v`,
and `t`-scaled (`c = t`) active rotation keys, encrypts `pack2D hHW img`, evaluates `slotConv2D`,
and returns `true` iff any of the `2 × H × W` decoded slots differs from `expected`. -/
@[expose] noncomputable def bgvConv2DDecodeErrorGame {m t q : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    {H W kH kW : ℕ} (hHW : H * W = 2 ^ m / 2) (b ℓ : ℕ)
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (K : Fin 2 → Fin kH → Fin kW → ZMod t)
    (img expected : Fin 2 → Fin H → Fin W → ZMod t) : Game :=
  sRLWELaw.bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
      inErrLaw.bind fun v =>
        (conv2DRotKeyLaw b ℓ t H W kH kW s rotErrLaw).map fun rotKeys =>
          let ct := BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img))
          let out := slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) ct
          decide ((fun row r c => batchEquiv hm ζ hprim (BGV.decrypt t s out) row
            (Fin.cast hHW (finProdFinEquiv (r, c)))) ≠ expected)

private theorem toOuterMeasure_conv2DGame_le {m t q b ℓ c B_ksk B_v H W kH kW : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (K : Fin 2 → Fin kH → Fin kW → ZMod t)
    (expected : Fin 2 → Fin H → Fin W → ZMod t)
    (ctOf : Negacyclic (ZMod q) (2 ^ m) → Negacyclic (ZMod q) (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → Ciphertext (2 ^ m) q)
    (dec : Negacyclic (ZMod q) (2 ^ m) → Ciphertext (2 ^ m) q → Negacyclic (ZMod t) (2 ^ m))
    (ev : Set Bool) (δ_in : ℝ≥0) (δ_rot : Conv2DActiveKey H W kH kW → ℝ≥0)
    (hin : slotConv2DActiveCount H W kH kW ≠ 0 →
      inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_in)
    (hrot : ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot p)
    (hgood : ∀ s a v rotKeys,
      (slotConv2DActiveCount H W kH kW ≠ 0 → ∀ i, |v.coeffs i| ≤ (B_v : ℤ)) →
      (∀ p : Conv2DActiveKey H W kH kW, ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b s (galoisAutomorph (5 ^ (p.val.1.val * W + p.val.2.val)) (Odd.pow odd_five) s)
          (rotKeys p.val.1 p.val.2) (fun k => (c : ℤ) • e k) ∧
        ∀ k l, |(e k).coeffs l| ≤ (B_ksk : ℤ)) →
      decide ((fun row r c' => batchEquiv hm ζ hprim
        (dec s (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) (ctOf s a v)))
        row (Fin.cast hHW (finProdFinEquiv (r, c')))) ≠ expected) ∉ ev) :
    (sRLWELaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        inErrLaw.bind fun v =>
          (conv2DRotKeyLaw b ℓ c H W kH kW s rotErrLaw).map fun rotKeys =>
            decide ((fun row r c' => batchEquiv hm ζ hprim
              (dec s (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) (ctOf s a v)))
              row (Fin.cast hHW (finProdFinEquiv (r, c')))) ≠ expected)).toOuterMeasure ev ≤
      (((if slotConv2DActiveCount H W kH kW = 0 then 0 else δ_in) +
        ∑ p : Conv2DActiveKey H W kH kW, (ℓ : ℝ≥0) * δ_rot p : ℝ≥0) : ENNReal) := by
  refine Probability.PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun s =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  have hpeel (v : Negacyclic ℤ (2 ^ m))
      (hv : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ i, |v.coeffs i| ≤ (B_v : ℤ)) :
      ((conv2DRotKeyLaw b ℓ c H W kH kW s rotErrLaw).map fun rotKeys =>
        decide ((fun row r c' => batchEquiv hm ζ hprim
          (dec s (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) (ctOf s a v)))
          row (Fin.cast hHW (finProdFinEquiv (r, c')))) ≠ expected)).toOuterMeasure ev ≤
        ((∑ p : Conv2DActiveKey H W kH kW, (ℓ : ℝ≥0) * δ_rot p : ℝ≥0) : ENNReal) := by
    rw [conv2DRotKeyLaw, _root_.PMF.map_comp, ← _root_.PMF.bind_pure_comp]
    simpa only [add_zero] using
      toOuterMeasure_pi_scaledKskLaw_bind_le (q := fun _ => q) (ℓ := fun _ => ℓ)
        (fun _ => b) c B_ksk rotErrLaw (fun _ => s)
        (fun p => galoisAutomorph (5 ^ (p.val.1.val * W + p.val.2.val)) (Odd.pow odd_five) s)
        δ_rot hrot ev _ (errRest := 0) fun ks hks => by
          have hg := hgood s a v
            (fun dr dc => if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then
              ks ⟨(dr, dc), h⟩ else ⟨fun _ => ⟨0, 0⟩⟩) hv fun p => by
            rw [dite_eq_left p.property]
            exact hks p
          simp only [Function.comp_apply, PMF.toOuterMeasure_pure_apply, ite_eq_right hg,
            ENNReal.coe_zero, le_rfl]
  by_cases hact0 : slotConv2DActiveCount H W kH kW = 0
  · simp only [hact0, ↓reduceIte, zero_add]
    exact Probability.PMF.toOuterMeasure_bind_le inErrLaw _ _ fun v =>
      hpeel v fun h => absurd hact0 h
  · simp only [hact0, ↓reduceIte, ENNReal.coe_add]
    exact (Probability.PMF.toOuterMeasure_bind_le_add inErrLaw _
      {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ev _ fun v _ hv =>
        hpeel v fun _ => not_not.mp hv).trans (add_le_add (hin hact0) le_rfl)

private theorem conv2DZeroPad_eq_zero_of_act_zero {R : Type*} [Semiring R] {H W kH kW : ℕ}
    (K : Fin 2 → Fin kH → Fin kW → R) (img : Fin 2 → Fin H → Fin W → R)
    (hact0 : slotConv2DActiveCount H W kH kW = 0) :
    conv2DZeroPad K img = 0 :=
  funext fun _ => funext fun _ => funext fun _ =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      dite_eq_right fun ⟨h1, h2⟩ => Nat.mul_ne_zero (by omega) (by omega) hact0

private theorem conv2D_act_ne_zero_of_ne {R : Type*} [Semiring R] {H W kH kW : ℕ}
    (K : Fin 2 → Fin kH → Fin kW → R) (img img' : Fin 2 → Fin H → Fin W → R)
    (hne : conv2DZeroPad K img' ≠ conv2DZeroPad K img) :
    slotConv2DActiveCount H W kH kW ≠ 0 := fun h0 =>
  hne ((conv2DZeroPad_eq_zero_of_act_zero K img' h0).trans
    (conv2DZeroPad_eq_zero_of_act_zero K img h0).symm)

/-! ### 3. BFV Tail Bound, Sub-Gaussian Corollary, and Exact `= 1` Shift -/

/-- General tail union bound for `bfvConv2DDecodeErrorGame`, charging `δ_in` only when
`slotConv2DActiveCount H W kH kW ≠ 0` and `ℓ * δ_rot p` only on active nonzero rotation keys. -/
theorem succProbability_bfvConv2DDecodeErrorGame_le {m t q b ℓ B_ksk B_v H W kH kW : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let c_act := slotConv2DActiveCount H W kH kW
      let B_m := c_act * (2 ^ m * (t / 2) * (t - 1))
      let B_noise := c_act * (2 ^ m * (t / 2) * B_v) +
        slotConv2DNoise (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW
      2 * (t * B_noise + (q % t) * B_m) < q)
    (δ_in : ℝ≥0) (δ_rot : Conv2DActiveKey H W kH kW → ℝ≥0)
    (hin : slotConv2DActiveCount H W kH kW ≠ 0 →
      inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_in)
    (hrot : ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot p) :
    (bfvConv2DDecodeErrorGame hm ζ hprim hHW b ℓ sRLWELaw inErrLaw rotErrLaw K img
      (conv2DZeroPad K img)).succProbability ≤
      (if slotConv2DActiveCount H W kH kW = 0 then 0 else δ_in) +
        ∑ p : Conv2DActiveKey H W kH kW, (ℓ : ℝ≥0) * δ_rot p := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_conv2DGame_le (c := 1) (B_ksk := B_ksk) (B_v := B_v) hm ζ hprim hHW
      sRLWELaw inErrLaw rotErrLaw K (conv2DZeroPad K img)
      (fun s a v => BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img)))
      (BFV.decrypt t) {true} δ_in δ_rot hin hrot fun s a v rotKeys hv hks => ?_)
  have hok : (fun row r c => batchEquiv hm ζ hprim (BFV.decrypt t s
      (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K)
        (BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img)))))
      row (Fin.cast hHW (finProdFinEquiv (r, c)))) = conv2DZeroPad K img := by
    choose e he_ksk he_bd using hks
    funext row r c
    exact bfv_batchEquiv_decrypt_slotConv2D hm ζ hprim hHW hq_decomp s rotKeys
      (fun dr dc => if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then
        e ⟨(dr, dc), h⟩ else 0)
      (fun dr dc h1 hnz => by
        have h := he_ksk ⟨(dr, dc), ⟨h1.1, h1.2, hnz⟩⟩
        rw [dite_eq_left ⟨h1.1, h1.2, hnz⟩]
        simpa only [Nat.cast_one, one_zsmul] using h)
      (fun dr dc h1 hnz k l => by
        rw [dite_eq_left ⟨h1.1, h1.2, hnz⟩]
        exact he_bd ⟨(dr, dc), ⟨h1.1, h1.2, hnz⟩⟩ k l)
      K img _ v (fun _ => BFV.phase_encrypt t s a v _) hv hdec row r c
  rw [hok, Set.mem_singleton_iff, decide_eq_false (not_not.mpr rfl)]
  decide

/-- Sub-Gaussian exponential tail corollary for `bfvConv2DDecodeErrorGame`: charges only
`slotConv2DActiveCount H W kH kW - 1` active rotation keys with no positivity guards on `σ_*` and
guards `hsub_in` on `slotConv2DActiveCount H W kH kW ≠ 0 →`. -/
theorem succProbability_bfvConv2DDecodeErrorGame_le_of_subgaussian
    {m t q b ℓ B_ksk B_v H W kH kW : ℕ} [Fact t.Prime] [NeZero q]
    {Ω_in Ω_rot : Type*} [Finite Ω_in] [Finite Ω_rot]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : slotConv2DActiveCount H W kH kW ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_rot : Conv2DActiveKey H W kH kW → Fin (2 ^ m) → PMF Ω_rot)
    (val_rot : Ω_rot → ℤ) (σ_rot : ℝ≥0)
    (hsub_rot : ∀ p r, HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2)
      (μ_rot p r).toMeasure)
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let c_act := slotConv2DActiveCount H W kH kW
      let B_m := c_act * (2 ^ m * (t / 2) * (t - 1))
      let B_noise := c_act * (2 ^ m * (t / 2) * B_v) +
        slotConv2DNoise (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW
      2 * (t * B_noise + (q % t) * B_m) < q) :
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (bfvConv2DDecodeErrorGame hm ζ hprim hHW b ℓ sRLWELaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
      (fun p => (Probability.PMF.pi (μ_rot p)).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_rot (ω r))
      K img (conv2DZeroPad K img)).succProbability ≤
      (if slotConv2DActiveCount H W kH kW = 0 then 0 else tail B_v σ_in) +
        ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_rot) := by
  simpa only [Finset.sum_const, Finset.card_univ, card_conv2DActiveKey, nsmul_eq_mul] using
    succProbability_bfvConv2DDecodeErrorGame_le hm ζ hprim hHW hq_decomp sRLWELaw _ _ K img hdec _
      (fun _ => _)
      (fun hact => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_v (hsub_in hact))
      (fun p => toOuterMeasure_polyOfCoeffLaw_le (μ_rot p) val_rot σ_rot B_ksk (hsub_rot p))

/-- Exact `= 1` failure sharpness for `bfvConv2DDecodeErrorGame`: shifting `inErrLaw` by
`BFV.delta q t • (plainLift m' - plainLift m)` with `conv2DZeroPad K img' ≠ conv2DZeroPad K img`
forces decoding to `conv2DZeroPad K img'` on every supported draw. -/
theorem succProbability_bfvConv2DDecodeErrorGame_shift_eq_one {m t q b ℓ B_ksk B_v H W kH kW : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img img' : Fin 2 → Fin H → Fin W → ZMod t)
    (hne : conv2DZeroPad K img' ≠ conv2DZeroPad K img)
    (hdec :
      let c_act := slotConv2DActiveCount H W kH kW
      let B_m := c_act * (2 ^ m * (t / 2) * (t - 1))
      let B_noise := c_act * (2 ^ m * (t / 2) * B_v) +
        slotConv2DNoise (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW
      2 * (t * B_noise + (q % t) * B_m) < q)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ 0)
    (hrot : ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    let shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) •
      (BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img')) -
        BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img)))
    (bfvConv2DDecodeErrorGame hm ζ hprim hHW b ℓ sRLWELaw (inErrLaw.map (shift + ·)) rotErrLaw
      K img (conv2DZeroPad K img)).succProbability = 1 := by
  dsimp only
  have henc (s a : Negacyclic (ZMod q) (2 ^ m)) (v : Negacyclic ℤ (2 ^ m)) :
      BFV.encrypt t s a ((BFV.delta q t : ℤ) •
          (BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img')) -
            BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img))) + v)
        ((batchEquiv hm ζ hprim).symm (pack2D hHW img)) =
      BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img')) := by
    simp only [BFV.encrypt]
    congr 3
    rw [smul_sub]
    abel
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hgame : bfvConv2DDecodeErrorGame hm ζ hprim hHW b ℓ sRLWELaw
        (inErrLaw.map ((BFV.delta q t : ℤ) •
          (BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img')) -
            BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img))) + ·))
        rotErrLaw K img (conv2DZeroPad K img) =
      sRLWELaw.bind fun s =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          inErrLaw.bind fun v =>
            (conv2DRotKeyLaw b ℓ 1 H W kH kW s rotErrLaw).map fun rotKeys =>
              decide ((fun row r c => batchEquiv hm ζ hprim (BFV.decrypt t s
                (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K)
                  (BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img')))))
                row (Fin.cast hHW (finProdFinEquiv (r, c)))) ≠ conv2DZeroPad K img) := by
    rw [bfvConv2DDecodeErrorGame]
    refine congrArg (_root_.PMF.bind _) (funext fun _ => congrArg (_root_.PMF.bind _)
      (funext fun _ => ?_))
    rw [_root_.PMF.bind_map]
    refine congrArg (_root_.PMF.bind _) (funext fun _ => ?_)
    dsimp only [Function.comp_def]
    rw [henc]
  rw [hgame]
  refine (toOuterMeasure_conv2DGame_le (c := 1) (B_ksk := B_ksk) (B_v := B_v) hm ζ hprim hHW
      sRLWELaw inErrLaw rotErrLaw K (conv2DZeroPad K img)
      (fun s a v => BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img')))
      (BFV.decrypt t) {false} 0 (fun _ => 0) (fun _ => hin) hrot
      fun s a v rotKeys hv hks => ?_).trans_eq (by simp)
  choose e he_ksk he_bd using hks
  have hok : (fun row r c => batchEquiv hm ζ hprim (BFV.decrypt t s
      (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K)
        (BFV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img')))))
      row (Fin.cast hHW (finProdFinEquiv (r, c)))) = conv2DZeroPad K img' := by
    funext row r c
    exact bfv_batchEquiv_decrypt_slotConv2D hm ζ hprim hHW hq_decomp s rotKeys
      (fun dr dc => if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then
        e ⟨(dr, dc), h⟩ else 0)
      (fun dr dc h1 hnz => by
        rw [dite_eq_left ⟨h1.1, h1.2, hnz⟩]
        simpa only [Nat.cast_one, one_zsmul] using he_ksk ⟨(dr, dc), ⟨h1.1, h1.2, hnz⟩⟩)
      (fun dr dc h1 hnz k l => by
        rw [dite_eq_left ⟨h1.1, h1.2, hnz⟩]
        exact he_bd ⟨(dr, dc), ⟨h1.1, h1.2, hnz⟩⟩ k l)
      K img' _ v (fun _ => BFV.phase_encrypt t s a v _) hv (fun _ => hdec) row r c
  rw [hok, Set.mem_singleton_iff, decide_eq_true hne]
  decide

/-! ### 4. BGV Tail Bound, Sub-Gaussian Corollary, and Exact `= 1` Shift -/

private theorem bgv_conv2D_decrypt_eq {m t q b ℓ B_ksk B_in H W kH kW : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (hks : ∀ p : Conv2DActiveKey H W kH kW, ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (p.val.1.val * W + p.val.2.val)) (Odd.pow odd_five) s)
        (rotKeys p.val.1 p.val.2) (fun k => (t : ℤ) • e k) ∧
      ∀ k l, |(e k).coeffs l| ≤ (B_ksk : ℤ))
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly v_in)
    (hm_in : slotConv2DActiveCount H W kH kW ≠ 0 →
      castPoly (q := t) v_in = (batchEquiv hm ζ hprim).symm (pack2D hHW img))
    (hv : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_in)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * (t / 2) * B_in) +
        slotConv2DNoise (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW * t) < q) :
    (fun row r c => batchEquiv hm ζ hprim
      (BGV.decrypt t s (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) ct))
      row (Fin.cast hHW (finProdFinEquiv (r, c)))) = conv2DZeroPad K img := by
  choose e he_ksk he_bd using hks
  funext row r c
  exact bgv_batchEquiv_decrypt_slotConv2D hm ζ hprim hHW hq_decomp s rotKeys
    (fun dr dc => if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then
      e ⟨(dr, dc), h⟩ else 0)
    (fun dr dc h1 hnz => by
      rw [dite_eq_left ⟨h1.1, h1.2, hnz⟩]
      exact he_ksk ⟨(dr, dc), ⟨h1.1, h1.2, hnz⟩⟩)
    (fun dr dc h1 hnz k l => by
      rw [dite_eq_left ⟨h1.1, h1.2, hnz⟩]
      exact he_bd ⟨(dr, dc), ⟨h1.1, h1.2, hnz⟩⟩ k l)
    K img ct v_in hph hm_in hv hdec row r c

/-- General tail union bound for `bgvConv2DDecodeErrorGame`, charging `δ_in` only when
`slotConv2DActiveCount H W kH kW ≠ 0` and `ℓ * δ_rot p` only on active nonzero rotation keys. -/
theorem succProbability_bgvConv2DDecodeErrorGame_le {m t q b ℓ B_ksk B_v H W kH kW : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * (t / 2) * (t / 2 + t * B_v)) +
        slotConv2DNoise (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW * t) < q)
    (δ_in : ℝ≥0) (δ_rot : Conv2DActiveKey H W kH kW → ℝ≥0)
    (hin : slotConv2DActiveCount H W kH kW ≠ 0 →
      inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ δ_in)
    (hrot : ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rot p) :
    (bgvConv2DDecodeErrorGame hm ζ hprim hHW b ℓ sRLWELaw inErrLaw rotErrLaw K img
      (conv2DZeroPad K img)).succProbability ≤
      (if slotConv2DActiveCount H W kH kW = 0 then 0 else δ_in) +
        ∑ p : Conv2DActiveKey H W kH kW, (ℓ : ℝ≥0) * δ_rot p := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_conv2DGame_le (c := t) (B_ksk := B_ksk) (B_v := B_v) hm ζ hprim hHW
      sRLWELaw inErrLaw rotErrLaw K (conv2DZeroPad K img)
      (fun s a v => BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img)))
      (BGV.decrypt t) {true} δ_in δ_rot hin hrot fun s a v rotKeys hv hks => ?_)
  have hok := bgv_conv2D_decrypt_eq hm ζ hprim hHW hq_decomp s rotKeys hks K img
    (BGV.encrypt t s a v ((batchEquiv hm ζ hprim).symm (pack2D hHW img))) _
    (fun _ => BGV.phase_encrypt t s a v _)
    (fun _ => by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (fun hact => BGV.abs_encrypt_phase_le _ (hv hact)) hdec
  rw [hok, Set.mem_singleton_iff, decide_eq_false (not_not.mpr rfl)]
  decide

/-- Sub-Gaussian exponential tail corollary for `bgvConv2DDecodeErrorGame`: charges only
`slotConv2DActiveCount H W kH kW - 1` active rotation keys with no positivity guards on `σ_*` and
guards `hsub_in` on `slotConv2DActiveCount H W kH kW ≠ 0 →`. -/
theorem succProbability_bgvConv2DDecodeErrorGame_le_of_subgaussian
    {m t q b ℓ B_ksk B_v H W kH kW : ℕ} [Fact t.Prime] [NeZero q]
    {Ω_in Ω_rot : Type*} [Finite Ω_in] [Finite Ω_rot]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : slotConv2DActiveCount H W kH kW ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_rot : Conv2DActiveKey H W kH kW → Fin (2 ^ m) → PMF Ω_rot)
    (val_rot : Ω_rot → ℤ) (σ_rot : ℝ≥0)
    (hsub_rot : ∀ p r, HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2)
      (μ_rot p r).toMeasure)
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * (t / 2) * (t / 2 + t * B_v)) +
        slotConv2DNoise (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW * t) < q) :
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (bgvConv2DDecodeErrorGame hm ζ hprim hHW b ℓ sRLWELaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
      (fun p => (Probability.PMF.pi (μ_rot p)).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_rot (ω r))
      K img (conv2DZeroPad K img)).succProbability ≤
      (if slotConv2DActiveCount H W kH kW = 0 then 0 else tail B_v σ_in) +
        ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_rot) := by
  simpa only [Finset.sum_const, Finset.card_univ, card_conv2DActiveKey, nsmul_eq_mul] using
    succProbability_bgvConv2DDecodeErrorGame_le hm ζ hprim hHW hq_decomp sRLWELaw _ _ K img hdec _
      (fun _ => _)
      (fun hact => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_v (hsub_in hact))
      (fun p => toOuterMeasure_polyOfCoeffLaw_le (μ_rot p) val_rot σ_rot B_ksk (hsub_rot p))

/-- Exact `= 1` failure sharpness for `bgvConv2DDecodeErrorGame`: shifting `inErrLaw` by
`((q / t : ℕ) : ℤ) • u` (`∀ i, |u.coeffs i| ≤ 1`) shifts the decoded image by
`-(q : ZMod t) • batchEquiv (castPoly u)` via `BGV.phase_encrypt_add_shift`, forcing exact
failure probability `1` whenever the shifted convolution differs from `conv2DZeroPad K img`. -/
theorem succProbability_bgvConv2DDecodeErrorGame_shift_eq_one {m t q b ℓ B_ksk B_v H W kH kW : ℕ}
    [Fact t.Prime] [NeZero q] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (u : Negacyclic ℤ (2 ^ m)) (hu : ∀ i, |u.coeffs i| ≤ 1)
    (hne : conv2DZeroPad K (fun row r c =>
      img row r c - (q : ZMod t) *
        batchEquiv hm ζ hprim (castPoly (q := t) u) row (Fin.cast hHW (finProdFinEquiv (r, c)))) ≠
      conv2DZeroPad K img)
    (hdec : 2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * (t / 2) * (t / 2 + t * B_v + q % t)) +
      slotConv2DNoise (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW * t) < q)
    (hin : inErrLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B_v : ℤ)} ≤ 0)
    (hrot : ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0) :
    (bgvConv2DDecodeErrorGame hm ζ hprim hHW b ℓ sRLWELaw
      (inErrLaw.map (· + ((q / t : ℕ) : ℤ) • u)) rotErrLaw
      K img (conv2DZeroPad K img)).succProbability = 1 := by
  let shiftImg : Fin 2 → Fin H → Fin W → ZMod t := fun row r c =>
    img row r c - (q : ZMod t) *
      batchEquiv hm ζ hprim (castPoly (q := t) u) row (Fin.cast hHW (finProdFinEquiv (r, c)))
  have hm_eq : (batchEquiv hm ζ hprim).symm (pack2D hHW img) - (q : ZMod t) • castPoly u =
      (batchEquiv hm ζ hprim).symm (pack2D hHW shiftImg) := by
    apply (batchEquiv hm ζ hprim).injective
    funext row col
    let p := finProdFinEquiv.symm (finCongr hHW.symm col)
    have hcol : col = Fin.cast hHW (finProdFinEquiv p) := by
      have hp : finProdFinEquiv p = finCongr hHW.symm col := Equiv.apply_symm_apply _ _
      rw [hp]
      rfl
    rw [hcol, RingEquiv.apply_symm_apply, map_sub, Nat.cast_smul_eq_nsmul, map_nsmul,
      Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, RingEquiv.apply_symm_apply,
      pack2D_apply, pack2D_apply, nsmul_eq_mul]
  have hact_ne := conv2D_act_ne_zero_of_ne K img shiftImg hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  have hgame : bgvConv2DDecodeErrorGame hm ζ hprim hHW b ℓ sRLWELaw
        (inErrLaw.map (· + ((q / t : ℕ) : ℤ) • u)) rotErrLaw K img (conv2DZeroPad K img) =
      sRLWELaw.bind fun s =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          inErrLaw.bind fun v =>
            (conv2DRotKeyLaw b ℓ t H W kH kW s rotErrLaw).map fun rotKeys =>
              decide ((fun row r c => batchEquiv hm ζ hprim (BGV.decrypt t s
                (slotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K)
                  (BGV.encrypt t s a (v + ((q / t : ℕ) : ℤ) • u)
                    ((batchEquiv hm ζ hprim).symm (pack2D hHW img)))))
                row (Fin.cast hHW (finProdFinEquiv (r, c)))) ≠ conv2DZeroPad K img) := by
    rw [bgvConv2DDecodeErrorGame]
    exact congrArg (_root_.PMF.bind _) (funext fun _ => congrArg (_root_.PMF.bind _)
      (funext fun _ => _root_.PMF.bind_map _ _ _))
  rw [hgame]
  refine (toOuterMeasure_conv2DGame_le (c := t) (B_ksk := B_ksk) (B_v := B_v) hm ζ hprim hHW
      sRLWELaw inErrLaw rotErrLaw K (conv2DZeroPad K img)
      (fun s a v => BGV.encrypt t s a (v + ((q / t : ℕ) : ℤ) • u)
        ((batchEquiv hm ζ hprim).symm (pack2D hHW img)))
      (BGV.decrypt t) {false} 0 (fun _ => 0) (fun _ => hin) hrot
      fun s a v rotKeys hv hks => ?_).trans_eq (by simp)
  obtain ⟨hph, hmod, hbd⟩ := BGV.phase_encrypt_add_shift s a v u (hv hact_ne) hu
    ((batchEquiv hm ζ hprim).symm (pack2D hHW img))
  have hok := bgv_conv2D_decrypt_eq hm ζ hprim hHW hq_decomp s rotKeys hks K shiftImg
    (BGV.encrypt t s a (v + ((q / t : ℕ) : ℤ) • u)
      ((batchEquiv hm ζ hprim).symm (pack2D hHW img))) _
    (fun _ => hph) (fun _ => hmod.trans hm_eq) (fun _ => hbd) (fun _ => hdec)
  rw [hok, Set.mem_singleton_iff, decide_eq_true hne]
  decide

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private def witC2nCoinVal (x : Bool) : ℤ := if x then 1 else -1

private def witC2nK : Fin 2 → Fin 2 → Fin 2 → ZMod 17
  | 0, 0, 0 => 1 | 0, 0, 1 => 3 | 0, 1, 0 => 2 | 0, 1, 1 => 4
  | 1, 0, 0 => 2 | 1, 0, 1 => 1 | 1, 1, 0 => 5 | 1, 1, 1 => 3

private def witC2nImg : Fin 2 → Fin 2 → Fin 2 → ZMod 17
  | 0, 0, 0 => 1 | 0, 0, 1 => 2 | 0, 1, 0 => 3 | 0, 1, 1 => 4
  | 1, 0, 0 => 2 | 1, 0, 1 => 1 | 1, 1, 0 => 4 | 1, 1, 1 => 5

private def witC2nImg' : Fin 2 → Fin 2 → Fin 2 → ZMod 17
  | 0, 0, 0 => 2 | 0, 0, 1 => 2 | 0, 1, 0 => 3 | 0, 1, 1 => 4
  | 1, 0, 0 => 2 | 1, 0, 1 => 1 | 1, 1, 0 => 4 | 1, 1, 1 => 5

private theorem witC2n_tail_lt :
    let tail := Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
    (if slotConv2DActiveCount 2 2 2 2 = 0 then (0 : ℝ≥0) else tail) +
      ((slotConv2DActiveCount 2 2 2 2 - 1 : ℕ) : ℝ≥0) * ((7 : ℝ≥0) * tail) < 1 := by
  have hexp : (4096 : ℝ) ≤ Real.exp 12 := by
    have hpow := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 12
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have hinv : Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 4096 :=
    (Real.exp_le_exp.mpr (by norm_num : _ ≤ (-12 : ℝ))).trans <| by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp
  have hle_r : ((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) ≤ 1 / 256 := by
    rw [NNReal.coe_one]
    calc ((2 ^ 3 : ℕ) : ℝ) * (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))
        = 16 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
            rw [← mul_assoc]
            norm_num
      _ ≤ 16 * (1 / 4096) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 1 / 256 := by norm_num
  have ht : (Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) : ℝ) ≤ 1 / 256 :=
    (Real.coe_toNNReal _ (by positivity)).le.trans hle_r
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  simp only [slotConv2DActiveCount, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    show min 2 2 * min 2 2 = 4 by decide, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte,
    show (4 - 1 : ℕ) = 3 by decide]
  rw [NNReal.coe_one] at ht
  push_cast
  linarith

private theorem witC2n_coin_tail_zero :
    ((Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun r => witC2nCoinVal (ω r)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (4 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  refine hbad fun i => ?_
  cases h : ω i <;> simp [witC2nCoinVal, h]

-- W1: Non-degenerate `m = 3, d = 8, t = 17, ζ = 3, H = W = kH = kW = 2` (`3` active rotation
-- keys, `q = 2 ^ 28`, `b = 4, ℓ = 7`, `B_v = B_ksk = 4, σ = 1`, fair `±1` coins, distinct nonzero
-- kernel weights): proves `< 1` sub-Gaussian tails AND exact `= 1` shift failure for BOTH BFV
-- and BGV.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let coinLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witC2nCoinVal (ω r)
    let bfvShift : Negacyclic ℤ (2 ^ 3) := (BFV.delta (2 ^ 28) 17 : ℤ) •
      (BFV.plainLift ((batchEquiv (by decide) 3 hprim).symm (pack2D hHW witC2nImg')) -
        BFV.plainLift ((batchEquiv (by decide) 3 hprim).symm (pack2D hHW witC2nImg)))
    (bfvConv2DDecodeErrorGame (q := 2 ^ 28) (by decide) 3 hprim hHW 4 7
        (PMF.uniformOfFintype _) coinLaw (fun _ => coinLaw) witC2nK witC2nImg
        (conv2DZeroPad witC2nK witC2nImg)).succProbability < 1 ∧
      (bgvConv2DDecodeErrorGame (q := 2 ^ 28) (by decide) 3 hprim hHW 4 7
        (PMF.uniformOfFintype _) coinLaw (fun _ => coinLaw) witC2nK witC2nImg
        (conv2DZeroPad witC2nK witC2nImg)).succProbability < 1 ∧
      (bfvConv2DDecodeErrorGame (q := 2 ^ 28) (by decide) 3 hprim hHW 4 7
        (PMF.uniformOfFintype _) (coinLaw.map (bfvShift + ·)) (fun _ => coinLaw) witC2nK
        witC2nImg (conv2DZeroPad witC2nK witC2nImg)).succProbability = 1 ∧
      (bgvConv2DDecodeErrorGame (q := 2 ^ 28) (by decide) 3 hprim hHW 4 7
        (PMF.uniformOfFintype _) (coinLaw.map (· + ((2 ^ 28 / 17 : ℕ) : ℤ) • (1 : Negacyclic ℤ 8)))
        (fun _ => coinLaw) witC2nK witC2nImg (conv2DZeroPad witC2nK witC2nImg)).succProbability =
        1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim hHW coinLaw bfvShift
  have hdecBfv : 2 * (17 * (slotConv2DActiveCount 2 2 2 2 * (2 ^ 3 * (17 / 2) * 4) +
      slotConv2DNoise (2 ^ 3) 4 7 4 (17 / 2) 2 2 2 2) +
    (2 ^ 28 % 17) * (slotConv2DActiveCount 2 2 2 2 * (2 ^ 3 * (17 / 2) * (17 - 1)))) < 2 ^ 28 := by
    decide
  have hdecBgv : 2 * (slotConv2DActiveCount 2 2 2 2 * (2 ^ 3 * (17 / 2) * (17 / 2 + 17 * 4)) +
      slotConv2DNoise (2 ^ 3) 4 7 4 (17 / 2) 2 2 2 2 * 17) < 2 ^ 28 := by decide
  have hdecBgvSh : 2 * (slotConv2DActiveCount 2 2 2 2 *
        (2 ^ 3 * (17 / 2) * (17 / 2 + 17 * 4 + 2 ^ 28 % 17)) +
      slotConv2DNoise (2 ^ 3) 4 7 4 (17 / 2) 2 2 2 2 * 17) < 2 ^ 28 := by decide
  have hbgvNe : conv2DZeroPad witC2nK (fun row r c =>
      witC2nImg row r c - (2 ^ 28 : ZMod 17) *
        batchEquiv (m := 3) (by decide) 3 hprim (castPoly (q := 17) (1 : Negacyclic ℤ (2 ^ 3)))
          row (Fin.cast hHW (finProdFinEquiv (r, c)))) ≠ conv2DZeroPad witC2nK witC2nImg := by
    intro h
    have hc := congrFun (congrFun (congrFun h 0) 0) 0
    simp only [map_one, Pi.one_apply, mul_one] at hc
    exact absurd hc (by decide)
  refine ⟨lt_of_le_of_lt (succProbability_bfvConv2DDecodeErrorGame_le_of_subgaussian
      (q := 2 ^ 28) (b := 4) (ℓ := 7) (B_ksk := 4) (B_v := 4) (by decide) 3 hprim hHW
      (fun _ => by norm_num) _ _ witC2nCoinVal 1
      (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      _ witC2nCoinVal 1 (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      witC2nK witC2nImg (fun _ => hdecBfv)) witC2n_tail_lt,
    lt_of_le_of_lt (succProbability_bgvConv2DDecodeErrorGame_le_of_subgaussian
      (q := 2 ^ 28) (b := 4) (ℓ := 7) (B_ksk := 4) (B_v := 4) (by decide) 3 hprim hHW
      (fun _ => by norm_num) _ _ witC2nCoinVal 1
      (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      _ witC2nCoinVal 1 (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      witC2nK witC2nImg (fun _ => hdecBgv)) witC2n_tail_lt,
    succProbability_bfvConv2DDecodeErrorGame_shift_eq_one (q := 2 ^ 28) (b := 4) (ℓ := 7)
      (B_ksk := 4) (B_v := 4) (by decide) 3 hprim hHW (fun _ => by norm_num) _ coinLaw _
      witC2nK witC2nImg witC2nImg' (by decide) hdecBfv witC2n_coin_tail_zero
      (fun _ => witC2n_coin_tail_zero),
    succProbability_bgvConv2DDecodeErrorGame_shift_eq_one (q := 2 ^ 28) (b := 4) (ℓ := 7)
      (B_ksk := 4) (B_v := 4) (by decide) 3 hprim hHW (fun _ => by norm_num) _ coinLaw _
      witC2nK witC2nImg 1 Negacyclic.abs_one_coeffs_le hbgvNe hdecBgvSh witC2n_coin_tail_zero
      (fun _ => witC2n_coin_tail_zero)⟩

-- W2: Boundary witnesses — `1 × 1` rotation-free kernel (universal arbitrary `rotErrLaw`, zero
-- rotation keys charged) and `kH = 0` empty kernel (universal arbitrary `inErrLaw`, `rotErrLaw`,
-- `μ_in`, `val_in`, zero error charged).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    (∀ (sLaw : PMF (Negacyclic (ZMod 4099) (2 ^ 3))) (inLaw : PMF (Negacyclic ℤ (2 ^ 3)))
      (rotLaw1 : Conv2DActiveKey 2 2 1 1 → PMF (Negacyclic ℤ (2 ^ 3)))
      (K1 : Fin 2 → Fin 1 → Fin 1 → ZMod 17) (img : Fin 2 → Fin 2 → Fin 2 → ZMod 17)
      (δ_in : ℝ≥0),
      inLaw.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (1 : ℤ)} ≤ δ_in →
      (bgvConv2DDecodeErrorGame (q := 4099) (by decide) 3 hprim hHW 0 0 sLaw inLaw rotLaw1 K1 img
        (conv2DZeroPad K1 img)).succProbability ≤ δ_in) ∧
    (∀ (sLaw : PMF (Negacyclic (ZMod 4099) (2 ^ 3))) (inLaw : PMF (Negacyclic ℤ (2 ^ 3)))
      (rotLaw0 : Conv2DActiveKey 2 2 0 2 → PMF (Negacyclic ℤ (2 ^ 3)))
      (K0 : Fin 2 → Fin 0 → Fin 2 → ZMod 17) (img : Fin 2 → Fin 2 → Fin 2 → ZMod 17),
      (bfvConv2DDecodeErrorGame (q := 4099) (by decide) 3 hprim hHW 0 0 sLaw inLaw rotLaw0 K0 img
        (conv2DZeroPad K0 img)).succProbability = 0 ∧
      (bgvConv2DDecodeErrorGame (q := 4099) (by decide) 3 hprim hHW 0 0 sLaw inLaw rotLaw0 K0 img
        (conv2DZeroPad K0 img)).succProbability = 0) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro hprim hHW
  refine ⟨fun sLaw inLaw rotLaw1 K1 img δ_in hin => ?_,
    fun sLaw inLaw rotLaw0 K0 img => ⟨?_, ?_⟩⟩
  · simpa only [slotConv2DActiveCount, mul_zero, Finset.sum_const_zero, add_zero,
      show min 1 2 * min 1 2 = 1 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] using
      succProbability_bgvConv2DDecodeErrorGame_le (q := 4099) (b := 0) (ℓ := 0)
        (B_ksk := 0) (B_v := 1) (by decide) 3 hprim hHW
        (fun h => by simp [slotConv2DActiveCount] at h) sLaw inLaw rotLaw1 K1 img
        (fun _ => by decide) δ_in (fun _ => 0) (fun _ => hin)
        (fun (p : Conv2DActiveKey 2 2 1 1) => by
          rcases p with ⟨⟨dr, dc⟩, h1, h2, hnz⟩
          omega)
  · refine le_antisymm ?_ zero_le
    simpa only [slotConv2DActiveCount, show min 0 2 * min 2 2 = 0 by decide, ↓reduceIte,
      Finset.sum_eq_zero (fun (p : Conv2DActiveKey 2 2 0 2) _ => p.val.1.elim0), add_zero] using
      succProbability_bfvConv2DDecodeErrorGame_le (q := 4099) (b := 0) (ℓ := 0)
        (B_ksk := 0) (B_v := 0) (by decide) 3 hprim hHW
        (fun h => by simp [slotConv2DActiveCount] at h) sLaw inLaw rotLaw0 K0 img
        (fun h => absurd rfl h) 0 (fun _ => 0) (fun h => absurd rfl h)
        (fun (p : Conv2DActiveKey 2 2 0 2) => p.val.1.elim0)
  · refine le_antisymm ?_ zero_le
    simpa only [slotConv2DActiveCount, show min 0 2 * min 2 2 = 0 by decide, ↓reduceIte,
      Finset.sum_eq_zero (fun (p : Conv2DActiveKey 2 2 0 2) _ => p.val.1.elim0), add_zero] using
      succProbability_bgvConv2DDecodeErrorGame_le (q := 4099) (b := 0) (ℓ := 0)
        (B_ksk := 0) (B_v := 0) (by decide) 3 hprim hHW
        (fun h => by simp [slotConv2DActiveCount] at h) sLaw inLaw rotLaw0 K0 img
        (fun h => absurd rfl h) 0 (fun _ => 0) (fun h => absurd rfl h)
        (fun (p : Conv2DActiveKey 2 2 0 2) => p.val.1.elim0)

end Cslib.Crypto.RLWE.SlotBatching
