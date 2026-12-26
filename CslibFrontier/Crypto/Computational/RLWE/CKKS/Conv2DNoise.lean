/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Conv2D
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Conv2DNoise
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games for Packed CKKS 2D Convolution

Extends `CslibFrontier/Crypto/Computational/RLWE/CKKS/Conv2D.lean` with probabilistic approximate
decoding-error games, sub-Gaussian tail bounds, and exact `= 1` noise-shift failure sharpness for
packed depth-0 one-sided zero-padded 2D cross-correlation (`SlotBatching.slotConv2D`) in both
unrescaled and rescaled (`q → q'`) CKKS (background: [CheonKimKimSong2017],
[CheonHanKimKimSong2018], [GentryHaleviSmart2012], [GentryHaleviSmart2012b], [Hoeffding1963],
[Vershynin2018]):

1. **Unrescaled CKKS 2D convolution game (`ckksConv2DDecodeErrorGame`)**: short-circuits to
   `PMF.pure false` when `slotConv2DActiveCount H W kH kW = 0`; otherwise samples an arbitrary
   secret `s` from `secretLaw`, a uniform mask `a`, input noise `e_in` from `inErrLaw`, and active
   unscaled (`c = 1`) rotation keys via `SlotBatching.conv2DRotKeyLaw`; encrypts `v_plain` with
   `(a, e_in)`, evaluates `SlotBatching.slotConv2D`, decrypts at scale `Δ_m * Δ_x`, and returns
   `true` iff some complex slot exceeds error tolerance `ε`.
2. **Rescaled (`q → q'`) CKKS 2D convolution game (`ckksRescaleConv2DDecodeErrorGame`)**:
   short-circuits to `PMF.pure false` when `slotConv2DActiveCount H W kH kW = 0`; otherwise samples
   an integer secret `s_int` from `secretIntLaw`, a uniform mask `a`, input noise `e_in`, and
   active unscaled rotation keys under `castPoly s_int`; evaluates
   `CKKS.rescale q q' ∘ SlotBatching.slotConv2D`, decrypts at `(q' / q) * (Δ_m * Δ_x)` under
   `castPoly s_int`, and returns `true` iff some slot exceeds `ε`.
3. **Tail union bounds, sub-Gaussian corollaries, and exact `= 1` shift sharpness**:
   - `succProbability_ckks{,Rescale}Conv2DDecodeErrorGame_le`: sharp union bounds charging `δ_s`
     (rescaled) and `δ_in` only when `slotConv2DActiveCount H W kH kW ≠ 0`, and `ℓ * δ_rot p` only
     over `SlotBatching.Conv2DActiveKey` when `ℓ ≠ 0`.
   - `succProbability_ckks{,Rescale}Conv2DDecodeErrorGame_le_of_subgaussian`: exponential tail
     corollaries via `RLWE.toOuterMeasure_polyOfCoeffLaw_le` with no positivity guards on `σ_*`.
   - `succProbability_ckks{,Rescale}Conv2DDecodeErrorGame_shift_eq_one`: exact `= 1` failure
     sharpness under an integer input-noise shift `e_shift` moving a chosen output slot `j₀`
     beyond `ε + E_out / Δ`.

## Scope

* Reuses `SlotBatching.Conv2DActiveKey`, `SlotBatching.card_conv2DActiveKey`, and
  `SlotBatching.conv2DRotKeyLaw` from
  `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2DNoise.lean`,
  `CKKS.ckksConv2DApproxErrBound`, `CKKS.decrypt_slotConv2D_ckks_error_le`, and
  `CKKS.decrypt_rescale_slotConv2D_ckks_error_le` from
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/Conv2D.lean`,
  `RLWE.toOuterMeasure_pi_scaledKskLaw_bind_le` from
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean`, and
  `RLWE.toOuterMeasure_polyOfCoeffLaw_le` from
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`.
* `[NeZero q]` is required by `PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))` and
  `SlotBatching.conv2DRotKeyLaw`. Non-vacuous premises (`hq`, `hΔ_m`, `hΔ_x`, `hvp`, `himg`,
  `hdec`, `hε`, `hin`, `hs`, `hsub_s`, `hsub_in`) are guarded on
  `slotConv2DActiveCount H W kH kW ≠ 0 →` (or `1 < slotConv2DActiveCount H W kH kW →` for `hq`),
  and rotation-key tail/sub-Gaussian premises are additionally guarded on `ℓ ≠ 0 →`.
* In sub-Gaussian corollaries, if `σ = 0`, Lean's real division yields `-(B + 1) ^ 2 / 0 = 0`, so
  `2 * exp 0 = 2`, giving a valid trivial upper bound.
* Computational RLWE/KDM security, circular key privacy, multi-channel strided convolutions, and
  variance-based propagation are out of scope. All `PMF`-valued laws and `Game`s are
  `noncomputable`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksConv2DDecodeErrorGame`: probabilistic decoding-error `Game` for
  unrescaled `SlotBatching.slotConv2D`.
* `Cslib.Crypto.RLWE.CKKS.ckksRescaleConv2DDecodeErrorGame`: probabilistic decoding-error `Game`
  for rescaled `CKKS.rescale q q' ∘ SlotBatching.slotConv2D`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksConv2DDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksConv2DDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksConv2DDecodeErrorGame_shift_eq_one`: unrescaled
  tail union bound, sub-Gaussian specialization, and exact `= 1` shift failure.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRescaleConv2DDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRescaleConv2DDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRescaleConv2DDecodeErrorGame_shift_eq_one`: rescaled
  tail union bound, sub-Gaussian specialization, and exact `= 1` shift failure.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409–437.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, Springer,
  2018, pp. 360–384.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850–867.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open Probability ProbabilityTheory
open scoped BigOperators NNReal

/-! ### 1. Decoding-Error Games -/

/-- Decoding-error `Game` for unrescaled CKKS `SlotBatching.slotConv2D`: short-circuits to
`PMF.pure false` when `slotConv2DActiveCount H W kH kW = 0`; otherwise samples `s`, uniform `a`,
input noise `e_in`, and active unscaled (`c = 1`) rotation keys, encrypts `v_plain` with
`(a, e_in)`, evaluates `slotConv2D`, and outputs `true` iff some slot exceeds tolerance `ε`. -/
@[expose] noncomputable def ckksConv2DDecodeErrorGame {m q H W kH kW : ℕ} [NeZero q]
    (hHW : H * W = 2 ^ m / 2) (b ℓ : ℕ) (Δ_m Δ_x : ℝ)
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (v_plain : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ) (ε : ℝ) : Game :=
  if slotConv2DActiveCount H W kH kW = 0 then PMF.pure false
  else
    secretLaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        inErrLaw.bind fun e_in =>
          (conv2DRotKeyLaw b ℓ 1 H W kH kW s rotErrLaw).map fun rotKeys =>
            let out := slotConv2D b ℓ H W rotKeys mask (encrypt s a v_plain e_in)
            decide (∃ j : Fin (2 ^ m / 2),
              ε < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_m * Δ_x) s out j -
                pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖)

/-- Decoding-error `Game` for rescaled (`q → q'`) CKKS `SlotBatching.slotConv2D`: short-circuits
to `PMF.pure false` when `slotConv2DActiveCount H W kH kW = 0`; otherwise samples integer secret
`s_int`, uniform `a`, input noise `e_in`, and active unscaled (`c = 1`) rotation keys under
`castPoly s_int`, applies `CKKS.rescale q q' ∘ SlotBatching.slotConv2D`, and outputs `true` iff
some slot exceeds tolerance `ε` at output scale `(q' / q) * (Δ_m * Δ_x)`. -/
@[expose] noncomputable def ckksRescaleConv2DDecodeErrorGame {m q H W kH kW : ℕ} [NeZero q]
    (hHW : H * W = 2 ^ m / 2) (q' b ℓ : ℕ) (Δ_m Δ_x : ℝ)
    (secretIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (v_plain : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ) (ε : ℝ) : Game :=
  if slotConv2DActiveCount H W kH kW = 0 then PMF.pure false
  else
    let Δ' : ℝ := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
    secretIntLaw.bind fun s_int =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        inErrLaw.bind fun e_in =>
          (conv2DRotKeyLaw b ℓ 1 H W kH kW (castPoly (q := q) s_int) rotErrLaw).map fun rotKeys =>
            let ct := encrypt (castPoly (q := q) s_int) a v_plain e_in
            let out := rescale q q' (slotConv2D b ℓ H W rotKeys mask ct)
            decide (∃ j : Fin (2 ^ m / 2),
              ε < ‖decrypt (pow_ne_zero m two_ne_zero) Δ' (castPoly (q := q') s_int) out j -
                pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖)

/-! ### 2. Shared Private Helpers -/

private theorem rescale_brs_le {m B_s : ℕ} (s_int : Negacyclic ℤ (2 ^ m))
    (hs_int : ∀ i, |s_int.coeffs i| ≤ (B_s : ℤ)) :
    ((2 ^ m : ℕ) : ℝ) * ((1 + ∑ l : Fin (2 ^ m), |(s_int.coeffs l : ℝ)|) / 2) ≤
      ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2) := by
  have hsum : ∑ l : Fin (2 ^ m), |(s_int.coeffs l : ℝ)| ≤ ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ) :=
    (Finset.sum_le_sum fun l _ =>
      (show |(s_int.coeffs l : ℝ)| ≤ (B_s : ℝ) by exact_mod_cast hs_int l)).trans_eq (by simp)
  gcongr

private theorem norm_embedInt_add_sub_le {m : ℕ} {Δ E_p : ℝ} {B_in : ℕ}
    (v e : Negacyclic ℤ (2 ^ m)) (target : Fin (2 ^ m / 2) → ℂ)
    (hv : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ : ℂ) * target j‖ ≤ E_p)
    (he : ∀ i, |e.coeffs i| ≤ (B_in : ℤ)) (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (v + e) j - (Δ : ℂ) * target j‖ ≤
      E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ) := by
  rw [map_add, Pi.add_apply, add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (hv j) (norm_embedInt_le (pow_ne_zero m two_ne_zero) e
    (B := (B_in : ℝ)) (fun i => by exact_mod_cast he i) j))

private theorem toOuterMeasure_ckksConv2DGame_le {S : Type*} {m q b ℓ B_ksk H W kH kW : ℕ}
    [NeZero q] (sOf : S → Negacyclic (ZMod q) (2 ^ m))
    (secretLaw : PMF S) (goodS : S → Prop)
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (goodE : Negacyclic ℤ (2 ^ m) → Prop)
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (pred : S → Negacyclic (ZMod q) (2 ^ m) → Negacyclic ℤ (2 ^ m) →
      (Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ) → Bool)
    (ev : Set Bool) (δ_s δ_in : ℝ≥0) (δ_rot : Conv2DActiveKey H W kH kW → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s | ¬ goodS s} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ goodE e} ≤ δ_in)
    (hrot : ℓ ≠ 0 → ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤
      δ_rot p)
    (hgood : ∀ s a e_in rotKeys, goodS s → goodE e_in →
      (∀ p : Conv2DActiveKey H W kH kW, ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (sOf s) (galoisAutomorph (5 ^ (p.val.1.val * W + p.val.2.val))
          (Odd.pow odd_five) (sOf s)) (rotKeys p.val.1 p.val.2) e ∧
        ∀ k l, |(e k).coeffs l| ≤ (B_ksk : ℤ)) →
      pred s a e_in rotKeys ∉ ev) :
    (secretLaw.bind fun s =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        inErrLaw.bind fun e_in =>
          (conv2DRotKeyLaw b ℓ 1 H W kH kW (sOf s) rotErrLaw).map fun rotKeys =>
            pred s a e_in rotKeys).toOuterMeasure ev ≤
      ((δ_s + δ_in + ∑ p : Conv2DActiveKey H W kH kW, (ℓ : ℝ≥0) * δ_rot p : ℝ≥0) : ENNReal) := by
  rw [add_assoc, ENNReal.coe_add]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le secretLaw _ {s | goodS s} ev _
    fun s _ hs' => ?_).trans (add_le_add hs le_rfl)
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  rw [ENNReal.coe_add]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le inErrLaw _
    {e | goodE e} ev _ fun e_in _ he_in => ?_).trans
      (add_le_add hin le_rfl)
  have hok (ks : Conv2DActiveKey H W kH kW → KeySwitchKey (2 ^ m) q ℓ)
      (hks : ∀ p : Conv2DActiveKey H W kH kW, ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK b (sOf s) (galoisAutomorph (5 ^ (p.val.1.val * W + p.val.2.val))
          (Odd.pow odd_five) (sOf s)) (ks p) (fun k => (1 : ℤ) • e k) ∧
        ∀ k l, |(e k).coeffs l| ≤ (B_ksk : ℤ)) :
      (PMF.pure (pred s a e_in fun dr dc =>
        if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then
          ks ⟨(dr, dc), h⟩ else ⟨fun _ => ⟨0, 0⟩⟩)).toOuterMeasure ev ≤ 0 := by
    let rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ := fun dr dc =>
      if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then
        ks ⟨(dr, dc), h⟩ else ⟨fun _ => ⟨0, 0⟩⟩
    have hg := hgood s a e_in rotKeys hs' he_in fun p => by
      obtain ⟨e, hk, hb⟩ := hks p
      dsimp only [rotKeys]
      rw [dite_eq_left p.property]
      exact ⟨e, by simpa only [one_zsmul] using hk, hb⟩
    rw [PMF.toOuterMeasure_pure_apply]
    exact (ite_eq_right hg).le
  rw [conv2DRotKeyLaw, _root_.PMF.map_comp, ← _root_.PMF.bind_pure_comp]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, ENNReal.coe_zero]
    exact Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ks =>
      hok ks fun _ => ⟨Fin.elim0, by simp [IsKSK], fun j => j.elim0⟩
  · simpa only [add_zero, Function.comp_def] using toOuterMeasure_pi_scaledKskLaw_bind_le
      (q := fun _ => q) (ℓ := fun _ => ℓ) (fun _ => b) 1 B_ksk rotErrLaw (fun _ => sOf s)
      (fun p => galoisAutomorph (5 ^ (p.val.1.val * W + p.val.2.val)) (Odd.pow odd_five) (sOf s))
      δ_rot (hrot hℓ) ev _ (errRest := 0) hok

private theorem sum_ksk_err_le {m q b ℓ B_ksk H W kH kW : ℕ}
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotKeys : Fin kH → Fin kW → KeySwitchKey (2 ^ m) q ℓ)
    (hks : ∀ p : Conv2DActiveKey H W kH kW, ∃ e : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b s (galoisAutomorph (5 ^ (p.val.1.val * W + p.val.2.val))
        (Odd.pow odd_five) s) (rotKeys p.val.1 p.val.2) e ∧
      ∀ k l, |(e k).coeffs l| ≤ (B_ksk : ℤ)) :
    ∃ e_ksk : Fin kH → Fin kW → Fin ℓ → Negacyclic ℤ (2 ^ m),
      (∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
        IsKSK b s (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) s)
          (rotKeys dr dc) (e_ksk dr dc)) ∧
      (∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
        ∀ k l, |(e_ksk dr dc k).coeffs l| ≤ (B_ksk : ℤ)) := by
  choose e he_ksk he_bd using hks
  refine ⟨fun dr dc => if h : dr.val < H ∧ dc.val < W ∧ dr.val * W + dc.val ≠ 0 then
    e ⟨(dr, dc), h⟩ else 0, fun dr dc h1 hnz => ?_, fun dr dc h1 hnz k l => ?_⟩
  · dsimp only
    rw [dite_eq_left ⟨h1.1, h1.2, hnz⟩]
    exact he_ksk ⟨(dr, dc), ⟨h1.1, h1.2, hnz⟩⟩
  · dsimp only
    rw [dite_eq_left ⟨h1.1, h1.2, hnz⟩]
    exact he_bd ⟨(dr, dc), ⟨h1.1, h1.2, hnz⟩⟩ k l

private theorem toOuterMeasure_shift_bad_le_zero {m B : ℕ}
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (e_shift : Negacyclic ℤ (2 ^ m))
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤ 0) :
    (inErrLaw.map (· + e_shift)).toOuterMeasure {e | ¬ ∀ i, |(e - e_shift).coeffs i| ≤ (B : ℤ)} ≤
      0 := by
  have heq : (inErrLaw.map (· + e_shift)).toOuterMeasure
        {e | ¬ ∀ i, |(e - e_shift).coeffs i| ≤ (B : ℤ)} =
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext e
    simp [add_sub_cancel_right]
  exact heq.trans_le hin

/-! ### 3. Unrescaled CKKS 2D Convolution Tail, Sub-Gaussian, and Shift Theorems -/

/-- General tail union bound for `ckksConv2DDecodeErrorGame`: charges `δ_in` only when
`slotConv2DActiveCount H W kH kW ≠ 0` and `ℓ * δ_rot p` only on active nonzero rotation keys when
`ℓ ≠ 0`, leaving `secretLaw` completely unconstrained. -/
theorem succProbability_ckksConv2DDecodeErrorGame_le {m q b ℓ B_in B_ksk B_mask H W kH kW : ℕ}
    [NeZero q] (hHW : H * W = 2 ^ m / 2)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (v_plain : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_p E_m ε : ℝ}
    (hΔ_m : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_m)
    (hΔ_x : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hvp : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_plain j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_p)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      (Δ_m * Δ_x) * (K_norm * B_x) +
        ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in <
        (q : ℝ) / 2)
    (hε : slotConv2DActiveCount H W kH kW ≠ 0 →
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in /
        (Δ_m * Δ_x) ≤ ε)
    (δ_in : ℝ≥0) (δ_rot : Conv2DActiveKey H W kH kW → ℝ≥0)
    (hin : slotConv2DActiveCount H W kH kW ≠ 0 →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrot : ℓ ≠ 0 → ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤
      δ_rot p) :
    (ckksConv2DDecodeErrorGame hHW b ℓ Δ_m Δ_x secretLaw inErrLaw rotErrLaw mask v_plain
      kernel img ε).succProbability ≤
      (if slotConv2DActiveCount H W kH kW = 0 then 0 else δ_in) +
        ∑ p : Conv2DActiveKey H W kH kW, (ℓ : ℝ≥0) * δ_rot p := by
  by_cases hact0 : slotConv2DActiveCount H W kH kW = 0
  · simp [ckksConv2DDecodeErrorGame, hact0, Game.succProbability_pure_false]
  simp only [ckksConv2DDecodeErrorGame, hact0, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [zero_add] using toOuterMeasure_ckksConv2DGame_le (S := Negacyclic (ZMod q) (2 ^ m))
    (B_ksk := B_ksk) (fun s => s) secretLaw (fun _ => True) inErrLaw
    (fun e => ∀ i, |e.coeffs i| ≤ (B_in : ℤ)) rotErrLaw _ {true} 0
    δ_in δ_rot (by simp) (hin hact0) hrot fun s a e_in rotKeys _ he_in hks => by
      obtain ⟨e_ksk, hksk, he_ksk⟩ := sum_ksk_err_le s rotKeys hks
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
      intro j
      exact (decrypt_slotConv2D_ckks_error_le hHW hq s rotKeys e_ksk hksk he_ksk mask hmask_bd
        kernel img hΔ_m hΔ_x hmask_approx (encrypt s a v_plain e_in) (v_plain + e_in)
        (fun _ => phase_encrypt s a v_plain e_in)
        (fun _ => norm_embedInt_add_sub_le v_plain e_in _ (hvp hact0) he_in)
        himg hdec j).trans (hε hact0)

/-- Sub-Gaussian exponential tail corollary for `ckksConv2DDecodeErrorGame`: charges only
`slotConv2DActiveCount H W kH kW - 1` active rotation keys with no positivity guards on `σ_*`. -/
theorem succProbability_ckksConv2DDecodeErrorGame_le_of_subgaussian
    {m q b ℓ B_in B_ksk B_mask H W kH kW : ℕ} [NeZero q]
    {Ω_in Ω_rot : Type*} [Finite Ω_in] [Finite Ω_rot]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    (hHW : H * W = 2 ^ m / 2)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : slotConv2DActiveCount H W kH kW ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_rot : Conv2DActiveKey H W kH kW → Fin (2 ^ m) → PMF Ω_rot)
    (val_rot : Ω_rot → ℤ) (σ_rot : ℝ≥0)
    (hsub_rot : ℓ ≠ 0 → ∀ p r, HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2)
      (μ_rot p r).toMeasure)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (v_plain : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_p E_m ε : ℝ}
    (hΔ_m : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_m)
    (hΔ_x : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hvp : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_plain j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_p)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      (Δ_m * Δ_x) * (K_norm * B_x) +
        ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in <
        (q : ℝ) / 2)
    (hε : slotConv2DActiveCount H W kH kW ≠ 0 →
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x E_m E_in /
        (Δ_m * Δ_x) ≤ ε) :
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (ckksConv2DDecodeErrorGame hHW b ℓ Δ_m Δ_x secretLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
      (fun p => (Probability.PMF.pi (μ_rot p)).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_rot (ω r))
      mask v_plain kernel img ε).succProbability ≤
      (if slotConv2DActiveCount H W kH kW = 0 then 0 else tail B_in σ_in) +
        ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_rot) := by
  simpa only [Finset.sum_const, Finset.card_univ, card_conv2DActiveKey, nsmul_eq_mul] using
    succProbability_ckksConv2DDecodeErrorGame_le hHW hq secretLaw _ _ mask hmask_bd v_plain kernel
      img hΔ_m hΔ_x hmask_approx hvp himg hdec hε _ (fun _ => _)
      (fun hact => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hact))
      (fun hℓ p => toOuterMeasure_polyOfCoeffLaw_le (μ_rot p) val_rot σ_rot B_ksk (hsub_rot hℓ p))

/-- Exact `= 1` failure sharpness for `ckksConv2DDecodeErrorGame`: shifting `inErrLaw` by
`e_shift` (so `v_plain + e_shift` approximates `Δ_x * pack2D img'` within `E_p`) forces slot `j₀`
to exceed `ε` on every supported execution whenever `ε + E_out / (Δ_m * Δ_x)` is strictly below
the target slot separation at `j₀`. -/
theorem succProbability_ckksConv2DDecodeErrorGame_shift_eq_one
    {m q b ℓ B_in B_ksk B_mask H W kH kW : ℕ} [NeZero q] (hHW : H * W = 2 ^ m / 2)
    (hact : slotConv2DActiveCount H W kH kW ≠ 0)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (v_plain e_shift : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img img' : Fin H → Fin W → ℂ) (j₀ : Fin (2 ^ m / 2))
    {Δ_m Δ_x B_x' E_p E_m ε : ℝ} (hΔ_m : 0 < Δ_m) (hΔ_x : 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hvp' : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (v_plain + e_shift) j -
      (Δ_x : ℂ) * pack2D hHW (fun _ => img') 0 j‖ ≤ E_p)
    (himg' : ∀ r c, ‖img' r c‖ ≤ B_x')
    (hdec :
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      (Δ_m * Δ_x) * (K_norm * B_x') +
        ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x' E_m E_in <
        (q : ℝ) / 2)
    (hshift :
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x'
        E_m E_in
      ε + E_out / (Δ_m * Δ_x) <
        ‖pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img')) 0 j₀ -
          pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j₀‖)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ 0)
    (hrot : ℓ ≠ 0 → ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤
      0) :
    (ckksConv2DDecodeErrorGame hHW b ℓ Δ_m Δ_x secretLaw (inErrLaw.map (· + e_shift)) rotErrLaw
      mask v_plain kernel img ε).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [ckksConv2DDecodeErrorGame, hact, ↓reduceIte]
  refine (toOuterMeasure_ckksConv2DGame_le (S := Negacyclic (ZMod q) (2 ^ m))
    (B_ksk := B_ksk) (fun s => s) secretLaw (fun _ => True)
    (inErrLaw.map (· + e_shift)) (fun e => ∀ i, |(e - e_shift).coeffs i| ≤ (B_in : ℤ))
    rotErrLaw _ {false} 0 0 (fun _ => 0) (by simp)
    (toOuterMeasure_shift_bad_le_zero inErrLaw e_shift hin) hrot
    fun s a e_in rotKeys _ he_in hks => ?_).trans_eq (by simp)
  obtain ⟨e_ksk, hksk, he_ksk⟩ := sum_ksk_err_le s rotKeys hks
  have hok := decrypt_slotConv2D_ckks_error_le hHW hq s rotKeys e_ksk hksk he_ksk mask hmask_bd
    kernel img' (fun _ => hΔ_m) (fun _ => hΔ_x) hmask_approx (encrypt s a v_plain e_in)
    ((v_plain + e_shift) + (e_in - e_shift))
    (fun _ => by
      rw [phase_encrypt, add_add_sub_cancel])
    (fun _ => norm_embedInt_add_sub_le (v_plain + e_shift) (e_in - e_shift) _ hvp' he_in)
    (fun _ => himg') (fun _ => hdec) j₀
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  exact ⟨j₀, norm_sub_triangle_of_lt hok hshift⟩

/-! ### 4. Rescaled CKKS 2D Convolution Tail, Sub-Gaussian, and Shift Theorems -/

/-- General tail union bound for `ckksRescaleConv2DDecodeErrorGame`: charges `δ_s` and `δ_in` only
when `slotConv2DActiveCount H W kH kW ≠ 0` and `ℓ * δ_rot p` only on active nonzero rotation keys
when `ℓ ≠ 0`. -/
theorem succProbability_ckksRescaleConv2DDecodeErrorGame_le
    {m q q' b ℓ B_s B_in B_ksk B_mask H W kH kW : ℕ} [NeZero q] (hHW : H * W = 2 ^ m / 2)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (v_plain : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_p E_m ε : ℝ}
    (hΔ_m : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_m)
    (hΔ_x : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hvp : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_plain j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_p)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x
        E_m E_in
      let B_rs : ℝ := ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)
      let Δ' : ℝ := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
      Δ' * (K_norm * B_x) + (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) < (q' : ℝ) / 2)
    (hε : slotConv2DActiveCount H W kH kW ≠ 0 →
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x
        E_m E_in
      let B_rs : ℝ := ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)
      let Δ' : ℝ := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
      (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) / Δ' ≤ ε)
    (δ_s δ_in : ℝ≥0) (δ_rot : Conv2DActiveKey H W kH kW → ℝ≥0)
    (hs : slotConv2DActiveCount H W kH kW ≠ 0 →
      secretIntLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hin : slotConv2DActiveCount H W kH kW ≠ 0 →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hrot : ℓ ≠ 0 → ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤
      δ_rot p) :
    (ckksRescaleConv2DDecodeErrorGame (q := q) hHW q' b ℓ Δ_m Δ_x secretIntLaw inErrLaw rotErrLaw
      mask v_plain kernel img ε).succProbability ≤
      (if slotConv2DActiveCount H W kH kW = 0 then 0 else δ_s + δ_in) +
        ∑ p : Conv2DActiveKey H W kH kW, (ℓ : ℝ≥0) * δ_rot p := by
  by_cases hact0 : slotConv2DActiveCount H W kH kW = 0
  · simp [ckksRescaleConv2DDecodeErrorGame, hact0, Game.succProbability_pure_false]
  simp only [ckksRescaleConv2DDecodeErrorGame, hact0, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le <|
    toOuterMeasure_ckksConv2DGame_le (S := Negacyclic ℤ (2 ^ m)) (B_ksk := B_ksk)
      (castPoly (q := q)) secretIntLaw (fun s => ∀ i, |s.coeffs i| ≤ (B_s : ℤ)) inErrLaw
      (fun e => ∀ i, |e.coeffs i| ≤ (B_in : ℤ))
      rotErrLaw _ {true} δ_s δ_in δ_rot (hs hact0) (hin hact0) hrot
      fun s_int a e_in rotKeys hs_int he_in hks => by
        obtain ⟨e_ksk, hksk, he_ksk⟩ := sum_ksk_err_le (castPoly (q := q) s_int) rotKeys hks
        have hBrs := rescale_brs_le s_int hs_int
        simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
        intro j
        exact (decrypt_rescale_slotConv2D_ckks_error_le hHW (fun _ => NeZero.pos q) hq s_int
          rotKeys e_ksk hksk he_ksk mask hmask_bd kernel img (hΔ_m hact0) (hΔ_x hact0) hmask_approx
          (encrypt (castPoly (q := q) s_int) a v_plain e_in) (v_plain + e_in)
          (fun _ => phase_encrypt _ a v_plain e_in)
          (fun _ => norm_embedInt_add_sub_le v_plain e_in _ (hvp hact0) he_in) himg
          (fun h => (add_le_add_right (add_le_add_right hBrs _) _).trans_lt (hdec h)) j).trans
          ((div_le_div_of_nonneg_right (add_le_add_right hBrs _)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (mul_pos (hΔ_m hact0) (hΔ_x hact0)).le)).trans (hε hact0))

/-- Sub-Gaussian exponential tail corollary for `ckksRescaleConv2DDecodeErrorGame`: charges
`δ_s + δ_in` only when `slotConv2DActiveCount H W kH kW ≠ 0` and only active nonzero rotation keys
when `ℓ ≠ 0`, with no positivity guards on `σ_*`. -/
theorem succProbability_ckksRescaleConv2DDecodeErrorGame_le_of_subgaussian
    {m q q' b ℓ B_s B_in B_ksk B_mask H W kH kW : ℕ} [NeZero q]
    {Ω_s Ω_in Ω_rot : Type*} [Finite Ω_s] [Finite Ω_in] [Finite Ω_rot]
    [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    (hHW : H * W = 2 ^ m / 2)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (μ_s : Fin (2 ^ m) → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (hsub_s : slotConv2DActiveCount H W kH kW ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s r).toMeasure)
    (μ_in : Fin (2 ^ m) → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : slotConv2DActiveCount H W kH kW ≠ 0 →
      ∀ r, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in r).toMeasure)
    (μ_rot : Conv2DActiveKey H W kH kW → Fin (2 ^ m) → PMF Ω_rot)
    (val_rot : Ω_rot → ℤ) (σ_rot : ℝ≥0)
    (hsub_rot : ℓ ≠ 0 → ∀ p r, HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2)
      (μ_rot p r).toMeasure)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (v_plain : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_p E_m ε : ℝ}
    (hΔ_m : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_m)
    (hΔ_x : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hvp : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_plain j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_p)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hdec : slotConv2DActiveCount H W kH kW ≠ 0 →
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x
        E_m E_in
      let B_rs : ℝ := ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)
      let Δ' : ℝ := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
      Δ' * (K_norm * B_x) + (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) < (q' : ℝ) / 2)
    (hε : slotConv2DActiveCount H W kH kW ≠ 0 →
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x
        E_m E_in
      let B_rs : ℝ := ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)
      let Δ' : ℝ := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
      (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) / Δ' ≤ ε) :
    let tail (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (ckksRescaleConv2DDecodeErrorGame (q := q) hHW q' b ℓ Δ_m Δ_x
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun r => val_s (ω r))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun r => val_in (ω r))
      (fun p => (Probability.PMF.pi (μ_rot p)).map fun ω =>
        Negacyclic.ofCoeffs fun r => val_rot (ω r))
      mask v_plain kernel img ε).succProbability ≤
      (if slotConv2DActiveCount H W kH kW = 0 then 0 else tail B_s σ_s + tail B_in σ_in) +
        ((slotConv2DActiveCount H W kH kW - 1 : ℕ) : ℝ≥0) * ((ℓ : ℝ≥0) * tail B_ksk σ_rot) := by
  simpa only [Finset.sum_const, Finset.card_univ, card_conv2DActiveKey, nsmul_eq_mul] using
    succProbability_ckksRescaleConv2DDecodeErrorGame_le hHW hq _ _ _ mask hmask_bd v_plain kernel
      img hΔ_m hΔ_x hmask_approx hvp himg hdec hε _ _ (fun _ => _)
      (fun hact => toOuterMeasure_polyOfCoeffLaw_le μ_s val_s σ_s B_s (hsub_s hact))
      (fun hact => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hact))
      (fun hℓ p => toOuterMeasure_polyOfCoeffLaw_le (μ_rot p) val_rot σ_rot B_ksk (hsub_rot hℓ p))

/-- Exact `= 1` failure sharpness for `ckksRescaleConv2DDecodeErrorGame`: shifting `inErrLaw` by
`e_shift` (so `v_plain + e_shift` approximates `Δ_x * pack2D img'` within `E_p`) forces slot `j₀`
to exceed `ε` on every supported execution whenever `ε + E_rs / Δ'` is strictly below the target
slot separation at `j₀`. -/
theorem succProbability_ckksRescaleConv2DDecodeErrorGame_shift_eq_one
    {m q q' b ℓ B_s B_in B_ksk B_mask H W kH kW : ℕ} [NeZero q] (hHW : H * W = 2 ^ m / 2)
    (hact : slotConv2DActiveCount H W kH kW ≠ 0)
    (hq : 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (secretIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : Conv2DActiveKey H W kH kW → PMF (Negacyclic ℤ (2 ^ m)))
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (v_plain e_shift : Negacyclic ℤ (2 ^ m))
    (kernel : Fin kH → Fin kW → ℂ) (img img' : Fin H → Fin W → ℂ) (j₀ : Fin (2 ^ m / 2))
    {Δ_m Δ_x B_x' E_p E_m ε : ℝ} (hΔ_m : 0 < Δ_m) (hΔ_x : 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (hvp' : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (v_plain + e_shift) j -
      (Δ_x : ℂ) * pack2D hHW (fun _ => img') 0 j‖ ≤ E_p)
    (himg' : ∀ r c, ‖img' r c‖ ≤ B_x')
    (hdec :
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x'
        E_m E_in
      let B_rs : ℝ := ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)
      let Δ' : ℝ := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
      Δ' * (K_norm * B_x') + (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) < (q' : ℝ) / 2)
    (hshift :
      let E_in := E_p + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)
      let E_out := ckksConv2DApproxErrBound (2 ^ m) b ℓ B_ksk B_mask H W kernel Δ_m Δ_x B_x'
        E_m E_in
      let B_rs : ℝ := ((2 ^ m : ℕ) : ℝ) * ((1 + ((2 ^ m : ℕ) : ℝ) * (B_s : ℝ)) / 2)
      let Δ' : ℝ := ((q' : ℝ) / (q : ℝ)) * (Δ_m * Δ_x)
      ε + (((q' : ℝ) / (q : ℝ)) * E_out + B_rs) / Δ' <
        ‖pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img')) 0 j₀ -
          pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j₀‖)
    (hs : secretIntLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ 0)
    (hrot : ℓ ≠ 0 → ∀ p, (rotErrLaw p).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤
      0) :
    (ckksRescaleConv2DDecodeErrorGame (q := q) hHW q' b ℓ Δ_m Δ_x secretIntLaw
      (inErrLaw.map (· + e_shift)) rotErrLaw mask v_plain kernel img ε).succProbability = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [ckksRescaleConv2DDecodeErrorGame, hact, ↓reduceIte]
  refine (toOuterMeasure_ckksConv2DGame_le (S := Negacyclic ℤ (2 ^ m))
    (B_ksk := B_ksk) (castPoly (q := q)) secretIntLaw (fun s => ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (inErrLaw.map (· + e_shift)) (fun e => ∀ i, |(e - e_shift).coeffs i| ≤ (B_in : ℤ))
    rotErrLaw _ {false} 0 0 (fun _ => 0) hs
    (toOuterMeasure_shift_bad_le_zero inErrLaw e_shift hin) hrot
    fun s_int a e_in rotKeys hs_int he_in hks => ?_).trans_eq (by simp)
  obtain ⟨e_ksk, hksk, he_ksk⟩ := sum_ksk_err_le (castPoly (q := q) s_int) rotKeys hks
  have hBrs := rescale_brs_le s_int hs_int
  have hok := decrypt_rescale_slotConv2D_ckks_error_le hHW (fun _ => NeZero.pos q) hq s_int
    rotKeys e_ksk hksk he_ksk mask hmask_bd kernel img' hΔ_m hΔ_x hmask_approx
    (encrypt (castPoly (q := q) s_int) a v_plain e_in)
    ((v_plain + e_shift) + (e_in - e_shift))
    (fun _ => by rw [phase_encrypt, add_add_sub_cancel])
    (fun _ => norm_embedInt_add_sub_le (v_plain + e_shift) (e_in - e_shift) _ hvp' he_in)
    (fun _ => himg') (fun _ => (add_le_add_right (add_le_add_right hBrs _) _).trans_lt hdec) j₀
  have hok' := hok.trans (div_le_div_of_nonneg_right (add_le_add_right hBrs _) (by positivity))
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  exact ⟨j₀, norm_sub_triangle_of_lt hok' hshift⟩

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private def witC2dCoin (x : Bool) : ℤ := if x then 1 else -1

private def witC2dImg : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 4

private def witC2dImgShift : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 0

private def witC2dImg' : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 2 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 4

private def witC2dKer : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => -1 | 1, 1 => 1

private theorem witC2d_coin_tail_zero :
    ((Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun r => witC2dCoin (ω r)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (1 : ℤ)} ≤ 0 := by
  rw [Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun e he hbad => ?_]
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  refine hbad fun i => ?_
  cases h : ω i <;> dsimp only [witC2dCoin] <;> rw [h] <;> decide

private theorem witC2d_sg_lt_one :
    let tail := Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
    (if slotConv2DActiveCount 2 2 2 2 = 0 then (0 : ℝ≥0) else tail + tail) +
      ((slotConv2DActiveCount 2 2 2 2 - 1 : ℕ) : ℝ≥0) * ((80 : ℝ≥0) * tail) < 1 := by
  have hexp := Real.exp_le_half_pow 18 (x := -((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    (by norm_num)
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  simp only [slotConv2DActiveCount, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    (show min 2 2 * min 2 2 = 4 by decide), (show (4 : ℕ) ≠ 0 by decide),
    ↓reduceIte, (show (4 - 1 : ℕ) = 3 by decide)]
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at hexp ⊢
  linarith

private theorem witC2d_ker_sum :
    (∑ dr : Fin 2, ∑ dc : Fin 2,
      if dr.val < 2 ∧ dc.val < 2 then ‖witC2dKer dr dc‖ else 0) = 5 := by
  norm_num [Fin.sum_univ_two, witC2dKer]

private theorem witC2d_err_bounds :
    let E_out := ckksConv2DApproxErrBound (2 ^ 3) 1 80 5 20000000004 2 2 witC2dKer
      (10 ^ 10) (10 ^ 10) 4 4 44
    let B_rs : ℝ := ((2 ^ 3 : ℕ) : ℝ) * ((1 + ((2 ^ 3 : ℕ) : ℝ) * ((5 : ℕ) : ℝ)) / 2)
    let Δ' : ℝ := ((2 ^ 70 : ℕ) : ℝ) / ((2 ^ 80 : ℕ) : ℝ) * ((10 ^ 10 : ℝ) * (10 ^ 10 : ℝ))
    ((10 ^ 10 : ℝ) * (10 ^ 10 : ℝ)) * (5 * 4) + E_out < ((2 ^ 80 : ℕ) : ℝ) / 2 ∧
    E_out / ((10 ^ 10 : ℝ) * (10 ^ 10 : ℝ)) ≤ 1 / 100 ∧
    Δ' * (5 * 4) + (((2 ^ 70 : ℕ) : ℝ) / ((2 ^ 80 : ℕ) : ℝ) * E_out + B_rs) <
      ((2 ^ 70 : ℕ) : ℝ) / 2 ∧
    (((2 ^ 70 : ℕ) : ℝ) / ((2 ^ 80 : ℕ) : ℝ) * E_out + B_rs) / Δ' ≤ 1 / 100 := by
  have hE : ckksConv2DApproxErrBound (2 ^ 3) 1 80 5 20000000004 2 2 witC2dKer
      (10 ^ 10) (10 ^ 10) 4 4 44 < 2 * 10 ^ 17 := by
    unfold ckksConv2DApproxErrBound
    rw [witC2d_ker_sum]
    norm_num [slotConv2DActiveCount, slotConv2DNoise]
  norm_num at hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith

private theorem witC2d_mask_props (hHW : 2 * 2 = 2 ^ 3 / 2) :
    let mask := fun dr dc =>
      encode (m := 3) (by decide) (10 ^ 10) (conv2DMaskSlots hHW (fun _ => witC2dKer) dr dc 0)
    (∀ dr dc, dr.val < 2 ∧ dc.val < 2 → ∀ j,
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (mask dr dc) j -
        ((10 ^ 10 : ℝ) : ℂ) * conv2DMaskSlots hHW (fun _ => witC2dKer) dr dc 0 j‖ ≤ (4 : ℝ)) ∧
    (∀ dr dc, dr.val < 2 ∧ dc.val < 2 → dr.val * 2 + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ (20000000004 : ℕ)) := by
  intro mask
  have hma : ∀ dr dc, dr.val < 2 ∧ dc.val < 2 → ∀ j,
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (mask dr dc) j -
        ((10 ^ 10 : ℝ) : ℂ) * conv2DMaskSlots hHW (fun _ => witC2dKer) dr dc 0 j‖ ≤ (4 : ℝ) :=
    fun _ _ _ j => (norm_embedInt_encode_sub_le (m := 3) (by decide) (10 ^ 10) _ j).trans
      (by norm_num)
  refine ⟨hma, fun dr dc _ _ l => ?_⟩
  have hM j : ‖conv2DMaskSlots hHW (fun _ => witC2dKer) dr dc 0 j‖ ≤ 2 := by
    have hj : j = Fin.cast hHW (finProdFinEquiv (finProdFinEquiv.symm (finCongr hHW.symm j))) :=
      Fin.ext (Nat.mod_add_div j.val 2).symm
    rw [hj, conv2DMaskSlots_apply]
    split_ifs
    · fin_cases dr <;> fin_cases dc <;> norm_num [witC2dKer]
    · norm_num
  exact_mod_cast (abs_coeffs_int_le_of_approx (m := 3) (by decide) (Δ := 10 ^ 10) (M := 2) (E := 4)
    (by norm_num) (mask dr dc) _ hM (hma dr dc ⟨dr.isLt, dc.isLt⟩) l).trans
    (by norm_num : (10 ^ 10 : ℝ) * 2 + 4 ≤ ((20000000004 : ℕ) : ℝ))

-- W1a: Non-degenerate `m = 3, d = 8, H = W = kH = kW = 2`, `q = 2 ^ 80, q' = 2 ^ 70`,
-- `b = 1, ℓ = 80`, fair `±1` Rademacher laws (`σ = 1, B = 5`): `< 1` sub-Gaussian tail for BOTH
-- unrescaled and rescaled CKKS 2D convolution games.
private example :
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let coinLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witC2dCoin (ω r)
    let mask := fun dr dc =>
      encode (m := 3) (by decide) (10 ^ 10) (conv2DMaskSlots hHW (fun _ => witC2dKer) dr dc 0)
    let v_plain := encode (m := 3) (by decide) (10 ^ 10) (pack2D hHW (fun _ => witC2dImg) 0)
    (ckksConv2DDecodeErrorGame (q := 2 ^ 80) hHW 1 80 (10 ^ 10) (10 ^ 10)
      (PMF.uniformOfFintype _) coinLaw (fun _ => coinLaw) mask v_plain witC2dKer witC2dImg
      (1 / 100)).succProbability < 1 ∧
    (ckksRescaleConv2DDecodeErrorGame (q := 2 ^ 80) hHW (2 ^ 70) 1 80 (10 ^ 10) (10 ^ 10)
      coinLaw coinLaw (fun _ => coinLaw) mask v_plain witC2dKer witC2dImg
      (1 / 100)).succProbability < 1 := by
  intro hHW coinLaw mask v_plain
  obtain ⟨hma, hmb⟩ := witC2d_mask_props hHW
  obtain ⟨hd1, he1, hd2, he2⟩ := witC2d_err_bounds
  have himg : ∀ r c, ‖witC2dImg r c‖ ≤ (4 : ℝ) := fun r c => by
    fin_cases r <;> fin_cases c <;> norm_num [witC2dImg]
  have hvp j : ‖embedInt (pow_ne_zero 3 two_ne_zero) v_plain j -
      ((10 ^ 10 : ℝ) : ℂ) * pack2D hHW (fun _ => witC2dImg) 0 j‖ ≤ (4 : ℝ) :=
    (norm_embedInt_encode_sub_le (m := 3) (by decide) (10 ^ 10) _ j).trans (by norm_num)
  have hsg1 : (if slotConv2DActiveCount 2 2 2 2 = 0 then (0 : ℝ≥0) else
        Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))) +
      ((slotConv2DActiveCount 2 2 2 2 - 1 : ℕ) : ℝ≥0) * ((80 : ℝ≥0) *
        Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
          (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))) < 1 :=
    lt_of_le_of_lt (by
      simp only [slotConv2DActiveCount, show min 2 2 * min 2 2 = 4 by decide,
        show (4 : ℕ) ≠ 0 by decide, ↓reduceIte]
      exact add_le_add le_self_add le_rfl) witC2d_sg_lt_one
  have hE44 : (4 : ℝ) + ((2 ^ 3 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) = 44 := by norm_num
  refine ⟨lt_of_le_of_lt (succProbability_ckksConv2DDecodeErrorGame_le_of_subgaussian
      (q := 2 ^ 80) (b := 1) (ℓ := 80) (B_in := 5) (B_ksk := 5) (B_mask := 20000000004)
      hHW (fun _ => by norm_num) _ _ witC2dCoin 1
      (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      _ witC2dCoin 1 (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      mask hmb v_plain witC2dKer witC2dImg (fun _ => by norm_num) (fun _ => by norm_num)
      hma (fun _ => hvp) (fun _ => himg)
      (fun _ => by simpa only [witC2d_ker_sum, hE44] using hd1)
      (fun _ => by simpa only [hE44] using he1)) hsg1,
    lt_of_le_of_lt (succProbability_ckksRescaleConv2DDecodeErrorGame_le_of_subgaussian
      (q := 2 ^ 80) (q' := 2 ^ 70) (b := 1) (ℓ := 80) (B_s := 5) (B_in := 5) (B_ksk := 5)
      (B_mask := 20000000004) hHW (fun _ => by norm_num) _ witC2dCoin 1
      (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      _ witC2dCoin 1 (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      _ witC2dCoin 1 (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      mask hmb v_plain witC2dKer witC2dImg (fun _ => by norm_num) (fun _ => by norm_num)
      hma (fun _ => hvp) (fun _ => himg)
      (fun _ => by simpa only [witC2d_ker_sum, hE44] using hd2)
      (fun _ => by simpa only [hE44] using he2)) witC2d_sg_lt_one⟩

-- W1b: Exact `= 1` shift failure for BOTH unrescaled and rescaled CKKS 2D convolution games under
-- `e_shift := encode (10 ^ 10) (pack2D [[1, 0], [0, 0]])`, shifting slot `(0, 0)` from `6` to `7`.
private example :
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let coinLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun r => witC2dCoin (ω r)
    let mask := fun dr dc =>
      encode (m := 3) (by decide) (10 ^ 10) (conv2DMaskSlots hHW (fun _ => witC2dKer) dr dc 0)
    let v_plain := encode (m := 3) (by decide) (10 ^ 10) (pack2D hHW (fun _ => witC2dImg) 0)
    let e_shift := encode (m := 3) (by decide) (10 ^ 10) (pack2D hHW (fun _ => witC2dImgShift) 0)
    (ckksConv2DDecodeErrorGame (q := 2 ^ 80) hHW 1 80 (10 ^ 10) (10 ^ 10)
      (PMF.uniformOfFintype _) (coinLaw.map (· + e_shift)) (fun _ => coinLaw) mask v_plain
      witC2dKer witC2dImg (1 / 100)).succProbability = 1 ∧
    (ckksRescaleConv2DDecodeErrorGame (q := 2 ^ 80) hHW (2 ^ 70) 1 80 (10 ^ 10) (10 ^ 10)
      coinLaw (coinLaw.map (· + e_shift)) (fun _ => coinLaw) mask v_plain
      witC2dKer witC2dImg (1 / 100)).succProbability = 1 := by
  intro hHW coinLaw mask v_plain e_shift
  obtain ⟨hma, hmb⟩ := witC2d_mask_props hHW
  obtain ⟨hd1, he1, hd2, he2⟩ := witC2d_err_bounds
  have himg' : ∀ r c, ‖witC2dImg' r c‖ ≤ (4 : ℝ) := fun r c => by
    fin_cases r <;> fin_cases c <;> norm_num [witC2dImg']
  have hvp' j : ‖embedInt (pow_ne_zero 3 two_ne_zero) (v_plain + e_shift) j -
      ((10 ^ 10 : ℝ) : ℂ) * pack2D hHW (fun _ => witC2dImg') 0 j‖ ≤ (8 : ℝ) := by
    have hsplit : pack2D hHW (fun _ => witC2dImg') 0 j =
        pack2D hHW (fun _ => witC2dImg) 0 j + pack2D hHW (fun _ => witC2dImgShift) 0 j := by
      have hj : j = Fin.cast hHW (finProdFinEquiv (finProdFinEquiv.symm (finCongr hHW.symm j))) :=
        Fin.ext (Nat.mod_add_div j.val 2).symm
      rw [hj, pack2D_apply, pack2D_apply, pack2D_apply]
      generalize (finProdFinEquiv.symm (finCongr hHW.symm j)).1 = r
      generalize (finProdFinEquiv.symm (finCongr hHW.symm j)).2 = c
      fin_cases r <;> fin_cases c <;> norm_num [witC2dImg, witC2dImgShift, witC2dImg']
    have h1 := (norm_embedInt_encode_sub_le (m := 3) (by decide) (10 ^ 10)
      (pack2D hHW (fun _ => witC2dImg) 0) j).trans (by norm_num : _ ≤ (4 : ℝ))
    have h2 := (norm_embedInt_encode_sub_le (m := 3) (by decide) (10 ^ 10)
      (pack2D hHW (fun _ => witC2dImgShift) 0) j).trans (by norm_num : _ ≤ (4 : ℝ))
    rw [map_add, Pi.add_apply, hsplit, mul_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by norm_num))
  have hsep : ‖pack2D hHW (conv2DZeroPad (fun _ => witC2dKer) (fun _ => witC2dImg')) 0
        (Fin.cast hHW (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))) -
      pack2D hHW (conv2DZeroPad (fun _ => witC2dKer) (fun _ => witC2dImg)) 0
        (Fin.cast hHW (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))))‖ = 1 := by
    rw [pack2D_apply, pack2D_apply]
    norm_num [conv2DZeroPad, Fin.sum_univ_two, witC2dKer, witC2dImg, witC2dImg']
  have hmono : ckksConv2DApproxErrBound (2 ^ 3) 1 80 1 20000000004 2 2 witC2dKer
      (10 ^ 10) (10 ^ 10) 4 4 16 ≤
      ckksConv2DApproxErrBound (2 ^ 3) 1 80 5 20000000004 2 2 witC2dKer
        (10 ^ 10) (10 ^ 10) 4 4 44 := by
    unfold ckksConv2DApproxErrBound
    rw [witC2d_ker_sum]
    norm_num [slotConv2DActiveCount, slotConv2DNoise]
  have hBrs_mono : ((2 ^ 3 : ℕ) : ℝ) * ((1 + ((2 ^ 3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / 2) ≤
      ((2 ^ 3 : ℕ) : ℝ) * ((1 + ((2 ^ 3 : ℕ) : ℝ) * ((5 : ℕ) : ℝ)) / 2) := by norm_num
  have hE16 : (8 : ℝ) + ((2 ^ 3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = 16 := by norm_num
  have hdiv1 := div_le_div_of_nonneg_right hmono (by norm_num : (0 : ℝ) ≤ 10 ^ 10 * 10 ^ 10)
  have hdiv2 := div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hmono
    (by norm_num : (0 : ℝ) ≤ ((2 ^ 70 : ℕ) : ℝ) / ((2 ^ 80 : ℕ) : ℝ))) hBrs_mono) (by norm_num :
      (0 : ℝ) ≤ ((2 ^ 70 : ℕ) : ℝ) / ((2 ^ 80 : ℕ) : ℝ) * (10 ^ 10 * 10 ^ 10))
  refine ⟨succProbability_ckksConv2DDecodeErrorGame_shift_eq_one (q := 2 ^ 80) (b := 1) (ℓ := 80)
      (B_in := 1) (B_ksk := 1) (B_mask := 20000000004) hHW (by decide) (fun _ => by norm_num) _
      coinLaw _ mask hmb v_plain e_shift witC2dKer witC2dImg witC2dImg'
      (Fin.cast hHW (finProdFinEquiv (0, 0))) (by norm_num) (by norm_num) hma hvp' himg'
      (by simpa only [witC2d_ker_sum, hE16] using (add_le_add_right hmono _).trans_lt hd1)
      (by simpa only [hsep, hE16] using by linarith)
      witC2d_coin_tail_zero (fun _ _ => witC2d_coin_tail_zero),
    succProbability_ckksRescaleConv2DDecodeErrorGame_shift_eq_one (q := 2 ^ 80) (q' := 2 ^ 70)
      (b := 1) (ℓ := 80) (B_s := 1) (B_in := 1) (B_ksk := 1) (B_mask := 20000000004) hHW
      (by decide) (fun _ => by norm_num) coinLaw coinLaw _ mask hmb v_plain e_shift witC2dKer
      witC2dImg witC2dImg' (Fin.cast hHW (finProdFinEquiv (0, 0))) (by norm_num) (by norm_num)
      hma hvp' himg'
      (by simpa only [witC2d_ker_sum, hE16] using (add_le_add_right (add_le_add
        (mul_le_mul_of_nonneg_left hmono (by positivity)) hBrs_mono) _).trans_lt hd2)
      (by simpa only [hsep, hE16] using by linarith)
      witC2d_coin_tail_zero witC2d_coin_tail_zero (fun _ _ => witC2d_coin_tail_zero)⟩

-- W2: Boundary witnesses — `1 × 1` rotation-free (`b = ℓ = 0`, universal `rotErrLaw`) and
-- `kH = 0` empty kernel (`q = 1`, exact `= 0` failure for arbitrary laws and even `ε < 0`).
private example :
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    (∀ (sLaw : PMF (Negacyclic (ZMod 4099) (2 ^ 3))) (inLaw : PMF (Negacyclic ℤ (2 ^ 3)))
      (rotLaw1 : Conv2DActiveKey 2 2 1 1 → PMF (Negacyclic ℤ (2 ^ 3))) (δ_in : ℝ≥0),
      inLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (0 : ℤ)} ≤ δ_in →
      (ckksConv2DDecodeErrorGame (q := 4099) hHW 0 0 1 1 sLaw inLaw rotLaw1
        (fun _ _ => (2 : ℤ) • 1) ((3 : ℤ) • 1) (fun _ _ => 2) (fun _ _ => 3) 0).succProbability ≤
        δ_in) ∧
    (∀ (sLaw : PMF (Negacyclic (ZMod 1) (2 ^ 3))) (sIntLaw inLaw : PMF (Negacyclic ℤ (2 ^ 3)))
      (rotLaw0 : Conv2DActiveKey 2 2 0 2 → PMF (Negacyclic ℤ (2 ^ 3)))
      (mask0 : Fin 0 → Fin 2 → Negacyclic ℤ (2 ^ 3)) (v0 : Negacyclic ℤ (2 ^ 3))
      (ker0 : Fin 0 → Fin 2 → ℂ) (img : Fin 2 → Fin 2 → ℂ) (ε : ℝ),
      (ckksConv2DDecodeErrorGame (q := 1) hHW 0 0 0 0 sLaw inLaw rotLaw0 mask0 v0 ker0 img
        ε).succProbability = 0 ∧
      (ckksRescaleConv2DDecodeErrorGame (q := 1) hHW 0 0 0 0 0 sIntLaw inLaw rotLaw0 mask0 v0
        ker0 img ε).succProbability = 0) := by
  intro hHW
  refine ⟨fun sLaw inLaw rotLaw1 δ_in hin => ?_,
    fun sLaw sIntLaw inLaw rotLaw0 mask0 v0 ker0 img ε => by
      simp [ckksConv2DDecodeErrorGame, ckksRescaleConv2DDecodeErrorGame, slotConv2DActiveCount,
        Game.succProbability_pure_false]⟩
  simpa only [slotConv2DActiveCount, mul_zero, Finset.sum_const_zero, add_zero,
    show min 1 2 * min 1 2 = 1 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] using
    succProbability_ckksConv2DDecodeErrorGame_le (q := 4099) (b := 0) (ℓ := 0) (B_in := 0)
      (B_ksk := 0) (B_mask := 0) hHW (fun h => by simp [slotConv2DActiveCount] at h) sLaw inLaw
      rotLaw1 (fun _ _ => (2 : ℤ) • 1) (fun _ _ _ hnz => by omega) ((3 : ℤ) • 1)
      (fun _ _ => 2) (fun _ _ => 3) (Δ_m := 1) (Δ_x := 1) (B_x := 3) (E_p := 0) (E_m := 0)
      (fun _ => by norm_num) (fun _ => by norm_num)
      (fun dr dc _ j => by
        have hj : j = Fin.cast hHW (finProdFinEquiv (finProdFinEquiv.symm (finCongr hHW.symm j))) :=
          Fin.ext (Nat.mod_add_div j.val 2).symm
        rw [hj, conv2DMaskSlots_apply]
        let rc := (finProdFinEquiv (m := 2) (n := 2)).symm j
        have hm2 : embedInt (pow_ne_zero 3 two_ne_zero) (2 : Negacyclic ℤ (2 ^ 3)) j = 2 := by
          rw [show (2 : Negacyclic ℤ (2 ^ 3)) = ((2 : ℕ) : Negacyclic ℤ (2 ^ 3)) by norm_num,
            map_natCast]
          rfl
        simp [rc, hm2, Nat.lt_succ_iff.mp rc.1.isLt, Nat.lt_succ_iff.mp rc.2.isLt])
      (fun _ j => by
        have hm3 : embedInt (pow_ne_zero 3 two_ne_zero) (3 : Negacyclic ℤ (2 ^ 3)) j = 3 := by
          rw [show (3 : Negacyclic ℤ (2 ^ 3)) = ((3 : ℕ) : Negacyclic ℤ (2 ^ 3)) by norm_num,
            map_natCast]
          rfl
        simp [pack2D, hm3])
      (fun _ _ _ => by norm_num)
      (fun _ => by norm_num [ckksConv2DApproxErrBound, slotConv2DActiveCount, slotConv2DNoise])
      (fun _ => by norm_num [ckksConv2DApproxErrBound, slotConv2DActiveCount, slotConv2DNoise])
      δ_in (fun _ => 0) (fun _ => hin) (fun h => absurd rfl h)

end Cslib.Crypto.RLWE.CKKS
