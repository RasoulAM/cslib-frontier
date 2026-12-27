/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.HalfTorusLUT
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Depth Quantized Neural Network Inference for TFHE

Formalizes deterministic algebraic correctness and worst-case `ℓ_∞` noise bounds for arbitrary-depth
heterogeneous-width quantized multi-layer perceptron (`MLP`) inference over TFHE `LWECiphertext`
vectors via programmable bootstrapping (`TFHE.pbs`) (background:
[ChillottiGamaGeorgievaIzabachene2016], [ChillottiLigierOrfilaTap2021],
[BergeratBoudiBourgerieChillottiLigierOrfilaTap2023]):

1. **Plaintext quantized MLP (`QuantLayer`, `QuantMLP`, `quantLinearNeuron`, `quantMLPEval`):**
   represents an `L`-layer heterogeneous-width network of integer affine layers followed by
   arbitrary quantized integer activations `act : ℤ → ℤ` (covering ReLU, clipped ReLU, threshold,
   and sign activations).
2. **Homomorphic linear layer (`tfheLinearNeuron`, `tfheLinearLayer`,
   `tfheLinearLayer_phase_and_noise_le`):** computes `bias i * Δ + ∑ j, W i j * ct j` directly via
   signed scalar multiplication and `materializeLWECt`, with exact additive `ℓ₁`-weighted noise
   bound `(∑ j, (W i j).natAbs) * B_in` and zero bootstrapping.
3. **Bias-shifted negacyclic activation LUT (`quantActLUT`, `isNegacyclicLUT_quantActLUT`,
   `quantActLUT_eq`, `tfheQuantLayer`, `tfheQuantLayer_phase_and_noise_le`):** shifts signed
   pre-activations `z ∈ [-negPad, posPad]` by `+negPad` into `[0, negPad + posPad + 1)` inside the
   positive half-torus `[0, d)` of `ZMod (2 * d)`, applying one `TFHE.pbs` per output neuron so
   every neuron's noise resets to `pbsNoiseBound` independent of input noise and layer fan-in.
4. **Arbitrary-depth quantized MLP (`tfheMLP`, `tfheMLP_phase_and_noise_le`,
   `tfheMLP_decode_correct`):** evaluates any `QuantMLP m_in m_out` under a single fixed modulus `q`
   with depth-independent output noise `if net.depth = 0 then B_in else pbsNoiseBound ...` and
   exact `ZMod.modulusSwitch` recovery of `quantMLPEval`.

## Scope

* All definitions are computable (`0` `noncomputable` definitions) and all theorems are
  deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds over
  `LWECiphertext n q`. No probabilistic noise distribution, training algorithm, security reduction,
  or asymptotic runtime claim is proved.
* Signed pre-activations `z ∈ [-negPad, posPad]` are bias-shifted into `total = negPad + posPad + 1`
  half-open buckets on `[0, d)` via `TFHE.halfTorusBucketLUT`
  (`CslibFrontier/Crypto/Computational/RLWE/TFHE/HalfTorusLUT.lean`) with message space
  `P_tot = 2 * total`, scale `Δ = q / P_tot`, and half-bucket centering, without requiring
  `total ∣ d` or `Odd q`. `quantActLUT` guards `d = 0` and out-of-range buckets to `0`; arbitrary
  asymmetric and signed intermediate activations (including clipped ReLU, threshold, and sign) are
  exact whenever every pre-activation stays in `[-negPad, posPad]`.
* `tfheLinearLayer` and `tfheQuantLayer` buffer outputs in `Vector` via `Vector.ofFn` and
  `materializeLWECt` (and `tfheLinearNeuron` materializes every fold step) to avoid stacked
  closures across width and depth.
* `tfheMLP_phase_and_noise_le` guards all key, modulus, and margin hypotheses on
  `net.depth ≠ 0 →`; `tfheMLP_decode_correct` derives `0 < q` from `hdec` and requires the output
  at neuron `i` to lie in `[0, P_tot)`.
* Witness `W1a` checks a 2-layer heterogeneous quantized XOR network (`2 → 2 → 1`, weights in
  `{-1, 1}`, clipped ReLU hidden layer, threshold output) on `(1, 0) → 1` and `(1, 1) → 0`, and
  witness `W1b` checks a 21-layer alternating clipped-ReLU network (`2 → 2`, negative and positive
  weights) mapping `(0, 1) → 1`, both under the same even `q = 2 ^ 20` (`d = 32`, `5 ∤ 32`,
  `q % 10 = 6 ≠ 0`, `n = 2`, `s_in = ![true, true]`, `S = negacyclicX`, nonzero masks `1`,
  nonzero errors `1`). Witness `W2` is closed and checks `net.depth = 0` at
  `q = 0, b_g = ℓ_br = b_ks = ℓ_ks = 0` and a zero-input bias-only neuron (`m_in = 0`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.QuantLayer`: integer affine layer with activation `act : ℤ → ℤ`.
* `Cslib.Crypto.RLWE.TFHE.QuantMLP`: heterogeneous-width `L`-layer quantized MLP syntax tree.
* `Cslib.Crypto.RLWE.TFHE.QuantMLP.depth`: number of quantized layers in a `QuantMLP`.
* `Cslib.Crypto.RLWE.TFHE.quantLinearNeuron`, `Cslib.Crypto.RLWE.TFHE.quantMLPEval`: plaintext
  neuron and full-network evaluation.
* `Cslib.Crypto.RLWE.TFHE.ValidQuantLayer`, `Cslib.Crypto.RLWE.TFHE.ValidQuantMLP`: row `ℓ₁` weight
  and pre-activation range validity predicates for a layer and full network.
* `Cslib.Crypto.RLWE.TFHE.tfheLinearNeuron`, `Cslib.Crypto.RLWE.TFHE.tfheLinearLayer`:
  materialized homomorphic quantized affine neuron and layer.
* `Cslib.Crypto.RLWE.TFHE.quantActLUT`: bias-shifted negacyclic half-torus activation lookup table.
* `Cslib.Crypto.RLWE.TFHE.tfheQuantLayer`, `Cslib.Crypto.RLWE.TFHE.tfheMLP`: materialized
  bootstrapped quantized layer and arbitrary-depth MLP evaluator.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheLinearLayer_phase_and_noise_le`: exact phase identity and additive
  `ℓ₁`-weighted noise bound for `tfheLinearLayer`.
* `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_quantActLUT`: `quantActLUT` satisfies
  `IsNegacyclicLUT d q` for all `d`, `q`, `negPad`, `posPad`, and `act`.
* `Cslib.Crypto.RLWE.TFHE.quantActLUT_eq`: half-bucket decoding lemma evaluating `quantActLUT`
  strictly within `d / (2 * (negPad + posPad + 1))` of the shifted midpoint.
* `Cslib.Crypto.RLWE.TFHE.tfheQuantLayer_phase_and_noise_le`: single-layer PBS phase identity
  resetting every output neuron's noise to `pbsNoiseBound`.
* `Cslib.Crypto.RLWE.TFHE.tfheMLP_phase_and_noise_le`: depth-independent
  `if net.depth = 0 then B_in else pbsNoiseBound ...` phase and noise bound for `tfheMLP`.
* `Cslib.Crypto.RLWE.TFHE.tfheMLP_decode_correct`: `ZMod.modulusSwitch` recovery of every output
  neuron of `quantMLPEval` for arbitrary depth under a single fixed modulus `q`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap, *Improved Programmable Bootstrapping with
  Larger Precision and Efficient Arithmetic Circuits for TFHE*][ChillottiLigierOrfilaTap2021],
  ASIACRYPT 2021, LNCS 13092, pp. 670–699.
* [L. Bergerat, A. Boudi, Q. Bourgerie, I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap,
  *Parameter Optimization & Larger Precision for (T)FHE*
  ][BergeratBoudiBourgerieChillottiLigierOrfilaTap2023], Journal of Cryptology 36, Article 28, 2023.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### 1. Plaintext Quantized MLP Representation -/

/-- A single quantized neural network layer mapping `m_in` integer inputs to `m_out` integer
outputs via `x ↦ act (bias i + ∑ j, weight i j * x j)`. -/
@[ext] structure QuantLayer (m_in m_out : ℕ) where
  /-- Integer weight matrix `weight i j`. -/
  weight : Fin m_out → Fin m_in → ℤ
  /-- Integer bias vector `bias i`. -/
  bias : Fin m_out → ℤ
  /-- Quantized integer activation function applied elementwise. -/
  act : ℤ → ℤ

/-- Heterogeneous-width quantized multi-layer perceptron from width `m_in` to width `m_out`. -/
inductive QuantMLP : ℕ → ℕ → Type where
  /-- Zero-layer identity network. -/
  | nil {m : ℕ} : QuantMLP m m
  /-- Prepend a quantized layer before a tail network. -/
  | cons {m_in m_mid m_out : ℕ} (layer : QuantLayer m_in m_mid) (rest : QuantMLP m_mid m_out) :
      QuantMLP m_in m_out

/-- Number of quantized layers in a `QuantMLP`. -/
@[expose] def QuantMLP.depth : {m_in m_out : ℕ} → QuantMLP m_in m_out → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ rest => rest.depth + 1

/-- Plaintext affine pre-activation `bias + ∑ j, w j * x j`. -/
@[expose] def quantLinearNeuron {m_in : ℕ} (w : Fin m_in → ℤ) (bias : ℤ)
    (x : Fin m_in → ℤ) : ℤ :=
  bias + ∑ j : Fin m_in, w j * x j

/-- Plaintext evaluation of a heterogeneous-width `QuantMLP`. -/
@[expose] def quantMLPEval : {m_in m_out : ℕ} → QuantMLP m_in m_out → (Fin m_in → ℤ) →
    (Fin m_out → ℤ)
  | _, _, .nil, x => x
  | _, _, .cons layer rest, x =>
      quantMLPEval rest fun i => layer.act (quantLinearNeuron (layer.weight i) (layer.bias i) x)

/-- Range and `ℓ₁` weight validity for a single quantized layer over inputs `x` with pre-activations
in `[-negPad, posPad]` and row `ℓ₁` weight sums at most `W_bd`. -/
@[expose] def ValidQuantLayer {m_in m_out : ℕ} (negPad posPad W_bd : ℕ)
    (layer : QuantLayer m_in m_out) (x : Fin m_in → ℤ) : Prop :=
  (∀ i : Fin m_out, ∑ j : Fin m_in, (layer.weight i j).natAbs ≤ W_bd) ∧
  (∀ i : Fin m_out,
    let z := quantLinearNeuron (layer.weight i) (layer.bias i) x
    (-(negPad : ℤ) ≤ z) ∧ z ≤ (posPad : ℤ))

/-- Layer-by-layer validity of a `QuantMLP` on plaintext input `x`. -/
@[expose] def ValidQuantMLP (negPad posPad W_bd : ℕ) :
    {m_in m_out : ℕ} → QuantMLP m_in m_out → (Fin m_in → ℤ) → Prop
  | _, _, .nil, _ => True
  | _, _, .cons layer rest, x =>
      ValidQuantLayer negPad posPad W_bd layer x ∧
        ValidQuantMLP negPad posPad W_bd rest
          fun i => layer.act (quantLinearNeuron (layer.weight i) (layer.bias i) x)

/-! ### 2. Homomorphic Quantized Linear Layer -/

/-- Homomorphic quantized affine neuron computing `bias * ⌊q / P_tot⌋ + ∑ j, w j * cts[j]` via
signed integer scalar multiplication, materializing every intermediate ciphertext. -/
@[expose] def tfheLinearNeuron {m_in n q : ℕ} (P_tot : ℕ) (w : Fin m_in → ℤ) (bias : ℤ)
    (cts : Vector (LWECiphertext n q) m_in) : LWECiphertext n q :=
  let init : LWECiphertext n q := ⟨0, ((bias * (q / P_tot : ℕ) : ℤ) : ZMod q)⟩
  materializeLWECt <| Fin.foldl m_in
    (fun acc j =>
      let cj := cts[j.val]
      let wj : ZMod q := (w j : ZMod q)
      materializeLWECt ⟨fun k => acc.mask k + wj * cj.mask k, acc.body + wj * cj.body⟩)
    init

/-- Homomorphic quantized affine layer returning a `Vector` of materialized `LWECiphertext`s. -/
@[expose] def tfheLinearLayer {m_in m_out n q : ℕ} (P_tot : ℕ) (layer : QuantLayer m_in m_out)
    (cts : Vector (LWECiphertext n q) m_in) : Vector (LWECiphertext n q) m_out :=
  Vector.ofFn fun i => tfheLinearNeuron P_tot (layer.weight i) (layer.bias i) cts

private theorem phase_tfheLinearNeuron_foldl {m_in n q : ℕ} (P_tot : ℕ)
    (s : Fin n → ZMod q) (w : Fin m_in → ℤ) (bias : ℤ)
    (cts : Vector (LWECiphertext n q) m_in) (x : Fin m_in → ℤ) (e : Fin m_in → ℤ)
    (hcts : ∀ j : Fin m_in,
      cts[j.val].phase s = ((x j * (q / P_tot : ℕ) + e j : ℤ) : ZMod q))
    (r : ℕ) (hr : r ≤ m_in) :
    (Fin.foldl r
        (fun acc (j : Fin r) =>
          let cj := cts[j.val]'(j.isLt.trans_le hr)
          let wj : ZMod q := (w ⟨j.val, j.isLt.trans_le hr⟩ : ZMod q)
          materializeLWECt ⟨fun k => acc.mask k + wj * cj.mask k, acc.body + wj * cj.body⟩)
        (⟨0, ((bias * (q / P_tot : ℕ) : ℤ) : ZMod q)⟩ : LWECiphertext n q)).phase s =
      (((bias + ∑ j : Fin r, w ⟨j.val, j.isLt.trans_le hr⟩ * x ⟨j.val, j.isLt.trans_le hr⟩) *
            (q / P_tot : ℕ) +
          ∑ j : Fin r, w ⟨j.val, j.isLt.trans_le hr⟩ * e ⟨j.val, j.isLt.trans_le hr⟩ : ℤ) :
        ZMod q) := by
  induction r with
  | zero => simp [LWECiphertext.phase]
  | succ r ih =>
    let j0 : Fin m_in := ⟨r, hr⟩
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, materializeLWECt_eq, LWECiphertext.phase,
      dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hprev := ih (Nat.le_of_succ_le hr)
    have hcur := hcts j0
    simp only [LWECiphertext.phase, dotProduct, materializeLWECt_eq] at hprev hcur
    rw [eq_add_of_sub_eq hprev, eq_add_of_sub_eq hcur]
    simp only [j0, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

/-- **Phase identity and additive `ℓ₁`-weighted noise bound for `tfheLinearLayer`**: each output
neuron encrypts `quantLinearNeuron (layer.weight i) (layer.bias i) x` at scale `⌊q / P_tot⌋` with
noise bounded by `(∑ j, (layer.weight i j).natAbs) * B_in`. -/
theorem tfheLinearLayer_phase_and_noise_le {m_in m_out n q : ℕ} (P_tot B_in : ℕ)
    (s : Fin n → ZMod q) (layer : QuantLayer m_in m_out)
    (cts : Vector (LWECiphertext n q) m_in) (x e : Fin m_in → ℤ)
    (hcts : ∀ j : Fin m_in,
      cts[j.val].phase s = ((x j * (q / P_tot : ℕ) + e j : ℤ) : ZMod q))
    (he : ∀ j : Fin m_in, |e j| ≤ B_in) (i : Fin m_out) :
    ∃ e_i : ℤ,
      (tfheLinearLayer P_tot layer cts)[i.val].phase s =
        ((quantLinearNeuron (layer.weight i) (layer.bias i) x * (q / P_tot : ℕ) + e_i : ℤ) :
          ZMod q) ∧
      |e_i| ≤ ((∑ j : Fin m_in, (layer.weight i j).natAbs) * B_in : ℕ) := by
  refine ⟨∑ j : Fin m_in, layer.weight i j * e j, ?_, ?_⟩
  · simpa only [tfheLinearLayer, Vector.getElem_ofFn, tfheLinearNeuron, materializeLWECt_eq,
      quantLinearNeuron] using
      phase_tfheLinearNeuron_foldl P_tot s (layer.weight i) (layer.bias i) cts x e hcts m_in le_rfl
  · calc |∑ j : Fin m_in, layer.weight i j * e j|
        ≤ ∑ j : Fin m_in, |layer.weight i j * e j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m_in, ((layer.weight i j).natAbs : ℤ) * (B_in : ℤ) :=
          Finset.sum_le_sum fun j _ => by
            rw [abs_mul, Int.natCast_natAbs]
            exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)
      _ = (((∑ j : Fin m_in, (layer.weight i j).natAbs) * B_in : ℕ) : ℤ) := by
          rw [← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-! ### 3. Bias-Shifted Negacyclic Activation LUT and Bootstrapped Layer -/

/-- Bias-shifted negacyclic half-torus LUT on `ZMod (2 * d)` for any quantized activation
`act : ℤ → ℤ` over signed pre-activations `z ∈ [-negPad, posPad]`: partitions `[0, d)` into
`total = negPad + posPad + 1` buckets mapping bucket `idx` to `act (idx - negPad) * ⌊q / (2 *
total)⌋`, and negates on `[d, 2 * d)` (returning `0` when `d = 0` or `idx ≥ total`). -/
@[expose] def quantActLUT (d q negPad posPad : ℕ) (act : ℤ → ℤ) (x : ZMod (2 * d)) : ZMod q :=
  let total := negPad + posPad + 1
  halfTorusBucketLUT d q total
    (fun idx => ((act ((idx : ℤ) - (negPad : ℤ)) * (q / (2 * total) : ℕ) : ℤ) : ZMod q)) x

/-- `quantActLUT` satisfies `IsNegacyclicLUT d q` for all `d`, `q`, `negPad`, `posPad`, and `act`
(including `d = 0`). -/
theorem isNegacyclicLUT_quantActLUT (d q negPad posPad : ℕ) (act : ℤ → ℤ) :
    IsNegacyclicLUT d q (quantActLUT d q negPad posPad act) := by
  unfold quantActLUT
  exact isNegacyclicLUT_halfTorusBucketLUT d q (negPad + posPad + 1) _

/-- Half-bucket decoding lemma: any integer `μ_ms` strictly within `d / (2 * total)` of the
midpoint of shifted bucket `z + negPad` evaluates `quantActLUT` to
`act z * ⌊q / (2 * total)⌋` (without requiring `total ∣ d` or `Odd q`). -/
theorem quantActLUT_eq (d q negPad posPad : ℕ) (act : ℤ → ℤ) (z μ_ms : ℤ)
    (hlo_z : -(negPad : ℤ) ≤ z) (hhi_z : z ≤ (posPad : ℤ))
    (hwin : |(μ_ms : ℚ) - (((z + (negPad : ℤ) : ℤ) : ℚ) * (d : ℚ) /
          ((negPad + posPad + 1 : ℕ) : ℚ)) -
        (d : ℚ) / (2 * ((negPad + posPad + 1 : ℕ) : ℚ))| <
      (d : ℚ) / (2 * ((negPad + posPad + 1 : ℕ) : ℚ))) :
    quantActLUT d q negPad posPad act (μ_ms : ZMod (2 * d)) =
      ((act z * (q / (2 * (negPad + posPad + 1)) : ℕ) : ℤ) : ZMod q) := by
  set idx : ℕ := (z + (negPad : ℤ)).toNat
  have hidx_z : (idx : ℤ) = z + (negPad : ℤ) := Int.toNat_of_nonneg (by omega)
  have hidx_lt : idx < negPad + posPad + 1 := by omega
  have hidx_q : ((z + (negPad : ℤ) : ℤ) : ℚ) = (idx : ℚ) := by exact_mod_cast hidx_z.symm
  rw [hidx_q] at hwin
  unfold quantActLUT
  rw [halfTorusBucketLUT_eq d q (negPad + posPad + 1) _ idx μ_ms hidx_lt hwin]
  simp only [hidx_z, add_sub_cancel_right]

/-- Homomorphic quantized layer: computes the affine pre-activation `tfheLinearLayer`, shifts each
neuron by `negPad + 1/2` buckets into `[0, d)`, applies one `TFHE.pbs` with `quantActLUT`, and
materializes every output neuron via `Vector.ofFn` and `materializeLWECt`. -/
@[expose] def tfheQuantLayer {m_in m_out d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (negPad posPad b_g b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (layer : QuantLayer m_in m_out)
    (cts : Vector (LWECiphertext n q) m_in) : Vector (LWECiphertext n q) m_out :=
  let P_tot := 2 * (negPad + posPad + 1)
  let lut := quantActLUT d q negPad posPad layer.act
  let lin := tfheLinearLayer P_tot layer cts
  let shift : ZMod q := (((negPad : ℤ) * (q / P_tot : ℕ) + (q / (2 * P_tot) : ℕ) : ℤ) : ZMod q)
  Vector.ofFn fun i =>
    let cz := lin[i.val]
    let cshift := materializeLWECt ⟨cz.mask, cz.body + shift⟩
    materializeLWECt (pbs b_g b_ks bk ksk lut cshift)

/-- **Single-layer quantized PBS phase and noise reset theorem**: for output neuron `i`,
`tfheQuantLayer` outputs an encryption of `layer.act (quantLinearNeuron ...)` with noise bounded
by `pbsNoiseBound`, independent of input noise `B_in` and fan-in `m_in` (requiring only neuron `i`'s
pre-activation bounds and row `ℓ₁` weight sum in `hmargin`). -/
theorem tfheQuantLayer_phase_and_noise_le {m_in m_out d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (negPad posPad b_g b_ks B_rgsw B_lweks B_in : ℕ) (hq_pos : 0 < q)
    (hq_g : q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (layer : QuantLayer m_in m_out) (cts : Vector (LWECiphertext n q) m_in)
    (x e : Fin m_in → ℤ) (i : Fin m_out)
    (hlo_z : -(negPad : ℤ) ≤ quantLinearNeuron (layer.weight i) (layer.bias i) x)
    (hhi_z : quantLinearNeuron (layer.weight i) (layer.bias i) x ≤ (posPad : ℤ))
    (hcts : ∀ j : Fin m_in,
      cts[j.val].phase (binarySecret q s_in) =
        ((x j * (q / (2 * (negPad + posPad + 1)) : ℕ) + e j : ℤ) : ZMod q))
    (he : ∀ j : Fin m_in, |e j| ≤ B_in)
    (hmargin : (2 * d : ℚ) / q *
        (((∑ j : Fin m_in, (layer.weight i j).natAbs) * B_in + (negPad + posPad + 1) : ℕ) : ℚ) +
        (1 + (BitString.weight s_in : ℚ)) / 2 <
      (d : ℚ) / (2 * ((negPad + posPad + 1 : ℕ) : ℚ))) :
    ∃ e_out : ℤ,
      (tfheQuantLayer negPad posPad b_g b_ks bk ksk layer cts)[i.val].phase (binarySecret q s_in) =
        ((layer.act (quantLinearNeuron (layer.weight i) (layer.bias i) x) *
            (q / (2 * (negPad + posPad + 1)) : ℕ) + e_out : ℤ) : ZMod q) ∧
      |e_out| ≤ pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks := by
  have : NeZero q := ⟨hq_pos.ne'⟩
  set total := negPad + posPad + 1
  set P_tot := 2 * total
  obtain ⟨e_i, hph_i, hbd_i⟩ :=
    tfheLinearLayer_phase_and_noise_le P_tot B_in (binarySecret q s_in) layer cts x e hcts he i
  set z := quantLinearNeuron (layer.weight i) (layer.bias i) x
  set idx : ℕ := (z + (negPad : ℤ)).toNat
  have hidx_z : (idx : ℤ) = z + (negPad : ℤ) := Int.toNat_of_nonneg (by omega)
  have hidx_lt : idx < total := by omega
  let cshift := materializeLWECt
    ⟨(tfheLinearLayer P_tot layer cts)[i.val].mask,
      (tfheLinearLayer P_tot layer cts)[i.val].body +
        (((negPad : ℤ) * (q / P_tot : ℕ) + (q / (2 * P_tot) : ℕ) : ℤ) : ZMod q)⟩
  have hsh_ph : cshift.phase (binarySecret q s_in) =
      (((idx : ℤ) * (q / P_tot : ℕ) + (q / (2 * P_tot) : ℕ) + e_i : ℤ) : ZMod q) := by
    have hadd : cshift.phase (binarySecret q s_in) =
        (tfheLinearLayer P_tot layer cts)[i.val].phase (binarySecret q s_in) +
          (((negPad : ℤ) * (q / P_tot : ℕ) + (q / (2 * P_tot) : ℕ) : ℤ) : ZMod q) := by
      simp only [cshift, materializeLWECt_eq, LWECiphertext.phase]
      ring
    rw [hadd, hph_i, ← Int.cast_add, hidx_z]
    congr 1
    ring
  obtain ⟨μ_ms, e_out, _, hms_bd, hpbs_ph, hpbs_bd⟩ := phase_pbs b_g b_ks B_rgsw B_lweks
    hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk
    (quantActLUT d q negPad posPad layer.act)
    (isNegacyclicLUT_quantActLUT d q negPad posPad layer.act) cshift _ hsh_ph
  have hdist := halfTorusBucket_dist_le (total := total) (d := d) (q := q) idx hidx_lt e_i
    ((∑ j : Fin m_in, (layer.weight i j).natAbs) * B_in) hbd_i
  have hwin : |(μ_ms : ℚ) - ((z + (negPad : ℤ) : ℤ) : ℚ) * (d : ℚ) / (total : ℚ) -
      (d : ℚ) / (2 * (total : ℚ))| < (d : ℚ) / (2 * (total : ℚ)) := by
    have hidx_q : ((z + (negPad : ℤ) : ℤ) : ℚ) = (idx : ℚ) := by exact_mod_cast hidx_z.symm
    rw [hidx_q]
    have htri := abs_sub_le (μ_ms : ℚ)
      ((2 * d : ℚ) / q * (((idx : ℤ) * (q / P_tot : ℕ) + (q / (2 * P_tot) : ℕ) + e_i : ℤ) : ℚ))
      ((idx : ℚ) * (d : ℚ) / total + (d : ℚ) / (2 * total))
    rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub] at htri
    linarith [htri, hms_bd, hdist, hmargin]
  refine ⟨e_out, ?_, hpbs_bd⟩
  have hget : (tfheQuantLayer negPad posPad b_g b_ks bk ksk layer cts)[i.val] =
      materializeLWECt (pbs b_g b_ks bk ksk (quantActLUT d q negPad posPad layer.act) cshift) := by
    dsimp only [tfheQuantLayer]
    rw [Vector.getElem_ofFn]
  rw [hget, materializeLWECt_eq, hpbs_ph,
    quantActLUT_eq d q negPad posPad layer.act z μ_ms hlo_z hhi_z hwin, ← Int.cast_add]

/-! ### 4. Arbitrary-Depth Bootstrapped Quantized MLP Inference -/

/-- Arbitrary-depth heterogeneous-width homomorphic quantized MLP evaluator: executes each
`QuantLayer` via `tfheQuantLayer` (resetting every neuron's noise to `pbsNoiseBound` after every
layer) under a single fixed modulus `q`. -/
@[expose] def tfheMLP {d q ℓ_br ℓ_ks n : ℕ} [NeZero d] (negPad posPad b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    {m_in m_out : ℕ} → QuantMLP m_in m_out → Vector (LWECiphertext n q) m_in →
      Vector (LWECiphertext n q) m_out
  | _, _, .nil, cts => cts
  | _, _, .cons layer rest, cts =>
      tfheMLP negPad posPad b_g b_ks bk ksk rest
        (tfheQuantLayer negPad posPad b_g b_ks bk ksk layer cts)

/-- **Depth-independent phase and noise theorem for `tfheMLP`**: for ANY depth `net.depth` under a
single fixed modulus `q`, every output neuron encrypts `quantMLPEval net x i` with noise bounded
by `if net.depth = 0 then B_in else pbsNoiseBound ...` (all key, modulus, and margin hypotheses
guarded on `net.depth ≠ 0 →`). -/
theorem tfheMLP_phase_and_noise_le {m_in m_out d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (negPad posPad W_bd b_g b_ks B_rgsw B_lweks B_in : ℕ)
    (net : QuantMLP m_in m_out)
    (hq_pos : net.depth ≠ 0 → 0 < q)
    (hq_g : net.depth ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : net.depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : net.depth ≠ 0 → IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : net.depth ≠ 0 → ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : net.depth ≠ 0 → ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : net.depth ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : net.depth ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (cts : Vector (LWECiphertext n q) m_in) (x e : Fin m_in → ℤ)
    (hvalid : ValidQuantMLP negPad posPad W_bd net x)
    (hcts : ∀ j : Fin m_in,
      cts[j.val].phase (binarySecret q s_in) =
        ((x j * (q / (2 * (negPad + posPad + 1)) : ℕ) + e j : ℤ) : ZMod q))
    (he : ∀ j : Fin m_in, |e j| ≤ B_in)
    (hmargin : net.depth ≠ 0 →
      (2 * d : ℚ) / q *
          ((W_bd * max B_in (pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks) +
            (negPad + posPad + 1) : ℕ) : ℚ) +
        (1 + (BitString.weight s_in : ℚ)) / 2 <
      (d : ℚ) / (2 * ((negPad + posPad + 1 : ℕ) : ℚ))) :
    ∀ i : Fin m_out, ∃ e_out : ℤ,
      (tfheMLP negPad posPad b_g b_ks bk ksk net cts)[i.val].phase (binarySecret q s_in) =
        ((quantMLPEval net x i * (q / (2 * (negPad + posPad + 1)) : ℕ) + e_out : ℤ) : ZMod q) ∧
      |e_out| ≤ if net.depth = 0 then B_in
        else pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks := by
  let B_pbs := pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
  induction net generalizing B_in with
  | nil => exact fun i => ⟨e i, hcts i, by simpa [QuantMLP.depth] using he i⟩
  | cons layer rest ih =>
    have hne : (QuantMLP.cons layer rest).depth ≠ 0 := Nat.succ_ne_zero _
    have hstep := fun i => tfheQuantLayer_phase_and_noise_le negPad posPad b_g b_ks B_rgsw B_lweks
      B_in (hq_pos hne) (hq_g hne) (hq_ks hne) S s_in bk e₀ e₁ (hbk hne) (he₀ hne) (he₁ hne)
      ksk e_ksk (hksk hne) (he_ksk hne) layer cts x e i (hvalid.1.2 i).1 (hvalid.1.2 i).2 hcts he
      (by
        have hle : (((∑ j, (layer.weight i j).natAbs) * B_in + (negPad + posPad + 1) : ℕ) : ℚ) ≤
            ((W_bd * max B_in B_pbs + (negPad + posPad + 1) : ℕ) : ℚ) := by
          exact_mod_cast Nat.add_le_add_right
            (Nat.mul_le_mul (hvalid.1.1 i) (le_max_left B_in B_pbs)) _
        have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℚ) ≤ (2 * d : ℚ) / q)
        linarith [hmargin hne])
    choose e_mid hph_mid hbd_mid using hstep
    have hmargin_rest : rest.depth ≠ 0 →
        (2 * d : ℚ) / q * ((W_bd * max B_pbs B_pbs + (negPad + posPad + 1) : ℕ) : ℚ) +
          (1 + (BitString.weight s_in : ℚ)) / 2 <
        (d : ℚ) / (2 * ((negPad + posPad + 1 : ℕ) : ℚ)) := fun _ => by
      have hle : ((W_bd * max B_pbs B_pbs + (negPad + posPad + 1) : ℕ) : ℚ) ≤
          ((W_bd * max B_in B_pbs + (negPad + posPad + 1) : ℕ) : ℚ) := by
        rw [max_self]
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left W_bd (le_max_right B_in B_pbs)) _
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℚ) ≤ (2 * d : ℚ) / q)
      linarith [hmargin hne]
    intro i
    obtain ⟨e_out, hph_out, hbd_out⟩ := ih B_pbs (fun _ => hq_pos hne) (fun _ => hq_g hne)
      (fun _ => hq_ks hne) (fun _ => hbk hne) (fun _ => he₀ hne) (fun _ => he₁ hne)
      (fun _ => hksk hne) (fun _ => he_ksk hne)
      (tfheQuantLayer negPad posPad b_g b_ks bk ksk layer cts)
      (fun k => layer.act (quantLinearNeuron (layer.weight k) (layer.bias k) x)) e_mid
      hvalid.2 hph_mid hbd_mid hmargin_rest i
    exact ⟨e_out, hph_out, by
      rw [ite_eq_right hne]
      dsimp only [B_pbs] at hbd_out
      split_ifs at hbd_out <;> exact hbd_out⟩

/-- **Arbitrary-depth quantized MLP decoding correctness**: recovers every output neuron
`quantMLPEval net x i` via `ZMod.modulusSwitch (2 * (negPad + posPad + 1))` with a noise budget
independent of network depth `net.depth` (deriving `0 < q` from `hdec`). -/
theorem tfheMLP_decode_correct {m_in m_out d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (negPad posPad W_bd b_g b_ks B_rgsw B_lweks B_in : ℕ)
    (net : QuantMLP m_in m_out)
    (hq_g : net.depth ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : net.depth ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : net.depth ≠ 0 → IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : net.depth ≠ 0 → ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : net.depth ≠ 0 → ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : net.depth ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : net.depth ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (cts : Vector (LWECiphertext n q) m_in) (x e : Fin m_in → ℤ)
    (hvalid : ValidQuantMLP negPad posPad W_bd net x)
    (hcts : ∀ j : Fin m_in,
      cts[j.val].phase (binarySecret q s_in) =
        ((x j * (q / (2 * (negPad + posPad + 1)) : ℕ) + e j : ℤ) : ZMod q))
    (he : ∀ j : Fin m_in, |e j| ≤ B_in)
    (hmargin : net.depth ≠ 0 →
      (2 * d : ℚ) / q *
          ((W_bd * max B_in (pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks) +
            (negPad + posPad + 1) : ℕ) : ℚ) +
        (1 + (BitString.weight s_in : ℚ)) / 2 <
      (d : ℚ) / (2 * ((negPad + posPad + 1 : ℕ) : ℚ)))
    (hdec :
      let P_tot := 2 * (negPad + posPad + 1)
      let B := if net.depth = 0 then B_in
        else pbsNoiseBound n d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks
      2 * P_tot * B + 2 * (P_tot - 1) * (q % P_tot) < q)
    (i : Fin m_out)
    (hout_nn : 0 ≤ quantMLPEval net x i)
    (hout_lt : quantMLPEval net x i < (2 * (negPad + posPad + 1) : ℕ)) :
    ZMod.modulusSwitch (2 * (negPad + posPad + 1))
        ((tfheMLP negPad posPad b_g b_ks bk ksk net cts)[i.val].phase (binarySecret q s_in)) =
      ((quantMLPEval net x i).toNat : ZMod (2 * (negPad + posPad + 1))) := by
  have hq_pos : 0 < q := Nat.zero_lt_of_lt hdec
  have : NeZero (2 * (negPad + posPad + 1)) := ⟨by omega⟩
  obtain ⟨e_out, hph, hbd⟩ := tfheMLP_phase_and_noise_le negPad posPad W_bd b_g b_ks B_rgsw
    B_lweks B_in net (fun _ => hq_pos) hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk
    he_ksk cts x e hvalid hcts he hmargin i
  have hval : (((quantMLPEval net x i).toNat : ZMod (2 * (negPad + posPad + 1))).val : ℤ) =
      quantMLPEval net x i := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hout_nn]
  rw [hph, show quantMLPEval net x i * (q / (2 * (negPad + posPad + 1)) : ℕ) =
      (q / (2 * (negPad + posPad + 1)) : ℕ) *
        (((quantMLPEval net x i).toNat : ZMod (2 * (negPad + posPad + 1))).val : ℤ) by
    rw [hval, mul_comm]]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hdec

/-! ### 5. Non-Vacuous Active and Boundary Witnesses -/

-- Witness W1a: even `q = 2 ^ 20` (`q % 10 = 6 ≠ 0`), `d = 32` (`5 ∤ 32`), `n = 2`,
-- `s_in = ![true, true]`, `S = negacyclicX`, nonzero masks `1`, nonzero errors `1`, 2-layer
-- heterogeneous XOR network (`2 → 2 → 1`, weights in `{-1, 1}`, clipped-ReLU hidden layer,
-- threshold output) evaluated on `(1, 0) → 1` and `(1, 1) → 0`.
private example :
    let q := 2 ^ 20
    let s_in : Fin 2 → Bool := ![true, true]
    let S : Negacyclic (ZMod q) 32 := negacyclicX
    let e1 : Fin 20 → Negacyclic ℤ 32 := fun _ => 1
    let a1 : Fin 20 → Negacyclic (ZMod q) 32 := fun _ => 1
    let bk : Fin 2 → RGSWCiphertext 32 q 20 := fun i =>
      rgswEncrypt 1 S (if s_in i then 1 else 0) a1 a1 e1 e1
    let ksk : LWEKeySwitchKey 32 2 q 20 := ⟨fun j r =>
      ⟨fun _ => 1, (fun _ => (1 : ZMod q)) ⬝ᵥ binarySecret q s_in +
        (2 ^ (r.val * 1) : ZMod q) * S.coeffs j + 1⟩⟩
    let xorNet : QuantMLP 2 1 :=
      .cons ⟨![![1, 1], ![1, 1]], ![-1, 0], fun z => min 1 (max 0 z)⟩
        (.cons ⟨![![-1, 1]], ![0], fun z => if 1 ≤ z then 1 else 0⟩ .nil)
    let encInt (x : ℤ) : LWECiphertext 2 q :=
      ⟨fun _ => 1, (fun _ => (1 : ZMod q)) ⬝ᵥ binarySecret q s_in +
        ((x * (q / 10 : ℕ) + 1 : ℤ) : ZMod q)⟩
    ZMod.modulusSwitch 10
        ((tfheMLP 2 2 1 1 bk ksk xorNet (Vector.ofFn ![encInt 1, encInt 0]))[0].phase
          (binarySecret q s_in)) = 1 ∧
      ZMod.modulusSwitch 10
        ((tfheMLP 2 2 1 1 bk ksk xorNet (Vector.ofFn ![encInt 1, encInt 1]))[0].phase
          (binarySecret q s_in)) = 0 := by
  intro q s_in S e1 a1 bk ksk xorNet encInt
  have hbk : IsBootstrappingKey 1 S s_in bk (fun _ => e1) (fun _ => e1) :=
    fun _ => isRGSW_rgswEncrypt 1 S _ a1 a1 e1 e1
  have hksk : IsLWEKeySwitchKey 1 (binarySecret q s_in) S.coeffs ksk (fun _ _ => 1) :=
    fun _ _ => by
      simp [ksk, LWECiphertext.phase]
      ring
  have hxor : ∀ a b : ℤ, (a = 1 ∧ b = 0 ∨ a = 1 ∧ b = 1) →
      ZMod.modulusSwitch 10
          ((tfheMLP 2 2 1 1 bk ksk xorNet (Vector.ofFn ![encInt a, encInt b]))[0].phase
            (binarySecret q s_in)) = ((if a = b then 0 else 1 : ℕ) : ZMod 10) := by
    intro a b hab
    have heval : quantMLPEval xorNet ![a, b] 0 = if a = b then 0 else 1 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [xorNet, quantMLPEval, quantLinearNeuron, Fin.sum_univ_two]
    have hvec : (Vector.ofFn fun j => encInt ((![a, b] : Fin 2 → ℤ) j)) =
        Vector.ofFn ![encInt a, encInt b] :=
      congrArg Vector.ofFn (funext fun j => by fin_cases j <;> rfl)
    have h := tfheMLP_decode_correct (negPad := 2) (posPad := 2) (W_bd := 2)
      1 1 1 1 1 xorNet (fun _ => by decide) (fun _ => by decide) S s_in bk (fun _ => e1)
      (fun _ => e1) (fun _ => hbk)
      (fun _ _ _ i => by simpa only [Nat.cast_one] using Negacyclic.abs_one_coeffs_le i)
      (fun _ _ _ i => by simpa only [Nat.cast_one] using Negacyclic.abs_one_coeffs_le i)
      ksk (fun _ _ => 1) (fun _ => hksk)
      (fun _ _ _ => by norm_num) (Vector.ofFn fun j => encInt ((![a, b] : Fin 2 → ℤ) j)) ![a, b]
      (fun _ => 1)
      (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [xorNet, ValidQuantMLP, ValidQuantLayer, quantLinearNeuron, Fin.sum_univ_two])
      (fun j => by simp [encInt, LWECiphertext.phase]) (fun _ => by norm_num)
      (fun _ => by norm_num [pbsNoiseBound, BitString.weight_eq_sum_toNat, q, s_in])
      (by norm_num [pbsNoiseBound, q, xorNet, QuantMLP.depth]) 0
      (by rw [heval]; split_ifs <;> norm_num) (by rw [heval]; split_ifs <;> norm_num)
    rw [hvec, heval] at h
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using h
  exact ⟨hxor 1 0 (Or.inl ⟨rfl, rfl⟩), hxor 1 1 (Or.inr ⟨rfl, rfl⟩)⟩

-- Witness W1b: 21-layer alternating clipped-ReLU network (`2 → 2`) mapping `(0, 1) → 1` (ruling
-- out the identity) under the same even `q = 2 ^ 20`, `d = 32`, `n = 2`, `s_in = ![true, true]`,
-- `S = negacyclicX`, nonzero masks `1`, and nonzero errors `1`.
private example :
    let q := 2 ^ 20
    let s_in : Fin 2 → Bool := ![true, true]
    let S : Negacyclic (ZMod q) 32 := negacyclicX
    let e1 : Fin 20 → Negacyclic ℤ 32 := fun _ => 1
    let a1 : Fin 20 → Negacyclic (ZMod q) 32 := fun _ => 1
    let bk : Fin 2 → RGSWCiphertext 32 q 20 := fun i =>
      rgswEncrypt 1 S (if s_in i then 1 else 0) a1 a1 e1 e1
    let ksk : LWEKeySwitchKey 32 2 q 20 := ⟨fun j r =>
      ⟨fun _ => 1, (fun _ => (1 : ZMod q)) ⬝ᵥ binarySecret q s_in +
        (2 ^ (r.val * 1) : ZMod q) * S.coeffs j + 1⟩⟩
    let flipLayer : QuantLayer 2 2 :=
      ⟨![![-1, 0], ![0, 1]], ![1, 0], fun z => min 1 (max 0 z)⟩
    let deepNet : ℕ → QuantMLP 2 2 := fun L =>
      Nat.rec .nil (fun _ rest => .cons flipLayer rest) L
    let encInt (x : ℤ) : LWECiphertext 2 q :=
      ⟨fun _ => 1, (fun _ => (1 : ZMod q)) ⬝ᵥ binarySecret q s_in +
        ((x * (q / 10 : ℕ) + 1 : ℤ) : ZMod q)⟩
    ZMod.modulusSwitch 10
        ((tfheMLP 2 2 1 1 bk ksk (deepNet 21) (Vector.ofFn ![encInt 0, encInt 1]))[0].phase
          (binarySecret q s_in)) = 1 := by
  intro q s_in S e1 a1 bk ksk flipLayer deepNet encInt
  have hdeep : ∀ L : ℕ, ValidQuantMLP 2 2 2 (deepNet L) ![if L % 2 = 0 then 1 else 0, 1] ∧
      quantMLPEval (deepNet L) ![if L % 2 = 0 then 1 else 0, 1] = ![1, 1] := fun L => by
    induction L with
    | zero => exact ⟨trivial, rfl⟩
    | succ L ih =>
      have hpar : L % 2 = 0 ∨ L % 2 = 1 := by omega
      have hlin : ∀ i : Fin 2,
          (-2 ≤ quantLinearNeuron (flipLayer.weight i) (flipLayer.bias i)
              ![if (L + 1) % 2 = 0 then 1 else 0, 1]) ∧
          quantLinearNeuron (flipLayer.weight i) (flipLayer.bias i)
              ![if (L + 1) % 2 = 0 then 1 else 0, 1] ≤ 2 ∧
          flipLayer.act (quantLinearNeuron (flipLayer.weight i) (flipLayer.bias i)
              ![if (L + 1) % 2 = 0 then 1 else 0, 1]) =
            ![if L % 2 = 0 then 1 else 0, 1] i := fun i => by
        fin_cases i <;> rcases hpar with hL | hL <;>
          simp [flipLayer, quantLinearNeuron, Fin.sum_univ_two, Nat.add_mod, hL]
      have hflip : (fun i : Fin 2 => flipLayer.act
          (quantLinearNeuron (flipLayer.weight i) (flipLayer.bias i)
            ![if (L + 1) % 2 = 0 then 1 else 0, 1])) = ![if L % 2 = 0 then 1 else 0, 1] :=
        funext fun i => (hlin i).2.2
      exact ⟨⟨⟨fun i => by fin_cases i <;> decide, fun i => ⟨(hlin i).1, (hlin i).2.1⟩⟩,
        hflip ▸ ih.1⟩, by simp [deepNet, quantMLPEval, hflip, ih.2]⟩
  have hd21 := hdeep 21
  rw [ite_eq_right (by decide : ¬ (21 : ℕ) % 2 = 0)] at hd21
  have hvec : (Vector.ofFn fun j => encInt ((![0, 1] : Fin 2 → ℤ) j)) =
      Vector.ofFn ![encInt 0, encInt 1] :=
    congrArg Vector.ofFn (funext fun j => by fin_cases j <;> rfl)
  have h := tfheMLP_decode_correct (negPad := 2) (posPad := 2) (W_bd := 2)
    1 1 1 1 1 (deepNet 21) (fun _ => by decide) (fun _ => by decide) S s_in bk (fun _ => e1)
    (fun _ => e1) (fun _ _ => isRGSW_rgswEncrypt 1 S _ a1 a1 e1 e1)
    (fun _ _ _ i => by simpa only [Nat.cast_one] using Negacyclic.abs_one_coeffs_le i)
    (fun _ _ _ i => by simpa only [Nat.cast_one] using Negacyclic.abs_one_coeffs_le i)
    ksk (fun _ _ => 1) (fun _ _ _ => by
      simp [ksk, LWECiphertext.phase]
      ring)
    (fun _ _ _ => by norm_num) (Vector.ofFn fun j => encInt ((![0, 1] : Fin 2 → ℤ) j)) ![0, 1]
    (fun _ => 1) hd21.1 (fun j => by simp [encInt, LWECiphertext.phase]) (fun _ => by norm_num)
    (fun _ => by norm_num [pbsNoiseBound, BitString.weight_eq_sum_toNat, q, s_in])
    (by
      simp only [pbsNoiseBound, q]
      split_ifs <;> norm_num) 0
    (by rw [hd21.2]; norm_num) (by rw [hd21.2]; norm_num)
  simpa only [hvec, hd21.2, Matrix.cons_val_zero, Int.toNat_one, Nat.cast_one, Fin.val_zero] using h

-- Witness W2: closed degenerate boundaries at `q = 0, b_g = ℓ_br = b_ks = ℓ_ks = 0` (`net.depth =
-- 0` on `tfheMLP_phase_and_noise_le`, and zero-input bias-only neuron `m_in = 0` on
-- `tfheLinearLayer_phase_and_noise_le`).
private example :
    let bk : Fin 1 → RGSWCiphertext 1 0 0 := fun _ => ⟨Fin.elim0, Fin.elim0⟩
    let ksk : LWEKeySwitchKey 1 1 0 0 := ⟨fun _ => Fin.elim0⟩
    let cts : Vector (LWECiphertext 1 0) 2 := Vector.ofFn fun _ => ⟨fun _ => 1, 1⟩
    let biasLayer : QuantLayer 0 1 := ⟨fun _ => Fin.elim0, ![5], id⟩
    (∀ i : Fin 2, ∃ e_out : ℤ,
      (tfheMLP (d := 1) 1 1 0 0 bk ksk .nil cts)[i.val].phase (binarySecret 0 ![false]) =
        ((e_out : ℤ) : ZMod 0) ∧ |e_out| ≤ 3) ∧
    (∃ e_i : ℤ,
      (tfheLinearLayer 6 biasLayer (Vector.ofFn Fin.elim0))[0].phase (binarySecret 0 ![false]) =
        ((e_i : ℤ) : ZMod 0) ∧ |e_i| ≤ 0) := by
  intro bk ksk cts biasLayer
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨e_out, hph, hbd⟩ := tfheMLP_phase_and_noise_le 1 1 0 0 0 0 0 3
      (QuantMLP.nil (m := 2)) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim)
      0 ![false] bk (fun _ => Fin.elim0) (fun _ => Fin.elim0) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) ksk (fun _ => Fin.elim0)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) cts 0 (fun _ => 1) trivial
      (fun j => by simp [cts, LWECiphertext.phase, dotProduct, binarySecret]) (fun _ => by norm_num)
      (fun h => (h rfl).elim) i
    simp only [quantMLPEval, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add] at hph
    simp only [QuantMLP.depth, ↓reduceIte] at hbd
    exact ⟨e_out, hph, hbd⟩
  · obtain ⟨e_i, hph, hbd⟩ := tfheLinearLayer_phase_and_noise_le 6 0 (binarySecret 0 ![false])
      biasLayer (Vector.ofFn Fin.elim0) Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) 0
    simp only [Nat.zero_div, Nat.cast_zero, mul_zero, zero_add] at hph
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, Nat.cast_zero] at hbd
    exact ⟨e_i, hph, hbd⟩

end Cslib.Crypto.RLWE.TFHE
