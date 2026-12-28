/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapFFT
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.FinsetCard

/-!
# Probabilistic Decoding-Error Games for Radix-2 FFT CKKS Linear Stages

Probabilistic decoding-error games, generic union bounds, independent sub-Gaussian key-tail
specializations, and exact `= 1` target-mismatch theorems for the sparse radix-2 butterfly linear
transforms `slotToCoeffFFT` and `coeffToSlotHalfFFT` of
`CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapFFT.lean` (background:
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [Hoeffding1963], [Vershynin2018]):

1. **Sparse active rotation-key set (`fftActiveRotSet`, `fftRotKeysLaw`)**: collects the union of
   all stage cyclic-diagonal offset sets `fftStageDiags m st` across `st : Fin (m - 1)`, proves
   `fftActiveRotSet 1 = ∅` and the exact cardinality `(fftActiveRotSet m).card = 2 * (m - 1)` for
   all `m`, and defines `fftRotKeysLaw` sampling only the `2 * (m - 1)` active keys via
   `Probability.PMF.pi` and `RLWE.kskLaw` (filling inactive offsets with the zero key).
2. **`SlotToCoeff` FFT error game (`slotToCoeffFFTErrorGame`)**: samples an arbitrary RLWE secret
   `s`, sparse rotation keys from `fftRotKeysLaw`, and freshly masked ciphertexts `ctLo, ctHi` with
   sampled integer phases `vLo, vHi`; runs `slotToCoeffFFT`; decrypts at scale `Δ_dec`; and checks
   whether any slot exceeds `ε_target` from `U₀ *ᵥ br zLo + U₁ *ᵥ br zHi`.
3. **One-half `CoeffToSlot` FFT error game (`coeffToSlotHalfFFTErrorGame`)**: samples `s`, sparse
   rotation keys from `fftRotKeysLaw`, conjugation key `ck` from `RLWE.kskLaw`, and freshly masked
   ciphertext `ct` with sampled integer phase `v`; runs `coeffToSlotHalfFFT`; decrypts at scale
   `Δ_dec`; and checks whether any slot exceeds `ε_target` from `halfCoeffs hi msg ∘ bitRev`.
4. **Union bounds, sub-Gaussian tails, and exact `= 1` mismatch**: for both games, feeds entrywise
   `ℓ_∞` key-error tails into `slotToCoeffFFT_phase_and_error_le` /
   `coeffToSlotHalfFFT_phase_and_error_le` and `CKKS.decrypt_approx_error_le`, specializes to
   independent sub-Gaussian coefficient distributions via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`
   (unguarded variance proxies `σ : ℝ≥0`), and proves exact failure probability `1` when a target
   slot deviates beyond `ε_target + E_out / Δ_dec` on the laws' supports.

## Scope

* **Sparse key sampling:** `fftRotKeysLaw` samples only the `2 * (m - 1)` active rotation offsets
  in `fftActiveRotSet m` (`0` keys at `m = 1`), shrinking the rotation-key union-bound factor from
  dense `2 ^ m / 2` to `2 * (m - 1)`. Inactive offsets are filled deterministically with the zero
  key `⟨fun _ => ⟨0, 0⟩⟩` and never read by `fftStageEval`.
* **Sharp boundaries and guards:** games never short-circuit to `PMF.pure false`. Both games
  require `[NeZero q]` because `PMF.uniformOfFintype` requires `Fintype (Negacyclic (ZMod q)
  (2 ^ m))`. Both `slotToCoeffFFTErrorGame_*` and `coeffToSlotHalfFFTErrorGame_*` apply uniformly
  for all `m` and both halves `hi : Bool` (including the `0`-stage `m = 1` case where
  `±negacyclicMonomial (2 ^ m / 2)` supplies `±iRoot` on `ctHi` and `hi = true`), share a single
  `U₀` / `U₀ᴴ` diagonal array `diagPt`, and guard all rotation-key tail, sub-Gaussian, support,
  `Δ_d`, `B_msg` (`coeffToSlotHalf`), and `hq` (`slotToCoeff`) premises on `1 < m →` (dropping the
  rotation-key tail at `m = 1`, where `fftActiveRotSet 1 = ∅`). In `hnowrap`, `q = 1` restricts
  the target envelope strictly below `1 / 2`.
* **Arbitrary secret and zero variance-proxy convention:** `sLaw` ranges over arbitrary
  `Negacyclic (ZMod q) (2 ^ m)` with no norm bound needed. Sub-Gaussian theorems impose no
  positivity premise on `σ : ℝ≥0`; at `σ = 0`, Lean's division yields `-t ^ 2 / 0 = 0`, giving the
  trivial per-coordinate bound `2 * exp 0 = 2`.
* **Relation to sibling modules:** probabilistic companion to
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapFFT.lean`, reusing
  `toOuterMeasure_pi_kskLaw_bind_le` and `toOuterMeasure_kskLaw_bind_le` from
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Noise.lean`,
  `toOuterMeasure_polyOfCoeffLaw_le` from
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`, and
  `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Noise.lean`. Full end-to-end
  `ckksBootstrap` games live in `CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNoise.lean`.
  All `Game` definitions are `noncomputable`; variance propagation, computational RLWE security,
  and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.fftActiveRotSet`: finite union of `fftStageDiags m st` across all
  butterfly stages `st : Fin (m - 1)`.
* `Cslib.Crypto.RLWE.CKKS.fftRotKeysLaw`: sparse rotation-key distribution sampling only
  `k ∈ fftActiveRotSet m` via `Probability.PMF.pi` and `RLWE.kskLaw`.
* `Cslib.Crypto.RLWE.CKKS.slotToCoeffFFTErrorGame`: probabilistic decoding-error game for
  `slotToCoeffFFT`.
* `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalfFFTErrorGame`: probabilistic decoding-error game for
  `coeffToSlotHalfFFT`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.fftActiveRotSet_one`: `fftActiveRotSet 1 = ∅`.
* `Cslib.Crypto.RLWE.CKKS.fftActiveRotSet_card_eq`: `(fftActiveRotSet m).card = 2 * (m - 1)` for
  all `m`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_slotToCoeffFFTErrorGame_le`: generic union bound on
  `slotToCoeffFFTErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_slotToCoeffFFTErrorGame_le_of_subgaussian`: independent
  sub-Gaussian rotation-key tail specialization for `slotToCoeffFFTErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_slotToCoeffFFTErrorGame_eq_one`: exact `= 1` failure
  under support bounds and a target-slot mismatch exceeding the error budget.
* `Cslib.Crypto.RLWE.CKKS.succProbability_coeffToSlotHalfFFTErrorGame_le`: generic union bound on
  `coeffToSlotHalfFFTErrorGame` (`1 < m →`-guarded rotation keys, `0` rotation tail at `m = 1`).
* `Cslib.Crypto.RLWE.CKKS.succProbability_coeffToSlotHalfFFTErrorGame_le_of_subgaussian`:
  independent sub-Gaussian rotation- and conjugation-key tail specialization (`1 < m →`-guarded).
* `Cslib.Crypto.RLWE.CKKS.succProbability_coeffToSlotHalfFFTErrorGame_eq_one`: exact `= 1`
  failure under support bounds and a target-slot mismatch (`1 < m →`-guarded rotation keys).

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, Springer, 2017, pp. 409–437.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Negacyclic Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Sparse Active FFT Rotation-Key Set and Sampling Law -/

private theorem fftBitRev_lt {m : ℕ} (k : Fin (2 ^ m / 2)) :
    Cslib.Radix.bitRev (m - 1) k.val < 2 ^ m / 2 :=
  lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
    (pow_one 2 ▸ Nat.pow_div (by
      by_cases hm0 : m = 0
      · subst hm0
        exact absurd k.isLt (Nat.not_lt_zero _)
      · omega : 1 ≤ m) two_pos : 2 ^ m / 2 = 2 ^ (m - 1)).symm

/-- Union of all butterfly-stage cyclic-diagonal offset sets `fftStageDiags m st` across
`st : Fin (m - 1)`. -/
@[expose] def fftActiveRotSet (m : ℕ) : Finset (Fin (2 ^ m / 2)) :=
  Finset.univ.biUnion (fftStageDiags m)

/-- At `m = 1`, there are zero butterfly stages, so `fftActiveRotSet 1 = ∅`. -/
@[simp] theorem fftActiveRotSet_one : fftActiveRotSet 1 = ∅ := by
  simp [fftActiveRotSet]

/-- Exact cardinality of the active FFT rotation-key set: `(fftActiveRotSet m).card = 2 * (m - 1)`
for every `m` (`0` at `m = 0` and `m = 1`, `2` at `m = 2`, `4` at `m = 3`). -/
theorem fftActiveRotSet_card_eq {m : ℕ} :
    (fftActiveRotSet m).card = 2 * (m - 1) := by
  by_cases hm2 : m ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm2 with rfl | rfl <;> simp [fftActiveRotSet]
  have hm : 1 ≤ m := by omega
  have h2 : 2 ≤ m := by omega
  have hh : 0 < 2 ^ m / 2 := halfDim_pos hm
  have hlt (s : Fin (m - 1)) : 2 ^ (m - 2 - s.val) < 2 ^ m / 2 := by
    have hs := s.isLt
    exact lt_of_lt_of_eq (Nat.pow_lt_pow_right one_lt_two (by omega))
      (pow_one 2 ▸ Nat.pow_div hm two_pos).symm
  have hh_eq : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  have hhalf : 2 ^ (m - 2) + 2 ^ (m - 2) = 2 ^ m / 2 := by
    rw [hh_eq, ← two_mul, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
  let fLo : Fin (m - 1) → Fin (2 ^ m / 2) := fun s => ⟨2 ^ (m - 2 - s.val), hlt s⟩
  let fHi : Fin (m - 1) → Fin (2 ^ m / 2) :=
    fun s => ⟨2 ^ m / 2 - 2 ^ (m - 2 - s.val), Nat.sub_lt hh (Nat.two_pow_pos _)⟩
  have h0_eq : fftActiveRotSet m =
      insert ⟨0, hh⟩ (Finset.univ.image fLo ∪ Finset.univ.image fHi) := by
    ext k
    simp only [fftActiveRotSet, Finset.mem_biUnion, Finset.mem_univ, true_and, fftStageDiags,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image, fLo, fHi]
    exact ⟨fun ⟨s, hs⟩ => hs.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl ⟨s, h.symm⟩))
        (fun h => Or.inr (Or.inr ⟨s, h.symm⟩)), fun h => h.elim (fun h => ⟨⟨0, by omega⟩, Or.inl h⟩)
        fun h => h.elim (fun ⟨s, hs⟩ => ⟨s, Or.inr (Or.inl hs.symm)⟩)
          (fun ⟨s, hs⟩ => ⟨s, Or.inr (Or.inr hs.symm)⟩)⟩
  have hfLo : Function.Injective fLo := fun a b hab => by
    have := Nat.pow_right_injective (by decide : 2 ≤ 2) (congrArg Fin.val hab)
    exact Fin.ext (by omega)
  have hfHi : Function.Injective fHi := fun a b hab => by
    have ha := hlt a
    have hb := hlt b
    have hv : 2 ^ m / 2 - 2 ^ (m - 2 - a.val) = 2 ^ m / 2 - 2 ^ (m - 2 - b.val) :=
      congrArg Fin.val hab
    exact hfLo (Fin.ext (show 2 ^ (m - 2 - a.val) = 2 ^ (m - 2 - b.val) by omega))
  have hnot0 : (⟨0, hh⟩ : Fin (2 ^ m / 2)) ∉ Finset.univ.image fLo ∪ Finset.univ.image fHi := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists,
      fLo, fHi]
    exact ⟨fun s hs => absurd (congrArg Fin.val hs) (Nat.ne_of_gt (Nat.two_pow_pos _)),
      fun s hs => absurd (congrArg Fin.val hs) (Nat.ne_of_gt (Nat.sub_pos_of_lt (hlt s)))⟩
  have hinter : Finset.univ.image fLo ∩ Finset.univ.image fHi = {⟨2 ^ (m - 2), by omega⟩} := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
      fLo, fHi]
    refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => Fin.ext ?_,
      fun hk => hk ▸ ⟨⟨⟨0, by omega⟩, by simp⟩, ⟨⟨0, by omega⟩, Fin.ext (by simp; omega)⟩⟩⟩
    have hlb := hlt b
    have hpa : 2 ^ (m - 2 - a.val) ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right two_pos (by omega)
    have hpb : 2 ^ (m - 2 - b.val) ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right two_pos (by omega)
    have hva : 2 ^ (m - 2 - a.val) = k.val := congrArg Fin.val ha
    have hvb : 2 ^ m / 2 - 2 ^ (m - 2 - b.val) = k.val := congrArg Fin.val hb
    exact show k.val = 2 ^ (m - 2) by omega
  rw [h0_eq]
  finset_card [hinter]

/-- Sparse rotation-key sampling distribution: draws independent keys via `Probability.PMF.pi`
and `RLWE.kskLaw` only for offsets `k ∈ fftActiveRotSet m`, and fills inactive offsets with the
zero key `⟨fun _ => ⟨0, 0⟩⟩`. -/
@[expose] noncomputable def fftRotKeysLaw {m q ℓ : ℕ} [NeZero q] (b : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ) :=
  (Probability.PMF.pi fun k : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} =>
    kskLaw ℓ b ((rotErrLaw k).map (castPoly (q := q))) s
      (galoisAutomorph (5 ^ k.val.val) (Odd.pow odd_five) s)).map fun active k =>
    if hk : k ∈ fftActiveRotSet m then active ⟨k, hk⟩ else ⟨fun _ => ⟨0, 0⟩⟩

private theorem toOuterMeasure_fftRotKeysLaw_bind_le {β : Type*} {m q : ℕ} [NeZero q]
    (ks : KeySwitchSpec) (s : Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m)))
    (δ_rot : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → ℝ≥0)
    (hrot : 1 < m → ∀ k,
      (rotErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ks.noiseBound : ℤ)} ≤ δ_rot k)
    (ev : Set β) (cont : (Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ) → PMF β)
    {errRest : ℝ≥0}
    (hgood : ∀ rotPow,
      (∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st,
        ∃ e_rot : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
          IsKSK ks.b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e_rot ∧
          ∀ j i, |(e_rot j).coeffs i| ≤ ks.noiseBound) →
      (cont rotPow).toOuterMeasure ev ≤ errRest) :
    ((fftRotKeysLaw ks.b s rotErrLaw).bind cont).toOuterMeasure ev ≤
      ((if 1 < m then ∑ k, (ks.ℓ : ℝ≥0) * δ_rot k else 0) + errRest : ℝ≥0) := by
  by_cases hm : 1 < m
  · rw [ite_eq_left hm, fftRotKeysLaw, PMF.bind_map]
    exact toOuterMeasure_pi_kskLaw_bind_le ks.b ks.noiseBound rotErrLaw (fun _ => s)
      (fun k => galoisAutomorph (5 ^ k.val.val) (Odd.pow odd_five) s) δ_rot (hrot hm) ev _
      fun active hact => hgood _ fun st k hk => by
        have hmem : k ∈ fftActiveRotSet m :=
          Finset.mem_biUnion.mpr ⟨st, Finset.mem_univ st, hk⟩
        simpa only [dite_eq_left hmem] using hact ⟨k, hmem⟩
  · rw [ite_eq_right hm, zero_add]
    exact (PMF.toOuterMeasure_bind_le _ _ _ fun rotPow =>
      hgood rotPow fun st => by
        have hlt := st.isLt
        omega).trans_eq (by simp)

private theorem toOuterMeasure_fftRot_subgaussian_le {m : ℕ} (ks : KeySwitchSpec)
    (σ : ℝ≥0) :
    ∑ _k : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m},
      (ks.ℓ : ℝ≥0) *
        Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((ks.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) =
      ((2 * (m - 1) * ks.ℓ * 2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((ks.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) := by
  have hcard : Fintype.card {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} = 2 * (m - 1) := by
    rw [Fintype.card_coe, fftActiveRotSet_card_eq]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
    Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast]
  push_cast
  ring

private theorem norm_mulVec_slotToCoeffMat_le {m : ℕ} (hi : Bool) (z : Fin (2 ^ m / 2) → ℂ)
    {B : ℝ} (hz : ∀ k, ‖z k‖ ≤ B) (j : Fin (2 ^ m / 2)) :
    ‖(slotToCoeffMat m hi).mulVec z j‖ ≤ ((2 ^ m / 2 : ℕ) : ℝ) * B := by
  change ‖∑ k : Fin (2 ^ m / 2), (root (2 ^ m) j) ^ _ * z k‖ ≤ _
  calc ‖∑ k : Fin (2 ^ m / 2), (root (2 ^ m) j) ^ _ * z k‖
      ≤ ∑ k : Fin (2 ^ m / 2), ‖(root (2 ^ m) j) ^ _ * z k‖ := norm_sum_le _ _
    _ = ∑ k : Fin (2 ^ m / 2), ‖z k‖ := Finset.sum_congr rfl fun _ _ => by
          rw [norm_mul, norm_pow, norm_root, one_pow, one_mul]
    _ ≤ ∑ _k : Fin (2 ^ m / 2), B := Finset.sum_le_sum fun k _ => hz k
    _ = ((2 ^ m / 2 : ℕ) : ℝ) * B := by simp

private theorem abs_coeffs_vout_lt_half_q_slot {m q : ℕ} (hm : 1 ≤ m)
    {Δ_in Δ_d B_lo B_hi E_out : ℝ} (hΔ_pos : 0 < Δ_in * Δ_d ^ (m - 1))
    (v_out : Negacyclic ℤ (2 ^ m)) (zLo zHi : Fin (2 ^ m / 2) → ℂ)
    (hzLo : ∀ j, ‖zLo j‖ ≤ B_lo) (hzHi : ∀ j, ‖zHi j‖ ≤ B_hi)
    (herr : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        ((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) *
          ((slotToCoeffMat m false).mulVec zLo + (slotToCoeffMat m true).mulVec zHi) j‖ ≤ E_out)
    (hnowrap : (Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m / 2 : ℕ) : ℝ) * (B_lo + B_hi) + E_out <
      (q : ℝ) / 2)
    (i : Fin (2 ^ m)) : |(v_out.coeffs i : ℝ)| < (q : ℝ) / 2 :=
  lt_of_le_of_lt (abs_coeffs_int_le_of_embedInt hm v_out
    (B := (Δ_in * Δ_d ^ (m - 1)) * (((2 ^ m / 2 : ℕ) : ℝ) * (B_lo + B_hi)) + E_out) (fun j => by
    let tgt := (slotToCoeffMat m false).mulVec zLo + (slotToCoeffMat m true).mulVec zHi
    have ht0 := norm_mulVec_slotToCoeffMat_le false zLo hzLo j
    have ht1 := norm_mulVec_slotToCoeffMat_le true zHi hzHi j
    have ht : ‖tgt j‖ ≤ ((2 ^ m / 2 : ℕ) : ℝ) * (B_lo + B_hi) := by
      have ha : ‖tgt j‖ ≤ ‖(slotToCoeffMat m false).mulVec zLo j‖ +
          ‖(slotToCoeffMat m true).mulVec zHi j‖ := norm_add_le _ _
      linarith
    have hmul : ‖((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) * tgt j‖ ≤
        (Δ_in * Δ_d ^ (m - 1)) * (((2 ^ m / 2 : ℕ) : ℝ) * (B_lo + B_hi)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_pos]
      exact mul_le_mul_of_nonneg_left ht hΔ_pos.le
    have htri : ‖embedInt (pow_ne_zero m two_ne_zero) v_out j‖ ≤
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
          ((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) * tgt j‖ +
        ‖((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) * tgt j‖ := by
      have := norm_add_le
        (embedInt (pow_ne_zero m two_ne_zero) v_out j - ((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) * tgt j)
        (((Δ_in * Δ_d ^ (m - 1) : ℝ) : ℂ) * tgt j)
      rwa [sub_add_cancel] at this
    linarith [herr j]) i) (by linarith)

private theorem abs_coeffs_vout_lt_half_q_coeff {m q : ℕ} (hm : 1 ≤ m)
    {Δ_dec E_out : ℝ} (hΔ_pos : 0 < Δ_dec)
    (v_out : Negacyclic ℤ (2 ^ m)) (tgt : Fin (2 ^ m / 2) → ℂ)
    (herr : ∀ k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_out k - (Δ_dec : ℂ) * tgt k‖ ≤ E_out)
    (hnowrap : ∀ k : Fin (2 ^ m / 2), Δ_dec * ‖tgt k‖ + E_out < (q : ℝ) / 2)
    (i : Fin (2 ^ m)) : |(v_out.coeffs i : ℝ)| < (q : ℝ) / 2 := by
  obtain ⟨kmax, -, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2 ^ m / 2)))
    (fun k => ‖embedInt (pow_ne_zero m two_ne_zero) v_out k‖)
    ⟨⟨0, halfDim_pos hm⟩, Finset.mem_univ _⟩
  have hmul : ‖(Δ_dec : ℂ) * tgt kmax‖ = Δ_dec * ‖tgt kmax‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_pos]
  have htri : ‖embedInt (pow_ne_zero m two_ne_zero) v_out kmax‖ ≤
      ‖embedInt (pow_ne_zero m two_ne_zero) v_out kmax - (Δ_dec : ℂ) * tgt kmax‖ +
      ‖(Δ_dec : ℂ) * tgt kmax‖ := by
    have := norm_add_le
      (embedInt (pow_ne_zero m two_ne_zero) v_out kmax - (Δ_dec : ℂ) * tgt kmax)
      ((Δ_dec : ℂ) * tgt kmax)
    rwa [sub_add_cancel] at this
  exact lt_of_le_of_lt
    (abs_coeffs_int_le_of_embedInt hm v_out (fun k => hkmax k (Finset.mem_univ _)) i)
    (by linarith [herr kmax, hnowrap kmax])

private theorem toOuterMeasure_slotToCoeffFFTGame_bind_le {β : Type} {m q : ℕ} [NeZero q]
    (ks : KeySwitchSpec) (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m)))
    (inPhaseLawLo inPhaseLawHi : PMF (Negacyclic ℤ (2 ^ m)))
    (badLo badHi : Set (Negacyclic ℤ (2 ^ m)))
    (δ_rot : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → ℝ≥0) (δ_lo δ_hi : ℝ≥0)
    (ev : Set β)
    (cont : Negacyclic (ZMod q) (2 ^ m) → (Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ) →
      Negacyclic (ZMod q) (2 ^ m) → Negacyclic ℤ (2 ^ m) →
      Negacyclic (ZMod q) (2 ^ m) → Negacyclic ℤ (2 ^ m) → PMF β)
    (hrot : 1 < m → ∀ k,
      (rotErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ks.noiseBound : ℤ)} ≤ δ_rot k)
    (hlo : inPhaseLawLo.toOuterMeasure badLo ≤ δ_lo)
    (hhi : inPhaseLawHi.toOuterMeasure badHi ≤ δ_hi)
    (hgood : ∀ s rotPow aLo vLo aHi vHi,
      (∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st,
        ∃ e_rot : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
          IsKSK ks.b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e_rot ∧
          ∀ j i, |(e_rot j).coeffs i| ≤ ks.noiseBound) →
      vLo ∉ badLo → vHi ∉ badHi →
      (cont s rotPow aLo vLo aHi vHi).toOuterMeasure ev ≤ 0) :
    ((do
      let s ← sLaw
      let rotPow ← fftRotKeysLaw ks.b s rotErrLaw
      let aLo ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let vLo ← inPhaseLawLo
      let aHi ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let vHi ← inPhaseLawHi
      cont s rotPow aLo vLo aHi vHi).toOuterMeasure ev).toNNReal ≤
      (if 1 < m then ∑ k, (ks.ℓ : ℝ≥0) * δ_rot k else 0) + δ_lo + δ_hi := by
  have hle : (do
      let s ← sLaw
      let rotPow ← fftRotKeysLaw ks.b s rotErrLaw
      let aLo ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let vLo ← inPhaseLawLo
      let aHi ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let vHi ← inPhaseLawHi
      cont s rotPow aLo vLo aHi vHi).toOuterMeasure ev ≤
      (((if 1 < m then ∑ k, (ks.ℓ : ℝ≥0) * δ_rot k else 0) + δ_lo + δ_hi : ℝ≥0) : ℝ≥0∞) := by
    refine PMF.toOuterMeasure_bind_le sLaw _ _ fun s => ?_
    refine (toOuterMeasure_fftRotKeysLaw_bind_le ks s rotErrLaw δ_rot hrot ev _
      (errRest := δ_lo + δ_hi) fun rotPow hrk =>
        PMF.toOuterMeasure_bind_le _ _ _ fun aLo =>
          (PMF.toOuterMeasure_bind_le_add inPhaseLawLo _ badLo ev (δ_hi : ℝ≥0∞)
            fun vLo _ hvLo =>
              PMF.toOuterMeasure_bind_le _ _ _ fun aHi =>
                (PMF.toOuterMeasure_bind_le_add inPhaseLawHi _ badHi ev 0
                  fun vHi _ hvHi => hgood s rotPow aLo vLo aHi vHi hrk hvLo hvHi).trans
                  (by simpa only [add_zero] using hhi)).trans
            (by
              simp only [ENNReal.coe_add]
              exact add_le_add hlo le_rfl)).trans_eq (by
      simp only [ENNReal.coe_add, add_assoc])
  ennreal_to_nnreal using hle

private theorem toOuterMeasure_coeffToSlotFFTGame_bind_le {β : Type} {m q : ℕ} [NeZero q]
    (ks : KeySwitchSpec) (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m)))
    (ckErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (badIn : Set (Negacyclic ℤ (2 ^ m)))
    (δ_rot : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → ℝ≥0) (δ_ck δ_in : ℝ≥0)
    (ev : Set β)
    (cont : Negacyclic (ZMod q) (2 ^ m) → (Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ) →
      KeySwitchKey (2 ^ m) q ks.ℓ → Negacyclic (ZMod q) (2 ^ m) → Negacyclic ℤ (2 ^ m) → PMF β)
    (hrot : 1 < m → ∀ k,
      (rotErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ks.noiseBound : ℤ)} ≤ δ_rot k)
    (hck : ckErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ks.noiseBound : ℤ)} ≤ δ_ck)
    (hin : inPhaseLaw.toOuterMeasure badIn ≤ δ_in)
    (hgood : ∀ s rotPow ck a v,
      (∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st,
        ∃ e_rot : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
          IsKSK ks.b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e_rot ∧
          ∀ j i, |(e_rot j).coeffs i| ≤ ks.noiseBound) →
      (∃ e_ck : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK ks.b s (galoisAutomorph (2 * 2 ^ m - 1)
          (odd_two_mul_sub_one (pow_ne_zero m two_ne_zero)) s) ck e_ck ∧
        ∀ j i, |(e_ck j).coeffs i| ≤ ks.noiseBound) →
      v ∉ badIn →
      (cont s rotPow ck a v).toOuterMeasure ev ≤ 0) :
    ((do
      let s ← sLaw
      let rotPow ← fftRotKeysLaw ks.b s rotErrLaw
      let ck ← kskLaw ks.ℓ ks.b (ckErrLaw.map (castPoly (q := q))) s
        (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_sub_one (pow_ne_zero m two_ne_zero)) s)
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let v ← inPhaseLaw
      cont s rotPow ck a v).toOuterMeasure ev).toNNReal ≤
      (if 1 < m then ∑ k, (ks.ℓ : ℝ≥0) * δ_rot k else 0) + (ks.ℓ : ℝ≥0) * δ_ck + δ_in := by
  have hle : (do
      let s ← sLaw
      let rotPow ← fftRotKeysLaw ks.b s rotErrLaw
      let ck ← kskLaw ks.ℓ ks.b (ckErrLaw.map (castPoly (q := q))) s
        (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_sub_one (pow_ne_zero m two_ne_zero)) s)
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      let v ← inPhaseLaw
      cont s rotPow ck a v).toOuterMeasure ev ≤
      (((if 1 < m then ∑ k, (ks.ℓ : ℝ≥0) * δ_rot k else 0) + (ks.ℓ : ℝ≥0) * δ_ck + δ_in : ℝ≥0) :
        ℝ≥0∞) := by
    refine PMF.toOuterMeasure_bind_le sLaw _ _ fun s => ?_
    refine (toOuterMeasure_fftRotKeysLaw_bind_le ks s rotErrLaw δ_rot hrot ev _
      (errRest := (ks.ℓ : ℝ≥0) * δ_ck + δ_in) fun rotPow hrk =>
        toOuterMeasure_kskLaw_bind_le ckErrLaw s _ hck ev _ (errRest := δ_in) fun ck hck_ok =>
          PMF.toOuterMeasure_bind_le _ _ _ fun a =>
            (PMF.toOuterMeasure_bind_le_add inPhaseLaw _ badIn ev 0
              fun v _ hv => hgood s rotPow ck a v hrk hck_ok hv).trans
              (by simpa only [add_zero] using hin)).trans_eq (by
      simp only [ENNReal.coe_add, add_assoc])
  ennreal_to_nnreal using hle

/-! ### 2. `SlotToCoeff` FFT Decoding-Error Game and Bounds -/

private theorem slotToCoeffFFT_decrypt_error_le {m q : ℕ} [NeZero q]
    (ks : KeySwitchSpec) (hq : 1 < m → q ≤ 2 ^ (ks.ℓ * ks.b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st,
      ∃ e_rot : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK ks.b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e_rot ∧
        ∀ j i, |(e_rot j).coeffs i| ≤ ks.noiseBound)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    {Δ_in Δ_d B_lo B_hi E_lo E_hi ε_diag : ℝ}
    (hΔ_in : 0 < Δ_in) (hΔ_d : 1 < m → 0 < Δ_d)
    (happrox : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j -
        (Δ_d : ℂ) * fftStageMat m st j (j + k)‖ ≤ ε_diag)
    (aLo aHi : Negacyclic (ZMod q) (2 ^ m)) (vLo vHi : Negacyclic ℤ (2 ^ m))
    (zLo zHi : Fin (2 ^ m / 2) → ℂ) (hzLo : ∀ j, ‖zLo j‖ ≤ B_lo) (hzHi : ∀ j, ‖zHi j‖ ≤ B_hi)
    (hvLo : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) vLo j - (Δ_in : ℂ) * zLo j‖ ≤ E_lo)
    (hvHi : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) vHi j - (Δ_in : ℂ) * zHi j‖ ≤ E_hi)
    (hnowrap : (Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m / 2 : ℕ) : ℝ) * (B_lo + B_hi) +
        (fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_lo E_lo ε_diag (m - 1) +
          fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_hi E_hi ε_diag (m - 1)) <
      (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let br (z : Fin (2 ^ m / 2) → ℂ) (k : Fin (2 ^ m / 2)) : ℂ :=
      z ⟨Cslib.Radix.bitRev (m - 1) k.val, fftBitRev_lt k⟩
    ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_in * Δ_d ^ (m - 1)) s
      (slotToCoeffFFT ks.b rotPow diagPt
        ⟨aLo, aLo * s + castPoly vLo⟩ ⟨aHi, aHi * s + castPoly vHi⟩) j -
      ((slotToCoeffMat m false).mulVec (br zLo) + (slotToCoeffMat m true).mulVec (br zHi)) j‖ ≤
      (fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_lo E_lo ε_diag (m - 1) +
        fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_hi E_hi ε_diag (m - 1)) /
      (Δ_in * Δ_d ^ (m - 1)) := by
  have hm : 1 ≤ m := one_le_of_fin_half j
  obtain ⟨v_out, hph, herr⟩ := slotToCoeffFFT_phase_and_error_le ks s rotPow
    (fun _ => NeZero.pos q) hq hrk diagPt (fun _ => hΔ_in.le) (fun h => (hΔ_d h).le) happrox
    ⟨aLo, aLo * s + castPoly vLo⟩ ⟨aHi, aHi * s + castPoly vHi⟩ vLo vHi zLo zHi
    (by simp [Ciphertext.phase]) (by simp [Ciphertext.phase])
    (fun _ => hzLo) (fun _ => hzHi) hvLo hvHi
  have hpow_pos : 0 < Δ_d ^ (m - 1) := by
    by_cases hgt : 1 < m
    · exact pow_pos (hΔ_d hgt) _
    · rw [show m - 1 = 0 by omega, pow_zero]
      norm_num
  have hΔ_pos : 0 < Δ_in * Δ_d ^ (m - 1) := mul_pos hΔ_in hpow_pos
  exact decrypt_approx_error_le (pow_ne_zero m two_ne_zero) hΔ_pos s _ v_out _ hph
    (abs_coeffs_vout_lt_half_q_slot hm hΔ_pos v_out _ _ (fun _ => hzLo _) (fun _ => hzHi _)
      herr hnowrap) herr j

open Classical in
/-- Probabilistic decoding-error game for `slotToCoeffFFT`: samples an arbitrary secret `s`,
sparse rotation keys from `fftRotKeysLaw`, and freshly masked ciphertexts `ctLo, ctHi` with
integer phases `vLo, vHi`; runs `slotToCoeffFFT`; decrypts at scale `Δ_dec`; and checks whether
any slot deviates strictly above `ε_target` from `U₀ *ᵥ br zLo + U₁ *ᵥ br zHi`. -/
@[expose] noncomputable def slotToCoeffFFTErrorGame {m q : ℕ} [NeZero q] (ks : KeySwitchSpec)
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (inPhaseLawLo inPhaseLawHi : PMF (Negacyclic ℤ (2 ^ m)))
    (Δ_dec : ℝ) (zLo zHi : Fin (2 ^ m / 2) → ℂ) (ε_target : ℝ) : Game := do
  let s ← sLaw
  let rotPow ← fftRotKeysLaw (ℓ := ks.ℓ) ks.b s rotErrLaw
  let aLo ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let vLo ← inPhaseLawLo
  let aHi ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let vHi ← inPhaseLawHi
  let ctLo : Ciphertext (2 ^ m) q := ⟨aLo, aLo * s + castPoly (q := q) vLo⟩
  let ctHi : Ciphertext (2 ^ m) q := ⟨aHi, aHi * s + castPoly (q := q) vHi⟩
  let ct_out := slotToCoeffFFT ks.b rotPow diagPt ctLo ctHi
  let br (z : Fin (2 ^ m / 2) → ℂ) (k : Fin (2 ^ m / 2)) : ℂ :=
    z ⟨Cslib.Radix.bitRev (m - 1) k.val,
      lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
        (pow_one 2 ▸ Nat.pow_div (Nat.one_le_iff_ne_zero.mpr fun h =>
          Nat.not_lt_zero k.val (by simpa [h] using k.isLt)) two_pos :
          2 ^ m / 2 = 2 ^ (m - 1)).symm⟩
  pure (decide (∃ j : Fin (2 ^ m / 2),
    ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec s ct_out j -
      ((slotToCoeffMat m false).mulVec (br zLo) +
        (slotToCoeffMat m true).mulVec (br zHi)) j‖))

/-- Generic union bound on `slotToCoeffFFTErrorGame` (all `m`, including `m = 1` where
`fftActiveRotSet 1 = ∅` and `negacyclicX` supplies `iRoot`): bounds failure by the sum of active
rotation-key (`1 < m →`-guarded) and input-phase tail bounds whenever the worst-case FFT error fits
below both `q / 2` (no wrap-around) and `ε_target * (Δ_in * Δ_d ^ (m - 1))`. -/
theorem succProbability_slotToCoeffFFTErrorGame_le {m q : ℕ} [NeZero q]
    (ks : KeySwitchSpec) (hq : 1 < m → q ≤ 2 ^ (ks.ℓ * ks.b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (inPhaseLawLo inPhaseLawHi : PMF (Negacyclic ℤ (2 ^ m)))
    {Δ_in Δ_d B_lo B_hi E_lo E_hi ε_diag ε_target : ℝ}
    (hΔ_in : 0 < Δ_in) (hΔ_d : 1 < m → 0 < Δ_d)
    (happrox : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j -
        (Δ_d : ℂ) * fftStageMat m st j (j + k)‖ ≤ ε_diag)
    (zLo zHi : Fin (2 ^ m / 2) → ℂ) (hzLo : ∀ j, ‖zLo j‖ ≤ B_lo) (hzHi : ∀ j, ‖zHi j‖ ≤ B_hi)
    (hnowrap : (Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m / 2 : ℕ) : ℝ) * (B_lo + B_hi) +
        (fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_lo E_lo ε_diag (m - 1) +
          fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_hi E_hi ε_diag (m - 1)) <
      (q : ℝ) / 2)
    (hbudget : (fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_lo E_lo ε_diag (m - 1) +
        fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_hi E_hi ε_diag (m - 1)) /
      (Δ_in * Δ_d ^ (m - 1)) ≤ ε_target)
    (δ_rot : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → ℝ≥0) (δ_lo δ_hi : ℝ≥0)
    (hrot : 1 < m → ∀ k,
      (rotErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ks.noiseBound : ℤ)} ≤ δ_rot k)
    (hlo : inPhaseLawLo.toOuterMeasure {v | ¬ ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ_in : ℂ) * zLo j‖ ≤ E_lo} ≤ δ_lo)
    (hhi : inPhaseLawHi.toOuterMeasure {v | ¬ ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ_in : ℂ) * zHi j‖ ≤ E_hi} ≤ δ_hi) :
    (slotToCoeffFFTErrorGame ks sLaw rotErrLaw diagPt inPhaseLawLo inPhaseLawHi
      (Δ_in * Δ_d ^ (m - 1)) zLo zHi ε_target).succProbability ≤
      (if 1 < m then ∑ k, (ks.ℓ : ℝ≥0) * δ_rot k else 0) + δ_lo + δ_hi := by
  change ((slotToCoeffFFTErrorGame ks sLaw rotErrLaw diagPt inPhaseLawLo inPhaseLawHi
    (Δ_in * Δ_d ^ (m - 1)) zLo zHi ε_target) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine toOuterMeasure_slotToCoeffFFTGame_bind_le ks sLaw rotErrLaw inPhaseLawLo inPhaseLawHi
    _ _ δ_rot δ_lo δ_hi {true}
    (fun s rotPow aLo vLo aHi vHi =>
      let ctLo : Ciphertext (2 ^ m) q := ⟨aLo, aLo * s + castPoly (q := q) vLo⟩
      let ctHi : Ciphertext (2 ^ m) q := ⟨aHi, aHi * s + castPoly (q := q) vHi⟩
      let ct_out := slotToCoeffFFT ks.b rotPow diagPt ctLo ctHi
      let br (z : Fin (2 ^ m / 2) → ℂ) (k : Fin (2 ^ m / 2)) : ℂ :=
        z ⟨Cslib.Radix.bitRev (m - 1) k.val, fftBitRev_lt k⟩
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_in * Δ_d ^ (m - 1)) s ct_out j -
          ((slotToCoeffMat m false).mulVec (br zLo) +
            (slotToCoeffMat m true).mulVec (br zHi)) j‖)))
    hrot hlo hhi fun s rotPow aLo vLo aHi vHi hrk hvLo hvHi => ?_
  have hno : ¬ ∃ j : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_in * Δ_d ^ (m - 1)) s
        (slotToCoeffFFT ks.b rotPow diagPt
          ⟨aLo, aLo * s + castPoly vLo⟩ ⟨aHi, aHi * s + castPoly vHi⟩) j -
        ((slotToCoeffMat m false).mulVec (fun k => zLo ⟨Cslib.Radix.bitRev (m - 1) k.val,
            fftBitRev_lt k⟩) +
          (slotToCoeffMat m true).mulVec (fun k => zHi ⟨Cslib.Radix.bitRev (m - 1) k.val,
            fftBitRev_lt k⟩)) j‖ := fun ⟨j, hj⟩ =>
    not_le_of_gt hj ((slotToCoeffFFT_decrypt_error_le ks hq s rotPow hrk diagPt
      hΔ_in hΔ_d happrox aLo aHi vLo vHi zLo zHi hzLo hzHi (not_not.mp hvLo)
      (not_not.mp hvHi) hnowrap j).trans hbudget)
  dsimp only
  rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply,
    Set.mem_singleton_iff, decide_eq_true_eq, ite_eq_right hno]

/-- Independent sub-Gaussian rotation-key tail specialization of
`succProbability_slotToCoeffFFTErrorGame_le` (`1 < m →`-guarded rotation keys, `0` rotation tail
at `m = 1`, unguarded variance proxy `σ_rot : ℝ≥0`). -/
theorem succProbability_slotToCoeffFFTErrorGame_le_of_subgaussian {m q : ℕ}
    [NeZero q] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ks : KeySwitchSpec) (hq : 1 < m → q ≤ 2 ^ (ks.ℓ * ks.b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (val_rot : Ω → ℤ)
    (μ_rot : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → Fin (2 ^ m) → PMF Ω) (σ_rot : ℝ≥0)
    (hsub_rot : 1 < m → ∀ k i,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot k i).toMeasure)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (inPhaseLawLo inPhaseLawHi : PMF (Negacyclic ℤ (2 ^ m)))
    {Δ_in Δ_d B_lo B_hi E_lo E_hi ε_diag ε_target : ℝ}
    (hΔ_in : 0 < Δ_in) (hΔ_d : 1 < m → 0 < Δ_d)
    (happrox : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j -
        (Δ_d : ℂ) * fftStageMat m st j (j + k)‖ ≤ ε_diag)
    (zLo zHi : Fin (2 ^ m / 2) → ℂ) (hzLo : ∀ j, ‖zLo j‖ ≤ B_lo) (hzHi : ∀ j, ‖zHi j‖ ≤ B_hi)
    (hnowrap : (Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m / 2 : ℕ) : ℝ) * (B_lo + B_hi) +
        (fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_lo E_lo ε_diag (m - 1) +
          fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_hi E_hi ε_diag (m - 1)) <
      (q : ℝ) / 2)
    (hbudget : (fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_lo E_lo ε_diag (m - 1) +
        fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_hi E_hi ε_diag (m - 1)) /
      (Δ_in * Δ_d ^ (m - 1)) ≤ ε_target)
    (δ_lo δ_hi : ℝ≥0)
    (hlo : inPhaseLawLo.toOuterMeasure {v | ¬ ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ_in : ℂ) * zLo j‖ ≤ E_lo} ≤ δ_lo)
    (hhi : inPhaseLawHi.toOuterMeasure {v | ¬ ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ_in : ℂ) * zHi j‖ ≤ E_hi} ≤ δ_hi) :
    (slotToCoeffFFTErrorGame ks sLaw
      (fun k => (Probability.PMF.pi (μ_rot k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rot (ω i))
      diagPt inPhaseLawLo inPhaseLawHi (Δ_in * Δ_d ^ (m - 1)) zLo zHi
      ε_target).succProbability ≤
      (if 1 < m then
        ((2 * (m - 1) * ks.ℓ * 2 ^ m : ℕ) : ℝ≥0) *
          Real.toNNReal (2 * Real.exp
            (-((ks.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2)))
      else 0) +
      δ_lo + δ_hi := by
  refine (succProbability_slotToCoeffFFTErrorGame_le ks hq sLaw _ diagPt inPhaseLawLo
    inPhaseLawHi hΔ_in hΔ_d happrox zLo zHi hzLo hzHi hnowrap hbudget
    _ δ_lo δ_hi (fun hgt k => toOuterMeasure_polyOfCoeffLaw_le (μ_rot k) val_rot σ_rot ks.noiseBound
      (hsub_rot hgt k)) hlo hhi).trans_eq ?_
  by_cases hgt : 1 < m
  · rw [ite_eq_left hgt, ite_eq_left hgt, toOuterMeasure_fftRot_subgaussian_le ks σ_rot]
  · rw [ite_eq_right hgt, ite_eq_right hgt]

/-- Exact `= 1` failure bound for `slotToCoeffFFTErrorGame` (all `1 ≤ m`, with rotation-key
support guarded on `1 < m →`): under support bounds for actual inputs `(zLo_act, zHi_act)` and a
slot `j₀` where the target mismatch exceeds `ε_target + E_out / (Δ_in * Δ_d ^ (m - 1))`, decoding
fails with probability `1`. -/
theorem succProbability_slotToCoeffFFTErrorGame_eq_one {m q : ℕ} [NeZero q]
    (ks : KeySwitchSpec) (hq : 1 < m → q ≤ 2 ^ (ks.ℓ * ks.b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (inPhaseLawLo inPhaseLawHi : PMF (Negacyclic ℤ (2 ^ m)))
    {Δ_in Δ_d B_lo B_hi E_lo E_hi ε_diag ε_target : ℝ}
    (hΔ_in : 0 < Δ_in) (hΔ_d : 1 < m → 0 < Δ_d)
    (happrox : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j -
        (Δ_d : ℂ) * fftStageMat m st j (j + k)‖ ≤ ε_diag)
    (zLo_act zHi_act zLo zHi : Fin (2 ^ m / 2) → ℂ)
    (hzLo : ∀ j, ‖zLo_act j‖ ≤ B_lo) (hzHi : ∀ j, ‖zHi_act j‖ ≤ B_hi)
    (hnowrap : (Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m / 2 : ℕ) : ℝ) * (B_lo + B_hi) +
        (fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_lo E_lo ε_diag (m - 1) +
          fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_hi E_hi ε_diag (m - 1)) <
      (q : ℝ) / 2)
    (j₀ : Fin (2 ^ m / 2))
    (hmismatch :
      let br (z : Fin (2 ^ m / 2) → ℂ) (k : Fin (2 ^ m / 2)) : ℂ :=
        z ⟨Cslib.Radix.bitRev (m - 1) k.val,
          lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
            (pow_one 2 ▸ Nat.pow_div (one_le_of_fin_half k) two_pos : 2 ^ m / 2 = 2 ^ (m - 1)).symm⟩
      ε_target + (fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_lo E_lo ε_diag (m - 1) +
          fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_hi E_hi ε_diag (m - 1)) /
        (Δ_in * Δ_d ^ (m - 1)) <
      ‖((slotToCoeffMat m false).mulVec (br zLo_act) +
          (slotToCoeffMat m true).mulVec (br zHi_act)) j₀ -
        ((slotToCoeffMat m false).mulVec (br zLo) +
          (slotToCoeffMat m true).mulVec (br zHi)) j₀‖)
    (hrot_supp : 1 < m → ∀ k e, e ∈ (rotErrLaw k).support → ∀ i,
      |e.coeffs i| ≤ (ks.noiseBound : ℤ))
    (hlo_supp : ∀ v ∈ inPhaseLawLo.support, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ_in : ℂ) * zLo_act j‖ ≤ E_lo)
    (hhi_supp : ∀ v ∈ inPhaseLawHi.support, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ_in : ℂ) * zHi_act j‖ ≤ E_hi) :
    (slotToCoeffFFTErrorGame ks sLaw rotErrLaw diagPt inPhaseLawLo inPhaseLawHi
      (Δ_in * Δ_d ^ (m - 1)) zLo zHi ε_target).succProbability = 1 := by
  let g := slotToCoeffFFTErrorGame ks sLaw rotErrLaw diagPt inPhaseLawLo inPhaseLawHi
    (Δ_in * Δ_d ^ (m - 1)) zLo zHi ε_target
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 := by
    refine (toOuterMeasure_slotToCoeffFFTGame_bind_le ks sLaw rotErrLaw inPhaseLawLo inPhaseLawHi
      _ _ (fun _ => 0) 0 0 {false}
      (fun s rotPow aLo vLo aHi vHi =>
        let ctLo : Ciphertext (2 ^ m) q := ⟨aLo, aLo * s + castPoly (q := q) vLo⟩
        let ctHi : Ciphertext (2 ^ m) q := ⟨aHi, aHi * s + castPoly (q := q) vHi⟩
        let ct_out := slotToCoeffFFT ks.b rotPow diagPt ctLo ctHi
        let br (z : Fin (2 ^ m / 2) → ℂ) (k : Fin (2 ^ m / 2)) : ℂ :=
          z ⟨Cslib.Radix.bitRev (m - 1) k.val, fftBitRev_lt k⟩
        pure (decide (∃ j : Fin (2 ^ m / 2),
          ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_in * Δ_d ^ (m - 1)) s ct_out j -
            ((slotToCoeffMat m false).mulVec (br zLo) +
              (slotToCoeffMat m true).mulVec (br zHi)) j‖)))
      (fun hgt k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrot_supp hgt k))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hlo_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hhi_supp)
      fun s rotPow aLo vLo aHi vHi hrk hvLo hvHi => ?_).trans (by simp)
    have hdec := slotToCoeffFFT_decrypt_error_le ks hq s rotPow hrk diagPt
      hΔ_in hΔ_d happrox aLo aHi vLo vHi zLo_act zHi_act hzLo hzHi (not_not.mp hvLo)
      (not_not.mp hvHi) hnowrap j₀
    dsimp only at hdec
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (((slotToCoeffMat m false).mulVec (fun k => zLo_act ⟨Cslib.Radix.bitRev (m - 1) k.val,
          fftBitRev_lt k⟩) +
        (slotToCoeffMat m true).mulVec (fun k => zHi_act ⟨Cslib.Radix.bitRev (m - 1) k.val,
          fftBitRev_lt k⟩)) j₀)
      (decrypt (pow_ne_zero m two_ne_zero) (Δ_in * Δ_d ^ (m - 1)) s
        (slotToCoeffFFT ks.b rotPow diagPt
          ⟨aLo, aLo * s + castPoly vLo⟩ ⟨aHi, aHi * s + castPoly vHi⟩) j₀)
      (((slotToCoeffMat m false).mulVec (fun k => zLo ⟨Cslib.Radix.bitRev (m - 1) k.val,
          fftBitRev_lt k⟩) +
        (slotToCoeffMat m true).mulVec (fun k => zHi ⟨Cslib.Radix.bitRev (m - 1) k.val,
          fftBitRev_lt k⟩)) j₀)
    rw [norm_sub_rev _ (decrypt _ _ _ _ j₀)] at htri
    have hex : ∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_in * Δ_d ^ (m - 1)) s
          (slotToCoeffFFT ks.b rotPow diagPt
            ⟨aLo, aLo * s + castPoly vLo⟩ ⟨aHi, aHi * s + castPoly vHi⟩) j -
          ((slotToCoeffMat m false).mulVec (fun k => zLo ⟨Cslib.Radix.bitRev (m - 1) k.val,
              fftBitRev_lt k⟩) +
            (slotToCoeffMat m true).mulVec (fun k => zHi ⟨Cslib.Radix.bitRev (m - 1) k.val,
              fftBitRev_lt k⟩)) j‖ :=
      ⟨j₀, by linarith⟩
    dsimp only
    rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply,
      Set.mem_singleton_iff, decide_eq_false_iff_not, ite_eq_right (not_not.mpr hex)]
  have htop : g.toOuterMeasure {false} ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply_singleton]
    exact g.apply_ne_top _
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (ENNReal.coe_toNNReal htop).symm.trans_le (ENNReal.coe_le_coe.mpr hnn)

/-! ### 3. One-Half `CoeffToSlot` FFT Decoding-Error Game and Bounds -/

private theorem coeffToSlotHalfFFT_decrypt_error_le {m q : ℕ} [NeZero q]
    (hi : Bool) (ks : KeySwitchSpec) (hq : q ≤ 2 ^ (ks.ℓ * ks.b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (ck : KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st,
      ∃ e_rot : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
        IsKSK ks.b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e_rot ∧
        ∀ j i, |(e_rot j).coeffs i| ≤ ks.noiseBound)
    (hck : ∃ e_ck : Fin ks.ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK ks.b s (galoisAutomorph (2 * 2 ^ m - 1)
        (odd_two_mul_sub_one (pow_ne_zero m two_ne_zero)) s) ck e_ck ∧
      ∀ j i, |(e_ck j).coeffs i| ≤ ks.noiseBound)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    {Δ_in Δ_d B_msg E_in ε_diag : ℝ}
    (hΔ_in : 0 < Δ_in) (hΔ_d : 1 < m → 0 < Δ_d)
    (happrox : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j -
        (Δ_d : ℂ) * (fftStageMat m st).conjTranspose j (j + k)‖ ≤ ε_diag)
    (a : Negacyclic (ZMod q) (2 ^ m)) (v msg : Negacyclic ℤ (2 ^ m))
    (hmsg : 1 < m → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ B_msg)
    (hv : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j -
      (Δ_in : ℂ) * embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ E_in)
    (hnowrap :
      let dR : ℝ := (2 ^ m : ℕ)
      let B_ks : ℝ := dR * (ks.ℓ : ℝ) * dR * ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
      let E_fft := fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_msg E_in ε_diag (m - 1)
      ∀ k : Fin (2 ^ m / 2),
        (Δ_in * Δ_d ^ (m - 1)) * dR * ‖halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg) k‖ +
          (2 * E_fft + B_ks) < (q : ℝ) / 2)
    (k : Fin (2 ^ m / 2)) :
    let dR : ℝ := (2 ^ m : ℕ)
    let B_ks : ℝ := dR * (ks.ℓ : ℝ) * dR * ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
    let E_fft := fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_msg E_in ε_diag (m - 1)
    ‖decrypt (pow_ne_zero m two_ne_zero) ((Δ_in * Δ_d ^ (m - 1)) * dR) s
      (coeffToSlotHalfFFT hi ks.b rotPow ck diagPt ⟨a, a * s + castPoly v⟩) k -
      halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg)
        ⟨Cslib.Radix.bitRev (m - 1) k.val, fftBitRev_lt k⟩‖ ≤
      (2 * E_fft + B_ks) / ((Δ_in * Δ_d ^ (m - 1)) * dR) := by
  have hm : 1 ≤ m := one_le_of_fin_half k
  obtain ⟨v_out, hph, herr⟩ := coeffToSlotHalfFFT_phase_and_error_le hi ks s rotPow ck hrk
    ⟨hq, hck⟩ diagPt (fun _ => hΔ_in.le) (fun h => (hΔ_d h).le) happrox ⟨a, a * s + castPoly v⟩
    v msg (by simp [Ciphertext.phase]) hmsg hv
  have hpow_pos : 0 < Δ_d ^ (m - 1) := by
    by_cases hgt : 1 < m
    · exact pow_pos (hΔ_d hgt) _
    · rw [show m - 1 = 0 by omega, pow_zero]
      norm_num
  have hΔ_pos : 0 < (Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ) :=
    mul_pos (mul_pos hΔ_in hpow_pos) (by positivity)
  have herr' : ∀ k' : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_out k' -
        ((((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ) : ℝ) : ℂ)) *
          halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg)
            ⟨Cslib.Radix.bitRev (m - 1) k'.val, fftBitRev_lt k'⟩‖ ≤ _ :=
    fun k' => by simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc] using herr k'
  simpa only [mul_assoc] using decrypt_approx_error_le (pow_ne_zero m two_ne_zero) hΔ_pos s _
    v_out _ hph (abs_coeffs_vout_lt_half_q_coeff hm hΔ_pos v_out _ herr'
      (fun k' => by simpa only [mul_assoc] using hnowrap ⟨Cslib.Radix.bitRev (m - 1) k'.val,
        fftBitRev_lt k'⟩)) herr' k

open Classical in
/-- Probabilistic decoding-error game for `coeffToSlotHalfFFT`: samples an arbitrary secret `s`,
sparse rotation keys from `fftRotKeysLaw`, conjugation key `ck` from `RLWE.kskLaw`, and freshly
masked ciphertext `ct` with integer phase `v`; runs `coeffToSlotHalfFFT`; decrypts at scale
`Δ_dec`; and checks whether any slot deviates strictly above `ε_target` from
`halfCoeffs hi msg ∘ bitRev`. -/
@[expose] noncomputable def coeffToSlotHalfFFTErrorGame {m q : ℕ} [NeZero q] (hi : Bool)
    (ks : KeySwitchSpec) (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m)))
    (ckErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (Δ_dec : ℝ) (msg : Negacyclic ℤ (2 ^ m)) (ε_target : ℝ) : Game := do
  let s ← sLaw
  let rotPow ← fftRotKeysLaw ks.b s rotErrLaw
  let ck ← kskLaw ks.ℓ ks.b (ckErrLaw.map (castPoly (q := q))) s
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_sub_one (pow_ne_zero m two_ne_zero)) s)
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let v ← inPhaseLaw
  let ct : Ciphertext (2 ^ m) q := ⟨a, a * s + castPoly (q := q) v⟩
  let ct_out := coeffToSlotHalfFFT hi ks.b rotPow ck diagPt ct
  pure (decide (∃ k : Fin (2 ^ m / 2),
    ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) Δ_dec s ct_out k -
      halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg)
        ⟨Cslib.Radix.bitRev (m - 1) k.val,
          lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
            (pow_one 2 ▸ Nat.pow_div (Nat.one_le_iff_ne_zero.mpr fun h =>
              Nat.not_lt_zero k.val (by simpa [h] using k.isLt)) two_pos :
              2 ^ m / 2 = 2 ^ (m - 1)).symm⟩‖))

/-- Generic union bound on `coeffToSlotHalfFFTErrorGame` (all `m` and both halves `hi : Bool`):
guards rotation-key error tail `hrot` on `1 < m →` (dropping the rotation-key tail at `m = 1`,
where `fftActiveRotSet 1 = ∅` and only `ck` runs), and guards `hΔ_d` and `hmsg` on `1 < m →`. -/
theorem succProbability_coeffToSlotHalfFFTErrorGame_le {m q : ℕ} [NeZero q]
    (hi : Bool) (ks : KeySwitchSpec) (hq : q ≤ 2 ^ (ks.ℓ * ks.b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m)))
    (ckErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    {Δ_in Δ_d B_msg E_in ε_diag ε_target : ℝ}
    (hΔ_in : 0 < Δ_in) (hΔ_d : 1 < m → 0 < Δ_d)
    (happrox : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j -
        (Δ_d : ℂ) * (fftStageMat m st).conjTranspose j (j + k)‖ ≤ ε_diag)
    (msg : Negacyclic ℤ (2 ^ m))
    (hmsg : 1 < m → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ B_msg)
    (hnowrap :
      let dR : ℝ := (2 ^ m : ℕ)
      let B_ks : ℝ := dR * (ks.ℓ : ℝ) * dR * ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
      let E_fft := fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_msg E_in ε_diag (m - 1)
      ∀ k : Fin (2 ^ m / 2),
        (Δ_in * Δ_d ^ (m - 1)) * dR * ‖halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg) k‖ +
          (2 * E_fft + B_ks) < (q : ℝ) / 2)
    (hbudget :
      let dR : ℝ := (2 ^ m : ℕ)
      let B_ks : ℝ := dR * (ks.ℓ : ℝ) * dR * ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
      let E_fft := fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_msg E_in ε_diag (m - 1)
      (2 * E_fft + B_ks) / ((Δ_in * Δ_d ^ (m - 1)) * dR) ≤ ε_target)
    (δ_rot : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → ℝ≥0) (δ_ck δ_in : ℝ≥0)
    (hrot : 1 < m → ∀ k,
      (rotErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ks.noiseBound : ℤ)} ≤ δ_rot k)
    (hck : ckErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (ks.noiseBound : ℤ)} ≤ δ_ck)
    (hin : inPhaseLaw.toOuterMeasure {v | ¬ ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v j -
        (Δ_in : ℂ) * embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ E_in} ≤ δ_in) :
    (coeffToSlotHalfFFTErrorGame hi ks sLaw rotErrLaw ckErrLaw diagPt inPhaseLaw
      ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ)) msg ε_target).succProbability ≤
      (if 1 < m then ∑ k, (ks.ℓ : ℝ≥0) * δ_rot k else 0) + (ks.ℓ : ℝ≥0) * δ_ck + δ_in := by
  change ((coeffToSlotHalfFFTErrorGame hi ks sLaw rotErrLaw ckErrLaw diagPt inPhaseLaw
    ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ)) msg ε_target) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine toOuterMeasure_coeffToSlotFFTGame_bind_le ks sLaw rotErrLaw ckErrLaw inPhaseLaw _
    δ_rot δ_ck δ_in {true}
    (fun s rotPow ck a v =>
      let ct : Ciphertext (2 ^ m) q := ⟨a, a * s + castPoly (q := q) v⟩
      let ct_out := coeffToSlotHalfFFT hi ks.b rotPow ck diagPt ct
      pure (decide (∃ k : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero)
          ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ)) s ct_out k -
          halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg)
            ⟨Cslib.Radix.bitRev (m - 1) k.val, fftBitRev_lt k⟩‖)))
    hrot hck hin fun s rotPow ck a v hrk hck_ok hv => ?_
  have hno : ¬ ∃ k : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ))
        s (coeffToSlotHalfFFT hi ks.b rotPow ck diagPt ⟨a, a * s + castPoly v⟩) k -
        halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg)
          ⟨Cslib.Radix.bitRev (m - 1) k.val, fftBitRev_lt k⟩‖ := fun ⟨k, hk⟩ =>
    not_le_of_gt hk ((coeffToSlotHalfFFT_decrypt_error_le hi ks hq s rotPow ck hrk hck_ok
      diagPt hΔ_in hΔ_d happrox a v msg hmsg (not_not.mp hv) hnowrap k).trans hbudget)
  dsimp only
  rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply,
    Set.mem_singleton_iff, decide_eq_true_eq, ite_eq_right hno]

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_coeffToSlotHalfFFTErrorGame_le` (`1 < m →`-guarded rotation keys, `0` rotation
tail at `m = 1`, unguarded variance proxies `σ_rot, σ_ck : ℝ≥0`). -/
theorem succProbability_coeffToSlotHalfFFTErrorGame_le_of_subgaussian {m q : ℕ}
    [NeZero q] {Ω_r Ω_c : Type*}
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω_c] [MeasurableSpace Ω_c] [MeasurableSingletonClass Ω_c]
    (hi : Bool) (ks : KeySwitchSpec) (hq : q ≤ 2 ^ (ks.ℓ * ks.b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (val_rot : Ω_r → ℤ)
    (μ_rot : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → Fin (2 ^ m) → PMF Ω_r)
    (σ_rot : ℝ≥0)
    (val_ck : Ω_c → ℤ) (μ_ck : Fin (2 ^ m) → PMF Ω_c) (σ_ck : ℝ≥0)
    (hsub_rot : 1 < m → ∀ k i,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot k i).toMeasure)
    (hsub_ck : ∀ i, HasSubgaussianMGF (fun x => (val_ck x : ℝ)) (σ_ck ^ 2) (μ_ck i).toMeasure)
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    {Δ_in Δ_d B_msg E_in ε_diag ε_target : ℝ}
    (hΔ_in : 0 < Δ_in) (hΔ_d : 1 < m → 0 < Δ_d)
    (happrox : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j -
        (Δ_d : ℂ) * (fftStageMat m st).conjTranspose j (j + k)‖ ≤ ε_diag)
    (msg : Negacyclic ℤ (2 ^ m))
    (hmsg : 1 < m → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ B_msg)
    (hnowrap :
      let dR : ℝ := (2 ^ m : ℕ)
      let B_ks : ℝ := dR * (ks.ℓ : ℝ) * dR * ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
      let E_fft := fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_msg E_in ε_diag (m - 1)
      ∀ k : Fin (2 ^ m / 2),
        (Δ_in * Δ_d ^ (m - 1)) * dR * ‖halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg) k‖ +
          (2 * E_fft + B_ks) < (q : ℝ) / 2)
    (hbudget :
      let dR : ℝ := (2 ^ m : ℕ)
      let B_ks : ℝ := dR * (ks.ℓ : ℝ) * dR * ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
      let E_fft := fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_msg E_in ε_diag (m - 1)
      (2 * E_fft + B_ks) / ((Δ_in * Δ_d ^ (m - 1)) * dR) ≤ ε_target)
    (δ_in : ℝ≥0)
    (hin : inPhaseLaw.toOuterMeasure {v | ¬ ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v j -
        (Δ_in : ℂ) * embedInt (pow_ne_zero m two_ne_zero) msg j‖ ≤ E_in} ≤ δ_in) :
    (coeffToSlotHalfFFTErrorGame hi ks sLaw
      (fun k => (Probability.PMF.pi (μ_rot k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rot (ω i))
      ((Probability.PMF.pi μ_ck).map fun ω => Negacyclic.ofCoeffs fun i => val_ck (ω i))
      diagPt inPhaseLaw ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ)) msg
      ε_target).succProbability ≤
      (if 1 < m then
        ((2 * (m - 1) * ks.ℓ * 2 ^ m : ℕ) : ℝ≥0) *
          Real.toNNReal (2 * Real.exp
            (-((ks.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2)))
      else 0) +
      ((ks.ℓ * 2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((ks.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ck : ℝ) ^ 2))) +
      δ_in := by
  refine (succProbability_coeffToSlotHalfFFTErrorGame_le hi ks hq sLaw _ _ diagPt inPhaseLaw
    hΔ_in hΔ_d happrox msg hmsg hnowrap hbudget _ _ δ_in
    (fun hgt k => toOuterMeasure_polyOfCoeffLaw_le (μ_rot k) val_rot σ_rot ks.noiseBound
      (hsub_rot hgt k))
    (toOuterMeasure_polyOfCoeffLaw_le μ_ck val_ck σ_ck ks.noiseBound hsub_ck) hin).trans_eq ?_
  have hck_eq : (ks.ℓ : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
      (2 * Real.exp (-((ks.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ck : ℝ) ^ 2)))) =
      ((ks.ℓ * 2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp
          (-((ks.noiseBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ck : ℝ) ^ 2))) := by
    rw [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast]
    push_cast
    ring
  by_cases hgt : 1 < m
  · rw [ite_eq_left hgt, ite_eq_left hgt,
      toOuterMeasure_fftRot_subgaussian_le ks σ_rot, hck_eq]
  · rw [ite_eq_right hgt, ite_eq_right hgt, hck_eq]

/-- Exact `= 1` failure bound for `coeffToSlotHalfFFTErrorGame` (all `1 ≤ m` and both halves
`hi : Bool`): under support bounds for actual input `msg_act` (with rotation-key support guarded
on `1 < m →`) and a slot `k₀` where the target mismatch exceeds
`ε_target + (2 * E_fft + B_ks) / (Δ_in * Δ_d ^ (m - 1) * 2 ^ m)`, decoding fails with probability
`1`. -/
theorem succProbability_coeffToSlotHalfFFTErrorGame_eq_one {m q : ℕ} [NeZero q]
    (hi : Bool) (ks : KeySwitchSpec) (hq : q ≤ 2 ^ (ks.ℓ * ks.b))
    (sLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : {k : Fin (2 ^ m / 2) // k ∈ fftActiveRotSet m} → PMF (Negacyclic ℤ (2 ^ m)))
    (ckErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (diagPt : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (inPhaseLaw : PMF (Negacyclic ℤ (2 ^ m)))
    {Δ_in Δ_d B_msg E_in ε_diag ε_target : ℝ}
    (hΔ_in : 0 < Δ_in) (hΔ_d : 1 < m → 0 < Δ_d)
    (happrox : ∀ st : Fin (m - 1), ∀ k ∈ fftStageDiags m st, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt st k) j -
        (Δ_d : ℂ) * (fftStageMat m st).conjTranspose j (j + k)‖ ≤ ε_diag)
    (msg_act msg : Negacyclic ℤ (2 ^ m))
    (hmsg : 1 < m → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) msg_act j‖ ≤ B_msg)
    (hnowrap :
      let dR : ℝ := (2 ^ m : ℕ)
      let B_ks : ℝ := dR * (ks.ℓ : ℝ) * dR * ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
      let E_fft := fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_msg E_in ε_diag (m - 1)
      ∀ k : Fin (2 ^ m / 2),
        (Δ_in * Δ_d ^ (m - 1)) * dR * ‖halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg_act) k‖ +
          (2 * E_fft + B_ks) < (q : ℝ) / 2)
    (k₀ : Fin (2 ^ m / 2))
    (hmismatch :
      let dR : ℝ := (2 ^ m : ℕ)
      let B_ks : ℝ := dR * (ks.ℓ : ℝ) * dR * ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)
      let E_fft := fftStageErr m ks.b ks.ℓ ks.noiseBound Δ_in Δ_d B_msg E_in ε_diag (m - 1)
      let br : Fin (2 ^ m / 2) :=
        ⟨Cslib.Radix.bitRev (m - 1) k₀.val,
          lt_of_lt_of_eq (Cslib.Radix.bitRev_lt _ _)
            (pow_one 2 ▸ Nat.pow_div (one_le_of_fin_half k₀) two_pos :
              2 ^ m / 2 = 2 ^ (m - 1)).symm⟩
      ε_target + (2 * E_fft + B_ks) / ((Δ_in * Δ_d ^ (m - 1)) * dR) <
      ‖halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg_act) br -
        halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg) br‖)
    (hrot_supp : 1 < m → ∀ k e, e ∈ (rotErrLaw k).support → ∀ i,
      |e.coeffs i| ≤ (ks.noiseBound : ℤ))
    (hck_supp : ∀ e ∈ ckErrLaw.support, ∀ i, |e.coeffs i| ≤ (ks.noiseBound : ℤ))
    (hin_supp : ∀ v ∈ inPhaseLaw.support, ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v j -
        (Δ_in : ℂ) * embedInt (pow_ne_zero m two_ne_zero) msg_act j‖ ≤ E_in) :
    (coeffToSlotHalfFFTErrorGame hi ks sLaw rotErrLaw ckErrLaw diagPt inPhaseLaw
      ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ)) msg ε_target).succProbability = 1 := by
  let g := coeffToSlotHalfFFTErrorGame hi ks sLaw rotErrLaw ckErrLaw diagPt inPhaseLaw
    ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ)) msg ε_target
  have hnn : (g.toOuterMeasure {false}).toNNReal ≤ 0 := by
    refine (toOuterMeasure_coeffToSlotFFTGame_bind_le ks sLaw rotErrLaw ckErrLaw inPhaseLaw _
      (fun _ => 0) 0 0 {false}
      (fun s rotPow ck a v =>
        let ct : Ciphertext (2 ^ m) q := ⟨a, a * s + castPoly (q := q) v⟩
        let ct_out := coeffToSlotHalfFFT hi ks.b rotPow ck diagPt ct
        pure (decide (∃ k : Fin (2 ^ m / 2),
          ε_target < ‖decrypt (pow_ne_zero m two_ne_zero)
            ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ)) s ct_out k -
            halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg)
              ⟨Cslib.Radix.bitRev (m - 1) k.val, fftBitRev_lt k⟩‖)))
      (fun hgt k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrot_supp hgt k))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hck_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hin_supp)
      fun s rotPow ck a v hrk hck_ok hv => ?_).trans (by simp)
    have hdec := coeffToSlotHalfFFT_decrypt_error_le hi ks hq s rotPow ck hrk hck_ok
      diagPt hΔ_in hΔ_d happrox a v msg_act hmsg (not_not.mp hv) hnowrap k₀
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg_act)
        ⟨Cslib.Radix.bitRev (m - 1) k₀.val, fftBitRev_lt k₀⟩)
      (decrypt (pow_ne_zero m two_ne_zero) ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ)) s
        (coeffToSlotHalfFFT hi ks.b rotPow ck diagPt ⟨a, a * s + castPoly v⟩) k₀)
      (halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg)
        ⟨Cslib.Radix.bitRev (m - 1) k₀.val, fftBitRev_lt k₀⟩)
    rw [norm_sub_rev _ (decrypt _ _ _ _ k₀)] at htri
    dsimp only at hdec hmismatch
    have hex : ∃ k : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero)
          ((Δ_in * Δ_d ^ (m - 1)) * ((2 ^ m : ℕ) : ℝ)) s
          (coeffToSlotHalfFFT hi ks.b rotPow ck diagPt ⟨a, a * s + castPoly v⟩) k -
          halfCoeffs hi (mapPoly (Int.castRingHom ℝ) msg)
            ⟨Cslib.Radix.bitRev (m - 1) k.val, fftBitRev_lt k⟩‖ :=
      ⟨k₀, by linarith⟩
    dsimp only
    rw [show (pure _ : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply,
      Set.mem_singleton_iff, decide_eq_false_iff_not, ite_eq_right (not_not.mpr hex)]
  have htop : g.toOuterMeasure {false} ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply_singleton]
    exact g.apply_ne_top _
  exact Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (ENNReal.coe_toNNReal htop).symm.trans_le (ENNReal.coe_le_coe.mpr hnn)

/-! ### 4. Witnesses -/

private def witFftSign (b : Bool) : ℤ := if b then 1 else -1

private theorem abs_witFftSign_le (b : Bool) : |witFftSign b| ≤ (1 : ℤ) := by
  cases b <;> decide

private noncomputable def witFftPolyLaw (m : ℕ) : PMF (Negacyclic ℤ (2 ^ m)) :=
  (Probability.PMF.pi fun _ : Fin (2 ^ m) => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witFftSign (ω i)

private theorem witFftPolyLaw_bd {m B : ℕ} (hB : 1 ≤ B) {p : Negacyclic ℤ (2 ^ m)}
    (hp : p ∈ (witFftPolyLaw m).support) (i : Fin (2 ^ m)) : |p.coeffs i| ≤ (B : ℤ) := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  exact (abs_witFftSign_le (ω i)).trans (by exact_mod_cast hB)

private theorem witFftInPhase_supp (m : ℕ) (hm : 1 ≤ m) (Δ : ℝ) (z : Fin (2 ^ m / 2) → ℂ)
    {v : Negacyclic ℤ (2 ^ m)}
    (hv : v ∈ ((witFftPolyLaw m).map (encode hm Δ z + ·)).support) (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ : ℂ) * z j‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) := by
  obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
  have h1 := norm_embedInt_encode_sub_le hm Δ z j
  have h2 : ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ ((2 ^ m : ℕ) : ℝ) := by
    simpa only [mul_one] using norm_embedInt_le (B := (1 : ℝ)) (pow_ne_zero m two_ne_zero) e
      (fun i => by exact_mod_cast witFftPolyLaw_bd le_rfl he i) j
  rw [map_add, Pi.add_apply, add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private theorem witFftTail_lt_one (c : ℝ) (hc : 0 ≤ c) (hc_le : c ≤ 600) :
    (c : ℝ) * (2 * Real.exp (-((100 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) < 1 := by
  have hexp : Real.exp (-((100 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤
      (1 / 2 : ℝ) ^ 20 := Real.exp_le_half_pow 20 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2)) hc
  have hnum : c * (2 * (1 / 2 : ℝ) ^ 20) < 1 := by nlinarith
  exact hmul.trans_lt hnum

-- Witness W1a: `m = 2` (`q = 2 ^ 50, ks = ⟨1, 50, 100⟩, Δ = 10 ^ 6, ε_target = 1 / 2`)
-- `slotToCoeffFFTErrorGame` with `zLo = ![1, 0], zHi = ![0, 0]`: sub-Gaussian `< 1` bound and
-- exact `= 1` mismatch (`zLo_act = ![1, 0]` vs `zLo = ![3, 0]`).
private example (sLaw : PMF (Negacyclic (ZMod (2 ^ 50)) 4)) :
    let ks : KeySwitchSpec := ⟨1, 50, 100⟩
    let Δ : ℝ := 1000000
    let diagPt (st : Fin 1) (k : Fin 2) :=
      encode (m := 2) (by decide) Δ fun j => fftStageMat 2 st j (j + k)
    let z1 : Fin 2 → ℂ := ![1, 0]
    let z0 : Fin 2 → ℂ := ![0, 0]
    let z3 : Fin 2 → ℂ := ![3, 0]
    let in1 := (witFftPolyLaw 2).map (encode (m := 2) (by decide) Δ z1 + ·)
    let in0 := (witFftPolyLaw 2).map (encode (m := 2) (by decide) Δ z0 + ·)
    (slotToCoeffFFTErrorGame (m := 2) (q := 2 ^ 50) ks sLaw (fun _ => witFftPolyLaw 2)
      diagPt in1 in0 (Δ * Δ) z1 z0 (1 / 2)).succProbability < 1 ∧
    (slotToCoeffFFTErrorGame (m := 2) (q := 2 ^ 50) ks sLaw (fun _ => witFftPolyLaw 2)
      diagPt in1 in0 (Δ * Δ) z3 z0 (1 / 2)).succProbability = 1 := by
  intro ks Δ diagPt z1 z0 z3 in1 in0
  have hap (st : Fin 1) (k : Fin 2) (_ : k ∈ fftStageDiags 2 st) (j : Fin (2 ^ 2 / 2)) :
      ‖embedInt (pow_ne_zero 2 two_ne_zero) (diagPt st k) j -
      (Δ : ℂ) * fftStageMat 2 st j (j + k)‖ ≤ 2 :=
    (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ _ j).trans_eq (by norm_num)
  have h1 j : ‖z1 j‖ ≤ 1 := by fin_cases j <;> simp [z1]
  have h0 j : ‖z0 j‖ ≤ 0 := by fin_cases j <;> simp [z0]
  have hnw : (Δ * Δ ^ (2 - 1)) * ((2 ^ 2 / 2 : ℕ) : ℝ) * (1 + 0) +
      (fftStageErr 2 ks.b ks.ℓ ks.noiseBound Δ Δ 1 6 2 (2 - 1) +
        fftStageErr 2 ks.b ks.ℓ ks.noiseBound Δ Δ 0 6 2 (2 - 1)) < ((2 ^ 50 : ℕ) : ℝ) / 2 := by
    norm_num [Δ, ks, fftStageErr]
  refine ⟨?_, ?_⟩
  · have hle := succProbability_slotToCoeffFFTErrorGame_le_of_subgaussian (m := 2) (q := 2 ^ 50)
      ks (fun _ => by norm_num [ks]) sLaw witFftSign (fun _ _ => PMF.uniformOfFintype Bool) 1
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) diagPt in1 in0
      (Δ_in := Δ) (Δ_d := Δ) (B_lo := 1) (B_hi := 0) (E_lo := 6) (E_hi := 6)
      (ε_diag := 2) (ε_target := 1 / 2) (by norm_num [Δ]) (fun _ => by norm_num [Δ])
      hap z1 z0 h1 h0 hnw (by norm_num [Δ, ks, fftStageErr]) 0 0
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ hv j =>
        (witFftInPhase_supp 2 (by decide) Δ z1 hv j).trans_eq (by norm_num))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ hv j =>
        (witFftInPhase_supp 2 (by decide) Δ z0 hv j).trans_eq (by norm_num))
    simp only [show (Δ * Δ ^ (2 - 1)) = Δ * Δ by norm_num, ite_eq_left (by decide : 1 < 2),
      add_zero] at hle
    refine hle.trans_lt ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_one]
    push_cast
    rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) (Real.exp_nonneg _)),
      show 2 * (ks.ℓ : ℝ) * 4 = 400 by norm_num [ks],
      show -((ks.noiseBound : ℝ) + 1) ^ 2 / (2 * (1 : ℝ) ^ 2) =
        -((100 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) by norm_num [ks]]
    exact witFftTail_lt_one 400 (by norm_num) (by norm_num)
  · have heq := succProbability_slotToCoeffFFTErrorGame_eq_one (m := 2) (q := 2 ^ 50)
      ks (fun _ => by norm_num [ks]) sLaw (fun _ => witFftPolyLaw 2) diagPt in1 in0
      (Δ_in := Δ) (Δ_d := Δ) (B_lo := 1) (B_hi := 0) (E_lo := 6) (E_hi := 6) (ε_diag := 2)
      (ε_target := 1 / 2) (by norm_num [Δ]) (fun _ => by norm_num [Δ])
      hap z1 z0 z3 z0 h1 h0 hnw ⟨0, by decide⟩ (by
        have hr0 : Cslib.Radix.bitRev 1 0 = 0 := by decide
        have hr1 : Cslib.Radix.bitRev 1 1 = 1 := by decide
        dsimp only
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, slotToCoeffMat, z1, z0, z3, hr0, hr1]
        norm_num [Δ, ks, fftStageErr])
      (fun _ _ _ hp i => witFftPolyLaw_bd (by decide) hp i)
      (fun _ hv j => (witFftInPhase_supp 2 (by decide) Δ z1 hv j).trans_eq (by norm_num))
      (fun _ hv j => (witFftInPhase_supp 2 (by decide) Δ z0 hv j).trans_eq (by norm_num))
    simpa only [show Δ * Δ ^ (2 - 1) = Δ * Δ by norm_num] using heq

-- Witness W1b: `m = 2, hi = true` (`q = 2 ^ 50, ks = ⟨1, 50, 100⟩, Δ = 10 ^ 6, ε_target = 1 / 2`)
-- `coeffToSlotHalfFFTErrorGame`: sub-Gaussian `< 1` bound (`msg = 1`) and exact `= 1` mismatch
-- (`msg_act = 1` vs `msg = 1 + 3 * X ^ 2`).
private example (sLaw : PMF (Negacyclic (ZMod (2 ^ 50)) 4)) :
    let ks : KeySwitchSpec := ⟨1, 50, 100⟩
    let Δ : ℝ := 1000000
    let diagPt (st : Fin 1) (k : Fin 2) :=
      encode (m := 2) (by decide) Δ fun j => (fftStageMat 2 st).conjTranspose j (j + k)
    let msg1 : Negacyclic ℤ 4 := 1
    let msg3 : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, 3, 0]
    let in1 := (witFftPolyLaw 2).map
      (encode (m := 2) (by decide) Δ (embedInt (pow_ne_zero 2 two_ne_zero) msg1) + ·)
    (coeffToSlotHalfFFTErrorGame (m := 2) (q := 2 ^ 50) true ks sLaw (fun _ => witFftPolyLaw 2)
      (witFftPolyLaw 2) diagPt in1 (Δ * Δ * 4) msg1 (1 / 2)).succProbability < 1 ∧
    (coeffToSlotHalfFFTErrorGame (m := 2) (q := 2 ^ 50) true ks sLaw (fun _ => witFftPolyLaw 2)
      (witFftPolyLaw 2) diagPt in1 (Δ * Δ * 4) msg3 (1 / 2)).succProbability = 1 := by
  intro ks Δ diagPt msg1 msg3 in1
  have hap : ∀ st : Fin 1, ∀ k ∈ fftStageDiags 2 st, ∀ j,
      ‖embedInt (pow_ne_zero 2 two_ne_zero) (diagPt st k) j -
        (Δ : ℂ) * (fftStageMat 2 st).conjTranspose j (j + k)‖ ≤ 2 := fun st k _ j =>
    (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ _ j).trans_eq (by norm_num)
  have hnw : ∀ k : Fin 2, (Δ * Δ ^ (2 - 1)) * ((2 ^ 2 : ℕ) : ℝ) *
      ‖halfCoeffs (m := 2) true (mapPoly (Int.castRingHom ℝ) msg1) ⟨k.val, k.isLt⟩‖ +
      (2 * fftStageErr 2 ks.b ks.ℓ ks.noiseBound Δ Δ 1 6 2 (2 - 1) +
        ((2 ^ 2 : ℕ) : ℝ) * (ks.ℓ : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ ks.b - 1 : ℕ) : ℝ) *
          (ks.noiseBound : ℝ)) < ((2 ^ 50 : ℕ) : ℝ) / 2 := fun k => by
    have h0 : halfCoeffs (m := 2) true (mapPoly (Int.castRingHom ℝ) msg1) ⟨k.val, k.isLt⟩ = 0 := by
      fin_cases k <;> simp [halfCoeffs, msg1, Negacyclic.coeffs_one]
    rw [h0, norm_zero]
    norm_num [Δ, ks, fftStageErr]
  refine ⟨?_, ?_⟩
  · have hle := succProbability_coeffToSlotHalfFFTErrorGame_le_of_subgaussian (m := 2) (q := 2 ^ 50)
      true ks (by norm_num [ks]) sLaw
      witFftSign (fun _ _ => PMF.uniformOfFintype Bool) 1
      witFftSign (fun _ => PMF.uniformOfFintype Bool) 1
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      diagPt in1 (Δ_in := Δ) (Δ_d := Δ) (B_msg := 1) (E_in := 6) (ε_diag := 2) (ε_target := 1 / 2)
      (by norm_num [Δ]) (fun _ => by norm_num [Δ]) hap msg1 (fun _ _ => by simp [msg1]) hnw
      (by norm_num [Δ, ks, fftStageErr]) 0
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ hv j =>
        (witFftInPhase_supp 2 (by decide) Δ _ hv j).trans_eq (by norm_num))
    simp only [show ((Probability.PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witFftSign (ω i)) = witFftPolyLaw 2 from rfl,
      show Δ * Δ ^ (2 - 1) = Δ * Δ by norm_num, ite_eq_left (by decide : 1 < 2), add_zero] at hle
    refine hle.trans_lt ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_one]
    push_cast
    rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) (Real.exp_nonneg _)), ← add_mul]
    rw [show 2 * (ks.ℓ : ℝ) * 4 + (ks.ℓ : ℝ) * 4 = 600 by norm_num [ks],
      show -((ks.noiseBound : ℝ) + 1) ^ 2 / (2 * (1 : ℝ) ^ 2) =
        -((100 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) by norm_num [ks]]
    exact witFftTail_lt_one 600 (by norm_num) (by norm_num)
  · have heq := succProbability_coeffToSlotHalfFFTErrorGame_eq_one (m := 2) (q := 2 ^ 50)
      true ks (by norm_num [ks]) sLaw (fun _ => witFftPolyLaw 2)
      (witFftPolyLaw 2) diagPt in1 (Δ_in := Δ) (Δ_d := Δ) (B_msg := 1) (E_in := 6) (ε_diag := 2)
      (ε_target := 1 / 2) (by norm_num [Δ]) (fun _ => by norm_num [Δ]) hap msg1 msg3
      (fun _ _ => by simp [msg1]) hnw ⟨0, by decide⟩ (by
        have hdiff : ‖halfCoeffs (m := 2) true (mapPoly (Int.castRingHom ℝ) msg1)
            ⟨Cslib.Radix.bitRev 1 0, by decide⟩ -
            halfCoeffs (m := 2) true (mapPoly (Int.castRingHom ℝ) msg3)
            ⟨Cslib.Radix.bitRev 1 0, by decide⟩‖ = 3 := by
          have hr0 : Cslib.Radix.bitRev 1 0 = 0 := by decide
          simp [halfCoeffs, hr0, msg1, msg3, Negacyclic.coeffs_one]
        dsimp only
        rw [hdiff]
        norm_num [Δ, ks, fftStageErr])
      (fun _ _ _ hp i => witFftPolyLaw_bd (by decide) hp i)
      (fun _ hp i => witFftPolyLaw_bd (by decide) hp i)
      (fun _ hv j => (witFftInPhase_supp 2 (by decide) Δ _ hv j).trans_eq (by norm_num))
    simpa only [show (Δ * Δ ^ (2 - 1)) * ((2 ^ 2 : ℕ) : ℝ) = Δ * Δ * 4 by norm_num] using heq

-- Witness W2a: `m = 1` boundary for `slotToCoeffFFTErrorGame` proving `fftActiveRotSet 1 = ∅`,
-- rotation-key premises inactive (`Δ_d = -1`, arbitrary `rotErrLaw₁`), `succProbability = 0` on
-- matching `(![1], ![1])`, and exact `= 1` mismatch when `zHi` shifts (`![1]` vs `![0]`).
private example (sLaw₁ : PMF (Negacyclic (ZMod 257) 2))
    (rotErrLaw₁ : {k : Fin (2 ^ 1 / 2) // k ∈ fftActiveRotSet 1} → PMF (Negacyclic ℤ 2)) :
    let ks : KeySwitchSpec := ⟨1, 0, 0⟩
    let v16 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![16, 0]
    let z1 : Fin 1 → ℂ := ![1]
    let z0 : Fin 1 → ℂ := ![0]
    fftActiveRotSet 1 = ∅ ∧
    (slotToCoeffFFTErrorGame (m := 1) (q := 257) ks sLaw₁ rotErrLaw₁ Fin.elim0
      (PMF.pure v16) (PMF.pure v16) 16 z1 z1 (1 / 2)).succProbability = 0 ∧
    (slotToCoeffFFTErrorGame (m := 1) (q := 257) ks sLaw₁ rotErrLaw₁ Fin.elim0
      (PMF.pure v16) (PMF.pure v16) 16 z1 z0 (1 / 2)).succProbability = 1 := by
  intro ks v16 z1 z0
  have hv16_eq : v16 = (16 : Negacyclic ℤ 2) := by
    ext i
    fin_cases i <;> decide
  have hv16 (j : Fin (2 ^ 1 / 2)) :
      ‖embedInt (pow_ne_zero 1 two_ne_zero) v16 j - (16 : ℂ) * z1 j‖ ≤ 0 := by
    fin_cases j
    simp [hv16_eq, map_ofNat, z1]
  have hz1 (j : Fin (2 ^ 1 / 2)) : ‖z1 j‖ ≤ 1 := by
    fin_cases j
    simp [z1]
  refine ⟨fftActiveRotSet_one, ?_, ?_⟩
  · have hle := succProbability_slotToCoeffFFTErrorGame_le (m := 1) (q := 257) ks
      (fun h => absurd h (by decide)) sLaw₁ rotErrLaw₁ Fin.elim0 (PMF.pure v16) (PMF.pure v16)
      (Δ_in := 16) (Δ_d := -1) (B_lo := 1) (B_hi := 1) (E_lo := 0) (E_hi := 0) (ε_diag := 0)
      (ε_target := 1 / 2) (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0) z1 z1
      hz1 hz1 (by norm_num [fftStageErr]) (by norm_num [fftStageErr]) (fun _ => 0) 0 0
      (fun h => absurd h (by decide))
      (by simpa [PMF.toOuterMeasure_pure_apply] using hv16)
      (by simpa [PMF.toOuterMeasure_pure_apply] using hv16)
    rw [ite_eq_right (by decide : ¬ 1 < 1)] at hle
    exact le_antisymm (by simpa using hle) zero_le
  · have heq := succProbability_slotToCoeffFFTErrorGame_eq_one (m := 1) (q := 257) ks
      (fun h => absurd h (by decide)) sLaw₁ rotErrLaw₁ Fin.elim0 (PMF.pure v16) (PMF.pure v16)
      (Δ_in := 16) (Δ_d := -1) (B_lo := 1) (B_hi := 1) (E_lo := 0) (E_hi := 0) (ε_diag := 0)
      (ε_target := 1 / 2) (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0)
      z1 z1 z1 z0 hz1 hz1 (by norm_num [fftStageErr]) ⟨0, by decide⟩ (by
        have hsum : ‖((slotToCoeffMat 1 false).mulVec (fun _ => (1 : ℂ)) +
            (slotToCoeffMat 1 true).mulVec (fun _ => (1 : ℂ))) ⟨0, by decide⟩ -
            ((slotToCoeffMat 1 false).mulVec (fun _ => (1 : ℂ)) +
              (slotToCoeffMat 1 true).mulVec (fun _ => (0 : ℂ))) ⟨0, by decide⟩‖ = 1 := by
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, slotToCoeffMat, Matrix.of_apply,
            add_sub_add_left_eq_sub]
          rw [show (Finset.univ : Finset (Fin (2 ^ 1 / 2))) = {⟨0, by decide⟩} by decide]
          simp [norm_root]
        dsimp only
        rw [show (fun k : Fin (2 ^ 1 / 2) => z1 ⟨Cslib.Radix.bitRev 0 k.val, by
              have := Cslib.Radix.bitRev_lt 0 k.val
              omega⟩) = fun _ => 1 from funext fun k => Fin.cases rfl (fun i => i.elim0) k,
          show (fun k : Fin (2 ^ 1 / 2) => z0 ⟨Cslib.Radix.bitRev 0 k.val, by
              have := Cslib.Radix.bitRev_lt 0 k.val
              omega⟩) = fun _ => 0 from funext fun k => Fin.cases rfl (fun i => i.elim0) k, hsum]
        norm_num [fftStageErr])
      (fun h => absurd h (by decide))
      (fun _ hv => (Set.mem_singleton_iff.mp (PMF.support_pure v16 ▸ hv)) ▸ hv16)
      (fun _ hv => (Set.mem_singleton_iff.mp (PMF.support_pure v16 ▸ hv)) ▸ hv16)
    simpa using heq

-- Witness W2b: `m = 1, hi = false` boundary for `coeffToSlotHalfFFTErrorGame` proving rotation-key
-- premises inactive (`Δ_d = -1`, arbitrary `rotErrLaw₁`), plus active `σ_ck = 0` via
-- `HasSubgaussianMGF.fun_zero`.
private example (sLaw₁ : PMF (Negacyclic (ZMod (2 ^ 50)) 2))
    (rotErrLaw₁ : {k : Fin (2 ^ 1 / 2) // k ∈ fftActiveRotSet 1} → PMF (Negacyclic ℤ 2)) :
    let ks : KeySwitchSpec := ⟨1, 50, 1⟩
    (coeffToSlotHalfFFTErrorGame (m := 1) (q := 2 ^ 50) false ks sLaw₁ rotErrLaw₁
      (witFftPolyLaw 1) Fin.elim0 (PMF.pure 0) (1000 * 2) 0 1).succProbability = 0 ∧
    (coeffToSlotHalfFFTErrorGame (m := 1) (q := 2 ^ 50) false ks sLaw₁
      (fun _k => (Probability.PMF.pi fun _ : Fin 2 => PMF.pure ()).map fun _ => 0)
      ((Probability.PMF.pi fun _ : Fin 2 => PMF.pure ()).map fun _ => 0)
      Fin.elim0 (PMF.pure 0) (1000 * 2) 0 1).succProbability ≤
      ((50 * 2 : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((1 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((0 : ℝ≥0) : ℝ) ^ 2))) := by
  intro ks
  refine ⟨?_, ?_⟩
  · have hle := succProbability_coeffToSlotHalfFFTErrorGame_le (m := 1) (q := 2 ^ 50)
      false ks (by norm_num [ks]) sLaw₁ rotErrLaw₁ (witFftPolyLaw 1) Fin.elim0
      (PMF.pure 0) (Δ_in := 1000) (Δ_d := -1) (B_msg := 0) (E_in := 0) (ε_diag := 0) (ε_target := 1)
      (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0) 0
      (fun h => absurd h (by decide))
      (fun _k => by
        simp only [halfCoeffs, map_zero, Negacyclic.coeffs_zero, Pi.zero_apply, Complex.ofReal_zero,
          norm_zero, mul_zero, zero_add]
        norm_num [ks, fftStageErr])
      (by norm_num [ks, fftStageErr]) (fun _ => 0) 0 0 (fun h => absurd h (by decide))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ hp i =>
        witFftPolyLaw_bd le_rfl hp i) (by simp)
    rw [ite_eq_right (by decide : ¬ 1 < 1)] at hle
    exact le_antisymm (by simpa using hle) zero_le
  · have hsg := succProbability_coeffToSlotHalfFFTErrorGame_le_of_subgaussian (m := 1) (q := 2 ^ 50)
      false ks (by norm_num [ks]) sLaw₁
      (fun _ : Unit => (0 : ℤ)) (fun _ _ => PMF.pure ()) 0
      (fun _ : Unit => (0 : ℤ)) (fun _ => PMF.pure ()) 0 (fun h => absurd h (by decide))
      (fun _ => by simpa only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using HasSubgaussianMGF.fun_zero)
      Fin.elim0 (PMF.pure 0) (Δ_in := 1000) (Δ_d := -1) (B_msg := 0) (E_in := 0) (ε_diag := 0)
      (ε_target := 1) (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0) 0
      (fun h => absurd h (by decide))
      (fun _k => by
        simp only [halfCoeffs, map_zero, Negacyclic.coeffs_zero, Pi.zero_apply, Complex.ofReal_zero,
          norm_zero, mul_zero, zero_add]
        norm_num [ks, fftStageErr])
      (by norm_num [ks, fftStageErr]) 0 (by simp)
    rw [ite_eq_right (by decide : ¬ 1 < 1)] at hsg
    have hzero : (Negacyclic.ofCoeffs fun _ : Fin 2 => (0 : ℤ)) = 0 := by
      ext i
      simp
    simpa [ks, hzero] using hsg

-- Witness W2c: `m = 1, hi = true` boundary for `coeffToSlotHalfFFTErrorGame` (`= 0` on
-- `msg = ![0, 1]` and exact `= 1` mismatch against `msg = 0`, verifying `-negacyclicX` preserves
-- the upper coefficient `c₁`).
private example (sLaw₁ : PMF (Negacyclic (ZMod (2 ^ 50)) 2))
    (rotErrLaw₁ : {k : Fin (2 ^ 1 / 2) // k ∈ fftActiveRotSet 1} → PMF (Negacyclic ℤ 2)) :
    let ks : KeySwitchSpec := ⟨1, 50, 1⟩
    let msgX : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
    let vX : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1000]
    (coeffToSlotHalfFFTErrorGame (m := 1) (q := 2 ^ 50) true ks sLaw₁ rotErrLaw₁
      (witFftPolyLaw 1) Fin.elim0 (PMF.pure vX) (1000 * 2) msgX (1 / 2)).succProbability = 0 ∧
    (coeffToSlotHalfFFTErrorGame (m := 1) (q := 2 ^ 50) true ks sLaw₁ rotErrLaw₁
      (witFftPolyLaw 1) Fin.elim0 (PMF.pure vX) (1000 * 2) 0 (1 / 2)).succProbability = 1 := by
  intro ks msgX vX
  have hvX_eq : vX = (1000 : ℤ) • msgX := by
    ext i
    fin_cases i <;> decide
  have hvX (j : Fin (2 ^ 1 / 2)) :
      ‖embedInt (pow_ne_zero 1 two_ne_zero) vX j -
        (1000 : ℂ) * embedInt (pow_ne_zero 1 two_ne_zero) msgX j‖ ≤ 0 := by
    rw [hvX_eq, map_zsmul, Pi.smul_apply, zsmul_eq_mul]
    simp
  have hhc : halfCoeffs (m := 1) true (mapPoly (Int.castRingHom ℝ) msgX) ⟨0, by decide⟩ = 1 := by
    simp [halfCoeffs, msgX]
  have hnwX : ∀ k : Fin (2 ^ 1 / 2), (1000 * (-1 : ℝ) ^ (1 - 1)) * ((2 ^ 1 : ℕ) : ℝ) *
      ‖halfCoeffs (m := 1) true (mapPoly (Int.castRingHom ℝ) msgX) k‖ +
      (2 * fftStageErr 1 ks.b ks.ℓ ks.noiseBound 1000 (-1) 0 0 0 (1 - 1) +
        ((2 ^ 1 : ℕ) : ℝ) * (ks.ℓ : ℝ) * ((2 ^ 1 : ℕ) : ℝ) * ((2 ^ ks.b - 1 : ℕ) : ℝ) *
          (ks.noiseBound : ℝ)) < ((2 ^ 50 : ℕ) : ℝ) / 2 := fun k => by
    fin_cases k
    rw [hhc, norm_one]
    norm_num [ks, fftStageErr]
  refine ⟨?_, ?_⟩
  · have hle := succProbability_coeffToSlotHalfFFTErrorGame_le (m := 1) (q := 2 ^ 50)
      true ks (by norm_num [ks]) sLaw₁ rotErrLaw₁ (witFftPolyLaw 1) Fin.elim0
      (PMF.pure vX) (Δ_in := 1000) (Δ_d := -1) (B_msg := 0) (E_in := 0) (ε_diag := 0)
      (ε_target := 1 / 2) (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0) msgX
      (fun h => absurd h (by decide)) hnwX (by norm_num [ks, fftStageErr]) (fun _ => 0) 0 0
      (fun h => absurd h (by decide))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ hp i =>
        witFftPolyLaw_bd le_rfl hp i)
      (by simpa [PMF.toOuterMeasure_pure_apply] using hvX)
    rw [ite_eq_right (by decide : ¬ 1 < 1)] at hle
    exact le_antisymm (by simpa using hle) zero_le
  · have heq := succProbability_coeffToSlotHalfFFTErrorGame_eq_one (m := 1) (q := 2 ^ 50)
      true ks (by norm_num [ks]) sLaw₁ rotErrLaw₁ (witFftPolyLaw 1) Fin.elim0
      (PMF.pure vX) (Δ_in := 1000) (Δ_d := -1) (B_msg := 0) (E_in := 0) (ε_diag := 0)
      (ε_target := 1 / 2) (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0) msgX 0
      (fun h => absurd h (by decide)) hnwX ⟨0, by decide⟩ (by
        dsimp only
        have hr0 : (⟨Cslib.Radix.bitRev 0 0, by decide⟩ : Fin (2 ^ 1 / 2)) = ⟨0, by decide⟩ := by
          decide
        have hhc0 : halfCoeffs (m := 1) true (mapPoly (Int.castRingHom ℝ) (0 : Negacyclic ℤ 2))
            ⟨0, by decide⟩ = 0 := by
          simp [halfCoeffs]
        rw [hr0, hhc, hhc0, sub_zero, norm_one]
        norm_num [ks, fftStageErr])
      (fun h => absurd h (by decide)) (fun _ hp i => witFftPolyLaw_bd le_rfl hp i)
      (fun _ hv => (Set.mem_singleton_iff.mp (PMF.support_pure vX ▸ hv)) ▸ hvX)
    simpa using heq

end Cslib.Crypto.RLWE.CKKS
