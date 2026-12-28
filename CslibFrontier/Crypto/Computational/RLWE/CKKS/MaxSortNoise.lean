/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.MaxSort
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for Homomorphic CKKS Max/Min/Abs and Bitonic Sort

Probabilistic approximate decoding-error companion to
`CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSort.lean`, reusing
`ckksWindowRelinKeyLaw`, `toOuterMeasure_relinWindow_bind_le`, `embedInt_encode_shift_sub_le`,
`embedInt_encode_add_real_le`, `real_shift_slot_eq`, `toOuterMeasure_polyOfCoeffLaw_mul_le`,
`toOuterMeasure_embed_poly_le`, `toOuterMeasure_shift_embed_bind_le`,
`toOuterMeasure_real_shift_bind_le`, `real_embed_shift_slot_eq`, and `norm_sub_triangle_of_lt`
from `CslibFrontier/Crypto/Computational/RLWE/CKKS/RelinWindowNoise.lean` together with
`Probability.PMF.piFin` (`CslibFrontier/Probability/IID.lean`) to analyze all four leveled
comparison and sorting protocols (background: [Batcher1968], [CheonKimKimSong2017],
[Hoeffding1963], [LeeLeeLeeKimNo2021], [Vershynin2018]):

1. **Absolute value (`ckksAbsDecodeErrorGame`)**: `1 + 3 * k` active relinearization levels
   `[ℓ + 1, ℓ + 1 + 3 * k]` and one input ciphertext `ct_x`, with gap-free `succProbability_*_le`,
   `_le_of_subgaussian`, and exact `= 1` shift failure `_shift_eq_one`.
2. **Compare-swap (`ckksCompareSwapDecodeErrorGame`)**: `1 + 3 * (k + 1)` active relinearization
   levels `[ℓ + 1, ℓ + 1 + 3 * (k + 1)]` and two independent encrypted inputs `(ct_a, ct_b)`,
   checking both the `min` and `max` output slots simultaneously.
3. **Tournament maximum (`ckksTournamentMaxDecodeErrorGame`)**: `BitonicSort.arity r = 2 ^ r`
   independent encrypted inputs via `Probability.PMF.piFin` and `r * (1 + 3 * (k + 1))` active
   relinearization levels (skipping key sampling at `r = 0`), targeting `Finset.univ.sup'`.
4. **Batcher bitonic sort (`ckksBitonicSortDecodeErrorGame`)**: `BitonicSort.arity r = 2 ^ r`
   independent encrypted inputs and `BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))` active
   relinearization levels (skipping key sampling at `r = 0`), checking every entry and slot
   against `BitonicSort.sort id r ascending`.

## Scope

* All bounds feed entrywise `ℓ_∞` tail events into the deterministic gap-free worst-case bounds
  `decrypt_ckksAbs_error_le`, `decrypt_ckksCompareSwap_error_le`,
  `decrypt_ckksTournamentMax_error_le`, and `decrypt_ckksBitonicSort_error_le`.
* Every game short-circuits `if m = 0 then PMF.pure false`, so no theorem takes a redundant
  `hm : 1 ≤ m` premise; non-vacuous premises are guarded on `m ≠ 0 →`.
* For `ckksTournamentMaxDecodeErrorGame` and `ckksBitonicSortDecodeErrorGame`, `r = 0` performs
  zero relinearizations, so `hs`, `hrlk`, `hsub_s`, `hsub_rlk`, and `hk₁` are additionally guarded
  on `r ≠ 0 →`.
* **Allowing `σ_* = 0`:** none of the `_le_of_subgaussian` theorems require positivity of the
  variance proxy parameters (`σ_* : ℝ≥0`); at `σ = 0`, Lean's division yields the valid trivial
  tail `2 * exp 0 = 2`.
* Concrete non-degenerate `m = 2` sub-Gaussian `< 1`, exact `= 1` shift-failure, and `r = 0`
  boundary witnesses live in `CslibFrontierTests.Crypto.CKKS` (`section MaxSortNoiseWitnesses`);
  this module retains only a fixture-free universal `m = 0` boundary witness.
* Variance-based error propagation, computational hardness assumptions, circular security,
  bootstrapping between layers, and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksAbsDecodeErrorGame`: decoding-error game for `ckksAbs`.
* `Cslib.Crypto.RLWE.CKKS.ckksCompareSwapDecodeErrorGame`: decoding-error game for
  `ckksCompareSwap` checking both `min` and `max` output slots.
* `Cslib.Crypto.RLWE.CKKS.ckksTournamentMaxDecodeErrorGame`: decoding-error game for
  `ckksTournamentMax`.
* `Cslib.Crypto.RLWE.CKKS.ckksBitonicSortDecodeErrorGame`: decoding-error game for
  `ckksBitonicSort`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksAbsDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksAbsDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksAbsDecodeErrorGame_shift_eq_one`: tail union bound,
  sub-Gaussian specialization, and exact `= 1` shift failure for `ckksAbs`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksCompareSwapDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksCompareSwapDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksCompareSwapDecodeErrorGame_shift_eq_one`:
  four-source tail union bound, sub-Gaussian specialization, and exact `= 1` shift failure for
  `ckksCompareSwap`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksTournamentMaxDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksTournamentMaxDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksTournamentMaxDecodeErrorGame_shift_eq_one`: tail
  union bound, sub-Gaussian specialization, and exact `= 1` shift failure for `ckksTournamentMax`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBitonicSortDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBitonicSortDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksBitonicSortDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` shift failure for `ckksBitonicSort`.

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], AFIPS Conference
  Proceedings, vol. 32, pp. 307–314, 1968.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624,
  pp. 409–437, Springer, 2017.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13–30, 1963.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], Advances in Cryptology – EUROCRYPT 2021, pp. 618–647, Springer,
  2021.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Shared Private Helpers -/

private theorem toOuterMeasure_ckksWindow_or_zero_bind_le {m : ℕ} (P : LeveledParams m)
    (ℓ numRlk : ℕ) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin numRlk → PMF (Negacyclic ℤ (2 ^ m)))
    (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → ((n : ℕ) → KeySwitchKey (2 ^ m) (P.q n) (P.ksLen n)) →
      PMF Bool)
    (δ_s err : ℝ≥0) (δ_rlk : Fin numRlk → ℝ≥0)
    (hs : numRlk ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk j)
    (hcong : ∀ s_key rlk₁ rlk₂,
      (∀ j, ℓ + 1 ≤ j → j ≤ ℓ + numRlk → rlk₁ j = rlk₂ j) →
      cont s_key rlk₁ = cont s_key rlk₂)
    (hgood : ∀ s_key rlk, (numRlk ≠ 0 → P.ValidRelinKeys s_key rlk) →
      (cont s_key rlk).toOuterMeasure ev ≤ err) :
    (secretLaw.bind fun s_key =>
      (if h0 : numRlk = 0 then
          PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
        else
          ckksWindowRelinKeyLaw P ℓ (numRlk - 1) s_key
            fun j => rlkErrLaw (j.cast (by omega))).bind fun rlk =>
      cont s_key rlk).toOuterMeasure ev ≤
      (((if numRlk = 0 then 0 else δ_s) + err +
        ∑ j : Fin numRlk, (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j : ℝ≥0) : ℝ≥0∞) := by
  by_cases h0 : numRlk = 0
  · subst h0
    simp only [↓reduceDIte, ↓reduceIte, zero_add, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, pmf_norm, PMF.pure_bind]
    exact Probability.PMF.toOuterMeasure_bind_le secretLaw _ _ fun s_key =>
      hgood s_key _ (fun h => absurd rfl h)
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    have hidx : numRlk - 1 + 1 = numRlk := by omega
    have hsum : ∑ j : Fin (numRlk - 1 + 1),
          (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk (j.cast hidx) =
        ∑ j : Fin numRlk, (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j :=
      Finset.sum_equiv (finCongr hidx) (by simp) (by simp)
    exact (toOuterMeasure_relinWindow_bind_le P secretLaw (fun j => rlkErrLaw (j.cast hidx)) ev
      cont δ_s err (fun j => δ_rlk (j.cast hidx)) (hs h0) (fun j => hrlk (j.cast hidx))
      (fun s_key rlk₁ rlk₂ h => hcong s_key rlk₁ rlk₂ fun j hlo hhi => h j hlo (by omega))
      fun s_key rlk hkeys => hgood s_key rlk (fun _ => hkeys)).trans_eq (by rw [hsum])

private theorem toOuterMeasure_piFin_bad_bind_le {α : Type*} {k : ℕ}
    (ps : Fin k → PMF α) (bad : Fin k → Set α) (δ : Fin k → ℝ≥0)
    (hbad : ∀ j, (ps j).toOuterMeasure (bad j) ≤ δ j)
    (ev : Set Bool) (cont : (Fin k → α) → PMF Bool) (err : ℝ≥0)
    (hgood : ∀ v, (∀ j, v j ∉ bad j) → (cont v).toOuterMeasure ev ≤ err) :
    ((Probability.PMF.piFin ps).bind cont).toOuterMeasure ev ≤
      ((err + ∑ j : Fin k, δ j : ℝ≥0) : ℝ≥0∞) := by
  refine (Probability.PMF.toOuterMeasure_bind_le_add (Probability.PMF.piFin ps) cont
    {v | ∃ j, v j ∈ bad j} ev err fun v _ hv => hgood v fun j hj => hv ⟨j, hj⟩).trans ?_
  have hu := (Probability.PMF.toOuterMeasure_piFin_exists_le ps bad).trans
    (Finset.sum_le_sum fun j _ => hbad j)
  exact (add_le_add hu le_rfl).trans_eq (by
    push_cast
    rw [add_comm])

private theorem piFin_update_shift_eq {m n : ℕ}
    (inErrLaws : Fin n → PMF (Negacyclic ℤ (2 ^ m))) (p₀ : Fin n) (shift : ℤ) :
    Probability.PMF.piFin
        (Function.update inErrLaws p₀ ((inErrLaws p₀).map (· + shift • 1))) =
      (Probability.PMF.piFin inErrLaws).map fun es p =>
        if p = p₀ then es p + shift • 1 else es p := by
  have hfn : Function.update inErrLaws p₀ ((inErrLaws p₀).map (· + shift • 1)) =
      fun p => (inErrLaws p).map fun e => if p = p₀ then e + shift • 1 else e := by
    funext p
    by_cases hp : p = p₀
    · subst hp
      simp
    · rw [Function.update_of_ne hp]
      simp only [hp, ↓reduceIte]
      exact (PMF.map_id _).symm
  rw [hfn, Probability.PMF.piFin_map]

private theorem norm_pure_true_le_zero {P : Prop} [Decidable P] (hno : ¬ P) :
    (PMF.pure (decide P)).toOuterMeasure {true} ≤ 0 := by
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
    hno, ↓reduceIte, le_rfl]

private theorem norm_pure_false_le_zero {P : Prop} [Decidable P] (hyes : P) :
    (PMF.pure (decide P)).toOuterMeasure {false} ≤ 0 := by
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not,
    hyes, not_true_eq_false, ↓reduceIte, le_rfl]

private theorem sum_fin_add_comm {m ℓ n : ℕ} (P : LeveledParams m) (δ : Fin (1 + n) → ℝ≥0) :
    ∑ j : Fin (n + 1), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ (j.cast (Nat.add_comm _ 1)) =
      ∑ j : Fin (1 + n), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ j :=
  Finset.sum_equiv (finCongr (Nat.add_comm _ 1)) (by simp) (by simp)

private theorem embedInt_encode_if_shift_le {m lvl r : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ)
    (es : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m))
    (p₀ : Fin (BitonicSort.arity r)) (shift : ℤ) {E_in : ℝ}
    (hes : ∀ p, ¬ ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) (es p) j‖ ≤ E_in)
    (p : Fin (BitonicSort.arity r)) (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero)
        (encode hm (P.Δ lvl) (fun t => (x p t : ℂ)) +
          (if p = p₀ then es p + shift • 1 else es p)) j -
      (P.Δ lvl : ℂ) *
        ((if p = p₀ then x p j + (shift : ℝ) / P.Δ lvl else x p j : ℝ) : ℂ)‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 + E_in := by
  by_cases hp : p = p₀
  · simpa only [hp, ↓reduceIte, real_shift_slot_eq] using
      embedInt_encode_shift_sub_le hm (P.Δ_pos lvl).ne' (fun t => (x p t : ℂ)) (es p)
        (shift • 1) (not_not.mp (hes p)) j
  · simpa only [hp, ↓reduceIte] using
      embedInt_encode_add_real_le hm P (x p) (es p) (not_not.mp (hes p)) j

private theorem toOuterMeasure_multiIn_window_le {m ℓ r numRlk : ℕ} (P : LeveledParams m)
    [NeZero (P.q (ℓ + numRlk))] (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin numRlk → PMF (Negacyclic ℤ (2 ^ m))) (ev : Set Bool) (E_in : ℝ)
    (body : Negacyclic ℤ (2 ^ m) → ((n : ℕ) → KeySwitchKey (2 ^ m) (P.q n) (P.ksLen n)) →
      (Fin (BitonicSort.arity r) → Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m)) →
      (Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)) → PMF Bool)
    (δ_s : ℝ≥0) (δ_in : Fin (BitonicSort.arity r) → ℝ≥0) (δ_rlk : Fin numRlk → ℝ≥0)
    (hs : numRlk ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : ∀ p, (inErrLaws p).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in p)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk j)
    (hcong : ∀ s_key rlk₁ rlk₂ masks es,
      (∀ j, ℓ + 1 ≤ j → j ≤ ℓ + numRlk → rlk₁ j = rlk₂ j) →
      body s_key rlk₁ masks es = body s_key rlk₂ masks es)
    (hgood : ∀ s_key rlk, (numRlk ≠ 0 → P.ValidRelinKeys s_key rlk) →
      ∀ masks (es : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)),
        (∀ p, es p ∉ {e | ¬ ∀ j : Fin (2 ^ m / 2),
          ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in}) →
        (body s_key rlk masks es).toOuterMeasure ev ≤ 0) :
    (secretLaw.bind fun s_key =>
      (if h0 : numRlk = 0 then
          PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
        else
          ckksWindowRelinKeyLaw P ℓ (numRlk - 1) s_key
            fun j => rlkErrLaw (j.cast (by omega))).bind fun rlk =>
      (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
        PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m))).bind fun masks =>
      (Probability.PMF.piFin inErrLaws).bind fun es => body s_key rlk masks es).toOuterMeasure ev ≤
      (((if numRlk = 0 then 0 else δ_s) + (∑ p, δ_in p) +
        ∑ j : Fin numRlk, (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j : ℝ≥0) : ℝ≥0∞) := by
  refine toOuterMeasure_ckksWindow_or_zero_bind_le P ℓ numRlk secretLaw rlkErrLaw ev
    (fun s_key rlk =>
      (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
        PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m))).bind fun masks =>
      (Probability.PMF.piFin inErrLaws).bind fun es => body s_key rlk masks es)
    δ_s (∑ p, δ_in p) δ_rlk hs hrlk
    (fun s_key rlk₁ rlk₂ h => by
      simp only [fun masks es => hcong s_key rlk₁ rlk₂ masks es h])
    fun s_key rlk hkeys => ?_
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun masks => ?_
  exact (toOuterMeasure_piFin_bad_bind_le inErrLaws
    (fun _ => {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in})
    δ_in hin ev (body s_key rlk masks) 0 fun es hes => hgood s_key rlk hkeys masks es hes).trans_eq
    (by simp)

private theorem toOuterMeasure_multiIn_window_shift_le {m ℓ r numRlk : ℕ} (P : LeveledParams m)
    [NeZero (P.q (ℓ + numRlk))] (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin numRlk → PMF (Negacyclic ℤ (2 ^ m)))
    (p₀ : Fin (BitonicSort.arity r)) (shift : ℤ) (E_in : ℝ)
    (body : Negacyclic ℤ (2 ^ m) → ((n : ℕ) → KeySwitchKey (2 ^ m) (P.q n) (P.ksLen n)) →
      (Fin (BitonicSort.arity r) → Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m)) →
      (Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)) → PMF Bool)
    (hs : numRlk ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hin : ∀ p, (inErrLaws p).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0)
    (hcong : ∀ s_key rlk₁ rlk₂ masks es,
      (∀ j, ℓ + 1 ≤ j → j ≤ ℓ + numRlk → rlk₁ j = rlk₂ j) →
      body s_key rlk₁ masks es = body s_key rlk₂ masks es)
    (hgood : ∀ s_key rlk, (numRlk ≠ 0 → P.ValidRelinKeys s_key rlk) →
      ∀ masks (es : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)),
        (∀ p, es p ∉ {e | ¬ ∀ j : Fin (2 ^ m / 2),
          ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in}) →
        (body s_key rlk masks fun p => if p = p₀ then es p + shift • 1 else es p).toOuterMeasure
          {false} ≤ 0) :
    (secretLaw.bind fun s_key =>
      (if h0 : numRlk = 0 then
          PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
        else
          ckksWindowRelinKeyLaw P ℓ (numRlk - 1) s_key
            fun j => rlkErrLaw (j.cast (by omega))).bind fun rlk =>
      (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
        PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m))).bind fun masks =>
      (Probability.PMF.piFin
        (Function.update inErrLaws p₀ ((inErrLaws p₀).map (· + shift • 1)))).bind fun es =>
        body s_key rlk masks es).toOuterMeasure {false} ≤ 0 := by
  refine (toOuterMeasure_ckksWindow_or_zero_bind_le P ℓ numRlk secretLaw rlkErrLaw {false}
    (fun s_key rlk =>
      (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
        PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m))).bind fun masks =>
      (Probability.PMF.piFin
        (Function.update inErrLaws p₀ ((inErrLaws p₀).map (· + shift • 1)))).bind fun es =>
        body s_key rlk masks es)
    0 0 (fun _ => 0) hs hrlk
    (fun s_key rlk₁ rlk₂ h => by
      simp only [fun masks es => hcong s_key rlk₁ rlk₂ masks es h])
    fun s_key rlk hkeys => ?_).trans_eq (by simp)
  simp only [piFin_update_shift_eq, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun masks => ?_
  exact (toOuterMeasure_piFin_bad_bind_le inErrLaws
    (fun _ => {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in})
    (fun _ => 0) hin {false}
    (fun es => body s_key rlk masks fun p => if p = p₀ then es p + shift • 1 else es p) 0
    fun es hes => hgood s_key rlk hkeys masks es hes).trans_eq (by simp)

private theorem multiIn_le {m ℓ r numRlk : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    [NeZero (P.q (ℓ + numRlk))] (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin numRlk → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) (E_in : ℝ)
    (bad : Negacyclic ℤ (2 ^ m) → ((n : ℕ) → KeySwitchKey (2 ^ m) (P.q n) (P.ksLen n)) →
      Vector (Ciphertext (2 ^ m) (P.q (ℓ + numRlk))) (BitonicSort.arity r) → Prop)
    [∀ s_key rlk cts, Decidable (bad s_key rlk cts)]
    (δ_s : ℝ≥0) (δ_in : Fin (BitonicSort.arity r) → ℝ≥0) (δ_rlk : Fin numRlk → ℝ≥0)
    (hs : numRlk ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : ∀ p, (inErrLaws p).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in p)
    (hrlk : numRlk ≠ 0 → ∀ j,
      (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk j)
    (hcong : ∀ s_key rlk₁ rlk₂ cts,
      (∀ j, ℓ + 1 ≤ j → j ≤ ℓ + numRlk → rlk₁ j = rlk₂ j) →
      (bad s_key rlk₁ cts ↔ bad s_key rlk₂ cts))
    (hnbad : ∀ s_key rlk, (numRlk ≠ 0 → P.ValidRelinKeys s_key rlk) →
      ∀ (masks : Fin (BitonicSort.arity r) → Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m))
        (es : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)),
        (∀ p, ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) (es p) j‖ ≤ E_in) →
        ¬ bad s_key rlk (Vector.ofFn fun p =>
          encrypt (castPoly (q := P.q (ℓ + numRlk)) s_key) (masks p)
            (encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ))) (es p))) :
    Game.succProbability
      (secretLaw.bind fun s_key =>
        (if h0 : numRlk = 0 then
            PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
          else
            ckksWindowRelinKeyLaw P ℓ (numRlk - 1) s_key
              fun j => rlkErrLaw (j.cast (by omega))).bind fun rlk =>
        (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
          PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m))).bind fun masks =>
        (Probability.PMF.piFin inErrLaws).bind fun es =>
          pure (decide (bad s_key rlk (Vector.ofFn fun p =>
            encrypt (castPoly (q := P.q (ℓ + numRlk)) s_key) (masks p)
              (encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ))) (es p))))) ≤
      (if numRlk = 0 then 0 else δ_s) + (∑ p, δ_in p) +
        ∑ j : Fin numRlk, (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine (toOuterMeasure_multiIn_window_le P secretLaw inErrLaws rlkErrLaw {true} E_in
    (fun s_key rlk masks es => pure (decide (bad s_key rlk (Vector.ofFn fun p =>
      encrypt (castPoly (q := P.q (ℓ + numRlk)) s_key) (masks p)
        (encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ))) (es p)))))
    δ_s δ_in δ_rlk hs hin (fun j => hrlk (fun h0 => Fin.elim0 (h0 ▸ j)) j)
    (fun s_key rlk₁ rlk₂ _ _ h => congrArg pure (decide_eq_decide.mpr (hcong s_key rlk₁ rlk₂ _ h)))
    fun s_key rlk hkeys masks es hes =>
      norm_pure_true_le_zero (hnbad s_key rlk hkeys masks es fun p => not_not.mp (hes p)))
    |>.trans_eq (by
      push_cast
      rfl)

private theorem multiIn_shift_eq_one {m ℓ r numRlk : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    [NeZero (P.q (ℓ + numRlk))] (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin numRlk → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ)
    (p₀ : Fin (BitonicSort.arity r)) (shift : ℤ) {E_in : ℝ}
    (bad : Negacyclic ℤ (2 ^ m) → ((n : ℕ) → KeySwitchKey (2 ^ m) (P.q n) (P.ksLen n)) →
      Vector (Ciphertext (2 ^ m) (P.q (ℓ + numRlk))) (BitonicSort.arity r) → Prop)
    [∀ s_key rlk cts, Decidable (bad s_key rlk cts)]
    (hs : numRlk ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hin : ∀ p, (inErrLaws p).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0)
    (hcong : ∀ s_key rlk₁ rlk₂ cts,
      (∀ j, ℓ + 1 ≤ j → j ≤ ℓ + numRlk → rlk₁ j = rlk₂ j) →
      (bad s_key rlk₁ cts ↔ bad s_key rlk₂ cts))
    (hbad : ∀ s_key rlk, (numRlk ≠ 0 → P.ValidRelinKeys s_key rlk) →
      ∀ (masks : Fin (BitonicSort.arity r) → Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m))
        (es : Fin (BitonicSort.arity r) → Negacyclic ℤ (2 ^ m)),
        (∀ p j,
          ‖embedInt (pow_ne_zero m two_ne_zero)
              (encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ)) +
                (if p = p₀ then es p + shift • 1 else es p)) j -
            (P.Δ (ℓ + numRlk) : ℂ) *
              ((if p = p₀ then x p j + (shift : ℝ) / P.Δ (ℓ + numRlk) else x p j : ℝ) : ℂ)‖ ≤
            ((2 ^ m : ℕ) : ℝ) / 2 + E_in) →
        bad s_key rlk (Vector.ofFn fun p =>
          encrypt (castPoly (q := P.q (ℓ + numRlk)) s_key) (masks p)
            (encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ)))
            (if p = p₀ then es p + shift • 1 else es p))) :
    Game.succProbability
      (secretLaw.bind fun s_key =>
        (if h0 : numRlk = 0 then
            PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
          else
            ckksWindowRelinKeyLaw P ℓ (numRlk - 1) s_key
              fun j => rlkErrLaw (j.cast (by omega))).bind fun rlk =>
        (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
          PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + numRlk))) (2 ^ m))).bind fun masks =>
        (Probability.PMF.piFin
          (Function.update inErrLaws p₀ ((inErrLaws p₀).map (· + shift • 1)))).bind fun es =>
          pure (decide (bad s_key rlk (Vector.ofFn fun p =>
            encrypt (castPoly (q := P.q (ℓ + numRlk)) s_key) (masks p)
              (encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ))) (es p))))) = 1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine toOuterMeasure_multiIn_window_shift_le P secretLaw inErrLaws rlkErrLaw p₀ shift E_in
    (fun s_key rlk masks es => pure (decide (bad s_key rlk (Vector.ofFn fun p =>
      encrypt (castPoly (q := P.q (ℓ + numRlk)) s_key) (masks p)
        (encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ))) (es p)))))
    hs hin hrlk
    (fun s_key rlk₁ rlk₂ _ _ h => congrArg pure (decide_eq_decide.mpr (hcong s_key rlk₁ rlk₂ _ h)))
    fun s_key rlk hkeys masks es hes => ?_
  exact norm_pure_false_le_zero
    (hbad s_key rlk hkeys masks es (embedInt_encode_if_shift_le hm P x es p₀ shift hes))

/-! ### 1. Homomorphic Absolute Value (`ckksAbsDecodeErrorGame`) -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksAbs`: returns `PMF.pure false` when
`m = 0`; otherwise samples `s_key`, `1 + 3 * k` relinearization keys on `[ℓ + 1, ℓ + 1 + 3 * k]`,
a uniform input mask, and `e_in`, encrypts `x`, runs `ckksAbs`, and returns `true` iff some slot
exceeds `ε_target` from `|x j|`. -/
@[expose] noncomputable def ckksAbsDecodeErrorGame {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (1 + 3 * k) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (ε_target : ℝ) : Game :=
  if hm0 : m = 0 then PMF.pure false
  else
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let _ : NeZero (P.q (ℓ + 1 + 3 * k)) := ⟨(P.q_pos _).ne'⟩
    do
      let s_key ← secretLaw
      let rlk ← ckksWindowRelinKeyLaw P ℓ (3 * k) s_key fun j =>
        rlkErrLaw (j.cast (Nat.add_comm _ 1))
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 1 + 3 * k))) (2 ^ m))
      let e_in ← inErrLaw
      let ct_x := encrypt (castPoly (q := P.q (ℓ + 1 + 3 * k)) s_key) a
        (encode hm (P.Δ (ℓ + 1 + 3 * k)) (fun j => (x j : ℂ))) e_in
      let ct_out := ckksAbs P rlk k ℓ ct_x
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key) ct_out j - ((|x j| : ℝ) : ℂ)‖))

/-- Tail union bound for `ckksAbsDecodeErrorGame` (`k = k₁ + k₂`), guarding all non-vacuous
premises on `m ≠ 0 →` and returning `0` when `m = 0`. -/
theorem succProbability_ckksAbsDecodeErrorGame_le {m k₁ k₂ ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (1 + 3 * (k₁ + k₂)) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in δ ε_target : ℝ}
    (hx : m ≠ 0 → ∀ j, |x j| ≤ 1)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ + ckksAbsErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hk₁ : m ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : m ≠ 0 →
      ckksAbsErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) ≤ ε_target)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (1 + 3 * (k₁ + k₂)) → ℝ≥0)
    (hs : m ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ j,
      (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk j) :
    (ckksAbsDecodeErrorGame P (k₁ + k₂) ℓ secretLaw inErrLaw rlkErrLaw x
      ε_target).succProbability ≤
      if m = 0 then 0
      else δ_s + δ_in +
        ∑ j : Fin (1 + 3 * (k₁ + k₂)), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j := by
  classical
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold ckksAbsDecodeErrorGame
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  let _ : NeZero (P.q (ℓ + 1 + 3 * (k₁ + k₂))) := ⟨(P.q_pos _).ne'⟩
  have hidx : 3 * (k₁ + k₂) + 1 = 1 + 3 * (k₁ + k₂) := Nat.add_comm _ 1
  have hsum := sum_fin_add_comm (ℓ := ℓ) P δ_rlk
  simp only [hm0, ↓reduceDIte, ↓reduceIte]
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw (fun j => rlkErrLaw (j.cast hidx))
    {true} _ δ_s δ_in (fun j => δ_rlk (j.cast hidx)) (hs hm0) (fun j => hrlk hm0 (j.cast hidx))
    (fun _ _ _ h => by
      simp only [fun ct => ckksAbs_congr_rlk P (k₁ + k₂) ℓ ct fun j hlo hhi =>
        h j hlo (by omega)])
    fun s_key rlk hkeys => ?_).trans_eq (by rw [hsum])
  simp only [pmf_norm]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add inErrLaw _
    {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in}
    {true} 0 fun e_in _ he_ok => ?_).trans
    (by simpa only [add_zero] using hin hm0)
  have hno : ¬ ∃ j : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksAbs P rlk (k₁ + k₂) ℓ
          (encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂))) s_key) a
            (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in))
        j - ((|x j| : ℝ) : ℂ)‖ := by
    rintro ⟨j, hj⟩
    have hdec := decrypt_ckksAbs_error_le P s_key rlk k₁ k₂ ℓ hkeys
      (encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂))) s_key) a
        (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in)
      (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂))) (fun r => (x r : ℂ)) + e_in)
      x (phase_encrypt _ _ _ _) (hx hm0)
      (embedInt_encode_add_real_le hm P x e_in (not_not.mp he_ok))
      (hnowrap hm0) (hk₁ hm0) j
    linarith [hbudget hm0]
  exact norm_pure_true_le_zero hno

/-- Independent sub-Gaussian specialization of `succProbability_ckksAbsDecodeErrorGame_le` across
distinct finite coordinate carriers, with zero positivity guards on `σ_*`. -/
theorem succProbability_ckksAbsDecodeErrorGame_le_of_subgaussian {m k₁ k₂ ℓ : ℕ}
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_in : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (1 + 3 * (k₁ + k₂)) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (x : Fin (2 ^ m / 2) → ℝ) {δ ε_target : ℝ}
    (hsub_s : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 →
      ∀ j i, HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk j i).toMeasure)
    (hx : m ≠ 0 → ∀ j, |x j| ≤ 1)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ + ckksAbsErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hk₁ : m ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : m ≠ 0 →
      ckksAbsErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) ≤ ε_target) :
    (ckksAbsDecodeErrorGame P (k₁ + k₂) ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun j => (Probability.PMF.pi (μ_rlk j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_target).succProbability ≤
      if m = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ j : Fin (1 + 3 * (k₁ + k₂)), P.ksLen (ℓ + 1 + j.val)) * 2 ^ m : ℕ) *
          Real.toNNReal
            (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksAbsDecodeErrorGame_le P _ _ _ x hx hnowrap hk₁ hbudget _ _ _
    (fun hm0 => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s hm0))
    (fun hm0 => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hm0))
    (fun hm0 j => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk j) σ_rlk P.kskBound
      (hsub_rlk hm0 j))).trans_eq ?_
  by_cases hm0 : m = 0 <;> simp only [hm0, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul,
    Nat.cast_sum]

/-- Exact `= 1` noise-shift failure for `ckksAbsDecodeErrorGame`: shifting `inErrLaw` by
`shift • 1` moves slot `r₀` to `x r₀ + shift / Δ`, forcing failure probability `1` against `|x r₀|`
whenever `|x' r₀|` separates past `ε_target`. -/
theorem succProbability_ckksAbsDecodeErrorGame_shift_eq_one {m k₁ k₂ ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (1 + 3 * (k₁ + k₂)) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : ℤ) (r₀ : Fin (2 ^ m / 2)) {E_in δ ε_target : ℝ}
    (hx' : ∀ j, |x j + (shift : ℝ) / P.Δ (ℓ + 1 + 3 * (k₁ + k₂))| ≤ 1)
    (hnowrap : P.Δ ℓ + ckksAbsErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hdev : ε_target + ckksAbsErr P (k₁ + k₂) ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) <
      ‖((|x r₀ + (shift : ℝ) / P.Δ (ℓ + 1 + 3 * (k₁ + k₂))| : ℝ) : ℂ) - ((|x r₀| : ℝ) : ℂ)‖)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hin : inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0) :
    (ckksAbsDecodeErrorGame P (k₁ + k₂) ℓ secretLaw
      (inErrLaw.map (· + shift • (1 : Negacyclic ℤ (2 ^ m)))) rlkErrLaw
      x ε_target).succProbability = 1 := by
  classical
  have hm : 1 ≤ m := one_le_of_fin_half r₀
  have hm0 : m ≠ 0 := by omega
  let _ : NeZero (P.q (ℓ + 1 + 3 * (k₁ + k₂))) := ⟨(P.q_pos _).ne'⟩
  have hidx : 3 * (k₁ + k₂) + 1 = 1 + 3 * (k₁ + k₂) := Nat.add_comm _ 1
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksAbsDecodeErrorGame
  simp only [hm0, ↓reduceDIte]
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw (fun j => rlkErrLaw (j.cast hidx))
    {false} _ 0 0 (fun _ => 0) hs (fun j => hrlk (j.cast hidx))
    (fun _ _ _ h => by
      simp only [fun ct => ckksAbs_congr_rlk P (k₁ + k₂) ℓ ct fun j hlo hhi =>
        h j hlo (by omega)])
    fun s_key rlk hkeys => ?_).trans_eq
    (by simp)
  simp only [pmf_norm]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    toOuterMeasure_real_shift_bind_le (lvl := ℓ + 1 + 3 * (k₁ + k₂)) hm P inErrLaw shift x hin
      (fun e_in => PMF.pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksAbs P rlk (k₁ + k₂) ℓ
            (encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂))) s_key) a
              (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in))
          j - ((|x j| : ℝ) : ℂ)‖)))
      fun e_in hE => norm_pure_false_le_zero ⟨r₀,
        norm_sub_triangle_of_lt
          (decrypt_ckksAbs_error_le P s_key rlk k₁ k₂ ℓ hkeys
            (encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂))) s_key) a
              (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂))) (fun r => (x r : ℂ))) e_in)
            (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂))) (fun r => (x r : ℂ)) + e_in)
            (fun j => x j + (shift : ℝ) / P.Δ (ℓ + 1 + 3 * (k₁ + k₂)))
            (phase_encrypt _ _ _ _) hx' hE hnowrap hk₁ r₀)
          (by simpa only [add_assoc] using hdev)⟩

/-! ### 2. Homomorphic Compare-Swap (`ckksCompareSwapDecodeErrorGame`) -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksCompareSwap`: returns `PMF.pure false`
when `m = 0`; otherwise samples `s_key`, `1 + 3 * (k + 1)` relinearization keys, independent masks
and errors for both inputs `(a, b)`, runs `ckksCompareSwap`, and returns `true` iff either the
`min` output or the `max` output deviates past `ε_target` in some slot. -/
@[expose] noncomputable def ckksCompareSwapDecodeErrorGame {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ)
    (secretLaw inErrLawA inErrLawB : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (1 + 3 * (k + 1)) → PMF (Negacyclic ℤ (2 ^ m)))
    (a b : Fin (2 ^ m / 2) → ℝ) (ε_target : ℝ) : Game :=
  if hm0 : m = 0 then PMF.pure false
  else
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let _ : NeZero (P.q (ℓ + 1 + 3 * (k + 1))) := ⟨(P.q_pos _).ne'⟩
    do
      let s_key ← secretLaw
      let rlk ← ckksWindowRelinKeyLaw P ℓ (3 * (k + 1)) s_key fun j =>
        rlkErrLaw (j.cast (Nat.add_comm _ 1))
      let mA ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k + 1)))) (2 ^ m))
      let e_a ← inErrLawA
      let mB ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + 1 + 3 * (k + 1)))) (2 ^ m))
      let e_b ← inErrLawB
      let ct_a := encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) s_key) mA
        (encode hm (P.Δ (ℓ + 1 + 3 * (k + 1))) (fun j => (a j : ℂ))) e_a
      let ct_b := encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) s_key) mB
        (encode hm (P.Δ (ℓ + 1 + 3 * (k + 1))) (fun j => (b j : ℂ))) e_b
      let res := ckksCompareSwap P rlk k ℓ ct_a ct_b
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
            (castPoly (q := P.q ℓ) s_key) res.1 j - ((min (a j) (b j) : ℝ) : ℂ)‖ ∨
          ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
            (castPoly (q := P.q ℓ) s_key) res.2 j - ((max (a j) (b j) : ℝ) : ℂ)‖))

/-- Four-source tail union bound for `ckksCompareSwapDecodeErrorGame` (`k = k₁ + k₂`), guarding
all non-vacuous premises on `m ≠ 0 →` and returning `0` when `m = 0`. -/
theorem succProbability_ckksCompareSwapDecodeErrorGame_le {m k₁ k₂ ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLawA inErrLawB : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (1 + 3 * (k₁ + k₂ + 1)) → PMF (Negacyclic ℤ (2 ^ m)))
    (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b δ ε_target : ℝ}
    (ha : m ≠ 0 → ∀ j, |a j| ≤ 1) (hb : m ≠ 0 → ∀ j, |b j| ≤ 1)
    (hab : m ≠ 0 → ∀ j, |a j - b j| ≤ 1)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ + ckksCompareSwapErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + E_a) (((2 ^ m : ℕ) : ℝ) / 2 + E_b) < (P.q ℓ : ℝ) / 2)
    (hk₁ : m ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : m ≠ 0 →
      ckksCompareSwapErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + E_a) (((2 ^ m : ℕ) : ℝ) / 2 + E_b) / P.Δ ℓ +
        (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))) ≤ ε_target)
    (δ_s δ_a δ_b : ℝ≥0) (δ_rlk : Fin (1 + 3 * (k₁ + k₂ + 1)) → ℝ≥0)
    (hs : m ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hinA : m ≠ 0 → inErrLawA.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_a} ≤ δ_a)
    (hinB : m ≠ 0 → inErrLawB.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_b} ≤ δ_b)
    (hrlk : m ≠ 0 → ∀ j,
      (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk j) :
    (ckksCompareSwapDecodeErrorGame P (k₁ + k₂) ℓ secretLaw inErrLawA inErrLawB rlkErrLaw a b
      ε_target).succProbability ≤
      if m = 0 then 0
      else δ_s + δ_a + δ_b +
        ∑ j : Fin (1 + 3 * (k₁ + k₂ + 1)), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j := by
  classical
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold ckksCompareSwapDecodeErrorGame
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  let _ : NeZero (P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) := ⟨(P.q_pos _).ne'⟩
  have hidx : 3 * (k₁ + k₂ + 1) + 1 = 1 + 3 * (k₁ + k₂ + 1) := Nat.add_comm _ 1
  have hsum := sum_fin_add_comm (ℓ := ℓ) P δ_rlk
  simp only [hm0, ↓reduceDIte, ↓reduceIte]
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw (fun j => rlkErrLaw (j.cast hidx))
    {true} _ δ_s (δ_a + δ_b) (fun j => δ_rlk (j.cast hidx)) (hs hm0)
    (fun j => hrlk hm0 (j.cast hidx))
    (fun _ _ _ h => by
      simp only [fun ct_a ct_b => ckksCompareSwap_congr_rlk P (k₁ + k₂) ℓ ct_a ct_b fun j hlo hhi =>
        h j hlo (by omega)])
    fun s_key rlk hkeys => ?_).trans_eq
    (by
      rw [hsum]
      push_cast
      ring)
  simp only [pmf_norm]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun mA => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add inErrLawA _
    {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_a}
    {true} (δ_b : ℝ≥0∞) fun e_a _ hea => ?_).trans
    (add_le_add (hinA hm0) le_rfl)
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun mB => ?_
  refine (Probability.PMF.toOuterMeasure_bind_le_add inErrLawB _
    {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_b}
    {true} 0 fun e_b _ heb => ?_).trans
    (by simpa only [add_zero] using hinB hm0)
  let ctA := encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) s_key) mA
    (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) (fun r => (a r : ℂ))) e_a
  let ctB := encrypt (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) s_key) mB
    (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) (fun r => (b r : ℂ))) e_b
  refine norm_pure_true_le_zero ?_
  rintro ⟨j, hj⟩
  have hdec := decrypt_ckksCompareSwap_error_le P s_key rlk k₁ k₂ ℓ hkeys ctA ctB
    (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) (fun r => (a r : ℂ)) + e_a)
    (encode hm (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))) (fun r => (b r : ℂ)) + e_b)
    a b (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) (ha hm0) (hb hm0) (hab hm0)
    (embedInt_encode_add_real_le hm P a e_a (not_not.mp hea))
    (embedInt_encode_add_real_le hm P b e_b (not_not.mp heb)) (hnowrap hm0) (hk₁ hm0) j
  rcases hj with hj | hj <;> linarith [hbudget hm0, hdec.1, hdec.2]

/-- Independent sub-Gaussian specialization of `succProbability_ckksCompareSwapDecodeErrorGame_le`
across four distinct finite coordinate carriers, with zero positivity guards on `σ_*`. -/
theorem succProbability_ckksCompareSwapDecodeErrorGame_le_of_subgaussian {m k₁ k₂ ℓ : ℕ}
    (P : LeveledParams m) {Ω_s Ω_a Ω_b Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_a B_b : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_a : Ω_a → ℤ) (μ_a : Fin (2 ^ m) → PMF Ω_a) (σ_a : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : Fin (2 ^ m) → PMF Ω_b) (σ_b : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (1 + 3 * (k₁ + k₂ + 1)) → Fin (2 ^ m) → PMF Ω_rlk)
    (σ_rlk : ℝ≥0) (a b : Fin (2 ^ m / 2) → ℝ) {δ ε_target : ℝ}
    (hsub_s : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_a : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_a y : ℝ)) (σ_a ^ 2) (μ_a i).toMeasure)
    (hsub_b : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_b y : ℝ)) (σ_b ^ 2) (μ_b i).toMeasure)
    (hsub_rlk : m ≠ 0 →
      ∀ j i, HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk j i).toMeasure)
    (ha : m ≠ 0 → ∀ j, |a j| ≤ 1) (hb : m ≠ 0 → ∀ j, |b j| ≤ 1)
    (hab : m ≠ 0 → ∀ j, |a j - b j| ≤ 1)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ + ckksCompareSwapErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_a : ℝ))
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_b : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hk₁ : m ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : m ≠ 0 →
      ckksCompareSwapErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_a : ℝ))
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_b : ℝ)) / P.Δ ℓ +
        (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))) ≤ ε_target) :
    (ckksCompareSwapDecodeErrorGame P (k₁ + k₂) ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun i => val_a (ω i))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun i => val_b (ω i))
      (fun j => (Probability.PMF.pi (μ_rlk j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      a b ε_target).succProbability ≤
      if m = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))) +
        ((∑ j : Fin (1 + 3 * (k₁ + k₂ + 1)), P.ksLen (ℓ + 1 + j.val)) * 2 ^ m : ℕ) *
          Real.toNNReal
            (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksCompareSwapDecodeErrorGame_le P _ _ _ _ a b ha hb hab hnowrap hk₁
    hbudget _ _ _ _
    (fun hm0 => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s hm0))
    (fun hm0 => toOuterMeasure_embed_poly_le μ_a val_a σ_a (hsub_a hm0))
    (fun hm0 => toOuterMeasure_embed_poly_le μ_b val_b σ_b (hsub_b hm0))
    (fun hm0 j => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk j) σ_rlk P.kskBound
      (hsub_rlk hm0 j))).trans_eq ?_
  by_cases hm0 : m = 0 <;> simp only [hm0, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul,
    Nat.cast_sum]

/-- Exact `= 1` noise-shift failure for `ckksCompareSwapDecodeErrorGame`: shifting `inErrLawA` by
`shift • 1` moves `a r₀` to `a' r₀ := a r₀ + shift / Δ`, forcing failure probability `1` whenever
either `min (a' r₀) (b r₀)` or `max (a' r₀) (b r₀)` separates past `ε_target`. -/
theorem succProbability_ckksCompareSwapDecodeErrorGame_shift_eq_one {m k₁ k₂ ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLawA inErrLawB : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (1 + 3 * (k₁ + k₂ + 1)) → PMF (Negacyclic ℤ (2 ^ m)))
    (a b : Fin (2 ^ m / 2) → ℝ) (shift : ℤ) (r₀ : Fin (2 ^ m / 2)) {E_a E_b δ ε_target : ℝ}
    (ha' : ∀ j, |a j + (shift : ℝ) / P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))| ≤ 1)
    (hb : ∀ j, |b j| ≤ 1)
    (hab' : ∀ j, |a j + (shift : ℝ) / P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1)) - b j| ≤ 1)
    (hnowrap : P.Δ ℓ + ckksCompareSwapErr P (k₁ + k₂) ℓ
      (((2 ^ m : ℕ) : ℝ) / 2 + E_a) (((2 ^ m : ℕ) : ℝ) / 2 + E_b) < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hdev :
      let a' := a r₀ + (shift : ℝ) / P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1))
      let err := ckksCompareSwapErr P (k₁ + k₂) ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + E_a) (((2 ^ m : ℕ) : ℝ) / 2 + E_b) / P.Δ ℓ +
        (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))
      ε_target + err < ‖((min a' (b r₀) : ℝ) : ℂ) - ((min (a r₀) (b r₀) : ℝ) : ℂ)‖ ∨
        ε_target + err < ‖((max a' (b r₀) : ℝ) : ℂ) - ((max (a r₀) (b r₀) : ℝ) : ℂ)‖)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hinA : inErrLawA.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_a} ≤ 0)
    (hinB : inErrLawB.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_b} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0) :
    (ckksCompareSwapDecodeErrorGame P (k₁ + k₂) ℓ secretLaw
      (inErrLawA.map (· + shift • (1 : Negacyclic ℤ (2 ^ m)))) inErrLawB rlkErrLaw
      a b ε_target).succProbability = 1 := by
  classical
  have hm : 1 ≤ m := one_le_of_fin_half r₀
  have hm0 : m ≠ 0 := by omega
  let lvl := ℓ + 1 + 3 * (k₁ + k₂ + 1)
  let _ : NeZero (P.q lvl) := ⟨(P.q_pos _).ne'⟩
  have hidx : 3 * (k₁ + k₂ + 1) + 1 = 1 + 3 * (k₁ + k₂ + 1) := Nat.add_comm _ 1
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksCompareSwapDecodeErrorGame
  simp only [hm0, ↓reduceDIte]
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw (fun j => rlkErrLaw (j.cast hidx))
    {false} _ 0 0 (fun _ => 0) hs (fun j => hrlk (j.cast hidx))
    (fun _ _ _ h => by
      simp only [fun ct_a ct_b => ckksCompareSwap_congr_rlk P (k₁ + k₂) ℓ ct_a ct_b fun j hlo hhi =>
        h j hlo (by omega)])
    fun s_key rlk hkeys => ?_).trans_eq
    (by simp)
  simp only [pmf_norm]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun mA =>
    toOuterMeasure_real_shift_bind_le (lvl := lvl) hm P inErrLawA shift a hinA
      (fun e_a => do
        let mB ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q lvl)) (2 ^ m))
        let e_b ← inErrLawB
        let res := ckksCompareSwap P rlk (k₁ + k₂) ℓ
          (encrypt (castPoly (q := P.q lvl) s_key) mA
            (encode hm (P.Δ lvl) (fun r => (a r : ℂ))) e_a)
          (encrypt (castPoly (q := P.q lvl) s_key) mB
            (encode hm (P.Δ lvl) (fun r => (b r : ℂ))) e_b)
        pure (decide (∃ j : Fin (2 ^ m / 2),
          ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
              res.1 j - ((min (a j) (b j) : ℝ) : ℂ)‖ ∨
            ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
              res.2 j - ((max (a j) (b j) : ℝ) : ℂ)‖)))
      fun e_a hEa => Probability.PMF.toOuterMeasure_bind_le _ _ _ fun mB =>
      (Probability.PMF.toOuterMeasure_bind_le_add inErrLawB _
        {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_b}
        {false} 0 fun e_b _ heb => ?_).trans
        (by simpa only [add_zero] using hinB)
  let ctA := encrypt (castPoly (q := P.q lvl) s_key) mA
    (encode hm (P.Δ lvl) (fun r => (a r : ℂ))) e_a
  let ctB := encrypt (castPoly (q := P.q lvl) s_key) mB
    (encode hm (P.Δ lvl) (fun r => (b r : ℂ))) e_b
  have hdec := decrypt_ckksCompareSwap_error_le P s_key rlk k₁ k₂ ℓ hkeys ctA ctB
    (encode hm (P.Δ lvl) (fun r => (a r : ℂ)) + e_a)
    (encode hm (P.Δ lvl) (fun r => (b r : ℂ)) + e_b)
    (fun j => a j + (shift : ℝ) / P.Δ lvl) b
    (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) ha' hb hab' hEa
    (embedInt_encode_add_real_le hm P b e_b (not_not.mp heb)) hnowrap hk₁ r₀
  refine norm_pure_false_le_zero ⟨r₀, ?_⟩
  rcases hdev with hmn | hmx
  · exact Or.inl (norm_sub_triangle_of_lt hdec.1 hmn)
  · exact Or.inr (norm_sub_triangle_of_lt hdec.2 hmx)

/-! ### 3. Depth-`r` Tournament Maximum (`ckksTournamentMaxDecodeErrorGame`) -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksTournamentMax` over
`BitonicSort.arity r = 2 ^ r` independent encrypted inputs via `Probability.PMF.piFin`: returns
`PMF.pure false` when `m = 0`, and skips relinearization-key sampling when `r = 0`. -/
@[expose] noncomputable def ckksTournamentMaxDecodeErrorGame {m : ℕ} (P : LeveledParams m)
    (k ℓ r : ℕ) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r * (1 + 3 * (k + 1))) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) (ε_target : ℝ) : Game :=
  if hm0 : m = 0 then PMF.pure false
  else
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let lvl := ℓ + r * (1 + 3 * (k + 1))
    let _ : NeZero (P.q lvl) := ⟨(P.q_pos lvl).ne'⟩
    secretLaw.bind fun s_key =>
      (if hr : r * (1 + 3 * (k + 1)) = 0 then
          PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
        else
          ckksWindowRelinKeyLaw P ℓ (r * (1 + 3 * (k + 1)) - 1) s_key fun j =>
            rlkErrLaw (j.cast (by omega))).bind fun rlk =>
      (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
        PMF.uniformOfFintype (Negacyclic (ZMod (P.q lvl)) (2 ^ m))).bind fun masks =>
      (Probability.PMF.piFin inErrLaws).bind fun es =>
      let cts := Vector.ofFn fun p =>
        encrypt (castPoly (q := P.q lvl) s_key) (masks p)
          (encode hm (P.Δ lvl) (fun j => (x p j : ℂ))) (es p)
      let ct_out := ckksTournamentMax P rlk k ℓ r cts
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key) ct_out j -
          ((Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩⟩)
            (fun p => x p j) : ℝ) : ℂ)‖))

/-- Tail union bound for `ckksTournamentMaxDecodeErrorGame` (`k = k₁ + k₂`), guarding `hx`,
`hnowrap`, `hbudget`, `hin` on `m ≠ 0 →` and `hk₁`, `hs`, `hrlk` on `m ≠ 0 → r ≠ 0 →`. -/
theorem succProbability_ckksTournamentMaxDecodeErrorGame_le {m k₁ k₂ ℓ r : ℕ} (P : LeveledParams m)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r * (1 + 3 * (k₁ + k₂ + 1))) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {E_in δ ε_target : ℝ}
    (hx : m ≠ 0 → ∀ p j, |x p j| ≤ 1 / 2)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ * (1 / 2) + ckksTournamentMaxErr P (k₁ + k₂) ℓ r (((2 ^ m : ℕ) : ℝ) / 2 + E_in) <
        (P.q ℓ : ℝ) / 2)
    (hk₁ : m ≠ 0 → r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : m ≠ 0 →
      ckksTournamentMaxErr P (k₁ + k₂) ℓ r (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (r : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))) ≤ ε_target)
    (δ_s : ℝ≥0) (δ_in : Fin (BitonicSort.arity r) → ℝ≥0)
    (δ_rlk : Fin (r * (1 + 3 * (k₁ + k₂ + 1))) → ℝ≥0)
    (hs : m ≠ 0 → r ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → ∀ p, (inErrLaws p).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in p)
    (hrlk : m ≠ 0 → r ≠ 0 → ∀ j,
      (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk j) :
    (ckksTournamentMaxDecodeErrorGame P (k₁ + k₂) ℓ r secretLaw inErrLaws rlkErrLaw x
      ε_target).succProbability ≤
      if m = 0 then 0
      else (if r = 0 then 0 else δ_s) + (∑ p, δ_in p) +
        ∑ j : Fin (r * (1 + 3 * (k₁ + k₂ + 1))), (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j := by
  unfold ckksTournamentMaxDecodeErrorGame
  by_cases hm0 : m = 0
  · simp [hm0, Game.succProbability_pure_false]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  let _ : NeZero (P.q (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) := ⟨(P.q_pos _).ne'⟩
  have hne : r * (1 + 3 * (k₁ + k₂ + 1)) ≠ 0 ↔ r ≠ 0 := by simp
  let neR : (Finset.univ : Finset (Fin (BitonicSort.arity r))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩⟩
  simp only [hm0, ↓reduceDIte, ↓reduceIte]
  refine (multiIn_le hm P secretLaw inErrLaws rlkErrLaw x E_in
    (fun s_key rlk cts => ∃ j : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksTournamentMax P rlk (k₁ + k₂) ℓ r cts) j -
        ((Finset.univ.sup' neR (fun p => x p j) : ℝ) : ℂ)‖)
    δ_s δ_in δ_rlk (fun h => hs hm0 (hne.mp h)) (hin hm0)
    (fun h => hrlk hm0 (hne.mp h))
    (fun _ _ _ cts h => by simp only [ckksTournamentMax_congr_rlk P (k₁ + k₂) ℓ r cts h])
    fun s_key rlk hkeys masks es hes => ?_).trans_eq (by by_cases hr : r = 0 <;> simp [hr])
  rintro ⟨j, hj⟩
  have hdec := decrypt_ckksTournamentMax_error_le P s_key rlk k₁ k₂ ℓ r
    (fun hr => hkeys (hne.mpr hr))
    (Vector.ofFn fun p => encrypt
      (castPoly (q := P.q (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) s_key) (masks p)
      (encode hm (P.Δ (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) (fun t => (x p t : ℂ))) (es p))
    (fun p => encode hm (P.Δ (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) (fun t => (x p t : ℂ)) + es p) x
    (fun p => (congrArg (Ciphertext.phase (castPoly s_key)) (Vector.getElem_ofFn p.isLt)).trans
      (phase_encrypt _ _ _ _)) (hx hm0)
    (fun p => embedInt_encode_add_real_le hm P (x p) (es p) (hes p))
    (hnowrap hm0) (hk₁ hm0) j
  linarith [hbudget hm0]

/-- Independent sub-Gaussian specialization of `succProbability_ckksTournamentMaxDecodeErrorGame_le`
with zero positivity guards on `σ_*`. -/
theorem succProbability_ckksTournamentMaxDecodeErrorGame_le_of_subgaussian {m k₁ k₂ ℓ r : ℕ}
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_in : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (BitonicSort.arity r) → Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ)
    (μ_rlk : Fin (r * (1 + 3 * (k₁ + k₂ + 1))) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {δ ε_target : ℝ}
    (hsub_s : m ≠ 0 → r ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 →
      ∀ p i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in p i).toMeasure)
    (hsub_rlk : m ≠ 0 → r ≠ 0 →
      ∀ j i, HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk j i).toMeasure)
    (hx : m ≠ 0 → ∀ p j, |x p j| ≤ 1 / 2)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ * (1 / 2) + ckksTournamentMaxErr P (k₁ + k₂) ℓ r
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hk₁ : m ≠ 0 → r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : m ≠ 0 →
      ckksTournamentMaxErr P (k₁ + k₂) ℓ r
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        (r : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))) ≤ ε_target) :
    (ckksTournamentMaxDecodeErrorGame P (k₁ + k₂) ℓ r
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      (fun p => (Probability.PMF.pi (μ_in p)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun j => (Probability.PMF.pi (μ_rlk j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_target).succProbability ≤
      if m = 0 then 0
      else
        (if r = 0 then 0 else (2 ^ m : ℕ) *
          Real.toNNReal
            (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        (BitonicSort.arity r * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ j : Fin (r * (1 + 3 * (k₁ + k₂ + 1))), P.ksLen (ℓ + 1 + j.val)) * 2 ^ m : ℕ) *
          Real.toNNReal
            (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksTournamentMaxDecodeErrorGame_le P _ _ _ x hx hnowrap hk₁ hbudget _ _ _
    (fun hm0 hr0 => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound
      (hsub_s hm0 hr0))
    (fun hm0 p => toOuterMeasure_embed_poly_le (μ_in p) val_in σ_in (hsub_in hm0 p))
    (fun hm0 hr0 j => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk j) σ_rlk P.kskBound
      (hsub_rlk hm0 hr0 j))).trans_eq ?_
  by_cases hm0 : m = 0 <;> simp only [hm0, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` noise-shift failure for `ckksTournamentMaxDecodeErrorGame`: shifting input `p₀`'s
error law by `shift • 1` forces failure probability `1` against the unshifted `Finset.univ.sup'` at
slot `r₀` whenever the shifted maximum separates past `ε_target`. -/
theorem succProbability_ckksTournamentMaxDecodeErrorGame_shift_eq_one {m k₁ k₂ ℓ r : ℕ}
    (P : LeveledParams m) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r * (1 + 3 * (k₁ + k₂ + 1))) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ)
    (p₀ : Fin (BitonicSort.arity r)) (shift : ℤ) (r₀ : Fin (2 ^ m / 2)) {E_in δ ε_target : ℝ}
    (hx' : ∀ p j,
      |(if p = p₀ then x p j + (shift : ℝ) / P.Δ (ℓ + r * (1 + 3 * (k₁ + k₂ + 1))) else x p j)| ≤
        1 / 2)
    (hnowrap : P.Δ ℓ * (1 / 2) +
      ckksTournamentMaxErr P (k₁ + k₂) ℓ r (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hk₁ : r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hdev :
      let x' : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ := fun p j =>
        if p = p₀ then x p j + (shift : ℝ) / P.Δ (ℓ + r * (1 + 3 * (k₁ + k₂ + 1))) else x p j
      let neR : (Finset.univ : Finset (Fin (BitonicSort.arity r))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩⟩
      ε_target + (ckksTournamentMaxErr P (k₁ + k₂) ℓ r (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (r : ℝ) * ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))))) <
        ‖((Finset.univ.sup' neR (fun p => x' p r₀) : ℝ) : ℂ) -
          ((Finset.univ.sup' neR (fun p => x p r₀) : ℝ) : ℂ)‖)
    (hs : r ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hin : ∀ p, (inErrLaws p).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0) :
    (ckksTournamentMaxDecodeErrorGame P (k₁ + k₂) ℓ r secretLaw
      (Function.update inErrLaws p₀ ((inErrLaws p₀).map (· + shift • 1))) rlkErrLaw
      x ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := one_le_of_fin_half r₀
  have hm0 : m ≠ 0 := by omega
  let _ : NeZero (P.q (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) := ⟨(P.q_pos _).ne'⟩
  have hne : r * (1 + 3 * (k₁ + k₂ + 1)) ≠ 0 ↔ r ≠ 0 := by simp
  let neR : (Finset.univ : Finset (Fin (BitonicSort.arity r))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩⟩
  unfold ckksTournamentMaxDecodeErrorGame
  simp only [hm0, ↓reduceDIte]
  refine multiIn_shift_eq_one hm P secretLaw inErrLaws rlkErrLaw x p₀ shift
    (fun s_key rlk cts => ∃ j : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksTournamentMax P rlk (k₁ + k₂) ℓ r cts) j -
        ((Finset.univ.sup' neR (fun p => x p j) : ℝ) : ℂ)‖)
    (fun h => hs (hne.mp h)) hin hrlk
    (fun _ _ _ cts h => by simp only [ckksTournamentMax_congr_rlk P (k₁ + k₂) ℓ r cts h])
    fun s_key rlk hkeys masks es hes => ?_
  let x' : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ := fun p j =>
    if p = p₀ then x p j + (shift : ℝ) / P.Δ (ℓ + r * (1 + 3 * (k₁ + k₂ + 1))) else x p j
  have hdec := decrypt_ckksTournamentMax_error_le P s_key rlk k₁ k₂ ℓ r
    (fun hr => hkeys (hne.mpr hr))
    (Vector.ofFn fun p => encrypt
      (castPoly (q := P.q (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) s_key) (masks p)
      (encode hm (P.Δ (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) (fun t => (x p t : ℂ)))
      (if p = p₀ then es p + shift • 1 else es p))
    (fun p => encode hm (P.Δ (ℓ + r * (1 + 3 * (k₁ + k₂ + 1)))) (fun t => (x p t : ℂ)) +
      (if p = p₀ then es p + shift • 1 else es p)) x'
    (fun p => (congrArg (Ciphertext.phase (castPoly s_key)) (Vector.getElem_ofFn p.isLt)).trans
      (phase_encrypt _ _ _ _)) hx' hes hnowrap hk₁ r₀
  exact ⟨r₀, norm_sub_triangle_of_lt hdec hdev⟩

/-! ### 4. Batcher's Bitonic Sort (`ckksBitonicSortDecodeErrorGame`) -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksBitonicSort` over
`BitonicSort.arity r = 2 ^ r` independent encrypted inputs via `Probability.PMF.piFin`: returns
`PMF.pure false` when `m = 0`, and skips relinearization-key sampling when `r = 0`. -/
@[expose] noncomputable def ckksBitonicSortDecodeErrorGame {m : ℕ} (P : LeveledParams m)
    (k ℓ r : ℕ) (ascending : Bool) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))) →
      PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) (ε_target : ℝ) : Game :=
  if hm0 : m = 0 then PMF.pure false
  else
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let numRlk := BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))
    let lvl := ℓ + numRlk
    let _ : NeZero (P.q lvl) := ⟨(P.q_pos lvl).ne'⟩
    secretLaw.bind fun s_key =>
      (if hr : numRlk = 0 then
          PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
        else
          ckksWindowRelinKeyLaw P ℓ (numRlk - 1) s_key fun j => rlkErrLaw (j.cast (by omega))).bind
      fun rlk =>
      (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
        PMF.uniformOfFintype (Negacyclic (ZMod (P.q lvl)) (2 ^ m))).bind fun masks =>
      (Probability.PMF.piFin inErrLaws).bind fun es =>
      let cts := Vector.ofFn fun p =>
        encrypt (castPoly (q := P.q lvl) s_key) (masks p)
          (encode hm (P.Δ lvl) (fun j => (x p j : ℂ))) (es p)
      let out := ckksBitonicSort P rlk k ℓ r ascending cts
      pure (decide (∃ i : Fin (BitonicSort.arity r), ∃ j : Fin (2 ^ m / 2),
        ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key) (out.get i) j -
          ((BitonicSort.sort id r ascending (fun p => x p j) i : ℝ) : ℂ)‖))

private theorem numBitonicLayers_mul_ne_zero_iff (r c : ℕ) :
    BitonicSort.numBitonicLayers r * (1 + 3 * (c + 1)) ≠ 0 ↔ r ≠ 0 := by
  have hL : BitonicSort.numBitonicLayers r ≠ 0 ↔ r ≠ 0 := by
    have h2 := BitonicSort.two_mul_numBitonicLayers r
    constructor
    · intro h hr
      subst hr
      simp only [zero_mul] at h2
      exact h h2
    · intro hr h0
      rw [h0, mul_zero] at h2
      exact Nat.mul_ne_zero hr (Nat.succ_ne_zero r) h2.symm
  simp [hL]

/-- Tail union bound for `ckksBitonicSortDecodeErrorGame` (`k = k₁ + k₂`), guarding `hx`,
`hnowrap`, `hbudget`, `hin` on `m ≠ 0 →` and `hk₁`, `hs`, `hrlk` on `m ≠ 0 → r ≠ 0 →`. -/
theorem succProbability_ckksBitonicSortDecodeErrorGame_le {m k₁ k₂ ℓ r : ℕ} (P : LeveledParams m)
    (ascending : Bool) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))) →
      PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {E_in δ ε_target : ℝ}
    (hx : m ≠ 0 → ∀ p j, |x p j| ≤ 1 / 2)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ * (1 / 2) + ckksBitonicSortErr P (k₁ + k₂) ℓ r (((2 ^ m : ℕ) : ℝ) / 2 + E_in) <
        (P.q ℓ : ℝ) / 2)
    (hk₁ : m ≠ 0 → r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : m ≠ 0 →
      ckksBitonicSortErr P (k₁ + k₂) ℓ r (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (BitonicSort.numBitonicLayers r : ℝ) *
          ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))) ≤ ε_target)
    (δ_s : ℝ≥0) (δ_in : Fin (BitonicSort.arity r) → ℝ≥0)
    (δ_rlk : Fin (BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))) → ℝ≥0)
    (hs : m ≠ 0 → r ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → ∀ p, (inErrLaws p).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in p)
    (hrlk : m ≠ 0 → r ≠ 0 → ∀ j,
      (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk j) :
    (ckksBitonicSortDecodeErrorGame P (k₁ + k₂) ℓ r ascending secretLaw inErrLaws rlkErrLaw x
      ε_target).succProbability ≤
      if m = 0 then 0
      else (if r = 0 then 0 else δ_s) + (∑ p, δ_in p) +
        ∑ j : Fin (BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))),
          (P.ksLen (ℓ + 1 + j.val) : ℝ≥0) * δ_rlk j := by
  unfold ckksBitonicSortDecodeErrorGame
  by_cases hm0 : m = 0
  · simp [hm0, Game.succProbability_pure_false]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  let numRlk := BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))
  let _ : NeZero (P.q (ℓ + numRlk)) := ⟨(P.q_pos _).ne'⟩
  have hne := numBitonicLayers_mul_ne_zero_iff r (k₁ + k₂)
  simp only [hm0, ↓reduceDIte, ↓reduceIte]
  refine (multiIn_le hm P secretLaw inErrLaws rlkErrLaw x E_in
    (fun s_key rlk cts => ∃ i : Fin (BitonicSort.arity r), ∃ j : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        ((ckksBitonicSort P rlk (k₁ + k₂) ℓ r ascending cts).get i) j -
        ((BitonicSort.sort id r ascending (fun p => x p j) i : ℝ) : ℂ)‖)
    δ_s δ_in δ_rlk (fun h => hs hm0 (hne.mp h)) (hin hm0)
    (fun h => hrlk hm0 (hne.mp h))
    (fun _ _ _ cts h => by simp only [ckksBitonicSort_congr_rlk P (k₁ + k₂) ℓ r ascending cts h])
    fun s_key rlk hkeys masks es hes => ?_).trans_eq ?_
  · rintro ⟨i, j, hj⟩
    have hdec := decrypt_ckksBitonicSort_error_le P s_key rlk k₁ k₂ ℓ r
      (fun hr => hkeys (hne.mpr hr)) ascending
      (Vector.ofFn fun p => encrypt (castPoly (q := P.q (ℓ + numRlk)) s_key) (masks p)
        (encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ))) (es p))
      (fun p => encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ)) + es p) x
      (fun p => (congrArg (Ciphertext.phase (castPoly s_key)) (Vector.getElem_ofFn p.isLt)).trans
        (phase_encrypt _ _ _ _)) (hx hm0)
      (fun p => embedInt_encode_add_real_le hm P (x p) (es p) (hes p))
      (hnowrap hm0) (hk₁ hm0) i j
    linarith [hbudget hm0]
  · by_cases hr : r = 0
    · subst hr
      have hL0 : BitonicSort.numBitonicLayers 0 = 0 := by
        have h2 := BitonicSort.two_mul_numBitonicLayers 0
        omega
      have : IsEmpty (Fin (BitonicSort.numBitonicLayers 0 * (1 + 3 * (k₁ + k₂ + 1)))) := by
        rw [hL0, zero_mul]
        infer_instance
      simp [hL0]
    · simp [hr, hne.mpr hr]

/-- Independent sub-Gaussian specialization of `succProbability_ckksBitonicSortDecodeErrorGame_le`
with zero positivity guards on `σ_*`. -/
theorem succProbability_ckksBitonicSortDecodeErrorGame_le_of_subgaussian {m k₁ k₂ ℓ r : ℕ}
    (P : LeveledParams m) (ascending : Bool) {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_in : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (BitonicSort.arity r) → Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ)
    (μ_rlk : Fin (BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))) →
      Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) {δ ε_target : ℝ}
    (hsub_s : m ≠ 0 → r ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 →
      ∀ p i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in p i).toMeasure)
    (hsub_rlk : m ≠ 0 → r ≠ 0 →
      ∀ j i, HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk j i).toMeasure)
    (hx : m ≠ 0 → ∀ p j, |x p j| ≤ 1 / 2)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ * (1 / 2) + ckksBitonicSortErr P (k₁ + k₂) ℓ r
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hk₁ : m ≠ 0 → r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hbudget : m ≠ 0 →
      ckksBitonicSortErr P (k₁ + k₂) ℓ r
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        (BitonicSort.numBitonicLayers r : ℝ) *
          ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))) ≤ ε_target) :
    (ckksBitonicSortDecodeErrorGame P (k₁ + k₂) ℓ r ascending
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      (fun p => (Probability.PMF.pi (μ_in p)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun j => (Probability.PMF.pi (μ_rlk j)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_target).succProbability ≤
      if m = 0 then 0
      else
        (if r = 0 then 0 else (2 ^ m : ℕ) *
          Real.toNNReal
            (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        (BitonicSort.arity r * 2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ j : Fin (BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))),
            P.ksLen (ℓ + 1 + j.val)) * 2 ^ m : ℕ) *
          Real.toNNReal
            (2 * Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksBitonicSortDecodeErrorGame_le P ascending _ _ _ x hx hnowrap hk₁
    hbudget _ _ _
    (fun hm0 hr0 => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound
      (hsub_s hm0 hr0))
    (fun hm0 p => toOuterMeasure_embed_poly_le (μ_in p) val_in σ_in (hsub_in hm0 p))
    (fun hm0 hr0 j => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk j) σ_rlk P.kskBound
      (hsub_rlk hm0 hr0 j))).trans_eq ?_
  by_cases hm0 : m = 0 <;> simp only [hm0, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` noise-shift failure for `ckksBitonicSortDecodeErrorGame`: shifting input `p₀`'s
error law by `shift • 1` forces failure probability `1` against the unshifted sorted output at
entry `i₀` and slot `r₀` whenever the shifted sorted value separates past `ε_target`. -/
theorem succProbability_ckksBitonicSortDecodeErrorGame_shift_eq_one {m k₁ k₂ ℓ r : ℕ}
    (P : LeveledParams m) (ascending : Bool) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))) →
      PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ)
    (p₀ i₀ : Fin (BitonicSort.arity r)) (shift : ℤ) (r₀ : Fin (2 ^ m / 2)) {E_in δ ε_target : ℝ}
    (hx' : ∀ p j,
      |(if p = p₀ then
          x p j + (shift : ℝ) /
            P.Δ (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1)))
        else x p j)| ≤ 1 / 2)
    (hnowrap : P.Δ ℓ * (1 / 2) +
      ckksBitonicSortErr P (k₁ + k₂) ℓ r (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hk₁ : r ≠ 0 → 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ)
    (hdev :
      let x' : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ := fun p j =>
        if p = p₀ then
          x p j + (shift : ℝ) /
            P.Δ (ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1)))
        else x p j
      ε_target + (ckksBitonicSortErr P (k₁ + k₂) ℓ r (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (BitonicSort.numBitonicLayers r : ℝ) *
          ((1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))))) <
        ‖((BitonicSort.sort id r ascending (fun p => x' p r₀) i₀ : ℝ) : ℂ) -
          ((BitonicSort.sort id r ascending (fun p => x p r₀) i₀ : ℝ) : ℂ)‖)
    (hs : r ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ 0)
    (hin : ∀ p, (inErrLaws p).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ 0)
    (hrlk : ∀ j, (rlkErrLaw j).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ 0) :
    (ckksBitonicSortDecodeErrorGame P (k₁ + k₂) ℓ r ascending secretLaw
      (Function.update inErrLaws p₀ ((inErrLaws p₀).map (· + shift • 1))) rlkErrLaw
      x ε_target).succProbability = 1 := by
  have hm : 1 ≤ m := one_le_of_fin_half r₀
  have hm0 : m ≠ 0 := by omega
  let numRlk := BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))
  let _ : NeZero (P.q (ℓ + numRlk)) := ⟨(P.q_pos _).ne'⟩
  have hne := numBitonicLayers_mul_ne_zero_iff r (k₁ + k₂)
  unfold ckksBitonicSortDecodeErrorGame
  simp only [hm0, ↓reduceDIte]
  refine multiIn_shift_eq_one hm P secretLaw inErrLaws rlkErrLaw x p₀ shift
    (fun s_key rlk cts => ∃ i : Fin (BitonicSort.arity r), ∃ j : Fin (2 ^ m / 2),
      ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        ((ckksBitonicSort P rlk (k₁ + k₂) ℓ r ascending cts).get i) j -
        ((BitonicSort.sort id r ascending (fun p => x p j) i : ℝ) : ℂ)‖)
    (fun h => hs (hne.mp h)) hin hrlk
    (fun _ _ _ cts h => by simp only [ckksBitonicSort_congr_rlk P (k₁ + k₂) ℓ r ascending cts h])
    fun s_key rlk hkeys masks es hes => ?_
  let numRlk := BitonicSort.numBitonicLayers r * (1 + 3 * (k₁ + k₂ + 1))
  let x' : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ := fun p j =>
    if p = p₀ then x p j + (shift : ℝ) / P.Δ (ℓ + numRlk) else x p j
  have hdec := decrypt_ckksBitonicSort_error_le P s_key rlk k₁ k₂ ℓ r
    (fun hr => hkeys (hne.mpr hr)) ascending
    (Vector.ofFn fun p => encrypt (castPoly (q := P.q (ℓ + numRlk)) s_key) (masks p)
      (encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ)))
      (if p = p₀ then es p + shift • 1 else es p))
    (fun p => encode hm (P.Δ (ℓ + numRlk)) (fun t => (x p t : ℂ)) +
      (if p = p₀ then es p + shift • 1 else es p)) x'
    (fun p => (congrArg (Ciphertext.phase (castPoly s_key)) (Vector.getElem_ofFn p.isLt)).trans
      (phase_encrypt _ _ _ _)) hx' hes hnowrap hk₁ i₀ r₀
  exact ⟨i₀, r₀, norm_sub_triangle_of_lt hdec hdev⟩

/-! ### 5. Universal `m = 0` Boundary Witness -/

-- Non-degenerate `m = 2` sub-Gaussian `< 1` and exact `= 1` shift-failure witnesses for all 4
-- games live in `CslibFrontierTests.Crypto.CKKS` (`section MaxSortNoiseWitnesses`). Here we
-- witness the universal `m = 0` short-circuit (arbitrary laws, zero premises) across all 4 games.
private example (P : LeveledParams 0) (k ℓ r : ℕ) (asc : Bool)
    (sL : PMF (Negacyclic ℤ (2 ^ 0)))
    (eL : PMF (Negacyclic ℤ (2 ^ 0)))
    (eLs : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkA : Fin (1 + 3 * k) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkC : Fin (1 + 3 * (k + 1)) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkT : Fin (r * (1 + 3 * (k + 1))) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkB : Fin (BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))) →
      PMF (Negacyclic ℤ (2 ^ 0)))
    (x : Fin (2 ^ 0 / 2) → ℝ) (xs : Fin (BitonicSort.arity r) → Fin (2 ^ 0 / 2) → ℝ)
    (ε : ℝ) :
    (ckksAbsDecodeErrorGame P k ℓ sL eL rlkA x ε).succProbability = 0 ∧
      (ckksCompareSwapDecodeErrorGame P k ℓ sL eL eL rlkC x x ε).succProbability = 0 ∧
      (ckksTournamentMaxDecodeErrorGame P k ℓ r sL eLs rlkT xs ε).succProbability = 0 ∧
      (ckksBitonicSortDecodeErrorGame P k ℓ r asc sL eLs rlkB xs ε).succProbability = 0 := by
  simp only [ckksAbsDecodeErrorGame, ckksCompareSwapDecodeErrorGame,
    ckksTournamentMaxDecodeErrorGame, ckksBitonicSortDecodeErrorGame, ↓reduceDIte,
    Game.succProbability_pure_false, and_self]

-- Relinearization-key isolation witness for `ckksTournamentMaxDecodeErrorGame` and
-- `ckksBitonicSortDecodeErrorGame`: zero-step `numRlk = 0` emits the constant zero-secret dummy
-- family, `numRlk = 4` emits zero-secret dummy marginals outside `[1, 4]` and active `IsKSK` keys
-- at `1`, and both multi-input games are definitionally coupled to this relinearization-key law.
open Classical in
private example {m : ℕ} (hm0 : m ≠ 0) (P : LeveledParams m) (k ℓ r : ℕ) (asc : Bool)
    (s_key : Negacyclic ℤ (2 ^ m)) (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (inErrLaws : Fin (BitonicSort.arity r) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkT : Fin (r * (1 + 3 * (k + 1))) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkB : Fin (BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlk0 : Fin 0 → PMF (Negacyclic ℤ (2 ^ m))) (rlk4 : Fin 4 → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (BitonicSort.arity r) → Fin (2 ^ m / 2) → ℝ) (ε_target : ℝ) :
    let sortLaw (ℓ' numRlk : ℕ) (sk : Negacyclic ℤ (2 ^ m))
        (err : Fin numRlk → PMF (Negacyclic ℤ (2 ^ m))) :=
      if h0 : numRlk = 0 then
        PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
      else
        ckksWindowRelinKeyLaw P ℓ' (numRlk - 1) sk fun j => err (j.cast (by omega))
    sortLaw ℓ 0 s_key rlk0 = PMF.pure (fun _ => ⟨fun _ => ⟨0, 0⟩⟩) ∧
    (∀ n ∈ ({0, 5} : Set ℕ),
      (sortLaw 0 4 s_key rlk4).map (fun rlk => rlk n) = PMF.pure ⟨fun _ => ⟨0, 0⟩⟩) ∧
    (∀ rlk ∈ (sortLaw 0 4 s_key rlk4).support,
      let _ : NeZero (P.q 1) := ⟨(P.q_pos 1).ne'⟩
      ∃ e, IsKSK P.b (castPoly s_key) ((castPoly s_key) ^ 2) (rlk 1) e ∧
        ∀ j, e j ∈ (rlk4 ⟨0, by decide⟩).support) ∧
    (let hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
     let lvl := ℓ + r * (1 + 3 * (k + 1))
     let _ : NeZero (P.q lvl) := ⟨(P.q_pos lvl).ne'⟩
     ckksTournamentMaxDecodeErrorGame P k ℓ r secretLaw inErrLaws rlkT x ε_target =
       secretLaw.bind fun s_key =>
         (sortLaw ℓ (r * (1 + 3 * (k + 1))) s_key rlkT).bind fun rlk =>
         (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
           PMF.uniformOfFintype (Negacyclic (ZMod (P.q lvl)) (2 ^ m))).bind fun masks =>
         (Probability.PMF.piFin inErrLaws).bind fun es =>
         let cts := Vector.ofFn fun p =>
           encrypt (castPoly (q := P.q lvl) s_key) (masks p)
             (encode hm (P.Δ lvl) (fun j => (x p j : ℂ))) (es p)
         let ct_out := ckksTournamentMax P rlk k ℓ r cts
         pure (decide (∃ j : Fin (2 ^ m / 2),
           ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
             (castPoly (q := P.q ℓ) s_key) ct_out j -
             ((Finset.univ.sup'
               (Finset.univ_nonempty_iff.mpr
                 ⟨⟨0, BitonicSort.arity_eq_two_pow r ▸ Nat.two_pow_pos r⟩⟩)
               (fun p => x p j) : ℝ) : ℂ)‖))) ∧
    (let hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
     let numRlk := BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1))
     let lvl := ℓ + numRlk
     let _ : NeZero (P.q lvl) := ⟨(P.q_pos lvl).ne'⟩
     ckksBitonicSortDecodeErrorGame P k ℓ r asc secretLaw inErrLaws rlkB x ε_target =
       secretLaw.bind fun s_key =>
         (sortLaw ℓ numRlk s_key rlkB).bind fun rlk =>
         (Probability.PMF.piFin fun _ : Fin (BitonicSort.arity r) =>
           PMF.uniformOfFintype (Negacyclic (ZMod (P.q lvl)) (2 ^ m))).bind fun masks =>
         (Probability.PMF.piFin inErrLaws).bind fun es =>
         let cts := Vector.ofFn fun p =>
           encrypt (castPoly (q := P.q lvl) s_key) (masks p)
             (encode hm (P.Δ lvl) (fun j => (x p j : ℂ))) (es p)
         let out := ckksBitonicSort P rlk k ℓ r asc cts
         pure (decide (∃ i : Fin (BitonicSort.arity r), ∃ j : Fin (2 ^ m / 2),
           ε_target < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
             (castPoly (q := P.q ℓ) s_key) (out.get i) j -
             ((BitonicSort.sort id r asc (fun p => x p j) i : ℝ) : ℂ)‖))) := by
  intro sortLaw
  refine ⟨by simp [sortLaw], ?_, fun rlk hmem => ?_, ?_, ?_⟩
  · rintro n (rfl | rfl) <;>
      exact ckksWindowRelinKeyLaw_map_inactive P s_key _ _ (by omega)
  · simp only [sortLaw, show (4 : ℕ) ≠ 0 by decide, ↓reduceDIte] at hmem
    exact exists_isKSK_of_mem_support_ckksWindowRelinKeyLaw P s_key _ hmem ⟨0, by decide⟩
  · simp only [ckksTournamentMaxDecodeErrorGame, hm0, ↓reduceDIte, sortLaw]
  · simp only [ckksBitonicSortDecodeErrorGame, hm0, ↓reduceDIte, sortLaw]

end Cslib.Crypto.RLWE.CKKS
