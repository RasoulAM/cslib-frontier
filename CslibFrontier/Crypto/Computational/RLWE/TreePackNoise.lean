/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TreePack
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic BFV Decoding-Error Games for CDKS21 Tree-Based LWE Packing

Probabilistic decryption-failure games, generic tail union bounds, sub-Gaussian specializations,
and exact probability-`1` noise-shift failure sharpness for pre-scaled unit-gain CDKS21 online
tree-based LWE-to-RLWE packing (`CslibFrontier/Crypto/Computational/RLWE/TreePack.lean`;
background: [ChenDaiKimSong2021], [FanVercauteren2012], [Hoeffding1963], [Vershynin2018]):

1. **BFV tree-packing decoding-error game (`treePackBFVDecodeErrorGame`):** samples an RLWE
   secret `z ← secretLaw`, `m` Galois expansion keys via `CoeffExpansion.expandKSKLaw`,
   `2 ^ m` independent uniform LWE masks `a j`, and `2 ^ m` independent integer input errors
   `eIn ← Probability.PMF.iid inErrLaw (2 ^ m)`, forms the fresh LWE ciphertexts encrypting
   `(castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg)).coeffs j + (eIn j : ZMod q)`, runs
   `TreePack.packLWEsScaled b ksk cts`, decrypts with `BFV.decrypt t z`, and checks whether the
   output differs from `expected`.
2. **General and sub-Gaussian tail union bounds (`succProbability_treePackBFVDecodeErrorGame_le`,
   `succProbability_treePackBFVDecodeErrorGame_le_of_subgaussian`):** peels all `m` expansion keys
   in one step via `RLWE.toOuterMeasure_pi_kskLaw_bind_le` and all `2 ^ m` input errors via
   `Probability.PMF.toOuterMeasure_piFin_exists_le`, collapsing to `0` at `t = 1` and dropping the
   key-switching tail term identically at `m = 0`.
3. **Exact noise-shift failure sharpness
   (`succProbability_treePackBFVDecodeErrorGame_shift_eq_one`):**
   when an integer input-noise shift `δ_in : Fin (2 ^ m) → ℤ` redirects the encrypted plaintext
   from `msg` to `msg' ≠ expected` and every supported draw lies within the BFV decryption margin,
   `succProbability = 1`.

## Scope

* Because `TreePack.bfv_decrypt_packLWEsScaled` is independent of the secret norm, all three
  theorems accept an arbitrary `secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))` with no support or
  norm premise.
* `treePackBFVDecodeErrorGame` requires `[NeZero q]` (for `expandKSKLaw` and
  `PMF.uniformOfFintype`) and has zero `PMF.pure false` short-circuits (it runs faithfully at
  `m = 0`, `t = 1`, and `b = ℓ = 0`).
* In `succProbability_treePackBFVDecodeErrorGame_le` and
  `succProbability_treePackBFVDecodeErrorGame_le_of_subgaussian`, `t = 1` collapses the bound to
  `0` because `ZMod 1` is subsingleton; `hQ_odd`, `hq_decomp`, and the expansion-key tail or
  sub-Gaussian premise are guarded on `t ≠ 1 → m ≠ 0 →`, while `hbudget` and the input-error
  premise are guarded on `t ≠ 1 →`. In `succProbability_treePackBFVDecodeErrorGame_shift_eq_one`,
  `msg' ≠ expected` forces `t ≠ 1`, so `hQ_odd`, `hq_decomp`, and `hksk` are guarded on `m ≠ 0 →`.
* No positivity assumption is imposed on `σ_ksk, σ_in : ℝ≥0`; at `σ = 0`, Lean's division-by-zero
  convention gives `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding a valid trivial bound.
* In `succProbability_treePackBFVDecodeErrorGame_shift_eq_one`, the game samples all `2 ^ m`
  input errors i.i.d. from a single `inErrLaw : PMF ℤ`, so `hin` covers constant shifts
  `δ_in = fun _ => δ` (as in `W1`) as well as small shifts and `δ_in = 0` target mismatch.
* All three theorems share the same `TreePack.packLWEsScaledNoiseBound` worst-case budget;
  computational security reductions and asymptotic parameter families are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TreePack.treePackBFVDecodeErrorGame`: probabilistic BFV decoding-error game
  for pre-scaled unit-gain CDKS21 tree-based LWE-to-RLWE packing.

## Main results

* `Cslib.Crypto.RLWE.TreePack.succProbability_treePackBFVDecodeErrorGame_le`: general tail union
  bound `if t = 1 then 0 else (m * ℓ) * δ_ksk + 2 ^ m * δ_in`.
* `Cslib.Crypto.RLWE.TreePack.succProbability_treePackBFVDecodeErrorGame_le_of_subgaussian`:
  independent per-coefficient sub-Gaussian specialization for `kskErrLaw` and `inErrLaw`.
* `Cslib.Crypto.RLWE.TreePack.succProbability_treePackBFVDecodeErrorGame_shift_eq_one`: exact
  probability-`1` failure under an input-noise shift redirecting `msg` to `msg' ≠ expected`.

## References

Background references only.

* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021, LNCS 12726, pp. 460–479, Springer, 2021.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics,
  vol. 47, Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TreePack

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
open Cslib.Crypto.RLWE.TFHE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game and Outer-Measure Union Bound -/

/-- Probabilistic BFV decoding-error game for pre-scaled unit-gain CDKS21 tree-based LWE packing:
samples RLWE secret `z`, `m` Galois expansion keys via `CoeffExpansion.expandKSKLaw`, `2 ^ m`
independent uniform LWE masks `a j`, and `2 ^ m` independent integer input errors
`eIn ← Probability.PMF.iid inErrLaw (2 ^ m)`, runs `packLWEsScaled`, decrypts with `BFV.decrypt`,
and outputs `true` iff the result differs from `expected`. -/
@[expose] noncomputable def treePackBFVDecodeErrorGame {m q t : ℕ} (ℓ b : ℕ)
    [NeZero q] (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (inErrLaw : PMF ℤ)
    (msg expected : Negacyclic (ZMod t) (2 ^ m)) : Game := do
  let z ← secretLaw
  let ksk ← expandKSKLaw le_rfl ℓ b (kskErrLaw.map (castPoly (q := q))) z
  let a ← Probability.PMF.iid (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)) (2 ^ m)
  let eIn ← Probability.PMF.iid inErrLaw (2 ^ m)
  let cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q := fun j =>
    ⟨a j, a j ⬝ᵥ z.coeffs +
      (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg)).coeffs j + (eIn j : ZMod q)⟩
  return decide (BFV.decrypt t z (packLWEsScaled b ksk cts) ≠ expected)

private theorem toOuterMeasure_treePackGame_le {m q ℓ t B_ksk : ℕ} (b : ℕ)
    [NeZero q] (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (inErrLaw : PMF ℤ)
    (msg expected : Negacyclic (ZMod t) (2 ^ m))
    (goodIn : Fin (2 ^ m) → ℤ → Prop) {δ_ksk δ_in : ℝ≥0}
    (hksk : m ≠ 0 → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hin : ∀ j, inErrLaw.toOuterMeasure {e | ¬ goodIn j e} ≤ δ_in)
    (ev : Set Bool)
    (hgood : ∀ (z : Negacyclic (ZMod q) (2 ^ m)) (ksk : ExpandKey m m q ℓ)
      (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (eIn : Fin (2 ^ m) → ℤ),
      IsExpandKey le_rfl b z ksk B_ksk →
      (∀ j, goodIn j (eIn j)) →
      decide (BFV.decrypt t z (packLWEsScaled b ksk fun j =>
        ⟨a j, a j ⬝ᵥ z.coeffs +
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg)).coeffs j + (eIn j : ZMod q)⟩) ≠
        expected) ∉ ev) :
    (treePackBFVDecodeErrorGame ℓ b secretLaw kskErrLaw inErrLaw msg expected).toOuterMeasure ev ≤
      (((m * ℓ : ℝ≥0) * δ_ksk + (2 ^ m : ℝ≥0) * δ_in : ℝ≥0) : ℝ≥0∞) := by
  have hbad_in : (Probability.PMF.iid inErrLaw (2 ^ m)).toOuterMeasure
      {eIn | ¬ ∀ j, goodIn j (eIn j)} ≤ ((2 ^ m : ℝ≥0) * δ_in : ℝ≥0) := by
    have hsub : {eIn : Fin (2 ^ m) → ℤ | ¬ ∀ j, goodIn j (eIn j)} ⊆
        {eIn | ∃ j, eIn j ∈ {e | ¬ goodIn j e}} := fun _ h => not_forall.mp h
    refine (MeasureTheory.OuterMeasure.mono _ hsub).trans ?_
    rw [← Probability.PMF.piFin_const]
    refine (Probability.PMF.toOuterMeasure_piFin_exists_le _ _).trans ?_
    calc ∑ j : Fin (2 ^ m), inErrLaw.toOuterMeasure {e | ¬ goodIn j e}
        ≤ ∑ _j : Fin (2 ^ m), (δ_in : ℝ≥0∞) := Finset.sum_le_sum fun j _ => hin j
      _ = (((2 ^ m : ℝ≥0) * δ_in : ℝ≥0) : ℝ≥0∞) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  simp only [treePackBFVDecodeErrorGame, Bind.bind, Pure.pure]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun z => ?_
  simp only [expandKSKLaw, PMF.bind_map]
  have hsum : (∑ _r : Fin m, (ℓ : ℝ≥0) * δ_ksk) = (m * ℓ : ℝ≥0) * δ_ksk := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [← hsum]
  refine RLWE.toOuterMeasure_pi_kskLaw_bind_le (ι := Fin m) b B_ksk
    (fun _ => kskErrLaw) (fun _ => z) (fun r => stepAutomorph le_rfl r z) (fun _ => δ_ksk)
    (fun r => hksk (Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt))) ev _
    (errRest := (2 ^ m : ℝ≥0) * δ_in) fun ks hks => ?_
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (Probability.PMF.toOuterMeasure_bind_le_add _ _ {eIn | ¬ ∀ j, goodIn j (eIn j)} ev 0
      fun eIn _ heIn => ?_).trans (by simpa only [add_zero] using hbad_in)
  have hnot := hgood z (ExpandKey.mk ks) a eIn hks (not_not.mp heIn)
  simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, le_rfl]

/-! ### 2. General, Sub-Gaussian, and Noise-Shift Sharpness Theorems -/

/-- General tail union bound for `treePackBFVDecodeErrorGame`: collapses to `0` at `t = 1` (since
`ZMod 1` is subsingleton), guards `hQ_odd`, `hq_decomp`, and `hksk` on `t ≠ 1 → m ≠ 0 →` (so the
key-switching tail vanishes at `m = 0`), guards `hbudget` and `hin` on `t ≠ 1 →`, and accepts an
arbitrary `secretLaw`. -/
theorem succProbability_treePackBFVDecodeErrorGame_le {m q ℓ t B_ksk B_in : ℕ} (b : ℕ)
    [NeZero q] [NeZero t]
    (hQ_odd : t ≠ 1 → m ≠ 0 → Odd q) (hq_decomp : t ≠ 1 → m ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (inErrLaw : PMF ℤ)
    (msg : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : t ≠ 1 →
      2 * (t * packLWEsScaledNoiseBound m b ℓ B_ksk B_in + (q % t) * (t - 1)) < q)
    {δ_ksk δ_in : ℝ≥0}
    (hksk : t ≠ 1 → m ≠ 0 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hin : t ≠ 1 → inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    (treePackBFVDecodeErrorGame ℓ b secretLaw kskErrLaw inErrLaw msg msg).succProbability ≤
      if t = 1 then 0 else (m * ℓ : ℝ≥0) * δ_ksk + (2 ^ m : ℝ≥0) * δ_in := by
  by_cases ht1 : t = 1
  · subst ht1
    simp only [↓reduceIte]
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [treePackBFVDecodeErrorGame, Bind.bind, Pure.pure, ENNReal.coe_zero]
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun z =>
      Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ksk =>
        Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
          Probability.PMF.toOuterMeasure_bind_le _ _ _ fun eIn => ?_
    rw [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
      ite_eq_right (not_not.mpr (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)))]
  simp only [ht1, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_treePackGame_le b secretLaw kskErrLaw inErrLaw msg msg
      (fun _ e => |e| ≤ (B_in : ℤ)) (hksk ht1) (fun _ => hin ht1) {true}
      fun z ksk a eIn hks heIn => ?_)
  have hdec := bfv_decrypt_packLWEsScaled hQ_odd b hq_decomp z ksk (fun _ => hks)
    (fun j => ⟨a j, a j ⬝ᵥ z.coeffs +
      (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg)).coeffs j + (eIn j : ZMod q)⟩)
    msg eIn
    (fun _ j => by
      simp only [LWECiphertext.phase]
      ring)
    (fun _ j => heIn j) hbudget
  simpa only [Set.mem_singleton_iff, decide_eq_true_eq, not_not] using hdec

/-- Independent per-coefficient sub-Gaussian specialization of
`succProbability_treePackBFVDecodeErrorGame_le`: when each coefficient of `kskErrLaw` (for
`t ≠ 1 → m ≠ 0 →`) and `inErrLaw` (for `t ≠ 1 →`) is sub-Gaussian with variance proxies
`σ_ksk ^ 2` and `σ_in ^ 2` (unguarded `σ_ksk, σ_in : ℝ≥0`), the decoding-error probability is at
most `if t = 1 then 0 else (m * ℓ) * (2 ^ m * (2 * exp (-(B_ksk + 1)² / (2 * σ_ksk²)))) +
2 ^ m * (2 * exp (-(B_in + 1)² / (2 * σ_in²)))`. -/
theorem succProbability_treePackBFVDecodeErrorGame_le_of_subgaussian
    {m q ℓ t B_ksk B_in : ℕ} {Ω_ksk Ω_in : Type*}
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    (b : ℕ) [NeZero q] [NeZero t]
    (hQ_odd : t ≠ 1 → m ≠ 0 → Odd q) (hq_decomp : t ≠ 1 → m ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (μ_ksk : Fin (2 ^ m) → PMF Ω_ksk) (val_ksk : Ω_ksk → ℤ) (σ_ksk : ℝ≥0)
    (hsub_ksk : t ≠ 1 → m ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk r).toMeasure)
    (μ_in : PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (hsub_in : t ≠ 1 →
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) μ_in.toMeasure)
    (msg : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : t ≠ 1 →
      2 * (t * packLWEsScaledNoiseBound m b ℓ B_ksk B_in + (q % t) * (t - 1)) < q) :
    (treePackBFVDecodeErrorGame ℓ b secretLaw
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun r => val_ksk (ω r))
      (μ_in.map val_in) msg msg).succProbability ≤
      if t = 1 then 0 else
        (m * ℓ : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) +
        (2 ^ m : ℝ≥0) * Real.toNNReal
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) := by
  refine succProbability_treePackBFVDecodeErrorGame_le b hQ_odd hq_decomp secretLaw _ _ msg
    hbudget (fun ht1 hm0 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk
      (hsub_ksk ht1 hm0)) fun ht1 => ?_
  have hsub_ev : val_in ⁻¹' {e : ℤ | ¬ |e| ≤ (B_in : ℤ)} ⊆
      {x | ((B_in + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|} := fun x hx => by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    exact_mod_cast show (B_in : ℤ) + 1 ≤ |val_in x| by omega
  have hmono : (μ_in.map val_in).toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤
      μ_in.toOuterMeasure {x | ((B_in + 1 : ℕ) : ℝ) ≤ |(val_in x : ℝ)|} := by
    rw [PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.OuterMeasure.mono _ hsub_ev
  have htail := Probability.PMF.toOuterMeasure_abs_ge_toReal_le μ_in (fun x => (val_in x : ℝ))
    (σ_in ^ 2) (Nat.cast_nonneg (B_in + 1)) (hsub_in ht1)
  simp only [NNReal.coe_pow] at htail
  rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal
    ((ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) hmono).trans htail)

/-- Exact probability-`1` failure sharpness under an integer input-noise shift `δ_in`: when
`δ_in j` shifts coefficient `j` from `msg` to `msg' ≠ expected` modulo `q` and every supported
draw keeps `kskErrLaw` within `B_ksk` and `inErrLaw` within `B_in` of `δ_in j` inside the BFV
decryption margin, `succProbability = 1` (`t ≠ 1` is forced by `msg' ≠ expected`, and `hQ_odd`,
`hq_decomp`, and `hksk` are guarded on `m ≠ 0 →`). -/
theorem succProbability_treePackBFVDecodeErrorGame_shift_eq_one
    {m q ℓ t B_ksk B_in : ℕ} (b : ℕ) [NeZero q] [NeZero t]
    (hQ_odd : m ≠ 0 → Odd q) (hq_decomp : m ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (kskErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (inErrLaw : PMF ℤ)
    (msg msg' expected : Negacyclic (ZMod t) (2 ^ m))
    (δ_in : Fin (2 ^ m) → ℤ)
    (hshift : ∀ j : Fin (2 ^ m), (δ_in j : ZMod q) =
      (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg')).coeffs j -
        (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg)).coeffs j)
    (hne : msg' ≠ expected)
    (hbudget : 2 * (t * packLWEsScaledNoiseBound m b ℓ B_ksk B_in + (q % t) * (t - 1)) < q)
    (hksk : m ≠ 0 → kskErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ 0)
    (hin : ∀ j : Fin (2 ^ m),
      inErrLaw.toOuterMeasure {e | ¬ |e - δ_in j| ≤ (B_in : ℤ)} ≤ 0) :
    (treePackBFVDecodeErrorGame ℓ b secretLaw kskErrLaw inErrLaw msg expected).succProbability =
      1 := by
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (toOuterMeasure_treePackGame_le b secretLaw kskErrLaw inErrLaw msg expected
    (fun j e => |e - δ_in j| ≤ (B_in : ℤ)) (δ_ksk := 0) (δ_in := 0) hksk hin {false}
    fun z ksk a eIn hks heIn => ?_).trans_eq (by simp only [mul_zero, add_zero, ENNReal.coe_zero])
  have hdec := bfv_decrypt_packLWEsScaled (fun _ => hQ_odd) b (fun _ => hq_decomp) z ksk
    (fun _ => hks)
    (fun j => ⟨a j, a j ⬝ᵥ z.coeffs +
      (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift msg)).coeffs j + (eIn j : ZMod q)⟩)
    msg' (fun j => eIn j - δ_in j)
    (fun _ j => by
      simp only [LWECiphertext.phase, Int.cast_sub, hshift j]
      ring)
    (fun _ j => heIn j) (fun _ => hbudget)
  simpa only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hdec] using hne

/-! ### 3. Witnesses -/

private def witTreeSign (b : Bool) : ℤ := if b then 1 else -1

private noncomputable def witTreePolyLaw : PMF (Negacyclic ℤ 4) :=
  (Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => witTreeSign (ω r)

private noncomputable def witTreeCoinLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witTreeSign

private noncomputable def witTreeSecretLaw : PMF (Negacyclic (ZMod 16777217) 4) :=
  witTreePolyLaw.map (castPoly (q := 16777217))

private def witTreeMsg : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![1, 2, 15, 5]

-- Witness W1: `m = 2, d = 4, t = 17`, odd `q = 2 ^ 24 + 1 = 16777217`, `b = 10, ℓ = 3`,
-- randomized `±1` secret, nonzero `±1` KSK and input errors — proves BOTH sub-Gaussian `< 1`
-- (`B_ksk = B_in = 7, σ_ksk = σ_in = 1`, bound `≤ 56 / 64 < 1`) AND exact `= 1` noise-shift
-- failure (`δ_in = fun _ => 986895`, shifting `msg` to `![2, 3, 16, 6] ≠ msg`).
private example :
    let δ : ℤ := (BFV.delta 16777217 17 : ℤ)
    (treePackBFVDecodeErrorGame (m := 2) (q := 16777217) (t := 17) 3 10
      witTreeSecretLaw witTreePolyLaw witTreeCoinLaw witTreeMsg witTreeMsg).succProbability < 1 ∧
    (treePackBFVDecodeErrorGame (m := 2) (q := 16777217) (t := 17) 3 10
      witTreeSecretLaw witTreePolyLaw (witTreeCoinLaw.map (· + δ))
      witTreeMsg witTreeMsg).succProbability = 1 := by
  intro δ
  constructor
  · have hle := succProbability_treePackBFVDecodeErrorGame_le_of_subgaussian
      (m := 2) (q := 16777217) (ℓ := 3) (t := 17) (B_ksk := 7) (B_in := 7) 10
      (fun _ _ => ⟨8388608, by decide⟩) (fun _ _ => by norm_num) witTreeSecretLaw
      (fun _ => PMF.uniformOfFintype Bool) witTreeSign 1
      (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      (PMF.uniformOfFintype Bool) witTreeSign 1
      (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
      witTreeMsg (fun _ => by norm_num [packLWEsScaledNoiseBound])
    simp only [show ¬ (17 = 1) by decide, ↓reduceIte] at hle
    refine hle.trans_lt ?_
    have hexp : Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 6 :=
      Real.exp_le_half_pow 6 (by norm_num)
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_natCast,
      NNReal.coe_ofNat, NNReal.coe_one, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    norm_num at hexp ⊢
    linarith
  · let msg' : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![2, 3, 16, 6]
    have hcoin : ∀ e ∈ witTreeCoinLaw.support, |e| ≤ (1 : ℤ) := fun e he => by
      obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      cases c <;> decide
    have hpoly : ∀ e ∈ witTreePolyLaw.support, ∀ r : Fin 4, |e.coeffs r| ≤ (1 : ℤ) :=
      fun e he r => by
        obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
        change |witTreeSign (ω r)| ≤ 1
        cases ω r <;> decide
    have hne : msg' ≠ witTreeMsg := fun h =>
      absurd (congrArg (fun p : Negacyclic (ZMod 17) 4 => p.coeffs 0) h) (by decide)
    exact succProbability_treePackBFVDecodeErrorGame_shift_eq_one
      (m := 2) (q := 16777217) (ℓ := 3) (t := 17) (B_ksk := 1) (B_in := 1) 10
      (fun _ => ⟨8388608, by decide⟩) (fun _ => by norm_num) witTreeSecretLaw
      witTreePolyLaw (witTreeCoinLaw.map (· + δ)) witTreeMsg msg' witTreeMsg (fun _ => δ)
      (fun j => by fin_cases j <;> decide) hne
      (by norm_num [packLWEsScaledNoiseBound])
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpoly)
      (fun _ => ThresholdFHE.toOuterMeasure_shift_le_zero witTreeCoinLaw δ hcoin)

-- Witness W2: `t = 1` collapse, `m = 0` with even `q = 2 ^ 16, b = ℓ = 0` (proving `Odd q`,
-- `hq_decomp`, and `hsub_ksk` are inactive at `m = 0`), and `σ_in = 0` via
-- `HasSubgaussianMGF.fun_zero` (exercising hypothesis dischargeability; the bound evaluates to `2`,
-- while `σ_ksk = 0` is multiplied by `0 * 0`).
private example (secretLaw₁ : PMF (Negacyclic (ZMod 1) 4))
    (kskErr₁ : PMF (Negacyclic ℤ 4)) (inErr₁ : PMF ℤ) (msg₁ : Negacyclic (ZMod 1) 4)
    (secretLaw₀ : PMF (Negacyclic (ZMod (2 ^ 16)) 1))
    (msg₀ : Negacyclic (ZMod 17) 1) :
    (treePackBFVDecodeErrorGame (m := 2) (q := 1) (t := 1) 0 0
      secretLaw₁ kskErr₁ inErr₁ msg₁ msg₁).succProbability ≤ 0 ∧
    (treePackBFVDecodeErrorGame (m := 0) (q := 2 ^ 16) (t := 17) 0 0
      secretLaw₀
      ((Probability.PMF.pi fun _ : Fin 1 => PMF.pure ()).map fun _ =>
        Negacyclic.ofCoeffs fun _ => (0 : ℤ))
      ((PMF.pure ()).map fun _ => (0 : ℤ)) msg₀ msg₀).succProbability ≤
      (0 * 0 : ℝ≥0) * Real.toNNReal (((2 ^ 0 : ℕ) : ℝ) *
        (2 * Real.exp (-((0 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((0 : ℝ≥0) : ℝ) ^ 2)))) +
      (2 ^ 0 : ℝ≥0) * Real.toNNReal
        (2 * Real.exp (-((0 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((0 : ℝ≥0) : ℝ) ^ 2))) := by
  refine ⟨?_, ?_⟩
  · simpa using succProbability_treePackBFVDecodeErrorGame_le (m := 2) (ℓ := 0) (B_ksk := 0)
      (B_in := 0) (δ_ksk := 0) (δ_in := 0) 0 (fun h => absurd rfl h) (fun h => absurd rfl h)
      secretLaw₁ kskErr₁ inErr₁ msg₁ (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun h => absurd rfl h)
  · simpa using succProbability_treePackBFVDecodeErrorGame_le_of_subgaussian
      (ℓ := 0) (B_ksk := 0) (B_in := 0) 0
      (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) secretLaw₀
      (fun _ => PMF.pure ()) (fun _ : Unit => (0 : ℤ)) 0 (fun _ h => absurd rfl h)
      (PMF.pure ()) (fun _ : Unit => (0 : ℤ)) 0
      (fun _ => by
        simp [show ((0 : ℝ≥0) ^ 2) = 0 by simp, HasSubgaussianMGF.fun_zero])
      msg₀ (fun _ => by norm_num [packLWEsScaledNoiseBound])

end Cslib.Crypto.RLWE.TreePack
