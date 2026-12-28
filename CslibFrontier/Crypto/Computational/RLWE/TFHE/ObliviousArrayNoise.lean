/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecisionNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.ObliviousArray

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Bounds for TFHE Oblivious Encrypted-Index Arrays

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.ObliviousArray` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecisionNoise`, defining probabilistic
decoding-error games, single-coordinate tail-union bounds, independent sub-Gaussian
specializations, and exact `= 1` noise-shift failure theorems for TFHE oblivious encrypted-index
array read (`tfheArrayRead`) and write (`tfheArrayWrite`) (background:
[ChillottiGamaGeorgievaIzabachene2016], [ChillottiGamaGeorgievaIzabachene2017],
[GentrySahaiWaters2013], [Hoeffding1963], [Vershynin2018]):

1. **Failure games (`tfheArrayReadFailureGame`, `tfheArrayWriteFailureGame`)**: sample
   independent uniform RLWE masks `aArr` and errors `eArr ← PMF.piFin arrErrLaw` (plus `aVal` and
   `eVal ← valErrLaw` for write), binary LWE secret `sIn`, integer RLWE secret `S`, uniform LWE
   index mask `aIdx`, index error `eIdx`, and evaluation keys `(cbk, ksk) ← wopPBSEvalKeyLaw`;
   run `tfheArrayRead` or `tfheArrayWrite` without short-circuiting and check whether
   `ZMod.modulusSwitch pOut` on the constant coefficient fails to recover `vals[idx.val]` (read)
   or `if j = idx then newVal else vals[j.val]` (write).
2. **Single-coordinate union bounds and sub-Gaussian specializations**
   (`succProbability_tfheArrayReadFailureGame_le`,
   `succProbability_tfheArrayReadFailureGame_le_of_subgaussian`,
   `succProbability_tfheArrayWriteFailureGame_le`,
   `succProbability_tfheArrayWriteFailureGame_le_of_subgaussian`): absorb unselected array entries
   via `PMF.toOuterMeasure_piFin_eval` so read charges only `δ_arr` for `arrErrLaw idx` and write
   charges only `if j = idx then δ_val else δ_arr` (independent of `2 ^ k`), reusing
   `toOuterMeasure_wopPBSEvalKeyLaw_bind_le`, `RLWE.toOuterMeasure_polyOfCoeffLaw_le`,
   `bkErrLawOfCoeff_tail_subgaussian_le`, `pfksErrLaw_tail_subgaussian_le`, and
   `kskErrLaw_tail_subgaussian_le`. All nontrivial hypotheses are guarded on `pOut ≠ 1 →`
   (subsingleton collapse of `ZMod 1` to `0`), key/index/modulus/`hmarginCb` hypotheses on
   `k ≠ 0 →` (`hmarginEx` quantifies over `Fin k`, which is empty at `k = 0`),
   `sIn` weight tail on `W < n →`, and write's `arr`/`val` tails on `j ≠ idx →` and `j = idx →`.
3. **Exact `= 1` noise-shift failure**
   (`succProbability_tfheArrayReadFailureGame_shift_eq_one`,
   `succProbability_tfheArrayWriteFailureGame_shift_eq_one`): shifting the selected slot's integer
   error by `(((δv.val * (q / pOut) : ℕ) : ℤ) • (1 : Negacyclic ℤ d))` for any `δv ≠ 0` flips the
   decoded value to `target + δv ≠ target` with exact failure probability `1`, tracking the exact
   `q % pOut` wrap term so no divisibility `pOut ∣ q` is required.

## Scope

* All upper bounds lift the deterministic worst-case guarantees `tfheArrayRead_decode_correct` and
  `tfheArrayWrite_decode_correct`: randomness across masks, errors, `cbk`, and `ksk` is
  independent conditional on `(sIn, S)`. No variance-based bound for bit extraction, blind
  rotation, PFKS, or CMux composition is proved here.
* **Total-division convention.** The sub-Gaussian specializations impose no positivity premise on
  the variance proxies `(σ_* : ℝ≥0)`: at `σ = 0`, Lean's division yields `-t ^ 2 / 0 = 0`,
  reducing each per-coordinate tail to the trivial bound `2 * exp 0 = 2`.
* Sampling `(aArr, eArr)` (and `(aVal, eVal)`) ahead of `(sIn, S, aIdx, eIdx, ek)` represents the
  same independent product distribution and aligns the inner block with
  `toOuterMeasure_wopPBSEvalKeyLaw_bind_le`.
* Both failure games are `noncomputable` and execute `tfheArrayRead` / `tfheArrayWrite` directly
  with no `PMF.pure false` short-circuits. Computational hardness assumptions, circular security,
  and runtime certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheArrayReadFailureGame`: probabilistic decoding-error game for
  `tfheArrayRead`.
* `Cslib.Crypto.RLWE.TFHE.tfheArrayWriteFailureGame`: probabilistic decoding-error game for a
  fixed queried slot `j` of `tfheArrayWrite`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheArrayReadFailureGame_le`: single-slot tail union
  bound on `tfheArrayReadFailureGame` guarded on `pOut ≠ 1`, `k ≠ 0`, and `W < n`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheArrayReadFailureGame_le_of_subgaussian`: independent
  sub-Gaussian specialization of `succProbability_tfheArrayReadFailureGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheArrayReadFailureGame_shift_eq_one`: exact `= 1`
  failure of `tfheArrayReadFailureGame` under a constant-slot error shift by `δv ≠ 0`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheArrayWriteFailureGame_le`: single-slot tail union
  bound on `tfheArrayWriteFailureGame` guarded on `pOut ≠ 1`, `k ≠ 0`, `W < n`, `j ≠ idx`, and
  `j = idx`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheArrayWriteFailureGame_le_of_subgaussian`:
  independent sub-Gaussian specialization of `succProbability_tfheArrayWriteFailureGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheArrayWriteFailureGame_shift_eq_one`: exact `= 1`
  failure of `tfheArrayWriteFailureGame` under a constant-slot error shift by `δv ≠ 0`.

## References

Background references only.

* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Fully
  Homomorphic Encryption: Bootstrapping in Less Than 0.1 Seconds*, Advances in Cryptology –
  ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016][ChillottiGamaGeorgievaIzabachene2016].
* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Packed
  Homomorphic Operations and Efficient Circuit Bootstrapping for TFHE*, Advances in Cryptology –
  ASIACRYPT 2017, LNCS 10624, pp. 377–408, Springer, 2017][ChillottiGamaGeorgievaIzabachene2017].
* [Craig Gentry, Amit Sahai, and Brent Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Advances in Cryptology – CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013][GentrySahaiWaters2013].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13–30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Shared Sampling and Constant-Slot Shift Helpers -/

private def readOutFn {n d q ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d]
    (bBr bPf bOut ℓOut bKs : ℕ) (vals : Vector (ZMod pOut) (2 ^ k)) (idx : Fin (2 ^ k))
    (aArr : Fin (2 ^ k) → Negacyclic (ZMod q) d) (eArr : Fin (2 ^ k) → Negacyclic ℤ d)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d) (aIdx : Fin n → ZMod q) (eIdx : ℤ)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs) : Bool :=
  let arr : Vector (Ciphertext d q) (2 ^ k) := Vector.ofFn fun i =>
    ⟨aArr i, aArr i * castPoly S + (((vals[i.val].val * (q / pOut) : ℕ) : ZMod q) • 1) +
      castPoly (eArr i)⟩
  let ctIdx := lweEncrypt (binarySecret q sIn) aIdx
    (((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + (eIdx : ZMod q))
  decide (ZMod.modulusSwitch pOut
    (((tfheArrayRead k bBr bPf bOut ℓOut bKs cbk ksk arr ctIdx).phase
      (castPoly S)).coeffs ⟨0, NeZero.pos d⟩) ≠ vals[idx.val])

private def writeOutFn {n d q ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d]
    (bBr bPf bOut ℓOut bKs : ℕ) (vals : Vector (ZMod pOut) (2 ^ k))
    (idx j : Fin (2 ^ k)) (newVal : ZMod pOut)
    (aArr : Fin (2 ^ k) → Negacyclic (ZMod q) d) (eArr : Fin (2 ^ k) → Negacyclic ℤ d)
    (aVal : Negacyclic (ZMod q) d) (eVal : Negacyclic ℤ d)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d) (aIdx : Fin n → ZMod q) (eIdx : ℤ)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs) : Bool :=
  let arr : Vector (Ciphertext d q) (2 ^ k) := Vector.ofFn fun i =>
    ⟨aArr i, aArr i * castPoly S + (((vals[i.val].val * (q / pOut) : ℕ) : ZMod q) • 1) +
      castPoly (eArr i)⟩
  let ctIdx := lweEncrypt (binarySecret q sIn) aIdx
    (((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + (eIdx : ZMod q))
  let ctVal : Ciphertext d q :=
    ⟨aVal, aVal * castPoly S + (((newVal.val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly eVal⟩
  decide (ZMod.modulusSwitch pOut
    (((tfheArrayWrite k bBr bPf bOut ℓOut bKs cbk ksk arr ctIdx ctVal)[j.val].phase
      (castPoly S)).coeffs ⟨0, NeZero.pos d⟩) ≠ if j = idx then newVal else vals[j.val])

/-- Constant-slot RLWE phase identity for freshly masked array and value ciphertexts. -/
private theorem rlwe_const_phase {d q pOut : ℕ} (a : Negacyclic (ZMod q) d) (S e : Negacyclic ℤ d)
    (v : ZMod pOut) :
    (Ciphertext.mk a (a * castPoly S + (((v.val * (q / pOut) : ℕ) : ZMod q) • 1) +
      castPoly e)).phase (castPoly S) =
      (((v.val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly e := by
  rw [Ciphertext.phase]
  ring

/-- Shifting a constant-slot encrypted integer error by `(δv.val * (q / pOut)) • 1` re-encodes
`target + δv` with exact `q % pOut` wrap-around error growth (no `pOut ∣ q` required). -/
private theorem shift_const_slot_phase {d q pOut b : ℕ} [NeZero pOut]
    (target δv : ZMod pOut) (e : Negacyclic ℤ d) (he : ∀ t : Fin d, |e.coeffs t| ≤ (b : ℤ)) :
    ∃ e' : Negacyclic ℤ d,
      (((target.val * (q / pOut) : ℕ) : ZMod q) • (1 : Negacyclic (ZMod q) d)) +
        castPoly (e + (((δv.val * (q / pOut) : ℕ) : ℤ) • (1 : Negacyclic ℤ d))) =
        ((((target + δv).val * (q / pOut) : ℕ) : ZMod q) • (1 : Negacyclic (ZMod q) d)) +
          castPoly e' ∧
      ∀ t : Fin d, |e'.coeffs t| ≤ ((b + q % pOut : ℕ) : ℤ) := by
  have hcast_smul (m : ℕ) :
      castPoly (((m : ℤ) • (1 : Negacyclic ℤ d))) =
        ((m : ZMod q) • (1 : Negacyclic (ZMod q) d)) := by
    ext t
    simp [Negacyclic.coeffs_smul, Negacyclic.coeffs_one]
  by_cases hlt : target.val + δv.val < pOut
  · refine ⟨e, ?_, fun t => (he t).trans (by omega)⟩
    have hv : (target + δv).val = target.val + δv.val := by rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]
    rw [hv, map_add, hcast_smul, add_mul, Nat.cast_add, add_smul]
    abel
  · refine ⟨e - (((q % pOut : ℕ) : ℤ) • (1 : Negacyclic ℤ d)), ?_, fun t => ?_⟩
    · have hv : (target + δv).val + pOut = target.val + δv.val := by
        rw [ZMod.val_add, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add (not_lt.mp hlt)
            (Nat.add_lt_add target.val_lt δv.val_lt))]
        omega
      have hnat : target.val * (q / pOut) + δv.val * (q / pOut) + q % pOut =
          (target + δv).val * (q / pOut) + q := by
        rw [← add_mul, ← hv, add_mul, add_assoc, add_comm (pOut * _), Nat.mod_add_div]
      have hz : ((target.val * (q / pOut) : ℕ) : ZMod q) + ((δv.val * (q / pOut) : ℕ) : ZMod q) =
          (((target + δv).val * (q / pOut) : ℕ) : ZMod q) - ((q % pOut : ℕ) : ZMod q) := by
        have hc := congrArg (fun x : ℕ => (x : ZMod q)) hnat
        simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at hc
        linear_combination hc
      have hsum : (((target.val * (q / pOut) : ℕ) : ZMod q) • (1 : Negacyclic (ZMod q) d)) +
          (castPoly e + ((δv.val * (q / pOut) : ℕ) : ZMod q) • 1) =
          ((((target.val * (q / pOut) : ℕ) : ZMod q) + ((δv.val * (q / pOut) : ℕ) : ZMod q)) •
            1) + castPoly e := by
        rw [add_smul]
        abel
      rw [map_add, map_sub, hcast_smul, hcast_smul, hsum, hz, sub_smul]
      abel
    · rw [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Negacyclic.coeffs_one]
      have h1 := abs_sub (e.coeffs t) (((q % pOut : ℕ) : ℤ) * if t.val = 0 then 1 else 0)
      have hcast : ((b + q % pOut : ℕ) : ℤ) = (b : ℤ) + (q % pOut : ℕ) := by norm_cast
      split_ifs at h1 ⊢ <;> simp only [mul_one, mul_zero, Int.abs_natCast, abs_zero] at h1 ⊢
      · linarith [he t, hcast]
      · linarith [he t, hcast, Int.natCast_nonneg (q % pOut)]

/-- Guarded `k ≠ 0` wrapper around `toOuterMeasure_wopPBSEvalKeyLaw_bind_le` that drops all key,
secret, and index tails when `k = 0` and drops `δ_sIn` when `n ≤ W`. -/
private theorem toOuterMeasure_wopPBS_k_bind_le {n d q ℓBr ℓPf ℓKs k : ℕ} [NeZero q]
    (bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (idxErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓBr → Negacyclic ℤ d) × (Fin n → Fin ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓPf → Negacyclic ℤ d) × (Fin ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓKs → ℤ))
    (δ_sIn δ_S δ_idx δ_bk δ_pm δ_pb δ_ksk : ℝ≥0) (ev : Set Bool)
    (out : (Fin n → Bool) → Negacyclic ℤ d → (Fin n → ZMod q) → ℤ →
      CircuitBootKey n d q ℓBr ℓPf → LWEKeySwitchKey d n q ℓKs → Bool)
    (hsIn : k ≠ 0 → W < n → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (sBd : ℤ)} ≤ δ_S)
    (hidx : k ≠ 0 → idxErrLaw.toOuterMeasure {e | ¬ |e| ≤ (idxErrBd : ℤ)} ≤ δ_idx)
    (hbk : k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ brBd ∧ |(err.2 i j).coeffs r| ≤ brBd} ≤ δ_bk)
    (hpm : k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ pfBd) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ pfBd)} ≤ δ_pm)
    (hpb : k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ pfBd) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ pfBd)} ≤ δ_pb)
    (hksk : k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (ksBd : ℤ)} ≤ δ_ksk)
    (hgood : ∀ sIn S aIdx eIdx cbk ksk,
      (k ≠ 0 → BitString.weight sIn ≤ W) → (k ≠ 0 → ∀ r, |S.coeffs r| ≤ (sBd : ℤ)) →
      (k ≠ 0 → |eIdx| ≤ (idxErrBd : ℤ)) →
      (k ≠ 0 → ∃ eBr0 eBr1 em0 em1 eb0 eb1,
        IsCircuitBootKey bBr bPf sIn (castPoly S) cbk eBr0 eBr1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(eBr0 i j).coeffs r| ≤ brBd) ∧ (∀ i j r, |(eBr1 i j).coeffs r| ≤ brBd) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ pfBd) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ pfBd) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ pfBd) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ pfBd)) →
      (k ≠ 0 → ∃ eKsk,
        IsLWEKeySwitchKey bKs (binarySecret q sIn) (castPoly S).coeffs ksk eKsk ∧
        ∀ j r, |eKsk j r| ≤ ksBd) →
      out sIn S aIdx eIdx cbk ksk ∉ ev) :
    (sInLaw.bind fun sIn =>
      sRLWELaw.bind fun S =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun aIdx =>
          idxErrLaw.bind fun eIdx =>
            (wopPBSEvalKeyLaw bBr bPf bKs (castPoly S) sIn bkErrLaw pfksMaskErrLaw
              pfksBodyErrLaw kskErrLaw).bind fun ek =>
              PMF.pure (out sIn S aIdx eIdx ek.1 ek.2)).toOuterMeasure ev ≤
      ↑(if k ≠ 0 then
          (if W < n then δ_sIn else 0) + δ_S + δ_idx + δ_bk + δ_pm + δ_pb + δ_ksk
        else 0) := by
  by_cases hk : k = 0
  · subst hk
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun sIn =>
      PMF.toOuterMeasure_bind_le _ _ _ fun S =>
      PMF.toOuterMeasure_bind_le _ _ _ fun aIdx =>
      PMF.toOuterMeasure_bind_le _ _ _ fun eIdx =>
      PMF.toOuterMeasure_bind_le _ _ _ fun ek => by
        rw [PMF.toOuterMeasure_pure_apply, ite_eq_right
          (hgood sIn S aIdx eIdx ek.1 ek.2 (fun h => (h rfl).elim) (fun h => (h rfl).elim)
            (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim))]
  · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte]
    refine toOuterMeasure_wopPBSEvalKeyLaw_bind_le bBr bPf bKs sBd brBd pfBd ksBd sInLaw
      sRLWELaw idxErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
      {s | ¬ BitString.weight s ≤ W} {e | ¬ |e| ≤ (idxErrBd : ℤ)}
      (if W < n then δ_sIn else 0) δ_S δ_idx δ_bk δ_pm δ_pb δ_ksk ev out ?_
      (hS hk) (hidx hk) (hbk hk) (hpm hk) (hpb hk) (hksk hk)
      (fun sIn S aIdx eIdx cbk ksk hs hS' he hc hks =>
        hgood sIn S aIdx eIdx cbk ksk (fun _ => not_not.mp hs) (fun _ => hS')
          (fun _ => not_not.mp he) (fun _ => hc) (fun _ => hks))
    by_cases hW : W < n
    · simpa only [hW, ↓reduceIte] using hsIn hk hW
    · have hemp : {s : Fin n → Bool | ¬ BitString.weight s ≤ W} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact (BitString.weight_le_length s).trans (not_lt.mp hW)
      simp only [hW, ↓reduceIte, hemp, measure_empty, ENNReal.coe_zero, le_rfl]

/-- Packages a `(sIn, S, cbk, ksk)` tail witness into `ValidTFHEArrayKey` with per-bit extraction
and circuit-bootstrap margins evaluated at upper bound `W`. -/
private theorem validTFHEArrayKey_of_tails {n d q ℓBr ℓPf ℓKs : ℕ} [NeZero d]
    (k bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd : ℕ)
    (hqOdd : Odd q) (hqBr : q ≤ 2 ^ (ℓBr * bBr)) (hqPf : q ≤ 2 ^ (ℓPf * bPf))
    (hqKs : q ≤ 2 ^ (ℓKs * bKs))
    (hmarginEx : ∀ j : Fin k,
      d * (4 * extractBitShiftBound k q idxErrBd
        (pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd) j + q % 4) +
        q * (1 + W) < d * q)
    (hmarginCb : d * (4 * pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
      q * (1 + W) < d * q)
    (sIn : Fin n → Bool) (S : Negacyclic ℤ d)
    (cbk : CircuitBootKey n d q ℓBr ℓPf) (ksk : LWEKeySwitchKey d n q ℓKs)
    (hW : BitString.weight sIn ≤ W) (hS : ∀ r, |S.coeffs r| ≤ (sBd : ℤ))
    (hcbk : ∃ eBr0 eBr1 em0 em1 eb0 eb1,
      IsCircuitBootKey bBr bPf sIn (castPoly S) cbk eBr0 eBr1 em0 em1 eb0 eb1 ∧
      (∀ i j r, |(eBr0 i j).coeffs r| ≤ brBd) ∧ (∀ i j r, |(eBr1 i j).coeffs r| ≤ brBd) ∧
      (∀ i j r, |(em0 i j).coeffs r| ≤ pfBd) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ pfBd) ∧
      (∀ i j r, |(em1 i j).coeffs r| ≤ pfBd) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ pfBd))
    (hksk : ∃ eKsk,
      IsLWEKeySwitchKey bKs (binarySecret q sIn) (castPoly S).coeffs ksk eKsk ∧
      ∀ j r, |eKsk j r| ≤ ksBd) :
    ValidTFHEArrayKey k bBr bPf bKs sBd brBd pfBd ksBd idxErrBd sIn S cbk ksk :=
  ⟨hqOdd, hqBr, hqPf, hqKs, hS, hcbk, hksk,
    fun j => Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _) (hmarginEx j),
    Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _) hmarginCb⟩

/-! ### 2. Oblivious Array Read Failure Game and Bounds -/

/-- Probabilistic decoding-error game for `tfheArrayRead`: draws independent uniform RLWE masks
and errors `eArr ← PMF.piFin arrErrLaw` for all `2 ^ k` array slots, secrets `(sIn, S)`, index
mask and error `(aIdx, eIdx)`, and evaluation keys `ek ← wopPBSEvalKeyLaw`; runs `tfheArrayRead`
and returns `true` iff `ZMod.modulusSwitch pOut` fails to recover `vals[idx.val]`. -/
@[expose] noncomputable def tfheArrayReadFailureGame
    {n d ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (bBr bPf bOut ℓOut bKs : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (arrErrLaw : Fin (2 ^ k) → PMF (Negacyclic ℤ d)) (idxErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓBr → Negacyclic ℤ d) × (Fin n → Fin ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓPf → Negacyclic ℤ d) × (Fin ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓKs → ℤ))
    (vals : Vector (ZMod pOut) (2 ^ k)) (idx : Fin (2 ^ k)) : Game := do
  let aArr ← PMF.piFin fun _ : Fin (2 ^ k) => PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let eArr ← PMF.piFin arrErrLaw
  let sIn ← sInLaw
  let S ← sRLWELaw
  let aIdx ← PMF.uniformOfFintype (Fin n → ZMod q)
  let eIdx ← idxErrLaw
  let ek ← wopPBSEvalKeyLaw bBr bPf bKs (castPoly S) sIn bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw
  let arr : Vector (Ciphertext d q) (2 ^ k) := Vector.ofFn fun i =>
    ⟨aArr i, aArr i * castPoly S + (((vals[i.val].val * (q / pOut) : ℕ) : ZMod q) • 1) +
      castPoly (eArr i)⟩
  let ctIdx := lweEncrypt (binarySecret q sIn) aIdx
    (((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + (eIdx : ZMod q))
  let ctOut := tfheArrayRead k bBr bPf bOut ℓOut bKs ek.1 ek.2 arr ctIdx
  pure (decide (ZMod.modulusSwitch pOut ((ctOut.phase (castPoly S)).coeffs ⟨0, NeZero.pos d⟩) ≠
    vals[idx.val]))

/-- Single-slot tail union bound on `tfheArrayReadFailureGame`: absorbs unselected array entries
via `PMF.piFin_map_eval` (charging only `δ_arr` for `arrErrLaw idx`), guards all nontrivial
premises on `pOut ≠ 1 →` (`ZMod 1` collapse to `0`), guards key/index/modulus/margin premises on
`k ≠ 0 →`, and guards `hsIn` and `δ_sIn` on `W < n →`. -/
theorem succProbability_tfheArrayReadFailureGame_le
    {n d q ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d] [NeZero pOut] [NeZero q]
    (bBr bPf bOut ℓOut bKs W sBd brBd pfBd ksBd idxErrBd bArr : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (arrErrLaw : Fin (2 ^ k) → PMF (Negacyclic ℤ d)) (idxErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓBr → Negacyclic ℤ d) × (Fin n → Fin ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓPf → Negacyclic ℤ d) × (Fin ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓKs → ℤ))
    (vals : Vector (ZMod pOut) (2 ^ k)) (idx : Fin (2 ^ k))
    (hqOdd : pOut ≠ 1 → k ≠ 0 → Odd q)
    (hqBr : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓBr * bBr))
    (hqPf : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓPf * bPf))
    (hqKs : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓKs * bKs))
    (hqOut : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hmarginEx : pOut ≠ 1 → ∀ j : Fin k,
      d * (4 * extractBitShiftBound k q idxErrBd
        (pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd) j + q % 4) +
        q * (1 + W) < d * q)
    (hmarginCb : pOut ≠ 1 → k ≠ 0 →
      d * (4 * pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
        q * (1 + W) < d * q)
    (hdec : pOut ≠ 1 →
      2 * pOut * (bArr + k * cmuxStepNoise d bOut ℓOut
          (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd)) +
        2 * (pOut - 1) * (q % pOut) < q)
    (δ_arr δ_sIn δ_S δ_idx δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (harr : pOut ≠ 1 → (arrErrLaw idx).toOuterMeasure
      {e | ¬ ∀ t : Fin d, |e.coeffs t| ≤ (bArr : ℤ)} ≤ δ_arr)
    (hsIn : pOut ≠ 1 → k ≠ 0 → W < n →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : pOut ≠ 1 → k ≠ 0 →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (sBd : ℤ)} ≤ δ_S)
    (hidx : pOut ≠ 1 → k ≠ 0 → idxErrLaw.toOuterMeasure {e | ¬ |e| ≤ (idxErrBd : ℤ)} ≤ δ_idx)
    (hbk : pOut ≠ 1 → k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ brBd ∧ |(err.2 i j).coeffs r| ≤ brBd} ≤ δ_bk)
    (hpm : pOut ≠ 1 → k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ pfBd) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ pfBd)} ≤ δ_pm)
    (hpb : pOut ≠ 1 → k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ pfBd) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ pfBd)} ≤ δ_pb)
    (hksk : pOut ≠ 1 → k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (ksBd : ℤ)} ≤
      δ_ksk) :
    (tfheArrayReadFailureGame q bBr bPf bOut ℓOut bKs sInLaw sRLWELaw arrErrLaw idxErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw vals idx).succProbability ≤
      if pOut ≠ 1 then
        δ_arr + if k ≠ 0 then
          (if W < n then δ_sIn else 0) + δ_S + δ_idx + δ_bk + δ_pm + δ_pb + δ_ksk
        else 0
      else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hp : pOut = 1
  · subst hp
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, ENNReal.coe_zero,
      tfheArrayReadFailureGame, pmf_norm]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        rw [PMF.toOuterMeasure_pure_apply]
        simp [Subsingleton.elim (ZMod.modulusSwitch 1 _) vals[idx.val]]
  · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte, tfheArrayReadFailureGame, pmf_norm]
    have harr_idx : (PMF.piFin arrErrLaw).toOuterMeasure
        {e | ¬ ∀ t : Fin d, |(e idx).coeffs t| ≤ (bArr : ℤ)} ≤ δ_arr :=
      (PMF.toOuterMeasure_piFin_eval arrErrLaw idx _).trans_le (harr hp)
    refine PMF.toOuterMeasure_bind_le _ _ _ fun aArr =>
      ThresholdFHE.toOuterMeasure_bind_tail_le (PMF.piFin arrErrLaw) _
        (fun e => ∀ t : Fin d, |(e idx).coeffs t| ≤ (bArr : ℤ)) {true} harr_idx fun eArr heArr =>
      toOuterMeasure_wopPBS_k_bind_le bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd sInLaw
        sRLWELaw idxErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
        δ_sIn δ_S δ_idx δ_bk δ_pm δ_pb δ_ksk {true}
        (readOutFn bBr bPf bOut ℓOut bKs vals idx aArr eArr)
        (hsIn hp) (hS hp) (hidx hp) (hbk hp) (hpm hp) (hpb hp) (hksk hp)
        fun sIn S aIdx eIdx cbk ksk hW hS' heIdx hcbk hksk' => ?_
    have hok := tfheArrayRead_decode_correct k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd
      bArr sIn S cbk ksk (hqOut hp)
      (fun hk => validTFHEArrayKey_of_tails k bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd
        (hqOdd hp hk) (hqBr hp hk) (hqPf hp hk) (hqKs hp hk) (hmarginEx hp) (hmarginCb hp hk)
        sIn S cbk ksk (hW hk) (hS' hk) (hcbk hk) (hksk' hk))
      (Vector.ofFn fun i => ⟨aArr i, aArr i * castPoly S +
        (((vals[i.val].val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly (eArr i)⟩)
      idx vals[idx.val] (eArr idx)
      (by simpa only [Vector.getElem_ofFn] using rlwe_const_phase _ _ _ _) heArr
      (lweEncrypt (binarySecret q sIn) aIdx (((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx))
      eIdx (fun _ => phase_lweEncrypt _ _ _) heIdx (hdec hp)
    simpa only [readOutFn, Set.mem_singleton_iff, decide_eq_true_eq, not_not] using hok

/-- Independent sub-Gaussian specialization of `succProbability_tfheArrayReadFailureGame_le`:
models `arrErrLaw`, `sRLWELaw`, `bkErrLaw`, `pfksMaskErrLaw`, `pfksBodyErrLaw`, and `kskErrLaw`
as independent coordinate-product laws via `RLWE.toOuterMeasure_polyOfCoeffLaw_le`,
`bkErrLawOfCoeff_tail_subgaussian_le`, `pfksErrLaw_tail_subgaussian_le`, and
`kskErrLaw_tail_subgaussian_le` (with no positivity guards on `σ_* : ℝ≥0`). -/
theorem succProbability_tfheArrayReadFailureGame_le_of_subgaussian
    {n d q ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d] [NeZero pOut] [NeZero q]
    {Ω_arr Ω_S Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_arr] [MeasurableSpace Ω_arr] [MeasurableSingletonClass Ω_arr]
    [Finite Ω_S] [MeasurableSpace Ω_S] [MeasurableSingletonClass Ω_S]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (bBr bPf bOut ℓOut bKs W sBd brBd pfBd ksBd idxErrBd bArr : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (idxErrLaw : PMF ℤ)
    (val_arr : Ω_arr → ℤ) (μ_arr : Fin (2 ^ k) → Fin d → PMF Ω_arr) (σ_arr : ℝ≥0)
    (val_S : Ω_S → ℤ) (μ_S : Fin d → PMF Ω_S) (σ_S : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓBr → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓPf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓPf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓKs → PMF Ω_ks) (σ_ks : ℝ≥0)
    (vals : Vector (ZMod pOut) (2 ^ k)) (idx : Fin (2 ^ k))
    (hsub_arr : pOut ≠ 1 → ∀ r : Fin d,
      HasSubgaussianMGF (fun x => (val_arr x : ℝ)) (σ_arr ^ 2) (μ_arr idx r).toMeasure)
    (hsub_S : pOut ≠ 1 → k ≠ 0 → ∀ r : Fin d,
      HasSubgaussianMGF (fun x => (val_S x : ℝ)) (σ_S ^ 2) (μ_S r).toMeasure)
    (hsub_bk : pOut ≠ 1 → k ≠ 0 → ∀ i r,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i r).toMeasure)
    (hsub_pm : pOut ≠ 1 → k ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm r).toMeasure)
    (hsub_pb : pOut ≠ 1 → k ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb r).toMeasure)
    (hsub_ks : pOut ≠ 1 → k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hqOdd : pOut ≠ 1 → k ≠ 0 → Odd q)
    (hqBr : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓBr * bBr))
    (hqPf : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓPf * bPf))
    (hqKs : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓKs * bKs))
    (hqOut : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hmarginEx : pOut ≠ 1 → ∀ j : Fin k,
      d * (4 * extractBitShiftBound k q idxErrBd
        (pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd) j + q % 4) +
        q * (1 + W) < d * q)
    (hmarginCb : pOut ≠ 1 → k ≠ 0 →
      d * (4 * pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
        q * (1 + W) < d * q)
    (hdec : pOut ≠ 1 →
      2 * pOut * (bArr + k * cmuxStepNoise d bOut ℓOut
          (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd)) +
        2 * (pOut - 1) * (q % pOut) < q)
    (δ_sIn δ_idx : ℝ≥0)
    (hsIn : pOut ≠ 1 → k ≠ 0 → W < n →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hidx : pOut ≠ 1 → k ≠ 0 → idxErrLaw.toOuterMeasure {e | ¬ |e| ≤ (idxErrBd : ℤ)} ≤ δ_idx) :
    (tfheArrayReadFailureGame q bBr bPf bOut ℓOut bKs sInLaw
      ((PMF.pi μ_S).map fun ω => Negacyclic.ofCoeffs fun r => val_S (ω r))
      (fun i => (PMF.pi (μ_arr i)).map fun ω => Negacyclic.ofCoeffs fun r => val_arr (ω r))
      idxErrLaw (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb) ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r)))
      vals idx).succProbability ≤
      if pOut ≠ 1 then
        Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((bArr + 1 : ℕ) : ℝ) ^ 2 /
          (2 * (σ_arr : ℝ) ^ 2)))) +
        if k ≠ 0 then
          (if W < n then δ_sIn else 0) +
          Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((sBd + 1 : ℕ) : ℝ) ^ 2 /
            (2 * (σ_S : ℝ) ^ 2)))) +
          δ_idx +
          Real.toNNReal ((2 * n * ℓBr * d : ℝ) *
            (2 * Real.exp (-((brBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓPf * d : ℝ) *
            (2 * Real.exp (-((pfBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓPf * d : ℝ) *
            (2 * Real.exp (-((pfBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
          Real.toNNReal ((d * ℓKs : ℝ) *
            (2 * Real.exp (-((ksBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
        else 0
      else 0 :=
  succProbability_tfheArrayReadFailureGame_le bBr bPf bOut ℓOut bKs W sBd brBd pfBd ksBd idxErrBd
    bArr sInLaw _ _ idxErrLaw _ _ _ _ vals idx hqOdd hqBr hqPf hqKs hqOut hmarginEx hmarginCb
    hdec _ δ_sIn _ δ_idx _ _ _ _
    (fun hp => toOuterMeasure_polyOfCoeffLaw_le (μ_arr idx) val_arr σ_arr bArr (hsub_arr hp))
    hsIn
    (fun hp hk => toOuterMeasure_polyOfCoeffLaw_le μ_S val_S σ_S sBd (hsub_S hp hk))
    hidx
    (fun hp hk => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk brBd (hsub_bk hp hk))
    (fun hp hk => pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm pfBd (hsub_pm hp hk))
    (fun hp hk => pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb pfBd (hsub_pb hp hk))
    (fun hp hk => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks ksBd (hsub_ks hp hk))

/-- Exact `= 1` failure of `tfheArrayReadFailureGame` under a constant-slot error shift on the
selected slot `idx`: adding `(((δv.val * (q / pOut) : ℕ) : ℤ) • (1 : Negacyclic ℤ d))` for any
`δv ≠ 0` forces `ZMod.modulusSwitch pOut` to return `vals[idx.val] + δv ≠ vals[idx.val]` with
probability `1` (tracking the exact `q % pOut` wrap term, with no `pOut ∣ q` required). -/
theorem succProbability_tfheArrayReadFailureGame_shift_eq_one
    {n d q ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d] [NeZero pOut]
    (bBr bPf bOut ℓOut bKs W sBd brBd pfBd ksBd idxErrBd bArr : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (arrErrLaw : Fin (2 ^ k) → PMF (Negacyclic ℤ d)) (idxErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓBr → Negacyclic ℤ d) × (Fin n → Fin ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓPf → Negacyclic ℤ d) × (Fin ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓKs → ℤ))
    (vals : Vector (ZMod pOut) (2 ^ k)) (idx : Fin (2 ^ k)) (δv : ZMod pOut) (hδv : δv ≠ 0)
    (hqOdd : k ≠ 0 → Odd q)
    (hqBr : k ≠ 0 → q ≤ 2 ^ (ℓBr * bBr)) (hqPf : k ≠ 0 → q ≤ 2 ^ (ℓPf * bPf))
    (hqKs : k ≠ 0 → q ≤ 2 ^ (ℓKs * bKs)) (hqOut : k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (harr_supp : ∀ e ∈ (arrErrLaw idx).support, ∀ t : Fin d, |e.coeffs t| ≤ (bArr : ℤ))
    (hsIn_supp : k ≠ 0 → W < n → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : k ≠ 0 → ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (sBd : ℤ))
    (hidx_supp : k ≠ 0 → ∀ e ∈ idxErrLaw.support, |e| ≤ (idxErrBd : ℤ))
    (hbk_supp : k ≠ 0 → ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ brBd ∧ |(err.2 i j).coeffs r| ≤ brBd)
    (hpm_supp : k ≠ 0 → ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ pfBd)
    (hpb_supp : k ≠ 0 → ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ pfBd) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ pfBd)
    (hksk_supp : k ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (ksBd : ℤ))
    (hmarginEx : ∀ j : Fin k,
      d * (4 * extractBitShiftBound k q idxErrBd
        (pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd) j + q % 4) +
        q * (1 + W) < d * q)
    (hmarginCb : k ≠ 0 →
      d * (4 * pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
        q * (1 + W) < d * q)
    (hdec : 2 * pOut * ((bArr + q % pOut) + k * cmuxStepNoise d bOut ℓOut
        (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd)) +
      2 * (pOut - 1) * (q % pOut) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    (tfheArrayReadFailureGame q bBr bPf bOut ℓOut bKs sInLaw sRLWELaw
      (fun i => if i = idx then
          (arrErrLaw idx).map (· + (((δv.val * (q / pOut) : ℕ) : ℤ) • (1 : Negacyclic ℤ d)))
        else arrErrLaw i)
      idxErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw vals idx).succProbability = 1 := by
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [tfheArrayReadFailureGame, pmf_norm]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun aArr => ?_
  let sh : Negacyclic ℤ d := (((δv.val * (q / pOut) : ℕ) : ℤ) • (1 : Negacyclic ℤ d))
  let laws : Fin (2 ^ k) → PMF (Negacyclic ℤ d) :=
    fun i => if i = idx then (arrErrLaw idx).map (· + sh) else arrErrLaw i
  have harr_pi : (PMF.piFin laws).toOuterMeasure
      {e | ¬ ∀ t : Fin d, |(e idx - sh).coeffs t| ≤ (bArr : ℤ)} ≤ (0 : ℝ≥0) := by
    have h1 := PMF.toOuterMeasure_piFin_eval laws idx
      {y | ¬ ∀ t : Fin d, |(y - sh).coeffs t| ≤ (bArr : ℤ)}
    have h2 : (laws idx).toOuterMeasure
        {y | ¬ ∀ t : Fin d, |(y - sh).coeffs t| ≤ (bArr : ℤ)} ≤ (0 : ℝ≥0) := by
      simpa only [laws, ite_eq_left rfl] using
        ThresholdFHE.toOuterMeasure_shift_le_zero (arrErrLaw idx) sh
          (good := fun y => ∀ t : Fin d, |y.coeffs t| ≤ (bArr : ℤ)) harr_supp
    exact h1.trans_le h2
  refine (ThresholdFHE.toOuterMeasure_bind_tail_le (PMF.piFin laws) _
    (fun e => ∀ t : Fin d, |(e idx - sh).coeffs t| ≤ (bArr : ℤ)) {false}
    (δ := 0) (err := 0) harr_pi fun eArr heArr =>
    (toOuterMeasure_wopPBS_k_bind_le bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd sInLaw
      sRLWELaw idxErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw 0 0 0 0 0 0 0 {false}
      (readOutFn bBr bPf bOut ℓOut bKs vals idx aArr eArr)
      (fun hk hW => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hsIn_supp hk hW))
      (fun hk => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hS_supp hk))
      (fun hk => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hidx_supp hk))
      (fun hk => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hbk_supp hk))
      (fun hk => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hpm_supp hk))
      (fun hk => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hpb_supp hk))
      (fun hk => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp hk))
      fun sIn S aIdx eIdx cbk ksk hW hS' heIdx hcbk hksk' => ?_).trans_eq (by simp)).trans_eq
    (by simp)
  obtain ⟨e', hph', he'⟩ :=
    shift_const_slot_phase (q := q) vals[idx.val] δv (eArr idx - sh) heArr
  rw [sub_add_cancel] at hph'
  have hok := tfheArrayRead_decode_correct k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd idxErrBd
    (bArr + q % pOut) sIn S cbk ksk hqOut
    (fun hk => validTFHEArrayKey_of_tails k bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd
      (hqOdd hk) (hqBr hk) (hqPf hk) (hqKs hk) hmarginEx (hmarginCb hk)
      sIn S cbk ksk (hW hk) (hS' hk) (hcbk hk) (hksk' hk))
    (Vector.ofFn fun i => ⟨aArr i, aArr i * castPoly S +
      (((vals[i.val].val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly (eArr i)⟩)
    idx (vals[idx.val] + δv) e'
    (by simpa only [Vector.getElem_ofFn] using
      (rlwe_const_phase (aArr idx) S (eArr idx) vals[idx.val]).trans hph')
    he'
    (lweEncrypt (binarySecret q sIn) aIdx (((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx))
    eIdx (fun _ => phase_lweEncrypt _ _ _) heIdx hdec
  change ¬ (decide (ZMod.modulusSwitch pOut _ ≠ vals[idx.val]) = false)
  rw [hok]
  simp [hδv]

/-! ### 3. Oblivious Array Write Failure Game and Bounds -/

/-- Probabilistic decoding-error game for a fixed queried slot `j` of `tfheArrayWrite`: draws
independent uniform RLWE masks and errors for the `2 ^ k` array slots and the written value
`ctVal`, secrets `(sIn, S)`, index mask and error `(aIdx, eIdx)`, and evaluation keys
`ek ← wopPBSEvalKeyLaw`; runs `tfheArrayWrite` and returns `true` iff `ZMod.modulusSwitch pOut`
at slot `j` fails to recover `if j = idx then newVal else vals[j.val]`. -/
@[expose] noncomputable def tfheArrayWriteFailureGame
    {n d ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (bBr bPf bOut ℓOut bKs : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (arrErrLaw : Fin (2 ^ k) → PMF (Negacyclic ℤ d)) (valErrLaw : PMF (Negacyclic ℤ d))
    (idxErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓBr → Negacyclic ℤ d) × (Fin n → Fin ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓPf → Negacyclic ℤ d) × (Fin ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓKs → ℤ)) (vals : Vector (ZMod pOut) (2 ^ k))
    (idx j : Fin (2 ^ k)) (newVal : ZMod pOut) : Game := do
  let aArr ← PMF.piFin fun _ : Fin (2 ^ k) => PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let eArr ← PMF.piFin arrErrLaw
  let aVal ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let eVal ← valErrLaw
  let sIn ← sInLaw
  let S ← sRLWELaw
  let aIdx ← PMF.uniformOfFintype (Fin n → ZMod q)
  let eIdx ← idxErrLaw
  let ek ← wopPBSEvalKeyLaw bBr bPf bKs (castPoly S) sIn bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw
  let arr : Vector (Ciphertext d q) (2 ^ k) := Vector.ofFn fun i =>
    ⟨aArr i, aArr i * castPoly S + (((vals[i.val].val * (q / pOut) : ℕ) : ZMod q) • 1) +
      castPoly (eArr i)⟩
  let ctIdx := lweEncrypt (binarySecret q sIn) aIdx
    (((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + (eIdx : ZMod q))
  let ctVal : Ciphertext d q :=
    ⟨aVal, aVal * castPoly S + (((newVal.val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly eVal⟩
  let ctOut := (tfheArrayWrite k bBr bPf bOut ℓOut bKs ek.1 ek.2 arr ctIdx ctVal)[j.val]
  pure (decide (ZMod.modulusSwitch pOut ((ctOut.phase (castPoly S)).coeffs ⟨0, NeZero.pos d⟩) ≠
    if j = idx then newVal else vals[j.val]))

/-- Single-slot tail union bound on `tfheArrayWriteFailureGame`: absorbs unselected array entries
and unused value/slot laws so slot `j` charges only `if j = idx then δ_val else δ_arr`, guards
all nontrivial premises on `pOut ≠ 1 →`, key/index/modulus/margin premises on `k ≠ 0 →`, `hsIn`
on `W < n →`, `harr` on `j ≠ idx →`, and `hVal` on `j = idx →`. -/
theorem succProbability_tfheArrayWriteFailureGame_le
    {n d q ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d] [NeZero pOut] [NeZero q]
    (bBr bPf bOut ℓOut bKs W sBd brBd pfBd ksBd idxErrBd bArr bVal : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (arrErrLaw : Fin (2 ^ k) → PMF (Negacyclic ℤ d)) (valErrLaw : PMF (Negacyclic ℤ d))
    (idxErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓBr → Negacyclic ℤ d) × (Fin n → Fin ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓPf → Negacyclic ℤ d) × (Fin ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓKs → ℤ)) (vals : Vector (ZMod pOut) (2 ^ k))
    (idx j : Fin (2 ^ k)) (newVal : ZMod pOut)
    (hqOdd : pOut ≠ 1 → k ≠ 0 → Odd q)
    (hqBr : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓBr * bBr))
    (hqPf : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓPf * bPf))
    (hqKs : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓKs * bKs))
    (hqOut : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hmarginEx : pOut ≠ 1 → ∀ r : Fin k,
      d * (4 * extractBitShiftBound k q idxErrBd
        (pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd) r + q % 4) +
        q * (1 + W) < d * q)
    (hmarginCb : pOut ≠ 1 → k ≠ 0 →
      d * (4 * pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
        q * (1 + W) < d * q)
    (hdec : pOut ≠ 1 →
      2 * pOut * ((if j = idx then bVal else bArr) + k * cmuxStepNoise d bOut ℓOut
          (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd)) +
        2 * (pOut - 1) * (q % pOut) < q)
    (δ_arr δ_val δ_sIn δ_S δ_idx δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (harr : pOut ≠ 1 → j ≠ idx → (arrErrLaw j).toOuterMeasure
      {e | ¬ ∀ t : Fin d, |e.coeffs t| ≤ (bArr : ℤ)} ≤ δ_arr)
    (hVal : pOut ≠ 1 → j = idx → valErrLaw.toOuterMeasure
      {e | ¬ ∀ t : Fin d, |e.coeffs t| ≤ (bVal : ℤ)} ≤ δ_val)
    (hsIn : pOut ≠ 1 → k ≠ 0 → W < n →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : pOut ≠ 1 → k ≠ 0 →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (sBd : ℤ)} ≤ δ_S)
    (hidx : pOut ≠ 1 → k ≠ 0 → idxErrLaw.toOuterMeasure {e | ¬ |e| ≤ (idxErrBd : ℤ)} ≤ δ_idx)
    (hbk : pOut ≠ 1 → k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i r c,
        |(err.1 i r).coeffs c| ≤ brBd ∧ |(err.2 i r).coeffs c| ≤ brBd} ≤ δ_bk)
    (hpm : pOut ≠ 1 → k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ pfBd) ∧
        ∀ r c, |(err.2 r).coeffs c| ≤ pfBd)} ≤ δ_pm)
    (hpb : pOut ≠ 1 → k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ pfBd) ∧
        ∀ r c, |(err.2 r).coeffs c| ≤ pfBd)} ≤ δ_pb)
    (hksk : pOut ≠ 1 → k ≠ 0 → kskErrLaw.toOuterMeasure {err | ¬ ∀ r c, |err r c| ≤ (ksBd : ℤ)} ≤
      δ_ksk) :
    (tfheArrayWriteFailureGame q bBr bPf bOut ℓOut bKs sInLaw sRLWELaw arrErrLaw valErrLaw
      idxErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw vals idx j
      newVal).succProbability ≤
      if pOut ≠ 1 then
        (if j = idx then δ_val else δ_arr) + if k ≠ 0 then
          (if W < n then δ_sIn else 0) + δ_S + δ_idx + δ_bk + δ_pm + δ_pb + δ_ksk
        else 0
      else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hp : pOut = 1
  · subst hp
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, ENNReal.coe_zero,
      tfheArrayWriteFailureGame, pmf_norm]
    exact PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        rw [PMF.toOuterMeasure_pure_apply]
        simp [Subsingleton.elim (ZMod.modulusSwitch 1 _) (if j = idx then newVal else vals[j.val])]
  · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte, tfheArrayWriteFailureGame, pmf_norm]
    have hstep (aArr : Fin (2 ^ k) → Negacyclic (ZMod q) d) (eArr : Fin (2 ^ k) → Negacyclic ℤ d)
        (aVal : Negacyclic (ZMod q) d) (eVal : Negacyclic ℤ d)
        (heArr : j ≠ idx → ∀ t : Fin d, |(eArr j).coeffs t| ≤ (bArr : ℤ))
        (heVal : j = idx → ∀ t : Fin d, |eVal.coeffs t| ≤ (bVal : ℤ)) :=
      toOuterMeasure_wopPBS_k_bind_le bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd sInLaw
        sRLWELaw idxErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
        δ_sIn δ_S δ_idx δ_bk δ_pm δ_pb δ_ksk {true}
        (writeOutFn bBr bPf bOut ℓOut bKs vals idx j newVal aArr eArr aVal eVal)
        (hsIn hp) (hS hp) (hidx hp) (hbk hp) (hpm hp) (hpb hp) (hksk hp)
        fun sIn S aIdx eIdx cbk ksk hW hS' heIdx hcbk hksk' => by
          have hok := tfheArrayWrite_decode_correct k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd
            idxErrBd bArr bVal sIn S cbk ksk (hqOut hp)
            (fun hk => validTFHEArrayKey_of_tails k bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd
              (hqOdd hp hk) (hqBr hp hk) (hqPf hp hk) (hqKs hp hk)
              (hmarginEx hp) (hmarginCb hp hk)
              sIn S cbk ksk (hW hk) (hS' hk) (hcbk hk) (hksk' hk))
            (Vector.ofFn fun i => ⟨aArr i, aArr i * castPoly S +
              (((vals[i.val].val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly (eArr i)⟩)
            idx j vals[j.val]
            (fun hj => ⟨eArr j, by simpa only [Vector.getElem_ofFn] using rlwe_const_phase _ _ _ _,
              heArr hj⟩)
            (lweEncrypt (binarySecret q sIn) aIdx (((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx))
            eIdx (fun _ => phase_lweEncrypt _ _ _) heIdx
            ⟨aVal, aVal * castPoly S + (((newVal.val * (q / pOut) : ℕ) : ZMod q) • 1) +
              castPoly eVal⟩
            newVal (fun hj => ⟨eVal, rlwe_const_phase _ _ _ _, heVal hj⟩) (hdec hp)
          simpa only [writeOutFn, Set.mem_singleton_iff, decide_eq_true_eq, not_not] using hok
    refine PMF.toOuterMeasure_bind_le _ _ _ fun aArr => ?_
    by_cases hj : j = idx
    · rw [show (if j = idx then δ_val else δ_arr) = δ_val from ite_eq_left hj]
      exact PMF.toOuterMeasure_bind_le _ _ _ fun eArr =>
        PMF.toOuterMeasure_bind_le _ _ _ fun aVal =>
        ThresholdFHE.toOuterMeasure_bind_tail_le valErrLaw _
          (fun e => ∀ t : Fin d, |e.coeffs t| ≤ (bVal : ℤ)) {true} (δ := δ_val) (hVal hp hj)
          fun eVal heVal => hstep aArr eArr aVal eVal (fun h => (h hj).elim) (fun _ => heVal)
    · rw [show (if j = idx then δ_val else δ_arr) = δ_arr from ite_eq_right hj]
      exact ThresholdFHE.toOuterMeasure_bind_tail_le (PMF.piFin arrErrLaw) _
        (fun e => ∀ t : Fin d, |(e j).coeffs t| ≤ (bArr : ℤ)) {true} (δ := δ_arr)
        ((PMF.toOuterMeasure_piFin_eval arrErrLaw j _).trans_le (harr hp hj))
        fun eArr heArr =>
        PMF.toOuterMeasure_bind_le _ _ _ fun aVal =>
        PMF.toOuterMeasure_bind_le _ _ _ fun eVal =>
        hstep aArr eArr aVal eVal (fun _ => heArr) (fun h => (hj h).elim)

/-- Independent sub-Gaussian specialization of `succProbability_tfheArrayWriteFailureGame_le`:
models `arrErrLaw`, `valErrLaw`, `sRLWELaw`, `bkErrLaw`, `pfksMaskErrLaw`, `pfksBodyErrLaw`, and
`kskErrLaw` as independent coordinate-product laws (with no positivity guards on `σ_* : ℝ≥0`). -/
theorem succProbability_tfheArrayWriteFailureGame_le_of_subgaussian
    {n d q ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d] [NeZero pOut] [NeZero q]
    {Ω_arr Ω_val Ω_S Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_arr] [MeasurableSpace Ω_arr] [MeasurableSingletonClass Ω_arr]
    [Finite Ω_val] [MeasurableSpace Ω_val] [MeasurableSingletonClass Ω_val]
    [Finite Ω_S] [MeasurableSpace Ω_S] [MeasurableSingletonClass Ω_S]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (bBr bPf bOut ℓOut bKs W sBd brBd pfBd ksBd idxErrBd bArr bVal : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (idxErrLaw : PMF ℤ)
    (val_arr : Ω_arr → ℤ) (μ_arr : Fin (2 ^ k) → Fin d → PMF Ω_arr) (σ_arr : ℝ≥0)
    (val_val : Ω_val → ℤ) (μ_val : Fin d → PMF Ω_val) (σ_val : ℝ≥0)
    (val_S : Ω_S → ℤ) (μ_S : Fin d → PMF Ω_S) (σ_S : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓBr → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓPf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓPf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓKs → PMF Ω_ks) (σ_ks : ℝ≥0)
    (vals : Vector (ZMod pOut) (2 ^ k)) (idx j : Fin (2 ^ k)) (newVal : ZMod pOut)
    (hsub_arr : pOut ≠ 1 → j ≠ idx → ∀ r : Fin d,
      HasSubgaussianMGF (fun x => (val_arr x : ℝ)) (σ_arr ^ 2) (μ_arr j r).toMeasure)
    (hsub_val : pOut ≠ 1 → j = idx → ∀ r : Fin d,
      HasSubgaussianMGF (fun x => (val_val x : ℝ)) (σ_val ^ 2) (μ_val r).toMeasure)
    (hsub_S : pOut ≠ 1 → k ≠ 0 → ∀ r : Fin d,
      HasSubgaussianMGF (fun x => (val_S x : ℝ)) (σ_S ^ 2) (μ_S r).toMeasure)
    (hsub_bk : pOut ≠ 1 → k ≠ 0 → ∀ i r,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i r).toMeasure)
    (hsub_pm : pOut ≠ 1 → k ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm r).toMeasure)
    (hsub_pb : pOut ≠ 1 → k ≠ 0 → ∀ r,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb r).toMeasure)
    (hsub_ks : pOut ≠ 1 → k ≠ 0 → ∀ rc,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks rc).toMeasure)
    (hqOdd : pOut ≠ 1 → k ≠ 0 → Odd q)
    (hqBr : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓBr * bBr))
    (hqPf : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓPf * bPf))
    (hqKs : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓKs * bKs))
    (hqOut : pOut ≠ 1 → k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (hmarginEx : pOut ≠ 1 → ∀ r : Fin k,
      d * (4 * extractBitShiftBound k q idxErrBd
        (pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd) r + q % 4) +
        q * (1 + W) < d * q)
    (hmarginCb : pOut ≠ 1 → k ≠ 0 →
      d * (4 * pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
        q * (1 + W) < d * q)
    (hdec : pOut ≠ 1 →
      2 * pOut * ((if j = idx then bVal else bArr) + k * cmuxStepNoise d bOut ℓOut
          (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd)) +
        2 * (pOut - 1) * (q % pOut) < q)
    (δ_sIn δ_idx : ℝ≥0)
    (hsIn : pOut ≠ 1 → k ≠ 0 → W < n →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hidx : pOut ≠ 1 → k ≠ 0 → idxErrLaw.toOuterMeasure {e | ¬ |e| ≤ (idxErrBd : ℤ)} ≤ δ_idx) :
    (tfheArrayWriteFailureGame q bBr bPf bOut ℓOut bKs sInLaw
      ((PMF.pi μ_S).map fun ω => Negacyclic.ofCoeffs fun r => val_S (ω r))
      (fun i => (PMF.pi (μ_arr i)).map fun ω => Negacyclic.ofCoeffs fun r => val_arr (ω r))
      ((PMF.pi μ_val).map fun ω => Negacyclic.ofCoeffs fun r => val_val (ω r))
      idxErrLaw (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb) ((PMF.pi μ_ks).map fun ω r c => val_ks (ω (r, c)))
      vals idx j newVal).succProbability ≤
      if pOut ≠ 1 then
        (if j = idx then
          Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((bVal + 1 : ℕ) : ℝ) ^ 2 /
            (2 * (σ_val : ℝ) ^ 2))))
        else
          Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((bArr + 1 : ℕ) : ℝ) ^ 2 /
            (2 * (σ_arr : ℝ) ^ 2))))) +
        if k ≠ 0 then
          (if W < n then δ_sIn else 0) +
          Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((sBd + 1 : ℕ) : ℝ) ^ 2 /
            (2 * (σ_S : ℝ) ^ 2)))) +
          δ_idx +
          Real.toNNReal ((2 * n * ℓBr * d : ℝ) *
            (2 * Real.exp (-((brBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓPf * d : ℝ) *
            (2 * Real.exp (-((pfBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓPf * d : ℝ) *
            (2 * Real.exp (-((pfBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
          Real.toNNReal ((d * ℓKs : ℝ) *
            (2 * Real.exp (-((ksBd + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
        else 0
      else 0 :=
  succProbability_tfheArrayWriteFailureGame_le bBr bPf bOut ℓOut bKs W sBd brBd pfBd ksBd idxErrBd
    bArr bVal sInLaw _ _ _ idxErrLaw _ _ _ _ vals idx j newVal hqOdd hqBr hqPf hqKs hqOut
    hmarginEx hmarginCb hdec _ _ δ_sIn _ δ_idx _ _ _ _
    (fun hp hj => toOuterMeasure_polyOfCoeffLaw_le (μ_arr j) val_arr σ_arr bArr (hsub_arr hp hj))
    (fun hp hj => toOuterMeasure_polyOfCoeffLaw_le μ_val val_val σ_val bVal (hsub_val hp hj))
    hsIn
    (fun hp hk => toOuterMeasure_polyOfCoeffLaw_le μ_S val_S σ_S sBd (hsub_S hp hk))
    hidx
    (fun hp hk => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk brBd (hsub_bk hp hk))
    (fun hp hk => pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm pfBd (hsub_pm hp hk))
    (fun hp hk => pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb pfBd (hsub_pb hp hk))
    (fun hp hk => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks ksBd (hsub_ks hp hk))

/-- Exact `= 1` failure of `tfheArrayWriteFailureGame` under a constant-slot error shift on the
active source for slot `j` (`valErrLaw` when `j = idx`, `arrErrLaw j` when `j ≠ idx`): adding
`(((δv.val * (q / pOut) : ℕ) : ℤ) • (1 : Negacyclic ℤ d))` for any `δv ≠ 0` forces decoding to
`target + δv ≠ target` with probability `1` (tracking `q % pOut`, with no `pOut ∣ q` required). -/
theorem succProbability_tfheArrayWriteFailureGame_shift_eq_one
    {n d q ℓBr ℓPf ℓKs k pOut : ℕ} [NeZero d] [NeZero pOut]
    (bBr bPf bOut ℓOut bKs W sBd brBd pfBd ksBd idxErrBd bArr bVal : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (arrErrLaw : Fin (2 ^ k) → PMF (Negacyclic ℤ d)) (valErrLaw : PMF (Negacyclic ℤ d))
    (idxErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓBr → Negacyclic ℤ d) × (Fin n → Fin ℓBr → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓPf → Negacyclic ℤ d) × (Fin ℓPf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓKs → ℤ))
    (vals : Vector (ZMod pOut) (2 ^ k)) (idx j : Fin (2 ^ k)) (newVal δv : ZMod pOut)
    (hδv : δv ≠ 0)
    (hqOdd : k ≠ 0 → Odd q)
    (hqBr : k ≠ 0 → q ≤ 2 ^ (ℓBr * bBr)) (hqPf : k ≠ 0 → q ≤ 2 ^ (ℓPf * bPf))
    (hqKs : k ≠ 0 → q ≤ 2 ^ (ℓKs * bKs)) (hqOut : k ≠ 0 → q ≤ 2 ^ (ℓOut * bOut))
    (harr_supp : j ≠ idx → ∀ e ∈ (arrErrLaw j).support, ∀ t : Fin d, |e.coeffs t| ≤ (bArr : ℤ))
    (hval_supp : j = idx → ∀ e ∈ valErrLaw.support, ∀ t : Fin d, |e.coeffs t| ≤ (bVal : ℤ))
    (hsIn_supp : k ≠ 0 → W < n → ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : k ≠ 0 → ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (sBd : ℤ))
    (hidx_supp : k ≠ 0 → ∀ e ∈ idxErrLaw.support, |e| ≤ (idxErrBd : ℤ))
    (hbk_supp : k ≠ 0 → ∀ err ∈ bkErrLaw.support,
      ∀ i r c, |(err.1 i r).coeffs c| ≤ brBd ∧ |(err.2 i r).coeffs c| ≤ brBd)
    (hpm_supp : k ≠ 0 → ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i r c, |(err.1 i r).coeffs c| ≤ pfBd) ∧ ∀ r c, |(err.2 r).coeffs c| ≤ pfBd)
    (hpb_supp : k ≠ 0 → ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i r c, |(err.1 i r).coeffs c| ≤ pfBd) ∧ ∀ r c, |(err.2 r).coeffs c| ≤ pfBd)
    (hksk_supp : k ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ r c, |err r c| ≤ (ksBd : ℤ))
    (hmarginEx : ∀ r : Fin k,
      d * (4 * extractBitShiftBound k q idxErrBd
        (pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd) r + q % 4) +
        q * (1 + W) < d * q)
    (hmarginCb : k ≠ 0 →
      d * (4 * pbsNoiseBound n d bBr ℓBr brBd bKs ℓKs ksBd + q % 4) +
        q * (1 + W) < d * q)
    (hdec : 2 * pOut * (((if j = idx then bVal else bArr) + q % pOut) +
        k * cmuxStepNoise d bOut ℓOut
          (circuitBootNoiseBound n d bBr ℓBr brBd sBd bPf ℓPf pfBd)) +
      2 * (pOut - 1) * (q % pOut) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let sh := (((δv.val * (q / pOut) : ℕ) : ℤ) • (1 : Negacyclic ℤ d))
    (tfheArrayWriteFailureGame q bBr bPf bOut ℓOut bKs sInLaw sRLWELaw
      (fun i => if j ≠ idx ∧ i = j then (arrErrLaw j).map (· + sh) else arrErrLaw i)
      (if j = idx then valErrLaw.map (· + sh) else valErrLaw)
      idxErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw vals idx j
      newVal).succProbability = 1 := by
  intro _ sh
  have : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [tfheArrayWriteFailureGame, pmf_norm]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun aArr => ?_
  have hstep (eArr : Fin (2 ^ k) → Negacyclic ℤ d) (aVal : Negacyclic (ZMod q) d) (eVal)
      (heArr : j ≠ idx → ∀ t, |(eArr j - sh).coeffs t| ≤ (bArr : ℤ))
      (heVal : j = idx → ∀ t, |(eVal - sh).coeffs t| ≤ (bVal : ℤ)) :
      (sInLaw.bind fun sIn => sRLWELaw.bind fun S => (PMF.uniformOfFintype _).bind fun aIdx =>
        idxErrLaw.bind fun eIdx => (wopPBSEvalKeyLaw bBr bPf bKs (castPoly S) sIn bkErrLaw
          pfksMaskErrLaw pfksBodyErrLaw kskErrLaw).bind fun ek => PMF.pure (writeOutFn bBr bPf bOut
            ℓOut bKs vals idx j newVal aArr eArr aVal eVal sIn S aIdx eIdx ek.1 ek.2)
      ).toOuterMeasure {false} ≤ (0 : ℝ≥0) := by
    let supp {α : Type} {μ : PMF α} {P : α → Prop} :=
      @ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp α μ P
    refine (toOuterMeasure_wopPBS_k_bind_le bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd sInLaw
      sRLWELaw idxErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw 0 0 0 0 0 0 0 {false}
      (writeOutFn bBr bPf bOut ℓOut bKs vals idx j newVal aArr eArr aVal eVal)
      (fun hk hW => supp (hsIn_supp hk hW)) (fun hk => supp (hS_supp hk))
      (fun hk => supp (hidx_supp hk)) (fun hk => supp (hbk_supp hk))
      (fun hk => supp (hpm_supp hk)) (fun hk => supp (hpb_supp hk))
      (fun hk => supp (hksk_supp hk)) fun sIn S aIdx eIdx cbk ksk hW hS' heIdx hcbk hksk' => by
        have hok := tfheArrayWrite_decode_correct k bBr bPf bOut ℓOut bKs sBd brBd pfBd ksBd
          idxErrBd (bArr + q % pOut) (bVal + q % pOut) sIn S cbk ksk hqOut
          (fun hk => validTFHEArrayKey_of_tails k bBr bPf bKs W sBd brBd pfBd ksBd idxErrBd
            (hqOdd hk) (hqBr hk) (hqPf hk) (hqKs hk) hmarginEx (hmarginCb hk) sIn S cbk ksk
            (hW hk) (hS' hk) (hcbk hk) (hksk' hk))
          (Vector.ofFn fun i => ⟨aArr i, aArr i * castPoly S +
            (((vals[i.val].val * (q / pOut) : ℕ) : ZMod q) • 1) + castPoly (eArr i)⟩)
          idx j (vals[j.val] + δv) (fun hj =>
            let ⟨e', hp, he'⟩ :=
              shift_const_slot_phase (q := q) vals[j.val] δv (eArr j - sh) (heArr hj)
            ⟨e', by simpa only [Vector.getElem_ofFn] using
              (rlwe_const_phase _ _ _ _).trans (sub_add_cancel (eArr j) sh ▸ hp), he'⟩)
          (lweEncrypt (binarySecret q sIn) aIdx (((idx.val * (q / 2 ^ k) : ℕ) : ZMod q) + eIdx))
          eIdx (fun _ => phase_lweEncrypt _ _ _) heIdx
          ⟨aVal, aVal * castPoly S + (((newVal.val * (q / pOut) : ℕ) : ZMod q) • 1) +
            castPoly eVal⟩ (newVal + δv) (fun hj =>
            let ⟨e', hp, he'⟩ :=
              shift_const_slot_phase (q := q) newVal δv (eVal - sh) (heVal hj)
            ⟨e', (rlwe_const_phase _ _ _ _).trans (sub_add_cancel eVal sh ▸ hp), he'⟩)
          (by split_ifs at hdec ⊢ <;> exact hdec)
        simpa only [writeOutFn, Set.mem_singleton_iff, Bool.not_eq_false, decide_eq_true_eq,
          hok] using (by by_cases hj : j = idx <;> simp [hj, hδv] :
            (if j = idx then newVal + δv else vals[j.val] + δv) ≠
              if j = idx then newVal else vals[j.val])).trans_eq (by simp only [add_zero, ite_self])
  by_cases hj : j = idx
  · refine PMF.toOuterMeasure_bind_le _ _ _ fun eArr => PMF.toOuterMeasure_bind_le _ _ _ fun aVal =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le _ _ (fun e => ∀ t, |(e - sh).coeffs t| ≤ (bVal : ℤ))
        {false} (δ := 0) (err := 0) (by
          simpa only [ite_eq_left hj] using
            ThresholdFHE.toOuterMeasure_shift_le_zero valErrLaw sh
              (good := fun y => ∀ t, |y.coeffs t| ≤ (bVal : ℤ)) (hval_supp hj)) fun eVal heVal =>
        hstep eArr aVal eVal (fun h => (h hj).elim) (fun _ => heVal)).trans_eq (by simp)
  · let laws : Fin (2 ^ k) → PMF (Negacyclic ℤ d) :=
      fun i => if j ≠ idx ∧ i = j then (arrErrLaw j).map (· + sh) else arrErrLaw i
    have harr_pi : (PMF.piFin laws).toOuterMeasure
        {e | ¬ ∀ t, |(e j - sh).coeffs t| ≤ (bArr : ℤ)} ≤ (0 : ℝ≥0) :=
      (PMF.toOuterMeasure_piFin_eval laws j
        {y | ¬ ∀ t, |(y - sh).coeffs t| ≤ (bArr : ℤ)}).trans_le (by
        simpa only [laws, ite_eq_left (And.intro hj rfl)] using
          ThresholdFHE.toOuterMeasure_shift_le_zero (arrErrLaw j) sh
            (good := fun y => ∀ t, |y.coeffs t| ≤ (bArr : ℤ)) (harr_supp hj))
    exact (ThresholdFHE.toOuterMeasure_bind_tail_le (PMF.piFin laws) _
        (fun e => ∀ t, |(e j - sh).coeffs t| ≤ (bArr : ℤ)) {false} (δ := 0) (err := 0)
        harr_pi fun eArr heArr =>
      PMF.toOuterMeasure_bind_le _ _ _ fun aVal => PMF.toOuterMeasure_bind_le _ _ _ fun eVal =>
      hstep eArr aVal eVal (fun _ => heArr) (fun h => (hj h).elim)).trans_eq (by simp)

/-! ### 4. Closed Non-Vacuous and Boundary Witnesses -/

private def waBit (b : Bool) : ℤ := if b then 1 else -1

private theorem waBit_abs_le (b : Bool) {B : ℕ} (hB : 1 ≤ B) : |waBit b| ≤ (B : ℤ) := by
  have h1 : |waBit b| ≤ 1 := by cases b <;> decide
  omega

private noncomputable def waSIn : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private noncomputable def waPoly : PMF (Negacyclic ℤ 16) :=
  (PMF.pi fun _ : Fin 16 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => waBit (ω r)

private noncomputable def waIdx : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map waBit

private noncomputable def waBK :=
  bkErrLawOfCoeff (n := 2) (d := 16) (ℓ := 10) waBit (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def waPFKS :=
  pfksErrLawOfCoeff (n := 16) (d := 16) (ℓ := 10) waBit (fun _ => PMF.uniformOfFintype Bool)

private noncomputable def waKSK : PMF (Fin 16 → Fin 10 → ℤ) :=
  (PMF.pi fun _ : Fin 16 × Fin 10 => PMF.uniformOfFintype Bool).map fun ω r c => waBit (ω (r, c))

private theorem witSubgSum_lt_one :
    Real.toNNReal ((16 : ℝ) *
      (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
    ((0 : ℝ≥0) +
      Real.toNNReal ((16 : ℝ) *
        (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      0 +
      Real.toNNReal ((2 * 2 * 10 * 16 : ℝ) *
        (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((16 + 1) * 10 * 16 : ℝ) *
        (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal (((16 + 1) * 10 * 16 : ℝ) *
        (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) +
      Real.toNNReal ((16 * 10 : ℝ) *
        (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))) < 1 := by
  have hexp : (3 : ℝ) ^ 16 < Real.exp 32 := by
    have h2 : (3 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hp := pow_lt_pow_left₀ h2 (by norm_num) (by decide : 16 ≠ 0)
    rwa [← Real.exp_natCast_mul, show (16 : ℕ) * (2 : ℝ) = 32 by norm_num] at hp
  rw [← NNReal.coe_lt_coe]
  simp only [NNReal.coe_add, NNReal.coe_zero, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hsum :
      (16 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
        ((16 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
          (2 * 2 * 10 * 16 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
          ((16 + 1) * 10 * 16 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
          ((16 + 1) * 10 * 16 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))) +
          (16 * 10 : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) =
      12544 / Real.exp 32 := by
    norm_num [Real.exp_neg]
    ring
  simp only [zero_add, add_zero]
  rw [hsum, div_lt_one (Real.exp_pos 32)]
  linarith

-- Witness W1a (Read & Write `< 1` with `σ = 1 > 0` fair `±1` coins): nontrivial `k = 2` (4-entry
-- array), `d = 16`, `n = 2`, `W = 1 < 2`, `pOut = 8`, `b = 4`, `ℓ = 10`, odd `q = 2 ^ 40 - 3`
-- (`q % 8 = 5 ≠ 0`), `B = 7`, total tail `12544 / exp 32 < 1`.
private example :
    let vals : Vector (ZMod 8) (2 ^ 2) := #v[1, 2, 5, 4]
    (tfheArrayReadFailureGame 1099511627773 4 4 4 10 4 waSIn waPoly
      (fun _ => waPoly) waIdx waBK waPFKS waPFKS waKSK vals 2).succProbability < 1 ∧
    (tfheArrayWriteFailureGame 1099511627773 4 4 4 10 4 waSIn waPoly
      (fun _ => waPoly) waPoly waIdx waBK waPFKS waPFKS waKSK vals 2 2
      6).succProbability < 1 := by
  intro vals
  have hsIn0 : waSIn.toOuterMeasure {s | ¬ BitString.weight s ≤ 1} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun s hs => by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
      cases b <;> decide
  have hidx0 : waIdx.toOuterMeasure {e | ¬ |e| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact waBit_abs_le b le_rfl
  have hr := succProbability_tfheArrayReadFailureGame_le_of_subgaussian
    (n := 2) (d := 16) (q := 1099511627773) (ℓBr := 10) (ℓPf := 10) (ℓKs := 10) (k := 2)
    (pOut := 8) 4 4 4 10 4 1 7 7 7 7 1 7 waSIn waIdx
    waBit (fun _ _ => PMF.uniformOfFintype Bool) 1 waBit (fun _ => PMF.uniformOfFintype Bool) 1
    waBit (fun _ _ => PMF.uniformOfFintype Bool) 1 waBit (fun _ => PMF.uniformOfFintype Bool) 1
    waBit (fun _ => PMF.uniformOfFintype Bool) 1 waBit (fun _ => PMF.uniformOfFintype Bool) 1
    vals 2 (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => ⟨549755813886, by decide⟩) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ r => by fin_cases r <;> norm_num [extractBitShiftBound, pbsNoiseBound])
    (fun _ _ => by norm_num [pbsNoiseBound])
    (fun _ => by norm_num [cmuxStepNoise, circuitBootNoiseBound])
    0 0 (fun _ _ _ => hsIn0) (fun _ _ => hidx0)
  have hw := succProbability_tfheArrayWriteFailureGame_le_of_subgaussian
    (n := 2) (d := 16) (q := 1099511627773) (ℓBr := 10) (ℓPf := 10) (ℓKs := 10) (k := 2)
    (pOut := 8) 4 4 4 10 4 1 7 7 7 7 1 7 7 waSIn waIdx
    waBit (fun _ _ => PMF.uniformOfFintype Bool) 1 waBit (fun _ => PMF.uniformOfFintype Bool) 1
    waBit (fun _ => PMF.uniformOfFintype Bool) 1 waBit (fun _ _ => PMF.uniformOfFintype Bool) 1
    waBit (fun _ => PMF.uniformOfFintype Bool) 1 waBit (fun _ => PMF.uniformOfFintype Bool) 1
    waBit (fun _ => PMF.uniformOfFintype Bool) 1
    vals 2 2 6 (fun _ hj => (hj rfl).elim)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => ⟨549755813886, by decide⟩) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ r => by fin_cases r <;> norm_num [extractBitShiftBound, pbsNoiseBound])
    (fun _ _ => by norm_num [pbsNoiseBound])
    (fun _ => by norm_num [cmuxStepNoise, circuitBootNoiseBound])
    0 0 (fun _ _ _ => hsIn0) (fun _ _ => hidx0)
  simp only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
    show (1 : ℕ) < 2 by decide] at hr hw
  exact ⟨hr.trans_lt witSubgSum_lt_one, hw.trans_lt witSubgSum_lt_one⟩

private theorem wa_supps :
    (∀ e ∈ waPoly.support, ∀ t : Fin 16, |e.coeffs t| ≤ (1 : ℤ)) ∧
    (∀ s ∈ waSIn.support, BitString.weight s ≤ 1) ∧
    (∀ e ∈ waIdx.support, |e| ≤ (1 : ℤ)) ∧
    (∀ err ∈ waBK.support,
      ∀ i r c, |(err.1 i r).coeffs c| ≤ (1 : ℤ) ∧ |(err.2 i r).coeffs c| ≤ (1 : ℤ)) ∧
    (∀ err ∈ waPFKS.support,
      (∀ i r c, |(err.1 i r).coeffs c| ≤ (1 : ℤ)) ∧ ∀ r c, |(err.2 r).coeffs c| ≤ (1 : ℤ)) ∧
    (∀ err ∈ waKSK.support, ∀ r c, |err r c| ≤ (1 : ℤ)) := by
  refine ⟨fun e he t => ?_, fun s hs => ?_, fun e he => ?_, fun _ herr _ _ _ => ?_,
    fun _ herr => ?_, fun _ herr _ _ => ?_⟩
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    exact waBit_abs_le (ω t) le_rfl
  · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    cases b <;> decide
  · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    exact waBit_abs_le b le_rfl
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
    exact ⟨waBit_abs_le _ le_rfl, waBit_abs_le _ le_rfl⟩
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
    exact ⟨fun _ _ _ => waBit_abs_le _ le_rfl, fun _ _ => waBit_abs_le _ le_rfl⟩
  · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
    exact waBit_abs_le _ le_rfl

-- Witness W1b (Read & Write `= 1` shift failure at `k = 2, pOut = 8, q % 8 = 5 ≠ 0`): shifting by
-- `δv = 4` wraps `5 + 4 = 9 ≥ 8` to `1 ≠ 5` (read) and `6 + 4 = 10 ≥ 8` to `2 ≠ 6`
-- (write `j = idx`), and shifting by `δv = 6` wraps `2 + 6 = 8 ≥ 8` to `0 ≠ 2`
-- (write `j = 1 ≠ idx`), exercising the exact `q % pOut` wrap branch on all active-source cases.
private example :
    let q := 1099511627773
    let sh : Negacyclic ℤ 16 := (((4 : ZMod 8).val * (q / 8) : ℕ) : ℤ) • (1 : Negacyclic ℤ 16)
    let sh6 : Negacyclic ℤ 16 := (((6 : ZMod 8).val * (q / 8) : ℕ) : ℤ) • (1 : Negacyclic ℤ 16)
    let vals : Vector (ZMod 8) (2 ^ 2) := #v[1, 2, 5, 4]
    (tfheArrayReadFailureGame q 4 4 4 10 4 waSIn waPoly
      (fun i => if i = 2 then waPoly.map (· + sh) else waPoly)
      waIdx waBK waPFKS waPFKS waKSK vals 2).succProbability = 1 ∧
    (tfheArrayWriteFailureGame q 4 4 4 10 4 waSIn waPoly
      (fun _ => waPoly) (waPoly.map (· + sh))
      waIdx waBK waPFKS waPFKS waKSK vals 2 2 6).succProbability = 1 ∧
    (tfheArrayWriteFailureGame q 4 4 4 10 4 waSIn waPoly
      (fun i => if i = 1 then waPoly.map (· + sh6) else waPoly) waPoly
      waIdx waBK waPFKS waPFKS waKSK vals 2 1 6).succProbability = 1 := by
  intro q sh sh6 vals
  obtain ⟨hpoly, hsIn, hidx, hbk, hpf, hks⟩ := wa_supps
  refine ⟨succProbability_tfheArrayReadFailureGame_shift_eq_one 4 4 4 10 4 1 1 1 1 1 1 1
      waSIn waPoly (fun _ => waPoly) waIdx waBK waPFKS waPFKS waKSK vals 2 4
      (by decide) (fun _ => ⟨549755813886, by decide⟩) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num) hpoly (fun _ _ => hsIn) (fun _ => hpoly)
      (fun _ => hidx) (fun _ => hbk) (fun _ => hpf) (fun _ => hpf) (fun _ => hks)
      (fun r => by fin_cases r <;> norm_num [extractBitShiftBound, pbsNoiseBound, q])
      (fun _ => by norm_num [pbsNoiseBound, q])
      (by norm_num [cmuxStepNoise, circuitBootNoiseBound, q]), ?_, ?_⟩
  · simpa only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] using
      succProbability_tfheArrayWriteFailureGame_shift_eq_one 4 4 4 10 4 1 1 1 1 1 1 1 1
        waSIn waPoly (fun _ => waPoly) waPoly waIdx waBK waPFKS waPFKS
        waKSK vals 2 2 6 4 (by decide) (fun _ => ⟨549755813886, by decide⟩)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun h => (h rfl).elim) (fun _ => hpoly) (fun _ _ => hsIn)
        (fun _ => hpoly) (fun _ => hidx) (fun _ => hbk) (fun _ => hpf) (fun _ => hpf)
        (fun _ => hks)
        (fun r => by fin_cases r <;> norm_num [extractBitShiftBound, pbsNoiseBound, q])
        (fun _ => by norm_num [pbsNoiseBound, q])
        (by norm_num [cmuxStepNoise, circuitBootNoiseBound, q])
  · simpa only [ne_eq, show (1 : Fin 4) ≠ 2 by decide, not_false_eq_true, true_and,
      ↓reduceIte] using
      succProbability_tfheArrayWriteFailureGame_shift_eq_one 4 4 4 10 4 1 1 1 1 1 1 1 1
        waSIn waPoly (fun _ => waPoly) waPoly waIdx waBK waPFKS waPFKS
        waKSK vals 2 1 6 6 (by decide) (fun _ => ⟨549755813886, by decide⟩)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (fun _ => hpoly) (fun h => absurd h (by decide)) (fun _ _ => hsIn)
        (fun _ => hpoly) (fun _ => hidx) (fun _ => hbk) (fun _ => hpf) (fun _ => hpf)
        (fun _ => hks)
        (fun r => by fin_cases r <;> norm_num [extractBitShiftBound, pbsNoiseBound, q])
        (fun _ => by norm_num [pbsNoiseBound, q])
        (by norm_num [cmuxStepNoise, circuitBootNoiseBound, q])

-- Witness W2a (Boundary `k = 0`, even `q = 2`): all key/index/modulus/margin guards drop out
-- cleanly (`δ_key = 1` dropped), leaving only `δ_arr = 0` and `δ_val = 0`.
private example :
    let arrLaw : PMF (Negacyclic ℤ 1) := PMF.pure 0
    let sLaw : PMF (Fin 1 → Bool) := PMF.uniformOfFintype _
    let pLaw : PMF (Negacyclic ℤ 1) := PMF.pure 0
    let iLaw : PMF ℤ := PMF.pure 0
    let bkLaw : PMF ((Fin 1 → Fin 0 → Negacyclic ℤ 1) × (Fin 1 → Fin 0 → Negacyclic ℤ 1)) :=
      PMF.pure (fun _ => Fin.elim0, fun _ => Fin.elim0)
    let pfLaw : PMF ((Fin 1 → Fin 0 → Negacyclic ℤ 1) × (Fin 0 → Negacyclic ℤ 1)) :=
      PMF.pure (fun _ => Fin.elim0, Fin.elim0)
    let ksLaw : PMF (Fin 1 → Fin 0 → ℤ) := PMF.pure fun _ => Fin.elim0
    (tfheArrayReadFailureGame (k := 0) 2 0 0 0 0 0 sLaw pLaw (fun _ => arrLaw) iLaw bkLaw pfLaw
      pfLaw ksLaw #v[(0 : ZMod 2)] 0).succProbability = 0 ∧
    (tfheArrayWriteFailureGame (k := 0) 2 0 0 0 0 0 sLaw pLaw (fun _ => arrLaw) arrLaw iLaw bkLaw
      pfLaw pfLaw ksLaw #v[(0 : ZMod 2)] 0 0 (1 : ZMod 2)).succProbability = 0 := by
  intro arrLaw sLaw pLaw iLaw bkLaw pfLaw ksLaw
  have h0 : arrLaw.toOuterMeasure {e | ¬ ∀ t : Fin 1, |e.coeffs t| ≤ (0 : ℤ)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
      simp only [arrLaw, PMF.support_pure, Set.mem_singleton_iff] at he
      subst he
      simp
  refine ⟨le_antisymm ?_ bot_le, le_antisymm ?_ bot_le⟩
  · simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
      not_true_eq_false, add_zero] using
      succProbability_tfheArrayReadFailureGame_le 0 0 0 0 0 0 0 0 0 0 0 0 sLaw pLaw
        (fun _ => arrLaw) iLaw bkLaw pfLaw pfLaw ksLaw #v[(0 : ZMod 2)] 0
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ r => r.elim0)
        (fun _ h => (h rfl).elim) (fun _ => by decide) 0 1 1 1 1 1 1 1 (fun _ => h0)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
        (fun _ h => (h rfl).elim)
  · simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
      not_true_eq_false, add_zero] using
      succProbability_tfheArrayWriteFailureGame_le 0 0 0 0 0 0 0 0 0 0 0 0 0 sLaw pLaw
        (fun _ => arrLaw) arrLaw iLaw bkLaw pfLaw pfLaw ksLaw
        (#v[(0 : ZMod 2)] : Vector (ZMod 2) (2 ^ 0)) 0 0 (1 : ZMod 2)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ r => r.elim0)
        (fun _ h => (h rfl).elim) (fun _ => by decide) 1 0 1 1 1 1 1 1 1
        (fun _ h => (h rfl).elim) (fun _ _ => h0) (fun _ h => (h rfl).elim)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
        (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)

-- Witness W2b (Boundary `pOut = 1`, `k = 2`, even `q = 2`): `ZMod 1` is a subsingleton so every
-- hypothesis is inactive and both games collapse to `0` even with all `δ_* = 1`.
private example :
    let vals : Vector (ZMod 1) (2 ^ 2) := #v[0, 0, 0, 0]
    (tfheArrayReadFailureGame 2 4 4 4 10 4 waSIn waPoly
      (fun _ => waPoly) waIdx waBK waPFKS waPFKS waKSK vals 2).succProbability = 0 ∧
    (tfheArrayWriteFailureGame 2 4 4 4 10 4 waSIn waPoly
      (fun _ => waPoly) waPoly waIdx waBK waPFKS waPFKS waKSK vals 2 2
      0).succProbability = 0 := by
  intro vals
  refine ⟨le_antisymm ?_ bot_le, le_antisymm ?_ bot_le⟩
  · simpa only [ne_eq, not_true_eq_false, ↓reduceIte] using
      succProbability_tfheArrayReadFailureGame_le 4 4 4 10 4 0 0 0 0 0 0 0
        waSIn waPoly (fun _ => waPoly) waIdx waBK waPFKS waPFKS waKSK vals 2
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) 1 1 1 1 1 1 1 1
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  · simpa only [ne_eq, not_true_eq_false, ↓reduceIte] using
      succProbability_tfheArrayWriteFailureGame_le 4 4 4 10 4 0 0 0 0 0 0 0 0
        waSIn waPoly (fun _ => waPoly) waPoly waIdx waBK waPFKS waPFKS
        waKSK vals 2 2 0
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) 1 1 1 1 1 1 1 1 1
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)

-- Witness W2c (Boundaries `W = n = 2`, Write `j = idx` dropping `δ_arr = 1`, and Write `j ≠ idx`
-- dropping `δ_val = 1`): unbounded `hugeLaw` sits in the inactive slot and `δ_sIn = 1` drops out
-- cleanly at `W = n = 2` with uniform `sInLaw`.
private example :
    let q := 1099511627773
    let vals : Vector (ZMod 8) (2 ^ 2) := #v[1, 2, 5, 4]
    let hugeLaw : PMF (Negacyclic ℤ 16) := PMF.pure (Negacyclic.ofCoeffs fun _ => 1000000)
    (tfheArrayWriteFailureGame q 4 4 4 10 4 (PMF.uniformOfFintype (Fin 2 → Bool)) waPoly
      (fun _ => hugeLaw) waPoly waIdx waBK waPFKS waPFKS waKSK vals 2 2
      6).succProbability = 0 ∧
    (tfheArrayWriteFailureGame q 4 4 4 10 4 (PMF.uniformOfFintype (Fin 2 → Bool)) waPoly
      (fun _ => waPoly) hugeLaw waIdx waBK waPFKS waPFKS waKSK vals 2 1
      6).succProbability = 0 := by
  intro q vals hugeLaw
  have hpoly : waPoly.toOuterMeasure {e | ¬ ∀ t : Fin 16, |e.coeffs t| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he t => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact waBit_abs_le (ω t) le_rfl
  have hidx : waIdx.toOuterMeasure {e | ¬ |e| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      exact waBit_abs_le b le_rfl
  have hbk : waBK.toOuterMeasure {err | ¬ ∀ i r c,
      |(err.1 i r).coeffs c| ≤ (1 : ℤ) ∧ |(err.2 i r).coeffs c| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ herr _ _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
      exact ⟨waBit_abs_le _ le_rfl, waBit_abs_le _ le_rfl⟩
  have hpf : waPFKS.toOuterMeasure {err | ¬ ((∀ i r c, |(err.1 i r).coeffs c| ≤ (1 : ℤ)) ∧
      ∀ r c, |(err.2 r).coeffs c| ≤ (1 : ℤ))} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ herr => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
      exact ⟨fun _ _ _ => waBit_abs_le _ le_rfl, fun _ _ => waBit_abs_le _ le_rfl⟩
  have hks : waKSK.toOuterMeasure {err | ¬ ∀ r c, |err r c| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ herr _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp herr
      exact waBit_abs_le _ le_rfl
  refine ⟨le_antisymm ?_ bot_le, le_antisymm ?_ bot_le⟩
  · simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
      lt_self_iff_false, add_zero, ite_self] using
      succProbability_tfheArrayWriteFailureGame_le (q := q) 4 4 4 10 4 2 1 1 1 1 1 1 1
        (PMF.uniformOfFintype (Fin 2 → Bool)) waPoly (fun _ => hugeLaw) waPoly waIdx
        waBK waPFKS waPFKS waKSK vals 2 2 6
        (fun _ _ => ⟨549755813886, by decide⟩) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
        (fun _ _ => by norm_num) (fun _ _ => by norm_num)
        (fun _ r => by fin_cases r <;> norm_num [extractBitShiftBound, pbsNoiseBound, q])
        (fun _ _ => by norm_num [pbsNoiseBound, q])
        (fun _ => by norm_num [cmuxStepNoise, circuitBootNoiseBound, q])
        1 0 1 0 0 0 0 0 0 (fun _ h => (h rfl).elim) (fun _ _ => hpoly)
        (fun _ _ h => (lt_irrefl 2 h).elim) (fun _ _ => hpoly) (fun _ _ => hidx)
        (fun _ _ => hbk) (fun _ _ => hpf) (fun _ _ => hpf) (fun _ _ => hks)
  · simpa only [ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
      show (1 : Fin 4) ≠ 2 by decide, lt_self_iff_false, add_zero, ite_self] using
      succProbability_tfheArrayWriteFailureGame_le (q := q) 4 4 4 10 4 2 1 1 1 1 1 1 1
        (PMF.uniformOfFintype (Fin 2 → Bool)) waPoly (fun _ => waPoly) hugeLaw waIdx
        waBK waPFKS waPFKS waKSK vals 2 1 6
        (fun _ _ => ⟨549755813886, by decide⟩) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
        (fun _ _ => by norm_num) (fun _ _ => by norm_num)
        (fun _ r => by fin_cases r <;> norm_num [extractBitShiftBound, pbsNoiseBound, q])
        (fun _ _ => by norm_num [pbsNoiseBound, q])
        (fun _ => by norm_num [cmuxStepNoise, circuitBootNoiseBound, q])
        0 1 1 0 0 0 0 0 0 (fun _ _ => hpoly) (fun _ h => absurd h (by decide))
        (fun _ _ h => (lt_irrefl 2 h).elim) (fun _ _ => hpoly) (fun _ _ => hidx)
        (fun _ _ => hbk) (fun _ _ => hpf) (fun _ _ => hpf) (fun _ _ => hks)

end Cslib.Crypto.RLWE.TFHE
