/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Windowed Relinearization-Key and Tail Helpers for Leveled CKKS

Low-fan-out shared helpers for probabilistic approximate decoding-error games over leveled CKKS
evaluations (`CKKS.ChebyshevNoise`, `CKKS.InverseApproxNoise`, and sibling leveled CKKS noise
modules), avoiding dependencies on polynomial-approximation leaves such as `CKKS.Chebyshev`
(background: [CheonKimKimSong2017], [Hoeffding1963], [Vershynin2018]):

1. **Windowed and sparse relinearization-key laws and bind reductions** (`ckksWindowRelinKeyLaw`,
   `ckksSparseRelinKeyLaw`, `toOuterMeasure_relinWindow_bind_le`,
   `toOuterMeasure_sparseRelin_bind_le`): samples active relinearization keys independently via
   `Probability.PMF.pi` and `kskLaw` on either a contiguous window `ℓ + 1, ..., ℓ + w + 1` or an
   explicit finite schedule `level : Fin n → ℕ`, fills every inactive and gap level with the
   zero-secret dummy key `⟨fun _ => ⟨0, 0⟩⟩`, and peels the secret and key-switching tail bounds
   to expose `P.ValidRelinKeys` for any continuation invariant off the active levels.
2. **Shifted encoding error and sub-Gaussian polynomial tails** (`embedInt_encode_shift_sub_le`,
   `embedInt_encode_add_real_le`, `real_shift_slot_eq`, `toOuterMeasure_polyOfCoeffLaw_mul_le`,
   `toOuterMeasure_embed_poly_le`, `toOuterMeasure_shift_embed_bind_le`,
   `toOuterMeasure_real_shift_bind_le`): wraps `norm_embedInt_encode_sub_le` for shifted input
   noise, packages the `Real.toNNReal_mul` corollary of `RLWE.toOuterMeasure_polyOfCoeffLaw_le`
   (and its canonical-embedding `ℓ_∞` variant via `norm_embedInt_le`), and peels shifted
   `E`-bounded input error laws with `ThresholdFHE.toOuterMeasure_shift_le_zero`.

## Scope

* Only depends on `CKKS` (not on `CKKS.Chebyshev`, `CKKS.InverseApprox`, or other function
  approximations).
* `embedInt_encode_shift_sub_le` requires only `Δ ≠ 0` (matching `norm_embedInt_encode_sub_le`'s
  arbitrary-scale statement).
* Sub-Gaussian tail helpers impose no positivity guard on `σ : ℝ≥0`. At `σ = 0`, Lean's division
  yields the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* Also exports pure-`ℂ` / seminormed-group helpers `real_embed_shift_slot_eq` and
  `norm_sub_triangle_of_lt` used by noise-shift sharpness proofs.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksWindowRelinKeyLaw`: contiguous active-window relinearization-key
  sampling law on levels `[ℓ + 1, ℓ + w + 1]`, filling inactive levels with the zero-secret dummy
  key `⟨fun _ => ⟨0, 0⟩⟩`.
* `Cslib.Crypto.RLWE.CKKS.ckksSparseRelinKeyLaw`: sparse active-schedule relinearization-key
  sampling law on `level : Fin n → ℕ`, filling all inactive and gap levels with the zero-secret
  dummy key `⟨fun _ => ⟨0, 0⟩⟩`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksWindowRelinKeyLaw_map_inactive`,
  `Cslib.Crypto.RLWE.CKKS.ckksSparseRelinKeyLaw_map_off_schedule`: constant zero-secret dummy
  marginals outside the active window or schedule.
* `Cslib.Crypto.RLWE.CKKS.exists_isKSK_of_mem_support_ckksWindowRelinKeyLaw`,
  `Cslib.Crypto.RLWE.CKKS.exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw`: active-level `IsKSK`
  support witnesses for `ckksWindowRelinKeyLaw` and `ckksSparseRelinKeyLaw`.
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_relinWindow_bind_le`: tail union bound peeling the secret
  and contiguous relinearization-key window to expose `P.ValidRelinKeys` under active-window
  congruence.
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_sparseRelin_bind_le`: tail union bound peeling the secret
  and sparse relinearization-key schedule `level : Fin n → ℕ` to expose `P.ValidRelinKeys` under
  active-schedule congruence.
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_powFiveRot_bind_le`: peels conditional power-of-5
  rotation keys on `Fin (m - 1)` at level `lvl` when `active = true` (or the all-zero key family
  when `active = false`).
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_enc_no_err_le`,
  `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_enc_shift_zero`: peel uniform fresh masks and (shifted or
  unshifted) input error laws on top of `embedInt_encode_shift_sub_le` and
  `toOuterMeasure_shift_embed_bind_le`.
* `Cslib.Crypto.RLWE.CKKS.embedInt_encode_shift_sub_le`,
  `Cslib.Crypto.RLWE.CKKS.embedInt_encode_add_real_le`: canonical-embedding error bounds for an
  encoded message plus error `e` (with optional shift `shift`).
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_polyOfCoeffLaw_mul_le`: coefficient-`ℓ_∞` sub-Gaussian
  tail bound with factored `(d : ℝ≥0)` coefficient count.
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_embed_poly_le`: canonical-embedding `ℓ_∞` sub-Gaussian
  tail bound derived from `toOuterMeasure_polyOfCoeffLaw_mul_le` and `norm_embedInt_le`.
* `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_shift_embed_bind_le`,
  `Cslib.Crypto.RLWE.CKKS.toOuterMeasure_real_shift_bind_le`: peel a shifted `E`-bounded input
  error law via `ThresholdFHE.toOuterMeasure_shift_le_zero` and `embedInt_encode_shift_sub_le`.
* `Cslib.Crypto.RLWE.CKKS.real_shift_slot_eq`: evaluates a scalar integer shift `shift • 1` on a
  real slot value.

## References

Background references only.

* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology -- ASIACRYPT 2017, Lecture Notes in Computer
  Science, vol. 10624, pp. 409--437, Springer, 2017][CheonKimKimSong2017].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-- Sampling distribution of per-level relinearization keys on the contiguous active window
`ℓ + 1, ..., ℓ + w + 1`: draws `Fin (w + 1)` active keys independently via `Probability.PMF.pi`
and `kskLaw` with uniform masks and integer errors reduced modulo each level modulus, and fills
inactive levels `k < ℓ + 1` or `k > ℓ + w + 1` deterministically with the zero-secret dummy key
`⟨fun _ => ⟨0, 0⟩⟩`. -/
@[expose] noncomputable def ckksWindowRelinKeyLaw {m : ℕ} (P : LeveledParams m) (ℓ w : ℕ)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin (w + 1) → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :=
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  (Probability.PMF.pi fun j : Fin (w + 1) =>
    let sk : Negacyclic (ZMod (P.q (ℓ + 1 + j.val))) (2 ^ m) := castPoly s_key
    kskLaw (P.ksLen (ℓ + 1 + j.val)) P.b
      ((rlkErrLaw j).map (castPoly (q := P.q (ℓ + 1 + j.val)))) sk (sk ^ 2)).map
    fun rlkFin k =>
      if hk : ℓ + 1 ≤ k ∧ k ≤ ℓ + w + 1 then
        (show ℓ + 1 + (k - (ℓ + 1)) = k by omega) ▸ rlkFin ⟨k - (ℓ + 1), by omega⟩
      else
        ⟨fun _ => ⟨0, 0⟩⟩

/-- Sampling distribution of per-level relinearization keys on an explicit finite active schedule
`level : Fin n → ℕ`: draws `Fin n` active keys independently via `Probability.PMF.pi` and `kskLaw`
at each `level i`, and fills every inactive and gap level outside `Set.range level`
deterministically with the zero-secret dummy key `⟨fun _ => ⟨0, 0⟩⟩`. -/
@[expose] noncomputable def ckksSparseRelinKeyLaw {m n : ℕ} (P : LeveledParams m)
    (level : Fin n → ℕ) (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin n → PMF (Negacyclic ℤ (2 ^ m))) :
    PMF ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :=
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  (Probability.PMF.pi fun i : Fin n =>
    let sk : Negacyclic (ZMod (P.q (level i))) (2 ^ m) := castPoly s_key
    kskLaw (P.ksLen (level i)) P.b
      ((rlkErrLaw i).map (castPoly (q := P.q (level i)))) sk (sk ^ 2)).map
    fun rlkFin k =>
      (Fin.findSome? fun i : Fin n =>
        if h : level i = k then some (h ▸ rlkFin i) else none).getD ⟨fun _ => ⟨0, 0⟩⟩

private theorem ckksWindowRelinKeyLaw_eq_sparse {m ℓ w : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin (w + 1) → PMF (Negacyclic ℤ (2 ^ m))) :
    ckksWindowRelinKeyLaw P ℓ w s_key rlkErrLaw =
      ckksSparseRelinKeyLaw P (fun j : Fin (w + 1) => ℓ + 1 + j.val) s_key rlkErrLaw := by
  simp only [ckksWindowRelinKeyLaw, ckksSparseRelinKeyLaw]
  congr 1
  funext rlkFin k
  by_cases hk : ℓ + 1 ≤ k ∧ k ≤ ℓ + w + 1
  · have hfind : (Fin.findSome? fun j : Fin (w + 1) =>
        if h : ℓ + 1 + j.val = k then some (h ▸ rlkFin j) else none) =
        some ((show ℓ + 1 + (k - (ℓ + 1)) = k by omega) ▸ rlkFin ⟨k - (ℓ + 1), by omega⟩) :=
      Fin.findSome?_eq_some_iff.mpr ⟨⟨k - (ℓ + 1), by omega⟩, by
        simp only [show ℓ + 1 + (k - (ℓ + 1)) = k by omega, ↓reduceDIte], fun j hj => by
        have hj' : j.val < k - (ℓ + 1) := hj
        exact dite_eq_right (by omega)⟩
    rw [dite_eq_left hk, hfind, Option.getD_some]
  · have hfind : (Fin.findSome? fun j : Fin (w + 1) =>
        if h : ℓ + 1 + j.val = k then some (h ▸ rlkFin j) else none) = none :=
      Fin.findSome?_eq_none_iff.mpr fun j => dite_eq_right (by omega)
    rw [dite_eq_right hk, hfind, Option.getD_none]

/-- At any level `k` outside `Set.range level`, the marginal of `ckksSparseRelinKeyLaw` is the
constant zero-secret dummy key `⟨fun _ => ⟨0, 0⟩⟩`. -/
theorem ckksSparseRelinKeyLaw_map_off_schedule {m n : ℕ} (P : LeveledParams m)
    (level : Fin n → ℕ) (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin n → PMF (Negacyclic ℤ (2 ^ m)))
    (k : ℕ) (hk : ∀ i : Fin n, level i ≠ k) :
    (ckksSparseRelinKeyLaw P level s_key rlkErrLaw).map (fun rlk => rlk k) =
      PMF.pure ⟨fun _ => ⟨0, 0⟩⟩ := by
  have hfind (rlkFin : (i : Fin n) → KeySwitchKey (2 ^ m) (P.q (level i)) (P.ksLen (level i))) :
      (Fin.findSome? fun i : Fin n =>
        if h : level i = k then some (h ▸ rlkFin i) else none).getD ⟨fun _ => ⟨0, 0⟩⟩ =
        ⟨fun _ => ⟨0, 0⟩⟩ := by
    rw [Fin.findSome?_eq_none_iff.mpr fun i => dite_eq_right (hk i), Option.getD_none]
  rw [ckksSparseRelinKeyLaw, PMF.map_comp]
  exact (congrArg (fun f => PMF.map f _) (funext hfind)).trans (PMF.map_const _ _)

/-- At any inactive level `k` outside `[ℓ + 1, ℓ + w + 1]`, the marginal of
`ckksWindowRelinKeyLaw` is the constant zero-secret dummy key `⟨fun _ => ⟨0, 0⟩⟩`. -/
theorem ckksWindowRelinKeyLaw_map_inactive {m ℓ w : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin (w + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (k : ℕ) (hk : k < ℓ + 1 ∨ ℓ + w + 1 < k) :
    (ckksWindowRelinKeyLaw P ℓ w s_key rlkErrLaw).map (fun rlk => rlk k) =
      PMF.pure ⟨fun _ => ⟨0, 0⟩⟩ := by
  rw [ckksWindowRelinKeyLaw_eq_sparse]
  exact ckksSparseRelinKeyLaw_map_off_schedule P _ s_key rlkErrLaw k fun j => by omega

/-- At any active level `level i` of an injective schedule `level`, every key family in the
support of `ckksSparseRelinKeyLaw` carries a valid `IsKSK` relinearization key with error in
`(rlkErrLaw i).support`. -/
theorem exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw {m n : ℕ} (P : LeveledParams m)
    {level : Fin n → ℕ} (hinj : Function.Injective level)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin n → PMF (Negacyclic ℤ (2 ^ m)))
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hmem : rlk ∈ (ckksSparseRelinKeyLaw P level s_key rlkErrLaw).support) (i : Fin n) :
    let _ : NeZero (P.q (level i)) := ⟨(P.q_pos _).ne'⟩
    ∃ e, IsKSK P.b (castPoly s_key) ((castPoly s_key) ^ 2) (rlk (level i)) e ∧
      ∀ j, e j ∈ (rlkErrLaw i).support := by
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  rw [ckksSparseRelinKeyLaw, PMF.mem_support_map_iff] at hmem
  obtain ⟨rlkFin, hpi, rfl⟩ := hmem
  have hi := (Probability.PMF.mem_support_pi_iff _ rlkFin).mp hpi i
  have hfind : (Fin.findSome? fun j : Fin n =>
      if h : level j = level i then some (h ▸ rlkFin j) else none) = some (rlkFin i) :=
    Fin.findSome?_eq_some_iff.mpr ⟨i, by simp, fun j hj =>
      dite_eq_right fun h => hj.ne (hinj h)⟩
  dsimp only
  rw [hfind, Option.getD_some]
  exact exists_isKSK_of_mem_support_kskLaw hi

/-- At any active level `ℓ + 1 + j.val` in the window `[ℓ + 1, ℓ + w + 1]`, every key family in
the support of `ckksWindowRelinKeyLaw` carries a valid `IsKSK` relinearization key with error in
`(rlkErrLaw j).support`. -/
theorem exists_isKSK_of_mem_support_ckksWindowRelinKeyLaw {m ℓ w : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlkErrLaw : Fin (w + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hmem : rlk ∈ (ckksWindowRelinKeyLaw P ℓ w s_key rlkErrLaw).support) (j : Fin (w + 1)) :
    let _ : NeZero (P.q (ℓ + 1 + j.val)) := ⟨(P.q_pos _).ne'⟩
    ∃ e, IsKSK P.b (castPoly s_key) ((castPoly s_key) ^ 2) (rlk (ℓ + 1 + j.val)) e ∧
      ∀ d, e d ∈ (rlkErrLaw j).support := by
  rw [ckksWindowRelinKeyLaw_eq_sparse] at hmem
  exact exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw P
    (fun _ _ h => Fin.ext (by omega)) s_key rlkErrLaw hmem j

private theorem validRelin_cast {m : ℕ} (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (ksk : KeySwitchKey (2 ^ m) (P.q k₁) (P.ksLen k₁))
    (hvalid : ∃ e, IsKSK P.b (castPoly (q := P.q k₁) s_key) ((castPoly (q := P.q k₁) s_key) ^ 2)
      ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (P.kskBound : ℤ)) :
    ∃ e, IsKSK P.b (castPoly (q := P.q k₂) s_key) ((castPoly (q := P.q k₂) s_key) ^ 2)
      (h ▸ ksk : KeySwitchKey (2 ^ m) (P.q k₂) (P.ksLen k₂)) e ∧
      ∀ j i, |(e j).coeffs i| ≤ (P.kskBound : ℤ) := by
  subst h
  exact hvalid

/-- Outer-measure union bound peeling `secretLaw` and `ckksSparseRelinKeyLaw P level` to expose
`P.ValidRelinKeys s_key rlk` for any continuation `cont` that depends on `rlk` only at active
levels `level i`. -/
theorem toOuterMeasure_sparseRelin_bind_le {m n : ℕ} (P : LeveledParams m)
    (level : Fin n → ℕ)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin n → PMF (Negacyclic ℤ (2 ^ m)))
    (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) →
      PMF Bool)
    (δ_s err : ℝ≥0) (δ_rlk : Fin n → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hrlk : ∀ i, (rlkErrLaw i).toOuterMeasure {e | ¬ ∀ j, |e.coeffs j| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk i)
    (hcong : ∀ s_key rlk₁ rlk₂, (∀ i : Fin n, rlk₁ (level i) = rlk₂ (level i)) →
      cont s_key rlk₁ = cont s_key rlk₂)
    (hgood : ∀ s_key rlk, P.ValidRelinKeys s_key rlk →
      (cont s_key rlk).toOuterMeasure ev ≤ err) :
    (secretLaw.bind fun s_key => (ckksSparseRelinKeyLaw P level s_key rlkErrLaw).bind fun rlk =>
      cont s_key rlk).toOuterMeasure ev ≤
      (δ_s + err + ∑ i : Fin n, (P.ksLen (level i) : ℝ≥0) * δ_rlk i : ℝ≥0) := by
  let _ : ∀ k : ℕ, NeZero (P.q k) := fun k => ⟨(P.q_pos k).ne'⟩
  simp only [ckksSparseRelinKeyLaw, pmf_norm, PMF.bind_map, ENNReal.coe_add]
  set S_rlk : ℝ≥0 := ∑ i : Fin n, (P.ksLen (level i) : ℝ≥0) * δ_rlk i
  refine (Probability.PMF.toOuterMeasure_bind_le_add secretLaw _ _ ev
    ((S_rlk + err : ℝ≥0) : ℝ≥0∞) fun s_key _ hs_ok => ?_).trans
    ((add_le_add hs le_rfl).trans_eq (by
      push_cast
      ac_rfl))
  refine toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBound rlkErrLaw _ _ δ_rlk hrlk ev _
    fun rlkFin hrlk_ok => ?_
  let rlkGhost : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k) := fun k =>
    (Fin.findSome? fun i : Fin n =>
      if h : level i = k then some (h ▸ rlkFin i) else none).getD
      (kskEncrypt P.b (castPoly (q := P.q k) s_key) ((castPoly (q := P.q k) s_key) ^ 2) 0 0)
  rw [hcong s_key _ rlkGhost fun i => ?_]
  · refine hgood s_key rlkGhost ⟨not_not.mp hs_ok, fun k => ?_⟩
    dsimp only [rlkGhost]
    cases h : Fin.findSome? (fun i : Fin n =>
        if h : level i = k then some (h ▸ rlkFin i) else none) with
    | none =>
      exact ⟨0, isKSK_kskEncrypt P.b (castPoly (q := P.q k) s_key)
        ((castPoly (q := P.q k) s_key) ^ 2) 0 0, fun _ _ => by simp⟩
    | some ksk =>
      obtain ⟨j, hj, _⟩ := Fin.findSome?_eq_some_iff.mp h
      by_cases hlj : level j = k
      · rw [dite_eq_left hlj, Option.some.injEq] at hj
        simpa only [Option.getD_some, ← hj] using validRelin_cast P s_key hlj (rlkFin j) (hrlk_ok j)
      · rw [dite_eq_right hlj] at hj
        exact nomatch hj
  · dsimp only [rlkGhost]
    cases h : Fin.findSome? (fun j : Fin n =>
        if h : level j = level i then some (h ▸ rlkFin j) else none) with
    | some _ => rfl
    | none =>
      have hi := Fin.findSome?_eq_none_iff.mp h i
      rw [dite_eq_left rfl] at hi
      exact nomatch hi

/-- Outer-measure union bound peeling `secretLaw` and `ckksWindowRelinKeyLaw P ℓ w` to expose
`P.ValidRelinKeys s_key rlk` for any continuation `cont` that depends on `rlk` only on the
active window `[ℓ + 1, ℓ + w + 1]`. -/
theorem toOuterMeasure_relinWindow_bind_le {m ℓ w : ℕ} (P : LeveledParams m)
    (secretLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (w + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (ev : Set Bool)
    (cont : Negacyclic ℤ (2 ^ m) → ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) →
      PMF Bool)
    (δ_s err : ℝ≥0) (δ_rlk : Fin (w + 1) → ℝ≥0)
    (hs : secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hrlk : ∀ k, (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤
      δ_rlk k)
    (hcong : ∀ s_key rlk₁ rlk₂, (∀ k, ℓ + 1 ≤ k → k ≤ ℓ + w + 1 → rlk₁ k = rlk₂ k) →
      cont s_key rlk₁ = cont s_key rlk₂)
    (hgood : ∀ s_key rlk, P.ValidRelinKeys s_key rlk →
      (cont s_key rlk).toOuterMeasure ev ≤ err) :
    (secretLaw.bind fun s_key => (ckksWindowRelinKeyLaw P ℓ w s_key rlkErrLaw).bind fun rlk =>
      cont s_key rlk).toOuterMeasure ev ≤
      (δ_s + err + ∑ k : Fin (w + 1), (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k : ℝ≥0) := by
  simp only [ckksWindowRelinKeyLaw_eq_sparse]
  exact toOuterMeasure_sparseRelin_bind_le P (fun j : Fin (w + 1) => ℓ + 1 + j.val)
    secretLaw rlkErrLaw ev cont δ_s err δ_rlk hs hrlk
    (fun s_key rlk₁ rlk₂ h => hcong s_key rlk₁ rlk₂ fun k hlo hhi => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
      exact h ⟨d, by omega⟩)
    hgood

/-- Canonical-embedding error bound for `encode hm Δ z + (e + shift)` around the shifted slot
vector `z j + Δ⁻¹ * embedInt shift j`, reusing `norm_embedInt_encode_sub_le`. -/
theorem embedInt_encode_shift_sub_le {m : ℕ} (hm : 1 ≤ m) {Δ E_in : ℝ} (hΔ : Δ ≠ 0)
    (z : Fin (2 ^ m / 2) → ℂ) (e shift : Negacyclic ℤ (2 ^ m))
    (he : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ z + (e + shift)) j -
      (Δ : ℂ) * (z j + (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 + E_in := by
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have hcancel : embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ z + (e + shift)) j -
      (Δ : ℂ) * (z j + (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j) =
      (embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ z) j - (Δ : ℂ) * z j) +
        embedInt (pow_ne_zero m two_ne_zero) e j := by
    simp only [map_add, Pi.add_apply]
    rw [mul_add, mul_inv_cancel_left₀ hΔC]
    ring
  rw [hcancel]
  exact (norm_add_le _ _).trans (add_le_add (norm_embedInt_encode_sub_le hm Δ z j) (he j))

/-- Coefficient-`ℓ_∞` sub-Gaussian tail bound on an independent coordinate-product polynomial law
with the coordinate count `(d : ℝ≥0)` factored outside `Real.toNNReal`. -/
theorem toOuterMeasure_polyOfCoeffLaw_mul_le {d : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin d → PMF Ω) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ i, HasSubgaussianMGF (fun y => (val y : ℝ)) (σ ^ 2) (μ i).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} ≤
      ((d : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) : ℝ≥0) :=
  (toOuterMeasure_polyOfCoeffLaw_le μ val σ B hsub).trans_eq (by
    rw [Real.toNNReal_mul (Nat.cast_nonneg _), Real.toNNReal_natCast])

/-- Canonical-embedding `ℓ_∞` sub-Gaussian tail bound derived from
`toOuterMeasure_polyOfCoeffLaw_mul_le` and `norm_embedInt_le`. -/
theorem toOuterMeasure_embed_poly_le {m B : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Fin (2 ^ m) → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (hsub : ∀ i, HasSubgaussianMGF (fun y => (val y : ℝ)) (σ ^ 2) (μ i).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i)).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ ((2 ^ m : ℕ) : ℝ) * (B : ℝ)} ≤
      (((2 ^ m : ℕ) : ℝ≥0) *
        Real.toNNReal (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))) : ℝ≥0) :=
  (MeasureTheory.OuterMeasure.mono _
    (show {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ ((2 ^ m : ℕ) : ℝ) * (B : ℝ)} ⊆
      {e : Negacyclic ℤ (2 ^ m) | ¬ ∀ i, |e.coeffs i| ≤ (B : ℤ)} from
      fun e he hall => he fun j => norm_embedInt_le (pow_ne_zero m two_ne_zero) e
        (fun i => by exact_mod_cast hall i) j)).trans
    (toOuterMeasure_polyOfCoeffLaw_mul_le val μ σ B hsub)

/-- Peels a shifted `E`-bounded input error law `errLaw.map (· + shift)` on `{false}`, supplying
the shifted canonical-embedding bound from `embedInt_encode_shift_sub_le` to `cont`. -/
theorem toOuterMeasure_shift_embed_bind_le {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (shift : Negacyclic ℤ (2 ^ m))
    (u : Fin (2 ^ m / 2) → ℂ) {E : ℝ}
    (herr : ∀ e ∈ errLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E)
    (cont : Negacyclic ℤ (2 ^ m) → PMF Bool)
    (hgood : ∀ e_in, (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm Δ u + e_in) j -
      (Δ : ℂ) *
        (u j + (Δ : ℂ)⁻¹ * embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 + E) → (cont e_in).toOuterMeasure {false} ≤ 0) :
    ((errLaw.map (· + shift)).bind cont).toOuterMeasure {false} ≤ 0 :=
  (PMF.toOuterMeasure_bind_le_add (errLaw.map (· + shift)) cont
    {e | ¬ ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (e - shift) j‖ ≤ E} {false} 0
    fun e_in _ he_ok => hgood e_in (by
      simpa only [sub_add_cancel] using embedInt_encode_shift_sub_le hm hΔ
        u (e_in - shift) shift (not_not.mp he_ok))).trans
    (by simpa only [add_zero, ENNReal.coe_zero] using
      ThresholdFHE.toOuterMeasure_shift_le_zero errLaw shift herr)

/-- Rewrites a real-valued slot shift `(x + z.re / Δ : ℝ)` coerced to `ℂ` as
`(x : ℂ) + (Δ : ℂ)⁻¹ * z` whenever `z` has zero imaginary part. -/
theorem real_embed_shift_slot_eq {x Δ : ℝ} {z : ℂ} (hz : z.im = 0) :
    ((x + z.re / Δ : ℝ) : ℂ) = (x : ℂ) + (Δ : ℂ)⁻¹ * z := by
  have hre : (z.re : ℂ) = z := Complex.ext rfl hz.symm
  simp only [div_eq_inv_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv, hre]

/-- Reverse triangle-inequality separation in any seminormed additive group: if
`‖w - target'‖ ≤ δ` and `ε + δ < ‖target' - target‖`, then `ε < ‖w - target‖`. -/
theorem norm_sub_triangle_of_lt {E : Type*} [SeminormedAddGroup E] {w target target' : E}
    {ε δ : ℝ} (hdec : ‖w - target'‖ ≤ δ) (hdev : ε + δ < ‖target' - target‖) :
    ε < ‖w - target‖ := by
  have htri : ‖target' - target‖ ≤ ‖w - target‖ + ‖w - target'‖ := by
    rw [norm_sub_rev w target', add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub target' w target
  exact lt_of_add_lt_add_right ((hdev.trans_le htri).trans_le (add_le_add_right hdec _))

/-- Zero-shift real-slot specialization of `embedInt_encode_shift_sub_le`. -/
theorem embedInt_encode_add_real_le {m lvl : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (x : Fin (2 ^ m / 2) → ℝ) (e : Negacyclic ℤ (2 ^ m)) {E : ℝ}
    (he : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E)
    (j : Fin (2 ^ m / 2)) :
    ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm (P.Δ lvl) (fun r => (x r : ℂ)) + e) j -
      (P.Δ lvl : ℂ) * (x j : ℂ)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E := by
  simpa only [map_zero, Pi.zero_apply, mul_zero, add_zero] using
    embedInt_encode_shift_sub_le hm (P.Δ_pos lvl).ne' (fun r => (x r : ℂ)) e 0 he j

/-- Evaluates a scalar integer shift `shift • 1` on a real-valued CKKS slot. -/
theorem real_shift_slot_eq {m : ℕ} {Δ : ℝ} (x : Fin (2 ^ m / 2) → ℝ) (shift : ℤ)
    (j : Fin (2 ^ m / 2)) :
    (x j : ℂ) + (Δ : ℂ)⁻¹ *
      embedInt (pow_ne_zero m two_ne_zero) (shift • (1 : Negacyclic ℤ (2 ^ m))) j =
      ((x j + (shift : ℝ) / Δ : ℝ) : ℂ) := by
  simp only [zsmul_eq_mul, mul_one, map_intCast, Pi.intCast_apply]
  push_cast
  ring

/-- Real-slot scalar-shift wrapper around `toOuterMeasure_shift_embed_bind_le`. -/
theorem toOuterMeasure_real_shift_bind_le {m lvl : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (shift : ℤ) (x : Fin (2 ^ m / 2) → ℝ) {E : ℝ}
    (herr : errLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E} ≤ 0)
    (cont : Negacyclic ℤ (2 ^ m) → PMF Bool)
    (hgood : ∀ e_in, (∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (encode hm (P.Δ lvl) (fun r => (x r : ℂ)) + e_in) j -
        (P.Δ lvl : ℂ) * ((x j + (shift : ℝ) / P.Δ lvl : ℝ) : ℂ)‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 + E) → (cont e_in).toOuterMeasure {false} ≤ 0) :
    (errLaw.bind fun e₀ => cont (e₀ + shift • (1 : Negacyclic ℤ (2 ^ m)))).toOuterMeasure {false} ≤
      0 := by
  simpa only [PMF.bind_map, Function.comp_def] using
    toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos lvl).ne' errLaw (shift • 1) (fun r => (x r : ℂ))
      (fun e he => not_not.mp (Set.disjoint_left.mp
        ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp (nonpos_iff_eq_zero.mp herr)) he))
      cont fun e_in hE => hgood e_in fun j => by simpa only [real_shift_slot_eq] using hE j

/-- Outer-measure union bound peeling conditional power-of-5 rotation keys on `Fin (m - 1)` at
level `lvl` when `active = true` (or binding the deterministic all-zero key family when
`active = false`), guarding `hrot` on `1 < m → active = true →`. -/
theorem toOuterMeasure_powFiveRot_bind_le {m lvl : ℕ} (P : LeveledParams m) [NeZero (P.q lvl)]
    (active : Bool) (s_key : Negacyclic ℤ (2 ^ m)) (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (ev : Set Bool) (δ_rot err : ℝ≥0)
    (hrot : 1 < m → active = true →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rot)
    (cont : (Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q lvl) (P.ksLen lvl)) → PMF Bool)
    (hgood : ∀ rotKeys (e_rot : Fin (m - 1) → Fin (P.ksLen lvl) → Negacyclic ℤ (2 ^ m)),
      (active = true → ∀ r : Fin (m - 1),
        IsKSK P.b (castPoly (q := P.q lvl) s_key)
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
            (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q lvl) s_key))
          (rotKeys r) (e_rot r)) →
      (active = true → ∀ r j i, |(e_rot r j).coeffs i| ≤ (P.kskBound : ℤ)) →
      (cont rotKeys).toOuterMeasure ev ≤ err) :
    (if active then
        (Probability.PMF.pi fun r : Fin (m - 1) =>
          let sk : Negacyclic (ZMod (P.q lvl)) (2 ^ m) := castPoly s_key
          kskLaw (P.ksLen lvl) P.b (rotErrLaw.map (castPoly (q := P.q lvl))) sk
            (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
              (odd_powMod_five m (2 ^ r.val)) sk)).bind cont
      else (PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩).bind cont).toOuterMeasure ev ≤
      ((if active then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen lvl : ℝ≥0) * δ_rot else 0) + err : ℝ≥0) := by
  cases active with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, PMF.pure_bind]
    exact hgood _ (fun _ _ => 0) (fun h => absurd h Bool.false_ne_true)
      (fun h => absurd h Bool.false_ne_true)
  | true =>
    simp only [↓reduceIte]
    refine (toOuterMeasure_pi_kskLaw_bind_le P.b P.kskBound (fun _ => rotErrLaw) _ _
      (fun _ => δ_rot) (fun r => hrot (Nat.lt_of_sub_pos (Nat.zero_lt_of_lt r.isLt)) rfl) ev
      cont (errRest := err) fun rotKeys hks => ?_).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
    choose e_rot hrot_ok he_rot_ok using hks
    exact hgood rotKeys e_rot (fun _ => hrot_ok) (fun _ => he_rot_ok)

/-- Peels a uniform fresh mask and an input error law `inErrLaw` on `{true}` for an unshifted
real-slot CKKS evaluation `f`, bounding the error by `δ_in` via `embedInt_encode_shift_sub_le`. -/
theorem toOuterMeasure_enc_no_err_le {m ℓ ℓ_top : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    [NeZero (P.q ℓ_top)] (s_key : Negacyclic ℤ (2 ^ m)) (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (f : Ciphertext (2 ^ m) (P.q ℓ_top) → Ciphertext (2 ^ m) (P.q ℓ))
    (x target : Fin (2 ^ m / 2) → ℝ) {E_in ε_out : ℝ} {δ_in : ℝ≥0}
    (hin : inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hok : ∀ (a : Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m)) (e_in : Negacyclic ℤ (2 ^ m))
      (j : Fin (2 ^ m / 2)),
      (∀ i, ‖embedInt (pow_ne_zero m two_ne_zero)
        (encode hm (P.Δ ℓ_top) (fun k => (x k : ℂ)) + e_in) i -
        (P.Δ ℓ_top : ℂ) * (x i : ℂ)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E_in) →
      ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (f (encrypt (castPoly (q := P.q ℓ_top) s_key) a
          (encode hm (P.Δ ℓ_top) (fun k => (x k : ℂ))) e_in)) j - (target j : ℂ)‖ ≤ ε_out) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m))).bind fun a =>
      inErrLaw.bind fun e_in =>
        PMF.pure (@decide (∃ j : Fin (2 ^ m / 2),
          ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
            (f (encrypt (castPoly (q := P.q ℓ_top) s_key) a
              (encode hm (P.Δ ℓ_top) (fun k => (x k : ℂ))) e_in)) j - (target j : ℂ)‖)
          (Classical.propDecidable _))).toOuterMeasure {true} ≤ δ_in := by
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ _ {true} (err := 0) hin
      fun e_in he_ok => ?_).trans_eq (by rw [add_zero])
  have hE := embedInt_encode_shift_sub_le hm (P.Δ_pos ℓ_top).ne' (fun k => (x k : ℂ)) e_in 0 he_ok
  simp only [add_zero, map_zero, Pi.zero_apply, mul_zero] at hE
  have hno : ¬ ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (castPoly (q := P.q ℓ) s_key)
      (f (encrypt (castPoly (q := P.q ℓ_top) s_key) a
        (encode hm (P.Δ ℓ_top) (fun k => (x k : ℂ))) e_in)) j - (target j : ℂ)‖ :=
    fun ⟨j, hj⟩ => (hok a e_in j hE).not_gt hj
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq, hno,
    ↓reduceIte, zero_le]

/-- Peels a uniform fresh mask and a real-embedded shifted input error law
`inErrLaw.map (· + shift)` on `{false}`, forcing zero non-failure probability whenever `target' j₀`
separates from `target j₀` beyond `ε_out + δ`. -/
theorem toOuterMeasure_enc_shift_zero {m ℓ ℓ_top : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    [NeZero (P.q ℓ_top)] (s_key : Negacyclic ℤ (2 ^ m)) (inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (shift : Negacyclic ℤ (2 ^ m)) (f : Ciphertext (2 ^ m) (P.q ℓ_top) → Ciphertext (2 ^ m) (P.q ℓ))
    (x target target' : Fin (2 ^ m / 2) → ℝ) (j₀ : Fin (2 ^ m / 2)) {E_in ε_out δ : ℝ}
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hdec : ∀ (a : Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m)) (e_in : Negacyclic ℤ (2 ^ m)),
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero)
        (encode hm (P.Δ ℓ_top) (fun k => (x k : ℂ)) + e_in) j -
        (P.Δ ℓ_top : ℂ) * ((x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
          P.Δ ℓ_top : ℝ) : ℂ)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E_in) →
      ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (f (encrypt (castPoly (q := P.q ℓ_top) s_key) a
          (encode hm (P.Δ ℓ_top) (fun k => (x k : ℂ))) e_in)) j₀ - (target' j₀ : ℂ)‖ ≤ δ)
    (hdev : ε_out + δ < |target' j₀ - target j₀|) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m))).bind fun a =>
      (inErrLaw.map (· + shift)).bind fun e_in =>
        PMF.pure (@decide (∃ j : Fin (2 ^ m / 2),
          ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
            (f (encrypt (castPoly (q := P.q ℓ_top) s_key) a
              (encode hm (P.Δ ℓ_top) (fun k => (x k : ℂ))) e_in)) j - (target j : ℂ)‖)
          (Classical.propDecidable _))).toOuterMeasure {false} ≤ 0 := by
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos ℓ_top).ne' inErrLaw shift
      (fun j => (x j : ℂ)) hin _ fun e_in hE => ?_
  have hE' j : ‖embedInt (pow_ne_zero m two_ne_zero)
      (encode hm (P.Δ ℓ_top) (fun k => (x k : ℂ)) + e_in) j -
      (P.Δ ℓ_top : ℂ) * ((x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
        P.Δ ℓ_top : ℝ) : ℂ)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E_in := by
    simpa only [real_embed_shift_slot_eq (hreal j)] using hE j
  have hgap : |target' j₀ - target j₀| = ‖(target' j₀ : ℂ) - (target j₀ : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hex : ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (castPoly (q := P.q ℓ) s_key)
      (f (encrypt (castPoly (q := P.q ℓ_top) s_key) a
        (encode hm (P.Δ ℓ_top) (fun k => (x k : ℂ))) e_in)) j - (target j : ℂ)‖ :=
    ⟨j₀, norm_sub_triangle_of_lt (hdec a e_in hE') (by linarith)⟩
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_false_iff_not,
    not_not.mpr hex, ↓reduceIte, zero_le]

end Cslib.Crypto.RLWE.CKKS
