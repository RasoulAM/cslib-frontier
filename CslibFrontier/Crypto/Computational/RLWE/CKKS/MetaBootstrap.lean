/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrap
public import CslibFrontier.Init

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Precision-Boosting CKKS Bootstrapping (META-BTS)

Formalizes exact modulus reduction (`modDrop`), residual-amplified CKKS bootstrapping refinement
steps (`ckksMetaBootstrapStep`), and iterated `t`-step META-BTS bootstrapping (`ckksMetaBootstrap`)
over `Negacyclic (ZMod _) (2 ^ m)` on top of
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean` (background:
[BaeCheonChoKimKim2022], [CheonHanKimKimSong2018], [CheonKimKimSong2017]):

1. **Exact modulus drop (`modDrop`, `phase_modDrop`):** for any `hdiv : q₀ ∣ Q`, applies the ring
   homomorphism `ZMod.castHom hdiv (ZMod q₀)` entrywise to a ciphertext (materialized via
   `RLWE.materializeCiphertext`), preserving integer phases modulo `q₀` with zero rounding error.
2. **Residual refinement step (`ckksMetaBootstrapStep`,
   `ckksMetaBootstrapStep_phase_and_error_le`):** given `ct_in` encrypting `v_in` modulo `q₀` and
   `ct_cur` encrypting `K • v_in + e_cur` modulo `P.q ℓ_out` (`hdiv : q₀ ∣ P.q ℓ_out`,
   `‖e_cur‖_∞ ≤ B_cur`), forms `ct_res := modDrop hdiv ct_cur - (K : ZMod q₀) • ct_in`, amplifies
   by `M : ℕ` (`1 ≤ M`, `2 * (M * B_cur) < q₀`), bootstraps at output scale `1 / M`, and subtracts
   the correction from `ct_cur` (materialized). The `M` and `1 / M` factors cancel exactly, yielding
   residual error bounded by `ckksBootstrapErr ... (M * B_cur) ... (1 / M) ...`.
3. **Iterated `t`-step pipeline (`ckksMetaBootstrap`, `ckksMetaBootstrapErr`,
   `ckksMetaBootstrap_zero`, `ckksMetaBootstrap_phase_and_error_le`,
   `decrypt_ckksMetaBootstrap_error_le`, `ckksBootstrapErr_refine_lt`):** runs `ckksBootstrap` at
   `t = 0` (at integer scale `K`) and chains `t` refinement steps using
   `abs_coeffs_int_le_of_embedInt` at `1 ≤ m` (handling `m = 0` vacuously via `centerLiftPoly`),
   proves end-to-end decryption recovery at scale `K * Δ_msg`, and establishes strict single-step
   error-bound decrease `E_1 < E_0` when reusing bootstrap parameters with `1 ≤ m`, `0 < q₀`,
   `1 ≤ K`, `1 < M`, `M * B_cur ≤ B_v`, positive `SlotToCoeff` key-switch parameters, and
   nonnegative `E_ev`.

## Scope

* All error bounds are deterministic worst-case canonical-embedding and decryption bounds reusing
  `ckksBootstrap` and `ckksBootstrap_phase_and_error_le` verbatim. No probabilistic noise model,
  RNS implementation, computational RLWE security reduction, or runtime claim is proved;
  `ckksMetaBootstrapStep`, `ckksMetaBootstrap`, and `ckksMetaBootstrapErr` are `noncomputable`
  because `ckksBootstrap` is `noncomputable` (only `modDrop` is computable).
* Exact `modDrop` requires exact divisibility `hdiv : q₀ ∣ P.q ℓ_out` (zero rounding error, unlike
  approximate rescaling). Integer scale `K : ℕ` keeps `(K : ZMod q₀) • ct_in` exact modulo `q₀`.
* On `ckksMetaBootstrapStep_phase_and_error_le` and `ckksMetaBootstrap_phase_and_error_le`, all key,
  scale, range, diagonal, Chebyshev, and residual-bound premises (plus input phase/error premises
  on the step theorem) are guarded on `1 ≤ m →` (at `m = 0` there are `0` complex slots and the
  phase identity holds unconditionally via `centerLiftPoly`).
* `ckksMetaBootstrap` applies `ckksBootstrap` using the same bootstrap keys in every refinement
  step (allowing distinct `M`, `diagsStep`, and `cStep` per step); automatic parameter selection
  for `M`, `diagsStep`, and `cStep` is out of scope.
* Witness `W1` demonstrates joint satisfiability at `m = 2, b = 1, s = 1, r = 20, ℓ_out = 1,
  q₀ = 2 ^ 80 ∣ 2 ^ 220 = P.q 1, K = 1, M = 4`, proving strict error-bound decrease `E_1 < E_0` and
  end-to-end decryption error `< 1 / 3` (strictly below `‖z j‖ = 1 / 2`). Witness `W2` checks
  `t = 0` recovery and the `m = 0` vacuous-slot boundary.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.modDrop`: computable exact modulus reduction for `q₀ ∣ Q`.
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapStep`: single residual-amplified CKKS bootstrapping
  refinement step.
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrap`: iterated `t`-step META-BTS bootstrapping pipeline.
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapErr`: exposed final-step canonical-embedding error
  bound for `ckksMetaBootstrap`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.phase_modDrop`: exact phase preservation of `modDrop` modulo `q₀`.
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrapStep_phase_and_error_le`: residual phase and
  canonical-embedding error bound for `ckksMetaBootstrapStep` (guarded on `1 ≤ m →`).
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrap_zero`: definitional recovery of `ckksBootstrap` at
  `t = 0`.
* `Cslib.Crypto.RLWE.CKKS.ckksMetaBootstrap_phase_and_error_le`: iterated phase and error bound
  for `ckksMetaBootstrap` (guarded on `1 ≤ m →`).
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksMetaBootstrap_error_le`: end-to-end decryption error bound
  at scale `K * Δ_msg`.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapErr_refine_lt`: strict single-step error-bound decrease
  `E_1 < E_0` when reusing bootstrap parameters with `1 ≤ m`, `0 < q₀`, `1 ≤ K`, `1 < M`,
  `M * B_cur ≤ B_v`, positive `SlotToCoeff` key-switch parameters, and nonnegative `E_ev`.

## References

Background references only.

* [Youngjin Bae, Jung Hee Cheon, Wonhee Cho, Jaehyung Kim, and Taekyung Kim, *META-BTS:
  Bootstrapping Precision Beyond the Limit*, Proceedings of the 2022 ACM SIGSAC Conference on
  Computer and Communications Security (CCS 2022), pp. 223–234, ACM,
  2022][BaeCheonChoKimKim2022].
* [Jung Hee Cheon, Kyoohyung Han, Andrey Kim, Miran Kim, and Yongsoo Song, *Bootstrapping for
  Approximate Homomorphic Encryption*, Advances in Cryptology – EUROCRYPT 2018, pp. 360–384,
  Springer International Publishing, 2018][CheonHanKimKimSong2018].
* [Jung Hee Cheon, Andrey Kim, Miran Kim, and Yongsoo Song, *Homomorphic Encryption for Arithmetic
  of Approximate Numbers*, Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017][CheonKimKimSong2017].
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev Polynomial.Chebyshev

/-! ### 1. Exact Modulus Drop -/

/-- Computable exact modulus drop from `Q` to a divisor `q₀` (`hdiv : q₀ ∣ Q`), reducing mask and
body via `ZMod.castHom hdiv (ZMod q₀)` and materializing the result. -/
@[expose] def modDrop {d Q q₀ : ℕ} (hdiv : q₀ ∣ Q) (ct : Ciphertext d Q) : Ciphertext d q₀ :=
  materializeCiphertext
    ⟨mapPoly (ZMod.castHom hdiv (ZMod q₀)) ct.mask,
     mapPoly (ZMod.castHom hdiv (ZMod q₀)) ct.body⟩

/-- Exact phase preservation of `modDrop`: if `ct` has integer phase `v` modulo `Q`, then
`modDrop hdiv ct` has the exact same integer phase `v` modulo `q₀` with zero rounding error. -/
theorem phase_modDrop {d Q q₀ : ℕ} (hdiv : q₀ ∣ Q) (s v : Negacyclic ℤ d) (ct : Ciphertext d Q)
    (hph : ct.phase (castPoly (q := Q) s) = castPoly (q := Q) v) :
    (modDrop hdiv ct).phase (castPoly (q := q₀) s) = castPoly (q := q₀) v := by
  have hcast : ∀ p : Negacyclic ℤ d,
      mapPoly (ZMod.castHom hdiv (ZMod q₀)) (castPoly (q := Q) p) = castPoly (q := q₀) p :=
    fun p => by
      ext i
      simp only [coeffs_mapPoly, castPoly, eq_intCast, map_intCast]
  have hm := congrArg (mapPoly (ZMod.castHom hdiv (ZMod q₀))) hph
  rw [hcast v] at hm
  simp only [Ciphertext.phase, map_sub, map_mul, hcast s] at hm
  simpa only [modDrop, materializeCiphertext_eq, Ciphertext.phase] using hm

/-! ### 2. Single META-BTS Residual Refinement Step -/

/-- Single META-BTS residual refinement step: drops `ct_cur` from `P.q ℓ_out` to `q₀`, subtracts
`K • ct_in` to isolate the residual error, amplifies by `M`, bootstraps at output scale `1 / M`,
and subtracts the materialized correction from `ct_cur`. -/
noncomputable def ckksMetaBootstrapStep {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diagsStep : BootstrapDiags m) (cStep : Fin (2 ^ (b + s)) → ℝ)
    (hdiv : q₀ ∣ P.q ℓ_out) (K M : ℕ)
    (ct_in : Ciphertext (2 ^ m) q₀)
    (ct_cur : Ciphertext (2 ^ m) (P.q ℓ_out)) : Ciphertext (2 ^ m) (P.q ℓ_out) :=
  let ct_res := modDrop hdiv ct_cur - (K : ZMod q₀) • ct_in
  let ct_amp := (M : ZMod q₀) • ct_res
  let ct_corr := ckksBootstrap P keys diagsStep cStep ct_amp
  materializeCiphertext (ct_cur - ct_corr)

/-- Phase and canonical-embedding error bound for one `ckksMetaBootstrapStep`: the `M`
amplification and `1 / M` bootstrap output scale cancel identically, yielding residual error
bounded by `ckksBootstrapErr` at input bound `M * B_cur` and output scale `1 / M`. Guards all
nontrivial premises on `1 ≤ m →` (at `m = 0`, `Fin (2 ^ m / 2)` is empty and the phase identity
holds unconditionally via `centerLiftPoly`). -/
theorem ckksMetaBootstrapStep_phase_and_error_le {m b s r ℓ_out q₀ K M B_cur : ℕ}
    (hM : 1 ≤ m → 1 ≤ M) (hBcur : 1 ≤ m → 2 * (M * B_cur) < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : 1 ≤ m → ValidBootstrapKeys s_key keys)
    (diagsStep : BootstrapDiags m) (cStep : Fin (2 ^ (b + s)) → ℝ)
    (hdiv : q₀ ∣ P.q ℓ_out) {B_range ε_c2s ε_s2c ε_approx : ℝ} (hBr : 1 ≤ m → 0 < B_range)
    (hK_range : 1 ≤ m →
      ((M * B_cur : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      ((1 / (M : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diagsStep)
    (happrox : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum cStep y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (ct_cur : Ciphertext (2 ^ m) (P.q ℓ_out))
    (v_in e_cur : Negacyclic ℤ (2 ^ m))
    (hph_in : 1 ≤ m → ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in)
    (hph_cur : 1 ≤ m → ct_cur.phase (castPoly (q := P.q ℓ_out) s_key) =
      castPoly (q := P.q ℓ_out) ((K : ℤ) • v_in + e_cur))
    (he_cur : 1 ≤ m → ∀ i : Fin (2 ^ m), |e_cur.coeffs i| ≤ B_cur) :
    ∃ e_next : Negacyclic ℤ (2 ^ m),
      (ckksMetaBootstrapStep P keys diagsStep cStep hdiv K M ct_in ct_cur).phase
        (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) ((K : ℤ) • v_in + e_next) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e_next j‖ ≤
          ckksBootstrapErr P b s r ℓ_out q₀ (M * B_cur) ksC2s ksS2c cStep B_range
            (1 / (M : ℝ)) ε_c2s ε_s2c ε_approx := by
  by_cases hm : 1 ≤ m
  swap
  · let ct_res := ckksMetaBootstrapStep P keys diagsStep cStep hdiv K M ct_in ct_cur
    let v_out := centerLiftPoly (ct_res.phase (castPoly (q := P.q ℓ_out) s_key))
    refine ⟨v_out - (K : ℤ) • v_in, ?_, fun j => absurd (one_le_of_fin_half j) hm⟩
    rw [show (K : ℤ) • v_in + (v_out - (K : ℤ) • v_in) = v_out by abel, castPoly_centerLiftPoly]
  let hd := pow_ne_zero m two_ne_zero
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hM hm)
  have hph_drop := phase_modDrop hdiv s_key ((K : ℤ) • v_in + e_cur) ct_cur (hph_cur hm)
  have hph_amp :
      ((M : ZMod q₀) • (modDrop hdiv ct_cur - (K : ZMod q₀) • ct_in)).phase
        (castPoly (q := q₀) s_key) = castPoly (q := q₀) ((M : ℤ) • e_cur) := by
    rw [Ciphertext.phase_smul, Ciphertext.phase_sub, Ciphertext.phase_smul, hph_drop, hph_in hm]
    rw [castPoly, map_add, map_zsmul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod q₀),
      add_sub_cancel_left, Nat.cast_smul_eq_nsmul (ZMod q₀), ← natCast_zsmul, ← map_zsmul]
  have he_amp : ∀ i : Fin (2 ^ m), |((M : ℤ) • e_cur).coeffs i| ≤ (M * B_cur : ℕ) := fun i => by
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Int.natCast_nonneg M), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (he_cur hm i) (Int.natCast_nonneg M)
  obtain ⟨v_corr, hph_corr, hE_corr⟩ := ckksBootstrap_phase_and_error_le (hBcur hm) P s_key keys
    (hkeys hm) diagsStep cStep (hBr hm)
    (one_div_pos.mpr hM_pos) (hK_range hm) (hdiags hm) (happrox hm) _ ((M : ℤ) • e_cur)
    he_amp hph_amp
  refine ⟨e_cur - v_corr, ?_, fun j => ?_⟩
  · simp only [ckksMetaBootstrapStep, materializeCiphertext_eq, Ciphertext.phase_sub,
      hph_cur hm, hph_corr, ← map_sub]
    congr 1
    abel
  · have hcancel : ((1 / (M : ℝ) : ℝ) : ℂ) * embedInt hd ((M : ℤ) • e_cur) j =
        embedInt hd e_cur j := by
      have hsmul : embedInt hd ((M : ℤ) • e_cur) j = ((M : ℝ) : ℂ) * embedInt hd e_cur j := by
        simp only [zsmul_eq_mul, map_mul, Pi.mul_apply, Int.cast_natCast, map_natCast,
          Pi.natCast_apply, Complex.ofReal_natCast]
      rw [hsmul, ← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hM_pos.ne',
        Complex.ofReal_one, one_mul]
    have hnorm : ‖embedInt hd (e_cur - v_corr) j‖ =
        ‖embedInt hd v_corr j - ((1 / (M : ℝ) : ℝ) : ℂ) * embedInt hd ((M : ℤ) • e_cur) j‖ := by
      rw [hcancel, map_sub, Pi.sub_apply, norm_sub_rev]
    exact hnorm.symm ▸ hE_corr j

/-! ### 3. Iterated `t`-Step META-BTS Pipeline -/

/-- Iterated `t`-step META-BTS bootstrapping: runs `ckksBootstrap` at `t = 0` and chains `t`
applications of `ckksMetaBootstrapStep` with per-step amplification factors `M`, diagonals
`diagsStep`, and Chebyshev coefficients `cStep`. -/
@[expose] noncomputable def ckksMetaBootstrap {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hdiv : q₀ ∣ P.q ℓ_out) (K : ℕ)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ) :
    (t : ℕ) → (Fin t → ℕ) → (Fin t → BootstrapDiags m) → (Fin t → Fin (2 ^ (b + s)) → ℝ) →
    Ciphertext (2 ^ m) q₀ → Ciphertext (2 ^ m) (P.q ℓ_out)
  | 0, _, _, _, ct_in => ckksBootstrap P keys diags0 c0 ct_in
  | t + 1, M, diagsStep, cStep, ct_in =>
    let ct_prev := ckksMetaBootstrap P keys hdiv K diags0 c0 t
      (fun i => M i.castSucc) (fun i => diagsStep i.castSucc) (fun i => cStep i.castSucc) ct_in
    ckksMetaBootstrapStep P keys (diagsStep (Fin.last t)) (cStep (Fin.last t))
      hdiv K (M (Fin.last t)) ct_in ct_prev

/-- Final-step canonical-embedding error bound for `t`-step `ckksMetaBootstrap`. -/
@[expose] noncomputable def ckksMetaBootstrapErr {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ B_v K : ℕ) (ksC2s ksS2c : KeySwitchSpec)
    (c0 : Fin (2 ^ (b + s)) → ℝ) (B_range0 : ℝ)
    (t : ℕ) (M B_cur : Fin t → ℕ)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (B_rangeStep : Fin t → ℝ)
    (ε_c2s ε_s2c ε_approx : ℝ) : ℝ :=
  match t with
  | 0 => ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c0 B_range0 (K : ℝ) ε_c2s ε_s2c ε_approx
  | t' + 1 =>
    ckksBootstrapErr P b s r ℓ_out q₀ (M (Fin.last t') * B_cur (Fin.last t')) ksC2s ksS2c
      (cStep (Fin.last t')) (B_rangeStep (Fin.last t')) (1 / (M (Fin.last t') : ℝ))
      ε_c2s ε_s2c ε_approx

/-- Definitional recovery of `ckksBootstrap` from `ckksMetaBootstrap` at `t = 0`. -/
theorem ckksMetaBootstrap_zero {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hdiv : q₀ ∣ P.q ℓ_out) (K : ℕ)
    (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (M : Fin 0 → ℕ) (diagsStep : Fin 0 → BootstrapDiags m)
    (cStep : Fin 0 → Fin (2 ^ (b + s)) → ℝ) (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksMetaBootstrap P keys hdiv K diags0 c0 0 M diagsStep cStep ct_in =
      ckksBootstrap P keys diags0 c0 ct_in :=
  rfl

private theorem metaBootstrap_phase_and_error_le_pos {m b s r ℓ_out q₀ B_v K : ℕ} (hm : 1 ≤ m)
    (hBv : 2 * B_v < q₀) (hK_pos : 1 ≤ K)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (hdiv : q₀ ∣ P.q ℓ_out) (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    {B_range0 ε_c2s ε_s2c ε_approx : ℝ} (hBr0 : 0 < B_range0)
    (hK0 : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in) :
    ∀ (t : ℕ) (M B_cur : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
      (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (B_rangeStep : Fin t → ℝ),
      (∀ k : Fin t, 1 ≤ M k) →
      (∀ k : Fin t, 2 * (M k * B_cur k) < q₀) →
      (∀ k : Fin t, 0 < B_rangeStep k) →
      (∀ k : Fin t,
        ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
          B_rangeStep k) →
      (∀ k : Fin t, ValidBootstrapDiags
        (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
        ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k)) →
      (∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
        |chebSum (cStep k) y -
          Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
          ε_approx) →
      (∀ k : Fin t,
        ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
          (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
          (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
          ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ)) →
      ∃ e_out : Negacyclic ℤ (2 ^ m),
        (ckksMetaBootstrap P keys hdiv K diags0 c0 t M diagsStep cStep ct_in).phase
          (castPoly (q := P.q ℓ_out) s_key) =
          castPoly (q := P.q ℓ_out) ((K : ℤ) • v_in + e_out) ∧
        ∀ j : Fin (2 ^ m / 2),
          ‖embedInt (pow_ne_zero m two_ne_zero) e_out j‖ ≤
            ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
              cStep B_rangeStep ε_c2s ε_s2c ε_approx
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by
      have hK_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK_pos
      obtain ⟨v_out, hph_out, hE_out⟩ := ckksBootstrap_phase_and_error_le hBv P s_key keys hkeys
        diags0 c0 hBr0 hK_R hK0 hdiags0 happrox0 ct_in v_in hv_in hph_in
      refine ⟨v_out - (K : ℤ) • v_in, ?_, fun j => ?_⟩
      · rw [ckksMetaBootstrap_zero, hph_out]
        congr 1
        abel
      · have hcast : embedInt (pow_ne_zero m two_ne_zero) (v_out - (K : ℤ) • v_in) j =
            embedInt (pow_ne_zero m two_ne_zero) v_out j -
              ((K : ℝ) : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j := by
          simp only [map_sub, Pi.sub_apply, zsmul_eq_mul, map_mul, Pi.mul_apply, Int.cast_natCast,
            map_natCast, Pi.natCast_apply, Complex.ofReal_natCast]
        exact hcast.symm ▸ hE_out j
  | t + 1, M, B_cur, diagsStep, cStep, B_rangeStep, hM, hBcur, hBr, hKr, hdS, haS, hBstep => by
      obtain ⟨e_prev, hph_prev, hE_prev⟩ := metaBootstrap_phase_and_error_le_pos hm hBv hK_pos P
        s_key keys hkeys hdiv diags0 c0 hBr0 hK0 hdiags0 happrox0 ct_in v_in hv_in hph_in t
        (fun i => M i.castSucc) (fun i => B_cur i.castSucc) (fun i => diagsStep i.castSucc)
        (fun i => cStep i.castSucc) (fun i => B_rangeStep i.castSucc)
        (fun i => hM _) (fun i => hBcur _) (fun i => hBr _) (fun i => hKr _) (fun i => hdS _)
        (fun i => haS _) (fun i => hBstep i.castSucc)
      have he_prev : ∀ idx : Fin (2 ^ m), |e_prev.coeffs idx| ≤ B_cur (Fin.last t) := fun idx => by
        have hbd : |(e_prev.coeffs idx : ℝ)| ≤ (B_cur (Fin.last t) : ℝ) :=
          abs_coeffs_int_le_of_embedInt hm e_prev
            (fun j => (hE_prev j).trans (hBstep (Fin.last t))) idx
        exact_mod_cast hbd
      exact ckksMetaBootstrapStep_phase_and_error_le (fun _ => hM (Fin.last t))
        (fun _ => hBcur (Fin.last t)) P s_key keys (fun _ => hkeys) (diagsStep (Fin.last t))
        (cStep (Fin.last t)) hdiv (fun _ => hBr (Fin.last t)) (fun _ => hKr (Fin.last t))
        (fun _ => hdS (Fin.last t)) (fun _ => haS (Fin.last t)) ct_in _ v_in e_prev
        (fun _ => hph_in) (fun _ => hph_prev) (fun _ => he_prev)

/-- Iterated phase and canonical-embedding error bound for `t`-step `ckksMetaBootstrap`: guards
every nontrivial key, scale, range, diagonal, Chebyshev, and residual-bound premise on `1 ≤ m →`
(at `m = 0`, `Fin (2 ^ m / 2)` is empty and the phase identity holds via `centerLiftPoly`). -/
theorem ckksMetaBootstrap_phase_and_error_le {m b s r ℓ_out q₀ B_v K : ℕ}
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hdiv : q₀ ∣ P.q ℓ_out) (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (M B_cur : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (B_range0 : ℝ) (B_rangeStep : Fin t → ℝ)
    {ε_c2s ε_s2c ε_approx : ℝ}
    (hBv : 1 ≤ m → 2 * B_v < q₀) (hK_pos : 1 ≤ m → 1 ≤ K)
    (hkeys : 1 ≤ m → ValidBootstrapKeys s_key keys)
    (hBr0 : 1 ≤ m → 0 < B_range0)
    (hK0 : 1 ≤ m → (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : 1 ≤ m → ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : 1 ≤ m → ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : 1 ≤ m → ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : 1 ≤ m → ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in)
    (hM : 1 ≤ m → ∀ k : Fin t, 1 ≤ M k)
    (hBcur : 1 ≤ m → ∀ k : Fin t, 2 * (M k * B_cur k) < q₀)
    (hBr : 1 ≤ m → ∀ k : Fin t, 0 < B_rangeStep k)
    (hKr : 1 ≤ m → ∀ k : Fin t,
      ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
        B_rangeStep k)
    (hdS : 1 ≤ m → ∀ k : Fin t, ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
      ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k))
    (haS : 1 ≤ m → ∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
      |chebSum (cStep k) y -
        Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hBstep : 1 ≤ m → ∀ k : Fin t,
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
        (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
        (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
        ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ)) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (ckksMetaBootstrap P keys hdiv K diags0 c0 t M diagsStep cStep ct_in).phase
        (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) ((K : ℤ) • v_in + e_out) ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) e_out j‖ ≤
          ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
            cStep B_rangeStep ε_c2s ε_s2c ε_approx := by
  by_cases hm : 1 ≤ m
  · exact metaBootstrap_phase_and_error_le_pos hm (hBv hm) (hK_pos hm) P s_key keys (hkeys hm)
      hdiv diags0 c0 (hBr0 hm) (hK0 hm) (hdiags0 hm) (happrox0 hm) ct_in v_in (hv_in hm)
      (hph_in hm) t M B_cur diagsStep cStep B_rangeStep (hM hm) (hBcur hm) (hBr hm) (hKr hm)
      (hdS hm) (haS hm) (hBstep hm)
  · have hm0 : m = 0 := by omega
    let ph := (ckksMetaBootstrap P keys hdiv K diags0 c0 t M diagsStep cStep ct_in).phase
      (castPoly (q := P.q ℓ_out) s_key)
    refine ⟨centerLiftPoly ph - (K : ℤ) • v_in, ?_, fun j => ?_⟩
    · rw [add_sub_cancel, castPoly_centerLiftPoly]
    · exact absurd j.isLt (by simp [hm0])

/-- End-to-end decryption error bound for `t`-step `ckksMetaBootstrap`: if `v_in` encodes `z` at
scale `Δ_msg` within `E_msg`, then decrypting at scale `K * Δ_msg` recovers `z j` within
`E_msg / Δ_msg + E_final / (K * Δ_msg)`. (Existence of `j : Fin (2 ^ m / 2)` implies `1 ≤ m`.) -/
theorem decrypt_ckksMetaBootstrap_error_le {m b s r ℓ_out q₀ B_v K : ℕ}
    (hBv : 2 * B_v < q₀) (hK_pos : 1 ≤ K)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (hdiv : q₀ ∣ P.q ℓ_out) (diags0 : BootstrapDiags m) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (t : ℕ) (M B_cur : Fin t → ℕ) (diagsStep : Fin t → BootstrapDiags m)
    (cStep : Fin t → Fin (2 ^ (b + s)) → ℝ) (B_range0 : ℝ) (B_rangeStep : Fin t → ℝ)
    {ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ} (hΔ_msg : 0 < Δ_msg) (hBr0 : 0 < B_range0)
    (hK0 : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range0)
    (hdiags0 : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range0))
      ((K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags0)
    (happrox0 : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c0 y - Real.cos ((2 * Real.pi * (B_range0 * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)|
        ≤ ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in)
    (hz : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)
    (hM : ∀ k : Fin t, 1 ≤ M k) (hBcur : ∀ k : Fin t, 2 * (M k * B_cur k) < q₀)
    (hBr : ∀ k : Fin t, 0 < B_rangeStep k)
    (hKr : ∀ k : Fin t,
      ((M k * B_cur k : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
        B_rangeStep k)
    (hdS : ∀ k : Fin t, ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_rangeStep k))
      ((1 / (M k : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c (diagsStep k))
    (haS : ∀ (k : Fin t) (y : ℝ), |y| ≤ 1 →
      |chebSum (cStep k) y -
        Real.cos ((2 * Real.pi * (B_rangeStep k * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hBstep : ∀ k : Fin t,
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 k.val
        (fun i => M (Fin.castLE k.isLt.le i)) (fun i => B_cur (Fin.castLE k.isLt.le i))
        (fun i => cStep (Fin.castLE k.isLt.le i)) (fun i => B_rangeStep (Fin.castLE k.isLt.le i))
        ε_c2s ε_s2c ε_approx ≤ (B_cur k : ℝ))
    (hnowrap : (K : ℝ) * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
      ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
        cStep B_rangeStep ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) ((K : ℝ) * Δ_msg) (castPoly (q := P.q ℓ_out) s_key)
        (ckksMetaBootstrap P keys hdiv K diags0 c0 t M diagsStep cStep ct_in) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
          cStep B_rangeStep ε_c2s ε_s2c ε_approx / ((K : ℝ) * Δ_msg) := by
  let hd := pow_ne_zero m two_ne_zero
  have hm : 1 ≤ m := one_le_of_fin_half j
  have hK_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK_pos
  set E := ckksMetaBootstrapErr P b s r ℓ_out q₀ B_v K ksC2s ksS2c c0 B_range0 t M B_cur
    cStep B_rangeStep ε_c2s ε_s2c ε_approx
  obtain ⟨e_out, hph_out, hE_out⟩ := metaBootstrap_phase_and_error_le_pos hm hBv hK_pos P s_key
    keys hkeys hdiv diags0 c0 hBr0 hK0 hdiags0 happrox0 ct_in v_in hv_in hph_in t M B_cur
    diagsStep cStep B_rangeStep hM hBcur hBr hKr hdS haS hBstep
  have hslot (k : Fin (2 ^ m / 2)) :
      ‖embedInt hd ((K : ℤ) • v_in + e_out) k - ((K : ℝ) : ℂ) * embedInt hd v_in k‖ ≤ E := by
    have hsm : embedInt hd ((K : ℤ) • v_in + e_out) k - ((K : ℝ) : ℂ) * embedInt hd v_in k =
        embedInt hd e_out k := by
      simp only [map_add, Pi.add_apply, zsmul_eq_mul, map_mul, Pi.mul_apply, Int.cast_natCast,
        map_natCast, Pi.natCast_apply, Complex.ofReal_natCast]
      ring
    exact hsm.symm ▸ hE_out k
  have hnw : ∀ i : Fin (2 ^ m), |(((K : ℤ) • v_in + e_out).coeffs i : ℝ)| < (P.q ℓ_out : ℝ) / 2 :=
    fun i => (abs_coeffs_int_le_of_approx hm hK_R.le _ (embedInt hd v_in) (fun k =>
      norm_embedInt_le hd v_in (B := (B_v : ℝ)) (fun l => by
        simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hv_in l)) k)
      hslot i).trans_lt hnowrap
  have herr (k : Fin (2 ^ m / 2)) :
      ‖embedInt hd ((K : ℤ) • v_in + e_out) k - (((K : ℝ) * Δ_msg : ℝ) : ℂ) * z k‖ ≤
        (K : ℝ) * E_msg + E := by
    have h1 : ‖((K : ℝ) : ℂ) * embedInt hd v_in k - (((K : ℝ) * Δ_msg : ℝ) : ℂ) * z k‖ ≤
        (K : ℝ) * E_msg := by
      rw [show ((K : ℝ) : ℂ) * embedInt hd v_in k - (((K : ℝ) * Δ_msg : ℝ) : ℂ) * z k =
          ((K : ℝ) : ℂ) * (embedInt hd v_in k - (Δ_msg : ℂ) * z k) by
            rw [Complex.ofReal_mul]
            ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK_R]
      exact mul_le_mul_of_nonneg_left (hz k) hK_R.le
    exact (norm_sub_le_norm_sub_add_norm_sub _ (((K : ℝ) : ℂ) * embedInt hd v_in k) _).trans
      (by linarith [hslot k, h1])
  refine (decrypt_approx_error_le hd (mul_pos hK_R hΔ_msg) _ _ _ z hph_out hnw herr j).trans_eq ?_
  field_simp [hK_R.ne', hΔ_msg.ne']

/-- Strict single-step error-bound decrease when a refinement step reuses the same bootstrap
parameters with `1 ≤ m`, `0 < q₀`, `1 ≤ K`, `1 < M`, `M * B_cur ≤ B_v`, positive `SlotToCoeff`
key-switch parameters, and nonnegative `E_ev`. -/
theorem ckksBootstrapErr_refine_lt {m b s r ℓ_out q₀ B_v K M B_cur : ℕ}
    (hm : 1 ≤ m) (hq₀ : 0 < q₀) (hK : 1 ≤ K) (hM : 1 < M) (hMB : M * B_cur ≤ B_v)
    (P : LeveledParams m) (ksC2s ksS2c : KeySwitchSpec)
    (hb : 1 ≤ ksS2c.b) (hℓ : 1 ≤ ksS2c.ℓ) (hn : 1 ≤ ksS2c.noiseBound)
    (c : Fin (2 ^ (b + s)) → ℝ) {B_range ε_c2s ε_s2c ε_approx : ℝ}
    (hEv : 0 ≤ doubleAngleErr P r ℓ_out (ckksChebBSGSErr P b s (ℓ_out + r)
      (2 * (((2 ^ m / 2 : ℕ) : ℝ) * ε_c2s * (((2 ^ m : ℕ) : ℝ) * B_range) +
        (|P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range)| * ((2 ^ m / 2 : ℕ) : ℝ) +
          ((2 ^ m / 2 : ℕ) : ℝ) * ε_c2s) *
          (((2 ^ m : ℕ) : ℝ) * (ksC2s.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
            ((2 ^ ksC2s.b - 1 : ℕ) : ℝ) * (ksC2s.noiseBound : ℝ))) +
        (((2 ^ m : ℕ) : ℝ) * (ksC2s.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
          ((2 ^ ksC2s.b - 1 : ℕ) : ℝ) * (ksC2s.noiseBound : ℝ))) c +
      P.Δ (ℓ_out + r) * ε_approx)) :
    ckksBootstrapErr P b s r ℓ_out q₀ (M * B_cur) ksC2s ksS2c c B_range (1 / (M : ℝ))
      ε_c2s ε_s2c ε_approx <
    ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range (K : ℝ)
      ε_c2s ε_s2c ε_approx := by
  have hh_pos : (0 : ℝ) < (2 ^ m / 2 : ℕ) := by exact_mod_cast halfDim_pos hm
  have hK_R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hM_R : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlt_sc : (1 : ℝ) / (M : ℝ) < (K : ℝ) :=
    (div_lt_one (by linarith)).mpr hM_R |>.trans_le hK_R
  have hd_pos : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
  have hBks_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) * (ksS2c.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
      ((2 ^ ksS2c.b - 1 : ℕ) : ℝ) * (ksS2c.noiseBound : ℝ) := by
    have hpow : 1 ≤ 2 ^ ksS2c.b - 1 := by
      have : 2 ≤ 2 ^ ksS2c.b := Nat.le_self_pow (by omega) 2
      omega
    have hℓ_R : (0 : ℝ) < (ksS2c.ℓ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ
    have hp_R : (0 : ℝ) < ((2 ^ ksS2c.b - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hpow
    have hn_R : (0 : ℝ) < (ksS2c.noiseBound : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    positivity
  have hfac_pos : (0 : ℝ) < ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out :=
    div_pos (div_pos (Nat.cast_pos.mpr hq₀) Real.two_pi_pos) (P.Δ_pos ℓ_out)
  have hΔ1_pos : 0 < (1 / (M : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out := by
    simpa only [mul_div_assoc] using mul_pos (one_div_pos.mpr (by linarith)) hfac_pos
  have hΔ0_pos : 0 < (K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out := by
    simpa only [mul_div_assoc] using mul_pos (by linarith) hfac_pos
  have hΔ_lt : (1 / (M : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out <
      (K : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out := by
    simpa only [mul_div_assoc] using mul_lt_mul_of_pos_right hlt_sc hfac_pos
  have hsin_le :
      (1 / (M : ℝ)) * ((2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2)) * ((M * B_cur : ℕ) : ℝ) ^ 3) ≤
        (K : ℝ) * ((2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2)) * (B_v : ℝ) ^ 3) := by
    have hMB_R : ((M * B_cur : ℕ) : ℝ) ^ 3 ≤ (B_v : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hMB) 3
    exact mul_le_mul hlt_sc.le (mul_le_mul_of_nonneg_left hMB_R (by positivity))
      (by positivity) (by linarith)
  simp only [ckksBootstrapErr]
  rw [abs_of_pos hΔ1_pos, abs_of_pos hΔ0_pos]
  have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hΔ_lt hh_pos)
    (mul_pos (by norm_num : (0 : ℝ) < 2) hBks_pos)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔ_lt.le hEv)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hh_pos.le)
  have h3 := mul_le_mul_of_nonneg_left hsin_le hd_pos.le
  linarith only [h1, h2, h3]

/-! ### 4. Concrete Error-Bound-Decrease and Boundary Witnesses -/

private theorem metaWit_step_ratio (k : ℕ) :
    let q (j : ℕ) : ℕ :=
      match j with
      | 0 => 2 ^ 180
      | 1 => 2 ^ 220
      | n + 2 => 2 ^ (540 + 180 * n)
    let Δ (j : ℕ) : ℝ :=
      match j with
      | 0 => (2 : ℝ) ^ 40
      | 1 => (2 : ℝ) ^ 40
      | _ + 2 => (2 : ℝ) ^ 180
    Δ k = ((q k : ℝ) / (q (k + 1) : ℝ)) * Δ (k + 1) ^ 2 := by
  intro q Δ
  cases k with
  | zero =>
      simp only [q, Δ, Nat.cast_pow, Nat.cast_ofNat]
      norm_num
  | succ k =>
      cases k with
      | zero =>
          simp only [q, Δ, Nat.cast_pow, Nat.cast_ofNat]
          rw [← pow_mul, div_mul_eq_mul_div, ← pow_add, eq_div_iff (by positivity), ← pow_add]
      | succ n =>
          simp only [q, Δ]
          have hpos : (2 : ℝ) ^ (540 + 180 * (n + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
          rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_mul_eq_mul_div,
            eq_div_iff hpos, ← pow_add, ← pow_add]
          exact congrArg ((2 : ℝ) ^ ·) (by omega)

private noncomputable def metaWitCoeffs : Fin (2 ^ (1 + 1)) → ℝ :=
  let α := Real.pi / (2 : ℝ) ^ 17
  let β := -Real.pi / (2 : ℝ) ^ 21
  ![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0]

private theorem metaWit_cheb_approx (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum metaWitCoeffs y -
      Real.cos ((2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) /
        2 ^ 20)| ≤ 1 / (2 : ℝ) ^ 60 := by
  have hθ_bd : |(Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21| ≤ 1 / (2 : ℝ) ^ 14 := by
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    calc |(Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21|
        ≤ |(Real.pi / (2 : ℝ) ^ 17) * y| + |Real.pi / (2 : ℝ) ^ 21| := abs_sub _ _
      _ = (Real.pi / (2 : ℝ) ^ 17) * |y| + Real.pi / (2 : ℝ) ^ 21 := by
          rw [abs_mul, abs_of_pos (div_pos Real.pi_pos (by norm_num)),
            abs_of_pos (div_pos Real.pi_pos (by norm_num))]
      _ ≤ (4 / (2 : ℝ) ^ 17) * 1 + 4 / (2 : ℝ) ^ 21 := by gcongr
      _ ≤ 1 / (2 : ℝ) ^ 14 := by norm_num
  have harg : (2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ 20 =
      (Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21 := by
    push_cast
    ring
  have hval : chebSum metaWitCoeffs y =
      1 - ((Real.pi / (2 : ℝ) ^ 17) * y - Real.pi / (2 : ℝ) ^ 21) ^ 2 / 2 := by
    change ∑ i : Fin 4, metaWitCoeffs i * (T ℝ (i.val : ℤ)).eval y = _
    rw [Fin.sum_univ_four]
    rw [show ((0 : Fin 4).val : ℤ) = 0 from rfl, show ((1 : Fin 4).val : ℤ) = 1 from rfl,
      show ((2 : Fin 4).val : ℤ) = 2 from rfl, T_zero, T_one, T_two]
    dsimp only [metaWitCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, zero_mul, add_zero]
    ring
  rw [harg, hval, abs_sub_comm]
  exact (Real.cos_bound (hθ_bd.trans (by norm_num))).trans
    (by linarith only [pow_le_pow_left₀ (abs_nonneg _) hθ_bd 4])

private theorem metaWit_coeffs_le (i : Fin 4) : |metaWitCoeffs i| ≤ 2 := by
  have h1 := Real.pi_pos
  have h2 := Real.pi_lt_four
  fin_cases i <;>
    simp only [metaWitCoeffs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, abs_le] <;>
    constructor <;> nlinarith

private theorem doubleAngleErr_nonneg {m : ℕ} (P : LeveledParams m) :
    ∀ (r ℓ : ℕ) {E : ℝ}, 0 ≤ E → 0 ≤ doubleAngleErr P r ℓ E
  | 0, _, _, hE => hE
  | r + 1, ℓ, E, hE =>
      doubleAngleErr_nonneg P r ℓ (by
        have hq := P.q_pos (ℓ + r)
        have hq' := P.q_pos (ℓ + r + 1)
        have hΔ := P.Δ_pos (ℓ + r + 1)
        simp only [mulRescaleErr, rescaleNoise]
        positivity)

private theorem metaWit_da_step (P : LeveledParams 2) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) (hΔ : ∀ k, P.Δ (k + 2) = (2 : ℝ) ^ 180)
    (hlen : ∀ k, P.ksLen (k + 2) = 540 + 180 * k)
    (hrat : ∀ k, (P.q (k + 2) : ℝ) / (P.q (k + 3) : ℝ) = 1 / (2 : ℝ) ^ 180)
    (k : ℕ) (hk : k < 19) (x : ℝ) (hx1 : (2 : ℝ) ^ 110 ≤ x) (hx2 : x ≤ (2 : ℝ) ^ 170) :
    x ≤ 2 * mulRescaleErr P (2 + k) 1 1 x x + 1 / 2 ∧
      2 * mulRescaleErr P (2 + k) 1 1 x x + 1 / 2 ≤ (17 / 4 : ℝ) * x := by
  have h1 : 2 + k = k + 2 := by omega
  rw [h1]
  simp only [mulRescaleErr, rescaleNoise, hb, hks, hs]
  rw [show k + 2 + 1 = k + 3 by omega, hrat k, show k + 3 = (k + 1) + 2 by omega, hΔ (k + 1),
    hlen (k + 1)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul]
  have hkR : (k : ℝ) ≤ 19 := by exact_mod_cast hk.le
  constructor <;> nlinarith only [hx1, hx2, hkR, sq_nonneg x]

private theorem metaWit_bsgs_bounds (P : LeveledParams 2) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) (hΔ : ∀ k, P.Δ (k + 2) = (2 : ℝ) ^ 180)
    (hlen : ∀ k, P.ksLen (k + 2) = 540 + 180 * k)
    (hrat : ∀ k, (P.q (k + 2) : ℝ) / (P.q (k + 3) : ℝ) = 1 / (2 : ℝ) ^ 180) :
    let E_c2s := 2 * (((2 ^ 2 / 2 : ℕ) : ℝ) * 10 * (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82) +
      (|P.Δ 24 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82)| * ((2 ^ 2 / 2 : ℕ) : ℝ) +
        ((2 ^ 2 / 2 : ℕ) : ℝ) * 10) *
        (((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) * 1)) +
      ((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) * 1
    (2 : ℝ) ^ 110 ≤ ckksChebBSGSErr P 1 1 21 E_c2s metaWitCoeffs +
        P.Δ 21 * (1 / (2 : ℝ) ^ 60) ∧
      ckksChebBSGSErr P 1 1 21 E_c2s metaWitCoeffs + P.Δ 21 * (1 / (2 : ℝ) ^ 60) ≤
        (2 : ℝ) ^ 121 := by
  have hc0 := metaWit_coeffs_le 0
  have hc1 := metaWit_coeffs_le 1
  have hc2 := metaWit_coeffs_le 2
  have hc3 : metaWitCoeffs 3 = 0 := by simp [metaWitCoeffs]
  simp only [ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
    mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, chebQuot, chebRem,
    show (24 : ℕ) = 22 + 2 by decide, show (23 : ℕ) = 21 + 2 by decide,
    show (22 : ℕ) = 20 + 2 by decide, show (21 : ℕ) = 19 + 2 by decide, hrat, hΔ, hlen, hb, hks,
    hs, Nat.reducePow, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv]
  simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reducePow, Nat.reduceAdd, ↓reduceDIte, ↓reduceIte, Fin.reduceFinMk]
  have h0_nn : 0 ≤ |metaWitCoeffs 0| := abs_nonneg _
  have h1_nn : 0 ≤ |metaWitCoeffs 1| := abs_nonneg _
  have h2_nn : 0 ≤ |metaWitCoeffs 2| := abs_nonneg _
  norm_num
  rw [hc3, abs_zero, mul_zero]
  norm_num
  constructor <;> linarith only [hc0, hc1, hc2, h0_nn, h1_nn, h2_nn]

private theorem metaWit_da20_le (P : LeveledParams 2) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) (hΔ : ∀ k, P.Δ (k + 2) = (2 : ℝ) ^ 180)
    (hq1 : P.q 1 = 2 ^ 220) (hq2 : P.q 2 = 2 ^ 540)
    (hlen : ∀ k, P.ksLen (k + 2) = 540 + 180 * k)
    (hrat : ∀ k, (P.q (k + 2) : ℝ) / (P.q (k + 3) : ℝ) = 1 / (2 : ℝ) ^ 180)
    {x0 : ℝ} (h0_lo : (2 : ℝ) ^ 110 ≤ x0) (h0_hi : x0 ≤ (2 : ℝ) ^ 121) :
    0 ≤ doubleAngleErr P 20 1 x0 ∧ doubleAngleErr P 20 1 x0 ≤ (2 : ℝ) ^ 25 := by
  have hx0_nn : 0 ≤ x0 := (by norm_num : (0 : ℝ) ≤ 2 ^ 110).trans h0_lo
  have hda19 : doubleAngleErr P 19 2 x0 ≤ (17 / 4 : ℝ) ^ 19 * (2 : ℝ) ^ 121 :=
    (doubleAngleErr_le_pow_mul P (α := 17 / 4) (E_max := (2 : ℝ) ^ 170) (by norm_num) 19 2
      hx0_nn (by linarith only [h0_hi]) fun k hk x h1 h2 =>
        metaWit_da_step P hb hks hs hΔ hlen hrat k hk x (h0_lo.trans h1) h2).trans
      (mul_le_mul_of_nonneg_left h0_hi (by positivity))
  have hda19_nn : 0 ≤ doubleAngleErr P 19 2 x0 := doubleAngleErr_nonneg P 19 2 hx0_nn
  have hstep1 : doubleAngleErr P 20 1 x0 =
      2 * mulRescaleErr P 1 1 1 (doubleAngleErr P 19 2 x0) (doubleAngleErr P 19 2 x0) + 1 / 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [hstep1]
    simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, hb, hks, hs, hq1, hq2, hΔ 0,
      hlen 0]
    positivity
  rw [hstep1]
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, hb, hks, hs, hq1, hq2, hΔ 0,
    hlen 0, Nat.cast_pow, Nat.cast_ofNat]
  have hqrat : ((2 : ℝ) ^ 220) / ((2 : ℝ) ^ 540) = 1 / (2 : ℝ) ^ 320 := by
    rw [show (540 : ℕ) = 220 + 320 by decide, pow_add, div_mul_eq_div_div,
      div_self (pow_ne_zero _ two_ne_zero)]
  have h19 : doubleAngleErr P 19 2 x0 ≤ (2 : ℝ) ^ 161 := hda19.trans (by
    have hp := mul_le_mul_of_nonneg_right (by norm_num : (17 / 4 : ℝ) ^ 19 ≤ (2 : ℝ) ^ 40)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 121)
    linarith only [hp, show (2 : ℝ) ^ 40 * (2 : ℝ) ^ 121 = (2 : ℝ) ^ 161 by norm_num])
  have hsq : doubleAngleErr P 19 2 x0 * doubleAngleErr P 19 2 x0 ≤ (2 : ℝ) ^ 322 :=
    (mul_self_le_mul_self hda19_nn h19).trans_eq (by rw [← pow_add])
  have hnum : (2 : ℝ) ^ 180 * 1 * doubleAngleErr P 19 2 x0 +
      (2 : ℝ) ^ 180 * 1 * doubleAngleErr P 19 2 x0 +
      doubleAngleErr P 19 2 x0 * doubleAngleErr P 19 2 x0 +
      2 ^ 2 * ((540 + 180 * 0 : ℕ) : ℝ) * 2 ^ 2 * ((2 ^ 1 - 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 343 := by
    have hm1' : (2 : ℝ) ^ 180 * 1 * doubleAngleErr P 19 2 x0 ≤ (2 : ℝ) ^ 341 := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left h19 (by positivity)).trans_eq (by rw [← pow_add])
    have hc : (2 : ℝ) ^ 2 * ((540 + 180 * 0 : ℕ) : ℝ) * 2 ^ 2 * ((2 ^ 1 - 1 : ℕ) : ℝ) *
        ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 322 :=
      (by norm_num : _ ≤ (2 : ℝ) ^ 14).trans (pow_le_pow_right₀ (by norm_num) (by decide))
    have hsum : (2 : ℝ) ^ 341 + (2 : ℝ) ^ 341 + (2 : ℝ) ^ 322 + (2 : ℝ) ^ 322 ≤ (2 : ℝ) ^ 343 := by
      rw [show (343 : ℕ) = 322 + 21 by decide, show (341 : ℕ) = 322 + 19 by decide,
        pow_add, pow_add, show (2 : ℝ) ^ 19 = 524288 by norm_num,
        show (2 : ℝ) ^ 21 = 2097152 by norm_num]
      have heq : (2 : ℝ) ^ 322 * (524288 + 524288 + 1 + 1) ≤ (2 : ℝ) ^ 322 * 2097152 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      simpa only [mul_add, mul_one] using heq
    exact (add_le_add (add_le_add (add_le_add hm1' hm1') hsq) hc).trans hsum
  rw [hqrat]
  have hmul' : (1 : ℝ) / (2 : ℝ) ^ 320 * ((2 : ℝ) ^ 180 * 1 * doubleAngleErr P 19 2 x0 +
      (2 : ℝ) ^ 180 * 1 * doubleAngleErr P 19 2 x0 +
      doubleAngleErr P 19 2 x0 * doubleAngleErr P 19 2 x0 +
      2 ^ 2 * ((540 + 180 * 0 : ℕ) : ℝ) * 2 ^ 2 * ((2 ^ 1 - 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ 23 :=
    (mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq (by
      rw [show (343 : ℕ) = 320 + 23 by decide, pow_add, ← mul_assoc,
        one_div_mul_cancel (pow_ne_zero _ two_ne_zero), one_mul])
  have hrn : ((2 ^ 2 : ℕ) : ℝ) / 2 * (1 + ((2 ^ 2 : ℕ) : ℝ) * (1 : ℝ)) = 10 := by norm_num
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hmul' hrn ⊢
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hmul' hrn.le) (by norm_num))
    (1 / 2 : ℝ)).trans (by norm_num)

private theorem metaWit_err_lt (P : LeveledParams 2) (hΔ1 : P.Δ 1 = (2 : ℝ) ^ 40)
    (hlen1 : P.ksLen 1 = 220) {x0 : ℝ}
    (hx0 : x0 = ckksChebBSGSErr P 1 1 21
      (2 * (((2 ^ 2 / 2 : ℕ) : ℝ) * 10 * (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82) +
        (|P.Δ 24 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82)| * ((2 ^ 2 / 2 : ℕ) : ℝ) +
          ((2 ^ 2 / 2 : ℕ) : ℝ) * 10) *
          (((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) *
            ((1 : ℕ) : ℝ))) +
        (((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) *
          ((1 : ℕ) : ℝ)))
      metaWitCoeffs + P.Δ 21 * (1 / (2 : ℝ) ^ 60))
    (hda20_nn : 0 ≤ doubleAngleErr P 20 1 x0) (hda20_le : doubleAngleErr P 20 1 x0 ≤ (2 : ℝ) ^ 25) :
    ckksBootstrapErr P 1 1 20 1 (2 ^ 80) (2 ^ 68) ⟨1, P.ksLen 24, 1⟩ ⟨1, P.ksLen 1, 1⟩
      metaWitCoeffs ((2 : ℝ) ^ 82) 1 10 10 (1 / (2 : ℝ) ^ 60) < (2 : ℝ) ^ 65 := by
  have hsc_pos : (0 : ℝ) < 1 * ((2 ^ 80 : ℕ) / (2 * Real.pi)) / (2 : ℝ) ^ 40 := by positivity
  have hsc_le : (1 : ℝ) * ((2 ^ 80 : ℕ) / (2 * Real.pi)) / (2 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 40 / 6 := by
    rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, div_div,
      show (2 : ℝ) ^ 80 = (2 : ℝ) ^ 40 * (2 : ℝ) ^ 40 by rw [← pow_add],
      show (2 : ℝ) ^ 40 * (2 : ℝ) ^ 40 / (2 * Real.pi * (2 : ℝ) ^ 40) =
        (2 : ℝ) ^ 40 / (2 * Real.pi) by field_simp [pow_ne_zero 40 (two_ne_zero (α := ℝ))]]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
  have hΔ24_pos : 0 < P.Δ 24 / (4 * (2 : ℝ) ^ 82) := div_pos (P.Δ_pos 24) (by positivity)
  have ht3 := mul_le_mul hsc_le hda20_le hda20_nn (by positivity)
  have ht4 : (4 : ℝ) * 1 * (2 * Real.pi ^ 2 / (3 * ((2 ^ 80 : ℕ) : ℝ) ^ 2) *
      ((2 ^ 68 : ℕ) : ℝ) ^ 3) ≤ (2 : ℝ) ^ 50 := by
    have h1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [hpi2] : 2 * Real.pi ^ 2 ≤ 32)
        (by positivity : (0 : ℝ) ≤ 3 * ((2 ^ 80 : ℕ) : ℝ) ^ 2))
      (by positivity : (0 : ℝ) ≤ ((2 ^ 68 : ℕ) : ℝ) ^ 3)
    have hm := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4 * 1)
    refine hm.trans ?_
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  simp only [ckksBootstrapErr, hΔ1, hlen1, Nat.reduceAdd, Nat.reducePow,
    Nat.reduceSub, Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat]
  rw [abs_of_pos hΔ24_pos, abs_of_pos (by
    rw [show (1208925819614629174706176 : ℝ) = ((2 ^ 80 : ℕ) : ℝ) by norm_num]
    exact hsc_pos)]
  rw [show doubleAngleErr P 20 1 _ = doubleAngleErr P 20 1 x0 from
    congrArg (doubleAngleErr P 20 1) (by
      simp only [hx0, abs_of_pos hΔ24_pos, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv,
        Nat.cast_one, Nat.cast_ofNat])]
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hsc_le ht3 ht4
  linarith only [hsc_le, hda20_le, ht3, ht4]

private theorem metaWit_params_exists :
    ∃ P : LeveledParams 2, P.b = 1 ∧ P.kskBound = 1 ∧ P.secretBound = 1 ∧
      P.q 1 = 2 ^ 220 ∧ P.q 2 = 2 ^ 540 ∧ P.Δ 1 = (2 : ℝ) ^ 40 ∧
      (∀ k, P.Δ (k + 2) = (2 : ℝ) ^ 180) ∧ P.ksLen 1 = 220 ∧
      (∀ k, P.ksLen (k + 2) = 540 + 180 * k) ∧
      (∀ k, (P.q (k + 2) : ℝ) / (P.q (k + 3) : ℝ) = 1 / (2 : ℝ) ^ 180) := by
  let qFn (j : ℕ) : ℕ :=
    match j with | 0 => 2 ^ 180 | 1 => 2 ^ 220 | n + 2 => 2 ^ (540 + 180 * n)
  let ΔFn (j : ℕ) : ℝ :=
    match j with | 0 => (2 : ℝ) ^ 40 | 1 => (2 : ℝ) ^ 40 | _ + 2 => (2 : ℝ) ^ 180
  let ℓFn (j : ℕ) : ℕ :=
    match j with | 0 => 180 | 1 => 220 | n + 2 => 540 + 180 * n
  let P : LeveledParams 2 :=
    ⟨qFn, fun j => by cases j with | zero => positivity | succ j => cases j <;> positivity,
     ΔFn, fun j => by cases j with | zero => positivity | succ j => cases j <;> positivity,
     metaWit_step_ratio, 1, ℓFn,
     fun j => by cases j with | zero => simp [qFn, ℓFn] | succ j => cases j <;> simp [qFn, ℓFn],
     1, 1, 4⟩
  refine ⟨P, rfl, rfl, rfl, rfl, by dsimp only [P, qFn], rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun k => ?_⟩
  rw [show k + 3 = (k + 1) + 2 by omega]
  dsimp only [P, qFn]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    show 540 + 180 * (k + 1) = (540 + 180 * k) + 180 by omega,
    pow_add (2 : ℝ) (540 + 180 * k) 180, div_mul_eq_div_div, div_self (pow_ne_zero _ two_ne_zero)]

private theorem metaWit_valid_keys (P : LeveledParams 2) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hsP : P.secretBound = 1) (s_key e_err : Negacyclic ℤ (2 ^ 2))
    (hs : ∀ i : Fin (2 ^ 2), |s_key.coeffs i| ≤ (1 : ℕ))
    (he : ∀ i : Fin (2 ^ 2), |e_err.coeffs i| ≤ (1 : ℕ))
    (a : (q : ℕ) → Negacyclic (ZMod q) (2 ^ 2)) :
    let mkKsk (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 2)) : KeySwitchKey (2 ^ 2) q ℓ :=
      kskEncrypt 1 (castPoly s_key) tgt (fun _ => a q) (fun _ => e_err)
    ValidBootstrapKeys s_key (⟨fun k => mkKsk (P.q k) (P.ksLen k) (castPoly (q := P.q k) s_key ^ 2),
      fun k => mkKsk (P.q 24) (P.ksLen 24)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 24) s_key)),
      mkKsk (P.q 24) (P.ksLen 24)
        (galoisAutomorph 7 (odd_two_mul_sub_one (pow_ne_zero 2 two_ne_zero))
          (castPoly (q := P.q 24) s_key)),
      fun k => mkKsk (P.q 1) (P.ksLen 1)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 1) s_key))⟩ :
      BootstrapKeys P 24 1 ⟨1, P.ksLen 24, 1⟩ ⟨1, P.ksLen 1, 1⟩) := by
  intro mkKsk
  have hg (k : ℕ) : P.q k ≤ 2 ^ (P.ksLen k * 1) := by simpa only [hb] using P.q_le_gadget k
  have hmk (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 2)) :
      IsKSK 1 (castPoly s_key) tgt (mkKsk q ℓ tgt) (fun _ => e_err) :=
    isKSK_kskEncrypt 1 (castPoly s_key) tgt _ _
  exact ⟨⟨by simpa only [hsP] using hs, fun k => ⟨fun _ => e_err,
      by simpa only [hb] using hmk (P.q k) (P.ksLen k) _, by simpa only [hks] using fun _ => he⟩⟩,
    ⟨hg 24, fun _ => ⟨fun _ => e_err, hmk _ _ _, fun _ => he⟩⟩,
    ⟨hg 24, ⟨fun _ => e_err, hmk _ _ _, fun _ => he⟩⟩,
    ⟨hg 1, fun _ => ⟨fun _ => e_err, hmk _ _ _, fun _ => he⟩⟩⟩

private theorem metaWit_refine_lt (P : LeveledParams 2) (hlen1 : P.ksLen 1 = 220) {x0 : ℝ}
    (hx0 : x0 = ckksChebBSGSErr P 1 1 21
      (2 * (((2 ^ 2 / 2 : ℕ) : ℝ) * 10 * (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82) +
        (|P.Δ 24 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82)| * ((2 ^ 2 / 2 : ℕ) : ℝ) +
          ((2 ^ 2 / 2 : ℕ) : ℝ) * 10) *
          (((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) *
            ((1 : ℕ) : ℝ))) +
        (((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 24 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) *
          ((1 : ℕ) : ℝ)))
      metaWitCoeffs + P.Δ 21 * (1 / (2 : ℝ) ^ 60))
    (hda20_nn : 0 ≤ doubleAngleErr P 20 1 x0) :
    ckksMetaBootstrapErr P 1 1 20 1 (2 ^ 80) (2 ^ 68) 1 ⟨1, P.ksLen 24, 1⟩ ⟨1, P.ksLen 1, 1⟩
      metaWitCoeffs ((2 : ℝ) ^ 82) 1 (fun _ => 4) (fun _ => 2 ^ 65) (fun _ => metaWitCoeffs)
      (fun _ => (2 : ℝ) ^ 82) 10 10 (1 / (2 : ℝ) ^ 60) <
    ckksBootstrapErr P 1 1 20 1 (2 ^ 80) (2 ^ 68) ⟨1, P.ksLen 24, 1⟩ ⟨1, P.ksLen 1, 1⟩
      metaWitCoeffs ((2 : ℝ) ^ 82) 1 10 10 (1 / (2 : ℝ) ^ 60) := by
  have hEv' : 0 ≤ doubleAngleErr P 20 1 (ckksChebBSGSErr P 1 1 21
      (2 * (((2 ^ 2 / 2 : ℕ) : ℝ) * 10 * (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82) +
        (|P.Δ 24 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82)| * ((2 ^ 2 / 2 : ℕ) : ℝ) +
          ((2 ^ 2 / 2 : ℕ) : ℝ) * 10) *
          (((2 ^ 2 : ℕ) : ℝ) * ((⟨1, P.ksLen 24, 1⟩ : KeySwitchSpec).ℓ : ℝ) *
            ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ (⟨1, P.ksLen 24, 1⟩ : KeySwitchSpec).b - 1 : ℕ) : ℝ) *
            ((⟨1, P.ksLen 24, 1⟩ : KeySwitchSpec).noiseBound : ℝ))) +
        (((2 ^ 2 : ℕ) : ℝ) * ((⟨1, P.ksLen 24, 1⟩ : KeySwitchSpec).ℓ : ℝ) * ((2 ^ 2 : ℕ) : ℝ) *
          ((2 ^ (⟨1, P.ksLen 24, 1⟩ : KeySwitchSpec).b - 1 : ℕ) : ℝ) *
          ((⟨1, P.ksLen 24, 1⟩ : KeySwitchSpec).noiseBound : ℝ)))
      metaWitCoeffs + P.Δ 21 * (1 / (2 : ℝ) ^ 60)) :=
    (congrArg (fun u => 0 ≤ doubleAngleErr P 20 1 u) hx0).mp hda20_nn
  simpa only [ckksMetaBootstrapErr, Nat.cast_one, Nat.cast_ofNat] using
    ckksBootstrapErr_refine_lt (m := 2) (b := 1) (s := 1) (r := 20) (ℓ_out := 1) (q₀ := 2 ^ 80)
      (B_v := 2 ^ 68) (K := 1) (M := 4) (B_cur := 2 ^ 65) (by decide) (by positivity) le_rfl
      (by decide) (by decide) P ⟨1, P.ksLen 24, 1⟩ ⟨1, P.ksLen 1, 1⟩ le_rfl
      (by rw [hlen1]; decide) le_rfl metaWitCoeffs hEv'

-- W1: Joint-satisfiability strict error-bound-decrease witness at `m = 2` (`d = 4`, `h = 2`),
-- `b = 1, s = 1, r = 20, ℓ_out = 1, q₀ = 2 ^ 80 ∣ 2 ^ 220 = P.q 1, K = 1, M = 4, B_cur = 2 ^ 65`:
-- proves `E_1 < E_0` strictly and end-to-end `decrypt_ckksMetaBootstrap_error_le < 1 / 3`
-- (strictly below `‖z j‖ = 1 / 2`).
private example :
    ∃ P : LeveledParams 2,
      let q₀ : ℕ := 2 ^ 80
      let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 24, 1⟩
      let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 1, 1⟩
      let s_key : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
      let e_err : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]
      let a (q : ℕ) : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
      let mkKsk (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 2)) : KeySwitchKey (2 ^ 2) q ℓ :=
        kskEncrypt 1 (castPoly s_key) tgt (fun _ => a q) (fun _ => e_err)
      let keys : BootstrapKeys P 24 1 ksC2s ksS2c :=
        ⟨fun k => mkKsk (P.q k) (P.ksLen k) (castPoly (q := P.q k) s_key ^ 2),
         fun k => mkKsk (P.q 24) (P.ksLen 24)
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 24) s_key)),
         mkKsk (P.q 24) (P.ksLen 24)
          (galoisAutomorph 7 (odd_two_mul_sub_one (pow_ne_zero 2 two_ne_zero))
            (castPoly (q := P.q 24) s_key)),
         fun k => mkKsk (P.q 1) (P.ksLen 1)
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 1) s_key))⟩
      let Δ_c2s := P.Δ 24 / (4 * (2 : ℝ) ^ 82)
      let Δ_s2c0 := (1 : ℝ) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1
      let Δ_s2c1 := (1 / (4 : ℝ)) * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1
      let diags0 : BootstrapDiags 2 :=
        ⟨fun hi k => encode (by decide) Δ_c2s fun j =>
          (slotToCoeffMat 2 hi).conjTranspose j (j + k),
         fun hi k => encode (by decide) Δ_s2c0 fun j => slotToCoeffMat 2 hi j (j + k)⟩
      let diags1 : BootstrapDiags 2 :=
        ⟨fun hi k => encode (by decide) Δ_c2s fun j =>
          (slotToCoeffMat 2 hi).conjTranspose j (j + k),
         fun hi k => encode (by decide) Δ_s2c1 fun j => slotToCoeffMat 2 hi j (j + k)⟩
      let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
      let ct_in := encrypt (castPoly (q := q₀) s_key) (a q₀)
        (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z) e_err
      let E0 := ckksBootstrapErr P 1 1 20 1 q₀ (2 ^ 68) ksC2s ksS2c metaWitCoeffs
        ((2 : ℝ) ^ 82) 1 10 10 (1 / (2 : ℝ) ^ 60)
      let E1 := ckksMetaBootstrapErr P 1 1 20 1 q₀ (2 ^ 68) 1 ksC2s ksS2c metaWitCoeffs
        ((2 : ℝ) ^ 82) 1 (fun _ => 4) (fun _ => 2 ^ 65) (fun _ => metaWitCoeffs)
        (fun _ => (2 : ℝ) ^ 82) 10 10 (1 / (2 : ℝ) ^ 60)
      ∃ hdiv : q₀ ∣ P.q 1, E1 < E0 ∧
        ∀ j, ‖decrypt (pow_ne_zero 2 two_ne_zero) ((1 : ℝ) * (2 : ℝ) ^ 67)
          (castPoly (q := P.q 1) s_key)
          (ckksMetaBootstrap (r := 20) P keys hdiv 1 diags0 metaWitCoeffs 1
            (fun _ => 4) (fun _ => diags1) (fun _ => metaWitCoeffs) ct_in) j - z j‖ < 1 / 3 := by
  obtain ⟨P, hb, hks, hsec, hq1, hq2, hΔ1, hΔ, hlen1, hlen, hrat⟩ := metaWit_params_exists
  refine ⟨P, ?_⟩
  intro q₀ ksC2s ksS2c s_key e_err a mkKsk keys Δ_c2s Δ_s2c0 Δ_s2c1 diags0 diags1 z ct_in E0 E1
  refine ⟨hq1 ▸ Nat.pow_dvd_pow 2 (by decide), ?_⟩
  have he : ∀ i : Fin (2 ^ 2), |e_err.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hkeys : ValidBootstrapKeys s_key keys := metaWit_valid_keys P hb hks hsec s_key e_err
    (fun i => by fin_cases i <;> decide) he a
  have hdiags (Δs : ℝ) : ValidBootstrapDiags Δ_c2s Δs 10 10
      ⟨fun hi k => encode (by decide) Δ_c2s fun j => (slotToCoeffMat 2 hi).conjTranspose j (j + k),
       fun hi k => encode (by decide) Δs fun j => slotToCoeffMat 2 hi j (j + k)⟩ :=
    ⟨fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) Δ_c2s _ _).trans (by norm_num),
     fun _ _ _ => (norm_embedInt_encode_sub_le (by decide) Δs _ _).trans (by norm_num)⟩
  let v_in := encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z + e_err
  have hz (j : Fin (2 ^ 2 / 2)) : ‖embedInt (pow_ne_zero 2 two_ne_zero) v_in j -
      ((2 ^ 67 : ℝ) : ℂ) * z j‖ ≤ 6 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (by decide) ((2 : ℝ) ^ 67) (B := 1) z e_err
      (fun i => by exact_mod_cast he i) j).trans (by norm_num)
  have hvin (i : Fin (2 ^ 2)) : |v_in.coeffs i| ≤ (2 ^ 68 : ℕ) := by
    exact_mod_cast ((abs_coeffs_int_le_of_approx (by decide : 1 ≤ 2) (by positivity) v_in z
      (M := 1 / 2) (fun j => by fin_cases j <;> simp [z]) hz i).trans (by norm_num) :
      |(v_in.coeffs i : ℝ)| ≤ (2 : ℝ) ^ 68)
  obtain ⟨h0_lo, h0_hi⟩ := metaWit_bsgs_bounds P hb hks hsec hΔ hlen hrat
  obtain ⟨hda20_nn, hda20_le⟩ := metaWit_da20_le P hb hks hsec hΔ hq1 hq2 hlen hrat h0_lo h0_hi
  have hE0_lt : E0 < (2 : ℝ) ^ 65 :=
    metaWit_err_lt P hΔ1 hlen1 (by simp only [Nat.cast_one]) hda20_nn hda20_le
  have hE1_lt_E0 : E1 < E0 := metaWit_refine_lt P hlen1 (by simp only [Nat.cast_one]) hda20_nn
  have hnw : ((1 : ℕ) : ℝ) * (((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 68 : ℕ) : ℝ)) + E1 < (P.q 1 : ℝ) / 2 := by
    rw [hq1]
    norm_num
    linarith only [hE1_lt_E0, hE0_lt]
  have hKr0 : ((2 ^ 68 : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ 2 * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 82 := by norm_num [hsec, q₀]
  have hKr1 : ((4 * 2 ^ 65 : ℕ) : ℝ) + (q₀ : ℝ) * (((2 ^ 2 * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 82 := by norm_num [hsec, q₀]
  have hdec := decrypt_ckksMetaBootstrap_error_le (by norm_num [q₀]) le_rfl P s_key keys hkeys
    (hq1 ▸ Nat.pow_dvd_pow 2 (by decide)) diags0 metaWitCoeffs 1 (fun _ => 4) (fun _ => 2 ^ 65)
    (fun _ => diags1) (fun _ => metaWitCoeffs) ((2 : ℝ) ^ 82) (fun _ => (2 : ℝ) ^ 82)
    (by positivity) (by positivity) hKr0
    (by simpa only [Δ_c2s, Δ_s2c0, diags0, Nat.reducePow, Nat.reduceAdd, Nat.cast_one,
      Nat.cast_ofNat] using hdiags Δ_s2c0)
    metaWit_cheb_approx ct_in v_in z hvin (phase_encrypt _ _ _ _) hz (fun _ => by decide)
    (fun _ => by norm_num [q₀]) (fun _ => by positivity) (fun _ => hKr1)
    (fun _ => by simpa only [Δ_c2s, Δ_s2c1, diags1, Nat.reducePow, Nat.reduceAdd, Nat.cast_one,
      Nat.cast_ofNat] using hdiags Δ_s2c1)
    (fun _ => metaWit_cheb_approx) (fun k => by
      fin_cases k
      simpa only [ckksMetaBootstrapErr, Fin.val_zero, q₀, ksC2s, ksS2c, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one] using hE0_lt.le) hnw
  refine ⟨hE1_lt_E0, fun j => lt_of_le_of_lt (by simpa only [Nat.cast_one] using hdec j) ?_⟩
  change 6 / (2 : ℝ) ^ 67 + E1 / ((1 : ℝ) * (2 : ℝ) ^ 67) < 1 / 3
  norm_num
  linarith only [hE1_lt_E0, hE0_lt]

-- W2: Boundary checks — `t = 0` recovery and `m = 0` vacuous-slot phase identity (arbitrary keys,
-- diagonals, coefficients, `K = 0`, `M = 0`).
private example {b s r ℓ_out q₀ : ℕ} (P : LeveledParams 0) {ksC2s ksS2c : KeySwitchSpec}
    (s_key : Negacyclic ℤ (2 ^ 0))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hdiv : q₀ ∣ P.q ℓ_out) (diags0 : BootstrapDiags 0) (c0 : Fin (2 ^ (b + s)) → ℝ)
    (diagsStep : Fin 2 → BootstrapDiags 0) (cStep : Fin 2 → Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ 0) q₀) (v_in : Negacyclic ℤ (2 ^ 0)) :
    ckksMetaBootstrap P keys hdiv 0 diags0 c0 0 Fin.elim0 Fin.elim0 Fin.elim0 ct_in =
        ckksBootstrap P keys diags0 c0 ct_in ∧
      ∃ e_out : Negacyclic ℤ (2 ^ 0),
        (ckksMetaBootstrap P keys hdiv 0 diags0 c0 2 (fun _ => 0) diagsStep cStep ct_in).phase
          (castPoly (q := P.q ℓ_out) s_key) =
          castPoly (q := P.q ℓ_out) ((0 : ℤ) • v_in + e_out) ∧
        ∀ j : Fin (2 ^ 0 / 2),
          ‖embedInt (pow_ne_zero 0 two_ne_zero) e_out j‖ ≤
            ckksMetaBootstrapErr P b s r ℓ_out q₀ 0 0 ksC2s ksS2c c0 0 2 (fun _ => 0)
              (fun _ => 0) cStep (fun _ => 0) 0 0 0 := by
  let hab : ∀ {p : Prop}, 1 ≤ 0 → p := fun h => absurd h (by decide)
  exact ⟨ckksMetaBootstrap_zero P keys hdiv 0 diags0 c0 _ _ _ ct_in,
    ckksMetaBootstrap_phase_and_error_le P s_key keys hdiv diags0 c0 2 (fun _ => 0) (fun _ => 0)
      diagsStep cStep 0 (fun _ => 0) hab hab hab hab hab hab hab ct_in v_in hab hab hab hab hab
      hab hab hab hab⟩

end Cslib.Crypto.RLWE.CKKS
