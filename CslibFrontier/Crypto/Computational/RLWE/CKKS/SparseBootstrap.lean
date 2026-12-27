/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrap
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse-Secret Encapsulation for CKKS Bootstrapping

Implements sparse-secret encapsulation (`dense → sparse → modRaise → dense`) for CKKS
bootstrapping over `Negacyclic (ZMod _) (2 ^ m)` (`1 ≤ m`; `m = 0` yields `0` complex slots),
motivated by [BossuatMouchetTroncosoPastorizaHubaux2021] on top of the four-stage pipeline in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean` (background:
[CheonHanKimKimSong2018]):

1. **Tight `ℓ₁` quotient bound** (`modRaise_phase_and_quot_l1_bound`): refines
   `ModRaise.modRaise_phase_and_quot_l1_le` under `∑ l, |s.coeffs l| ≤ h_sp` and `2 * B_v < q₀` to
   `|I.coeffs i| ≤ (h_sp + 1) / 2`, improving `(d * B_s + 1) / 2` whenever
   `h_sp + 1 + h_sp % 2 ≤ d * B_s`.
2. **Sparse-secret encapsulation** (`SparseEncapKeys`, `ValidSparseEncapKeys`, `sparseEncapNoise`,
   `sparseEncapsulate`, `sparseEncapsulate_phase_and_quot_le`): switches `ct_in` from `s_dense` to
   `s_sparse` at `q₀`, raises to `Q` via `modRaise`, and switches back to `s_dense` at `Q` (calling
   `materializeCiphertext` after each step). Only `2 * (B_v + B_d2s) < q₀` is required because the
   `s_sparse → s_dense` error `e_s2d` is added after `modRaise`.
3. **End-to-end sparse bootstrapping and level saving** (`ckksSparseBootstrap`,
   `ckksSparseBootstrapErr`, `ckksSparseBootstrap_phase_and_error_le`,
   `decrypt_ckksSparseBootstrap_error_le`, `sparseBootstrap_level_saving`): feeds
   `sparseEncapsulate` into `ckksBootstrapFromRaised` and proves that shrinking the range bound so
   that `2 ^ k * B_range_sp + (2 ^ k - 1) * q₀ / 4 ≤ B_range_dense` (`k ≤ r`) yields a
   same-degree affine-shifted Chebyshev approximation achieving the same `ε_approx` with `r - k`
   double-angle steps (top level `L_top_sp = ℓ_out + (r - k) + b + s + 1 = L_top_dense - k`).
   Because `ckksEvalMod` carries an internal `-π / 2` phase shift, reducing `r` to `r - k`
   requires the affine shift `y ↦ α * y + β` rather than reusing the unshifted polynomial `c`.

## Scope

* Deterministic worst-case coefficient, canonical-embedding, and decryption error bounds for
  sparse-secret encapsulation and refreshed bootstrapping.
* `sparseEncapNoise` and `sparseEncapsulate` are computable; `ckksSparseBootstrap`,
  `ckksSparseBootstrapErr`, and `sparseBootstrap_level_saving` inherit `noncomputable` real-valued
  transforms from `Bootstrap.lean`.
* Caller-supplied `s_dense`, `s_sparse`, `SparseEncapKeys`, `BootstrapKeys`, and `BootstrapDiags`
  are taken as inputs; key generation, circular/computational security, sampling laws, RNS
  execution, hoisted BSGS linear transforms, and call-by-value runtime operation counts are out of
  scope.
* The non-vacuous `m = 2` sparse-secret bootstrap witness lives in
  `CslibFrontierTests.Crypto.CKKSBootstrapping`; the `m = 0` degenerate boundary witness is inline.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.SparseEncapKeys`: key-switching bundle `(d2s, s2d)` for encapsulation
  from `q₀` to `Q`.
* `Cslib.Crypto.RLWE.CKKS.ValidSparseEncapKeys`: `ℓ₁` sparsity bound `h_sp` and gadget
  key-switching validity predicate for `SparseEncapKeys`.
* `Cslib.Crypto.RLWE.CKKS.sparseEncapNoise`: worst-case coefficient `ℓ_∞` noise bound for a single
  encapsulation key-switching step.
* `Cslib.Crypto.RLWE.CKKS.sparseEncapsulate`: materialized `dense → sparse → modRaise → dense`
  encapsulation operator.
* `Cslib.Crypto.RLWE.CKKS.ckksSparseBootstrap`: end-to-end sparse-secret-encapsulated CKKS
  bootstrapping pipeline from `q₀` to `P.q ℓ_out`.
* `Cslib.Crypto.RLWE.CKKS.ckksSparseBootstrapErr`: exposed total worst-case canonical-embedding
  error bound for `ckksSparseBootstrap`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.modRaise_phase_and_quot_l1_bound`: `ℓ₁`-secret wrap-around bound
  `|I.coeffs i| ≤ (h_sp + 1) / 2` under `2 * B_v < q₀`.
* `Cslib.Crypto.RLWE.CKKS.sparseEncapsulate_phase_and_quot_le`: raised phase
  `castPoly ((v_in + e_encap) + q₀ • I)` with `|e_encap.coeffs i| ≤ B_d2s + B_s2d` and
  `|I.coeffs i| ≤ (h_sp + 1) / 2` under `2 * (B_v + B_d2s) < q₀`.
* `Cslib.Crypto.RLWE.CKKS.ckksSparseBootstrap_phase_and_error_le`: exact integer phase and
  slotwise canonical-embedding error bound (`ckksSparseBootstrapErr`) for `ckksSparseBootstrap`.
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksSparseBootstrap_error_le`: end-to-end decryption error
  bound under the level-`ℓ_out` no-wrap guard.
* `Cslib.Crypto.RLWE.CKKS.sparseBootstrap_level_saving`: transfers a dense `r`-step Chebyshev
  approximation `c` to a same-degree affine-shifted `c_sp` running at `r - k` double-angle steps,
  saving `k` multiplicative levels.

## References

Background references only.

* [J.-P. Bossuat, C. Mouchet, J. Troncoso-Pastoriza, and J.-P. Hubaux, *Efficient Bootstrapping
  for Approximate Homomorphic Encryption with Non-sparse
  Keys*][BossuatMouchetTroncosoPastorizaHubaux2021], EUROCRYPT 2021, LNCS 12696, pp. 587–617,
  Springer, 2021.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev Polynomial.Chebyshev

/-! ### 1. Tight `ℓ₁` Modulus-Raising Quotient Bound -/

/-- **`ℓ₁` modulus-raising quotient bound**: if `∑ l, |s.coeffs l| ≤ h_sp`,
`∀ i, |v.coeffs i| ≤ B_v`, and `2 * B_v < q₀`, then `modRaise q₀ Q ct` has phase
`castPoly (v + q₀ • I)` with `|I.coeffs i| ≤ (h_sp + 1) / 2`. -/
theorem modRaise_phase_and_quot_l1_bound {d q₀ Q h_sp B_v : ℕ} (hBv : 2 * B_v < q₀)
    (s v : Negacyclic ℤ d) (ct : Ciphertext d q₀)
    (hs : ∑ l : Fin d, |s.coeffs l| ≤ h_sp) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hph : ct.phase (castPoly s) = castPoly v) :
    ∃ I : Negacyclic ℤ d,
      (modRaise q₀ Q ct).phase (castPoly s) = castPoly (v + (q₀ : ℤ) • I) ∧
      ∀ i : Fin d, |I.coeffs i| ≤ (((h_sp + 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨I, hphase, hbd⟩ := modRaise_phase_and_quot_l1_le s v ct hph
  refine ⟨I, hphase, fun i => ?_⟩
  have h1 := hbd i
  have h2 := hv i
  have hmul : ((q₀ / 2 : ℕ) : ℤ) * (∑ l : Fin d, |s.coeffs l|) ≤
      ((q₀ / 2 : ℕ) : ℤ) * (h_sp : ℤ) :=
    mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg (q₀ / 2))
  have htwo : (q₀ : ℤ) * (2 * |I.coeffs i|) < (q₀ : ℤ) * ((h_sp : ℤ) + 2) := by
    have : 2 * ((q₀ / 2 : ℕ) : ℤ) ≤ (q₀ : ℤ) := by omega
    have : 2 * (B_v : ℤ) + 1 ≤ (q₀ : ℤ) := by omega
    nlinarith
  have hle : 2 * |I.coeffs i| ≤ (h_sp : ℤ) + 1 := by nlinarith
  omega

/-! ### 2. Sparse-Secret Encapsulation (`dense → sparse → modRaise → dense`) -/

/-- Key-switching keys for sparse-secret encapsulation across modulus raising from `q₀` to `Q`:
`d2s` switches `s_dense → s_sparse` at `q₀`, and `s2d` switches `s_sparse → s_dense` at `Q`. -/
@[ext]
structure SparseEncapKeys (m q₀ Q : ℕ) (ksD2s ksS2d : KeySwitchSpec) where
  /-- Key-switching key from `s_dense` to `s_sparse` at input modulus `q₀`. -/
  d2s : KeySwitchKey (2 ^ m) q₀ ksD2s.ℓ
  /-- Key-switching key from `s_sparse` to `s_dense` at raised modulus `Q`. -/
  s2d : KeySwitchKey (2 ^ m) Q ksS2d.ℓ

/-- Validity predicate for `SparseEncapKeys`: bounds `∑ l, |s_sparse.coeffs l| ≤ h_sp` and asserts
valid gadget key-switching keys `s_dense → s_sparse` at `q₀` and `s_sparse → s_dense` at `Q`. -/
@[expose] def ValidSparseEncapKeys {m q₀ Q : ℕ} (h_sp : ℕ) {ksD2s ksS2d : KeySwitchSpec}
    (s_dense s_sparse : Negacyclic ℤ (2 ^ m))
    (ek : SparseEncapKeys m q₀ Q ksD2s ksS2d) : Prop :=
  (∑ l : Fin (2 ^ m), |s_sparse.coeffs l| ≤ h_sp) ∧
  q₀ ≤ 2 ^ (ksD2s.ℓ * ksD2s.b) ∧
  (∃ e_d2s : Fin ksD2s.ℓ → Negacyclic ℤ (2 ^ m),
    IsKSK ksD2s.b (castPoly (q := q₀) s_sparse) (castPoly (q := q₀) s_dense) ek.d2s e_d2s ∧
    ∀ j i, |(e_d2s j).coeffs i| ≤ ksD2s.noiseBound) ∧
  Q ≤ 2 ^ (ksS2d.ℓ * ksS2d.b) ∧
  (∃ e_s2d : Fin ksS2d.ℓ → Negacyclic ℤ (2 ^ m),
    IsKSK ksS2d.b (castPoly (q := Q) s_dense) (castPoly (q := Q) s_sparse) ek.s2d e_s2d ∧
    ∀ j i, |(e_s2d j).coeffs i| ≤ ksS2d.noiseBound)

/-- Worst-case coefficient `ℓ_∞` noise bound for a single encapsulation key-switching step
(`s_dense → s_sparse` at `q₀` or `s_sparse → s_dense` at `Q`). -/
@[expose] def sparseEncapNoise (m : ℕ) (ks : KeySwitchSpec) : ℕ :=
  ks.ℓ * 2 ^ m * (2 ^ ks.b - 1) * ks.noiseBound

/-- Materialized sparse-secret encapsulation (`dense → sparse → modRaise → dense`), lifting
`ct_in` from `q₀` to `Q` while exposing only the sparse secret `s_sparse` to `modRaise`. -/
@[expose] def sparseEncapsulate {m q₀ Q : ℕ} {ksD2s ksS2d : KeySwitchSpec}
    (ek : SparseEncapKeys m q₀ Q ksD2s ksS2d) (ct_in : Ciphertext (2 ^ m) q₀) :
    Ciphertext (2 ^ m) Q :=
  let ct_sp := materializeCiphertext (keySwitch ksD2s.b ksD2s.ℓ ek.d2s ct_in)
  let ct_mr := materializeCiphertext (modRaise q₀ Q ct_sp)
  materializeCiphertext (keySwitch ksS2d.b ksS2d.ℓ ek.s2d ct_mr)

/-- **Sparse-secret encapsulation phase and quotient bound**: yields phase
`castPoly ((v_in + e_encap) + q₀ • I)` with `|e_encap.coeffs i| ≤ B_d2s + B_s2d` and
`|I.coeffs i| ≤ (h_sp + 1) / 2`, requiring only `2 * (B_v + B_d2s) < q₀` because the `s2d` error
is added after `modRaise`. -/
theorem sparseEncapsulate_phase_and_quot_le {m q₀ Q h_sp B_v : ℕ} [NeZero Q]
    {ksD2s ksS2d : KeySwitchSpec}
    (hBv : 2 * (B_v + sparseEncapNoise m ksD2s) < q₀)
    (s_dense s_sparse : Negacyclic ℤ (2 ^ m))
    (ek : SparseEncapKeys m q₀ Q ksD2s ksS2d)
    (hek : ValidSparseEncapKeys h_sp s_dense s_sparse ek)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_dense) = castPoly (q := q₀) v_in) :
    ∃ e_encap I : Negacyclic ℤ (2 ^ m),
      (sparseEncapsulate ek ct_in).phase (castPoly (q := Q) s_dense) =
        castPoly (q := Q) ((v_in + e_encap) + (q₀ : ℤ) • I) ∧
      (∀ i : Fin (2 ^ m),
        |e_encap.coeffs i| ≤ sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d) ∧
      (∀ i : Fin (2 ^ m), |I.coeffs i| ≤ (((h_sp + 1) / 2 : ℕ) : ℤ)) := by
  have : NeZero q₀ := ⟨by omega⟩
  obtain ⟨hs_sp, hq₀_g, ⟨e₁, hk₁, he₁⟩, hQ_g, ⟨e₂, hk₂, he₂⟩⟩ := hek
  obtain ⟨hph₁, hbd₁⟩ := phase_keySwitch_noise_le ksD2s.b ksD2s.ℓ ksD2s.noiseBound hq₀_g
    (castPoly s_sparse) (castPoly s_dense) ek.d2s e₁ hk₁ he₁ ct_in
  let e_ks₁ := polyDecomp ksD2s.b ksD2s.ℓ ct_in.mask ⬝ᵥ e₁
  let ct_sp := materializeCiphertext (keySwitch ksD2s.b ksD2s.ℓ ek.d2s ct_in)
  have hph_sp : ct_sp.phase (castPoly (q := q₀) s_sparse) = castPoly (q := q₀) (v_in - e_ks₁) := by
    rw [show ct_sp = keySwitch ksD2s.b ksD2s.ℓ ek.d2s ct_in from materializeCiphertext_eq _,
      hph₁, hph_in, map_sub]
  have hv_sp : ∀ i : Fin (2 ^ m),
      |(v_in - e_ks₁).coeffs i| ≤ B_v + sparseEncapNoise m ksD2s := fun i => by
    have h1 := hv_in i
    have h2 : |e_ks₁.coeffs i| ≤ sparseEncapNoise m ksD2s := hbd₁ i
    have ht := abs_sub (v_in.coeffs i) (e_ks₁.coeffs i)
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply]
    omega
  obtain ⟨I, hph_mr, hI⟩ := modRaise_phase_and_quot_l1_bound (Q := Q) hBv s_sparse (v_in - e_ks₁)
    ct_sp hs_sp hv_sp hph_sp
  let ct_mr := materializeCiphertext (modRaise q₀ Q ct_sp)
  obtain ⟨hph₂, hbd₂⟩ := phase_keySwitch_noise_le ksS2d.b ksS2d.ℓ ksS2d.noiseBound hQ_g
    (castPoly s_dense) (castPoly s_sparse) ek.s2d e₂ hk₂ he₂ ct_mr
  let e_ks₂ := polyDecomp ksS2d.b ksS2d.ℓ ct_mr.mask ⬝ᵥ e₂
  refine ⟨-e_ks₁ - e_ks₂, I, ?_, fun i => ?_, hI⟩
  · have hmr_ph : ct_mr.phase (castPoly (q := Q) s_sparse) =
        castPoly (q := Q) ((v_in - e_ks₁) + (q₀ : ℤ) • I) := by
      rw [show ct_mr = modRaise q₀ Q ct_sp from materializeCiphertext_eq _]
      exact hph_mr
    change (materializeCiphertext (keySwitch ksS2d.b ksS2d.ℓ ek.s2d ct_mr)).phase
        (castPoly s_dense) = _
    rw [materializeCiphertext_eq, hph₂, hmr_ph, ← map_sub]
    congr 1
    abel
  · have h1 : |e_ks₁.coeffs i| ≤ sparseEncapNoise m ksD2s := hbd₁ i
    have h2 : |e_ks₂.coeffs i| ≤ sparseEncapNoise m ksS2d := hbd₂ i
    have ht := abs_sub (-e_ks₁.coeffs i) (e_ks₂.coeffs i)
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_neg, Pi.sub_apply, Pi.neg_apply,
      abs_neg] at ht ⊢
    omega

/-! ### 3. End-to-End Sparse Bootstrapping and Level-Saving Advantage -/

/-- End-to-end sparse-secret-encapsulated CKKS bootstrapping: applies `sparseEncapsulate` from
`q₀` to `P.q (ℓ_out + r + b + s + 1)` and feeds the result into `ckksBootstrapFromRaised`
(`m = 0` is a degenerate `0`-slot ring). -/
noncomputable def ckksSparseBootstrap {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (ek : SparseEncapKeys m q₀ (P.q (ℓ_out + r + b + s + 1)) ksD2s ksS2d)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) : Ciphertext (2 ^ m) (P.q ℓ_out) :=
  ckksBootstrapFromRaised P keys diags c (sparseEncapsulate ek ct_in)

/-- Total worst-case canonical-embedding error bound for `ckksSparseBootstrap` relative to
`Δ_out * embedInt hd v_in` at level `ℓ_out` (meaningful for `1 ≤ m`). -/
@[expose] noncomputable def ckksSparseBootstrapErr {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ B_v : ℕ) (ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec)
    (c : Fin (2 ^ (b + s)) → ℝ) (B_range Δ_out ε_c2s ε_s2c ε_approx : ℝ) : ℝ :=
  let B_enc : ℕ := sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d
  ckksBootstrapErr P b s r ℓ_out q₀ (B_v + B_enc) ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
    ε_approx + Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_enc : ℝ))

/-- End-to-end phase and canonical-embedding error bound for `ckksSparseBootstrap`, using only the
`ℓ₁` sparse quotient bound `(h_sp + 1) / 2` in `hK` and `2 * (B_v + B_d2s) < q₀` in `hBv`. -/
theorem ckksSparseBootstrap_phase_and_error_le {m b s r ℓ_out q₀ B_v h_sp : ℕ}
    {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (hBv : 2 * (B_v + sparseEncapNoise m ksD2s) < q₀)
    (P : LeveledParams m) (s_dense s_sparse : Negacyclic ℤ (2 ^ m))
    (ek : SparseEncapKeys m q₀ (P.q (ℓ_out + r + b + s + 1)) ksD2s ksS2d)
    (hek : ValidSparseEncapKeys h_sp s_dense s_sparse ek)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_dense keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx : ℝ} (hBr : 0 < B_range) (hΔ_out : 0 ≤ Δ_out)
    (hK : ((B_v + (sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d) : ℕ) : ℝ) +
      (q₀ : ℝ) * (((h_sp + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_dense) = castPoly (q := q₀) v_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksSparseBootstrap P ek keys diags c ct_in).phase (castPoly (q := P.q ℓ_out) s_dense) =
        castPoly (q := P.q ℓ_out) v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j‖ ≤
          ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
            ε_c2s ε_s2c ε_approx := by
  let hd := pow_ne_zero m two_ne_zero
  have hq₀ : 0 < q₀ := by omega
  have : NeZero (P.q (ℓ_out + r + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
  obtain ⟨e_enc, I, hph_enc, he_enc, hI⟩ := sparseEncapsulate_phase_and_quot_le hBv s_dense
    s_sparse ek hek ct_in v_in hv_in hph_in
  let B_enc : ℕ := sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d
  have hv_eff : ∀ i : Fin (2 ^ m), |(v_in + e_enc).coeffs i| ≤ B_v + B_enc := fun i => by
    have h1 := hv_in i
    have h2 : |e_enc.coeffs i| ≤ B_enc := he_enc i
    have ht := abs_add_le (v_in.coeffs i) (e_enc.coeffs i)
    simp only [Negacyclic.coeffs_add, Pi.add_apply]
    omega
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksBootstrapFromRaised_phase_and_error_le hq₀ P s_dense
    keys hkeys diags c hBr hΔ_out hK hdiags happrox (sparseEncapsulate ek ct_in) (v_in + e_enc) I
    hv_eff hI hph_enc
  refine ⟨v_out, hph_out, fun j => ?_⟩
  have he_emb : ‖(Δ_out : ℂ) * embedInt hd e_enc j‖ ≤
      Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_enc : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ_out]
    refine mul_le_mul_of_nonneg_left (norm_embedInt_le hd e_enc (fun i => ?_) j) hΔ_out
    simpa only [B_enc, Int.cast_abs, Int.cast_natCast, Int.cast_add, Nat.cast_add] using
      (Int.cast_le (R := ℝ)).mpr (he_enc i)
  have hsp : embedInt hd v_out j - (Δ_out : ℂ) * embedInt hd v_in j =
      (embedInt hd v_out j - (Δ_out : ℂ) * embedInt hd (v_in + e_enc) j) +
        (Δ_out : ℂ) * embedInt hd e_enc j := by
    simp only [map_add, Pi.add_apply]
    ring
  rw [hsp]
  have htri := norm_add_le (embedInt hd v_out j - (Δ_out : ℂ) * embedInt hd (v_in + e_enc) j)
    ((Δ_out : ℂ) * embedInt hd e_enc j)
  have h1 := hE_out j
  simp only [ckksSparseBootstrapErr]
  linarith

/-- End-to-end decryption error bound for `ckksSparseBootstrap`: if `v_in` encodes `z` at scale
`Δ_msg` within `E_msg` and `Δ_out * (2 ^ m * B_v) + ckksSparseBootstrapErr < P.q ℓ_out / 2`, then
decrypting at scale `Δ_out * Δ_msg` recovers `z j` within
`E_msg / Δ_msg + ckksSparseBootstrapErr / (Δ_out * Δ_msg)` (existence of `j` implies `1 ≤ m`). -/
theorem decrypt_ckksSparseBootstrap_error_le {m b s r ℓ_out q₀ B_v h_sp : ℕ}
    {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (hBv : 2 * (B_v + sparseEncapNoise m ksD2s) < q₀)
    (P : LeveledParams m) (s_dense s_sparse : Negacyclic ℤ (2 ^ m))
    (ek : SparseEncapKeys m q₀ (P.q (ℓ_out + r + b + s + 1)) ksD2s ksS2d)
    (hek : ValidSparseEncapKeys h_sp s_dense s_sparse ek)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_dense keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : ((B_v + (sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d) : ℕ) : ℝ) +
      (q₀ : ℝ) * (((h_sp + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_dense) = castPoly (q := q₀) v_in)
    (hz : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)
    (hnowrap : Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx < (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (castPoly (q := P.q ℓ_out) s_dense)
        (ckksSparseBootstrap P ek keys diags c ct_in) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksSparseBootstrapErr P b s r ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c B_range Δ_out
          ε_c2s ε_s2c ε_approx / (Δ_out * Δ_msg) := by
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksSparseBootstrap_phase_and_error_le hBv P s_dense s_sparse
    ek hek keys hkeys diags c hBr hΔ_out.le hK hdiags happrox ct_in v_in hv_in hph_in
  exact decrypt_approx_of_refreshed_error_le hΔ_out hΔ_msg s_dense _ v_in v_out z hph_out hv_in hz
    hE_out hnowrap j

private theorem exists_chebSum_of_coeff_eq_zero :
    ∀ (N : ℕ) (p : Polynomial ℝ), (∀ n ≥ N, p.coeff n = 0) →
      ∃ c : Fin N → ℝ, ∑ i : Fin N, c i • T ℝ (i.val : ℤ) = p
  | 0, p, hp => ⟨Fin.elim0, by ext n; simp [hp n (Nat.zero_le n)]⟩
  | N + 1, p, hp => by
      have hdeg : (T ℝ (N : ℤ)).natDegree = N := by rw [natDegree_T, Int.natAbs_natCast]
      have hlc : (T ℝ (N : ℤ)).coeff N ≠ 0 := by
        rw [congrArg (T ℝ (N : ℤ)).coeff hdeg.symm]
        refine Polynomial.leadingCoeff_ne_zero.mpr fun h0 => ?_
        cases N with
        | zero => simp at h0
        | succ m =>
          rw [h0, Polynomial.natDegree_zero] at hdeg
          exact Nat.succ_ne_zero m hdeg.symm
      let a := p.coeff N / (T ℝ (N : ℤ)).coeff N
      let q := p - a • T ℝ (N : ℤ)
      have hq : ∀ n ≥ N, q.coeff n = 0 := fun n hn => by
        simp only [q, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hn with rfl | hlt
        · simp [a, div_mul_cancel₀ _ hlc]
        · rw [hp n hlt, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), mul_zero,
            sub_zero]
      obtain ⟨c', hc'⟩ := exists_chebSum_of_coeff_eq_zero N q hq
      refine ⟨Fin.snoc c' a, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, hc', q]
      abel

/-- **Level-saving advantage of sparse-secret bootstrapping**: given any dense `r`-step Chebyshev
approximation `c` at range `B_range_dense` achieving `ε_approx`, and any `k ≤ r` with
`2 ^ k * B_range_sp + (2 ^ k - 1) * q₀ / 4 ≤ B_range_dense`, there exists a same-degree
affine-shifted Chebyshev vector `c_sp : Fin (2 ^ (b + s)) → ℝ` achieving the same `ε_approx` at
range `B_range_sp` with `r - k` double-angle steps (consuming `k` fewer levels, top level
`ℓ_out + (r - k) + b + s + 1 = (ℓ_out + r + b + s + 1) - k`). -/
theorem sparseBootstrap_level_saving {m b s r k ℓ_out q₀ B_v h_sp : ℕ} (hk : k ≤ r)
    {ksD2s ksS2d ksC2s ksS2c : KeySwitchSpec}
    (hBv : 2 * (B_v + sparseEncapNoise m ksD2s) < q₀)
    (P : LeveledParams m) (s_dense s_sparse : Negacyclic ℤ (2 ^ m))
    (ek : SparseEncapKeys m q₀ (P.q (ℓ_out + (r - k) + b + s + 1)) ksD2s ksS2d)
    (hek : ValidSparseEncapKeys h_sp s_dense s_sparse ek)
    (keys : BootstrapKeys P (ℓ_out + (r - k) + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_dense keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range_dense B_range_sp Δ_out ε_c2s ε_s2c ε_approx : ℝ} (hBsp : 0 < B_range_sp)
    (hsave : (2 : ℝ) ^ k * B_range_sp + ((2 : ℝ) ^ k - 1) * (q₀ : ℝ) / 4 ≤ B_range_dense)
    (hΔ_out : 0 ≤ Δ_out)
    (hK : ((B_v + (sparseEncapNoise m ksD2s + sparseEncapNoise m ksS2d) : ℕ) : ℝ) +
      (q₀ : ℝ) * (((h_sp + 1) / 2 : ℕ) : ℝ) ≤ B_range_sp)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + (r - k) + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range_sp))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y -
        Real.cos ((2 * Real.pi * (B_range_dense * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_dense) = castPoly (q := q₀) v_in) :
    let α := (2 : ℝ) ^ k * B_range_sp / B_range_dense
    let β := -((2 : ℝ) ^ k - 1) * (q₀ : ℝ) / (4 * B_range_dense)
    ∃ (c_sp : Fin (2 ^ (b + s)) → ℝ) (v_out : Negacyclic ℤ (2 ^ m)),
      (∀ y : ℝ, chebSum c_sp y = chebSum c (α * y + β)) ∧
      (∀ y : ℝ, |y| ≤ 1 →
        |chebSum c_sp y -
          Real.cos ((2 * Real.pi * (B_range_sp * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ (r - k))| ≤
          ε_approx) ∧
      (ckksSparseBootstrap (r := r - k) P ek keys diags c_sp ct_in).phase
          (castPoly (q := P.q ℓ_out) s_dense) = castPoly (q := P.q ℓ_out) v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j‖ ≤
          ckksSparseBootstrapErr P b s (r - k) ℓ_out q₀ B_v ksD2s ksS2d ksC2s ksS2c c_sp
            B_range_sp Δ_out ε_c2s ε_s2c ε_approx := by
  intro α β
  have h1k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hBdense : 0 < B_range_dense := by nlinarith [Nat.cast_nonneg (α := ℝ) q₀]
  have hqR : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let p_src : Polynomial ℝ := ∑ i : Fin (2 ^ (b + s)), c i • T ℝ (i.val : ℤ)
  let p_comp : Polynomial ℝ := p_src.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)
  have hdeg_comp : ∀ n ≥ 2 ^ (b + s), p_comp.coeff n = 0 := fun n hn => by
    refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Polynomial.natDegree_comp_le ?_)
    have hlin : (Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree ≤ 1 := by
      compute_degree!
    have hsrc : p_src.natDegree < 2 ^ (b + s) := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (Nat.two_pow_pos _)).mpr fun i _ => ?_
      exact (Polynomial.natDegree_smul_le _ _).trans_lt
        (by rw [natDegree_T, Int.natAbs_natCast]; exact i.isLt)
    nlinarith
  obtain ⟨c_sp, hc_sp⟩ := exists_chebSum_of_coeff_eq_zero (2 ^ (b + s)) p_comp hdeg_comp
  have hshift : ∀ y : ℝ, chebSum c_sp y = chebSum c (α * y + β) := fun y => by
    have h1 : chebSum c_sp y = Polynomial.eval (α * y + β) p_src := by
      simpa only [chebSum, p_comp, Polynomial.coe_evalRingHom, map_sum, Polynomial.eval_smul,
        smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] using congrArg (Polynomial.evalRingHom y) hc_sp
    have h2 : Polynomial.eval (α * y + β) p_src = chebSum c (α * y + β) := by
      change (Polynomial.evalRingHom (α * y + β)) p_src = _
      simp only [p_src, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul,
        chebSum]
    exact h1.trans h2
  have happrox_sp : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c_sp y -
        Real.cos ((2 * Real.pi * (B_range_sp * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ (r - k))| ≤
        ε_approx := fun y hy => by
    have harg : |α * y + β| ≤ 1 := by
      have hα : 0 ≤ α := by positivity
      have hβ : β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) q₀])
        (by positivity)
      have hle : α + (-β) ≤ 1 := by
        rw [show α + (-β) = ((2 : ℝ) ^ k * B_range_sp + ((2 : ℝ) ^ k - 1) * (q₀ : ℝ) / 4) /
          B_range_dense by simp only [α, β]; field_simp [hBdense.ne'], div_le_one hBdense]
        exact hsave
      calc |α * y + β| ≤ |α * y| + |β| := abs_add_le _ _
        _ = α * |y| + (-β) := by rw [abs_mul, abs_of_nonneg hα, abs_of_nonpos hβ]
        _ ≤ α * 1 + (-β) := by nlinarith [abs_nonneg y]
        _ ≤ 1 := by linarith
    have hang : (2 * Real.pi * (B_range_dense * (α * y + β)) / (q₀ : ℝ) - Real.pi / 2) /
          (2 : ℝ) ^ r =
        (2 * Real.pi * (B_range_sp * y) / (q₀ : ℝ) - Real.pi / 2) / (2 : ℝ) ^ (r - k) := by
      have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - k) * (2 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hpow]
      simp only [α, β]
      field_simp [hBdense.ne', hqR]
      ring
    rw [hshift y, ← hang]
    exact happrox (α * y + β) harg
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksSparseBootstrap_phase_and_error_le hBv P s_dense s_sparse
    ek hek keys hkeys diags c_sp hBsp hΔ_out hK hdiags happrox_sp ct_in v_in hv_in hph_in
  exact ⟨c_sp, v_out, hshift, happrox_sp, hph_out, hE_out⟩

/-! ### 4. Boundary Witness -/

-- Closed zero-binder degenerate boundary (`m = 0`, `h_sp = 0`, zero noise, `q₀ = Q = 1`).
private example :
    let ks0 : KeySwitchSpec := ⟨1, 1, 0⟩
    let ek0 : SparseEncapKeys 0 1 1 ks0 ks0 := ⟨⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    ∃ e_encap I : Negacyclic ℤ (2 ^ 0),
      (sparseEncapsulate ek0 ⟨0, 0⟩).phase (castPoly (q := 1) 0) =
        castPoly (q := 1) ((0 + e_encap) + (1 : ℤ) • I) ∧
      (∀ i : Fin (2 ^ 0), |e_encap.coeffs i| ≤ 0) ∧
      (∀ i : Fin (2 ^ 0), |I.coeffs i| ≤ 0) :=
  sparseEncapsulate_phase_and_quot_le (m := 0) (q₀ := 1) (Q := 1) (h_sp := 0) (B_v := 0)
    (ksD2s := ⟨1, 1, 0⟩) (ksS2d := ⟨1, 1, 0⟩) (by decide) 0 0 _
    ⟨by decide, by decide, ⟨fun _ => 0, fun _ => by simp [Ciphertext.phase], fun _ _ => by simp⟩,
      by decide, ⟨fun _ => 0, fun _ => by simp [Ciphertext.phase], fun _ _ => by simp⟩⟩
    ⟨0, 0⟩ 0 (fun _ => by simp) (by simp [Ciphertext.phase])

end Cslib.Crypto.RLWE.CKKS
