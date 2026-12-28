/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TFHE Multi-LUT Programmable Bootstrapping (`PBSmanyLUT`)

Deterministic multi-LUT programmable bootstrapping (`PBSmanyLUT`) over `Negacyclic (ZMod q) d` for
arbitrary moduli `q` (including even and power-of-two moduli; no `Odd q` requirement), evaluating
`κ` distinct negacyclic lookup tables `fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q` from a single
`TFHE.blindRotate` call (background: [ChillottiGamaGeorgievaIzabachene2016],
[ChillottiLigierOrfilaTap2021], [GentrySahaiWaters2013]):

1. **Interleaved multi-LUT test polynomial** (`manyLUTTestPoly`,
   `coeffs_manyLUTTestPoly_of_ge`,
   `coeffs_negacyclicMonomial_mul_manyLUTTestPoly`): stores `fs (j % κ) (j / κ)` at coefficient
   `j` for `j < κ * (d / κ)` and zero-pads trailing indices `j ≥ κ * (d / κ)` (materialized via
   `RLWE.materializePoly`), so rotating by `X^{-(κ * v)}` when `κ ∣ d` places `fs r v` at
   coefficient `r` simultaneously for all `r : Fin κ`.
2. **Single-blind-rotation multi-LUT PBS** (`pbsManyLUT`, `pbsManyLUT_of_not_dvd`,
   `pbsManyLUT_phase`,
   `pbsManyLUT_correct`, `pbsManyLUT_decode_correct`, `pbsManyLUT_one_eq_tfhePBS`,
   `pbsManyLUT_linComb_correct`): modulus-switches once to `2 * (d / κ)`, lifts exponents by `κ`
   to `ZMod (2 * d)`, executes `1` `blindRotate` (materialized via `RLWE.materializeCiphertext`),
   and runs `κ` direct-index extractions via `Cslib.rotMatrix` and `κ` `lweKeySwitch` calls (each
   materialized via `TFHE.materializeLWECt` inside a `Vector`). Every output achieves the exact
   single-PBS worst-case noise bound `TFHE.pbsNoiseBound` with zero additional noise from `κ`.

## Scope

* **Purely computable and materialized:** both public definitions (`manyLUTTestPoly`, `pbsManyLUT`)
  are computable (`0` `noncomputable` definitions). `manyLUTTestPoly`, the blind-rotation
  accumulator `acc`, and every entry of the returned `Vector (LWECiphertext n q) κ` are
  materialized via `materializePoly`, `materializeCiphertext`, and `materializeLWECt`.
  Coefficient extraction uses `Cslib.rotMatrix` row indexing directly without duplicating a
  separate sample-extraction API. `pbsManyLUT` performs `1` `blindRotate`, `κ` row extractions,
  and `κ` `lweKeySwitch` calls; no asymptotic runtime claim is proved.
* **Differences from [ChillottiLigierOrfilaTap2021]:** that paper introduces `PBSmanyLUT` for
  a power-of-two number of lookup tables using a redundancy-encoded test polynomial. Here `κ` is
  this file's parameter for the LUT count and allows any divisor `κ ∣ d`, and the theorems take
  explicit caller-supplied flatness over the wrapped mod-`2 * (d / κ)` input window rather than
  constructing a redundancy-encoded test polynomial.
* **Contrast with `CslibFrontier/Crypto/Computational/RLWE/TFHE/MultiValue.lean`:** `mvPBS` keeps
  the full domain `ZMod (2 * d)` for arbitrary integer LUTs via a factor polynomial, requiring
  `Odd q` and multiplying the blind-rotation noise by `polyL1Norm (mvFactorPoly g)`. By contrast,
  `pbsManyLUT` trades domain resolution (`2 * (d / κ)` instead of `2 * d`) for arbitrary moduli
  `q` (including powers of two) and zero extra noise beyond `pbsNoiseBound`.
* **Sharp boundaries and derived instances:** `pbsManyLUT` short-circuits to an empty/zero
  `Vector` outside `0 < κ ∧ κ ≤ d ∧ κ ∣ d`, avoiding non-homomorphic exponent lifting and tail
  wraparound whenever `¬ (κ ∣ d)`. Under `[NeZero d]` and `hκ : κ ∣ d`, both `κ ≠ 0` and
  `d / κ ≠ 0` follow automatically. `pbsManyLUT_phase` states
  negacyclicity per output `r` (so callers using only a subset of slots need not constrain unused
  tables). `pbsManyLUT_phase`, `pbsManyLUT_correct`, and `pbsManyLUT_linComb_correct` guard
  `hq_g`, `hq_ks`, `hksk`, and `he_ksk` on `n ≠ 0 →` (at `n = 0`, `blindRotate` performs zero
  steps so `acc.mask = 0`, `lweKeySwitch` reads zero digits of `ksk`, and the output noise is `0`),
  and `pbsManyLUT_linComb_correct` constrains `fs r` only on nonzero-weight slots `w r ≠ 0`.
  `pbsManyLUT_decode_correct` requires `[NeZero p]`, guards `hκ : κ ∣ d` and all
  modulus/key/input/budget premises on `p ≠ 1 →` (since `ZMod 1` is subsingleton) with
  `hq_g`/`hq_ks`/`hksk`/`he_ksk` further guarded on `n ≠ 0 →`, and derives `NeZero q` from
  `hbudget`.
* Probabilistic error games, sub-Gaussian noise tails, and computational security reductions are
  out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.manyLUTTestPoly`: materialized interleaved test polynomial packing `κ`
  lookup tables on `ZMod (2 * (d / κ))` into `Negacyclic (ZMod q) d`.
* `Cslib.Crypto.RLWE.TFHE.pbsManyLUT`: single-blind-rotation multi-LUT PBS returning
  `Vector (LWECiphertext n q) κ`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.coeffs_manyLUTTestPoly_of_ge`,
  `Cslib.Crypto.RLWE.TFHE.pbsManyLUT_of_not_dvd`: zero-padding of trailing `manyLUTTestPoly`
  coefficients `j ≥ κ * (d / κ)` and zero-ciphertext short-circuiting of `pbsManyLUT` when
  `¬ (κ ∣ d)`.
* `Cslib.Crypto.RLWE.TFHE.coeffs_negacyclicMonomial_mul_manyLUTTestPoly`: rotating
  `manyLUTTestPoly κ fs` by `X^{-(κ * v)}` extracts `fs r v` at coefficient `r` (assuming
  negacyclicity for that single `r`).
* `Cslib.Crypto.RLWE.TFHE.pbsManyLUT_phase`: joint phase and `TFHE.pbsNoiseBound` guarantee for
  each output `r` whose table satisfies `IsNegacyclicLUT` (arbitrary `q > 0`, `hq_g` guarded on
  `n ≠ 0 →`).
* `Cslib.Crypto.RLWE.TFHE.pbsManyLUT_correct`: correctness under wrapped mod-`2 * (d / κ)` input
  tolerance and per-LUT flatness.
* `Cslib.Crypto.RLWE.TFHE.pbsManyLUT_decode_correct`: simultaneous `ZMod.modulusSwitch p` recovery
  for all `κ` outputs (`p ≠ 1 →`-guarded incl. `hκ`, deriving `NeZero q` from `hbudget`).
* `Cslib.Crypto.RLWE.TFHE.pbsManyLUT_one_eq_tfhePBS`: at `κ = 1`, output `0` equals `TFHE.pbs`
  for a single table `f : ZMod (2 * d) → ZMod q`.
* `Cslib.Crypto.RLWE.TFHE.pbsManyLUT_linComb_correct`: integer linear combination reusing
  `TFHE.lweLinComb` and `TFHE.phase_lweLinComb`, constraining only nonzero-weight slots `w r ≠ 0`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap, *Improved Programmable Bootstrapping with
  Larger Precision and Efficient Arithmetic Circuits for TFHE*][ChillottiLigierOrfilaTap2021],
  ASIACRYPT 2021, Part III, LNCS 13092, pp. 670–699, Springer, 2021.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators _root_.Matrix

/-! ### 1. Interleaved Multi-LUT Test Polynomial -/

private theorem phase_rotExtract {d q : ℕ} (k : Fin d) (S : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) :
    (⟨rotMatrix ct.mask.coeffs k, ct.body.coeffs k⟩ : LWECiphertext d q).phase S.coeffs =
      (ct.phase S).coeffs k := by
  simp only [LWECiphertext.phase, Ciphertext.phase, Negacyclic.coeffs_sub, Pi.sub_apply,
    Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]

/-- Materialized interleaved test polynomial packing `κ` lookup tables
`fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q` into `Negacyclic (ZMod q) d` by placing
`fs (j % κ) (j / κ)` at coefficient `j` for `j < κ * (d / κ)` and zero-padding trailing
coefficients `j ≥ κ * (d / κ)` (returning `0` when `κ = 0`). -/
@[expose] def manyLUTTestPoly {d q : ℕ} (κ : ℕ)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) : Negacyclic (ZMod q) d :=
  materializePoly (Negacyclic.ofCoeffs fun j : Fin d =>
    if h : 0 < κ ∧ j.val < κ * (d / κ) then
      fs ⟨j.val % κ, Nat.mod_lt _ h.1⟩ ((j.val / κ : ℕ) : ZMod (2 * (d / κ)))
    else 0)

/-- Trailing coefficients `j ≥ κ * (d / κ)` of `manyLUTTestPoly κ fs` are zero-padded rather than
wrapping into the negated second half `[d / κ, 2 * (d / κ))` when `¬ (κ ∣ d)`. -/
theorem coeffs_manyLUTTestPoly_of_ge {d q κ : ℕ}
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (j : Fin d) (hj : κ * (d / κ) ≤ j.val) :
    (manyLUTTestPoly κ fs).coeffs j = 0 := by
  simp only [manyLUTTestPoly, materializePoly_eq, Negacyclic.coeffs_ofCoeffs,
    Nat.not_lt.mpr hj, and_false, ↓reduceDIte]

private theorem div_pos_of_dvd {d κ : ℕ} [NeZero d] (hκ : κ ∣ d) : 0 < κ ∧ 0 < d / κ :=
  ⟨Nat.pos_of_dvd_of_pos hκ (NeZero.pos d),
   Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hκ) (Nat.pos_of_dvd_of_pos hκ (NeZero.pos d))⟩

/-- Rotating `manyLUTTestPoly κ fs` by `X^{-(κ * v.val)}` places `fs r v` at coefficient `r`
when `κ ∣ d` and `fs r` is negacyclic on `ZMod (2 * (d / κ))`. -/
theorem coeffs_negacyclicMonomial_mul_manyLUTTestPoly {d q κ : ℕ} [NeZero d] (hκ : κ ∣ d)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (r : Fin κ)
    (hfs : IsNegacyclicLUT (d / κ) q (fs r)) (v : ZMod (2 * (d / κ))) :
    (negacyclicMonomial (2 * d - κ * v.val) * manyLUTTestPoly κ fs).coeffs
        ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd (NeZero.pos d) hκ)⟩ = fs r v := by
  obtain ⟨hκ_pos, hd'_pos⟩ := div_pos_of_dvd hκ
  have hd_eq : κ * (d / κ) = d := Nat.mul_div_cancel' hκ
  let : NeZero (2 * (d / κ)) := ⟨by omega⟩
  have hv : v.val < 2 * (d / κ) := ZMod.val_lt v
  let i : Fin d := ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd (NeZero.pos d) hκ)⟩
  have hlow (t : ℕ) (ht : t < d / κ) :
      (negacyclicMonomial (2 * d - κ * t) * manyLUTTestPoly κ fs).coeffs i =
        fs r (t : ZMod (2 * (d / κ))) := by
    have hlt_d : i.val + κ * t < d := by nlinarith [r.isLt]
    have hlt_mul : i.val + κ * t < κ * (d / κ) := hd_eq.symm ▸ hlt_d
    rw [coeffs_negacyclicMonomial_two_mul_sub_mul (by nlinarith : κ * t ≤ d),
      dite_eq_left hlt_d]
    simp only [manyLUTTestPoly, materializePoly_eq, Negacyclic.coeffs_ofCoeffs, hκ_pos, hlt_mul,
      and_self, ↓reduceDIte]
    have hrmod : (⟨(i.val + κ * t) % κ, Nat.mod_lt _ hκ_pos⟩ : Fin κ) = r :=
      Fin.ext (by simp [i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt])
    have hrdiv : (i.val + κ * t) / κ = t := by
      rw [show i.val = r.val from rfl, Nat.add_mul_div_left _ _ hκ_pos,
        Nat.div_eq_of_lt r.isLt, zero_add]
    rw [hrmod, hrdiv]
  by_cases hlt : v.val < d / κ
  · simpa only [ZMod.natCast_zmod_val] using hlow v.val hlt
  · let t := v.val - d / κ
    have ht : t < d / κ := by omega
    have hneg : negacyclicMonomial (R := ZMod q) (d := d) (2 * d - κ * v.val) =
        -negacyclicMonomial (2 * d - κ * t) := by
      have hexp : 2 * d - κ * v.val + d = 2 * d - κ * t := by
        have h1 : κ * t = κ * v.val - d := by rw [Nat.mul_sub_left_distrib, hd_eq]
        have h2 : d ≤ κ * v.val := by nlinarith
        have h3 : κ * v.val ≤ 2 * d := by nlinarith
        omega
      rw [← hexp, negacyclicMonomial_add_d, neg_neg]
    rw [hneg, neg_mul, Negacyclic.coeffs_neg, Pi.neg_apply, hlow t ht]
    conv_rhs =>
      rw [show v = (t : ZMod (2 * (d / κ))) + ((d / κ : ℕ) : ZMod (2 * (d / κ))) by
        rw [← Nat.cast_add, show t + d / κ = v.val by omega, ZMod.natCast_zmod_val], hfs]

/-! ### 2. Single-Blind-Rotation Multi-LUT PBS (`pbsManyLUT`) -/

private def liftExp {d κ : ℕ} [NeZero d] (hκ : κ ∣ d) : ZMod (2 * (d / κ)) →+ ZMod (2 * d) where
  toFun x := ((κ * x.val : ℕ) : ZMod (2 * d))
  map_zero' := by simp
  map_add' x y := by
    obtain ⟨_, hd'_pos⟩ := div_pos_of_dvd hκ
    have hd_eq : κ * (d / κ) = d := Nat.mul_div_cancel' hκ
    have h2 : 2 * d = κ * (2 * (d / κ)) := by rw [← mul_assoc, mul_comm κ 2, mul_assoc, hd_eq]
    let : NeZero (2 * (d / κ)) := ⟨by omega⟩
    rw [ZMod.val_add, ← Nat.cast_add, ← mul_add]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
      (by rw [h2, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left])

private theorem val_liftExp {d κ : ℕ} [NeZero d] (hκ : κ ∣ d) (x : ZMod (2 * (d / κ))) :
    (liftExp hκ x).val = κ * x.val := by
  obtain ⟨_, hd'_pos⟩ := div_pos_of_dvd hκ
  have hd_eq : κ * (d / κ) = d := Nat.mul_div_cancel' hκ
  let : NeZero (2 * (d / κ)) := ⟨by omega⟩
  have hlt : κ * x.val < 2 * d := by nlinarith [ZMod.val_lt x]
  simpa only [liftExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.val_natCast] using
    Nat.mod_eq_of_lt hlt

private theorem liftExp_dot_binarySecret {d κ n : ℕ} [NeZero d] (hκ : κ ∣ d)
    (a : Fin n → ZMod (2 * (d / κ))) (b : ZMod (2 * (d / κ))) (s_in : Fin n → Bool) :
    liftExp hκ b - (fun i => liftExp hκ (a i)) ⬝ᵥ binarySecret (2 * d) s_in =
      liftExp hκ (b - a ⬝ᵥ binarySecret (2 * (d / κ)) s_in) := by
  rw [map_sub]
  congr 1
  simp only [dotProduct, map_sum, binarySecret]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases s_in i <;> simp

/-- **Multi-LUT TFHE programmable bootstrapping (`pbsManyLUT`)**: evaluates `κ` negacyclic lookup
tables `fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q` on one scalar LWE ciphertext using `1`
`lweModSwitch`, `1` `blindRotate` (materialized via `materializeCiphertext`), `κ` direct-index
`Cslib.rotMatrix` row extractions, and `κ` `lweKeySwitch` calls (materialized via
`materializeLWECt` inside a `Vector`). Short-circuits to `⟨0, 0⟩` entries outside
`0 < κ ∧ κ ≤ d ∧ κ ∣ d`. Works for all moduli `q` (including even and power-of-two moduli). -/
@[expose] def pbsManyLUT {d q ℓ ℓ_ks n : ℕ} (b_g b_ks κ : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (ct_in : LWECiphertext n q) :
    Vector (LWECiphertext n q) κ :=
  if h : 0 < κ ∧ κ ≤ d ∧ κ ∣ d then
    let ct_ms := lweModSwitch (2 * (d / κ)) ct_in
    let a_lift : Fin n → ZMod (2 * d) := fun i => ((κ * (ct_ms.mask i).val : ℕ) : ZMod (2 * d))
    let b_lift : ZMod (2 * d) := ((κ * ct_ms.body.val : ℕ) : ZMod (2 * d))
    let acc := materializeCiphertext (blindRotate b_g bk a_lift b_lift (manyLUTTestPoly κ fs))
    Vector.ofFn fun r : Fin κ =>
      materializeLWECt
        (lweKeySwitch b_ks ksk
          ⟨rotMatrix acc.mask.coeffs ⟨r.val, lt_of_lt_of_le r.isLt h.2.1⟩,
           acc.body.coeffs ⟨r.val, lt_of_lt_of_le r.isLt h.2.1⟩⟩)
  else
    Vector.ofFn fun _ : Fin κ => ⟨0, 0⟩

/-- When `¬ (κ ∣ d)`, `pbsManyLUT` short-circuits to a zero-ciphertext `Vector` instead of running
blind rotation under a non-homomorphic exponent lift. -/
theorem pbsManyLUT_of_not_dvd {d q ℓ ℓ_ks n : ℕ} (b_g b_ks κ : ℕ) (hndvd : ¬ (κ ∣ d))
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (ct_in : LWECiphertext n q) :
    pbsManyLUT b_g b_ks κ bk ksk fs ct_in = Vector.ofFn fun _ : Fin κ => ⟨0, 0⟩ := by
  simp only [pbsManyLUT, hndvd, and_false, ↓reduceDIte]

/-- Joint phase and worst-case noise theorem for `pbsManyLUT`: for any `q > 0` (no `Odd q`
requirement) and `κ ∣ d`, each output `r : Fin κ` whose table `fs r` is negacyclic encrypts
`fs r μ_ms` with noise bounded by the exact single-PBS bound `TFHE.pbsNoiseBound` (`hq_g`,
`hq_ks`, `hksk`, and `he_ksk` are guarded on `n ≠ 0 →`, and unused slots require no negacyclicity
hypothesis). -/
theorem pbsManyLUT_phase {d q ℓ ℓ_ks n κ : ℕ} [NeZero d] [NeZero q] (hκ : κ ∣ d)
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ j₁ j₂ i, |(e₀ j₁ j₂).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ j₁ j₂ i, |(e₁ j₁ j₂).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : n ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : n ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q)
    (ct_in : LWECiphertext n q) (μ_q : ℤ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q)) :
    ∃ (μ_ms : ℤ) (e_out : Fin κ → ℤ),
      (lweModSwitch (2 * (d / κ)) ct_in).phase (binarySecret (2 * (d / κ)) s_in) =
        (μ_ms : ZMod (2 * (d / κ))) ∧
      |(μ_ms : ℚ) - ((2 * (d / κ) : ℕ) : ℚ) / q * μ_q| ≤ (1 + (BitString.weight s_in : ℚ)) / 2 ∧
      ∀ r : Fin κ, IsNegacyclicLUT (d / κ) q (fs r) →
        ((pbsManyLUT b_g b_ks κ bk ksk fs ct_in).get r).phase (binarySecret q s_in) =
          fs r (μ_ms : ZMod (2 * (d / κ))) + (e_out r : ZMod q) ∧
        |e_out r| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨hκ_pos, _⟩ := div_pos_of_dvd hκ
  have hcond : 0 < κ ∧ κ ≤ d ∧ κ ∣ d := ⟨hκ_pos, Nat.le_of_dvd (NeZero.pos d) hκ, hκ⟩
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (NeZero.pos q) s_in ct_in μ_q hct
  set ct_ms := lweModSwitch (2 * (d / κ)) ct_in
  set a_lift : Fin n → ZMod (2 * d) := fun i => liftExp hκ (ct_ms.mask i)
  set b_lift : ZMod (2 * d) := liftExp hκ ct_ms.body
  have hlift : (b_lift - a_lift ⬝ᵥ binarySecret (2 * d) s_in).val =
      κ * (μ_ms : ZMod (2 * (d / κ))).val := by
    rw [show b_lift - a_lift ⬝ᵥ binarySecret (2 * d) s_in = liftExp hκ (μ_ms : ZMod (2 * (d / κ)))
      by rw [liftExp_dot_binarySecret hκ, ← LWECiphertext.phase, hms_ph], val_liftExp hκ]
  set acc := blindRotate b_g bk a_lift b_lift (manyLUTTestPoly κ fs)
  let rIdx (r : Fin κ) : Fin d := ⟨r.val, lt_of_lt_of_le r.isLt hcond.2.1⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨μ_ms, fun _ => 0, hms_ph, hms_bd, fun r hfsr => ⟨?_, by simp⟩⟩
    have hacc : acc = ⟨0, negacyclicMonomial (2 * d - κ * (μ_ms : ZMod (2 * (d / κ))).val) *
        manyLUTTestPoly κ fs⟩ := by
      simp only [acc, blindRotate_eq, Fin.foldl_zero, Ciphertext.mulConst,
        show b_lift.val = κ * (μ_ms : ZMod (2 * (d / κ))).val by simpa using hlift]
    have hdig (b : ℕ) : Radix.digit (2 ^ b_ks) 0 b = 0 := by
      induction b with
      | zero => simp [Radix.digit]
      | succ i ih => simp [Radix.digit, ih]
    rw [pbsManyLUT, dite_eq_left hcond]
    simp only [Vector.get_ofFn, materializeLWECt_eq, materializeCiphertext_eq,
      LWECiphertext.phase, lweKeySwitch_body, dotProduct, Finset.univ_eq_empty, Finset.sum_empty,
      sub_zero]
    change acc.body.coeffs (rIdx r) -
      ∑ j : Fin d, ∑ r' : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (rotMatrix acc.mask.coeffs (rIdx r) j).val r'.val : ZMod q) *
          (ksk.entries j r').body = _
    rw [hacc]
    simp only [Negacyclic.coeffs_zero, Pi.zero_apply, rotMatrix, Matrix.of_apply, neg_zero,
      Int.cast_zero, add_zero]
    rw [Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r' _ => by
      split_ifs <;> simp [hdig], sub_zero]
    exact coeffs_negacyclicMonomial_mul_manyLUTTestPoly hκ fs r hfsr _
  · obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotate b_g B_rgsw (hq_g hn) S s_in bk e₀ e₁ hbk
      he₀ he₁ a_lift b_lift (manyLUTTestPoly κ fs)
    rw [hlift] at hbr_ph
    let ex (r : Fin κ) : LWECiphertext d q :=
      ⟨rotMatrix acc.mask.coeffs (rIdx r), acc.body.coeffs (rIdx r)⟩
    refine ⟨μ_ms, fun r => e_br.coeffs (rIdx r) -
      lweKSNoise b_ks (ex r).mask e_ksk, hms_ph, hms_bd, fun r hfsr => ⟨?_, ?_⟩⟩
    · rw [pbsManyLUT, dite_eq_left hcond]
      simp only [Vector.get_ofFn, materializeLWECt_eq, materializeCiphertext_eq]
      rw [phase_lweKeySwitch b_ks (hq_ks hn) (binarySecret q s_in) S.coeffs ksk e_ksk (hksk hn),
        phase_rotExtract]
      change (acc.phase S).coeffs (rIdx r) -
          (lweKSNoise b_ks (ex r).mask e_ksk : ZMod q) = _
      rw [hbr_ph, Negacyclic.coeffs_add, Pi.add_apply,
        coeffs_negacyclicMonomial_mul_manyLUTTestPoly hκ fs r hfsr, coeffs_mapPoly,
        Int.coe_castRingHom, Int.cast_sub]
      ring
    · have hks_bd := abs_lweKSNoise_le b_ks B_lweks (ex r).mask e_ksk (he_ksk hn)
      simp only [pbsNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hks_bd ⊢
      linarith [abs_sub (e_br.coeffs (rIdx r)) (lweKSNoise b_ks (ex r).mask e_ksk),
        hbr_bd (rIdx r), hks_bd]

/-- End-to-end correctness of `pbsManyLUT`: under wrapped mod-`2 * (d / κ)` input tolerance `tol`
and per-LUT flatness on `{m + δ | |δ| ≤ tol + (1 + BitString.weight s_in) / 2}`, every output
`r : Fin κ` encrypts `fs r m` with noise at most `TFHE.pbsNoiseBound` (no `Odd q` requirement). -/
theorem pbsManyLUT_correct {d q ℓ ℓ_ks n κ : ℕ} [NeZero d] [NeZero q] (hκ : κ ∣ d)
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ j₁ j₂ i, |(e₀ j₁ j₂).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ j₁ j₂ i, |(e₁ j₁ j₂).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : n ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : n ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q)
    (hfs : ∀ r : Fin κ, IsNegacyclicLUT (d / κ) q (fs r))
    (ct_in : LWECiphertext n q) (m : ZMod (2 * (d / κ))) (μ_q : ℤ) (tol : ℚ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |((2 * (d / κ) : ℕ) : ℚ) / q * μ_q -
        ((m.val : ℚ) + (k_wrap : ℚ) * ((2 * (d / κ) : ℕ) : ℚ))| ≤ tol)
    (hflat : ∀ (r : Fin κ) (δ : ℤ), |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      fs r (m + (δ : ZMod (2 * (d / κ)))) = fs r m) :
    ∃ e_out : Fin κ → ℤ, ∀ r : Fin κ,
      ((pbsManyLUT b_g b_ks κ bk ksk fs ct_in).get r).phase (binarySecret q s_in) =
        fs r m + (e_out r : ZMod q) ∧
      |e_out r| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨_, hd'_pos⟩ := div_pos_of_dvd hκ
  let : NeZero (2 * (d / κ)) := ⟨by omega⟩
  obtain ⟨μ_ms, e_out, _, hms_bd, hph⟩ := pbsManyLUT_phase hκ b_g b_ks B_rgsw B_lweks hq_g hq_ks
    S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk fs ct_in μ_q hct
  obtain ⟨δ, hδ, hwrap⟩ := exists_offset_mod_eq μ_ms m (((2 * (d / κ) : ℕ) : ℚ) / q * μ_q) tol
    ((1 + (BitString.weight s_in : ℚ)) / 2) hms_bd htol
  refine ⟨e_out, fun r => ?_⟩
  have hr := hph r (hfs r)
  rwa [hwrap, hflat r δ hδ] at hr

/-- Simultaneous `ZMod.modulusSwitch p` decoding correctness for all `κ` outputs of `pbsManyLUT`
for arbitrary moduli `q` (no `Odd q` requirement; premises are guarded on `p ≠ 1 →` and `NeZero q`
is derived from `hbudget`). -/
theorem pbsManyLUT_decode_correct {d q ℓ ℓ_ks n κ p : ℕ} [NeZero d] [NeZero p]
    (hκ : p ≠ 1 → κ ∣ d) (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : p ≠ 1 → IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : p ≠ 1 → ∀ j₁ j₂ i, |(e₀ j₁ j₂).coeffs i| ≤ B_rgsw)
    (he₁ : p ≠ 1 → ∀ j₁ j₂ i, |(e₁ j₁ j₂).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : p ≠ 1 → n ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : p ≠ 1 → n ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q)
    (hfs : p ≠ 1 → ∀ r : Fin κ, IsNegacyclicLUT (d / κ) q (fs r))
    (ct_in : LWECiphertext n q) (m : ZMod (2 * (d / κ))) (μ_q : ℤ) (tol : ℚ)
    (outMsg : Fin κ → ZMod p)
    (hct : p ≠ 1 → ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : p ≠ 1 → ∃ k_wrap : ℤ,
      |((2 * (d / κ) : ℕ) : ℚ) / q * μ_q -
        ((m.val : ℚ) + (k_wrap : ℚ) * ((2 * (d / κ) : ℕ) : ℚ))| ≤ tol)
    (hflat : p ≠ 1 → ∀ (r : Fin κ) (δ : ℤ),
      |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      fs r (m + (δ : ZMod (2 * (d / κ)))) = fs r m)
    (hfm : p ≠ 1 → ∀ r : Fin κ, fs r m = ((((outMsg r).val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : p ≠ 1 →
      2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + 2 * (p - 1) * (q % p) < q) :
    ∀ r : Fin κ,
      ZMod.modulusSwitch p
        (((pbsManyLUT b_g b_ks κ bk ksk fs ct_in).get r).phase (binarySecret q s_in)) =
        outMsg r := by
  by_cases hp1 : p = 1
  · subst hp1
    intro r
    exact Subsingleton.elim _ _
  have : NeZero q := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (hbudget hp1))⟩
  obtain ⟨e_out, hcorr⟩ := pbsManyLUT_correct (hκ hp1) b_g b_ks B_rgsw B_lweks (hq_g hp1)
    (hq_ks hp1)
    S s_in bk e₀ e₁ (hbk hp1) (he₀ hp1) (he₁ hp1) ksk e_ksk (hksk hp1) (he_ksk hp1) fs (hfs hp1)
    ct_in m μ_q tol (hct hp1) (htol hp1) (hflat hp1)
  intro r
  obtain ⟨hr_ph, hr_bd⟩ := hcorr r
  rw [hr_ph, hfm hp1 r, ← Int.cast_add, mul_comm ((outMsg r).val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hr_bd (hbudget hp1)

/-- At `κ = 1`, `pbsManyLUT` agrees exactly with standard single-LUT `TFHE.pbs`. -/
theorem pbsManyLUT_one_eq_tfhePBS {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct_in : LWECiphertext n q) :
    (pbsManyLUT b_g b_ks 1 bk ksk (fun _ x => f (x.val : ZMod (2 * d))) ct_in).get
        ⟨0, Nat.one_pos⟩ = pbs b_g b_ks bk ksk f ct_in := by
  have hcond : (0 : ℕ) < 1 ∧ 1 ≤ d ∧ 1 ∣ d := ⟨Nat.one_pos, NeZero.pos d, one_dvd d⟩
  have hval (y : ZMod q) :
      ((ZMod.modulusSwitch (2 * (d / 1)) y).val : ZMod (2 * d)) = ZMod.modulusSwitch (2 * d) y := by
    rw [show 2 * (d / 1) = 2 * d by rw [Nat.div_one], ZMod.natCast_zmod_val]
  have htp : manyLUTTestPoly 1 (fun _ x => f (x.val : ZMod (2 * d))) = testPoly f := by
    ext j
    have hj : j.val < 2 * d := lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left d two_pos)
    simp only [manyLUTTestPoly, materializePoly_eq, Nat.one_pos, Nat.div_one, one_mul, j.isLt,
      and_self, ↓reduceDIte, Negacyclic.coeffs_ofCoeffs, ZMod.val_natCast,
      Nat.mod_eq_of_lt hj, coeffs_testPoly]
  have hex (ct : Ciphertext d q) :
      (⟨rotMatrix ct.mask.coeffs ⟨0, NeZero.pos d⟩, ct.body.coeffs ⟨0, NeZero.pos d⟩⟩ :
        LWECiphertext d q) = sampleExtract ct := by
    ext j
    · by_cases hj : j.val = 0
      · simp [rotMatrix, sampleExtract_mask, show j = 0 from Fin.ext hj]
      · simp [rotMatrix, sampleExtract_mask, hj, show j ≠ 0 from fun h => hj (congrArg Fin.val h)]
    · simp [sampleExtract_body]
  rw [pbsManyLUT, dite_eq_left hcond]
  simp only [Vector.get_ofFn, materializeLWECt_eq, materializeCiphertext_eq, one_mul, htp,
    lweModSwitch_mask, lweModSwitch_body, hval, hex, pbs_eq]
  have hmask : (fun i => ZMod.modulusSwitch (2 * d) (ct_in.mask i)) =
      (lweModSwitch (2 * d) ct_in).mask := funext fun i => (lweModSwitch_mask (2 * d) ct_in i).symm
  rw [hmask]

/-- Integer linear-combination corollary for `pbsManyLUT`, reusing `TFHE.lweLinComb` and
`TFHE.phase_lweLinComb` with noise bounded by `(∑ r, (w r).natAbs) * pbsNoiseBound`, requiring
negacyclicity and flatness only on nonzero-weight slots `w r ≠ 0`. -/
theorem pbsManyLUT_linComb_correct {d q ℓ ℓ_ks n κ : ℕ} [NeZero d] [NeZero q] (hκ : κ ∣ d)
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ j₁ j₂ i, |(e₀ j₁ j₂).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ j₁ j₂ i, |(e₁ j₁ j₂).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : n ≠ 0 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : n ≠ 0 → ∀ j r, |e_ksk j r| ≤ B_lweks)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (w : Fin κ → ℤ)
    (hfs : ∀ r : Fin κ, w r ≠ 0 → IsNegacyclicLUT (d / κ) q (fs r))
    (ct_in : LWECiphertext n q) (m : ZMod (2 * (d / κ))) (μ_q : ℤ) (tol : ℚ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |((2 * (d / κ) : ℕ) : ℚ) / q * μ_q -
        ((m.val : ℚ) + (k_wrap : ℚ) * ((2 * (d / κ) : ℕ) : ℚ))| ≤ tol)
    (hflat : ∀ r : Fin κ, w r ≠ 0 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      fs r (m + (δ : ZMod (2 * (d / κ)))) = fs r m) :
    ∃ e_tot : ℤ,
      (lweLinComb w (pbsManyLUT b_g b_ks κ bk ksk fs ct_in).get).phase (binarySecret q s_in) =
        (∑ r : Fin κ, (w r : ZMod q) * fs r m) + (e_tot : ZMod q) ∧
      |e_tot| ≤
        ((∑ r : Fin κ, (w r).natAbs) * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨_, hd'_pos⟩ := div_pos_of_dvd hκ
  let : NeZero (2 * (d / κ)) := ⟨by omega⟩
  obtain ⟨μ_ms, e_out, _, hms_bd, hph⟩ := pbsManyLUT_phase hκ b_g b_ks B_rgsw B_lweks hq_g hq_ks
    S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk fs ct_in μ_q hct
  obtain ⟨δ, hδ, hwrap⟩ := exists_offset_mod_eq μ_ms m (((2 * (d / κ) : ℕ) : ℚ) / q * μ_q) tol
    ((1 + (BitString.weight s_in : ℚ)) / 2) hms_bd htol
  refine ⟨∑ r : Fin κ, w r * e_out r, ?_, ?_⟩
  · rw [phase_lweLinComb, Int.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : w r = 0
    · simp [hr]
    · obtain ⟨hphr, _⟩ := hph r (hfs r hr)
      rw [hwrap, hflat r hr δ hδ] at hphr
      rw [hphr, mul_add, Int.cast_mul]
  · calc |∑ r : Fin κ, w r * e_out r|
        ≤ ∑ r : Fin κ, |w r * e_out r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin κ, ((w r).natAbs : ℤ) * (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ)
          := Finset.sum_le_sum fun r _ => by
            by_cases hr : w r = 0
            · simp [hr]
            · rw [abs_mul, Int.natCast_natAbs]
              exact mul_le_mul_of_nonneg_left (hph r (hfs r hr)).2 (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-! ### 3. Witnesses -/

private theorem witML_setup :
    let q := 2 ^ 16
    let s_in : Fin 2 → Bool := ![true, false]
    let S : Negacyclic (ZMod q) 8 := castPoly (Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, 0, 0])
    let err : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, -1, 1, 0, 0, 0, 0, 0]
    let msk : Negacyclic (ZMod q) 8 := Negacyclic.ofCoeffs ![3, 5, 7, 11, 0, 0, 0, 0]
    let bk : Fin 2 → RGSWCiphertext 8 q 8 := fun i =>
      rgswEncrypt 2 S (if s_in i then 1 else 0) (fun _ => msk) (fun _ => msk)
        (fun _ => err) (fun _ => err)
    let ksk : LWEKeySwitchKey 8 2 q 8 := ⟨fun j r =>
      ⟨![7, 11], (![7, 11] : Fin 2 → ZMod q) ⬝ᵥ binarySecret q s_in +
        (2 ^ (r.val * 2) : ZMod q) * S.coeffs j + 1⟩⟩
    let fs : Fin 2 → ZMod (2 * (8 / 2)) → ZMod q :=
      ![fun x => ((if x.val < 4 then (1 : ℤ) else -1) : ZMod q) * ((q / 4 : ℕ) : ZMod q),
        fun x => ((if x.val = 0 then (0 : ℤ) else if x.val < 4 then 2
          else if x.val = 4 then 0 else -2) : ZMod q) * ((q / 4 : ℕ) : ZMod q)]
    let ct_in : LWECiphertext 2 q := ⟨![3, 5], 3 - 16385⟩
    IsBootstrappingKey 2 S s_in bk (fun _ _ => err) (fun _ _ => err) ∧
      (∀ (_ : Fin 2) (_ : Fin 8) (i : Fin 8), |err.coeffs i| ≤ (1 : ℕ)) ∧
      IsLWEKeySwitchKey 2 (binarySecret q s_in) S.coeffs ksk (fun _ _ => 1) ∧
      (∀ r : Fin 2, IsNegacyclicLUT (8 / 2) q (fs r)) ∧
      ct_in.phase (binarySecret q s_in) = ((-16385 : ℤ) : ZMod q) ∧
      (∃ k_wrap : ℤ,
        |((2 * (8 / 2) : ℕ) : ℚ) / q * (-16385 : ℤ) -
          (((6 : ZMod (2 * (8 / 2))).val : ℚ) + (k_wrap : ℚ) * ((2 * (8 / 2) : ℕ) : ℚ))| ≤
          (1 / 2 : ℚ)) ∧
      (∀ (r : Fin 2) (δ : ℤ),
        |(δ : ℚ)| ≤ (1 / 2 : ℚ) + (1 + (BitString.weight s_in : ℚ)) / 2 →
        fs r ((6 : ZMod (2 * (8 / 2))) + (δ : ZMod (2 * (8 / 2)))) =
          fs r (6 : ZMod (2 * (8 / 2)))) := by
  intro q s_in S err msk bk ksk fs ct_in
  refine ⟨fun _ => isRGSW_rgswEncrypt 2 S _ _ _ _ _,
    fun _ _ i => by fin_cases i <;> decide,
    fun j r => by
      simp only [ksk, LWECiphertext.phase]
      ring,
    fun r => by
      dsimp only [IsNegacyclicLUT]
      revert r
      decide, ?_, ⟨-1, ?_⟩, ?_⟩
  · simp only [ct_in, LWECiphertext.phase, binarySecret, s_in, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.toNat_true, Bool.toNat_false]
    norm_num [q]
  · rw [show ((6 : ZMod (2 * (8 / 2))).val : ℕ) = 6 from rfl]
    norm_num [q]
  · intro r δ hδ
    have hw : BitString.weight s_in = 1 := by decide
    rw [hw] at hδ
    have h1 : (-2 : ℤ) < δ := by
      exact_mod_cast (by linarith [(abs_le.mp hδ).1] : (-2 : ℚ) < δ)
    have h2 : δ < 2 := by
      exact_mod_cast (by linarith [(abs_le.mp hδ).2] : (δ : ℚ) < 2)
    rcases (by omega : δ = -1 ∨ δ = 0 ∨ δ = 1) with rfl | rfl | rfl <;> fin_cases r <;> decide

-- Witness W1a: power-of-two modulus `q = 2 ^ 16` (`¬ Odd q`), `d = 8, κ = 2, p = 4`,
-- non-constant secret `S`, nonzero BK/KSK errors, negative centered phase `μ_q = -16385`
-- (`m = 6, k_wrap = -1`), exercising `pbsManyLUT_decode_correct` simultaneously on 2 LUTs.
private example :
    let q := 2 ^ 16
    let s_in : Fin 2 → Bool := ![true, false]
    let S : Negacyclic (ZMod q) 8 := castPoly (Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, 0, 0])
    let err : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, -1, 1, 0, 0, 0, 0, 0]
    let msk : Negacyclic (ZMod q) 8 := Negacyclic.ofCoeffs ![3, 5, 7, 11, 0, 0, 0, 0]
    let bk : Fin 2 → RGSWCiphertext 8 q 8 := fun i =>
      rgswEncrypt 2 S (if s_in i then 1 else 0) (fun _ => msk) (fun _ => msk)
        (fun _ => err) (fun _ => err)
    let ksk : LWEKeySwitchKey 8 2 q 8 := ⟨fun j r =>
      ⟨![7, 11], (![7, 11] : Fin 2 → ZMod q) ⬝ᵥ binarySecret q s_in +
        (2 ^ (r.val * 2) : ZMod q) * S.coeffs j + 1⟩⟩
    let fs : Fin 2 → ZMod (2 * (8 / 2)) → ZMod q :=
      ![fun x => ((if x.val < 4 then (1 : ℤ) else -1) : ZMod q) * ((q / 4 : ℕ) : ZMod q),
        fun x => ((if x.val = 0 then (0 : ℤ) else if x.val < 4 then 2
          else if x.val = 4 then 0 else -2) : ZMod q) * ((q / 4 : ℕ) : ZMod q)]
    let ct_in : LWECiphertext 2 q := ⟨![3, 5], 3 - 16385⟩
    ¬ Odd q ∧
      ∀ r : Fin 2, ZMod.modulusSwitch 4
        (((pbsManyLUT 2 2 2 bk ksk fs ct_in).get r).phase (binarySecret q s_in)) =
        (![3, 2] : Fin 2 → ZMod 4) r := by
  intro q s_in S err msk bk ksk fs ct_in
  obtain ⟨hbk, herr, hksk, hfs, hct, htol, hflat⟩ := witML_setup
  refine ⟨fun ⟨t, ht⟩ => by omega,
    pbsManyLUT_decode_correct (p := 4) (fun _ => by decide) 2 2 1 1 (fun _ _ => by decide)
      (fun _ _ => by decide) S s_in bk _ _ (fun _ => hbk) (fun _ => herr) (fun _ => herr) ksk _
      (fun _ _ => hksk) (fun _ _ _ _ => by decide) fs (fun _ => hfs) ct_in 6 (-16385) (1 / 2)
      ![3, 2]
      (fun _ => hct) (fun _ => htol) (fun _ => hflat) (fun _ => by decide) (fun _ => by decide)⟩

-- Witness W1b: power-of-two modulus `q = 2 ^ 16`, `κ = 2`, weights `w = ![1, 2]`, exercising
-- `pbsManyLUT_linComb_correct` on the combined output `(-5) * (q / 4)`.
private example :
    let q := 2 ^ 16
    let s_in : Fin 2 → Bool := ![true, false]
    let S : Negacyclic (ZMod q) 8 := castPoly (Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, 0, 0])
    let err : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, -1, 1, 0, 0, 0, 0, 0]
    let msk : Negacyclic (ZMod q) 8 := Negacyclic.ofCoeffs ![3, 5, 7, 11, 0, 0, 0, 0]
    let bk : Fin 2 → RGSWCiphertext 8 q 8 := fun i =>
      rgswEncrypt 2 S (if s_in i then 1 else 0) (fun _ => msk) (fun _ => msk)
        (fun _ => err) (fun _ => err)
    let ksk : LWEKeySwitchKey 8 2 q 8 := ⟨fun j r =>
      ⟨![7, 11], (![7, 11] : Fin 2 → ZMod q) ⬝ᵥ binarySecret q s_in +
        (2 ^ (r.val * 2) : ZMod q) * S.coeffs j + 1⟩⟩
    let fs : Fin 2 → ZMod (2 * (8 / 2)) → ZMod q :=
      ![fun x => ((if x.val < 4 then (1 : ℤ) else -1) : ZMod q) * ((q / 4 : ℕ) : ZMod q),
        fun x => ((if x.val = 0 then (0 : ℤ) else if x.val < 4 then 2
          else if x.val = 4 then 0 else -2) : ZMod q) * ((q / 4 : ℕ) : ZMod q)]
    let w : Fin 2 → ℤ := ![1, 2]
    let ct_in : LWECiphertext 2 q := ⟨![3, 5], 3 - 16385⟩
    ∃ e_tot : ℤ,
      (lweLinComb w (pbsManyLUT 2 2 2 bk ksk fs ct_in).get).phase (binarySecret q s_in) =
        (-5 : ZMod q) * ((q / 4 : ℕ) : ZMod q) + (e_tot : ZMod q) ∧
      |e_tot| ≤ (3 * pbsNoiseBound 2 8 2 8 1 2 8 1 : ℕ) := by
  intro q s_in S err msk bk ksk fs w ct_in
  obtain ⟨hbk, herr, hksk, hfs, hct, htol, hflat⟩ := witML_setup
  have h := pbsManyLUT_linComb_correct (by decide : 2 ∣ 8) 2 2 1 1 (fun _ => by decide)
    (fun _ => by decide) S s_in bk _ _ hbk herr herr ksk _ (fun _ => hksk)
    (fun _ _ _ => by decide) fs w (fun r _ => hfs r)
    ct_in 6 (-16385) (1 / 2) hct htol (fun r _ => hflat r)
  have hsum : (∑ r : Fin 2, (w r : ZMod q) * fs r 6) = (-5 : ZMod q) * ((q / 4 : ℕ) : ZMod q) := by
    decide
  simpa only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one, hsum,
    show (1 : ℤ).natAbs + (2 : ℤ).natAbs = 3 from rfl] using h

-- Witness W2: boundary cases — `κ = 1` recovering `TFHE.pbs`, `κ = 0` empty `Vector`,
-- `n = 0` with `b_g = ℓ = b_ks = ℓ_ks = 0` (`hq_g`, `hq_ks`, `hksk`, `he_ksk` unrequired),
-- and `p = 1` at `q = 1` with `κ = 3 ∤ d = 4`.
private example (bk₁ : Fin 1 → RGSWCiphertext 2 16 4) (ksk₁ : LWEKeySwitchKey 2 1 16 4)
    (f₁ : ZMod (2 * 2) → ZMod 16) (ct₁ : LWECiphertext 1 16)
    (bk₀ : Fin 0 → RGSWCiphertext 4 16 0) (ksk₀ : LWEKeySwitchKey 4 0 16 0)
    (fs₀ : Fin 2 → ZMod (2 * (4 / 2)) → ZMod 16)
    (bk_p1 : Fin 2 → RGSWCiphertext 4 1 0) (ksk_p1 : LWEKeySwitchKey 4 2 1 0)
    (fs_p1 : Fin 3 → ZMod (2 * (4 / 3)) → ZMod 1) (ct_p1 : LWECiphertext 2 1) :
    ((pbsManyLUT 2 2 1 bk₁ ksk₁ (fun _ x => f₁ (x.val : ZMod (2 * 2))) ct₁).get
        ⟨0, Nat.one_pos⟩ = pbs 2 2 bk₁ ksk₁ f₁ ct₁) ∧
    (pbsManyLUT 2 2 0 bk₁ ksk₁ (fun r => r.elim0) ct₁ = Vector.ofFn fun _ : Fin 0 => ⟨0, 0⟩) ∧
    (Negacyclic (ZMod 16) 4 → ∀ (ct₀ : LWECiphertext 0 16),
      ∃ (μ_ms : ℤ) (e_out : Fin 2 → ℤ),
        (lweModSwitch (2 * (4 / 2)) ct₀).phase (binarySecret (2 * (4 / 2)) Fin.elim0) =
          (μ_ms : ZMod (2 * (4 / 2))) ∧
      ∀ r : Fin 2, IsNegacyclicLUT (4 / 2) 16 (fs₀ r) →
        ((pbsManyLUT 0 0 2 bk₀ ksk₀ fs₀ ct₀).get r).phase (binarySecret 16 Fin.elim0) =
          fs₀ r (μ_ms : ZMod (2 * (4 / 2))) + (e_out r : ZMod 16) ∧
        |e_out r| ≤ (pbsNoiseBound 0 4 0 0 0 0 0 0 : ℕ)) ∧
    ¬ (3 ∣ 4) ∧
    (∀ (s_in : Fin 2 → Bool) (outMsg : Fin 3 → ZMod 1) (r : Fin 3),
      ZMod.modulusSwitch 1
        (((pbsManyLUT 0 0 3 bk_p1 ksk_p1 fs_p1 ct_p1).get r).phase (binarySecret 1 s_in)) =
        outMsg r) := by
  refine ⟨pbsManyLUT_one_eq_tfhePBS 2 2 bk₁ ksk₁ f₁ ct₁, rfl, ?_, by decide, fun s_in outMsg =>
    pbsManyLUT_decode_correct (p := 1) (fun h => (h rfl).elim) 0 0 0 0 (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) 0 s_in bk_p1 (fun _ r => r.elim0) (fun _ r => r.elim0)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim) ksk_p1
      (fun j r => r.elim0) (fun h => (h rfl).elim) (fun h => (h rfl).elim) fs_p1
      (fun h => (h rfl).elim) ct_p1 0 0 0 outMsg (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)⟩
  intro S ct₀
  obtain ⟨μ_ms, e_out, hms, _, hph⟩ := pbsManyLUT_phase (by decide : 2 ∣ 4) 0 0 0 0
    (fun h => (h rfl).elim) (fun h => (h rfl).elim) S Fin.elim0 bk₀ (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) ksk₀
    (fun _ r => r.elim0) (fun h => (h rfl).elim) (fun h => (h rfl).elim) fs₀
    ct₀ (ct₀.phase (binarySecret 16 Fin.elim0)).val (by simp)
  exact ⟨μ_ms, e_out, hms, hph⟩

-- Witness W3: non-divisible `κ = 3 ∤ d = 8` (`0 < 3 ∧ 3 ≤ 8`) boundary on 3 negacyclic LUTs at
-- `q = 64`: `manyLUTTestPoly` preserves positive prefix entries while zero-padding trailing
-- degrees `6, 7 ≥ 3 * (8 / 3)` (instead of wrapping into `-fs 0 0 = 48`), and `pbsManyLUT`
-- short-circuits cleanly to the zero-ciphertext `Vector`.
private example (bk : Fin 1 → RGSWCiphertext 8 64 3) (ksk : LWEKeySwitchKey 8 1 64 3)
    (ct : LWECiphertext 1 64) :
    let fs3 : Fin 3 → ZMod (2 * (8 / 3)) → ZMod 64
      | 0 => fun x => if x = 0 then 16 else if x = 2 then 48 else 0
      | 1 => fun x => if x = 1 then 16 else if x = 3 then 48 else 0
      | 2 => fun x => if x = 0 ∨ x = 1 then 16 else 48
    (0 < 3 ∧ 3 ≤ 8 ∧ ¬ (3 ∣ 8)) ∧
    (∀ r : Fin 3, IsNegacyclicLUT (8 / 3) 64 (fs3 r)) ∧
    (manyLUTTestPoly (d := 8) (q := 64) 3 fs3).coeffs 0 = 16 ∧
    (manyLUTTestPoly (d := 8) (q := 64) 3 fs3).coeffs 6 = 0 ∧
    (manyLUTTestPoly (d := 8) (q := 64) 3 fs3).coeffs 7 = 0 ∧
    pbsManyLUT 2 2 3 bk ksk fs3 ct = Vector.ofFn fun _ : Fin 3 => ⟨0, 0⟩ := by
  intro fs3
  refine ⟨by decide, fun r k => by fin_cases r <;> fin_cases k <;> decide, by decide,
    coeffs_manyLUTTestPoly_of_ge fs3 6 (by decide),
    coeffs_manyLUTTestPoly_of_ge fs3 7 (by decide),
    pbsManyLUT_of_not_dvd 2 2 3 (by decide) bk ksk fs3 ct⟩

end Cslib.Crypto.RLWE.TFHE
