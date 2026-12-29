/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
public import CslibFrontier.Probability.SmallBias
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Probability.BitString.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact bias of the uniform distribution on the support of `IP_{2m}`

For every positive `m`, the support `BitString.dotProductOneSet m` of the `2 m`-bit inner product
modulo two is nonempty (`BitString.dotProductOneSet_nonempty`), so the uniform distribution on this
support (`BitString.uniformInnerProductSupport`) is well-defined. Every nonempty character `χ_S`
has exact bias magnitude `2⁻ᵐ / (1 - 2⁻ᵐ)` (`BitString.abs_bias_uniformInnerProductSupport`), so
this distribution is `ε`-biased if and only if `2⁻ᵐ / (1 - 2⁻ᵐ) ≤ ε`
(`BitString.isSmallBias_uniformInnerProductSupport_iff`) [O'Donnell, Exercise 6.7][ODonnell2014].

## Main definitions

* `Cslib.BitString.uniformInnerProductSupport`: the uniform `PMF` on `dotProductOneSet m` for
  `0 < m`.

## Main results

* `Cslib.BitString.abs_bias_uniformInnerProductSupport`: every nonempty set `S` has exact bias
  magnitude `2⁻ᵐ / (1 - 2⁻ᵐ)`.
* `Cslib.BitString.isSmallBias_uniformInnerProductSupport_iff`: `uniformInnerProductSupport m hm`
  is `ε`-biased if and only if `2⁻ᵐ / (1 - 2⁻ᵐ) ≤ ε` [O'Donnell, Exercise 6.7][ODonnell2014].

## Usage

Open `Cslib.BitString`. The dimension is written `m + m` (`n = 2 m`) to match
`CslibFrontier.Foundations.BooleanAnalysis.InnerProduct` (`fstBits`, `sndBits`, and
`dotProductOneSet`). The positivity hypothesis `0 < m` is necessary because on `0` bits `IP_0` is
identically `false` (empty support) and `1 - 2⁻⁰ = 0`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.6, Exercise 6.7, p. 164.
-/

public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

/-- The uniform probability distribution on `dotProductOneSet m` (`0 < m`)
[O'Donnell, Exercise 6.7][ODonnell2014]. -/
@[expose] noncomputable def uniformInnerProductSupport (m : ℕ) (hm : 0 < m) :
    PMF (BitString (m + m)) :=
  PMF.uniformOfFinset (dotProductOneSet m) (dotProductOneSet_nonempty hm)

/-- The average of `bitVal ℝ ∘ IP_{2m}` is `(1 - 2⁻ᵐ) / 2`. -/
private theorem expect_bitVal_dotProduct (m : ℕ) :
    𝔼 z : BitString (m + m), bitVal ℝ (fstBits z ⬝ᵥ sndBits z) =
      (1 - 1 / (2 : ℝ) ^ m) / 2 := by
  have hbit (z : BitString (m + m)) :
      bitVal ℝ (fstBits z ⬝ᵥ sndBits z) = (1 - signVal (fstBits z ⬝ᵥ sndBits z)) / 2 := by
    rw [signVal_eq_one_sub_two_mul_bitVal]
    ring
  simp_rw [hbit]
  rw [← expect_div, expect_sub_distrib, Fintype.expect_const,
    expect_signVal_dotProduct_fstBits_sndBits]

/-- **Exact bias of the uniform distribution on `supp(IP_{2m})`**
[O'Donnell, Exercise 6.7][ODonnell2014]: for every `m > 0` and every nonempty `S`,
`|bias (uniformInnerProductSupport m hm) S| = 2⁻ᵐ / (1 - 2⁻ᵐ)`. -/
theorem abs_bias_uniformInnerProductSupport {m : ℕ} (hm : 0 < m) {S : Finset (Fin (m + m))}
    (hS : S.Nonempty) :
    |bias (uniformInnerProductSupport m hm) S| =
      (1 / (2 : ℝ) ^ m) / (1 - 1 / (2 : ℝ) ^ m) := by
  let c : ℝ := (2 : ℝ) ^ (m + m) / (#(dotProductOneSet m) : ℝ)
  have hdens : density (uniformInnerProductSupport m hm) =
      fun z => c * bitVal ℝ (fstBits z ⬝ᵥ sndBits z) := by
    rw [uniformInnerProductSupport, density_uniformOfFinset]
    funext z
    simp only [uniformDensity, uniformMass, dotProductOneSet, c, Fintype.card_fin, mem_filter,
      mem_univ, true_and]
    cases fstBits z ⬝ᵥ sndBits z <;> simp [div_eq_mul_inv]
  have hc_mul : c * 𝔼 z : BitString (m + m), bitVal ℝ (fstBits z ⬝ᵥ sndBits z) = 1 := by
    have h0 := fourierCoeff_density (uniformInnerProductSupport m hm) ∅
    rw [hdens, fourierCoeff_const_mul, fourierCoeff_empty, bias_empty] at h0
    exact h0
  have hpos : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ m := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ m := by
      exact_mod_cast (show 1 < 2 ^ m from Nat.one_lt_two_pow hm.ne')
    rw [sub_pos, div_lt_one (by positivity)]
    exact h2
  have hc : c = ((1 - 1 / (2 : ℝ) ^ m) / 2)⁻¹ := by
    rw [expect_bitVal_dotProduct] at hc_mul
    exact eq_inv_of_mul_eq_one_left hc_mul
  rw [← fourierCoeff_density, hdens, fourierCoeff_const_mul, fourierCoeff_bitVal_of_nonempty _ hS,
    hc, abs_mul, abs_inv, abs_of_pos (div_pos hpos two_pos), abs_div, abs_neg,
    abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits, abs_two]
  field_simp

/-- **Exact small-bias threshold of `supp(IP_{2m})`**
[O'Donnell, Exercise 6.7][ODonnell2014]: for every `m > 0`, the uniform distribution on the support
of `IP_{2m}` is `ε`-biased if and only if `2⁻ᵐ / (1 - 2⁻ᵐ) ≤ ε`. -/
theorem isSmallBias_uniformInnerProductSupport_iff {m : ℕ} (hm : 0 < m) (ε : ℝ) :
    IsSmallBias ε (uniformInnerProductSupport m hm) ↔
      (1 / (2 : ℝ) ^ m) / (1 - 1 / (2 : ℝ) ^ m) ≤ ε := by
  constructor
  · intro h
    let i0 : Fin (m + m) := ⟨0, by omega⟩
    have h0 := h {i0} (singleton_nonempty i0)
    rwa [abs_bias_uniformInnerProductSupport hm (singleton_nonempty i0)] at h0
  · intro h S hS
    rwa [abs_bias_uniformInnerProductSupport hm hS]

end Cslib.BitString
