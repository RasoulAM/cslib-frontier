/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth.ModLowDegree
public import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth.DerivativeStep
public import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth.Bounds

/-!
# Fourier growth bounds for low-degree modular polynomials

Formalization of the Fourier growth bounds for low-degree modular polynomials from Lee, Lovett,
Nareddy, and Viola [LeeLovettNareddyViola2026] (ECCC TR26-251, Section 1 Theorem 1.2 pp. 2-3 &
Section 3 Lemmas 3.2-3.4 pp. 10-15): for every nonzero modulus `m` (prime or composite), nonzero
alphabet size `r` (in particular all `2 ≤ r ≤ m`), degree `d : ℕ`, level `k : ℕ`, and degree-`≤ d`
polynomial `P : (ι → ZMod r) → ZMod m`, the complex phase function `x ↦ ZMod.stdAddChar (P x)`
satisfies the `L_{1,k}` Fourier growth bound

```
  ∑ α with #(freqSupp α) = k, ‖fourierCoeff (fun x => ZMod.stdAddChar (P x)) (zmodPiChar α)‖
    ≤ (((r - 1) / m) * 2 ^ (m ^ 2 * d)) ^ k.
```

In particular, on the Boolean cube (`r = 2`), every `P ∈ lowDegree (ZMod m) ι d` has level-`k`
Fourier `L_1` norm at most `(2 ^ (m ^ 2 * d) / m) ^ k`, independent of `|ι|`.

## Proof architecture

The development is split across three submodules re-exported here:

* `FourierGrowth.ModLowDegree`: modular low-degree polynomials (`liftMod`, `modLowDegree`,
  `spliceFinset`), short-interval Lagrange interpolation (`exists_poly_eval_eq_of_le_minFac`,
  `comp_coordwise_mem_modLowDegree`), iterated directional derivatives
  (`iterAddDeriv_eq_sum_powerset`), and algebraic modulus decomposition
  (`iterDeriv_eq_const_add_mul_modLowDegree`, `stdAddChar_mul_liftMod`).
* `FourierGrowth.DerivativeStep`: general polynomial-free one-step derivative-graded Fourier `L₁`
  growth bound (`levelOneNorm_step_le`) via averaged multiplicative derivatives and
  support-intersection slicing.
* `FourierGrowth.Bounds`: Fourier modulus reduction (`levelOneNorm_modulus_reduction`), two-point
  coordinate map and domain reduction (`twoPointMap`, `levelOneNorm_twoPointMap_le`,
  `levelOneNorm_domain_reduction`), truncated coordinate embedding (`truncMod`,
  `sum_stdAddChar_truncMod`), strong induction on `m` (`levelOneNorm_modLowDegree_le`), and
  Boolean-cube specialization (`zmodChi_two_eq_chi`, `levelOneNorm_bool_lowDegree_le`).

## Implementation notes

This umbrella module publicly re-exports the entire `Cslib.Probability.ModCompositePolyPRG`
Fourier-growth API without adding wrapper declarations, so downstream callers can import either
this module or an individual submodule directly.

## Main definitions

* `Cslib.Probability.ModCompositePolyPRG.liftMod`: canonical integer lift `ZMod r → ZMod m`.
* `Cslib.Probability.ModCompositePolyPRG.modLowDegree`: degree-`≤ d` functions
  `(ι → ZMod r) → ZMod m`.
* `Cslib.Probability.ModCompositePolyPRG.spliceFinset`: splice coordinate values on `I : Finset ι`
  with values on its complement `{i // i ∉ I}`.
* `Cslib.Probability.ModCompositePolyPRG.truncMod`: truncated coordinate embedding
  `ZMod p → ZMod r`.
* `Cslib.Probability.ModCompositePolyPRG.twoPointMap`: two-point coordinate map `ZMod p → ZMod r`
  sending `0` to `a` and every nonzero input to `b`.

## Main results

* `Cslib.Probability.ModCompositePolyPRG.exists_poly_eval_eq_of_le_minFac`: short-interval
  interpolation over `ZMod m`.
* `Cslib.Probability.ModCompositePolyPRG.comp_coordwise_mem_modLowDegree`: coordinatewise
  alphabet lifting multiplies degree by at most `p - 1`.
* `Cslib.Probability.ModCompositePolyPRG.iterDeriv_eq_const_add_mul_modLowDegree`: modulus
  reduction by `d` directional derivatives.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_step_le`: one-step derivative-graded
  Fourier growth bound.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_modulus_reduction`: Fourier modulus
  reduction from `m = p * m'` to `m'`.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_twoPointMap_le`: two-point domain reduction
  for arbitrary functions on `ι → ZMod r`.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_domain_reduction`: Fourier domain reduction
  from any alphabet `r ≥ 1` to `2 ≤ p ≤ m.minFac`.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_modLowDegree_le`: general `L_{1,k}`
  Fourier growth bound across all `m ≥ 1` and `r ≥ 1` (in particular `2 ≤ r ≤ m`).
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_bool_lowDegree_le`: Boolean-cube
  specialization for `lowDegree (ZMod m) ι d`.

## References

* [C. H. Lee, S. Lovett, T. Nareddy, E. Viola, *Pseudorandom Bits for Low-Degree Modular
  Polynomials*][LeeLovettNareddyViola2026], ECCC TR26-251 (2026).
-/
