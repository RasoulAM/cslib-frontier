/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.LWE.Rerandomize
public import CslibFrontier.Crypto.Computational.LWE.TorusGrid
public import CslibFrontier.Crypto.Computational.Lattice.RegevSampler
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Fine-Grid Torus Regev Sampler and Regev Lemma 4.3 Adapter

Strict probabilistic polynomial-time (`IsPPTOn`) fine-grid torus primitives on
`(Fin n → ZMod q) × ZMod (q * 2 ^ g)` (after [Regev2009], §2, p. 13; Lemma 3.11, pp. 23–24; and
Lemma 4.3, p. 31), reusing `CslibFrontier.Crypto.Computational.Lattice.RegevSampler`
(`sampleShiftedRoundedGaussian`, `sampleRoundedGaussian`, `RoundedGaussianInput`,
`roundedGaussianNoiseErr_nonneg`, `ofPrecision_hprec_ok`),
`CslibFrontier.Crypto.Computational.LWE.Rerandomize` (`encLWESample`, `encLWESamples`,
`lweSampleToList`, `torusGridSampleToList`, `rerandomizeTorusLWESolver`), and
`CslibFrontier.Crypto.Computational.LWE.TorusGrid`.

**Scope:** This module provides finite-parameter strict-PPT samplers and the Regev Lemma 4.3
discretization adapter for fine-grid torus LWE samples (taking a caller-supplied
`dgs : ProbComp (List ℤ)` coordinate sampler in `sampleRegevTorus`, while re-exporting shared
wire encodings and secret rerandomization from
`CslibFrontier.Crypto.Computational.LWE.Rerandomize`). It does not formalize LWE verification
(Lemma 3.6), unknown-width noise sweeping (Lemma 3.7), quantum oracle uncomputation, or the
asymptotic worst-case lattice reductions.

## Main definitions

* `Cslib.Crypto.sampleTorusGridNoise`, `Cslib.Crypto.addTorusGridNoiseSamples`: strict-PPT
  fine-grid Gaussian noise sampler (returning `pure 0` at `gammaSq ≤ 0`) and batch noise adder.
* `Cslib.Crypto.RegevTorusInput`, `Cslib.Crypto.RegevTorusInput.enc`,
  `Cslib.Crypto.RegevTorusInput.ofPrecision`, `Cslib.Crypto.sampleRegevTorus`: input record,
  framing encoding, polynomial-size schedule, and strict-PPT fine-grid torus Regev sample generator.
* `Cslib.Crypto.discretizeTorusSamples`, `Cslib.Crypto.discretizeTorusSolver`: `g = 0`-safe Regev
  Lemma 4.3 discretization adapter turning any `roundedGaussian` search-LWE solver into a fine-grid
  torus solver.

## Main results

* `Cslib.Crypto.isPPTOn_sampleTorusGridNoise`, `Cslib.Crypto.closeTo_eval_sampleTorusGridNoise`,
  `Cslib.Crypto.closeTo_eval_sampleTorusGridNoise_ofPrecision`,
  `Cslib.Crypto.isPPTOn_addTorusGridNoiseSamples`,
  `Cslib.Crypto.closeTo_eval_addTorusGridNoiseSamples`,
  `Cslib.Crypto.closeTo_eval_addTorusGridNoiseSamples_ofPrecision`: unconditional strict-PPT
  certificates and `CloseTo` noise-addition bounds.
* `Cslib.Crypto.computableInPolyTime_regevTorusInput_ofPrecision`,
  `Cslib.Crypto.isPPTOn_sampleRegevTorus_input`, `Cslib.Crypto.isPPTOn_sampleRegevTorus`,
  `Cslib.Crypto.closeTo_eval_sampleRegevTorus`,
  `Cslib.Crypto.closeTo_eval_sampleRegevTorus_ofPrecision`,
  `Cslib.Crypto.closeTo_eval_sampleRegevTorus_torusGridLWESample`,
  `Cslib.Crypto.closeTo_eval_sampleRegevTorus_torusGridLWESample_ofPrecision`,
  `Cslib.Crypto.closeTo_eval_sampleRegevTorus_torusGridLWESample_of_mul_norm_le`: strict-PPT
  certificates and `CloseTo` bounds connecting `sampleRegevTorus` to `regevSampleTorusGrid` and
  `torusGridLWESample`.
* `Cslib.Crypto.computableInPolyTime_roundGridNat`,
  `Cslib.Crypto.isPPTOn_discretizeTorusSolver`,
  `Cslib.Crypto.succProb_discretizeTorusSolver_ge`,
  `Cslib.Crypto.succProb_discretizeTorusSolver_uniform_ge`,
  `Cslib.Crypto.succProb_discretizeTorusSolver_zero_eq`: unconditional strict-PPT Regev Lemma 4.3
  adapter certificates and concrete recovery bounds (including exact zero-loss identity at `g = 0`).

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  author's version of May 2, 2009 (`https://cims.nyu.edu/~regev/papers/qcrypto.pdf`): §2 (p. 13,
  finite-precision real approximation), Lemma 3.11 (pp. 23–24), and Lemma 4.3 (p. 31).
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008], §4.1, Lemmas 4.2–4.3 (full
  version of August 25, 2008, pp. 14–15, via `sampleZ` and `RegevSampler`).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.LWE.TorusGrid Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open MeasureTheory Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix
open scoped Cslib.Crypto.LWE.TorusGrid

/-! ### 1. Strict-PPT Fine-Grid Gaussian Noise (`sampleTorusGridNoise`) -/

section TorusGridNoise

/-- Strict-PPT fine-grid Gaussian noise sampler on `ZMod (q * 2 ^ g)` (canonical residue in
`{0, ..., q * 2 ^ g - 1}`): returns `pure 0` directly when `gammaSq ≤ 0` (avoiding `sampleZ` at
`sSq = 0`) and otherwise delegates to `sampleRoundedGaussian (q * 2 ^ g) gammaSq`. -/
@[expose] noncomputable def sampleTorusGridNoise (q g : ℕ) (gammaSq : ℚ)
    (gridBits tail prec maxTrials : ℕ) : ProbComp ℕ :=
  if gammaSq ≤ 0 then pure 0
  else sampleRoundedGaussian (q * 2 ^ g) gammaSq gridBits tail prec maxTrials

/-- Strict-PPT batch noise adder: adds an independent `sampleTorusGridNoise` draw modulo
`q * 2 ^ g` to the second coordinate of each sample in `samples`. -/
@[expose] noncomputable def addTorusGridNoiseSamples (q g : ℕ) (gammaSq : ℚ)
    (gridBits tail prec maxTrials : ℕ) (samples : List (List ℕ × ℕ)) :
    ProbComp (List (List ℕ × ℕ)) :=
  samples.mapM fun p => do
    let e ← sampleTorusGridNoise q g gammaSq gridBits tail prec maxTrials
    pure (p.1, (p.2 + e) % (q * 2 ^ g))

section NoisePPT

attribute [local irreducible] encRat encIntBin encNat encUnary

/-- Unconditional strict-PPT certificate for `sampleTorusGridNoise` with binary modulus `q`, unary
grid depth `g`, binary rational squared width `gammaSq`, and unary precision/trial parameters. -/
@[program_certificate]
theorem isPPTOn_sampleTorusGridNoise {α : Type} {encIn : α ↪ List Bool}
    {q g : α → ℕ} {gammaSq : α → ℚ} {gridBits tail prec maxTrials : α → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hgammaSq : ComputableInPolyTime gammaSq encIn encRat)
    (hgridBits : ComputableInPolyTime gridBits encIn encUnary)
    (htail : ComputableInPolyTime tail encIn encUnary)
    (hprec : ComputableInPolyTime prec encIn encUnary)
    (hmaxTrials : ComputableInPolyTime maxTrials encIn encUnary) :
    IsPPTOn encIn encNat
      (fun a => sampleTorusGridNoise (q a) (g a) (gammaSq a)
        (gridBits a) (tail a) (prec a) (maxTrials a)) := by
  have hcond : ComputableInPolyTime (fun a => decide (gammaSq a ≤ 0)) encIn encBool :=
    rat_le' hgammaSq (const 0)
  have hM : ComputableInPolyTime (fun a => q a * 2 ^ g a) encIn encNat :=
    have _ : ComputableInPolyTime (fun a => 2 ^ g a) encIn encNat := binary_two_pow.comp hg
    by realize_ppt
  have hzero : IsPPTOn encIn encNat (fun _ => pure 0) := (const (0 : ℕ)).isPPTOn
  have hpos := isPPTOn_sampleRoundedGaussian hM hgammaSq hgridBits htail hprec hmaxTrials
  exact IsPPTOn.ite hcond hzero hpos

/-- Unconditional strict-PPT certificate for `addTorusGridNoiseSamples`. -/
@[program_certificate]
theorem isPPTOn_addTorusGridNoiseSamples {α : Type} {encCtx : α ↪ List Bool}
    {q g : α → ℕ} {gammaSq : α → ℚ} {gridBits tail prec maxTrials : α → ℕ}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary)
    (hgammaSq : ComputableInPolyTime gammaSq encCtx encRat)
    (hgridBits : ComputableInPolyTime gridBits encCtx encUnary)
    (htail : ComputableInPolyTime tail encCtx encUnary)
    (hprec : ComputableInPolyTime prec encCtx encUnary)
    (hmaxTrials : ComputableInPolyTime maxTrials encCtx encUnary) :
    IsPPTOn (encProd encCtx encLWESamples) encLWESamples
      (fun p => addTorusGridNoiseSamples (q p.1) (g p.1) (gammaSq p.1)
        (gridBits p.1) (tail p.1) (prec p.1) (maxTrials p.1) p.2) := by
  let encIn := encProd encCtx encLWESamples
  have hf := ComputableInPolyTime.fst encCtx encLWESamples
  have hnoise := isPPTOn_sampleTorusGridNoise
    (hq.comp (hf.comp (ComputableInPolyTime.fst encIn encLWESample)))
    (hg.comp (hf.comp (ComputableInPolyTime.fst encIn encLWESample)))
    (hgammaSq.comp (hf.comp (ComputableInPolyTime.fst encIn encLWESample)))
    (hgridBits.comp (hf.comp (ComputableInPolyTime.fst encIn encLWESample)))
    (htail.comp (hf.comp (ComputableInPolyTime.fst encIn encLWESample)))
    (hprec.comp (hf.comp (ComputableInPolyTime.fst encIn encLWESample)))
    (hmaxTrials.comp (hf.comp (ComputableInPolyTime.fst encIn encLWESample)))
  have hpost : ComputableInPolyTime
      (fun r : ((α × List (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
        (r.1.2.1, (r.1.2.2 + r.2) % (q r.1.1.1 * 2 ^ g r.1.1.1)))
      (encProd (encProd encIn encLWESample) encNat) encLWESample := by
    have hpow : ComputableInPolyTime
        (fun r : ((α × List (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ => 2 ^ g r.1.1.1)
        (encProd (encProd encIn encLWESample) encNat) encNat :=
      binary_two_pow.comp (hg.comp (by realize_ppt))
    have hq' := hq.comp (by realize_ppt : ComputableInPolyTime
      (fun r : ((α × List (List ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ => r.1.1.1)
      (encProd (encProd encIn encLWESample) encNat) encCtx)
    realize_ppt
  have hstep : IsPPTOn (encProd encIn encLWESample) encLWESample
      (fun r => do
        let e ← sampleTorusGridNoise (q r.1.1) (g r.1.1) (gammaSq r.1.1)
          (gridBits r.1.1) (tail r.1.1) (prec r.1.1) (maxTrials r.1.1)
        pure (r.2.1, (r.2.2 + e) % (q r.1.1 * 2 ^ g r.1.1))) :=
    hnoise.bind_with hpost.isPPTOn
  exact IsPPTOn.mapMWith hstep (ComputableInPolyTime.snd encCtx encLWESamples)

end NoisePPT

/-- At `gammaSq ≤ 0`, `sampleTorusGridNoise` outputs `0` with probability `1`. -/
theorem eval_sampleTorusGridNoise_of_nonpos (q g : ℕ) {gammaSq : ℚ} (h0 : gammaSq ≤ 0)
    (gridBits tail prec maxTrials : ℕ) :
    ProbComp.eval (sampleTorusGridNoise q g gammaSq gridBits tail prec maxTrials) = PMF.pure 0 := by
  rw [sampleTorusGridNoise, ite_eq_left h0, ProbComp.eval_pure]

/-- At `gammaSq = 0`, `sampleTorusGridNoise` realizes `(torusGridGaussian q g 0).map ZMod.val`
with zero statistical error. -/
theorem eval_sampleTorusGridNoise_zero (q g : ℕ) [NeZero q] (gridBits tail prec maxTrials : ℕ) :
    ProbComp.eval (sampleTorusGridNoise q g 0 gridBits tail prec maxTrials) =
      (torusGridGaussian q g 0).map ZMod.val := by
  rw [eval_sampleTorusGridNoise_of_nonpos q g le_rfl, torusGridGaussian_zero]
  simp only [PMF.map, PMF.pure_bind, Function.comp_apply, ZMod.val_zero]

/-- Finite-parameter `CloseTo` certificate for `sampleTorusGridNoise` against
`(torusGridGaussian q g √gammaSq).map ZMod.val`. -/
theorem closeTo_eval_sampleTorusGridNoise (q g : ℕ) [NeZero q] (gammaSq : ℚ)
    (gridBits tail prec maxTrials : ℕ) (hgammaSq : 0 < gammaSq)
    (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec) :
    CloseTo (ProbComp.eval (sampleTorusGridNoise q g gammaSq gridBits tail prec maxTrials))
      ((torusGridGaussian q g (Real.sqrt (gammaSq : ℝ))).map ZMod.val)
      (ENNReal.ofReal (roundedGaussianNoiseErr (q * 2 ^ g) gammaSq
        gridBits tail prec maxTrials)) := by
  rw [sampleTorusGridNoise, ite_eq_right (not_le.mpr hgammaSq)]
  exact closeTo_eval_sampleRoundedGaussian (q * 2 ^ g) gammaSq gridBits tail prec maxTrials
    hgammaSq hprec

/-- `CloseTo` certificate for `sampleTorusGridNoise` under `RoundedGaussianInput.ofPrecision`,
achieving half-`L¹` error at most `(1 / 2) ^ κ`. -/
theorem closeTo_eval_sampleTorusGridNoise_ofPrecision (κ q g : ℕ) [NeZero q] (gammaSq : ℚ)
    (hgammaSq : 0 < gammaSq) :
    let inp := RoundedGaussianInput.ofPrecision κ (q * 2 ^ g) gammaSq 0
    CloseTo (ProbComp.eval (sampleTorusGridNoise q g gammaSq
        inp.gridBits inp.tail inp.prec inp.maxTrials))
      ((torusGridGaussian q g (Real.sqrt (gammaSq : ℝ))).map ZMod.val)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ κ)) := by
  intro inp
  rw [sampleTorusGridNoise, ite_eq_right (not_le.mpr hgammaSq)]
  exact closeTo_eval_sampleRoundedGaussian_ofPrecision κ (q * 2 ^ g) gammaSq hgammaSq

/-- At `gammaSq ≤ 0`, `addTorusGridNoiseSamples` acts as the exact identity on canonical
fine-grid torus sample lists. -/
theorem eval_addTorusGridNoiseSamples_of_nonpos {n q g m : ℕ} {gammaSq : ℚ}
    (h0 : gammaSq ≤ 0) (gridBits tail prec maxTrials : ℕ)
    (X : Fin m → (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
    ProbComp.eval (addTorusGridNoiseSamples q g gammaSq gridBits tail prec maxTrials
        (List.ofFn fun i => torusGridSampleToList (X i))) =
      PMF.pure (List.ofFn fun i => torusGridSampleToList (X i)) := by
  conv_lhs =>
    rw [addTorusGridNoiseSamples, List.ofFn_eq_map, List.mapM_map, ← ProbComp.eval_pi_map_ofFn]
    dsimp only [Function.comp_def]
  have hstep (i : Fin m) :
      ProbComp.eval (do
        let e ← sampleTorusGridNoise q g gammaSq gridBits tail prec maxTrials
        pure ((torusGridSampleToList (X i)).1,
          ((torusGridSampleToList (X i)).2 + e) % (q * 2 ^ g))) =
        ProbComp.eval (pure (torusGridSampleToList (X i))) := by
    rw [ProbComp.eval_bind, eval_sampleTorusGridNoise_of_nonpos q g h0, PMF.pure_bind,
      ProbComp.eval_pure, ProbComp.eval_pure]
    congr 1
    cases q with
    | zero =>
      exact Prod.ext rfl (by simp only [snd_torusGridSampleToList, add_zero, zero_mul,
        Nat.mod_zero])
    | succ q =>
      exact Prod.ext rfl (by simp only [snd_torusGridSampleToList, add_zero,
        Nat.mod_eq_of_lt (ZMod.val_lt _)])
  rw [ProbComp.eval_pi_congr hstep, ProbComp.eval_pi_pure, PMF.pure_map]

/-- End-to-end `CloseTo` guarantee for `addTorusGridNoiseSamples`: feeding `m` independent
fine-grid torus LWE samples of width `β` into `addTorusGridNoiseSamples` with `gammaSq > 0` lands
within half-`L¹` distance `m * (roundedGaussianNoiseErr + 1 / (2 * q * 2 ^ g * max β √gammaSq))`
of width `√(β ^ 2 + gammaSq)`. -/
theorem closeTo_eval_addTorusGridNoiseSamples {n q g m : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (β : ℝ) (gammaSq : ℚ) (gridBits tail prec maxTrials : ℕ)
    (hgammaSq : 0 < gammaSq) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec) :
    CloseTo
      ((PMF.pi fun _ : Fin m =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (addTorusGridNoiseSamples q g gammaSq gridBits tail prec maxTrials
          (List.ofFn fun i => torusGridSampleToList (X i))))
      ((PMF.pi fun _ : Fin m =>
          torusGridLWESample q g s (torusGridGaussian q g
            (Real.sqrt (β ^ 2 + (gammaSq : ℝ))))).map
        (fun X => List.ofFn fun i => torusGridSampleToList (X i)))
      (ENNReal.ofReal ((m : ℝ) *
        (roundedGaussianNoiseErr (q * 2 ^ g) gammaSq gridBits tail prec maxTrials +
          1 / (2 * ((q * 2 ^ g : ℕ) : ℝ) * max β (Real.sqrt (gammaSq : ℝ)))))) := by
  have hγ : 0 < Real.sqrt (gammaSq : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hgammaSq)
  have hpos : 0 < max β (Real.sqrt (gammaSq : ℝ)) := lt_max_of_lt_right hγ
  have hstep1 (X : Fin m → (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
      CloseTo
        (ProbComp.eval (addTorusGridNoiseSamples q g gammaSq gridBits tail prec maxTrials
          (List.ofFn fun i => torusGridSampleToList (X i))))
        ((PMF.pi fun _ : Fin m => torusGridGaussian q g (Real.sqrt (gammaSq : ℝ))).map
          fun E => List.ofFn fun i => torusGridSampleToList ((X i).1, (X i).2 + E i))
        (ENNReal.ofReal ((m : ℝ) *
          roundedGaussianNoiseErr (q * 2 ^ g) gammaSq gridBits tail prec maxTrials)) := by
    rw [addTorusGridNoiseSamples, List.ofFn_eq_map, List.mapM_map, ← ProbComp.eval_pi_map_ofFn,
      ProbComp.eval_pi_eq_piFin]
    dsimp only [Function.comp_def]
    have hcoord (i : Fin m) :
        CloseTo
          (ProbComp.eval (do
            let e ← sampleTorusGridNoise q g gammaSq gridBits tail prec maxTrials
            pure ((torusGridSampleToList (X i)).1,
              ((torusGridSampleToList (X i)).2 + e) % (q * 2 ^ g))))
          ((torusGridGaussian q g (Real.sqrt (gammaSq : ℝ))).map
            fun e => torusGridSampleToList ((X i).1, (X i).2 + e))
          (ENNReal.ofReal
            (roundedGaussianNoiseErr (q * 2 ^ g) gammaSq gridBits tail prec maxTrials)) := by
      rw [ProbComp.eval_bind]
      simp_rw [ProbComp.eval_pure]
      have h1 := (closeTo_eval_sampleTorusGridNoise q g gammaSq gridBits tail prec maxTrials
        hgammaSq hprec).map
        (fun e => ((torusGridSampleToList (X i)).1,
          ((torusGridSampleToList (X i)).2 + e) % (q * 2 ^ g)))
      rw [PMF.map_comp] at h1
      have heq : ((fun e => ((torusGridSampleToList (X i)).1,
          ((torusGridSampleToList (X i)).2 + e) % (q * 2 ^ g))) ∘ ZMod.val) =
          fun e : ZMod (q * 2 ^ g) => torusGridSampleToList ((X i).1, (X i).2 + e) :=
        funext fun e => Prod.ext rfl (by simp only [Function.comp_apply, snd_torusGridSampleToList,
          ZMod.val_add])
      rw [heq] at h1
      simpa only [PMF.map, Function.comp_def] using h1
    have hpi := (CloseTo.piFin hcoord).map List.ofFn
    rw [PMF.piFin_map, PMF.map_comp,
      PMF.piFin_eq_pi (μ := fun _ : Fin m => torusGridGaussian q g (Real.sqrt (gammaSq : ℝ))),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)] at hpi
    exact hpi
  have hbind := CloseTo.bind_right
    (PMF.pi fun _ : Fin m => torusGridLWESample q g s (torusGridGaussian q g β))
    (fun X _ => hstep1 X)
  have hconv := (closeTo_addTorusGridNoise_torusGridLWESample_pi q g m s hpos).map
    (fun X => List.ofFn fun i => torusGridSampleToList (X i))
  rw [Real.sq_sqrt (by exact_mod_cast hgammaSq.le), PMF.map_bind] at hconv
  simp only [PMF.map_comp, Function.comp_def] at hconv
  have hcomb := hbind.trans hconv
  rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg m)
      (roundedGaussianNoiseErr_nonneg _ _ _ _ _ _)) (by positivity)] at hcomb
  exact hcomb.mono (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

/-- Parameter-schedule `CloseTo` guarantee for `addTorusGridNoiseSamples` under
`RoundedGaussianInput.ofPrecision`: feeding `m` independent fine-grid torus LWE samples of width
`β` into `addTorusGridNoiseSamples` with `gammaSq > 0` lands within half-`L¹` distance
`m * ((1 / 2) ^ κ + 1 / (2 * q * 2 ^ g * max β √gammaSq))` of width `√(β ^ 2 + gammaSq)`. -/
theorem closeTo_eval_addTorusGridNoiseSamples_ofPrecision {n q g m : ℕ} [NeZero q]
    (κ : ℕ) (s : Fin n → ZMod q) (β : ℝ) (gammaSq : ℚ) (hgammaSq : 0 < gammaSq) :
    let inp := RoundedGaussianInput.ofPrecision κ (q * 2 ^ g) gammaSq 0
    CloseTo
      ((PMF.pi fun _ : Fin m =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (addTorusGridNoiseSamples q g gammaSq
          inp.gridBits inp.tail inp.prec inp.maxTrials
          (List.ofFn fun i => torusGridSampleToList (X i))))
      ((PMF.pi fun _ : Fin m =>
          torusGridLWESample q g s (torusGridGaussian q g
            (Real.sqrt (β ^ 2 + (gammaSq : ℝ))))).map
        (fun X => List.ofFn fun i => torusGridSampleToList (X i)))
      (ENNReal.ofReal ((m : ℝ) *
        ((1 / 2 : ℝ) ^ κ +
          1 / (2 * ((q * 2 ^ g : ℕ) : ℝ) * max β (Real.sqrt (gammaSq : ℝ)))))) := by
  intro inp
  exact (closeTo_eval_addTorusGridNoiseSamples s β gammaSq
    inp.gridBits inp.tail inp.prec inp.maxTrials hgammaSq (ofPrecision_hprec_ok κ)).mono <|
    ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      (add_le_add (roundedGaussianNoiseErr_ofPrecision_le κ (q * 2 ^ g) hgammaSq 0) le_rfl)
      (Nat.cast_nonneg m)

end TorusGridNoise

/-! ### 2. Strict-PPT Fine-Grid Torus Regev Sampler (`sampleRegevTorus`) -/

section RegevTorusSamplerSection

open scoped IntTable RoundedGaussianInput RegevSamplerInput
attribute [local irreducible] IntTable.enc RoundedGaussianInput.enc RegevSamplerInput.enc
  encRat encIntBin encNat encUnary

/-- Input record for the strict-PPT fine-grid torus Regev sample generator `sampleRegevTorus`,
extending `RegevSamplerInput` with unary torus grid depth `gridDepth` (`M = q * 2 ^ gridDepth`). -/
structure RegevTorusInput where
  /-- Row-major integer basis table `T` whose columns generate the lattice `L`. -/
  basis : IntTable
  /-- LWE modulus `q` (encoded in binary via `encNat`). -/
  q : ℕ
  /-- Unary fine-grid torus bit-depth `g` (`M = q * 2 ^ g`). -/
  gridDepth : ℕ
  /-- Rational squared scalar noise width `α'²` (encoded in binary via `encRat`). -/
  alphaSq : ℚ
  /-- Unary sub-grid discretization bit-depth `gridBits` passed to
  `sampleShiftedRoundedGaussian`. -/
  gridBits : ℕ
  /-- Unary tail-cutoff multiplier `tail` passed to `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic acceptance precision `prec` passed to `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap `maxTrials` passed to `sampleZ`. -/
  maxTrials : ℕ
  /-- Rational target vector `t ∈ ℚ^n`. -/
  target : List ℚ
  deriving DecidableEq, Repr

namespace RegevTorusInput

/-- Framing encoding of `RegevTorusInput`: row-major integer basis `IntTable.enc`, binary modulus
`q`, unary torus depth `gridDepth`, binary rational `alphaSq`, unary `sampleZ`/sub-grid parameters
`gridBits`, `tail`, `prec`, `maxTrials`, and framed rational target list `encList encRat`. -/
enc_structure enc : RegevTorusInput where
  basis : IntTable.enc,
  q : encNat,
  gridDepth : encUnary,
  alphaSq : encRat,
  gridBits : encUnary,
  tail : encUnary,
  prec : encUnary,
  maxTrials : encUnary,
  target : (encList encRat)

/-- Polynomial-size noise-parameter schedule for `sampleRegevTorus` achieving total scalar-noise
half-`L¹` error at most `(1 / 2) ^ κ` for any `q ≥ 1`, `gridDepth : ℕ`, and `alphaSq > 0`. -/
@[expose] def ofPrecision (basis : IntTable) (q gridDepth : ℕ) (alphaSq : ℚ) (κ : ℕ)
    (target : List ℚ) : RegevTorusInput where
  basis := basis
  q := q
  gridDepth := gridDepth
  alphaSq := alphaSq
  gridBits := κ + Nat.clog 2 alphaSq.den + 4
  tail := κ + 2
  prec := 2 * κ + 8
  maxTrials := 16 * (2 * (κ + 2) + 6) * (κ + 2)
  target := target

/-- Underlying `RegevSamplerInput` at modulus `q * 2 ^ gridDepth` and target scaled by
`2 ^ gridDepth`, reusing `sampleRegevRounded` directly. -/
@[expose] def toRounded (inp : RegevTorusInput) : RegevSamplerInput where
  basis := inp.basis
  q := inp.q * 2 ^ inp.gridDepth
  alphaSq := inp.alphaSq
  gridBits := inp.gridBits
  tail := inp.tail
  prec := inp.prec
  maxTrials := inp.maxTrials
  target := inp.target.map fun x => ((2 ^ inp.gridDepth : ℕ) : ℚ) * x

end RegevTorusInput

open scoped RegevTorusInput
attribute [local irreducible] RegevTorusInput.enc

/-- Polynomial-time certificate for constructing `RegevTorusInput.ofPrecision`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_regevTorusInput_ofPrecision {α : Type} {encIn : α ↪ List Bool}
    {basis : α → IntTable} {q gridDepth κ : α → ℕ} {alphaSq : α → ℚ} {target : α → List ℚ}
    (hbasis : ComputableInPolyTime basis encIn IntTable.enc)
    (hq : ComputableInPolyTime q encIn encNat)
    (hgridDepth : ComputableInPolyTime gridDepth encIn encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encIn encRat)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (htarget : ComputableInPolyTime target encIn (encList encRat)) :
    ComputableInPolyTime
      (fun a => RegevTorusInput.ofPrecision (basis a) (q a) (gridDepth a)
        (alphaSq a) (κ a) (target a))
      encIn RegevTorusInput.enc := by
  have hclog : ComputableInPolyTime (fun a => Nat.clog 2 (alphaSq a).den) encIn encUnary :=
    binary_clog_two.comp (rat_den.comp halphaSq)
  realize_ppt [RegevTorusInput.ofPrecision]

/-- Finite-precision strict-PPT single-sample fine-grid torus Regev generator (after [Regev2009],
§2, p. 13 and Lemma 3.11, pp. 23–24): reuses `sampleRegevRounded` at modulus `q * 2 ^ gridDepth`
and scaled target `(2 ^ gridDepth) • target`, then reduces the first coordinate vector modulo
`q`. -/
noncomputable def sampleRegevTorus (dgs : ProbComp (List ℤ)) (inp : RegevTorusInput) :
    ProbComp (List ℕ × ℕ) :=
  (fun p => (p.1.map (· % inp.q), p.2)) <$> sampleRegevRounded dgs inp.toRounded

/-- `sampleRegevTorus` draws from `dgs` once and passes the resulting coordinate list to
`sampleRegevTorus (pure ·) inp`. -/
theorem sampleRegevTorus_eq_bind (dgs : ProbComp (List ℤ)) (inp : RegevTorusInput) :
    sampleRegevTorus dgs inp = dgs >>= fun z => sampleRegevTorus (pure z) inp := by
  conv_lhs => rw [sampleRegevTorus, sampleRegevRounded_eq_bind, map_bind]
  rfl

/-- Unconditional strict-PPT certificate for `sampleRegevTorus` in `RegevTorusInput` form. -/
@[program_certificate]
theorem isPPTOn_sampleRegevTorus_input {α : Type} {encCtx : α ↪ List Bool}
    {dgs : α → ProbComp (List ℤ)}
    (hdgs : IsPPTOn encCtx (encList encIntBin) dgs) :
    IsPPTOn (encProd encCtx RegevTorusInput.enc) encLWESample
      (fun p => sampleRegevTorus (dgs p.1) p.2) := by
  have htoRounded : ComputableInPolyTime RegevTorusInput.toRounded
      RegevTorusInput.enc RegevSamplerInput.enc := by
    have hscale : ComputableInPolyTime (fun inp : RegevTorusInput => 2 ^ inp.gridDepth)
        RegevTorusInput.enc encNat :=
      binary_two_pow.comp (by realize_ppt)
    have htarget : ComputableInPolyTime
        (fun inp : RegevTorusInput => inp.target.map fun x => ((2 ^ inp.gridDepth : ℕ) : ℚ) * x)
        RegevTorusInput.enc (encList encRat) :=
      mapWithInput (by realize_ppt)
        (rat_mul' (rat_natCast.comp (hscale.comp (by realize_ppt))) (by realize_ppt))
    realize_ppt [RegevTorusInput.toRounded]
  have hbase : IsPPTOn (encProd encCtx RegevTorusInput.enc) encLWESample
      (fun p => sampleRegevRounded (dgs p.1) p.2.toRounded) :=
    (isPPTOn_sampleRegevRounded_input hdgs).preprocess
      ((ComputableInPolyTime.fst encCtx RegevTorusInput.enc).prod
        (htoRounded.comp (ComputableInPolyTime.snd encCtx RegevTorusInput.enc)))
  have hpost : ComputableInPolyTime
      (fun r : (α × RegevTorusInput) × (List ℕ × ℕ) => (r.2.1.map (· % r.1.2.q), r.2.2))
      (encProd (encProd encCtx RegevTorusInput.enc) encLWESample) encLWESample := by
    realize_ppt
  exact hbase.map_with hpost

/-- Unconditional context-parametric strict-PPT certificate for `sampleRegevTorus`. -/
@[program_certificate]
theorem isPPTOn_sampleRegevTorus {α : Type} {encCtx : α ↪ List Bool}
    {basis : α → IntTable} {q gridDepth : α → ℕ} {alphaSq : α → ℚ}
    {gridBits tail prec maxTrials : α → ℕ} {dgs : α → ProbComp (List ℤ)}
    (hbasis : ComputableInPolyTime basis encCtx IntTable.enc)
    (hq : ComputableInPolyTime q encCtx encNat)
    (hgridDepth : ComputableInPolyTime gridDepth encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hgridBits : ComputableInPolyTime gridBits encCtx encUnary)
    (htail : ComputableInPolyTime tail encCtx encUnary)
    (hprec : ComputableInPolyTime prec encCtx encUnary)
    (hmaxTrials : ComputableInPolyTime maxTrials encCtx encUnary)
    (hdgs : IsPPTOn encCtx (encList encIntBin) dgs) :
    IsPPTOn (encProd encCtx (encList encRat)) encLWESample
      (fun p => sampleRegevTorus (dgs p.1)
        ⟨basis p.1, q p.1, gridDepth p.1, alphaSq p.1, gridBits p.1, tail p.1, prec p.1,
          maxTrials p.1, p.2⟩) := by
  have hprep : ComputableInPolyTime
      (fun p : α × List ℚ =>
        (p.1, ({ basis := basis p.1, q := q p.1, gridDepth := gridDepth p.1,
                 alphaSq := alphaSq p.1, gridBits := gridBits p.1, tail := tail p.1,
                 prec := prec p.1, maxTrials := maxTrials p.1, target := p.2 } : RegevTorusInput)))
      (encProd encCtx (encList encRat)) (encProd encCtx RegevTorusInput.enc) := by
    realize_ppt
  exact (isPPTOn_sampleRegevTorus_input hdgs).preprocess hprep

section RegevTorusCloseTo

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
variable (b : Module.Basis (Fin n) ℤ L) (B : Matrix (Fin n) (Fin n) ℤ)
variable (hb : ∀ j : Fin n,
  (b j : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 (fun i => (B i j : ℝ)))
include hb

/-- Finite-parameter `CloseTo` certificate connecting `sampleRegevTorus` directly to
`(regevSampleTorusGrid ...).map torusGridSampleToList` by reusing
`closeTo_eval_sampleRegevRounded`. -/
theorem closeTo_eval_sampleRegevTorus
    (dgs : ProbComp (List ℤ)) (inp : RegevTorusInput) [NeZero inp.q]
    (hrows : inp.basis.numRows = n) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (i j : Fin n), inp.basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (halphaSq : 0 < inp.alphaSq) (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo (ProbComp.eval (sampleRegevTorus dgs inp))
      ((regevSampleTorusGrid L b inp.q inp.gridDepth r (Real.sqrt (inp.alphaSq : ℝ)) hr
          (WithLp.toLp 2 fun i : Fin n => (inp.target.getD i.val 0 : ℝ))).map
        torusGridSampleToList)
      (ENNReal.ofReal (δ_dgs + roundedGaussianNoiseErr (inp.q * 2 ^ inp.gridDepth) inp.alphaSq
        inp.gridBits inp.tail inp.prec inp.maxTrials)) := by
  let _ : NeZero inp.toRounded.q := by
    change NeZero (inp.q * 2 ^ inp.gridDepth)
    infer_instance
  have hbase := (closeTo_eval_sampleRegevRounded L b B hb dgs inp.toRounded
    hrows hcols hmat r hr δ_dgs hδ_dgs hdgs halphaSq hprec).map
    fun p => (p.1.map (· % inp.q), p.2)
  rw [sampleRegevTorus, ProbComp.eval_map]
  have htarget :
      (WithLp.toLp 2 fun i : Fin n => (inp.toRounded.target.getD i.val 0 : ℝ)) =
        ((2 ^ inp.gridDepth : ℕ) : ℝ) •
          WithLp.toLp 2 fun i : Fin n => (inp.target.getD i.val 0 : ℝ) := by
    ext i
    simp only [RegevTorusInput.toRounded, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases inp.target[i.val]? <;> simp [Rat.cast_mul]
  have hrhs :
      ((regevSampleRounded L b inp.toRounded.q r (Real.sqrt (inp.toRounded.alphaSq : ℝ)) hr
          (WithLp.toLp 2 fun i : Fin n => (inp.toRounded.target.getD i.val 0 : ℝ))).map
        fun p => (List.ofFn fun j => (p.1 j).val, p.2.val)).map
        (fun p => (p.1.map (· % inp.q), p.2)) =
      (regevSampleTorusGrid L b inp.q inp.gridDepth r (Real.sqrt (inp.alphaSq : ℝ)) hr
        (WithLp.toLp 2 fun i : Fin n => (inp.target.getD i.val 0 : ℝ))).map
        torusGridSampleToList := by
    rw [htarget]
    dsimp only [RegevTorusInput.toRounded]
    rw [← map_regevSampleRounded_smul_eq_regevSampleTorusGrid L b inp.q inp.gridDepth,
      PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun p => Prod.ext ?_ rfl)
    simp only [Function.comp_apply, List.map_ofFn]
    congr 1
    funext j
    have hcast :
        ZMod.castHom (dvd_mul_right inp.q (2 ^ inp.gridDepth)) (ZMod inp.q) (p.1 j) =
          (((p.1 j).val : ℕ) : ZMod inp.q) := by
      simpa only [ZMod.natCast_zmod_val] using
        map_natCast (ZMod.castHom (dvd_mul_right inp.q (2 ^ inp.gridDepth)) (ZMod inp.q))
          (p.1 j).val
    dsimp only [Function.comp_apply]
    rw [hcast, ZMod.val_natCast]
  rwa [hrhs] at hbase

/-- Parameter-schedule `CloseTo` guarantee connecting `sampleRegevTorus` with
`RegevTorusInput.ofPrecision` to `regevSampleTorusGrid` with error `δ_dgs + (1 / 2) ^ κ`. -/
theorem closeTo_eval_sampleRegevTorus_ofPrecision
    (dgs : ProbComp (List ℤ)) (basis : IntTable) (q gridDepth : ℕ) [NeZero q] (alphaSq : ℚ)
    (κ : ℕ) (target : List ℚ)
    (hrows : basis.numRows = n) (hcols : basis.numCols = n)
    (hmat : ∀ (i j : Fin n), basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (halphaSq : 0 < alphaSq) :
    CloseTo (ProbComp.eval (sampleRegevTorus dgs
        (RegevTorusInput.ofPrecision basis q gridDepth alphaSq κ target)))
      ((regevSampleTorusGrid L b q gridDepth r (Real.sqrt (alphaSq : ℝ)) hr
          (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))).map
        torusGridSampleToList)
      (ENNReal.ofReal (δ_dgs + (1 / 2 : ℝ) ^ κ)) := by
  let _ : NeZero (RegevTorusInput.ofPrecision basis q gridDepth alphaSq κ target).q := ‹NeZero q›
  exact (closeTo_eval_sampleRegevTorus L b B hb dgs
    (RegevTorusInput.ofPrecision basis q gridDepth alphaSq κ target) hrows hcols hmat r hr δ_dgs
    hδ_dgs hdgs halphaSq (ofPrecision_hprec_ok κ)).mono
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (roundedGaussianNoiseErr_ofPrecision_le κ (q * 2 ^ gridDepth) halphaSq 0)))

variable [IsZLattice ℝ L]

/-- Finite-parameter `CloseTo` guarantee connecting `sampleRegevTorus` directly to
`torusGridLWESample` with error `δ_dgs + roundedGaussianNoiseErr + 3 * ε`. -/
theorem closeTo_eval_sampleRegevTorus_torusGridLWESample
    (dgs : ProbComp (List ℤ)) (inp : RegevTorusInput) [NeZero inp.q]
    (hrows : inp.basis.numRows = n) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (i j : Fin n), inp.basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (halphaSq : 0 < inp.alphaSq) (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L)
    (e : EuclideanSpace ℝ (Fin n))
    (htarget : WithLp.toLp 2 (fun i : Fin n => (inp.target.getD i.val 0 : ℝ)) = (x₀ : _) + e)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (inp.q : ℝ) * smoothingParameter L ε ≤
      1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (inp.q * Real.sqrt (inp.alphaSq : ℝ))) ^ 2)) :
    CloseTo (ProbComp.eval (sampleRegevTorus dgs inp))
      ((torusGridLWESample inp.q inp.gridDepth (dualSecret L b inp.q x₀)
          (torusGridGaussian inp.q inp.gridDepth
            (Real.sqrt ((r * ‖e‖ / inp.q) ^ 2 + (inp.alphaSq : ℝ))))).map
        torusGridSampleToList)
      (ENNReal.ofReal (δ_dgs + roundedGaussianNoiseErr (inp.q * 2 ^ inp.gridDepth) inp.alphaSq
        inp.gridBits inp.tail inp.prec inp.maxTrials + 3 * ε)) := by
  have h1 := closeTo_eval_sampleRegevTorus L b B hb dgs inp hrows hcols hmat r hr δ_dgs hδ_dgs
    hdgs halphaSq hprec
  rw [htarget] at h1
  have h2 := (closeTo_regevSampleTorusGrid L b inp.q inp.gridDepth r
    (Real.sqrt (inp.alphaSq : ℝ)) hr (Real.sqrt_pos.mpr (by exact_mod_cast halphaSq)) x₀ e ε hε0
    hη).map torusGridSampleToList
  rw [Real.sq_sqrt (by exact_mod_cast halphaSq.le)] at h2
  have hcomb := h1.trans h2
  rwa [← ENNReal.ofReal_add (add_nonneg hδ_dgs (roundedGaussianNoiseErr_nonneg _ _ _ _ _ _))
    (by positivity)] at hcomb

/-- Parameter-schedule `CloseTo` guarantee connecting `sampleRegevTorus` with
`RegevTorusInput.ofPrecision` to `torusGridLWESample` with error `δ_dgs + (1 / 2) ^ κ + 3 * ε`. -/
theorem closeTo_eval_sampleRegevTorus_torusGridLWESample_ofPrecision
    (dgs : ProbComp (List ℤ)) (basis : IntTable) (q gridDepth : ℕ) [NeZero q] (alphaSq : ℚ)
    (κ : ℕ) (target : List ℚ)
    (hrows : basis.numRows = n) (hcols : basis.numCols = n)
    (hmat : ∀ (i j : Fin n), basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (halphaSq : 0 < alphaSq)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L)
    (e : EuclideanSpace ℝ (Fin n))
    (htarget : WithLp.toLp 2 (fun i : Fin n => (target.getD i.val 0 : ℝ)) = (x₀ : _) + e)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤
      1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * Real.sqrt (alphaSq : ℝ))) ^ 2)) :
    CloseTo (ProbComp.eval (sampleRegevTorus dgs
        (RegevTorusInput.ofPrecision basis q gridDepth alphaSq κ target)))
      ((torusGridLWESample q gridDepth (dualSecret L b q x₀)
          (torusGridGaussian q gridDepth
            (Real.sqrt ((r * ‖e‖ / q) ^ 2 + (alphaSq : ℝ))))).map
        torusGridSampleToList)
      (ENNReal.ofReal (δ_dgs + (1 / 2 : ℝ) ^ κ + 3 * ε)) := by
  have h1 := closeTo_eval_sampleRegevTorus_ofPrecision L b B hb dgs basis q gridDepth alphaSq κ
    target hrows hcols hmat r hr δ_dgs hδ_dgs hdgs halphaSq
  rw [htarget] at h1
  have h2 := (closeTo_regevSampleTorusGrid L b q gridDepth r (Real.sqrt (alphaSq : ℝ)) hr
    (Real.sqrt_pos.mpr (by exact_mod_cast halphaSq)) x₀ e ε hε0 hη).map torusGridSampleToList
  rw [Real.sq_sqrt (by exact_mod_cast halphaSq.le)] at h2
  have hcomb := h1.trans h2
  rwa [← ENNReal.ofReal_add (by positivity) (by positivity)] at hcomb

/-- Simplified-premise `CloseTo` guarantee connecting `sampleRegevTorus` with
`RegevTorusInput.ofPrecision` to `torusGridLWESample` under `√2 * q * η_ε(L) ≤ r` and
`r * ‖e‖ ≤ q * √alphaSq` (covering rational `alphaSq / 2` widths directly). -/
theorem closeTo_eval_sampleRegevTorus_torusGridLWESample_of_mul_norm_le
    (dgs : ProbComp (List ℤ)) (basis : IntTable) (q gridDepth : ℕ) [NeZero q] (alphaSq : ℚ)
    (κ : ℕ) (target : List ℚ)
    (hrows : basis.numRows = n) (hcols : basis.numCols = n)
    (hmat : ∀ (i j : Fin n), basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (halphaSq : 0 < alphaSq)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L)
    (e : EuclideanSpace ℝ (Fin n))
    (htarget : WithLp.toLp 2 (fun i : Fin n => (target.getD i.val 0 : ℝ)) = (x₀ : _) + e)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter L ε ≤ r)
    (hre : r * ‖e‖ ≤ (q : ℝ) * Real.sqrt (alphaSq : ℝ)) :
    CloseTo (ProbComp.eval (sampleRegevTorus dgs
        (RegevTorusInput.ofPrecision basis q gridDepth alphaSq κ target)))
      ((torusGridLWESample q gridDepth (dualSecret L b q x₀)
          (torusGridGaussian q gridDepth
            (Real.sqrt ((r * ‖e‖ / q) ^ 2 + (alphaSq : ℝ))))).map
        torusGridSampleToList)
      (ENNReal.ofReal (δ_dgs + (1 / 2 : ℝ) ^ κ + 3 * ε)) := by
  have h1 := closeTo_eval_sampleRegevTorus_ofPrecision L b B hb dgs basis q gridDepth alphaSq κ
    target hrows hcols hmat r hr δ_dgs hδ_dgs hdgs halphaSq
  rw [htarget] at h1
  have h2 := (closeTo_regevSampleTorusGrid_of_mul_norm_le L b q gridDepth r
    (Real.sqrt (alphaSq : ℝ)) hr x₀ e ε hε0 hη hre).map torusGridSampleToList
  rw [Real.sq_sqrt (by exact_mod_cast halphaSq.le)] at h2
  have hcomb := h1.trans h2
  rwa [← ENNReal.ofReal_add (by positivity) (by positivity)] at hcomb

end RegevTorusCloseTo

end RegevTorusSamplerSection

/-! ### 3. Regev Lemma 4.3 Strict-PPT Discretization Adapter (`discretizeTorusSolver`) -/

section Lemma43Adapter

/-- `g = 0`-safe discretization of a batch of fine-grid torus samples `List (List ℕ × ℕ)` onto
`ZMod q` via `roundGridNat q g b = ((2 * b + 2 ^ g) / 2 ^ (g + 1)) % q`. -/
@[expose] def discretizeTorusSamples (q g : ℕ) (samples : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) :=
  samples.map fun p => (p.1, roundGridNat q g p.2)

/-- Regev Lemma 4.3 strict-PPT discretization adapter ([Regev2009], Lemma 4.3, p. 31): turns any
discretized (`roundedGaussian`) search-LWE solver `W` into a fine-grid torus search-LWE solver by
rounding each sample's second coordinate via `discretizeTorusSamples q g` and running `W`. -/
@[expose] def discretizeTorusSolver (q g : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (samples : List (List ℕ × ℕ)) :
    ProbComp (List ℤ) :=
  W (discretizeTorusSamples q g samples)

section AdapterPPT

attribute [local irreducible] encIntBin encNat encUnary

/-- Polynomial-time certificate for `roundGridNat` with binary `q`, unary `g`, and binary `b`. -/
@[fun_prop]
theorem computableInPolyTime_roundGridNat {α : Type} {encIn : α ↪ List Bool}
    {q g b : α → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a => roundGridNat (q a) (g a) (b a)) encIn encNat := by
  have h2g : ComputableInPolyTime (fun a => 2 ^ g a) encIn encNat := binary_two_pow.comp hg
  have h2g1 : ComputableInPolyTime (fun a => 2 ^ (g a + 1)) encIn encNat :=
    binary_two_pow.comp (by realize_ppt)
  realize_ppt [roundGridNat]

/-- Polynomial-time certificate for `discretizeTorusSamples` with binary `q` and unary `g`. -/
@[fun_prop]
theorem computableInPolyTime_discretizeTorusSamples {α : Type} {encIn : α ↪ List Bool}
    {q g : α → ℕ} {samples : α → List (List ℕ × ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hsamples : ComputableInPolyTime samples encIn encLWESamples) :
    ComputableInPolyTime (fun a => discretizeTorusSamples (q a) (g a) (samples a))
      encIn encLWESamples := by
  realize_ppt [discretizeTorusSamples]

/-- Unconditional strict-PPT certificate for Regev Lemma 4.3's `discretizeTorusSolver` with binary
modulus `q`, unary depth `g`, and strict-PPT rounded search-LWE solver `W`. -/
@[program_certificate]
theorem isPPTOn_discretizeTorusSolver {α : Type} {encCtx : α ↪ List Bool}
    {q g : α → ℕ} {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => discretizeTorusSolver (q p.1) (g p.1) (W p.1) p.2) := by
  have hprep : ComputableInPolyTime
      (fun p : α × List (List ℕ × ℕ) => (p.1, discretizeTorusSamples (q p.1) (g p.1) p.2))
      (encProd encCtx encLWESamples) (encProd encCtx encLWESamples) := by
    realize_ppt
  exact hW.preprocess hprep

end AdapterPPT

/-- Exact compatibility between `discretizeTorusSamples` and typed `roundGridToMod`. -/
theorem discretizeTorusSamples_ofFn {n m q g : ℕ}
    (X : Fin m → (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
    discretizeTorusSamples q g (List.ofFn fun i => torusGridSampleToList (X i)) =
      List.ofFn fun i => lweSampleToList ((X i).1, roundGridToMod q g (X i).2) := by
  rw [discretizeTorusSamples, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def, torusGridSampleToList, lweSampleToList, val_roundGridToMod]

private theorem bind_discretizeTorusSamples {n m q g : ℕ} {β : Type}
    (μ : PMF (Fin m → (Fin n → ZMod q) × ZMod (q * 2 ^ g)))
    (F : List (List ℕ × ℕ) → PMF β) :
    (μ.map (fun X i => Prod.map id (roundGridToMod q g) (X i))).bind
        (fun Y => F (List.ofFn fun i => lweSampleToList (Y i))) =
      μ.bind fun X =>
        F (discretizeTorusSamples q g (List.ofFn fun i => torusGridSampleToList (X i))) := by
  rw [PMF.bind_map]
  refine congrArg _ (funext fun X => congrArg F ?_)
  exact (discretizeTorusSamples_ofFn X).symm

/-- Fixed-secret Regev Lemma 4.3 recovery bound ([Regev2009], Lemma 4.3, p. 31): if `W` recovers
`s` from `m` samples of `discreteLWESample q s (roundedGaussian q α)` with probability at least
`p_succ`, then `discretizeTorusSolver q g W` recovers `s` from `m` samples of
`torusGridLWESample q g s (torusGridGaussian q g α)` with probability at least
`p_succ - m * (1 / 2 ^ g + 3 / ((q * 2 ^ g) * α))`. -/
theorem succProb_discretizeTorusSolver_ge {n m q g : ℕ} [NeZero q]
    (s : Fin n → ZMod q) {α p_succ : ℝ} (hα : 0 < α)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : p_succ ≤
      (((PMF.pi fun _ : Fin m => discreteLWESample q s (roundedGaussian q α)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    p_succ - (m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α)) ≤
      (((PMF.pi fun _ : Fin m =>
          torusGridLWESample q g s (torusGridGaussian q g α)).bind fun X =>
        ProbComp.eval (discretizeTorusSolver q g W
          (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal := by
  have hclose := (closeTo_map_roundGridToMod_torusGridLWESample_pi q g m s hα).bind_left
    (fun Y => ProbComp.eval (W (List.ofFn fun i => lweSampleToList (Y i))))
  rw [bind_discretizeTorusSamples (F := fun samps => ProbComp.eval (W samps))] at hclose
  have hdiff := hclose.abs_toReal_sub_le (by positivity)
    {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}
  dsimp only [discretizeTorusSolver]
  linarith [(abs_le.mp hdiff).1]

/-- Uniform-secret Regev Lemma 4.3 recovery bound ([Regev2009], Lemma 4.3, p. 31). -/
theorem succProb_discretizeTorusSolver_uniform_ge {n m q g : ℕ} [NeZero q]
    {α p_succ : ℝ} (hα : 0 < α) (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : p_succ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s (roundedGaussian q α)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j)) true).toReal) :
    p_succ - (m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α)) ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        (PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s (torusGridGaussian q g α)).bind fun X =>
          (ProbComp.eval (discretizeTorusSolver q g W
            (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
              decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j)) true).toReal := by
  have hclose : CloseTo
      ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        (PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s (torusGridGaussian q g α)).bind fun X =>
          (ProbComp.eval (discretizeTorusSolver q g W
            (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
              decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j))
      ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s (roundedGaussian q α)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j))
      (ENNReal.ofReal ((m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α)))) := by
    refine CloseTo.bind_right _ fun s _ => ?_
    have h1 := (closeTo_map_roundGridToMod_torusGridLWESample_pi q g m s hα).bind_left
      (fun Y => (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (Y i)))).map fun raw =>
        decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j))
    rwa [bind_discretizeTorusSamples (F := fun samps => (ProbComp.eval (W samps)).map fun raw =>
      decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j))] at h1
  have hdiff := hclose.abs_toReal_sub_le (by positivity) ({true} : Set Bool)
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hdiff
  linarith [(abs_le.mp hdiff).1]

/-- At depth `g = 0`, `discretizeTorusSolver q 0 W` reproduces the exact output distribution of `W`
on `discreteLWESample q s (roundedGaussian q α)` with zero discretization loss. -/
theorem succProb_discretizeTorusSolver_zero_eq {n m q : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (α : ℝ) (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
    ((PMF.pi fun _ : Fin m =>
        torusGridLWESample q 0 s (torusGridGaussian q 0 α)).bind fun X =>
      ProbComp.eval (discretizeTorusSolver q 0 W
        (List.ofFn fun i => torusGridSampleToList (X i)))) =
    ((PMF.pi fun _ : Fin m => discreteLWESample q s (roundedGaussian q α)).bind fun X =>
      ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))) := by
  have hpi :
      (PMF.pi fun _ : Fin m => discreteLWESample q s (roundedGaussian q α)) =
        (PMF.pi fun _ : Fin m =>
          torusGridLWESample q 0 s (torusGridGaussian q 0 α)).map
          (fun X i => Prod.map id (roundGridToMod q 0) (X i)) := by
    rw [← PMF.pi_map]
    simp_rw [map_roundGridToMod_zero_torusGridLWESample]
  rw [hpi, bind_discretizeTorusSamples (F := fun samps => ProbComp.eval (W samps))]
  rfl

end Lemma43Adapter

/-! ### 4. Boundary and Non-Vacuity Witnesses (`n = 0`, `g = 0`, `q = 2`) -/

-- Concrete `g = 0` and `q = 2` executable witnesses for `discretizeTorusSamples` and
-- `shiftTorusGridSamples` (verifying `g = 0` is the exact identity modulo `q` and `q = 2, g = 1`
-- handles tie wrap-around).
private example :
    discretizeTorusSamples 2 0 [([1, 0], 1), ([0, 1], 0)] = [([1, 0], 1), ([0, 1], 0)] ∧
    discretizeTorusSamples 2 1 [([1], 3), ([1], 1)] = [([1], 0), ([1], 1)] ∧
    shiftTorusGridSamples 2 0 [1, 1] [([1, 1], 1)] = [([1, 1], 1)] ∧
    shiftTorusGridSamples 2 1 [1] [([1], 1)] = [([1], 3)] := by
  decide

-- `n = 0` (`Fin 0`) boundary witness: empty-secret sample lists pass through
-- `shiftTorusGridSamples` and `discretizeTorusSamples` unchanged at `g = 0`.
private example :
    shiftTorusGridSamples 2 0 [] [([], 1)] = [([], 1)] ∧
    discretizeTorusSamples 2 0 [([], 1)] = [([], 1)] := by
  decide

-- Non-trivial `IsPPTOn` witness exercising `discretizeTorusSolver` and `rerandomizeTorusLWESolver`
-- on a concrete solver that reads its input samples.
private example :
    IsPPTOn (encProd (encProd encUnary (encProd encNat encUnary)) encLWESamples) (encList encIntBin)
      (fun p =>
        let n := p.1.1
        let q := p.1.2.1
        let g := p.1.2.2
        rerandomizeTorusLWESolver n q g (g + 2)
          (discretizeTorusSolver q g fun samples =>
            pure ((samples.headD ([], 0)).1.map Int.ofNat)) p.2) := by
  have hW : IsPPTOn
      (encProd (encProd encUnary (encProd encNat encUnary)) encLWESamples) (encList encIntBin)
      (fun p => pure ((p.2.headD ([], 0)).1.map Int.ofNat)) := by
    have hdet : ComputableInPolyTime
        (fun p : (ℕ × ℕ × ℕ) × List (List ℕ × ℕ) => (p.2.headD ([], 0)).1.map Int.ofNat)
        (encProd (encProd encUnary (encProd encNat encUnary)) encLWESamples)
        (encList encIntBin) := by
      have hhead : ComputableInPolyTime
          (fun p : (ℕ × ℕ × ℕ) × List (List ℕ × ℕ) => (p.2.getD 0 ([], 0)).1)
          (encProd (encProd encUnary (encProd encNat encUnary)) encLWESamples)
          (encList encNat) := by
        realize_ppt
      have heq :
          (fun p : (ℕ × ℕ × ℕ) × List (List ℕ × ℕ) => (p.2.headD ([], 0)).1.map Int.ofNat) =
          fun p => (p.2.getD 0 ([], 0)).1.map Int.ofNat := by
        funext ⟨_, l⟩
        cases l <;> rfl
      rw [heq]
      exact mapWithInput hhead (intBin_natCast.comp (ComputableInPolyTime.snd _ encNat))
    exact hdet.isPPTOn
  let encCtx : (ℕ × ℕ × ℕ) ↪ List Bool := encProd encUnary (encProd encNat encUnary)
  have hn : ComputableInPolyTime (fun c : ℕ × ℕ × ℕ => c.1) encCtx encUnary :=
    ComputableInPolyTime.fst _ _
  have hq : ComputableInPolyTime (fun c : ℕ × ℕ × ℕ => c.2.1) encCtx encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hg : ComputableInPolyTime (fun c : ℕ × ℕ × ℕ => c.2.2) encCtx encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hw : ComputableInPolyTime (fun c : ℕ × ℕ × ℕ => c.2.2 + 2) encCtx encUnary :=
    unary_add' hg (const 2)
  have hdisc : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => discretizeTorusSolver p.1.2.1 p.1.2.2
        (fun s => pure ((s.headD ([], 0)).1.map Int.ofNat)) p.2) :=
    isPPTOn_discretizeTorusSolver (encCtx := encCtx)
      (W := fun _ s => pure ((s.headD ([], 0)).1.map Int.ofNat)) hq hg hW
  exact isPPTOn_rerandomizeTorusLWESolver (encCtx := encCtx)
    (W := fun c => discretizeTorusSolver c.2.1 c.2.2
      (fun s => pure ((s.headD ([], 0)).1.map Int.ofNat))) hn hq hg hw hdisc

-- Exact `gammaSq = 0` noise-addition boundary witness (exercising `q = 0`, without `[NeZero q]`)
-- and exact `g = 0` `discretizeTorusSolver` witness at `q = 2`.
private example (X : Fin 1 → (Fin 1 → ZMod 0) × ZMod (0 * 2 ^ 0)) :
    ProbComp.eval (addTorusGridNoiseSamples 0 0 0 1 1 8 1
        (List.ofFn fun i => torusGridSampleToList (X i))) =
      PMF.pure (List.ofFn fun i => torusGridSampleToList (X i)) :=
  eval_addTorusGridNoiseSamples_of_nonpos le_rfl 1 1 8 1 X

private example (s : Fin 1 → ZMod 2) (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
    ((PMF.pi fun _ : Fin 2 =>
        torusGridLWESample 2 0 s (torusGridGaussian 2 0 (1 / 2))).bind fun X =>
      ProbComp.eval (discretizeTorusSolver 2 0 W
        (List.ofFn fun i => torusGridSampleToList (X i)))) =
    ((PMF.pi fun _ : Fin 2 => discreteLWESample 2 s (roundedGaussian 2 (1 / 2))).bind fun X =>
      ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))) :=
  succProb_discretizeTorusSolver_zero_eq s (1 / 2) W

-- Concrete non-vacuity evaluation of the Lemma 4.3 loss at `q = 2, g = 10, m = 4, α = 1 / 2`:
-- the subtracted error is `< 1 / 50 < 1`.
private example :
    (4 : ℝ) * (1 / (2 : ℝ) ^ (10 : ℕ) + 3 / (((2 * 2 ^ (10 : ℕ) : ℕ) : ℝ) * (1 / 2 : ℝ))) <
      1 / 50 := by
  norm_num

end Cslib.Crypto
