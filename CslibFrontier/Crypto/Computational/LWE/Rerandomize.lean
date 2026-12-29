/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.LWE.TorusGrid
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.Finiteness
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Wire Encodings and Strict-PPT Secret Rerandomization for Discrete and Fine-Grid Torus LWE

Shared low-fan-out LWE sample wire encodings (`encLWESample`, `encLWESamples`, `lweSampleToList`,
`torusGridSampleToList`) and strict-PPT worst-case-to-average-case secret rerandomization
(`shiftTorusGridSamples`, `rerandomizeTorusLWESolver`) on `(Fin n → ZMod q) × ZMod (q * 2 ^ g)`
for arbitrary modulus `q ≥ 1` and fine-grid depth `g : ℕ`, together with the `g = 0` discrete-LWE
specializations (`shiftLWESamples`, `rerandomizeLWESolver`) used by `BDDFromLWE`.

## Main definitions

* `Cslib.Crypto.encLWESample`, `Cslib.Crypto.encLWESamples`: framed binary encodings for single
  and batched LWE samples `List ℕ × ℕ`.
* `Cslib.Crypto.lweSampleToList`, `Cslib.Crypto.torusGridSampleToList`: canonical
  least-nonnegative residue list conversions for discrete (`ZMod q`) and fine-grid torus
  (`ZMod (q * 2 ^ g)`) LWE samples.
* `Cslib.Crypto.shiftTorusGridSamples`, `Cslib.Crypto.rerandomizeTorusLWESolver`: exact-shift
  secret rerandomization on `ZMod (q * 2 ^ g)` for arbitrary modulus `q` and grid depth `g`.
* `Cslib.Crypto.shiftLWESamples`, `Cslib.Crypto.rerandomizeLWESolver`: `g = 0` specializations
  for discrete LWE on `ZMod q`.

## Main results

* `Cslib.Crypto.computableInPolyTime_shiftTorusGridSamples`,
  `Cslib.Crypto.isPPTOn_rerandomizeTorusLWESolver`,
  `Cslib.Crypto.isPPTOn_rerandomizeLWESolver`: unconditional strict-PPT certificates with unary
  `n`, `g`, `width` and binary modulus `q`.
* `Cslib.Crypto.shiftTorusGridSamples_ofFn`,
  `Cslib.Crypto.succProb_rerandomizeTorusLWESolver_ge`,
  `Cslib.Crypto.succProb_rerandomizeLWESolver_ge`: exact wire compatibility and worst-case-to-
  average-case recovery bounds with sampling loss `n * q / 2 ^ width`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  author's version of May 2, 2009 (`https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), §2 and §4.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.LWE.TorusGrid Cslib.Probability Cslib.ProbComp
open ProbabilityTheory
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal
open scoped Cslib.Crypto.LWE.TorusGrid

/-! ### 1. Wire Encodings and Canonical Sample List Conversions -/

section WireEncodings

/-- Framed binary encoding of one LWE sample `(a, b) : List ℕ × ℕ`: a framed list of binary
natural residues `a` followed by a binary natural residue `b`. -/
abbrev encLWESample : List ℕ × ℕ ↪ List Bool :=
  encProd (encList encNat) encNat

/-- Framed binary encoding of a list of LWE samples `List (List ℕ × ℕ)`. -/
abbrev encLWESamples : List (List ℕ × ℕ) ↪ List Bool :=
  encList encLWESample

/-- Convert a typed discrete LWE sample `(a, b) : (Fin n → ZMod q) × ZMod q` to canonical least
nonnegative residue lists `(List.ofFn (fun j => (a j).val), b.val)`. -/
@[expose] def lweSampleToList {n q : ℕ} (p : (Fin n → ZMod q) × ZMod q) : List ℕ × ℕ :=
  (List.ofFn fun j => (p.1 j).val, p.2.val)

/-- Convert a typed fine-grid torus LWE sample `(a, b) : (Fin n → ZMod q) × ZMod (q * 2 ^ g)` to
canonical least-nonnegative residue lists `(List.ofFn (fun j => (a j).val), b.val)`. -/
@[expose] def torusGridSampleToList {n q g : ℕ}
    (p : (Fin n → ZMod q) × ZMod (q * 2 ^ g)) : List ℕ × ℕ :=
  (List.ofFn fun j => (p.1 j).val, p.2.val)

/-- First projection of `torusGridSampleToList`. -/
@[simp, scoped grind =]
theorem fst_torusGridSampleToList {n q g : ℕ}
    (p : (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
    (torusGridSampleToList p).1 = List.ofFn fun j => (p.1 j).val :=
  rfl

/-- Second projection of `torusGridSampleToList`. -/
@[simp, scoped grind =]
theorem snd_torusGridSampleToList {n q g : ℕ}
    (p : (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
    (torusGridSampleToList p).2 = p.2.val :=
  rfl

/-- Lifting a discrete LWE sample `(a, b)` to depth `g = 0` via `liftToGrid q 0` preserves its
canonical residue-list representation identically. -/
@[simp, scoped grind =]
theorem torusGridSampleToList_liftToGrid_zero {n q : ℕ} (p : (Fin n → ZMod q) × ZMod q) :
    torusGridSampleToList (p.1, liftToGrid q 0 p.2) = lweSampleToList p := by
  simp only [torusGridSampleToList, lweSampleToList, val_liftToGrid, pow_zero, mul_one]

end WireEncodings

/-! ### 2. Strict-PPT Exact Secret Rerandomization (`rerandomizeTorusLWESolver`, `g = 0` Bridge) -/

section Rerandomization

/-- Exact secret-shift transform on encoded fine-grid torus samples: maps each `(a, b)` to
`(a, (b + (∑ j, a_j * u_j) * 2 ^ g) % (q * 2 ^ g))`. -/
@[expose] def shiftTorusGridSamples (q g : ℕ) (u : List ℕ) (samples : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) :=
  let scale := 2 ^ g
  let M := q * scale
  samples.map fun p =>
    let dot := ((List.range p.1.length).map fun j => p.1.getD j 0 * u.getD j 0).sum
    (p.1, (p.2 + dot * scale) % M)

/-- Shift each discrete LWE sample `(a, b)` in `samples` to `(a, (b + ∑ j, a_j * u_j) % q)`
(the `g = 0` specialization of `shiftTorusGridSamples`). -/
@[expose] def shiftLWESamples (q : ℕ) (u : List ℕ) (samples : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) :=
  shiftTorusGridSamples q 0 u samples

/-- Worst-case-to-average-case fine-grid torus search-LWE wrapper for arbitrary modulus `q`: draws
`n` approximately uniform residues `u` via `ProbComp.sampleModNat width q`, calls `W` on
`shiftTorusGridSamples q g u samples`, and subtracts `u` coordinatewise from the guess. -/
noncomputable def rerandomizeTorusLWESolver (n q g width : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (samples : List (List ℕ × ℕ)) :
    ProbComp (List ℤ) := do
  let u ← OracleComp.replicate n (ProbComp.sampleModNat width q)
  let guess ← W (shiftTorusGridSamples q g u samples)
  return (List.range n).map fun j => guess.getD j 0 - (u.getD j 0 : ℤ)

/-- `PMF` semantics of `rerandomizeTorusLWESolver`. -/
theorem eval_rerandomizeTorusLWESolver (n q g width : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (samples : List (List ℕ × ℕ)) :
    ProbComp.eval (rerandomizeTorusLWESolver n q g width W samples) =
      (ProbComp.eval (OracleComp.replicate n (ProbComp.sampleModNat width q))).bind fun u =>
        (ProbComp.eval (W (shiftTorusGridSamples q g u samples))).map fun guess =>
          (List.range n).map fun j => guess.getD j 0 - (u.getD j 0 : ℤ) := by
  simp [rerandomizeTorusLWESolver, PMF.map]

/-- Worst-case-to-average-case search-LWE wrapper for arbitrary modulus `q`: the `g = 0`
specialization of `rerandomizeTorusLWESolver`, sampling `n` approximately uniform residues `u`
via `ProbComp.sampleModNat width q`, running `W` on `shiftLWESamples q u samples`, and
subtracting `u` coordinatewise from the returned vector. -/
noncomputable def rerandomizeLWESolver (n q width : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (samples : List (List ℕ × ℕ)) :
    ProbComp (List ℤ) :=
  rerandomizeTorusLWESolver n q 0 width W samples

section RerandPPT

attribute [local irreducible] encIntBin encNat encUnary

/-- Polynomial-time certificate for `shiftTorusGridSamples` with binary `q` and unary `g`. -/
@[fun_prop]
theorem computableInPolyTime_shiftTorusGridSamples {α : Type} {encIn : α ↪ List Bool}
    {q g : α → ℕ} {u : α → List ℕ} {samples : α → List (List ℕ × ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hsamples : ComputableInPolyTime samples encIn encLWESamples) :
    ComputableInPolyTime (fun a => shiftTorusGridSamples (q a) (g a) (u a) (samples a))
      encIn encLWESamples := by
  have hscale : ComputableInPolyTime (fun a => 2 ^ g a) encIn encNat := binary_two_pow.comp hg
  realize_ppt [shiftTorusGridSamples]

private theorem computableInPolyTime_unshiftGuess {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {u : α → List ℕ} {guess : α → List ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hguess : ComputableInPolyTime guess encIn (encList encIntBin)) :
    ComputableInPolyTime
      (fun a => (List.range (n a)).map fun j => (guess a).getD j 0 - ((u a).getD j 0 : ℤ))
      encIn (encList encIntBin) := by
  realize_ppt

/-- Unconditional strict-PPT certificate for `rerandomizeTorusLWESolver` with unary `n`, `g`,
`width` and binary modulus `q`. -/
@[program_certificate]
theorem isPPTOn_rerandomizeTorusLWESolver {α : Type} {encCtx : α ↪ List Bool}
    {n q g width : α → ℕ} {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hn : ComputableInPolyTime n encCtx encUnary)
    (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary)
    (hwidth : ComputableInPolyTime width encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => rerandomizeTorusLWESolver (n p.1) (q p.1) (g p.1) (width p.1) (W p.1) p.2) := by
  have hshift : ComputableInPolyTime
      (fun p : (α × List (List ℕ × ℕ)) × List ℕ =>
        (p.1.1, shiftTorusGridSamples (q p.1.1) (g p.1.1) p.2 p.1.2))
      (encProd (encProd encCtx encLWESamples) (encList encNat))
      (encProd encCtx encLWESamples) := by
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun p : ((α × List (List ℕ × ℕ)) × List ℕ) × List ℤ =>
        (List.range (n p.1.1.1)).map fun j => p.2.getD j 0 - (p.1.2.getD j 0 : ℤ))
      (encProd (encProd (encProd encCtx encLWESamples) (encList encNat)) (encList encIntBin))
      (encList encIntBin) :=
    computableInPolyTime_unshiftGuess
      (hn.comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  exact ((isPPTOn_sampleModNat (by realize_ppt) (by realize_ppt)).replicate
    (by realize_ppt)).bind_with ((hW.preprocess hshift).bind_with hpost.isPPTOn)

/-- Unconditional strict-PPT certificate for `rerandomizeLWESolver` with unary `n, width` and
binary modulus `q`. -/
@[program_certificate]
theorem isPPTOn_rerandomizeLWESolver {α : Type} {encCtx : α ↪ List Bool}
    {n q width : α → ℕ} {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hn : ComputableInPolyTime n encCtx encUnary)
    (hq : ComputableInPolyTime q encCtx encNat)
    (hwidth : ComputableInPolyTime width encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => rerandomizeLWESolver (n p.1) (q p.1) (width p.1) (W p.1) p.2) :=
  isPPTOn_rerandomizeTorusLWESolver hn hq (const 0) hwidth hW

end RerandPPT

/-- Exact compatibility between `shiftTorusGridSamples` and typed `shiftTorusGridSample`. -/
theorem shiftTorusGridSamples_ofFn {n m q g : ℕ} [NeZero q]
    (u : Fin n → ZMod q) (X : Fin m → (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
    shiftTorusGridSamples q g (List.ofFn fun j => (u j).val)
        (List.ofFn fun i => torusGridSampleToList (X i)) =
      List.ofFn fun i => torusGridSampleToList (shiftTorusGridSample q g u (X i)) := by
  rw [shiftTorusGridSamples, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => Prod.ext rfl ?_)
  dsimp only [Function.comp_apply, torusGridSampleToList, shiftTorusGridSample]
  rw [← ZMod.val_natCast (n := q * 2 ^ g), Nat.cast_add, ZMod.natCast_zmod_val,
    liftToGrid_dotProduct, List.length_ofFn, List.sum_map_range]
  congr 3
  refine congrArg (· * 2 ^ g) (Finset.sum_congr rfl fun x _ => ?_)
  rw [List.getD_ofFn_eq_dite, List.getD_ofFn_eq_dite, dite_eq_left x.isLt, dite_eq_left x.isLt]

private theorem exact_torusRerand_succProb_le {n m q g : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF (ZMod (q * 2 ^ g)))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
    ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
      (PMF.pi fun _ : Fin m => torusGridLWESample q g s' χ).bind fun X =>
        (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
          decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true ≤
    ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun u =>
      (PMF.pi fun _ : Fin m => torusGridLWESample q g s χ).bind fun X =>
        ((ProbComp.eval (W (shiftTorusGridSamples q g (List.ofFn fun j => (u j).val)
          (List.ofFn fun i => torusGridSampleToList (X i))))).map fun guess =>
            List.ofFn fun j : Fin n => guess.getD j.val 0 - ((u j).val : ℤ))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j} := by
  have hrelabel :
      ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun u =>
        (PMF.pi fun _ : Fin m => torusGridLWESample q g (s + u) χ).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j + u j)) =
      ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => torusGridLWESample q g s' χ).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) := by
    relabel_uniform (Equiv.addLeft s) with u
  rw [← hrelabel, PMF.toOuterMeasure_bind_apply, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun u => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← map_shiftTorusGridSample_pi g m s u χ, PMF.bind_map, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun X => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [shiftTorusGridSamples_ofFn u X, Function.comp_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun guess hguess j => ?_
  have hg : ∀ k : Fin n, (guess.getD k.val 0 : ZMod q) = s k + u k :=
    decide_eq_true_eq.mp hguess.1
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, j.isLt]), List.getElem_ofFn,
    Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hg j, add_sub_cancel_right]

/-- Concrete worst-case-to-average-case fine-grid torus search-LWE bound for arbitrary modulus
`q ≥ 1` and arbitrary success threshold `p_succ` (covering both `1 / poly` and `1 - δ` solvers):
if `W` recovers a uniform secret `s'` from `m` samples of `torusGridLWESample q g s' χ` with
probability at least `p_succ`, then `rerandomizeTorusLWESolver n q g width W` recovers every fixed
secret `s` with probability at least `p_succ - n * q / 2 ^ width`. -/
theorem succProb_rerandomizeTorusLWESolver_ge {n m q g width : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF (ZMod (q * 2 ^ g))) {p_succ : ℝ}
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : p_succ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => torusGridLWESample q g s' χ).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    p_succ - (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width ≤
      (((PMF.pi fun _ : Fin m => torusGridLWESample q g s χ).bind fun X =>
        ProbComp.eval (rerandomizeTorusLWESolver n q g width W
          (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal := by
  let ev : Set (List ℤ) := {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}
  have hcont_eq (u : Fin n → ZMod q) :
      ((PMF.pi fun _ : Fin m => torusGridLWESample q g s χ).bind fun X =>
        (ProbComp.eval (W (shiftTorusGridSamples q g (List.ofFn fun k => (u k).val)
          (List.ofFn fun i => torusGridSampleToList (X i))))).map fun guess =>
            (List.range n).map fun j =>
              guess.getD j 0 - ((List.ofFn fun k => (u k).val).getD j 0 : ℤ)) =
      ((PMF.pi fun _ : Fin m => torusGridLWESample q g s χ).bind fun X =>
        (ProbComp.eval (W (shiftTorusGridSamples q g (List.ofFn fun k => (u k).val)
          (List.ofFn fun i => torusGridSampleToList (X i))))).map fun guess =>
            List.ofFn fun j : Fin n => guess.getD j.val 0 - ((u j).val : ℤ)) :=
    congrArg _ (funext fun X => congrArg (PMF.map · _) (funext fun guess =>
      List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
        fun j hj _ => by
          have hjn : j < n := by simpa only [List.length_map, List.length_range] using hj
          rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_ofFn_eq_dite,
            dite_eq_left hjn]))
  have hbound : ((n : ℝ≥0∞) * (q : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ width =
      ENNReal.ofReal ((n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
  have hclose := ((closeTo_replicate_sampleModIndex n width q).bind_left fun u =>
    (PMF.pi fun _ : Fin m => torusGridLWESample q g s χ).bind fun X =>
      (ProbComp.eval (W (shiftTorusGridSamples q g u
        (List.ofFn fun i => torusGridSampleToList (X i))))).map fun guess =>
          (List.range n).map fun j => guess.getD j 0 - (u.getD j 0 : ℤ)).mono (le_of_eq hbound)
  have hdiff := hclose.abs_toReal_sub_le (by positivity) ev
  rw [PMF.bind_map] at hdiff
  simp_rw [Function.comp_def, hcont_eq] at hdiff
  have hexact := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (exact_torusRerand_succProb_le (m := m) s χ W)
  simp only [rerandomizeTorusLWESolver, ProbComp.eval_bind, ProbComp.eval_pure,
    ← sampleModIndex_eq_sampleModNat width (NeZero.pos q)]
  rw [PMF.bind_comm]
  simp only [PMF.map, Function.comp_def] at hdiff hexact hW
  linarith [(abs_le.mp hdiff).2]

private theorem pi_torusGridLWESample_zero_bind {n m q : ℕ} [NeZero q] {β : Type}
    (s : Fin n → ZMod q) (χ : PMF (ZMod q)) (F : List (List ℕ × ℕ) → PMF β) :
    ((PMF.pi fun _ : Fin m => torusGridLWESample q 0 s (χ.map (liftToGrid q 0))).bind fun X =>
        F (List.ofFn fun i => torusGridSampleToList (X i))) =
      (PMF.pi fun _ : Fin m => discreteLWESample q s χ).bind fun X =>
        F (List.ofFn fun i => lweSampleToList (X i)) := by
  have hpi : (PMF.pi fun _ : Fin m => torusGridLWESample q 0 s (χ.map (liftToGrid q 0))) =
      (PMF.pi fun _ : Fin m => discreteLWESample q s χ).map
        (fun X i => Prod.map id (liftToGrid q 0) (X i)) := by
    rw [← PMF.pi_map]
    simp_rw [map_liftToGrid_discreteLWESample]
  rw [hpi, PMF.bind_map]
  refine congrArg _ (funext fun X => congrArg F (congrArg List.ofFn (funext fun i => ?_)))
  exact torusGridSampleToList_liftToGrid_zero (X i)

/-- Concrete worst-case-to-average-case search-LWE bound for arbitrary modulus `q ≥ 1`: if `W`
recovers a uniform secret `s' ← (Fin n → ZMod q)` from `m` independent `discreteLWESample q s' χ`
samples with probability at least `1 - δ_lwe`, then `rerandomizeLWESolver n q width W` recovers
every fixed secret `s` with probability at least `1 - (δ_lwe + n * q / 2 ^ width)`. -/
theorem succProb_rerandomizeLWESolver_ge {n m q width : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF (ZMod q)) {δ_lwe : ℝ}
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : 1 - δ_lwe ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s' χ).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    1 - (δ_lwe + (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width) ≤
      (((PMF.pi fun _ : Fin m => discreteLWESample q s χ).bind fun X =>
        ProbComp.eval (rerandomizeLWESolver n q width W
          (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal := by
  have hW' : 1 - δ_lwe ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => torusGridLWESample q 0 s' (χ.map (liftToGrid q 0))).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal := by
    have hbind :
        ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
          (PMF.pi fun _ : Fin m => torusGridLWESample q 0 s' (χ.map (liftToGrid q 0))).bind fun X =>
            (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
              decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) =
        ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
          (PMF.pi fun _ : Fin m => discreteLWESample q s' χ).bind fun X =>
            (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
              decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) :=
      congrArg _ (funext fun s' => pi_torusGridLWESample_zero_bind s' χ
        (fun samps => (ProbComp.eval (W samps)).map fun raw =>
          decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)))
    rwa [hbind]
  have h := succProb_rerandomizeTorusLWESolver_ge (g := 0) (width := width) s
    (χ.map (liftToGrid q 0)) W hW'
  rw [pi_torusGridLWESample_zero_bind (F := fun samps =>
    ProbComp.eval (rerandomizeTorusLWESolver n q 0 width W samps))] at h
  simpa only [rerandomizeLWESolver, sub_sub] using h

end Rerandomization

/-! ### 3. Boundary Witnesses (`n = 0`, `g = 0`, `q = 2`) -/

private example :
    shiftTorusGridSamples 2 0 [1, 1] [([1, 1], 1)] = [([1, 1], 1)] ∧
    shiftTorusGridSamples 2 1 [1] [([1], 1)] = [([1], 3)] ∧
    shiftLWESamples 2 [1, 1] [([1, 1], 1)] = [([1, 1], 1)] ∧
    shiftTorusGridSamples 2 0 [] [([], 1)] = [([], 1)] := by
  decide

end Cslib.Crypto
