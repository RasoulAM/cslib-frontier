/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.LWE.Rerandomize
public import CslibFrontier.Crypto.Computational.LWE.TorusGrid
public import CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE
public import CslibFrontier.Crypto.Computational.Lattice.RegevTorusSampler
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Probability.Product

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.FixedPointExp
import CslibFrontier.Computability.PolyTime.FixedPointTrig
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.Lattice.DualAttack
import CslibFrontier.Foundations.Analysis.Fourier.Product
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Regev Lemma 3.6 LWE Verification and Search-LWE Amplification on Fine-Grid Torus Samples

Formalizes two core classical building blocks for Regev's worst-case to average-case LWE
reduction (after [Regev2009]) on the fine-grid torus sample space
`(Fin n → ZMod q) × ZMod (q * 2 ^ g)` of `CslibFrontier.Crypto.Computational.LWE.TorusGrid`:

1. **Regev Lemma 3.6 LWE Verification (`verifyTorusLWE`, [Regev2009], §3.2.1, pp. 20-21):**
   Given a candidate secret `cand : List ℤ` and a batch of fine-grid torus samples `(a_i, b_i)`,
   `torusSampleCos` computes the canonical grid residual `bRes = (b_i - ⟨a_i, cand⟩ * 2 ^ g) mod M`
   (with `M = q * 2 ^ g`), forms the fixed-point radian numerator
   `angleNum = (2 * bRes * piApprox prec) / M ≤ 8 * 2 ^ prec` using
   `Cslib.FixedPointExp.piApprox`, and evaluates `Cslib.FixedPointTrig.fixedCos prec angleNum`
   within total cosine error `4 * 2 ^ (-prec)`. `verifyTorusLWECheck` / `verifyTorusLWE` accepts
   iff the empirical average strictly exceeds `0.02 = 1 / 50`.
   * **Completeness (`s' = s`, all `β ^ 2 ≤ 1`, `512 ≤ q * 2 ^ g`, `10 ≤ prec`):** Reusing
     `Cslib.Crypto.integral_cos_inner_gaussianWeight` (from `DualAttack.lean`, via
     `charFun_gaussianReal`) gives `E[cos(2π y)] = exp(-π β²) ≥ exp(-π) ≥ 1 / 24`, so Hoeffding
     concentration bounds the false-negative probability by `exp(-m / 20000)`.
   * **Soundness (`s' ≠ s`, arbitrary `q ≥ 2`, arbitrary `g : ℕ`, arbitrary error law `χ`,
     `9 ≤ prec`):** Direct finite additive character-sum vanishing
     `∑_{a ∈ (Fin n → ZMod q)} exp(2πi ⟨a, s - s'⟩ / q) = 0` holds for every modulus `q ≥ 2`
     (prime or composite, including `q = 2` and non-coprime coordinate differences), giving ideal
     cosine expectation `0` and Hoeffding false-positive probability at most `exp(-m / 20000)`.

2. **Search-LWE Amplification (`amplifyTorusLWESolver`, `1 / poly` to `1 - 2 ^ (-t)`):**
   Composes `rerandomizeTorusLWESolver` (from
   `CslibFrontier/Crypto/Computational/LWE/Rerandomize.lean`) across `trials` disjoint
   `m`-sample blocks with `verifyTorusLWECheck` on `mVer` fresh independent verification samples,
   selecting the first passing candidate. This amplifies any `1 / p`-success uniform-secret
   search-LWE solver (either on fine-grid torus samples `torusGridLWESample`, on discretized
   rounded samples `discreteLWESample` via Regev Lemma 4.3 `discretizeTorusSolver`, or on
   prime-modulus word encodings `PrimeLWE.searchGame` via `wordSolverToListSolver`) into an
   all-secret `1 - (1 / 2) ^ t` strict-PPT fine-grid torus search-LWE solver.

## Main definitions

* `Cslib.Crypto.torusSampleCos`: fixed-point cosine score `2 ^ prec * cos(2π bRes / (q * 2 ^ g))`
  using `Cslib.FixedPointExp.piApprox` and `Cslib.FixedPointTrig.fixedCos`.
* `Cslib.Crypto.verifyTorusLWECheck`, `Cslib.Crypto.verifyTorusLWE`: deterministic and
  `ProbComp Bool` Regev Lemma 3.6 candidate-secret verifiers (threshold `1 / 50 = 0.02`).
* `Cslib.Crypto.amplifyTorusLWESolver`: strict-PPT search-LWE amplifier combining
  `rerandomizeTorusLWESolver` over `trials` disjoint blocks with `verifyTorusLWECheck`.
* `Cslib.Crypto.ampRerandWidth`, `Cslib.Crypto.ampTrials`, `Cslib.Crypto.ampVerSamples`,
  `Cslib.Crypto.ampDiscretizeDepth`: polynomial-size parameter schedules achieving all-secret
  recovery probability at least `1 - (1 / 2) ^ t` from a `1 / p`-success solver.

## Main results

* `Cslib.Crypto.natAbs_torusSampleCos_le`, `Cslib.Crypto.abs_torusSampleCos_div_le_one`,
  `Cslib.Crypto.abs_torusSampleCos_div_sub_cos_le`: range and `4 * 2 ^ (-prec)` cosine accuracy
  bounds for `torusSampleCos`.
* `Cslib.Crypto.computableInPolyTime_torusSampleCos`,
  `Cslib.Crypto.computableInPolyTime_verifyTorusLWECheck`,
  `Cslib.Crypto.isPPTOn_verifyTorusLWE`: polynomial-time and unconditional strict-PPT certificates
  for Regev Lemma 3.6 verification.
* `Cslib.Crypto.abs_sum_torusGridGaussian_cos_sub_exp_le`,
  `Cslib.Crypto.sum_torusGridLWESample_cos_eq_zero`: completeness cosine expectation
  `exp(-π β²) ± π / (q * 2 ^ g)` and exact wrong-secret vanishing for all `q ≥ 2` and all `χ`.
* `Cslib.Crypto.verifyTorusLWE_soundness`, `Cslib.Crypto.verifyTorusLWE_completeness`:
  concrete exponential `exp(-m / 20000)` soundness and completeness bounds for Regev Lemma 3.6.
* `Cslib.Crypto.computableInPolyTime_ampRerandWidth`,
  `Cslib.Crypto.computableInPolyTime_ampTrials`,
  `Cslib.Crypto.computableInPolyTime_ampVerSamples`,
  `Cslib.Crypto.computableInPolyTime_ampDiscretizeDepth`,
  `Cslib.Crypto.isPPTOn_amplifyTorusLWESolver`: polynomial-time schedule certificates and
  unconditional strict-PPT certificate for `amplifyTorusLWESolver`.
* `Cslib.Crypto.eval_amplifyTorusLWESolver_pi`,
  `Cslib.Crypto.succProb_amplifyTorusLWESolver_ge`,
  `Cslib.Crypto.succProb_amplifyTorusLWESolver_exp_ge`,
  `Cslib.Crypto.discretizeLoss_le_of_ampDiscretizeDepth`,
  `Cslib.Crypto.succProb_amplifyTorusLWESolver_discretize_exp_ge`,
  `Cslib.Crypto.succProb_amplifyTorusLWESolver_primeSearchGame_exp_ge`: finite-parameter and
  `1 / p`-to-`1 - (1 / 2) ^ t` all-secret amplification bounds for fine-grid torus, discrete
  rounded (`Ψ̄_α`), and `PrimeLWE.searchGame` search-LWE solvers.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  author's version of May 2, 2009 (`https://cims.nyu.edu/~regev/papers/qcrypto.pdf`): §2 (p. 13,
  finite-precision real approximation; p. 15, `solves LWE`), Lemma 3.6 (pp. 20-21, verifying LWE),
  and Lemma 4.3 (p. 31, discrete-to-continuous reduction).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.LWE.TorusGrid Cslib.Probability Cslib.Probability.PMF Cslib.ProbComp
open MeasureTheory ProbabilityTheory
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open scoped Cslib.Crypto.LWE.TorusGrid

/-! ### 1. Fixed-Point Cosine Scorer and Regev Lemma 3.6 Verifier -/

section VerifierDefs

/-- Fixed-point cosine score approximating
`2 ^ prec * cos(2π (b - ⟨a, cand⟩ * 2 ^ g) / (q * 2 ^ g))` using `Cslib.FixedPointExp.piApprox` and
`Cslib.FixedPointTrig.fixedCos` (after [Regev2009], Lemma 3.6, pp. 20-21). -/
def torusSampleCos (q g prec : ℕ) (cand : List ℤ) (sample : List ℕ × ℕ) : ℤ :=
  let scale := 2 ^ g
  let M := q * scale
  let dot := ((List.range sample.1.length).map fun j =>
    sample.1.getD j 0 * (cand.getD j 0 % (q : ℤ)).toNat).sum % q
  let bRes := (sample.2 % M + (M - (dot * scale) % M)) % M
  let angleNum := (2 * bRes * FixedPointExp.piApprox prec) / M
  FixedPointTrig.fixedCos prec angleNum

/-- Deterministic Regev Lemma 3.6 verification check ([Regev2009], Lemma 3.6, pp. 20-21): accepts
iff the fixed-point empirical average of `cos(2π y_i)` strictly exceeds `1 / 50 = 0.02`. -/
@[expose] def verifyTorusLWECheck (q g prec : ℕ) (cand : List ℤ)
    (samples : List (List ℕ × ℕ)) : Bool :=
  decide (((samples.length : ℤ) * ((2 ^ prec : ℕ) : ℤ)) <
    50 * (samples.map (torusSampleCos q g prec cand)).sum)

/-- Strict-PPT Regev Lemma 3.6 verification program (`ProbComp Bool` form of
`verifyTorusLWECheck`). -/
@[expose] def verifyTorusLWE (q g prec : ℕ) (cand : List ℤ)
    (samples : List (List ℕ × ℕ)) : ProbComp Bool :=
  pure (verifyTorusLWECheck q g prec cand samples)

/-- On an empty sample batch, `verifyTorusLWECheck` rejects. -/
@[simp, scoped grind =]
theorem verifyTorusLWECheck_nil (q g prec : ℕ) (cand : List ℤ) :
    verifyTorusLWECheck q g prec cand [] = false := by
  simp [verifyTorusLWECheck]

/-- Evaluating `verifyTorusLWE` yields the point mass on `verifyTorusLWECheck`. -/
@[simp, scoped grind =]
theorem eval_verifyTorusLWE (q g prec : ℕ) (cand : List ℤ) (samples : List (List ℕ × ℕ)) :
    ProbComp.eval (verifyTorusLWE q g prec cand samples) =
      PMF.pure (verifyTorusLWECheck q g prec cand samples) :=
  ProbComp.eval_pure _

/-- `torusSampleCos` always has magnitude at most `2 ^ prec` (for all `q, g, prec : ℕ`). -/
theorem natAbs_torusSampleCos_le (q g prec : ℕ) (cand : List ℤ) (sample : List ℕ × ℕ) :
    (torusSampleCos q g prec cand sample).natAbs ≤ 2 ^ prec :=
  FixedPointTrig.natAbs_fixedCos_le prec _

/-- Normalized fixed-point cosine scores lie in `[-1, 1]`. -/
theorem abs_torusSampleCos_div_le_one (q g prec : ℕ) (cand : List ℤ) (sample : List ℕ × ℕ) :
    |(torusSampleCos q g prec cand sample : ℝ) / (2 : ℝ) ^ prec| ≤ 1 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ prec := by positivity
  rw [abs_div, abs_of_pos h2, div_le_one h2, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast]
  exact_mod_cast natAbs_torusSampleCos_le q g prec cand sample

private theorem torusSampleCos_bRes_eq {n q g : ℕ} [NeZero q] (cand : List ℤ)
    (p : (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
    let scale := 2 ^ g
    let M := q * scale
    let s := torusGridSampleToList p
    let dot := ((List.range s.1.length).map fun j =>
      s.1.getD j 0 * (cand.getD j 0 % (q : ℤ)).toNat).sum % q
    (s.2 % M + (M - (dot * scale) % M)) % M =
      (p.2 - liftToGrid q g (∑ j : Fin n, p.1 j * (cand.getD j.val 0 : ZMod q))).val := by
  intro scale M s dot
  have hM : 0 < M := Nat.mul_pos (NeZero.pos q) (by positivity)
  have hdot_cast : ((dot : ℕ) : ZMod q) = ∑ j : Fin n, p.1 j * (cand.getD j.val 0 : ZMod q) := by
    dsimp only [dot, s, torusGridSampleToList]
    rw [ZMod.natCast_mod, List.length_ofFn, List.sum_map_range, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [List.getD_ofFn_eq_dite, dite_eq_left j.isLt, Nat.cast_mul, ZMod.natCast_zmod_val,
        ← ZMod.val_intCast (n := q), Int.toNat_natCast, ZMod.natCast_zmod_val]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ hM)]
  congr 1
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hM).le,
    ZMod.natCast_self, zero_sub, ZMod.natCast_mod, ← hdot_cast, liftToGrid_natCast,
    snd_torusGridSampleToList, ZMod.natCast_zmod_val, sub_eq_add_neg]

/-- Fixed-point cosine approximation error bound: on any canonical fine-grid sample
`torusGridSampleToList p`, `torusSampleCos q g prec cand (torusGridSampleToList p) / 2 ^ prec`
approximates `Real.cos (2π * (b - liftToGrid q g ⟨a, cand⟩).val / (q * 2 ^ g))` within
`4 * 2 ^ (-prec)`. -/
theorem abs_torusSampleCos_div_sub_cos_le {n q g prec : ℕ} [NeZero q] (cand : List ℤ)
    (p : (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
    |(torusSampleCos q g prec cand (torusGridSampleToList p) : ℝ) / (2 : ℝ) ^ prec -
        Real.cos (2 * Real.pi *
          ((p.2 - liftToGrid q g (∑ j : Fin n, p.1 j * (cand.getD j.val 0 : ZMod q))).val : ℝ) /
          ((q * 2 ^ g : ℕ) : ℝ))| ≤
      4 * (2 : ℝ) ^ (-(prec : ℤ)) := by
  let M : ℕ := q * 2 ^ g
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos q) (by positivity))
  have h2p : (0 : ℝ) < (2 : ℝ) ^ prec := by positivity
  set r : ZMod M := p.2 - liftToGrid q g (∑ j : Fin n, p.1 j * (cand.getD j.val 0 : ZMod q))
  set angleNum : ℕ := (2 * r.val * FixedPointExp.piApprox prec) / M
  have hcos_eq : torusSampleCos q g prec cand (torusGridSampleToList p) =
      FixedPointTrig.fixedCos prec angleNum := by
    have hbRes := torusSampleCos_bRes_eq (q := q) (g := g) cand p
    unfold torusSampleCos
    dsimp only at hbRes ⊢
    rw [hbRes]
  have hangle_le : angleNum ≤ 8 * 2 ^ prec := Nat.div_le_of_le_mul <| calc
    2 * r.val * FixedPointExp.piApprox prec ≤ 2 * M * (4 * 2 ^ prec) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (ZMod.val_lt r).le)
        (FixedPointExp.piApprox_le_four_mul prec)
    _ = M * (8 * 2 ^ prec) := by ring
  have h1 := FixedPointTrig.abs_fixedCos_div_sub_cos_le prec angleNum hangle_le
  have h2 := Real.abs_cos_sub_cos_le ((angleNum : ℝ) / (2 : ℝ) ^ prec)
    (2 * Real.pi * (r.val : ℝ) / (M : ℝ))
  have h3 := FixedPointExp.abs_cast_div_div_sub_le (2 * r.val * FixedPointExp.piApprox prec) M h2p
  have hQ : ((2 * r.val * FixedPointExp.piApprox prec : ℕ) : ℝ) / (M : ℝ) / (2 : ℝ) ^ prec -
      2 * Real.pi * (r.val : ℝ) / (M : ℝ) =
      (2 * (r.val : ℝ) / (M : ℝ)) *
        ((FixedPointExp.piApprox prec : ℝ) / (2 : ℝ) ^ prec - Real.pi) := by
    push_cast
    field_simp [hMR.ne', h2p.ne']
  have h4 : |((2 * r.val * FixedPointExp.piApprox prec : ℕ) : ℝ) / (M : ℝ) / (2 : ℝ) ^ prec -
      2 * Real.pi * (r.val : ℝ) / (M : ℝ)| ≤ 2 * (2 : ℝ) ^ (-(prec : ℤ)) := by
    rw [hQ, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ (FixedPointExp.abs_piApprox_div_sub_pi_le prec) (abs_nonneg _)
      (by norm_num)
    rw [mul_div_assoc, mul_le_iff_le_one_right two_pos, div_le_one hMR]
    exact_mod_cast (ZMod.val_lt r).le
  rw [zpow_neg, zpow_natCast] at h1 h4 ⊢
  rw [hcos_eq]
  have htri1 := abs_sub_le ((FixedPointTrig.fixedCos prec angleNum : ℝ) / (2 : ℝ) ^ prec)
    (Real.cos ((angleNum : ℝ) / (2 : ℝ) ^ prec)) (Real.cos (2 * Real.pi * (r.val : ℝ) / (M : ℝ)))
  have htri2 := abs_sub_le ((angleNum : ℝ) / (2 : ℝ) ^ prec)
    (((2 * r.val * FixedPointExp.piApprox prec : ℕ) : ℝ) / (M : ℝ) / (2 : ℝ) ^ prec)
    (2 * Real.pi * (r.val : ℝ) / (M : ℝ))
  linarith [one_div ((2 : ℝ) ^ prec)]

section VerifierPPT

attribute [local irreducible] encIntBin encNat encUnary

/-- Polynomial-time certificate for `torusSampleCos` with binary modulus `q`, unary grid depth `g`
and precision `prec`, binary signed candidate `cand`, and framed LWE sample `sample`. -/
@[fun_prop]
theorem computableInPolyTime_torusSampleCos {α : Type} {encIn : α ↪ List Bool}
    {q g prec : α → ℕ} {cand : α → List ℤ} {sample : α → List ℕ × ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hprec : ComputableInPolyTime prec encIn encUnary)
    (hcand : ComputableInPolyTime cand encIn (encList encIntBin))
    (hsample : ComputableInPolyTime sample encIn encLWESample) :
    ComputableInPolyTime
      (fun a => torusSampleCos (q a) (g a) (prec a) (cand a) (sample a))
      encIn encIntBin := by
  have hscale : ComputableInPolyTime (fun a => 2 ^ g a) encIn encNat := binary_two_pow.comp hg
  have hpi : ComputableInPolyTime (fun a => FixedPointExp.piApprox (prec a)) encIn encNat :=
    FixedPointExp.computableInPolyTime_piApprox.comp hprec
  have hangle : ComputableInPolyTime
      (fun a =>
        let scale := 2 ^ g a
        let M := q a * scale
        let dot := ((List.range (sample a).1.length).map fun j =>
          (sample a).1.getD j 0 * ((cand a).getD j 0 % (q a : ℤ)).toNat).sum % q a
        let bRes := ((sample a).2 % M + (M - (dot * scale) % M)) % M
        (2 * bRes * FixedPointExp.piApprox (prec a)) / M)
      encIn encNat := by
    realize_ppt
  exact (FixedPointTrig.computableInPolyTime_fixedCos.comp (hprec.prod hangle)).of_enc_eq
    fun _ => rfl

/-- Polynomial-time certificate for `verifyTorusLWECheck` with binary `q`, unary `g` and `prec`,
binary signed candidate `cand`, and framed sample list `samples`. -/
@[fun_prop]
theorem computableInPolyTime_verifyTorusLWECheck {α : Type} {encIn : α ↪ List Bool}
    {q g prec : α → ℕ} {cand : α → List ℤ} {samples : α → List (List ℕ × ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hprec : ComputableInPolyTime prec encIn encUnary)
    (hcand : ComputableInPolyTime cand encIn (encList encIntBin))
    (hsamples : ComputableInPolyTime samples encIn encLWESamples) :
    ComputableInPolyTime
      (fun a => verifyTorusLWECheck (q a) (g a) (prec a) (cand a) (samples a))
      encIn encBool := by
  have hscores : ComputableInPolyTime
      (fun a => (samples a).map (torusSampleCos (q a) (g a) (prec a) (cand a)))
      encIn (encList encIntBin) := by
    realize_ppt
  have hsum : ComputableInPolyTime
      (fun a => ((samples a).map (torusSampleCos (q a) (g a) (prec a) (cand a))).sum)
      encIn encIntBin :=
    intBin_sum.comp hscores
  have hlen : ComputableInPolyTime (fun a => ((samples a).length : ℤ)) encIn encIntBin :=
    intBin_natCast_unary.comp (length_list' hsamples)
  have h2p : ComputableInPolyTime (fun a => ((2 ^ prec a : ℕ) : ℤ)) encIn encIntBin :=
    intBin_natCast.comp (binary_two_pow.comp hprec)
  exact intBin_lt' (intBin_mul' hlen h2p) (intBin_mul' (const (50 : ℤ)) hsum)

/-- Unconditional strict-PPT certificate for Regev Lemma 3.6's `verifyTorusLWE` with binary
modulus `q`, unary grid depth `g` and precision `prec`, binary signed candidate `cand`, and framed
sample list `samples`. -/
@[program_certificate]
theorem isPPTOn_verifyTorusLWE {α : Type} {encIn : α ↪ List Bool}
    {q g prec : α → ℕ} {cand : α → List ℤ} {samples : α → List (List ℕ × ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hprec : ComputableInPolyTime prec encIn encUnary)
    (hcand : ComputableInPolyTime cand encIn (encList encIntBin))
    (hsamples : ComputableInPolyTime samples encIn encLWESamples) :
    IsPPTOn encIn encBool
      (fun a => verifyTorusLWE (q a) (g a) (prec a) (cand a) (samples a)) :=
  (computableInPolyTime_verifyTorusLWECheck hq hg hprec hcand hsamples).isPPTOn

end VerifierPPT

end VerifierDefs

/-! ### 2. Exact Cosine Expectations and Regev Lemma 3.6 Hoeffding Bounds -/

section Lemma36Bounds

/-- Real-line Gaussian cosine expectation `∫ cos(2π x) dN(0, β² / (2π)) = exp(-π β²)` for all
`β : ℝ`, reusing `Cslib.Crypto.integral_cos_inner_gaussianWeight` (`charFun_gaussianReal`). -/
private theorem integral_cos_two_pi_gaussianReal (β : ℝ) :
    ∫ x : ℝ, Real.cos (2 * Real.pi * x) ∂gaussianReal 0 ((β ^ 2 / (2 * Real.pi)).toNNReal) =
      Real.exp (-Real.pi * β ^ 2) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp [gaussianReal_zero_var]
  · set s : ℝ := |β|
    have hs : 0 < s := abs_pos.mpr hβ
    have hsSq : s ^ 2 = β ^ 2 := sq_abs β
    have hmap := gaussianWeight_withDensity_map_inner (E := ℝ) s hs (1 : ℝ)
    have hid : (fun x : ℝ => ⟪(1 : ℝ), x⟫) = id := funext fun x => by simp
    rw [hid, Measure.map_id, norm_one, mul_one, hsSq] at hmap
    have hdual := integral_cos_inner_gaussianWeight (E := ℝ) s hs (1 : ℝ)
    rw [hmap, norm_one, one_pow, mul_one, hsSq] at hdual
    simpa only [RCLike.inner_apply, conj_trivial, mul_one] using hdual

private theorem abs_cos_roundMod_sub_le (M : ℕ) [NeZero M] (x : ℝ) :
    |Real.cos (2 * Real.pi * ((roundMod M x).val : ℝ) / (M : ℝ)) -
      Real.cos (2 * Real.pi * x)| ≤ Real.pi / (M : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let k : ℤ := round ((M : ℝ) * x)
  have hmod : (((k : ZMod M).val : ℤ)) = k % (M : ℤ) := ZMod.val_intCast k
  have hdiv : ((k : ZMod M).val : ℝ) / (M : ℝ) =
      (k : ℝ) / (M : ℝ) + (-(k / (M : ℤ)) : ℤ) := by
    have hk : ((k : ZMod M).val : ℝ) = (k : ℝ) - (M : ℝ) * ((k / (M : ℤ) : ℤ) : ℝ) := by
      have h := Int.mul_ediv_add_emod k (M : ℤ)
      exact_mod_cast (by linarith [hmod] : ((k : ZMod M).val : ℤ) = k - (M : ℤ) * (k / (M : ℤ)))
    rw [hk, sub_div, mul_div_cancel_left₀ _ hMR.ne', Int.cast_neg, sub_eq_add_neg]
  have hcos_eq : Real.cos (2 * Real.pi * ((roundMod M x).val : ℝ) / (M : ℝ)) =
      Real.cos (2 * Real.pi * ((k : ℝ) / (M : ℝ))) := by
    have harg : 2 * Real.pi * ((roundMod M x).val : ℝ) / (M : ℝ) =
        2 * Real.pi * ((k : ℝ) / (M : ℝ)) + (-(k / (M : ℤ)) : ℤ) * (2 * Real.pi) := by
      rw [roundMod, mul_div_assoc, hdiv]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq]
  calc |Real.cos (2 * Real.pi * ((k : ℝ) / (M : ℝ))) - Real.cos (2 * Real.pi * x)|
      ≤ |2 * Real.pi * ((k : ℝ) / (M : ℝ)) - 2 * Real.pi * x| := Real.abs_cos_sub_cos_le _ _
    _ = (2 * Real.pi / (M : ℝ)) * |(k : ℝ) - (M : ℝ) * x| := by
          rw [show 2 * Real.pi * ((k : ℝ) / (M : ℝ)) - 2 * Real.pi * x =
            (2 * Real.pi / (M : ℝ)) * ((k : ℝ) - (M : ℝ) * x) by field_simp [hMR.ne'],
            abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (2 * Real.pi / (M : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact abs_sub_round _) (by positivity)
    _ = Real.pi / (M : ℝ) := by ring

/-- Completeness cosine expectation on `torusGridGaussian q g β`: the grid-discretized cosine
expectation agrees with `exp(-π β²)` within `π / (q * 2 ^ g)` for all `q ≥ 1`, `g : ℕ`, and
`β : ℝ`. -/
theorem abs_sum_torusGridGaussian_cos_sub_exp_le (q g : ℕ) [NeZero q] (β : ℝ) :
    |∑ e : ZMod (q * 2 ^ g), (torusGridGaussian q g β e).toReal *
        Real.cos (2 * Real.pi * (e.val : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) -
      Real.exp (-Real.pi * β ^ 2)| ≤ Real.pi / ((q * 2 ^ g : ℕ) : ℝ) := by
  let M : ℕ := q * 2 ^ g
  let μ : Measure ℝ := gaussianReal 0 ((β ^ 2 / (2 * Real.pi)).toNNReal)
  have hsum_int :
      ∑ e : ZMod M, (torusGridGaussian q g β e).toReal *
          Real.cos (2 * Real.pi * (e.val : ℝ) / (M : ℝ)) =
        ∫ x : ℝ, Real.cos (2 * Real.pi * ((roundMod M x).val : ℝ) / (M : ℝ)) ∂μ := by
    have h1 :
        ∑ e : ZMod M, (torusGridGaussian q g β e).toReal *
            Real.cos (2 * Real.pi * (e.val : ℝ) / (M : ℝ)) =
          ∫ e : ZMod M, Real.cos (2 * Real.pi * (e.val : ℝ) / (M : ℝ))
            ∂(torusGridGaussian q g β).toMeasure := by
      rw [integral_fintype (hf := Integrable.of_finite)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, smul_eq_mul]
    rw [h1, torusGridGaussian, roundedGaussian_toMeasure,
      integral_map (measurable_roundMod M).aemeasurable (by fun_prop)]
  have hint1 : Integrable (fun x : ℝ => Real.cos (2 * Real.pi * ((roundMod M x).val : ℝ) / (M : ℝ)))
      μ :=
    Integrable.of_bound ((by fun_prop : Measurable fun x : ℝ =>
      Real.cos (2 * Real.pi * ((roundMod M x).val : ℝ) / (M : ℝ))).aestronglyMeasurable) 1
      (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have hint2 : Integrable (fun x : ℝ => Real.cos (2 * Real.pi * x)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => Real.abs_cos_le_one _)
  rw [hsum_int, ← integral_cos_two_pi_gaussianReal β, ← integral_sub hint1 hint2]
  exact (abs_integral_le_integral_abs).trans <|
    (integral_mono (hint1.sub hint2).abs (integrable_const _)
      (abs_cos_roundMod_sub_le M)).trans_eq <| by
      rw [integral_const, probReal_univ, one_smul]

/-- Elementary lower bound `1 / 24 ≤ exp(-π)` (`> 0.04`). -/
private theorem one_div_24_le_exp_neg_pi : (1 / 24 : ℝ) ≤ Real.exp (-Real.pi) := by
  have he3 : Real.exp 3 ≤ (2.7182818286 : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  have hrem : Real.exp 0.1416 ≤ 1 / 0.8584 := by
    rw [one_div, ← inv_le_inv₀ (by norm_num) (Real.exp_pos _), inv_inv, ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-0.1416)]
  rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
  calc Real.exp Real.pi ≤ Real.exp (3 + 0.1416) := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d4])
    _ = Real.exp 3 * Real.exp 0.1416 := Real.exp_add _ _
    _ ≤ (2.7182818286 : ℝ) ^ 3 * (1 / 0.8584) :=
          mul_le_mul he3 hrem (Real.exp_pos _).le (by norm_num)
    _ ≤ 24 := by norm_num

/-- Exact wrong-secret cosine vanishing ([Regev2009], Lemma 3.6, p. 20): for every `q ≥ 1`
(automatically `q ≥ 2` from `hne`), every grid depth `g : ℕ`, and every noise law
`χ : PMF (ZMod (q * 2 ^ g))`, the expected ideal cosine score of any wrong candidate `s' ≠ s` is
identically `0`. -/
theorem sum_torusGridLWESample_cos_eq_zero {n q g : ℕ} [NeZero q]
    (s s' : Fin n → ZMod q) (hne : s' ≠ s) (χ : PMF (ZMod (q * 2 ^ g))) :
    ∑ p : (Fin n → ZMod q) × ZMod (q * 2 ^ g),
        (torusGridLWESample q g s χ p).toReal *
          Real.cos (2 * Real.pi *
            ((p.2 - liftToGrid q g (∑ j, p.1 j * s' j)).val : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) =
      0 := by
  let M : ℕ := q * 2 ^ g
  have hcos_re (x : ZMod M) :
      Real.cos (2 * Real.pi * (x.val : ℝ) / (M : ℝ)) = (ZMod.stdAddChar x).re := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, mul_div_assoc]
  have hstd_lift (x : ZMod q) : ZMod.stdAddChar (liftToGrid q g x) = ZMod.stdAddChar x := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.toCircle_apply,
      val_liftToGrid]
    congr 1
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have h2g : (2 : ℂ) ^ g ≠ 0 := by positivity
    push_cast
    field_simp [hqC, h2g]
  have hv : (fun j : Fin n => s j - s' j) ≠ 0 :=
    fun h => hne (funext fun j => (sub_eq_zero.mp (congrFun h j)).symm)
  have hC :
      ∑ p : (Fin n → ZMod q) × ZMod M,
        ((torusGridLWESample q g s χ p).toReal : ℂ) *
          ZMod.stdAddChar (p.2 - liftToGrid q g (∑ j, p.1 j * s' j)) = 0 := calc
    _ = ∑ a : Fin n → ZMod q, ∑ e : ZMod M,
          (((Fintype.card (Fin n → ZMod q) : ℝ≥0∞)⁻¹ * χ e).toReal : ℂ) *
            ZMod.stdAddChar (liftToGrid q g (∑ j, (s j - s' j) * a j) + e) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ =>
        Fintype.sum_equiv (Equiv.subRight (liftToGrid q g (∑ j, a j * s j))) _ _ fun b => ?_
      rw [torusGridLWESample_apply]
      congr 2
      have hdiff : (∑ j, a j * s j) = (∑ j, (s j - s' j) * a j) + ∑ j, a j * s' j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      change b - liftToGrid q g (∑ j, a j * s' j) =
        liftToGrid q g (∑ j, (s j - s' j) * a j) + (b - liftToGrid q g (∑ j, a j * s j))
      rw [hdiff, liftToGrid_add]
      ring
    _ = ((((Fintype.card (Fin n → ZMod q) : ℝ≥0∞)⁻¹).toReal : ℂ) *
          ∑ a : Fin n → ZMod q, Cslib.Fourier.zmodPiChar (fun j => s j - s' j) a) *
        ∑ e : ZMod M, ((χ e).toReal : ℂ) * ZMod.stdAddChar e := by
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [ENNReal.toReal_mul, Complex.ofReal_mul, AddChar.map_add_eq_mul, hstd_lift,
        Cslib.Fourier.zmodPiChar_apply]
      ring
    _ = 0 := by rw [Cslib.Fourier.sum_zmodPiChar, ite_eq_right hv, mul_zero, zero_mul]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, Complex.zero_re] at hre
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← hcos_re] using hre

/-- Completeness ideal cosine expectation on `torusGridLWESample q g s χ` depends only on `χ`. -/
private theorem sum_torusGridLWESample_cos_eq_noise {n q g : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF (ZMod (q * 2 ^ g))) :
    ∑ p : (Fin n → ZMod q) × ZMod (q * 2 ^ g),
        (torusGridLWESample q g s χ p).toReal *
          Real.cos (2 * Real.pi *
            ((p.2 - liftToGrid q g (∑ j, p.1 j * s j)).val : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) =
      ∑ e : ZMod (q * 2 ^ g), (χ e).toReal *
        Real.cos (2 * Real.pi * (e.val : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) := by
  rw [torusGridLWESample, sum_bind_mul]
  calc _ = ∑ a : Fin n → ZMod q, (PMF.uniformOfFintype (Fin n → ZMod q) a).toReal *
            ∑ e : ZMod (q * 2 ^ g), (χ e).toReal *
              Real.cos (2 * Real.pi * (e.val : ℝ) / ((q * 2 ^ g : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun a _ => congrArg _ <| by
            rw [sum_map_mul]
            exact Finset.sum_congr rfl fun e _ => by simp only [add_sub_cancel_left]
    _ = _ := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- One-sided lower-tail Hoeffding bound for the empirical average of a `[-1, 1]`-valued score. -/
private theorem pi_avg_le_mean_sub_le {α : Type*} [Fintype α] (m : ℕ) (p : PMF α)
    (score : α → ℝ) (hscore : ∀ a, |score a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((PMF.pi fun _ : Fin m => p).toOuterMeasure
      {ω | (∑ j : Fin m, score (ω j)) ≤ (m : ℝ) * ((∑ a, (p a).toReal * score a) - γ)}).toReal ≤
      Real.exp (-(m : ℝ) * γ ^ 2 / 2) := by
  have h := pi_sum_le_mean_sub_card_mul (fun _ : Fin m => p) (fun _ a => (1 + score a) / 2)
    (fun _ a _ => ⟨by linarith [(abs_le.mp (hscore a)).1],
      by linarith [(abs_le.mp (hscore a)).2]⟩) (γ := γ / 2) (by linarith)
  simp only [add_div, mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div,
    sum_toReal_mul_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (PMF.pi fun _ : Fin m => p).toOuterMeasure) fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith)).trans (h.trans_eq (congrArg Real.exp (by ring)))

/-- One-sided upper-tail Hoeffding bound for the empirical average of a `[-1, 1]`-valued score. -/
private theorem pi_avg_ge_mean_add_le {α : Type*} [Fintype α] (m : ℕ) (p : PMF α)
    (score : α → ℝ) (hscore : ∀ a, |score a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((PMF.pi fun _ : Fin m => p).toOuterMeasure
      {ω | (m : ℝ) * ((∑ a, (p a).toReal * score a) + γ) ≤ ∑ j : Fin m, score (ω j)}).toReal ≤
      Real.exp (-(m : ℝ) * γ ^ 2 / 2) := by
  have h := pi_avg_le_mean_sub_le m p (fun a => -score a) (fun a => by rw [abs_neg]; exact hscore a)
    hγ
  refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (PMF.pi fun _ : Fin m => p).toOuterMeasure) fun ω hω => ?_))
    |>.trans h
  simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, mul_neg]
  linarith [show (m : ℝ) * ((∑ a, (p a).toReal * score a) + γ) ≤ ∑ j : Fin m, score (ω j) from hω]

private theorem verifyTorusLWECheck_ofFn_iff {n q g m prec : ℕ} (cand : List ℤ)
    (X : Fin m → (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
    verifyTorusLWECheck q g prec cand (List.ofFn fun i => torusGridSampleToList (X i)) = true ↔
      (m : ℝ) * (1 / 50 : ℝ) <
        ∑ i : Fin m, (torusSampleCos q g prec cand (torusGridSampleToList (X i)) : ℝ) /
          (2 : ℝ) ^ prec := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ prec := by positivity
  simp only [verifyTorusLWECheck, decide_eq_true_eq, List.length_ofFn, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]
  rw [← Int.cast_lt (R := ℝ), ← Finset.sum_div, lt_div_iff₀ h2p]
  push_cast
  constructor <;> intro h <;> linarith

private theorem bind_eval_verifyTorusLWE_true {n q g m prec : ℕ} [NeZero q]
    (μ : PMF ((Fin n → ZMod q) × ZMod (q * 2 ^ g))) (cand : List ℤ) :
    ((PMF.pi fun _ : Fin m => μ).bind fun X =>
      ProbComp.eval (verifyTorusLWE q g prec cand
        (List.ofFn fun i => torusGridSampleToList (X i)))) true =
    (PMF.pi fun _ : Fin m => μ).toOuterMeasure
      {X | verifyTorusLWECheck q g prec cand
        (List.ofFn fun i => torusGridSampleToList (X i)) = true} := by
  simp_rw [eval_verifyTorusLWE]
  rw [← map_decide_apply_true (PMF.pi fun _ : Fin m => μ)
    (fun X => verifyTorusLWECheck q g prec cand
      (List.ofFn fun i => torusGridSampleToList (X i)) = true)]
  simp only [PMF.map, Function.comp_def, Bool.decide_eq_true]

/-- Regev Lemma 3.6 soundness ([Regev2009], Lemma 3.6, pp. 20-21): for every modulus `q ≥ 1`
(`q ≥ 2` automatically from `hne`), every grid depth `g : ℕ`, every sample count `m : ℕ`, every
noise distribution `χ`, and precision `9 ≤ prec`, `verifyTorusLWE` accepts any wrong candidate
secret `s' ≠ s` with probability at most `exp(-m / 20000)`. -/
theorem verifyTorusLWE_soundness {n q g m prec : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF (ZMod (q * 2 ^ g))) (cand : List ℤ)
    (hne : (fun j : Fin n => (cand.getD j.val 0 : ZMod q)) ≠ s)
    (hprec : 9 ≤ prec) :
    (((PMF.pi fun _ : Fin m => torusGridLWESample q g s χ).bind fun X =>
      ProbComp.eval (verifyTorusLWE q g prec cand
        (List.ofFn fun i => torusGridSampleToList (X i)))) true).toReal ≤
      Real.exp (-(m : ℝ) / 20000) := by
  let μ := torusGridLWESample q g s χ
  let score : (Fin n → ZMod q) × ZMod (q * 2 ^ g) → ℝ := fun p =>
    (torusSampleCos q g prec cand (torusGridSampleToList p) : ℝ) / (2 : ℝ) ^ prec
  have hmean_le : ∑ p, (μ p).toReal * score p ≤ 1 / 100 := by
    have h0 := sum_torusGridLWESample_cos_eq_zero (g := g) s
      (fun j : Fin n => (cand.getD j.val 0 : ZMod q)) hne χ
    have herr : |∑ p, (μ p).toReal * score p - ∑ p, (μ p).toReal * Real.cos (2 * Real.pi *
        ((p.2 - liftToGrid q g (∑ j, p.1 j * (cand.getD j.val 0 : ZMod q))).val : ℝ) /
        ((q * 2 ^ g : ℕ) : ℝ))| ≤ 4 * (2 : ℝ) ^ (-(prec : ℤ)) := by
      change |expect μ score - expect μ _| ≤ _
      rw [← expect_sub]
      exact abs_sum_toReal_mul_le_of_support μ fun p _ =>
        abs_torusSampleCos_div_sub_cos_le (prec := prec) cand p
    rw [h0, sub_zero] at herr
    have h2p : (512 : ℝ) ≤ (2 : ℝ) ^ prec := by
      exact_mod_cast (show 512 = 2 ^ 9 by decide) ▸ Nat.pow_le_pow_right (by omega) hprec
    have h4 : 4 * (2 : ℝ) ^ (-(prec : ℤ)) ≤ 1 / 100 := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [(abs_le.mp herr).2]
  rw [bind_eval_verifyTorusLWE_true]
  have hsub :
      {X : Fin m → (Fin n → ZMod q) × ZMod (q * 2 ^ g) |
        verifyTorusLWECheck q g prec cand
          (List.ofFn fun i => torusGridSampleToList (X i)) = true} ⊆
      {X | (m : ℝ) * ((∑ p, (μ p).toReal * score p) + 1 / 100) ≤ ∑ i : Fin m, score (X i)} := by
    intro X hX
    have hlt := (verifyTorusLWECheck_ofFn_iff cand X).mp hX
    have hmul : (m : ℝ) * ((∑ p, (μ p).toReal * score p) + 1 / 100) ≤ (m : ℝ) * (1 / 50 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    exact hmul.trans hlt.le
  exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (PMF.pi fun _ : Fin m => μ).toOuterMeasure) hsub)).trans <|
    (pi_avg_ge_mean_add_le m μ score (fun p => abs_torusSampleCos_div_le_one q g prec cand _)
      (γ := 1 / 100) (by norm_num)).trans_eq (congrArg Real.exp (by ring))

/-- Regev Lemma 3.6 completeness ([Regev2009], Lemma 3.6, pp. 20-21): for every `q ≥ 1`,
`512 ≤ q * 2 ^ g`, `10 ≤ prec`, `m : ℕ`, and `β ^ 2 ≤ 1`, `verifyTorusLWE` accepts any candidate
`cand` matching the true secret `s` modulo `q` with probability at least `1 - exp(-m / 20000)`. -/
theorem verifyTorusLWE_completeness {n q g m prec : ℕ} [NeZero q]
    (s : Fin n → ZMod q) {β : ℝ} (hβ : β ^ 2 ≤ 1) (cand : List ℤ)
    (heq : ∀ j : Fin n, (cand.getD j.val 0 : ZMod q) = s j)
    (hM : 512 ≤ q * 2 ^ g) (hprec : 10 ≤ prec) :
    1 - Real.exp (-(m : ℝ) / 20000) ≤
      (((PMF.pi fun _ : Fin m =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (verifyTorusLWE q g prec cand
          (List.ofFn fun i => torusGridSampleToList (X i)))) true).toReal := by
  let μ := torusGridLWESample q g s (torusGridGaussian q g β)
  let score : (Fin n → ZMod q) × ZMod (q * 2 ^ g) → ℝ := fun p =>
    (torusSampleCos q g prec cand (torusGridSampleToList p) : ℝ) / (2 : ℝ) ^ prec
  have hmean_ge : 3 / 100 ≤ ∑ p, (μ p).toReal * score p := by
    have herr1 : |∑ p, (μ p).toReal * score p - ∑ p, (μ p).toReal * Real.cos (2 * Real.pi *
        ((p.2 - liftToGrid q g (∑ j, p.1 j * (cand.getD j.val 0 : ZMod q))).val : ℝ) /
        ((q * 2 ^ g : ℕ) : ℝ))| ≤ 4 * (2 : ℝ) ^ (-(prec : ℤ)) := by
      change |expect μ score - expect μ _| ≤ _
      rw [← expect_sub]
      exact abs_sum_toReal_mul_le_of_support μ fun p _ =>
        abs_torusSampleCos_div_sub_cos_le (prec := prec) cand p
    simp_rw [heq] at herr1
    rw [sum_torusGridLWESample_cos_eq_noise] at herr1
    have herr2 := abs_sum_torusGridGaussian_cos_sub_exp_le q g β
    have hexp : (1 / 24 : ℝ) ≤ Real.exp (-Real.pi * β ^ 2) :=
      one_div_24_le_exp_neg_pi.trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
    have hpiM : Real.pi / ((q * 2 ^ g : ℕ) : ℝ) ≤ 3.15 / 512 :=
      (div_le_div_of_nonneg_right Real.pi_lt_d2.le (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM))
    have h2p : (1024 : ℝ) ≤ (2 : ℝ) ^ prec := by
      exact_mod_cast (show 1024 = 2 ^ 10 by decide) ▸ Nat.pow_le_pow_right (by omega) hprec
    have h4 : 4 * (2 : ℝ) ^ (-(prec : ℤ)) ≤ 4 / 1024 := by
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2p
    linarith [(abs_le.mp herr1).1, (abs_le.mp herr2).1]
  let good : Set (Fin m → (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :=
    {X | verifyTorusLWECheck q g prec cand (List.ofFn fun i => torusGridSampleToList (X i)) = true}
  have hsub : goodᶜ ⊆
      {X | ∑ i : Fin m, score (X i) ≤ (m : ℝ) * ((∑ p, (μ p).toReal * score p) - 1 / 100)} := by
    intro X hX
    have hle : ∑ i : Fin m, score (X i) ≤ (m : ℝ) * (1 / 50 : ℝ) :=
      not_lt.mp (fun hlt => hX ((verifyTorusLWECheck_ofFn_iff cand X).mpr hlt))
    have hmul : (m : ℝ) * (1 / 50 : ℝ) ≤ (m : ℝ) * ((∑ p, (μ p).toReal * score p) - 1 / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
    exact hle.trans hmul
  have hfail : ((PMF.pi fun _ : Fin m => μ).toOuterMeasure goodᶜ).toReal ≤
      Real.exp (-(m : ℝ) / 20000) :=
    (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := (PMF.pi fun _ : Fin m => μ).toOuterMeasure) hsub)).trans <|
      (pi_avg_le_mean_sub_le m μ score (fun p => abs_torusSampleCos_div_le_one q g prec cand _)
        (γ := 1 / 100) (by norm_num)).trans_eq (congrArg Real.exp (by ring))
  rw [bind_eval_verifyTorusLWE_true]
  linarith [toOuterMeasure_toReal_add_compl (PMF.pi fun _ : Fin m => μ) good]

end Lemma36Bounds

/-! ### 3. `1 / poly`-to-Overwhelming (`1 - 2 ^ (-t)`) Search-LWE Amplification -/

section SearchAmplification

/-- Strict-PPT search-LWE amplifier on fine-grid torus samples: splits `samples` into `trials`
disjoint `m`-sample blocks plus trailing verification samples `samples.drop (trials * m)`, runs
`rerandomizeTorusLWESolver n q g width W` on each block, and returns the first candidate accepted
by `verifyTorusLWECheck q g prec` (defaulting to the length-`n` zero vector). -/
noncomputable def amplifyTorusLWESolver (n q g m width prec trials : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (samples : List (List ℕ × ℕ)) : ProbComp (List ℤ) := do
  let verSamples := samples.drop (trials * m)
  let cands ← (List.range trials).mapM fun j =>
    rerandomizeTorusLWESolver n q g width W ((samples.drop (j * m)).take m)
  pure ((cands.find? fun cand => verifyTorusLWECheck q g prec cand verSamples).getD
    (List.replicate n 0))

/-- Canonical rerandomization sampling bit-width `⌈log₂(4 * n * q * p + 1)⌉` keeping the
rerandomization TV loss `n * q / 2 ^ width` at most `1 / (4 * p)` (even for binary `q`). -/
@[expose] def ampRerandWidth (n q p : ℕ) : ℕ :=
  Nat.clog 2 (4 * n * q * p + 1)

/-- Canonical independent trial count `2 * p * (t + 1)` driving all-trial miss probability below
`(1 / 2) * (1 / 2) ^ t` from per-trial success probability at least `1 / (2 * p)`. -/
@[expose] def ampTrials (p t : ℕ) : ℕ :=
  2 * p * (t + 1)

/-- Canonical fresh verification sample count `20000 * (t + 1 + ⌈log₂(ampTrials p t + 1)⌉)` driving
the union-bound Lemma 3.6 verification failure probability across `ampTrials p t` candidates below
`(1 / 2) * (1 / 2) ^ t`. -/
@[expose] def ampVerSamples (p t : ℕ) : ℕ :=
  20000 * (t + 1 + Nat.clog 2 (ampTrials p t + 1))

/-- Canonical fine-grid depth `max 9 ⌈log₂(4 * p * m * (1 + 3 * alphaSq.den) + 1)⌉` ensuring both
`512 ≤ q * 2 ^ g` and Regev Lemma 4.3 discretization loss at most `1 / (4 * p)` for all `q ≥ 1`
and rational `alphaSq > 0`. -/
@[expose] def ampDiscretizeDepth (m p : ℕ) (alphaSq : ℚ) : ℕ :=
  max 9 (Nat.clog 2 (4 * p * m * (1 + 3 * alphaSq.den) + 1))

section AmpPPT

attribute [local irreducible] encRat encIntBin encNat encUnary

/-- Polynomial-time certificate for `ampRerandWidth` (unary output from unary `n, p` and binary
`q`). -/
@[fun_prop]
theorem computableInPolyTime_ampRerandWidth {α : Type} {encIn : α ↪ List Bool}
    {n q p : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun a => ampRerandWidth (n a) (q a) (p a)) encIn encUnary := by
  have hn_bin : ComputableInPolyTime n encIn encNat := unary_to_binary.comp hn
  have hp_bin : ComputableInPolyTime p encIn encNat := unary_to_binary.comp hp
  exact binary_clog_two.comp (show ComputableInPolyTime
    (fun a => 4 * n a * q a * p a + 1) encIn encNat by realize_ppt)

/-- Polynomial-time certificate for `ampTrials` (unary output from unary `p, t`). -/
@[fun_prop]
theorem computableInPolyTime_ampTrials {α : Type} {encIn : α ↪ List Bool}
    {p t : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun a => ampTrials (p a) (t a)) encIn encUnary := by
  realize_ppt [ampTrials]

/-- Polynomial-time certificate for `ampVerSamples` (unary output from unary `p, t`). -/
@[fun_prop]
theorem computableInPolyTime_ampVerSamples {α : Type} {encIn : α ↪ List Bool}
    {p t : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun a => ampVerSamples (p a) (t a)) encIn encUnary := by
  have hclog : ComputableInPolyTime (fun a => Nat.clog 2 (ampTrials (p a) (t a) + 1))
      encIn encUnary :=
    binary_clog_two.comp (unary_to_binary.comp (by realize_ppt))
  realize_ppt [ampVerSamples]

/-- Polynomial-time certificate for `ampDiscretizeDepth` (unary output from unary `m, p` and
binary rational `alphaSq`). -/
@[fun_prop]
theorem computableInPolyTime_ampDiscretizeDepth {α : Type} {encIn : α ↪ List Bool}
    {m p : α → ℕ} {alphaSq : α → ℚ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encIn encRat) :
    ComputableInPolyTime (fun a => ampDiscretizeDepth (m a) (p a) (alphaSq a)) encIn encUnary := by
  have hm_bin : ComputableInPolyTime m encIn encNat := unary_to_binary.comp hm
  have hp_bin : ComputableInPolyTime p encIn encNat := unary_to_binary.comp hp
  have hden : ComputableInPolyTime (fun a => (alphaSq a).den) encIn encNat :=
    rat_den.comp halphaSq
  have hclog : ComputableInPolyTime
      (fun a => Nat.clog 2 (4 * p a * m a * (1 + 3 * (alphaSq a).den) + 1)) encIn encUnary :=
    binary_clog_two.comp (by realize_ppt)
  exact (ite_decide (unary_le' (const 9) hclog) hclog (const 9)).of_enc_eq fun a =>
    congrArg encUnary (by
      unfold ampDiscretizeDepth
      by_cases h : 9 ≤ Nat.clog 2 (4 * p a * m a * (1 + 3 * (alphaSq a).den) + 1)
      · simp [h]
      · simp [h, max_eq_left (Nat.le_of_not_le h)])

/-- Unconditional strict-PPT certificate for `amplifyTorusLWESolver` with unary `n, g, m, width,
prec, trials`, binary modulus `q`, and strict-PPT base solver `W`. -/
@[program_certificate]
theorem isPPTOn_amplifyTorusLWESolver {α : Type} {encCtx : α ↪ List Bool}
    {n q g m width prec trials : α → ℕ}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hn : ComputableInPolyTime n encCtx encUnary)
    (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (hwidth : ComputableInPolyTime width encCtx encUnary)
    (hprec : ComputableInPolyTime prec encCtx encUnary)
    (htrials : ComputableInPolyTime trials encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => amplifyTorusLWESolver (n p.1) (q p.1) (g p.1) (m p.1) (width p.1)
        (prec p.1) (trials p.1) (W p.1) p.2) := by
  let encIn := encProd encCtx encLWESamples
  have hrerand : IsPPTOn encIn (encList encIntBin)
      (fun p => rerandomizeTorusLWESolver (n p.1) (q p.1) (g p.1) (width p.1) (W p.1) p.2) :=
    isPPTOn_rerandomizeTorusLWESolver hn hq hg hwidth hW
  have hslice : ComputableInPolyTime
      (fun r : (α × List (List ℕ × ℕ)) × ℕ =>
        (r.1.1, (r.1.2.drop (r.2 * m r.1.1)).take (m r.1.1)))
      (encProd encIn encUnary) encIn := by
    realize_ppt
  have hrange : ComputableInPolyTime
      (fun p : α × List (List ℕ × ℕ) => List.range (trials p.1))
      encIn (encList encUnary) := by
    realize_ppt
  have hsel : ComputableInPolyTime
      (fun r : (α × List (List ℕ × ℕ)) × List (List ℤ) =>
        (r.2.find? fun cand =>
          verifyTorusLWECheck (q r.1.1) (g r.1.1) (prec r.1.1) cand
            (r.1.2.drop (trials r.1.1 * m r.1.1))).getD
          (List.replicate (n r.1.1) 0))
      (encProd encIn (encList (encList encIntBin))) (encList encIntBin) := by
    realize_ppt
  have hcands := IsPPTOn.mapMWith (element := encUnary) (output := encList encIntBin)
    (program := fun p j => rerandomizeTorusLWESolver (n p.1) (q p.1) (g p.1) (width p.1)
      (W p.1) ((p.2.drop (j * m p.1)).take (m p.1)))
    (hrerand.preprocess hslice) hrange
  exact hcands.bind_with hsel.isPPTOn

end AmpPPT

private theorem drop_ofFn_finSumFinEquiv {α : Type*} {a b : ℕ} (f : Fin (a + b) → α) :
    (List.ofFn f).drop a = List.ofFn fun i : Fin b => f (finSumFinEquiv (.inr i)) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hib : i < b := by simpa using hi
  simp [finSumFinEquiv, Fin.natAdd]

private theorem take_drop_ofFn_finSumFinEquiv {α : Type*} {trials m mVer : ℕ}
    (f : Fin (trials * m + mVer) → α) (j : Fin trials) :
    ((List.ofFn f).drop (j.val * m)).take m =
      List.ofFn fun k : Fin m => f (finSumFinEquiv (.inl (finProdFinEquiv (j, k)))) := by
  have hle : j.val * m + m ≤ trials * m + mVer := by
    have h1 : (j.val + 1) * m ≤ trials * m := Nat.mul_le_mul_right m j.isLt
    rw [Nat.add_one_mul] at h1
    omega
  refine List.ext_getElem (by
    rw [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn,
      min_eq_left (by omega)]) fun k hk _ => ?_
  have hkm : k < m := by
    rw [List.length_take, List.length_drop, List.length_ofFn, min_eq_left (by omega)] at hk
    exact hk
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  congr 1
  exact Fin.ext (by simp [finSumFinEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm])

/-- Distributional decomposition of `amplifyTorusLWESolver`: running on `trials * m + mVer`
independent samples draws `trials` i.i.d. candidates from `rerandomizeTorusLWESolver` independently
of `mVer` verification samples, then selects the first passing candidate. -/
theorem eval_amplifyTorusLWESolver_pi {n q g m width prec trials mVer : ℕ} [NeZero q]
    (μ : PMF ((Fin n → ZMod q) × ZMod (q * 2 ^ g)))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
    ((PMF.pi fun _ : Fin (trials * m + mVer) => μ).bind fun X =>
      ProbComp.eval (amplifyTorusLWESolver n q g m width prec trials W
        (List.ofFn fun i => torusGridSampleToList (X i)))) =
    (PMF.iid ((PMF.pi fun _ : Fin m => μ).bind fun B =>
      ProbComp.eval (rerandomizeTorusLWESolver n q g width W
        (List.ofFn fun i => torusGridSampleToList (B i)))) trials).bind fun C =>
      (PMF.pi fun _ : Fin mVer => μ).map fun V =>
        ((List.ofFn C).find? fun cand =>
          verifyTorusLWECheck q g prec cand
            (List.ofFn fun i => torusGridSampleToList (V i))).getD (List.replicate n 0) := by
  let sel (V : Fin mVer → (Fin n → ZMod q) × ZMod (q * 2 ^ g)) (C : Fin trials → List ℤ) :
      List ℤ :=
    ((List.ofFn C).find? fun cand => verifyTorusLWECheck q g prec cand
      (List.ofFn fun i => torusGridSampleToList (V i))).getD (List.replicate n 0)
  have hsplit : (PMF.pi fun _ : Fin (trials * m + mVer) => μ) =
      (PMF.pi fun _ : Fin (trials * m) ⊕ Fin mVer => μ).map
        (fun Y i => Y (finSumFinEquiv.symm i)) := by
    simpa only [Equiv.symm_symm] using (pi_map_comp_equiv μ finSumFinEquiv.symm).symm
  have hstage1 :
      (PMF.pi fun _ : Fin (trials * m) ⊕ Fin mVer => μ).bind (fun Y =>
        ProbComp.eval (amplifyTorusLWESolver n q g m width prec trials W
          (List.ofFn fun i => torusGridSampleToList (Y (finSumFinEquiv.symm i))))) =
      (PMF.pi fun _ : Fin (trials * m) => μ).bind fun Xblk =>
        (PMF.pi fun _ : Fin mVer => μ).bind fun V =>
          (PMF.piFin fun j : Fin trials =>
            ProbComp.eval (rerandomizeTorusLWESolver n q g width W
              (List.ofFn fun k : Fin m =>
                torusGridSampleToList (Xblk (finProdFinEquiv (j, k)))))).map (sel V) := by
    rw [← bind_pi_sum (fun _ : Fin (trials * m) ⊕ Fin mVer => μ)]
    refine congrArg _ (funext fun Y => ?_)
    simp only [amplifyTorusLWESolver, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_mapM_range, drop_ofFn_finSumFinEquiv, Equiv.symm_apply_apply,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, sel]
    refine congrArg (PMF.bind · _) (congrArg PMF.piFin (funext fun j => ?_))
    rw [take_drop_ofFn_finSumFinEquiv
      (f := fun i => torusGridSampleToList (Y (finSumFinEquiv.symm i))) j]
    simp only [Equiv.symm_apply_apply]
  have hstage2 :
      (PMF.pi fun _ : Fin (trials * m) => μ).bind (fun Xblk =>
        (PMF.pi fun _ : Fin mVer => μ).bind fun V =>
          (PMF.piFin fun j : Fin trials =>
            ProbComp.eval (rerandomizeTorusLWESolver n q g width W
              (List.ofFn fun k : Fin m =>
                torusGridSampleToList (Xblk (finProdFinEquiv (j, k)))))).map (sel V)) =
      ((PMF.pi fun _ : Fin trials => PMF.pi fun _ : Fin m => μ).bind fun Bs =>
        PMF.piFin fun j : Fin trials =>
          ProbComp.eval (rerandomizeTorusLWESolver n q g width W
            (List.ofFn fun k : Fin m => torusGridSampleToList (Bs j k)))).bind fun C =>
        (PMF.pi fun _ : Fin mVer => μ).map fun V => sel V C := by
    rw [← pi_map_finProdFinEquiv μ trials m, PMF.bind_map]
    pmf_swap
  rw [hsplit, PMF.bind_map]
  refine hstage1.trans (hstage2.trans (congrArg (PMF.bind · _) ?_))
  rw [← piFin_eq_pi]
  exact (piFin_bind (fun _ : Fin trials => PMF.pi fun _ : Fin m => μ)
    (fun _ B => ProbComp.eval (rerandomizeTorusLWESolver n q g width W
      (List.ofFn fun k => torusGridSampleToList (B k))))).trans (piFin_const _ trials)

/-- Union-bound verification failure probability across a fixed candidate tuple containing at least
one matching candidate. -/
private theorem verify_candidates_failure_le {n q g prec trials mVer : ℕ} [NeZero q]
    (s : Fin n → ZMod q) {β : ℝ} (hβ : β ^ 2 ≤ 1) (hM : 512 ≤ q * 2 ^ g) (hprec : 10 ≤ prec)
    (C : Fin trials → List ℤ)
    (hC : ∃ j : Fin trials, ∀ k : Fin n, ((C j).getD k.val 0 : ZMod q) = s k) :
    (((PMF.pi fun _ : Fin mVer => torusGridLWESample q g s (torusGridGaussian q g β)).map fun V =>
      ((List.ofFn C).find? fun cand => verifyTorusLWECheck q g prec cand
        (List.ofFn fun i => torusGridSampleToList (V i))).getD (List.replicate n 0)).toOuterMeasure
      {raw | ∀ k : Fin n, (raw.getD k.val 0 : ZMod q) = s k}ᶜ).toReal ≤
      (trials : ℝ) * Real.exp (-(mVer : ℝ) / 20000) := by
  let μ := torusGridLWESample q g s (torusGridGaussian q g β)
  let ev : Set (List ℤ) := {raw | ∀ k : Fin n, (raw.getD k.val 0 : ZMod q) = s k}
  rw [PMF.toOuterMeasure_map_apply]
  let B (j : Fin trials) : Set (Fin mVer → (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :=
    {V | verifyTorusLWECheck q g prec (C j) (List.ofFn fun i => torusGridSampleToList (V i)) =
      decide (C j ∉ ev)}
  refine (toOuterMeasure_toReal_le_card_mul (PMF.pi fun _ : Fin mVer => μ) Finset.univ B
    (c := Real.exp (-(mVer : ℝ) / 20000)) (fun V hV => ?_) (fun j _ => ?_)).trans_eq (by simp)
  · by_contra hno
    push Not at hno
    have hall (j : Fin trials) :
        verifyTorusLWECheck q g prec (C j) (List.ofFn fun i => torusGridSampleToList (V i)) =
          true ↔ C j ∈ ev := by
      have hj := hno j (Finset.mem_univ j)
      simp only [B, Set.mem_ofPred_eq] at hj
      by_cases hm : C j ∈ ev <;> simp_all
    obtain ⟨j₀, hj₀⟩ := hC
    obtain ⟨cand, hcand⟩ := Option.isSome_iff_exists.mp <|
      (List.find?_isSome (p := fun cand => verifyTorusLWECheck q g prec cand
        (List.ofFn fun i => torusGridSampleToList (V i)))).mpr
        ⟨C j₀, List.mem_ofFn.mpr ⟨j₀, rfl⟩, (hall j₀).mpr hj₀⟩
    have hpass := List.find?_some hcand
    obtain ⟨j₁, rfl⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some hcand)
    simp only [Set.mem_preimage, Set.mem_compl_iff, hcand, Option.getD_some] at hV
    exact hV ((hall j₁).mp hpass)
  · by_cases hmem : C j ∈ ev
    · have hcomp := verifyTorusLWE_completeness s hβ (C j) hmem hM hprec (m := mVer)
      rw [bind_eval_verifyTorusLWE_true] at hcomp
      have hbad : B j = {V | verifyTorusLWECheck q g prec (C j)
          (List.ofFn fun i => torusGridSampleToList (V i)) = true}ᶜ := by
        ext V
        simp [B, hmem]
      rw [hbad]
      linarith [toOuterMeasure_toReal_add_compl (PMF.pi fun _ : Fin mVer => μ)
        {V | verifyTorusLWECheck q g prec (C j)
          (List.ofFn fun i => torusGridSampleToList (V i)) = true}]
    · have hsound := verifyTorusLWE_soundness s (torusGridGaussian q g β) (C j)
        (fun h => hmem fun k => congrFun h k) (by omega : 9 ≤ prec) (m := mVer)
      rw [bind_eval_verifyTorusLWE_true] at hsound
      have hbad : B j = {V | verifyTorusLWECheck q g prec (C j)
          (List.ofFn fun i => torusGridSampleToList (V i)) = true} := by
        ext V
        simp [B, hmem]
      rwa [hbad]

/-- Finite-parameter all-secret search-LWE amplification bound: if `W` recovers a uniform secret
`s'` from `m` samples of `torusGridLWESample q g s' (torusGridGaussian q g β)` with probability at
least `p_succ`, then `amplifyTorusLWESolver n q g m width prec trials W` recovers every fixed
secret `s` from `trials * m + mVer` samples with probability at least
`1 - ((1 - (p_succ - n * q / 2 ^ width)) ^ trials + trials * exp(-mVer / 20000))`. -/
theorem succProb_amplifyTorusLWESolver_ge {n m q g width prec trials mVer : ℕ} [NeZero q]
    (s : Fin n → ZMod q) {β p_succ : ℝ} (hβ : β ^ 2 ≤ 1)
    (hM : 512 ≤ q * 2 ^ g) (hprec : 10 ≤ prec)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : p_succ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s' (torusGridGaussian q g β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    1 - ((1 - (p_succ - (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width)) ^ trials +
        (trials : ℝ) * Real.exp (-(mVer : ℝ) / 20000)) ≤
      (((PMF.pi fun _ : Fin (trials * m + mVer) =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (amplifyTorusLWESolver n q g m width prec trials W
          (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal := by
  let μ := torusGridLWESample q g s (torusGridGaussian q g β)
  let ev : Set (List ℤ) := {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}
  let trialLaw : PMF (List ℤ) := (PMF.pi fun _ : Fin m => μ).bind fun B =>
    ProbComp.eval (rerandomizeTorusLWESolver n q g width W
      (List.ofFn fun i => torusGridSampleToList (B i)))
  let kernel : (Fin trials → List ℤ) → PMF (List ℤ) := fun C =>
    (PMF.pi fun _ : Fin mVer => μ).map fun V =>
      ((List.ofFn C).find? fun cand => verifyTorusLWECheck q g prec cand
        (List.ofFn fun i => torusGridSampleToList (V i))).getD (List.replicate n 0)
  let pre : Set (Fin trials → List ℤ) := {C | ∃ j : Fin trials, C j ∈ ev}
  have htrial :
      p_succ - (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width ≤ (trialLaw.toOuterMeasure ev).toReal :=
    succProb_rerandomizeTorusLWESolver_ge s (torusGridGaussian q g β) W hW
  have hmiss : ((PMF.iid trialLaw trials).toOuterMeasure preᶜ).toReal ≤
      (1 - (p_succ - (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width)) ^ trials := by
    have hcompl : preᶜ = {C : Fin trials → List ℤ | ∀ j, C j ∈ evᶜ} := by
      ext C
      simp [pre]
    rw [hcompl, toOuterMeasure_iid_forall, ENNReal.toReal_pow]
    have hfail1 : (trialLaw.toOuterMeasure evᶜ).toReal ≤
        1 - (p_succ - (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width) := by
      linarith [toOuterMeasure_toReal_add_compl trialLaw ev]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hfail1 trials
  have hfail := toOuterMeasure_bind_failure_toReal_le (PMF.iid trialLaw trials) kernel pre evᶜ
    (by positivity) (fun C _ hC => verify_candidates_failure_le s hβ hM hprec C hC)
  rw [eval_amplifyTorusLWESolver_pi]
  linarith [toOuterMeasure_toReal_add_compl ((PMF.iid trialLaw trials).bind kernel) ev]

private theorem ampRerandWidth_loss_le (n q : ℕ) {p : ℕ} (hp : 0 < p) :
    (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ ampRerandWidth n q p ≤ 1 / (4 * (p : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hle : n * q * (4 * p) ≤ 2 ^ ampRerandWidth n q p := by
    rw [show n * q * (4 * p) = 4 * n * q * p by ring]
    exact (Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  cast_linarith [hle]

private theorem amp_exp_tail_le {p : ℕ} (hp : 0 < p) (t : ℕ) {p_trial : ℝ}
    (hpt : 1 / (2 * (p : ℝ)) ≤ p_trial) (hpt1 : p_trial ≤ 1) :
    (1 - p_trial) ^ ampTrials p t +
        (ampTrials p t : ℝ) * Real.exp (-(ampVerSamples p t : ℝ) / 20000) ≤
      (1 / 2 : ℝ) ^ t := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hmiss : (1 - p_trial) ^ ampTrials p t ≤ (1 / 2 : ℝ) ^ (t + 1) := by
    have h1 : (1 - p_trial) ^ ampTrials p t ≤ Real.exp (-((t + 1 : ℕ) : ℝ)) :=
      Real.one_sub_pow_le_exp hpt1 <| by
        have hmul : ((t + 1 : ℕ) : ℝ) = (ampTrials p t : ℝ) * (1 / (2 * (p : ℝ))) := by
          simp only [ampTrials, Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hpR.ne']
        rw [hmul]
        exact mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg _)
    exact h1.trans (Real.exp_le_half_pow (t + 1) le_rfl)
  have hver : (ampTrials p t : ℝ) * Real.exp (-(ampVerSamples p t : ℝ) / 20000) ≤
      (1 / 2 : ℝ) ^ (t + 1) := by
    set k := Nat.clog 2 (ampTrials p t + 1)
    have htrials_le : (ampTrials p t : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _)
    have hexp_eq : -(ampVerSamples p t : ℝ) / 20000 = -((t + 1 + k : ℕ) : ℝ) := by
      simp only [ampVerSamples, k, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hexp_le : Real.exp (-(ampVerSamples p t : ℝ) / 20000) ≤ (1 / 2 : ℝ) ^ (t + 1 + k) := by
      rw [hexp_eq]
      exact Real.exp_le_half_pow (t + 1 + k) le_rfl
    calc (ampTrials p t : ℝ) * Real.exp (-(ampVerSamples p t : ℝ) / 20000)
        ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (t + 1 + k) :=
            mul_le_mul htrials_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ (t + 1) := by
            rw [pow_add, one_div_pow, one_div_pow]
            field_simp
  calc (1 - p_trial) ^ ampTrials p t +
        (ampTrials p t : ℝ) * Real.exp (-(ampVerSamples p t : ℝ) / 20000)
      ≤ (1 / 2 : ℝ) ^ (t + 1) + (1 / 2 : ℝ) ^ (t + 1) := add_le_add hmiss hver
    _ = (1 / 2 : ℝ) ^ t := by rw [pow_succ]; ring

/-- Overwhelming `1 / p`-to-`1 - (1 / 2) ^ t` all-secret search-LWE amplification on fine-grid torus
samples: any solver `W` recovering a uniform secret with probability at least `(p : ℝ)⁻¹` (for
`0 < p`) amplifies via `amplifyTorusLWESolver` with `ampRerandWidth`, `ampTrials`, and
`ampVerSamples` to recover every fixed secret `s` with probability at least `1 - (1 / 2) ^ t`. -/
theorem succProb_amplifyTorusLWESolver_exp_ge {n m q g prec p t : ℕ} [NeZero q]
    (hp : 0 < p) (s : Fin n → ZMod q) {β : ℝ} (hβ : β ^ 2 ≤ 1)
    (hM : 512 ≤ q * 2 ^ g) (hprec : 10 ≤ prec)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : (p : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s' (torusGridGaussian q g β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    1 - (1 / 2 : ℝ) ^ t ≤
      (((PMF.pi fun _ : Fin (ampTrials p t * m + ampVerSamples p t) =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (amplifyTorusLWESolver n q g m (ampRerandWidth n q p) prec
          (ampTrials p t) W (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hbase := succProb_amplifyTorusLWESolver_ge (width := ampRerandWidth n q p) (prec := prec)
    (trials := ampTrials p t) (mVer := ampVerSamples p t) s hβ hM hprec W hW
  have hloss := ampRerandWidth_loss_le n q hp
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have hpt :
      1 / (2 * (p : ℝ)) ≤ (p : ℝ)⁻¹ - (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ ampRerandWidth n q p := by
    have hsplit : (p : ℝ)⁻¹ - 1 / (4 * (p : ℝ)) = 3 / (4 * (p : ℝ)) := by field_simp; ring
    have h34 : 1 / (2 * (p : ℝ)) ≤ 3 / (4 * (p : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hloss0 : 0 ≤ (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ ampRerandWidth n q p := by positivity
  have htail := amp_exp_tail_le hp t hpt (by linarith)
  linarith

/-- `ampDiscretizeDepth m p alphaSq` simultaneously ensures `512 ≤ q * 2 ^ g` and bounds the Regev
Lemma 4.3 `m`-sample discretization loss by `1 / (4 * p)` for every `q ≥ 1`, `0 < p`, and
`0 < alphaSq`. -/
theorem discretizeLoss_le_of_ampDiscretizeDepth {q m p : ℕ} [NeZero q] (hp : 0 < p)
    {alphaSq : ℚ} (halphaSq : 0 < alphaSq) :
    512 ≤ q * 2 ^ ampDiscretizeDepth m p alphaSq ∧
      (m : ℝ) * (1 / (2 : ℝ) ^ ampDiscretizeDepth m p alphaSq +
        3 / (((q * 2 ^ ampDiscretizeDepth m p alphaSq : ℕ) : ℝ) * Real.sqrt (alphaSq : ℝ))) ≤
        1 / (4 * (p : ℝ)) := by
  set g := ampDiscretizeDepth m p alphaSq
  have h9 : 9 ≤ g := le_max_left 9 _
  have hq1 : 1 ≤ q := NeZero.pos q
  have hM : 512 ≤ q * 2 ^ g := calc
    512 = 1 * 2 ^ 9 := by decide
    _ ≤ q * 2 ^ g := Nat.mul_le_mul hq1 (Nat.pow_le_pow_right (by omega) h9)
  refine ⟨hM, ?_⟩
  have hden_pos : (0 : ℝ) < (alphaSq.den : ℝ) := Nat.cast_pos.mpr alphaSq.pos
  have hnum_ge : (1 : ℝ) ≤ (alphaSq.num : ℝ) := by
    exact_mod_cast (Rat.num_pos.mpr halphaSq)
  have hα_ge : 1 / (alphaSq.den : ℝ) ≤ Real.sqrt (alphaSq : ℝ) := by
    have hsq_ge : (1 / (alphaSq.den : ℝ)) ^ 2 ≤ (alphaSq : ℝ) := by
      rw [Rat.cast_def, div_pow, one_pow, sq, ← div_div]
      refine (div_le_self (by positivity) (by exact_mod_cast alphaSq.pos)).trans ?_
      exact div_le_div_of_nonneg_right hnum_ge hden_pos.le
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_ge)
  have h2g_pos : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  have hqR_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hterm : 3 / (((q * 2 ^ g : ℕ) : ℝ) * Real.sqrt (alphaSq : ℝ)) ≤
      3 * (alphaSq.den : ℝ) / (2 : ℝ) ^ g := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀
      (mul_pos (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast halphaSq))) h2g_pos]
    have hmul : (1 : ℝ) ≤ (q : ℝ) * ((alphaSq.den : ℝ) * Real.sqrt (alphaSq : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (alphaSq.den : ℝ) * Real.sqrt (alphaSq : ℝ) := by
        simpa [one_div, mul_comm] using (div_le_iff₀ hden_pos).mp hα_ge
      nlinarith
    nlinarith
  have hpow : 4 * p * m * (1 + 3 * alphaSq.den) ≤ 2 ^ g :=
    ((Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _)).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right 9 _))
  have hpowR : (4 : ℝ) * (p : ℝ) * (m : ℝ) * (1 + 3 * (alphaSq.den : ℝ)) ≤ (2 : ℝ) ^ g := by
    have := (Nat.cast_le (α := ℝ)).mpr hpow
    push_cast at this
    exact this
  calc (m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * Real.sqrt (alphaSq : ℝ)))
      ≤ (m : ℝ) * (1 / (2 : ℝ) ^ g + 3 * (alphaSq.den : ℝ) / (2 : ℝ) ^ g) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) (Nat.cast_nonneg m)
    _ = (m : ℝ) * (1 + 3 * (alphaSq.den : ℝ)) / (2 : ℝ) ^ g := by ring
    _ ≤ 1 / (4 * (p : ℝ)) := by
          rw [div_le_div_iff₀ h2g_pos (by positivity), one_mul]
          linarith

/-- Overwhelming `1 / p`-to-`1 - (1 / 2) ^ t` all-secret search-LWE amplification for a discrete
rounded (`roundedGaussian q α`) solver `W`, composed via Regev Lemma 4.3 (`discretizeTorusSolver`).
Applies to every modulus `q ≥ 1` (`q ≥ 2` for non-trivial secrets) and every `0 < α ≤ 1`. -/
theorem succProb_amplifyTorusLWESolver_discretize_exp_ge {n m q g prec p t : ℕ} [NeZero q]
    (hp : 0 < p) (s : Fin n → ZMod q) {α : ℝ} (hα0 : 0 < α) (hα1 : α ^ 2 ≤ 1)
    (hM : 512 ≤ q * 2 ^ g) (hprec : 10 ≤ prec)
    (hdisc : (m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α)) ≤ 1 / (4 * (p : ℝ)))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : (p : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s' (roundedGaussian q α)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    1 - (1 / 2 : ℝ) ^ t ≤
      (((PMF.pi fun _ : Fin (ampTrials p t * m + ampVerSamples p t) =>
          torusGridLWESample q g s (torusGridGaussian q g α)).bind fun X =>
        ProbComp.eval (amplifyTorusLWESolver n q g m (ampRerandWidth n q p) prec
          (ampTrials p t) (discretizeTorusSolver q g W)
          (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hWtorus := succProb_discretizeTorusSolver_uniform_ge (g := g) hα0 W hW
  have hbase := succProb_amplifyTorusLWESolver_ge (width := ampRerandWidth n q p) (prec := prec)
    (trials := ampTrials p t) (mVer := ampVerSamples p t) s hα1 hM hprec
    (discretizeTorusSolver q g W) hWtorus
  have hloss := ampRerandWidth_loss_le n q hp
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have hpt : 1 / (2 * (p : ℝ)) ≤
      ((p : ℝ)⁻¹ - (m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α))) -
        (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ ampRerandWidth n q p := by
    have hsplit : (p : ℝ)⁻¹ - 1 / (4 * (p : ℝ)) - 1 / (4 * (p : ℝ)) = 1 / (2 * (p : ℝ)) := by
      field_simp
      ring
    linarith
  have htail := amp_exp_tail_le hp t hpt (by
    have h1 : 0 ≤ (m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α)) := by positivity
    have h2 : 0 ≤ (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ ampRerandWidth n q p := by positivity
    linarith)
  linarith

/-- Overwhelming `1 / p`-to-`1 - (1 / 2) ^ t` all-secret amplification for a word-level
`PrimeLWE.searchGame` solver `W`, composed via `wordSolverToListSolver` and Regev Lemma 4.3
`discretizeTorusSolver`. -/
theorem succProb_amplifyTorusLWESolver_primeSearchGame_exp_ge {n m q g prec p t : ℕ}
    [Fact (Nat.Prime q)] (hp : 0 < p) (s : Fin n → ZMod q)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ^ 2 ≤ 1) (hM : 512 ≤ q * 2 ^ g) (hprec : 10 ≤ prec)
    (hdisc : (m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * α)) ≤ 1 / (4 * (p : ℝ)))
    (W : List Bool → ProbComp (List Bool))
    (hW : (p : ℝ)⁻¹ ≤
      (Game.succProbability (PrimeLWE.searchGame n m q (roundedGaussian q α) W) : ℝ)) :
    1 - (1 / 2 : ℝ) ^ t ≤
      (((PMF.pi fun _ : Fin (ampTrials p t * m + ampVerSamples p t) =>
          torusGridLWESample q g s (torusGridGaussian q g α)).bind fun X =>
        ProbComp.eval (amplifyTorusLWESolver n q g m (ampRerandWidth n q p) prec
          (ampTrials p t) (discretizeTorusSolver q g (wordSolverToListSolver q W))
          (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal :=
  succProb_amplifyTorusLWESolver_discretize_exp_ge hp s hα0 hα1 hM hprec hdisc
    (wordSolverToListSolver q W)
    (hW.trans (succProb_wordSolverToListSolver_ge_primeSearchGame (roundedGaussian q α) W))

end SearchAmplification

/-! ### 4. Concrete Passing and Failing Boundary Witnesses -/

private theorem verifyTorusLWECheck_two_balanced (g : ℕ) (c : ℤ) (hc : (c : ZMod 2) = 1) :
    verifyTorusLWECheck 2 g 10 [c] [([0], 0), ([1], 2 ^ g)] = true ∧
    verifyTorusLWECheck 2 g 10 [0] [([0], 0), ([1], 2 ^ g)] = false := by
  have hlt : 2 ^ g < 2 * 2 ^ g := lt_mul_of_one_lt_left (by positivity) (by omega)
  have hval : ((2 ^ g : ℕ) : ZMod (2 * 2 ^ g)).val = 2 ^ g := ZMod.val_natCast_of_lt hlt
  have h00 := abs_torusSampleCos_div_sub_cos_le (n := 1) (q := 2) (g := g) (prec := 10) [c]
    (fun _ => 0, 0)
  have h01 := abs_torusSampleCos_div_sub_cos_le (n := 1) (q := 2) (g := g) (prec := 10) [c]
    (fun _ => 1, (2 ^ g : ℕ))
  have h10 := abs_torusSampleCos_div_sub_cos_le (n := 1) (q := 2) (g := g) (prec := 10) [0]
    (fun _ => 0, 0)
  have h11 := abs_torusSampleCos_div_sub_cos_le (n := 1) (q := 2) (g := g) (prec := 10) [0]
    (fun _ => 1, (2 ^ g : ℕ))
  have hpi : 2 * Real.pi * ((2 ^ g : ℕ) : ℝ) / ((2 * 2 ^ g : ℕ) : ℝ) = Real.pi := by
    have hpos : ((2 ^ g : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpos]
  simp only [torusGridSampleToList, List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_one,
    List.getD_cons_zero, Fin.val_zero, Int.cast_zero, zero_mul, one_mul, hc, liftToGrid,
    ZMod.val_zero, ZMod.val_one, Nat.cast_zero, sub_zero, sub_self, hval, mul_zero, zero_div,
    hpi, Real.cos_zero, Real.cos_pi, abs_le] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  constructor
  · rw [verifyTorusLWECheck, decide_eq_true_eq]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    exact_mod_cast (by linarith :
      ((2 : ℝ) * (2 : ℝ) ^ (10 : ℕ)) <
        50 * ((torusSampleCos 2 g 10 [c] ([0], 0) : ℝ) +
          (torusSampleCos 2 g 10 [c] ([1], 2 ^ g) : ℝ)))
  · rw [verifyTorusLWECheck, decide_eq_false_iff_not, not_lt]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    exact_mod_cast (by linarith :
      50 * ((torusSampleCos 2 g 10 [0] ([0], 0) : ℝ) +
        (torusSampleCos 2 g 10 [0] ([1], 2 ^ g) : ℝ)) ≤ (2 : ℝ) * (2 : ℝ) ^ (10 : ℕ))

-- Passing vs. failing concrete witnesses at `q = 2, g = 0, prec = 10` (`s' = s` passes, balanced
-- wrong candidate `s' ≠ s` fails, and empty batch rejects).
private example :
    verifyTorusLWECheck 2 0 10 [1] [([0], 0), ([1], 1)] = true ∧
    verifyTorusLWECheck 2 0 10 [0] [([0], 0), ([1], 1)] = false ∧
    verifyTorusLWECheck 2 0 10 [1] [] = false := by
  have ⟨ht, hf⟩ := verifyTorusLWECheck_two_balanced 0 1 (by decide)
  exact ⟨ht, hf, verifyTorusLWECheck_nil _ _ _ _⟩

-- Small-`g` (`q = 2, g = 8`, `q * 2 ^ g = 512`) passing vs. failing witness with negative signed
-- representative `cand = [-1]` (`≡ [1] (mod 2)`).
private example :
    verifyTorusLWECheck 2 8 10 [-1] [([0], 0), ([1], 256)] = true ∧
    verifyTorusLWECheck 2 8 10 [0] [([0], 0), ([1], 256)] = false :=
  verifyTorusLWECheck_two_balanced 8 (-1) (by decide)

-- Distributional soundness boundary witness at `q = 2, g = 0, prec = 9` for arbitrary noise `χ`,
-- plus composite-modulus (`q = 4, g = 0`) soundness for non-coprime difference `2 - 0 = 2`.
private example (χ₂ : PMF (ZMod (2 * 2 ^ 0))) (χ₄ : PMF (ZMod (4 * 2 ^ 0))) :
    (((PMF.pi fun _ : Fin 20000 =>
        torusGridLWESample 2 0 (fun _ : Fin 1 => (1 : ZMod 2)) χ₂).bind fun X =>
      ProbComp.eval (verifyTorusLWE 2 0 9 [0]
        (List.ofFn fun i => torusGridSampleToList (X i)))) true).toReal ≤ 1 / 2 ∧
    (((PMF.pi fun _ : Fin 20000 =>
        torusGridLWESample 4 0 (fun _ : Fin 1 => (0 : ZMod 4)) χ₄).bind fun X =>
      ProbComp.eval (verifyTorusLWE 4 0 9 [2]
        (List.ofFn fun i => torusGridSampleToList (X i)))) true).toReal ≤ 1 / 2 := by
  have hhalf : Real.exp (-(20000 : ℝ) / 20000) ≤ 1 / 2 := by
    simpa [show (-(20000 : ℝ) / 20000) = -((1 : ℕ) : ℝ) by norm_num] using
      Real.exp_le_half_pow 1 (by norm_num)
  have hne2 : (fun j : Fin 1 => (([0] : List ℤ).getD j.val 0 : ZMod 2)) ≠ fun _ => 1 := fun h => by
    have h0 := congrFun h 0
    simp at h0
  have hne4 : (fun j : Fin 1 => (([2] : List ℤ).getD j.val 0 : ZMod 4)) ≠ fun _ => 0 := fun h => by
    have h0 := congrFun h 0
    revert h0
    decide
  exact ⟨(verifyTorusLWE_soundness _ χ₂ [0] hne2 (by omega)).trans hhalf,
    (verifyTorusLWE_soundness _ χ₄ [2] hne4 (by omega)).trans hhalf⟩

-- Distributional completeness boundary witness at `q = 2, g = 8, prec = 10, β = 1` (`β ^ 2 = 1`)
-- with negative signed representative `cand = [-1]`.
private example :
    1 / 2 ≤
      (((PMF.pi fun _ : Fin 20000 =>
          torusGridLWESample 2 8 (fun _ : Fin 1 => (1 : ZMod 2))
            (torusGridGaussian 2 8 1)).bind fun X =>
        ProbComp.eval (verifyTorusLWE 2 8 10 [-1]
          (List.ofFn fun i => torusGridSampleToList (X i)))) true).toReal := by
  have hcomp := verifyTorusLWE_completeness (n := 1) (q := 2) (g := 8) (m := 20000) (prec := 10)
    (fun _ : Fin 1 => (1 : ZMod 2)) (β := 1) (by norm_num) [-1] (fun j => by
      fin_cases j
      decide) (by decide) (by omega)
  have hhalf : Real.exp (-(20000 : ℝ) / 20000) ≤ 1 / 2 := by
    simpa [show (-(20000 : ℝ) / 20000) = -((1 : ℕ) : ℝ) by norm_num] using
      Real.exp_le_half_pow 1 (by norm_num)
  linarith

-- Composed strict-PPT witness exercising `amplifyTorusLWESolver`, `discretizeTorusSolver`,
-- `ampRerandWidth`, `ampTrials`, and `ampDiscretizeDepth` on a concrete sample-reading solver.
private example :
    IsPPTOn (encProd (encProd encUnary (encProd encNat encRat)) encLWESamples) (encList encIntBin)
      (fun p =>
        let n := p.1.1
        let q := p.1.2.1
        let alphaSq := p.1.2.2
        let g := ampDiscretizeDepth n 2 alphaSq
        amplifyTorusLWESolver n q g n (ampRerandWidth n q 2) 10 (ampTrials 2 n)
          (discretizeTorusSolver q g fun samples =>
            pure ((samples.headD ([], 0)).1.map Int.ofNat)) p.2) := by
  let encCtx : (ℕ × ℕ × ℚ) ↪ List Bool := encProd encUnary (encProd encNat encRat)
  have hn : ComputableInPolyTime (fun c : ℕ × ℕ × ℚ => c.1) encCtx encUnary := fst _ _
  have hq : ComputableInPolyTime (fun c : ℕ × ℕ × ℚ => c.2.1) encCtx encNat :=
    (fst _ _).comp (snd _ _)
  have ha : ComputableInPolyTime (fun c : ℕ × ℕ × ℚ => c.2.2) encCtx encRat :=
    (snd _ _).comp (snd _ _)
  have hg := computableInPolyTime_ampDiscretizeDepth hn (const 2) ha
  have hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => pure ((p.2.headD ([], 0)).1.map Int.ofNat)) := by
    have hhead : ComputableInPolyTime
        (fun l : List (List ℕ × ℕ) => (l.getD 0 ([], 0)).1) encLWESamples (encList encNat) := by
      realize_ppt
    have hdet : ComputableInPolyTime
        (fun l : List (List ℕ × ℕ) => (l.headD ([], 0)).1.map Int.ofNat)
        encLWESamples (encList encIntBin) := by
      have heq : (fun l : List (List ℕ × ℕ) => (l.headD ([], 0)).1.map Int.ofNat) =
          fun l => (l.getD 0 ([], 0)).1.map Int.ofNat := funext fun l => by cases l <;> rfl
      rw [heq]
      exact mapWithInput hhead (intBin_natCast.comp (snd _ encNat))
    exact (hdet.comp (snd encCtx encLWESamples)).isPPTOn
  have hdisc := isPPTOn_discretizeTorusSolver (encCtx := encCtx)
    (W := fun _ s => pure ((s.headD ([], 0)).1.map Int.ofNat)) hq hg hW
  exact isPPTOn_amplifyTorusLWESolver (encCtx := encCtx)
    (W := fun c => discretizeTorusSolver c.2.1 (ampDiscretizeDepth c.1 2 c.2.2)
      (fun s => pure ((s.headD ([], 0)).1.map Int.ofNat)))
    hn hq hg hn (computableInPolyTime_ampRerandWidth hn hq (const 2)) (const 10)
    (computableInPolyTime_ampTrials (const 2) hn) hdisc

end Cslib.Crypto
