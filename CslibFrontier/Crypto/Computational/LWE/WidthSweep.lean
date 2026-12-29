/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.LWE.Rerandomize
public import CslibFrontier.Crypto.Computational.LWE.VerifyAndAmplify
public import CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE
public import CslibFrontier.Crypto.Computational.Lattice.RegevTorusSampler

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.ClogReal
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Ring

/-!
# Unknown-Width Search-LWE Sweep on Fine-Grid Torus Samples

Independent, unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]),
formalizing a full `[0, α²]` unknown-width search-LWE sweep on the discrete fine-grid torus sample
space `(Fin n → ZMod q) × ZMod (q * 2 ^ g)` of `CslibFrontier.Crypto.Computational.LWE.TorusGrid`.
This module is **not** registered in `CslibFrontierResults/` and claims no exact theorem-level
correspondence with [Regev2009].

Given a classical uniform strict-PPT single-width `√alphaSq`, `(p : ℝ)⁻¹`-success uniform-secret
search-LWE solver `W` (on fine-grid torus, rounded-Gaussian, or word-level `PrimeLWE.searchGame`
inputs), `sweepWidthTorusLWESolver` sweeps `gridSteps + 1` squared added-noise levels across
`[0, α²]` (short-circuiting `j = 0` without calling `sampleZ`), rerandomizes each block via
`rerandomizeTorusLWESolver`, and filters the flattened candidate grid against fresh samples via
`verifyTorusLWECheck` to recover every fixed secret `s` with probability at least `1 - (1 / 2) ^ t`
for every unknown width `0 ≤ β ≤ √alphaSq`.

## Scope and model boundaries

* **Classical strict-PPT solver `W`:** The assumed single-width search-LWE solver `W` is a
  classical uniform strict-PPT algorithm (`IsPPTOn`), not a quantum oracle, and the resulting
  unknown-width solver `sweepWidthTorusLWESolver` is classical strict-PPT (`IsPPTOn`).
* **Discrete fine-grid torus and rounded-Gaussian noise:** Samples live on the discrete fine grid
  `ZMod (q * 2 ^ g)` (`torusGridGaussian q g β`) or `ZMod q` (`roundedGaussian q √alphaSq`) rather
  than the continuous torus Gaussian `Ψ_α`.
* **Search-LWE only:** Treats unknown-width recovery for search-LWE; search-to-decision and
  quantum `DGS` / `SIVP` / `GapSVP` reductions are outside this module (downstream reductions in
  `RegevSingleWidth` remain in `IsHybridQPTOn` rather than `BQP`, with `2 * √n` rather than
  `√(2 * n)`).

## Main definitions

* `Cslib.Crypto.sweepGridSteps`, `Cslib.Crypto.sweepAddedNoiseSq`,
  `Cslib.Crypto.sweepRerandWidth`, `Cslib.Crypto.sweepNoisePrec`, `Cslib.Crypto.sweepGridDepth`,
  `Cslib.Crypto.sweepVerSamples`, `Cslib.Crypto.sweepTotalSamples`: polynomial-size parameter
  schedules for unknown-width sweeping across `[0, α²]`.
* `Cslib.Crypto.sweepWidthTorusLWESolver`: strict-PPT unknown-width search-LWE solver on fine-grid
  torus samples.

## Main results

* `Cslib.Crypto.computableInPolyTime_sweepGridSteps`,
  `Cslib.Crypto.computableInPolyTime_sweepRerandWidth`,
  `Cslib.Crypto.computableInPolyTime_sweepNoisePrec`,
  `Cslib.Crypto.computableInPolyTime_sweepGridDepth`,
  `Cslib.Crypto.computableInPolyTime_sweepVerSamples`,
  `Cslib.Crypto.computableInPolyTime_sweepTotalSamples`,
  `Cslib.Crypto.isPPTOn_sweepWidthTorusLWESolver`: polynomial-time schedule certificates and
  unconditional strict-PPT certificate.
* `Cslib.Crypto.eval_sweepWidthTorusLWESolver_pi`: exact product-measure factorization of
  `sweepWidthTorusLWESolver` into independent trial blocks and fresh verification samples.
* `Cslib.Crypto.succProb_discretizeTorusSolver_sweepGridDepth_ge`,
  `Cslib.Crypto.succProb_sweepWidthTorusLWESolver_of_seven_eighths`: discretization and amplified
  unknown-width recovery bounds.
* `Cslib.Crypto.succProb_sweepWidthTorusLWESolver_exp_ge`,
  `Cslib.Crypto.succProb_sweepWidthTorusLWESolver_discretize_exp_ge`,
  `Cslib.Crypto.succProb_sweepWidthTorusLWESolver_primeSearchGame_exp_ge`: concrete all-secret,
  all-width (`0 ≤ β ≤ √alphaSq`) `1 - (1 / 2) ^ t` recovery bounds on fine-grid torus,
  rounded-Gaussian, and `PrimeLWE.searchGame` inputs.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDFs and are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.LWE.TorusGrid Cslib.Probability Cslib.Probability.PMF Cslib.ProbComp
open ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal Real Cslib.Crypto.LWE.TorusGrid RoundedGaussianInput

/-! ### 1. Parameter Schedules and Strict-PPT Solver (`sweepWidthTorusLWESolver`) -/

section SweepDefs

/-- Number of squared-width grid steps `4 * (m + 1) * (p + 1)` covering `[0, α²]`. -/
@[expose] def sweepGridSteps (m p : ℕ) : ℕ := 4 * (m + 1) * (p + 1)

/-- Rational added squared noise width `j * alphaSq / gridSteps` at grid index `j`. -/
@[expose] def sweepAddedNoiseSq (alphaSq : ℚ) (gridSteps j : ℕ) : ℚ :=
  (j : ℚ) * alphaSq / (gridSteps : ℚ)

/-- At `j = 0`, the added squared noise width is `0`. -/
@[simp, scoped grind =]
theorem sweepAddedNoiseSq_zero (alphaSq : ℚ) (gridSteps : ℕ) :
    sweepAddedNoiseSq alphaSq gridSteps 0 = 0 := by simp [sweepAddedNoiseSq]

/-- At `j = gridSteps` (`0 < gridSteps`), the added squared noise width equals `alphaSq`. -/
@[simp, scoped grind =]
theorem sweepAddedNoiseSq_self (alphaSq : ℚ) {gridSteps : ℕ} (h : 0 < gridSteps) :
    sweepAddedNoiseSq alphaSq gridSteps gridSteps = alphaSq := by
  rw [sweepAddedNoiseSq, mul_div_cancel_left₀ alphaSq (Nat.cast_ne_zero.mpr h.ne')]

/-- Rerandomization sampling bit-width keeping `n * q / 2 ^ width ≤ 1 / (8 * p)`. -/
@[expose] def sweepRerandWidth (n q p : ℕ) : ℕ := Nat.clog 2 (8 * n * q * p + 1)

/-- Per-sample fine-grid noise-addition precision keeping `m * (1 / 2) ^ prec ≤ 1 / (16 * p)`. -/
@[expose] def sweepNoisePrec (m p : ℕ) : ℕ := Nat.clog 2 (16 * m * p + 1)

/-- Fine-grid torus depth deep enough for `512 ≤ q * 2 ^ g`, fine-grid convolution at `γ₁`, and
rounded-Gaussian discretization at `√alphaSq`. -/
@[expose] def sweepGridDepth (m p : ℕ) (alphaSq : ℚ) : ℕ :=
  max 9 (Nat.clog 2 (16 * p * m * (1 + 3 * alphaSq.den) * sweepGridSteps m p + 1))

/-- Fresh independent verification sample count for `sweepWidthTorusLWESolver`. -/
@[expose] def sweepVerSamples (m p t : ℕ) : ℕ :=
  20000 * (t + 1 + Nat.clog 2 ((sweepGridSteps m p + 1) * ampTrials p t + 1))

/-- Total fine-grid torus LWE samples consumed by `sweepWidthTorusLWESolver`. -/
@[expose] def sweepTotalSamples (m p t : ℕ) : ℕ :=
  ampTrials p t * m + sweepVerSamples m p t

/-- Single trial of `sweepWidthTorusLWESolver`: adds rounded fine-grid Gaussian noise of squared
width `gammaSq` (short-circuiting `gammaSq ≤ 0`) and invokes `rerandomizeTorusLWESolver`. -/
private noncomputable def sweepTrial (n q g width noisePrec : ℕ) (gammaSq : ℚ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (block : List (List ℕ × ℕ)) : ProbComp (List ℤ) :=
  let inp := RoundedGaussianInput.ofPrecision noisePrec (q * 2 ^ g) gammaSq 0
  addTorusGridNoiseSamples q g gammaSq inp.gridBits inp.tail inp.prec inp.maxTrials block >>=
    rerandomizeTorusLWESolver n q g width W

/-- Strict-PPT unknown-width search-LWE solver on fine-grid torus samples (unregistered rule-2
intermediate step toward `#23186`, after [Regev2009]): sweeps `j = 0, ..., gridSteps` across
squared added noise `j * alphaSq / gridSteps` (reusing `trials` disjoint `m`-sample blocks,
short-circuiting `j = 0` without calling `sampleZ`) and returns the first flattened candidate
passing `verifyTorusLWECheck`. -/
noncomputable def sweepWidthTorusLWESolver
    (n q g m width prec trials gridSteps noisePrec : ℕ) (alphaSq : ℚ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (samples : List (List ℕ × ℕ)) : ProbComp (List ℤ) := do
  let verSamples := samples.drop (trials * m)
  let candsGrid ← (List.range (gridSteps + 1)).mapM fun j =>
    (List.range trials).mapM fun r =>
      sweepTrial n q g width noisePrec (sweepAddedNoiseSq alphaSq gridSteps j) W
        ((samples.drop (r * m)).take m)
  pure ((candsGrid.flatten.find? fun cand =>
    verifyTorusLWECheck q g prec cand verSamples).getD (List.replicate n 0))

section SweepPPT

attribute [local irreducible] encRat encIntBin encNat encUnary RoundedGaussianInput.enc

/-- Polynomial-time certificate for `sweepGridSteps`. -/
@[fun_prop]
theorem computableInPolyTime_sweepGridSteps {α : Type} {encIn : α ↪ List Bool} {m p : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun a => sweepGridSteps (m a) (p a)) encIn encUnary := by
  realize_ppt [sweepGridSteps]

/-- Polynomial-time certificate for `sweepRerandWidth`. -/
@[fun_prop]
theorem computableInPolyTime_sweepRerandWidth {α : Type} {encIn : α ↪ List Bool}
    {n q p : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat) (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun a => sweepRerandWidth (n a) (q a) (p a)) encIn encUnary := by
  have _ := unary_to_binary.comp hn
  have _ := unary_to_binary.comp hp
  exact binary_clog_two.comp (show ComputableInPolyTime
    (fun a => 8 * n a * q a * p a + 1) encIn encNat by realize_ppt)

/-- Polynomial-time certificate for `sweepNoisePrec`. -/
@[fun_prop]
theorem computableInPolyTime_sweepNoisePrec {α : Type} {encIn : α ↪ List Bool} {m p : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun a => sweepNoisePrec (m a) (p a)) encIn encUnary :=
  binary_clog_two.comp (unary_to_binary.comp (show ComputableInPolyTime
    (fun a => 16 * m a * p a + 1) encIn encUnary by realize_ppt))

/-- Polynomial-time certificate for `sweepGridDepth`. -/
@[fun_prop]
theorem computableInPolyTime_sweepGridDepth {α : Type} {encIn : α ↪ List Bool}
    {m p : α → ℕ} {alphaSq : α → ℚ}
    (hm : ComputableInPolyTime m encIn encUnary) (hp : ComputableInPolyTime p encIn encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encIn encRat) :
    ComputableInPolyTime (fun a => sweepGridDepth (m a) (p a) (alphaSq a)) encIn encUnary := by
  have _ := unary_to_binary.comp hm
  have _ := unary_to_binary.comp hp
  have _ := rat_den.comp halphaSq
  have _ := unary_to_binary.comp (computableInPolyTime_sweepGridSteps hm hp)
  have hclog : ComputableInPolyTime
      (fun a => Nat.clog 2
        (16 * p a * m a * (1 + 3 * (alphaSq a).den) * sweepGridSteps (m a) (p a) + 1))
      encIn encUnary := binary_clog_two.comp (by realize_ppt)
  exact (show ComputableInPolyTime
      (fun a => if 9 ≤ Nat.clog 2
          (16 * p a * m a * (1 + 3 * (alphaSq a).den) * sweepGridSteps (m a) (p a) + 1)
        then Nat.clog 2
          (16 * p a * m a * (1 + 3 * (alphaSq a).den) * sweepGridSteps (m a) (p a) + 1)
        else 9) encIn encUnary by realize_ppt).of_enc_eq fun a =>
    congrArg encUnary (by
      unfold sweepGridDepth
      by_cases h : 9 ≤ Nat.clog 2
          (16 * p a * m a * (1 + 3 * (alphaSq a).den) * sweepGridSteps (m a) (p a) + 1)
      · simp [h]
      · simp [h, max_eq_left (Nat.le_of_not_le h)])

/-- Polynomial-time certificate for `sweepVerSamples`. -/
@[fun_prop]
theorem computableInPolyTime_sweepVerSamples {α : Type} {encIn : α ↪ List Bool}
    {m p t : α → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun a => sweepVerSamples (m a) (p a) (t a)) encIn encUnary := by
  have _ : ComputableInPolyTime
      (fun a => Nat.clog 2 ((sweepGridSteps (m a) (p a) + 1) * ampTrials (p a) (t a) + 1))
      encIn encUnary := binary_clog_two.comp (unary_to_binary.comp (by realize_ppt))
  realize_ppt [sweepVerSamples]

/-- Polynomial-time certificate for `sweepTotalSamples`. -/
@[fun_prop]
theorem computableInPolyTime_sweepTotalSamples {α : Type} {encIn : α ↪ List Bool}
    {m p t : α → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun a => sweepTotalSamples (m a) (p a) (t a)) encIn encUnary := by
  realize_ppt [sweepTotalSamples]

/-- Unconditional strict-PPT certificate for `sweepWidthTorusLWESolver`. -/
@[program_certificate]
theorem isPPTOn_sweepWidthTorusLWESolver {α : Type} {encCtx : α ↪ List Bool}
    {n q g m width prec trials gridSteps noisePrec : α → ℕ} {alphaSq : α → ℚ}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hn : ComputableInPolyTime n encCtx encUnary) (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary) (hm : ComputableInPolyTime m encCtx encUnary)
    (hwidth : ComputableInPolyTime width encCtx encUnary)
    (hprec : ComputableInPolyTime prec encCtx encUnary)
    (htrials : ComputableInPolyTime trials encCtx encUnary)
    (hgridSteps : ComputableInPolyTime gridSteps encCtx encUnary)
    (hnoisePrec : ComputableInPolyTime noisePrec encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => sweepWidthTorusLWESolver (n p.1) (q p.1) (g p.1) (m p.1) (width p.1)
        (prec p.1) (trials p.1) (gridSteps p.1) (noisePrec p.1) (alphaSq p.1) (W p.1) p.2) := by
  let encIn := encProd encCtx encLWESamples
  let encJ := encProd encIn encUnary
  let encJR := encProd encJ encUnary
  have hctxJ : ComputableInPolyTime (fun x : (α × List (List ℕ × ℕ)) × ℕ => x.1.1) encJ encCtx := by
    realize_ppt
  have _ : ComputableInPolyTime (fun x : (α × List (List ℕ × ℕ)) × ℕ => (x.2 : ℚ)) encJ encRat :=
    rat_natCast.comp (unary_to_binary.comp (snd encIn encUnary))
  have _ : ComputableInPolyTime (fun x : (α × List (List ℕ × ℕ)) × ℕ => (gridSteps x.1.1 : ℚ))
      encJ encRat := rat_natCast.comp (unary_to_binary.comp (hgridSteps.comp hctxJ))
  have hgam : ComputableInPolyTime
      (fun x : (α × List (List ℕ × ℕ)) × ℕ =>
        sweepAddedNoiseSq (alphaSq x.1.1) (gridSteps x.1.1) x.2) encJ encRat := by
    realize_ppt [sweepAddedNoiseSq]
  have hM : ComputableInPolyTime (fun x : (α × List (List ℕ × ℕ)) × ℕ => q x.1.1 * 2 ^ g x.1.1)
      encJ encNat := by realize_ppt
  have hinp := computableInPolyTime_roundedGaussianInput_ofPrecision (hnoisePrec.comp hctxJ) hM hgam
    (const 0)
  have hadd := isPPTOn_addTorusGridNoiseSamples (hq.comp hctxJ) (hg.comp hctxJ) hgam
    (RoundedGaussianInput.enc_gridBits_polyTime hinp) (RoundedGaussianInput.enc_tail_polyTime hinp)
    (RoundedGaussianInput.enc_prec_polyTime hinp) (RoundedGaussianInput.enc_maxTrials_polyTime hinp)
  have hslice : ComputableInPolyTime
      (fun y : ((α × List (List ℕ × ℕ)) × ℕ) × ℕ =>
        (y.1, (y.1.1.2.drop (y.2 * m y.1.1.1)).take (m y.1.1.1)))
      encJR (encProd encJ encLWESamples) := by realize_ppt
  have hrerand : IsPPTOn (encProd encJR encLWESamples) (encList encIntBin)
      (fun y => rerandomizeTorusLWESolver (n y.1.1.1.1) (q y.1.1.1.1) (g y.1.1.1.1)
        (width y.1.1.1.1) (W y.1.1.1.1) y.2) :=
    (isPPTOn_rerandomizeTorusLWESolver hn hq hg hwidth hW).preprocess
      (prepare := fun y : (((α × List (List ℕ × ℕ)) × ℕ) × ℕ) × List (List ℕ × ℕ) =>
        (y.1.1.1.1, y.2)) (by realize_ppt)
  have hrow : IsPPTOn encJ (encList (encList encIntBin))
      (fun x => (List.range (trials x.1.1)).mapM fun r =>
        sweepTrial (n x.1.1) (q x.1.1) (g x.1.1) (width x.1.1) (noisePrec x.1.1)
          (sweepAddedNoiseSq (alphaSq x.1.1) (gridSteps x.1.1) x.2) (W x.1.1)
          ((x.1.2.drop (r * m x.1.1)).take (m x.1.1))) :=
    IsPPTOn.mapMWith ((hadd.preprocess hslice).bind_with hrerand) (by realize_ppt)
  have hpick : ComputableInPolyTime
      (fun r : (α × List (List ℕ × ℕ)) × List (List ℤ) =>
        (r.2.find? fun cand => verifyTorusLWECheck (q r.1.1) (g r.1.1) (prec r.1.1) cand
          (r.1.2.drop (trials r.1.1 * m r.1.1))).getD (List.replicate (n r.1.1) 0))
      (encProd encIn (encList (encList encIntBin))) (encList encIntBin) := by realize_ppt
  have hflat : ComputableInPolyTime
      (fun r : (α × List (List ℕ × ℕ)) × List (List (List ℤ)) => (r.1, r.2.flatten))
      (encProd encIn (encList (encList (encList encIntBin))))
      (encProd encIn (encList (encList encIntBin))) := by realize_ppt
  exact (IsPPTOn.mapMWith hrow (by realize_ppt)).bind_with (hpick.comp hflat).isPPTOn

end SweepPPT

end SweepDefs

/-! ### 2. Product Factorization and Unknown-Width Recovery Bounds -/

section SweepBounds

/-- Exact pointwise `PMF` unfolding of `sweepWidthTorusLWESolver` for any sample list. -/
theorem eval_sweepWidthTorusLWESolver {n q g m width prec trials gridSteps noisePrec : ℕ}
    (alphaSq : ℚ) (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (samples : List (List ℕ × ℕ)) :
    ProbComp.eval (sweepWidthTorusLWESolver n q g m width prec trials gridSteps noisePrec alphaSq
      W samples) =
    (PMF.piFin fun j : Fin (gridSteps + 1) => PMF.piFin fun r : Fin trials =>
      let gammaSq := sweepAddedNoiseSq alphaSq gridSteps j.val
      let inp := RoundedGaussianInput.ofPrecision noisePrec (q * 2 ^ g) gammaSq 0
      ProbComp.eval (addTorusGridNoiseSamples q g gammaSq inp.gridBits inp.tail inp.prec
          inp.maxTrials ((samples.drop (r.val * m)).take m) >>=
        rerandomizeTorusLWESolver n q g width W)).map fun C =>
      (((List.ofFn fun j => List.ofFn (C j)).flatten).find? fun cand =>
        verifyTorusLWECheck q g prec cand (samples.drop (trials * m))).getD
          (List.replicate n 0) := by
  simp only [sweepWidthTorusLWESolver, sweepTrial, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_mapM_range]
  rw [PMF.piFin_map _ (fun _ => List.ofFn), PMF.map_comp, PMF.bind_map]
  simp only [PMF.map, Function.comp_def]

/-- Exact product-measure factorization of `sweepWidthTorusLWESolver`: under `trials * m + mVer`
i.i.d. samples from `μ`, the solver factors into `trials` independent `m`-sample blocks (reused
across all `gridSteps + 1` added-noise levels) followed by an independent `mVer`-sample
`verifyTorusLWECheck` selection over the flattened candidate grid. -/
theorem eval_sweepWidthTorusLWESolver_pi {n q g m width prec trials gridSteps noisePrec mVer : ℕ}
    [NeZero q] (alphaSq : ℚ) (μ : PMF ((Fin n → ZMod q) × ZMod (q * 2 ^ g)))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
    ((PMF.pi fun _ : Fin (trials * m + mVer) => μ).bind fun X =>
      ProbComp.eval (sweepWidthTorusLWESolver n q g m width prec trials gridSteps noisePrec alphaSq
        W (List.ofFn fun i => torusGridSampleToList (X i)))) =
    ((PMF.pi fun _ : Fin trials => PMF.pi fun _ : Fin m => μ).bind fun Bs =>
      PMF.piFin fun j : Fin (gridSteps + 1) =>
        PMF.piFin fun r : Fin trials =>
          let gammaSq := sweepAddedNoiseSq alphaSq gridSteps j.val
          let inp := RoundedGaussianInput.ofPrecision noisePrec (q * 2 ^ g) gammaSq 0
          ProbComp.eval (addTorusGridNoiseSamples q g gammaSq inp.gridBits inp.tail inp.prec
              inp.maxTrials (List.ofFn fun k => torusGridSampleToList (Bs r k)) >>=
            rerandomizeTorusLWESolver n q g width W)).bind fun C =>
      (PMF.pi fun _ : Fin mVer => μ).map fun V =>
        (((List.ofFn fun j => List.ofFn (C j)).flatten).find? fun cand =>
          verifyTorusLWECheck q g prec cand (List.ofFn fun i => torusGridSampleToList (V i))).getD
          (List.replicate n 0) := by
  let sel (V : Fin mVer → (Fin n → ZMod q) × ZMod (q * 2 ^ g))
      (C : Fin (gridSteps + 1) → Fin trials → List ℤ) : List ℤ :=
    (((List.ofFn fun j => List.ofFn (C j)).flatten).find? fun cand =>
      verifyTorusLWECheck q g prec cand (List.ofFn fun i => torusGridSampleToList (V i))).getD
      (List.replicate n 0)
  have hsplit : (PMF.pi fun _ : Fin (trials * m + mVer) => μ) =
      (PMF.pi fun _ : Fin (trials * m) ⊕ Fin mVer => μ).map
        (fun Y i => Y (finSumFinEquiv.symm i)) := by
    simpa only [Equiv.symm_symm] using (pi_map_comp_equiv μ finSumFinEquiv.symm).symm
  have hstep (Y : Fin (trials * m) ⊕ Fin mVer → (Fin n → ZMod q) × ZMod (q * 2 ^ g)) :
      ProbComp.eval (sweepWidthTorusLWESolver n q g m width prec trials gridSteps noisePrec alphaSq
        W (List.ofFn fun i => torusGridSampleToList (Y (finSumFinEquiv.symm i)))) =
      (PMF.piFin fun j : Fin (gridSteps + 1) =>
        PMF.piFin fun r : Fin trials =>
          ProbComp.eval (sweepTrial n q g width noisePrec
            (sweepAddedNoiseSq alphaSq gridSteps j.val) W
            (List.ofFn fun k => torusGridSampleToList
              (Y (.inl (finProdFinEquiv (r, k))))))).map (sel fun i => Y (.inr i)) := by
    simp only [sweepWidthTorusLWESolver, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_mapM_range, Cslib.ForMathlib.List.drop_ofFn_finSumFinEquiv,
      Equiv.symm_apply_apply, sel]
    have hinner (j : Fin (gridSteps + 1)) :
        (PMF.piFin fun r : Fin trials =>
          ProbComp.eval (sweepTrial n q g width noisePrec
            (sweepAddedNoiseSq alphaSq gridSteps j.val) W
            (((List.ofFn fun i => torusGridSampleToList (Y (finSumFinEquiv.symm i))).drop
              (r.val * m)).take m))).map List.ofFn =
        (PMF.piFin fun r : Fin trials =>
          ProbComp.eval (sweepTrial n q g width noisePrec
            (sweepAddedNoiseSq alphaSq gridSteps j.val) W
            (List.ofFn fun k => torusGridSampleToList
              (Y (.inl (finProdFinEquiv (r, k))))))).map List.ofFn := by
      congr 2
      funext r
      rw [Cslib.ForMathlib.List.take_drop_ofFn_finSumFinEquiv (f := fun i =>
        torusGridSampleToList (Y (finSumFinEquiv.symm i))) r]
      simp only [Equiv.symm_apply_apply]
    simp_rw [hinner]
    rw [PMF.piFin_map _ (fun _ => List.ofFn), PMF.map_comp, PMF.bind_map]
    simp only [PMF.map, Function.comp_def]
  rw [hsplit, PMF.bind_map]
  simp_rw [Function.comp_def, hstep]
  rw [bind_pi_sum (fun _ : Fin (trials * m) ⊕ Fin mVer => μ)
    (fun Xblk V => (PMF.piFin fun j : Fin (gridSteps + 1) =>
      PMF.piFin fun r : Fin trials =>
        ProbComp.eval (sweepTrial n q g width noisePrec (sweepAddedNoiseSq alphaSq gridSteps j.val)
          W (List.ofFn fun k => torusGridSampleToList
            (Xblk (finProdFinEquiv (r, k)))))).map (sel V)),
    ← pi_map_finProdFinEquiv μ trials m, PMF.bind_map]
  pmf_swap

private theorem sweepGridSteps_pos (m p : ℕ) : 0 < sweepGridSteps m p :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos m)) (Nat.succ_pos p)

private theorem two_pow_sweepGridDepth_ge {m p g : ℕ} {alphaSq : ℚ}
    (hg : sweepGridDepth m p alphaSq ≤ g) :
    (16 : ℝ) * p * m * (1 + 3 * alphaSq.den) * sweepGridSteps m p ≤ (2 : ℝ) ^ g := by
  exact_mod_cast ((Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _)).trans
    (Nat.pow_le_pow_right two_pos ((le_max_right 9 _).trans hg))

/-- Any fine-grid depth `g ≥ sweepGridDepth m p alphaSq` keeps the `m`-sample discretization
total-variation loss at width `√alphaSq` at most `1 / (8 * p)`. -/
private theorem sweepGridDepth_disc_le {q m p : ℕ} [NeZero q] (hp : 0 < p) {alphaSq : ℚ}
    (halphaSq : 0 < alphaSq) {g : ℕ} (hg : sweepGridDepth m p alphaSq ≤ g) :
    (m : ℝ) * (1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) * √(alphaSq : ℝ))) ≤
      1 / (8 * (p : ℝ)) := by
  have hG : (1 : ℝ) ≤ sweepGridSteps m p := Nat.one_le_cast.mpr (sweepGridSteps_pos m p)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have h2g : (16 : ℝ) * p * m * (1 + 3 * alphaSq.den) ≤ (2 : ℝ) ^ g := by
    nlinarith [two_pow_sweepGridDepth_ge hg,
      show (0 : ℝ) ≤ (p : ℝ) * m * (1 + 3 * alphaSq.den) by positivity]
  have hterm : 3 / (((q * 2 ^ g : ℕ) : ℝ) * √(alphaSq : ℝ)) ≤ 3 * alphaSq.den / (2 : ℝ) ^ g := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀
      (mul_pos (by positivity) (Real.sqrt_pos.mpr (Rat.cast_pos.mpr halphaSq))) (by positivity)]
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr alphaSq.pos : (0 : ℝ) < alphaSq.den)).mp
      (Cslib.ForMathlib.Real.one_div_den_le_sqrt_rat halphaSq)
    nlinarith [mul_le_mul hq1 h1 zero_le_one (by positivity), pow_pos (zero_lt_two (α := ℝ)) g]
  refine (mul_le_mul_of_nonneg_left (show 1 / (2 : ℝ) ^ g + 3 / (((q * 2 ^ g : ℕ) : ℝ) *
    √(alphaSq : ℝ)) ≤ (1 + 3 * alphaSq.den) / (2 : ℝ) ^ g by
      linarith [add_div (1 : ℝ) (3 * alphaSq.den) ((2 : ℝ) ^ g)]) (Nat.cast_nonneg m)).trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (1 + 3 * alphaSq.den) * p by positivity]

/-- Any fine-grid depth `g ≥ sweepGridDepth m p alphaSq` keeps the `m`-sample fine-grid convolution
loss at every positive sweep grid point `1 ≤ j` at most `1 / (16 * p)`. -/
private theorem sweepGridDepth_conv_le {q m p : ℕ} [NeZero q] (hp : 0 < p) {alphaSq : ℚ}
    (halphaSq : 0 < alphaSq) {g : ℕ} (hg : sweepGridDepth m p alphaSq ≤ g) {j : ℕ} (hj : 1 ≤ j)
    (β : ℝ) :
    (m : ℝ) * (1 / (2 * ((q * 2 ^ g : ℕ) : ℝ) *
      max β √(sweepAddedNoiseSq alphaSq (sweepGridSteps m p) j : ℝ))) ≤ 1 / (16 * (p : ℝ)) := by
  have ⟨hq, hG0⟩ : 0 < q ∧ 0 < sweepGridSteps m p := ⟨NeZero.pos q, sweepGridSteps_pos m p⟩
  refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (b := 1 / ((alphaSq.den : ℝ) * sweepGridSteps m p))
      (le_trans (Real.le_sqrt_of_sq_le ?_) (le_max_right β _)) (by positivity)))
    (Nat.cast_nonneg m)).trans ?_
  · rw [sweepAddedNoiseSq, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
      Rat.cast_def, ← mul_div_assoc, div_div, div_pow, one_pow, sq, ← div_div]
    gcongr
    exact ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.mul_pos alphaSq.pos hG0)).trans
      (by exact_mod_cast (show (1 : ℤ) ≤ j * alphaSq.num by nlinarith [Rat.num_pos.mpr halphaSq]))
  rw [mul_one_div, mul_one_div, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [two_pow_sweepGridDepth_ge hg, show (2 : ℝ) ^ g ≤ 2 * ((q * 2 ^ g : ℕ) : ℝ) by
    exact_mod_cast (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_mul_of_pos_left _ two_pos),
    show (0 : ℝ) ≤ (p : ℝ) * m * sweepGridSteps m p * (1 + 2 * alphaSq.den) by positivity]

/-- Squared-width grid approximation: for every `0 ≤ β < √alphaSq`, there exists a positive grid
index `1 ≤ j ≤ sweepGridSteps m p` overshooting `alphaSq` with `m`-sample Gaussian width-mismatch
loss at most `1 / (8 * p)`. -/
private theorem exists_sweepGridStep_le {m p : ℕ} (hp : 0 < p) {alphaSq : ℚ}
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_lt : β < √(alphaSq : ℝ)) :
    let G := sweepGridSteps m p
    ∃ j : Fin (G + 1), 1 ≤ j.val ∧
      (alphaSq : ℝ) ≤ β ^ 2 + (sweepAddedNoiseSq alphaSq G j.val : ℝ) ∧
      (m : ℝ) * (1 - √(alphaSq : ℝ) / √(β ^ 2 + (sweepAddedNoiseSq alphaSq G j.val : ℝ))) ≤
        1 / (8 * (p : ℝ)) := by
  intro G
  have hαR : (0 : ℝ) < (alphaSq : ℝ) := Real.sqrt_pos.mp (hβ0.trans_lt hβ_lt)
  have hG_pos : (0 : ℝ) < G := Nat.cast_pos.mpr (sweepGridSteps_pos m p)
  set x : ℝ := (G : ℝ) * ((alphaSq : ℝ) - β ^ 2) / (alphaSq : ℝ)
  set jNat : ℕ := Nat.ceil x
  have hx0 : 0 < x := div_pos (mul_pos hG_pos
    (sub_pos.mpr ((Real.sq_sqrt hαR.le) ▸ pow_lt_pow_left₀ hβ_lt hβ0 two_ne_zero))) hαR
  set b : ℝ := β ^ 2 + (sweepAddedNoiseSq alphaSq G jNat : ℝ)
  have hbG : b * G = β ^ 2 * G + jNat * (alphaSq : ℝ) := by
    simp only [b, sweepAddedNoiseSq, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, add_mul,
      div_mul_cancel₀ _ hG_pos.ne']
  have hlo : (alphaSq : ℝ) ≤ b := by nlinarith [(div_le_iff₀ hαR).mp (Nat.le_ceil x)]
  refine ⟨⟨jNat, Nat.lt_succ_of_le (Nat.ceil_le.mpr <| (div_le_iff₀ hαR).mpr
    (mul_le_mul_of_nonneg_left (by nlinarith) hG_pos.le))⟩, Nat.ceil_pos.mpr hx0, hlo,
    (mul_le_mul_of_nonneg_left (c := 1 / (2 * (G : ℝ))) ?_ (Nat.cast_nonneg m)).trans ?_⟩
  · have hsb : 0 < √b := Real.sqrt_pos.mpr (by linarith)
    rw [one_sub_div hsb.ne', div_le_div_iff₀ hsb (by positivity), one_mul]
    exact le_of_mul_le_mul_right (by
      nlinarith [Real.sqrt_le_sqrt hlo, Real.mul_self_sqrt hαR.le,
        Real.mul_self_sqrt (by linarith : 0 ≤ b),
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx0.le).le hαR.le,
        div_mul_cancel₀ ((G : ℝ) * ((alphaSq : ℝ) - β ^ 2)) hαR.ne'])
      (by positivity : 0 < √b + √(alphaSq : ℝ))
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith [show (4 : ℝ) * m * p ≤ G by
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_succ m)) (Nat.le_succ p)]

/-- Single-trial unknown-width guarantee: for every fixed secret `s` and unknown width
`0 ≤ β ≤ √alphaSq`, at least one sweep grid index `j` makes `sweepTrial` recover `s` with
probability at least `1 / (2 * p)` from a `(7 / 8) * p⁻¹`-success solver at width `√alphaSq`. -/
private theorem succProb_sweepTrial_exists {n m q g p : ℕ} [NeZero q] (hp : 0 < p)
    (s : Fin n → ZMod q) {alphaSq : ℚ} (halphaSq : 0 < alphaSq)
    (hg : sweepGridDepth m p alphaSq ≤ g) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ √(alphaSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : (7 / 8 : ℝ) * (p : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s' (torusGridGaussian q g √(alphaSq : ℝ))).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    let G := sweepGridSteps m p
    ∃ j : Fin (G + 1),
      1 / (2 * (p : ℝ)) ≤
        (((PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s (torusGridGaussian q g β)).bind fun B =>
          ProbComp.eval (sweepTrial n q g (sweepRerandWidth n q p) (sweepNoisePrec m p)
            (sweepAddedNoiseSq alphaSq G j.val) W
            (List.ofFn fun i => torusGridSampleToList (B i)))).toOuterMeasure
          {raw | ∀ k : Fin n, (raw.getD k.val 0 : ZMod q) = s k}).toReal := by
  intro G
  have hrerand := succProb_rerandomizeTorusLWESolver_ge (width := sweepRerandWidth n q p) s
    (torusGridGaussian q g √(alphaSq : ℝ)) W hW
  have hrl := Cslib.ForMathlib.Real.div_two_pow_clog_le 8 (n * q) (by decide) hp
  rcases hβ.eq_or_lt with rfl | hβ_lt
  · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
    simp only [sweepTrial, sweepAddedNoiseSq_zero, sweepRerandWidth, ProbComp.eval_bind,
      eval_addTorusGridNoiseSamples_of_nonpos le_rfl, PMF.pure_bind, Nat.cast_mul, Nat.cast_ofNat,
      mul_assoc, one_div, mul_inv] at hrl hrerand ⊢
    linarith [inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr hp)]
  · obtain ⟨j, hj1, hlo, hwid_loss⟩ := exists_sweepGridStep_le (m := m) hp hβ0 hβ_lt
    refine ⟨j, ?_⟩
    set gammaSq : ℚ := sweepAddedNoiseSq alphaSq G j.val
    have hgam_pos : 0 < gammaSq := div_pos (mul_pos (Nat.cast_pos.mpr (by omega : 0 < j.val))
      halphaSq) (Nat.cast_pos.mpr (sweepGridSteps_pos m p))
    have hs_pos : 0 < √(β ^ 2 + (gammaSq : ℝ)) :=
      Real.sqrt_pos.mpr (by linarith [Rat.cast_pos (K := ℝ).mpr halphaSq])
    have hwid_nn : 0 ≤ (m : ℝ) * (1 - √(alphaSq : ℝ) / √(β ^ 2 + (gammaSq : ℝ))) :=
      mul_nonneg (Nat.cast_nonneg m)
        (sub_nonneg.mpr ((div_le_one hs_pos).mpr (Real.sqrt_le_sqrt hlo)))
    have hcomb := ((closeTo_eval_addTorusGridNoiseSamples_ofPrecision (g := g) (m := m)
      (sweepNoisePrec m p) s β gammaSq hgam_pos).trans
      ((CloseTo.symm (closeTo_torusGridLWESample_pi_width_le q g m s (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt hlo) hs_pos)).map
        (fun X => List.ofFn fun i => torusGridSampleToList (X i)))).bind_left fun batch =>
      ProbComp.eval (rerandomizeTorusLWESolver n q g (sweepRerandWidth n q p) W batch)
    rw [← ENNReal.ofReal_add (by positivity) hwid_nn, PMF.bind_bind, PMF.bind_map] at hcomb
    have hdiff := (abs_le.mp (hcomb.abs_toReal_sub_le (add_nonneg (by positivity) hwid_nn)
      {raw | ∀ k : Fin n, (raw.getD k.val 0 : ZMod q) = s k})).1
    have hprec_loss := Cslib.ForMathlib.Real.div_two_pow_clog_le 16 m (by decide) hp
    have hconv_loss := sweepGridDepth_conv_le (q := q) hp halphaSq hg hj1 β
    simp only [sweepTrial, sweepRerandWidth, sweepNoisePrec, ProbComp.eval_bind, Function.comp_def,
      div_eq_mul_inv, one_mul, inv_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_inv]
      at hdiff hrerand hrl hprec_loss hconv_loss hwid_loss ⊢
    linarith

/-- Amplified unknown-width recovery from any `(7 / 8) * p⁻¹`-success fine-grid torus solver `W`
at single width `√alphaSq` (unregistered rule-2 intermediate step toward `#23186`, after
[Regev2009]): recovers every fixed secret `s` with probability at least `1 - (1 / 2) ^ t` for
every unknown width `0 ≤ β ≤ √alphaSq`. -/
theorem succProb_sweepWidthTorusLWESolver_of_seven_eighths {n m q g prec p t : ℕ}
    [NeZero q] (hp : 0 < p) (s : Fin n → ZMod q) {alphaSq : ℚ} (halphaSq : 0 < alphaSq)
    (halphaSq1 : alphaSq ≤ 1) (hg : sweepGridDepth m p alphaSq ≤ g) (hprec : 10 ≤ prec)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ √(alphaSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : (7 / 8 : ℝ) * (p : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s' (torusGridGaussian q g √(alphaSq : ℝ))).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    1 - (1 / 2 : ℝ) ^ t ≤
      (((PMF.pi fun _ : Fin (sweepTotalSamples m p t) =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (sweepWidthTorusLWESolver n q g m (sweepRerandWidth n q p) prec
          (ampTrials p t) (sweepGridSteps m p) (sweepNoisePrec m p) alphaSq W
          (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal := by
  let G := sweepGridSteps m p
  let ev : Set (List ℤ) := {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}
  let pre : Set (Fin (G + 1) → Fin (ampTrials p t) → List ℤ) := {C | ∃ j r, C j r ∈ ev}
  rw [sweepTotalSamples, eval_sweepWidthTorusLWESolver_pi,
    eq_sub_of_add_eq (toOuterMeasure_toReal_add_compl _ ev)]
  refine sub_le_sub_left ((toOuterMeasure_bind_failure_toReal_le _ _ pre evᶜ (error :=
    (((G + 1) * ampTrials p t : ℕ) : ℝ) * Real.exp (-(sweepVerSamples m p t : ℝ) / 20000))
    (by positivity) ?_).trans ?_) 1
  · intro C _ ⟨j, r, hjr⟩
    simpa only [List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      verifyTorusLWE_find_failure_le (mVer := sweepVerSamples m p t) s
        (((Real.sq_sqrt (Rat.cast_nonneg.mpr halphaSq.le)) ▸ pow_le_pow_left₀ hβ0 hβ 2).trans
          (by exact_mod_cast halphaSq1))
        ((show 512 = 1 * 2 ^ 9 by decide) ▸ Nat.mul_le_mul (NeZero.pos q)
          (Nat.pow_le_pow_right two_pos ((le_max_left 9 _).trans hg))) hprec
        (List.ofFn fun j : Fin (G + 1) => List.ofFn (C j)).flatten
        ⟨C j r, List.mem_flatten.mpr ⟨List.ofFn (C j), List.mem_ofFn.mpr ⟨j, rfl⟩,
          List.mem_ofFn.mpr ⟨r, rfl⟩⟩, hjr⟩
  · obtain ⟨jStar, hjStar⟩ := succProb_sweepTrial_exists hp s halphaSq hg hβ0 hβ W hW
    refine le_trans (add_le_add ((toOuterMeasure_toReal_mono _
      (t := (fun C => C jStar) ⁻¹' {row | ∀ r, row r ∈ evᶜ})
      fun C hC r hr => (Set.mem_compl_iff pre C).mp hC ⟨jStar, r, hr⟩).trans ?_) le_rfl)
      (exp_tail_le_half_pow hp le_rfl (div_le_one_of_le₀
        (by linarith [Nat.one_le_cast (α := ℝ).mpr hp]) (by positivity))
        (le_refl (sweepVerSamples m p t)))
    have hbind := (piFin_bind (fun _ : Fin (ampTrials p t) => PMF.pi fun _ : Fin m =>
      torusGridLWESample q g s (torusGridGaussian q g β)) fun _ B => ProbComp.eval (sweepTrial n q g
        (sweepRerandWidth n q p) (sweepNoisePrec m p) (sweepAddedNoiseSq alphaSq G jStar.val) W
        (List.ofFn fun k => torusGridSampleToList (B k)))).trans (piFin_const _ _)
    simp only [← PMF.toOuterMeasure_map_apply, PMF.map_bind, PMF.piFin_map_eval, ← piFin_eq_pi,
      sweepTrial] at hbind hjStar ⊢
    rw [hbind, toOuterMeasure_iid_forall, ENNReal.toReal_pow]
    rw [eq_sub_of_add_eq (toOuterMeasure_toReal_add_compl _ ev)] at hjStar
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (by linarith [hjStar]) _

/-- Discretization at fine-grid depth `g ≥ sweepGridDepth m p alphaSq` (unregistered rule-2
intermediate step toward `#23186`, after [Regev2009]): converts a `p⁻¹`-success rounded-Gaussian
solver into a `(7 / 8) * p⁻¹`-success fine-grid torus solver. -/
theorem succProb_discretizeTorusSolver_sweepGridDepth_ge {n m q g p : ℕ} [NeZero q] (hp : 0 < p)
    {alphaSq : ℚ} (halphaSq : 0 < alphaSq) (hg : sweepGridDepth m p alphaSq ≤ g)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : (p : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            discreteLWESample q s' (roundedGaussian q √(alphaSq : ℝ))).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    (7 / 8 : ℝ) * (p : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s' (torusGridGaussian q g √(alphaSq : ℝ))).bind fun X =>
          (ProbComp.eval (discretizeTorusSolver q g W
            (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hdisc := sweepGridDepth_disc_le (q := q) hp halphaSq hg
  have hWtorus := succProb_discretizeTorusSolver_uniform_ge (g := g)
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr halphaSq)) W hW
  have h78 : (7 / 8 : ℝ) * (p : ℝ)⁻¹ = (p : ℝ)⁻¹ - 1 / (8 * (p : ℝ)) := by
    field_simp [hpR.ne']
    ring
  linarith

/-- **Unknown-width search-LWE recovery on fine-grid torus samples** (unregistered rule-2
intermediate step toward `#23186`, after [Regev2009], with classical strict-PPT solver `W` on
discrete fine-grid `ZMod (q * 2 ^ g)` samples): recovers every fixed secret `s` with probability at
least `1 - (1 / 2) ^ t` for all unknown widths `0 ≤ β ≤ √alphaSq` from a single-width `√alphaSq`,
`(p : ℝ)⁻¹`-success solver `W`. -/
theorem succProb_sweepWidthTorusLWESolver_exp_ge {n m q g prec p t : ℕ} [NeZero q]
    (hp : 0 < p) (s : Fin n → ZMod q) {alphaSq : ℚ} (halphaSq : 0 < alphaSq)
    (halphaSq1 : alphaSq ≤ 1) (hg : sweepGridDepth m p alphaSq ≤ g) (hprec : 10 ≤ prec)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ √(alphaSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : (p : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            torusGridLWESample q g s' (torusGridGaussian q g √(alphaSq : ℝ))).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    1 - (1 / 2 : ℝ) ^ t ≤
      (((PMF.pi fun _ : Fin (sweepTotalSamples m p t) =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (sweepWidthTorusLWESolver n q g m (sweepRerandWidth n q p) prec
          (ampTrials p t) (sweepGridSteps m p) (sweepNoisePrec m p) alphaSq W
          (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal :=
  succProb_sweepWidthTorusLWESolver_of_seven_eighths hp s halphaSq halphaSq1 hg hprec hβ0 hβ W <|
    (mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg p)) (by norm_num)).trans hW

/-- **Unknown-width recovery from a single-width rounded-Gaussian solver `W`** (unregistered rule-2
intermediate step toward `#23186`, after [Regev2009], with classical strict-PPT solver `W` on
discrete `roundedGaussian` samples): recovers every fixed secret `s` with probability at least
`1 - (1 / 2) ^ t` for all unknown widths `0 ≤ β ≤ √alphaSq`. -/
theorem succProb_sweepWidthTorusLWESolver_discretize_exp_ge {n m q g prec p t : ℕ} [NeZero q]
    (hp : 0 < p) (s : Fin n → ZMod q) {alphaSq : ℚ} (halphaSq : 0 < alphaSq)
    (halphaSq1 : alphaSq ≤ 1) (hg : sweepGridDepth m p alphaSq ≤ g) (hprec : 10 ≤ prec)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ √(alphaSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : (p : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m =>
            discreteLWESample q s' (roundedGaussian q √(alphaSq : ℝ))).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    1 - (1 / 2 : ℝ) ^ t ≤
      (((PMF.pi fun _ : Fin (sweepTotalSamples m p t) =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (sweepWidthTorusLWESolver n q g m (sweepRerandWidth n q p) prec
          (ampTrials p t) (sweepGridSteps m p) (sweepNoisePrec m p) alphaSq
          (discretizeTorusSolver q g W)
          (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal :=
  succProb_sweepWidthTorusLWESolver_of_seven_eighths hp s halphaSq halphaSq1 hg hprec hβ0 hβ
    (discretizeTorusSolver q g W)
    (succProb_discretizeTorusSolver_sweepGridDepth_ge hp halphaSq hg W hW)

/-- **Unknown-width recovery from a word-level `PrimeLWE.searchGame` solver `W`** (unregistered
rule-2 intermediate step toward `#23186`, after [Regev2009], with classical strict-PPT solver `W`
on discrete `roundedGaussian` samples): recovers every fixed secret `s` with probability at least
`1 - (1 / 2) ^ t` for all unknown widths `0 ≤ β ≤ √alphaSq`. -/
theorem succProb_sweepWidthTorusLWESolver_primeSearchGame_exp_ge {n m q g prec p t : ℕ}
    [Fact (Nat.Prime q)] (hp : 0 < p) (s : Fin n → ZMod q) {alphaSq : ℚ} (halphaSq : 0 < alphaSq)
    (halphaSq1 : alphaSq ≤ 1) (hg : sweepGridDepth m p alphaSq ≤ g) (hprec : 10 ≤ prec)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ √(alphaSq : ℝ)) (W : List Bool → ProbComp (List Bool))
    (hW : (p : ℝ)⁻¹ ≤
      (Game.succProbability (PrimeLWE.searchGame n m q (roundedGaussian q √(alphaSq : ℝ)) W) : ℝ)) :
    1 - (1 / 2 : ℝ) ^ t ≤
      (((PMF.pi fun _ : Fin (sweepTotalSamples m p t) =>
          torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (sweepWidthTorusLWESolver n q g m (sweepRerandWidth n q p) prec
          (ampTrials p t) (sweepGridSteps m p) (sweepNoisePrec m p) alphaSq
          (discretizeTorusSolver q g (wordSolverToListSolver q W))
          (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal :=
  succProb_sweepWidthTorusLWESolver_discretize_exp_ge hp s halphaSq halphaSq1 hg hprec hβ0 hβ
    (wordSolverToListSolver q W)
    (hW.trans (succProb_wordSolverToListSolver_ge_primeSearchGame _ W))

/-- Polynomial upper bound on the `SIVP` log-argument `2 * n * (1 + 2 ^ 36 * U ^ 8)` where
`U = n * (sweepTotalSamples m p n + 1)` and `V = n * (m + 1) * (p + 1) + 2`. -/
theorem sweepTotalSamples_sivp_arg_le {n m p : ℕ} (hn : 36 ≤ n) :
    let V : ℕ := n * (m + 1) * (p + 1) + 2
    let U : ℕ := n * (sweepTotalSamples m p n + 1)
    2 * (n : ℝ) * (1 + 1 / (1 / ((2 : ℝ) ^ 36 * (U : ℝ) ^ 8))) ≤ (V : ℝ) ^ (57 : ℕ) := by
  intro V U
  rw [one_div_one_div]
  have hmp : 1 ≤ (m + 1) * (p + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos p)
  have hV38 : 38 ≤ V := by
    dsimp [V]
    nlinarith
  have hnV : n ≤ V := by
    dsimp [V]
    nlinarith
  have htr : ampTrials p n ≤ 4 * V := by
    have h1 : 2 * p * (n + 1) ≤ 4 * (n * (p + 1)) := by nlinarith
    have h2 : n * (p + 1) ≤ n * (m + 1) * (p + 1) :=
      Nat.mul_le_mul_right (p + 1) (Nat.le_mul_of_pos_right n (Nat.succ_pos m))
    dsimp [ampTrials, V]
    omega
  have htrm : ampTrials p n * m ≤ 4 * V := by
    dsimp [ampTrials, V]
    nlinarith
  have hclog_le : Nat.clog 2 ((sweepGridSteps m p + 1) * ampTrials p n + 1) ≤ 3 * V := by
    have hG : sweepGridSteps m p + 1 ≤ 5 * V := by
      dsimp [sweepGridSteps, V]
      nlinarith
    have hprod : (sweepGridSteps m p + 1) * ampTrials p n + 1 ≤ V ^ 3 := by
      have hmul := Nat.mul_le_mul hG htr
      nlinarith [show V ^ 3 = V * V ^ 2 by ring, Nat.one_le_pow 2 V (by omega),
        show 5 * V * (4 * V) = 20 * V ^ 2 by ring]
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr <| hprod.trans <|
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3).trans_eq (by rw [← pow_mul, mul_comm])
  have hU_le : U ≤ 81000 * V ^ 2 := by
    have hM_le : sweepTotalSamples m p n + 1 ≤ 81000 * V := by
      dsimp [sweepTotalSamples, sweepVerSamples]
      linarith [htrm, hclog_le, hnV, hV38]
    exact (Nat.mul_le_mul hnV hM_le).trans_eq (by ring)
  have hU1 : 1 ≤ 2 ^ 36 * U ^ 8 :=
    Nat.mul_pos (by positivity) (Nat.one_le_pow 8 U (Nat.mul_pos (by omega) (Nat.succ_pos _)))
  exact_mod_cast (show 2 * n * (1 + 2 ^ 36 * U ^ 8) ≤ V ^ 57 from calc
    2 * n * (1 + 2 ^ 36 * U ^ 8) ≤ 2 * V * (2 ^ 37 * U ^ 8) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnV) (by omega)
    _ = 2 ^ 38 * V * U ^ 8 := by ring
    _ ≤ 38 ^ 8 * V * (38 ^ 4 * V ^ 2) ^ 8 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right V (by decide : 2 ^ 38 ≤ 38 ^ 8))
          (Nat.pow_le_pow_left
            (hU_le.trans (Nat.mul_le_mul_right _ (by decide : 81000 ≤ 38 ^ 4))) 8)
    _ = (38 ^ 8 * (38 ^ 4) ^ 8) * (V * (V ^ 2) ^ 8) := by
        rw [mul_pow]
        ac_rfl
    _ = 38 ^ 40 * V ^ 17 := by
        rw [← pow_mul, ← pow_mul, ← pow_add,
          show V * V ^ (2 * 8) = V ^ 17 from (pow_succ' V 16).symm]
    _ ≤ V ^ 40 * V ^ 17 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hV38 40)
    _ = V ^ 57 := by rw [← pow_add])

end SweepBounds

end Cslib.Crypto

end

/-! ### 3. Boundary and Non-Vacuity Witness -/

section Witness

open Cslib Cslib.Crypto Cslib.Crypto.LWE.TorusGrid Cslib.Probability Cslib.ProbComp
open ProbabilityTheory
open scoped Real

-- `j = 0` exact zero-noise branch witness and unconditional unknown-width `[0, 1]` sweep witness
-- (`q = 2, n = 1, m = 1, p = 2, alphaSq = 1, t = 2`): amplifies the `1 / 2`-success constant-zero
-- solver to `≥ 3 / 4` recovery for every fixed secret `s` at both `β = 0` (exact noiseless LWE,
-- `j > 0` branch) and `β = 1` (`j = 0` exact zero-noise branch).
private example (s : Fin 1 → ZMod 2) (g : ℕ) (hg : sweepGridDepth 1 2 1 ≤ g) :
    let W : List (List ℕ × ℕ) → ProbComp (List ℤ) := fun _ => pure [0]
    let sw := sweepWidthTorusLWESolver 1 2 g 1 (sweepRerandWidth 1 2 2) 10 (ampTrials 2 2)
      (sweepGridSteps 1 2) (sweepNoisePrec 1 2) 1 W
    sweepAddedNoiseSq (1 / 4 : ℚ) (sweepGridSteps 1 2) 0 = 0 ∧
      ProbComp.eval (sampleTorusGridNoise 2 g (sweepAddedNoiseSq 1 (sweepGridSteps 1 2) 0)
        1 1 1 1) = PMF.pure 0 ∧
      (3 / 4 : ℝ) ≤
        (((PMF.pi fun _ : Fin (sweepTotalSamples 1 2 2) =>
            torusGridLWESample 2 g s (torusGridGaussian 2 g 0)).bind fun X =>
          ProbComp.eval (sw (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j}).toReal ∧
      (3 / 4 : ℝ) ≤
        (((PMF.pi fun _ : Fin (sweepTotalSamples 1 2 2) =>
            torusGridLWESample 2 g s (torusGridGaussian 2 g 1)).bind fun X =>
          ProbComp.eval (sw (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j}).toReal := by
  intro W sw
  have hW : ((2 : ℕ) : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun s' =>
        (PMF.pi fun _ : Fin 1 =>
            torusGridLWESample 2 g s' (torusGridGaussian 2 g √((1 : ℚ) : ℝ))).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s' j)) true).toReal := by
    have hge : PMF.uniformOfFintype (Fin 1 → ZMod 2) 0 ≤
        ((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun s' =>
          (PMF.pi fun _ : Fin 1 =>
              torusGridLWESample 2 g s' (torusGridGaussian 2 g √((1 : ℚ) : ℝ))).bind fun _ =>
            (ProbComp.eval (W [])).map fun raw =>
              decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s' j)) true := by
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum _ (0 : Fin 1 → ZMod 2))
      simp [W, PMF.bind_const]
    have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge
    have hu : (PMF.uniformOfFintype (Fin 1 → ZMod 2) 0).toReal = ((2 : ℕ) : ℝ)⁻¹ := by
      simp [PMF.uniformOfFintype_apply]
    simpa only [W, hu] using htr
  have h34 : (3 / 4 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
  have h0 := succProb_sweepWidthTorusLWESolver_exp_ge (n := 1) (m := 1) (q := 2) (g := g)
    (prec := 10) (p := 2) (t := 2) (by decide) s (alphaSq := 1) (by norm_num) le_rfl hg le_rfl
    (β := 0) le_rfl (Real.sqrt_nonneg _) W hW
  have h1 := succProb_sweepWidthTorusLWESolver_exp_ge (n := 1) (m := 1) (q := 2) (g := g)
    (prec := 10) (p := 2) (t := 2) (by decide) s (alphaSq := 1) (by norm_num) le_rfl hg le_rfl
    (β := 1) zero_le_one (by norm_num) W hW
  refine ⟨sweepAddedNoiseSq_zero _ _,
    eval_sampleTorusGridNoise_of_nonpos _ _ (sweepAddedNoiseSq_zero 1 _).le _ _ _ _, ?_, ?_⟩
  · dsimp only [sw]; exact h34.trans h0
  · dsimp only [sw]; exact h34.trans h1

end Witness
