/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Adaptive
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Probability.MarkovChain.Perturbation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.PolyTime.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict PPT Markov-chain simulation and rational-weight Metropolis steps

Bridges the abstract Markov-chain theory in `CslibFrontier.Probability.MarkovChain` to strict
probabilistic polynomial-time (`Cslib.Probability.IsPPTOn`) samplers over `ProbComp`:

1. **Rational acceptance coins (`sampleRationalCoin`):** draws `B` fair bits via `sampleBinaryNat`
   (unary `B`) and compares `r * b < 2 ^ B * a` in binary arithmetic (`encNat`), yielding a strict
   PPT `ProbComp` sampler whose law is `dyadicRationalCoin B a b` and lies within total-variation
   distance `(1 / 2) ^ B` of `acceptCoin (a / b)`.
2. **Bounded chain simulation (`OracleComp.iterate`):** identifies the evaluated law of
   `OracleComp.iterate steps step initial` with `(MarkovChain.ofProbComp step ^ steps) initial`,
   specializes `IsPPTOn.iterateWith_spec` to time-independent state invariants, and combines mixing
   bounds for an ideal chain `P` with per-step perturbation `δ` into
   `dist (eval (OracleComp.iterate t step x₀)) π ≤ dist ((P ^ t) x₀) π + t * δ`.
3. **Lazy wrappers and rational-weight Metropolis steps (`lazyStepPPT`, `RationalMetropolisStep`,
   `metropolisStepPPT`):** packages a proposal sampler together with binary-integer acceptance
   ratio callbacks `(ratioNum, ratioDen)`, certifies explicit support containment, total-variation
   error at most `δ_prop + (1 / 2) ^ B` against `MarkovChain.metropolis Ψ π`, and strict PPT
   execution.

## Main definitions

* `Cslib.Probability.sampleRationalCoin`: strict PPT `ProbComp` `B`-bit dyadic rational acceptance
  coin.
* `Cslib.Probability.MarkovChain.ofProbComp`: Markov chain induced by a `ProbComp` transition step.
* `Cslib.Probability.lazyStepPPT`: strict PPT `ProbComp` fair-coin lazy wrapper for a `ProbComp`
  transition step.
* `Cslib.Probability.RationalMetropolisStep`, `Cslib.Probability.metropolisStepPPT`: generic
  strict PPT `ProbComp` rational-ratio Metropolis-Hastings transition step.

## Main results

* `Cslib.Probability.eval_sampleRationalCoin`,
  `Cslib.Probability.dist_eval_sampleRationalCoin_acceptCoin`,
  `Cslib.Probability.isPPTOn_sampleRationalCoin`: exact law, TV bound, and strict PPT certificate
  for `sampleRationalCoin`.
* `Cslib.Probability.eval_simulateChain_eq_pow`,
  `Cslib.Probability.isPPTOn_simulateChain_of_length_le`,
  `Cslib.Probability.dist_eval_simulateChain_le_on`,
  `Cslib.Probability.dist_eval_simulateChain_le`: law, strict PPT, and mixing-plus-drift bounds
  for `OracleComp.iterate`.
* `Cslib.Probability.eval_lazyStepPPT`, `Cslib.Probability.dist_eval_lazyStepPPT_le`,
  `Cslib.Probability.isPPTOn_lazyStepPPT`: law, halved perturbation bound, and PPT certificate.
* `Cslib.Probability.mem_support_metropolisStepPPT`,
  `Cslib.Probability.dist_eval_metropolisStepPPT_metropolis_le`,
  `Cslib.Probability.dist_eval_metropolisStepPPT_metropolis_le_of_eq`,
  `Cslib.Probability.isPPTOn_metropolisStepPPT`: support, TV accuracy, and strict PPT for
  `metropolisStepPPT`.

## References

* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017], Section 3.2.
* [M. Jerrum, A. Sinclair, and E. Vigoda, *A Polynomial-Time Approximation Algorithm for the
  Permanent of a Matrix with Nonnegative Entries*][JerrumSinclairVigoda2004], ECCC TR00-079.
* Builds directly on
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary`
  (Karn Seth).
-/

public section

open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Probability

open ProbComp Turing.MultiTapeTM

/-! ### Strict PPT dyadic rational acceptance coin -/

/-- Sample `true` with `B`-bit dyadic approximation to `min (a / b) 1` by drawing `r` uniformly
below `2 ^ B` and testing `r * b < 2 ^ B * a`. -/
noncomputable def sampleRationalCoin (precision num den : ℕ) : ProbComp Bool := do
  let r ← ProbComp.sampleBinaryNat precision
  return decide (r * den < 2 ^ precision * num)

/-- Unfolding of `sampleRationalCoin` as sampling a `precision`-bit natural and testing
`r * den < 2 ^ precision * num`. -/
theorem sampleRationalCoin_eq (precision num den : ℕ) :
    sampleRationalCoin precision num den = do
      let r ← ProbComp.sampleBinaryNat precision
      return decide (r * den < 2 ^ precision * num) := by rfl

/-- The evaluated distribution of `sampleRationalCoin` is `MarkovChain.dyadicRationalCoin`. -/
@[simp, scoped grind =]
theorem eval_sampleRationalCoin (precision num den : ℕ) :
    ProbComp.eval (sampleRationalCoin precision num den) =
      MarkovChain.dyadicRationalCoin precision num den := by
  simp only [sampleRationalCoin_eq, bind_pure_comp, ProbComp.eval_map,
    ProbComp.eval_sampleBinaryNat, PMF.map_comp, MarkovChain.dyadicRationalCoin_eq]
  rfl

/-- `sampleRationalCoin B a b` approximates `acceptCoin (a / b)` within `(1 / 2) ^ B` in total
variation for all natural `a, b` (including `b = 0` and `b ≤ a`). -/
theorem dist_eval_sampleRationalCoin_acceptCoin (precision num den : ℕ) :
    dist (ProbComp.eval (sampleRationalCoin precision num den))
        (MarkovChain.acceptCoin ((num : ℝ≥0∞) / den)) ≤
      (1 / 2 : ℝ) ^ precision := by
  rw [eval_sampleRationalCoin]
  exact MarkovChain.dist_dyadicRationalCoin_acceptCoin precision num den

/-- `sampleRationalCoin` is uniformly strict PPT for unary precision and binary numerator and
denominator. -/
@[program_certificate]
theorem isPPTOn_sampleRationalCoin {α : Type} {input : α ↪ List Bool}
    {precision num den : α → ℕ}
    (hprec : ComputableInPolyTime precision input encUnary)
    (hnum : ComputableInPolyTime num input encNat)
    (hden : ComputableInPolyTime den input encNat) :
    IsPPTOn input encBool (fun a => sampleRationalCoin (precision a) (num a) (den a)) := by
  have hpow : ComputableInPolyTime (fun p : α × ℕ => 2 ^ precision p.1)
      (encProd input encNat) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (hprec.comp (ComputableInPolyTime.fst input encNat))
  have hlhs : ComputableInPolyTime (fun p : α × ℕ => p.2 * den p.1)
      (encProd input encNat) encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.snd input encNat)
      (hden.comp (ComputableInPolyTime.fst input encNat))
  have hrhs : ComputableInPolyTime (fun p : α × ℕ => 2 ^ precision p.1 * num p.1)
      (encProd input encNat) encNat :=
    ComputableInPolyTime.binary_mul' hpow (hnum.comp (ComputableInPolyTime.fst input encNat))
  have hcmp : ComputableInPolyTime
      (fun p : α × ℕ => decide (p.2 * den p.1 < 2 ^ precision p.1 * num p.1))
      (encProd input encNat) encBool :=
    ComputableInPolyTime.binary_lt' hlhs hrhs
  simpa only [sampleRationalCoin, bind_pure_comp] using
    (ComputableInPolyTime.sampleBinaryNat hprec).map_with hcmp

/-! ### Bounded Markov-chain simulation in `ProbComp` -/

/-- The Markov chain whose transition kernel is `ProbComp.eval ∘ step`. -/
noncomputable def MarkovChain.ofProbComp {State : Type} (step : State → ProbComp State) :
    MarkovChain State where
  step s := ProbComp.eval (step s)

/-- Unfolding of `MarkovChain.ofProbComp`. -/
@[simp, scoped grind =]
theorem MarkovChain.ofProbComp_apply {State : Type} (step : State → ProbComp State) (s : State) :
    MarkovChain.ofProbComp step s = ProbComp.eval (step s) := by rfl

/-- Evaluating `OracleComp.iterate steps step initial` yields the `steps`-th power of
`MarkovChain.ofProbComp step`. -/
theorem eval_simulateChain_eq_pow {State : Type} (step : State → ProbComp State) (steps : ℕ)
    (initial : State) :
    ProbComp.eval (OracleComp.iterate steps step initial) =
      ((MarkovChain.ofProbComp step) ^ steps) initial := by
  induction steps with
  | zero => simp [MarkovChain.one_apply]
  | succ steps ih =>
    rw [OracleComp.iterate_succ, ProbComp.eval_bind, ih, MarkovChain.pow_succ_apply]
    rfl

/-- Fixed-size strict PPT certificate for `OracleComp.iterate`: if every transition preserves a
time-independent state invariant `valid a s` whose encoded length is polynomially bounded by
`size a`, then `OracleComp.iterate (steps a) (step a) (initial a)` is strict PPT and preserves
`valid`. -/
theorem isPPTOn_simulateChain_of_length_le {α State : Type} {input : α ↪ List Bool}
    {stateEncoding : State ↪ List Bool} {initial : α → State} {steps : α → ℕ}
    {step : α → State → ProbComp State}
    (hsteps : ComputableInPolyTime steps input encUnary)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsPPTOn (encProd input stateEncoding) stateEncoding (fun p => step p.1 p.2))
    (valid : α → State → Prop) (hinit : ∀ a, valid a (initial a))
    (hclosed : ∀ a s, valid a s → ∀ s' ∈ (ProbComp.eval (step a s)).support, valid a s')
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a s, valid a s → (stateEncoding s).length ≤ size a) :
    IsPPTOn input stateEncoding (fun a => OracleComp.iterate (steps a) (step a) (initial a)) ∧
      ∀ a s, s ∈ (ProbComp.eval (OracleComp.iterate (steps a) (step a) (initial a))).support →
        valid a s :=
  IsPPTOn.iterateWith_spec hsteps hinitial hstep (fun a _ s => valid a s) hinit
    (fun a _ s _ hs s' hs' => hclosed a s hs s' hs') hsize (fun a _ s _ hs => hbound a s hs)

/-- **Closed-subset simulation accuracy**: iterating a step `step` within `δ` of an ideal chain
`P` on a `P`-closed subset `C` stays within `dist ((P ^ steps) initial) π + steps * δ` of `π`. -/
theorem dist_eval_simulateChain_le_on {State : Type} [Fintype State]
    (step : State → ProbComp State) (P : MarkovChain State) (π : PMF State) {C : Set State}
    (hP : ∀ y ∈ C, (P y).support ⊆ C) {δ : ℝ}
    (hstep : ∀ y ∈ C, dist (P y) (ProbComp.eval (step y)) ≤ δ)
    (steps : ℕ) {initial : State} (hinit : initial ∈ C) :
    dist (ProbComp.eval (OracleComp.iterate steps step initial)) π ≤
      dist ((P ^ steps) initial) π + (steps : ℝ) * δ := by
  rw [eval_simulateChain_eq_pow]
  exact MarkovChain.dist_pow_le_add_of_dist_step_on (Q := MarkovChain.ofProbComp step)
    hP hstep steps hinit

/-- **Global simulation accuracy**: iterating a step `step` within `δ` of an ideal chain `P`
stays within `P.distToStationary π steps + steps * δ` of `π`. -/
theorem dist_eval_simulateChain_le {State : Type} [Fintype State]
    (step : State → ProbComp State) (P : MarkovChain State) (π : PMF State) {δ : ℝ}
    (hstep : ∀ y, dist (P y) (ProbComp.eval (step y)) ≤ δ) (steps : ℕ) (initial : State) :
    dist (ProbComp.eval (OracleComp.iterate steps step initial)) π ≤
      P.distToStationary π steps + (steps : ℝ) * δ :=
  (dist_eval_simulateChain_le_on step P π (C := Set.univ) (fun _ _ => Set.subset_univ _)
    (fun y _ => hstep y) steps trivial).trans
    (add_le_add (P.dist_le_distToStationary π steps initial) le_rfl)

/-! ### Lazy wrapper for strict PPT `ProbComp` transitions -/

/-- Flip one fair bit and either execute `step x` or hold at `x`. -/
noncomputable def lazyStepPPT {State : Type} (step : State → ProbComp State) (x : State) :
    ProbComp State := do
  if ← ProbComp.uniform Bool then step x else pure x

/-- Unfolding of `lazyStepPPT` as flipping a fair bit and running `step x` or holding at `x`. -/
theorem lazyStepPPT_eq {State : Type} (step : State → ProbComp State) (x : State) :
    lazyStepPPT step x = (ProbComp.uniform Bool >>= fun b => if b then step x else pure x) := by
  rfl

/-- Evaluating `lazyStepPPT step` gives the lazy Markov chain `(MarkovChain.ofProbComp step).lazy`.
-/
@[simp, scoped grind =]
theorem eval_lazyStepPPT {State : Type} (step : State → ProbComp State) (x : State) :
    ProbComp.eval (lazyStepPPT step x) = (MarkovChain.ofProbComp step).lazy x := by
  ext y
  rw [lazyStepPPT_eq, ProbComp.eval_bind, ProbComp.eval_uniform, MarkovChain.lazy_apply_eq,
    PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply]

/-- Support of `lazyStepPPT step x`: either `x` itself or a supported transition of `step x`. -/
theorem mem_support_lazyStepPPT_iff {State : Type} (step : State → ProbComp State) (x y : State) :
    y ∈ (ProbComp.eval (lazyStepPPT step x)).support ↔
      y = x ∨ y ∈ (ProbComp.eval (step x)).support := by
  rw [eval_lazyStepPPT, PMF.mem_support_iff, MarkovChain.lazy_apply_eq,
    MarkovChain.ofProbComp_apply]
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · simp [hyx, PMF.pure_apply_of_ne _ _ hyx, PMF.mem_support_iff]

/-- Passing to `lazyStepPPT` halves one-step total-variation error against `P.lazy`. -/
theorem dist_eval_lazyStepPPT_le {State : Type} [Fintype State]
    (step : State → ProbComp State) (P : MarkovChain State) (x : State) {δ : ℝ}
    (hδ : dist (ProbComp.eval (step x)) (P x) ≤ δ) :
    dist (ProbComp.eval (lazyStepPPT step x)) (P.lazy x) ≤ δ / 2 := by
  have h1 : ProbComp.eval (lazyStepPPT step x) =
      (PMF.uniformOfFintype Bool).bind
        fun b => if b then ProbComp.eval (step x) else PMF.pure x := by
    ext y
    rw [eval_lazyStepPPT, MarkovChain.lazy_apply_eq, MarkovChain.ofProbComp_apply, PMF.bind_apply,
      tsum_fintype, Fintype.sum_bool]
    simp [PMF.uniformOfFintype_apply]
  have h2 : P.lazy x =
      (PMF.uniformOfFintype Bool).bind fun b => if b then P x else PMF.pure x := by
    ext y
    rw [MarkovChain.lazy_apply_eq, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp [PMF.uniformOfFintype_apply]
  rw [h1, h2]
  have havg := PMF.dist_bind_right_le (PMF.uniformOfFintype Bool)
    (fun b => if b then ProbComp.eval (step x) else PMF.pure x)
    (fun b => if b then P x else PMF.pure x)
  rw [Fintype.sum_bool] at havg
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true, dist_self, mul_zero, add_zero] at havg
  exact havg.trans (by linarith)

/-- `lazyStepPPT` preserves uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_lazyStepPPT {α State : Type} {input : α ↪ List Bool}
    {stateEncoding : State ↪ List Bool} {step : α → State → ProbComp State}
    (hstep : IsPPTOn (encProd input stateEncoding) stateEncoding (fun p => step p.1 p.2)) :
    IsPPTOn (encProd input stateEncoding) stateEncoding (fun p => lazyStepPPT (step p.1) p.2) := by
  unfold lazyStepPPT
  refine (isPPTOn_uniform_bool (encProd input stateEncoding)).bind_with ?_
  refine IsPPTOn.cond (ComputableInPolyTime.snd (encProd input stateEncoding) encBool)
    (hstep.preprocess (ComputableInPolyTime.fst (encProd input stateEncoding) encBool)) ?_
  exact (ComputableInPolyTime.snd input stateEncoding).comp
    (ComputableInPolyTime.fst (encProd input stateEncoding) encBool) |>.isPPTOn

/-! ### Generic strict-PPT rational-weight Metropolis-Hastings step -/

/-- Specification of a strict PPT `ProbComp` rational-ratio Metropolis-Hastings transition step
on `State`: a proposal sampler `proposal` together with natural numerator and denominator
callbacks `ratioNum` and `ratioDen` encoding the Metropolis acceptance ratio
`ratioNum x y / ratioDen x y`. -/
structure RationalMetropolisStep (State : Type) where
  /-- Proposal distribution `Ψ(x, ·)` as a `ProbComp` sampler. -/
  proposal : State → ProbComp State
  /-- Natural numerator of the acceptance ratio for moving from `x` to `y`. -/
  ratioNum : State → State → ℕ
  /-- Natural denominator of the acceptance ratio for moving from `x` to `y`. -/
  ratioDen : State → State → ℕ

/-- Build a `RationalMetropolisStep` for a symmetric proposal and rational target weights
`weightNum z / weightDen z`, using exact cross-multiplied ratio
`(weightNum y * weightDen x) / (weightNum x * weightDen y)`. -/
def RationalMetropolisStep.ofSymmetricWeights {State : Type} (proposal : State → ProbComp State)
    (weightNum weightDen : State → ℕ) : RationalMetropolisStep State where
  proposal := proposal
  ratioNum x y := weightNum y * weightDen x
  ratioDen x y := weightNum x * weightDen y

@[simp, scoped grind =]
theorem RationalMetropolisStep.ofSymmetricWeights_proposal {State : Type}
    (proposal : State → ProbComp State) (weightNum weightDen : State → ℕ) :
    (ofSymmetricWeights proposal weightNum weightDen).proposal = proposal := by rfl

@[simp, scoped grind =]
theorem RationalMetropolisStep.ofSymmetricWeights_ratioNum {State : Type}
    (proposal : State → ProbComp State) (weightNum weightDen : State → ℕ) (x y : State) :
    (ofSymmetricWeights proposal weightNum weightDen).ratioNum x y =
      weightNum y * weightDen x := by rfl

@[simp, scoped grind =]
theorem RationalMetropolisStep.ofSymmetricWeights_ratioDen {State : Type}
    (proposal : State → ProbComp State) (weightNum weightDen : State → ℕ) (x y : State) :
    (ofSymmetricWeights proposal weightNum weightDen).ratioDen x y =
      weightNum x * weightDen y := by rfl

/-- Strict PPT `ProbComp` `B`-bit dyadic Metropolis-Hastings transition step: propose
`y ← spec.proposal x`, flip `sampleRationalCoin B (spec.ratioNum x y) (spec.ratioDen x y)`, and
move to `y` on `true` or remain at `x` on `false`. -/
noncomputable def metropolisStepPPT {State : Type} (spec : RationalMetropolisStep State)
    (precision : ℕ) (x : State) : ProbComp State := do
  let y ← spec.proposal x
  let accept ← sampleRationalCoin precision (spec.ratioNum x y) (spec.ratioDen x y)
  return if accept then y else x

/-- Unfolding of `metropolisStepPPT` as proposing `y`, flipping `sampleRationalCoin`, and
accepting or holding at `x`. -/
theorem metropolisStepPPT_eq {State : Type} (spec : RationalMetropolisStep State)
    (precision : ℕ) (x : State) :
    metropolisStepPPT spec precision x = do
      let y ← spec.proposal x
      let accept ← sampleRationalCoin precision (spec.ratioNum x y) (spec.ratioDen x y)
      return if accept then y else x := by rfl

/-- Exact evaluated law of `metropolisStepPPT`. -/
theorem eval_metropolisStepPPT {State : Type} (spec : RationalMetropolisStep State)
    (precision : ℕ) (x : State) :
    ProbComp.eval (metropolisStepPPT spec precision x) =
      (ProbComp.eval (spec.proposal x)).bind fun y =>
        (MarkovChain.dyadicRationalCoin precision (spec.ratioNum x y) (spec.ratioDen x y)).map
          fun b => if b then y else x := by
  simp only [metropolisStepPPT_eq, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    eval_sampleRationalCoin]

/-- Support certificate for `metropolisStepPPT`: every reachable next state is either the current
state `x` or lies in the support of `spec.proposal x`. -/
theorem mem_support_metropolisStepPPT {State : Type} (spec : RationalMetropolisStep State)
    (precision : ℕ) {x z : State}
    (hz : z ∈ (ProbComp.eval (metropolisStepPPT spec precision x)).support) :
    z = x ∨ z ∈ (ProbComp.eval (spec.proposal x)).support := by
  rw [eval_metropolisStepPPT, PMF.mem_support_bind_iff] at hz
  obtain ⟨y, hy, hmap⟩ := hz
  rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨b, -, rfl⟩ := hmap
  cases b
  · exact Or.inl rfl
  · exact Or.inr hy

/-- **Total-variation accuracy of `metropolisStepPPT`**: if `spec.proposal x` is within `δ_prop`
of `Ψ x` and `spec.ratioNum x y / spec.ratioDen x y` equals `metropolisRatio Ψ π x y` on every
off-diagonal `y ∈ (Ψ x).support` (`y ≠ x`), then `metropolisStepPPT spec precision x` lies within
`δ_prop + (1 / 2) ^ precision` of `MarkovChain.metropolis Ψ π x`. -/
theorem dist_eval_metropolisStepPPT_metropolis_le {State : Type} [Fintype State]
    (spec : RationalMetropolisStep State) (Ψ : MarkovChain State) (π : PMF State)
    (precision : ℕ) (x : State) {δ_prop : ℝ}
    (hprop : dist (ProbComp.eval (spec.proposal x)) (Ψ x) ≤ δ_prop)
    (hratio : ∀ y ∈ (Ψ x).support, y ≠ x →
      MarkovChain.metropolisRatio Ψ π x y =
        (spec.ratioNum x y : ℝ≥0∞) / spec.ratioDen x y) :
    dist (ProbComp.eval (metropolisStepPPT spec precision x)) (MarkovChain.metropolis Ψ π x) ≤
      δ_prop + (1 / 2 : ℝ) ^ precision := by
  let coinStep : State → PMF State := fun y =>
    (MarkovChain.dyadicRationalCoin precision (spec.ratioNum x y) (spec.ratioDen x y)).map
      fun b => if b then y else x
  let idealStep : State → PMF State := fun y =>
    (MarkovChain.acceptCoin (MarkovChain.metropolisRatio Ψ π x y)).map
      fun b => if b then y else x
  have h1 : dist ((ProbComp.eval (spec.proposal x)).bind coinStep) ((Ψ x).bind coinStep) ≤
      δ_prop :=
    (PMF.dist_bind_le (ProbComp.eval (spec.proposal x)) (Ψ x) coinStep).trans hprop
  have h2 : dist ((Ψ x).bind coinStep) ((Ψ x).bind idealStep) ≤ (1 / 2 : ℝ) ^ precision := by
    refine PMF.dist_bind_right_le_of_le (Ψ x) coinStep idealStep fun y hy => ?_
    rcases eq_or_ne y x with rfl | hyx
    · have hsame : coinStep y = idealStep y := by
        simp only [coinStep, idealStep, ite_self, PMF.map, Function.comp_def, PMF.bind_const]
      rw [hsame, dist_self]
      positivity
    · refine (PMF.dist_map_le _ _ fun b : Bool => if b then y else x).trans ?_
      rw [hratio y hy hyx]
      exact MarkovChain.dist_dyadicRationalCoin_acceptCoin precision
        (spec.ratioNum x y) (spec.ratioDen x y)
  have hideal : (Ψ x).bind idealStep = MarkovChain.metropolis Ψ π x := by
    classical
    have hne : ∀ z ≠ x, ((Ψ x).bind idealStep) z = MarkovChain.metropolis Ψ π x z := by
      intro z hzx
      rw [MarkovChain.metropolis_apply_of_ne Ψ π hzx.symm, PMF.bind_apply, tsum_eq_single z]
      · simp [idealStep, PMF.map_apply, tsum_fintype, hzx, MarkovChain.acceptCoin_true]
      · intro w hw
        suffices idealStep w z = 0 by simp [this]
        simp [idealStep, PMF.map_apply, tsum_fintype, hzx, hw.symm]
    ext z
    rcases eq_or_ne z x with rfl | hzx
    · have hsum := (PMF.tsum_coe ((Ψ z).bind idealStep)).trans
        (PMF.tsum_coe (MarkovChain.metropolis Ψ π z)).symm
      rw [tsum_fintype, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ z),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at hsum
      have hrest : ∑ w ∈ Finset.univ.erase z, ((Ψ z).bind idealStep) w =
          ∑ w ∈ Finset.univ.erase z, MarkovChain.metropolis Ψ π z w :=
        Finset.sum_congr rfl fun w hw => hne w (Finset.mem_erase.mp hw).1
      rw [hrest] at hsum
      have hfin : ∑ w ∈ Finset.univ.erase z, MarkovChain.metropolis Ψ π z w ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top
          ((Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le).trans
            (by simpa [tsum_fintype] using (PMF.tsum_coe (MarkovChain.metropolis Ψ π z)).le))
      exact (ENNReal.add_left_inj hfin).mp hsum
    · exact hne z hzx
  rw [eval_metropolisStepPPT, ← hideal]
  exact (dist_triangle _ ((Ψ x).bind coinStep) _).trans (add_le_add h1 h2)

/-- Exact-proposal specialization of `dist_eval_metropolisStepPPT_metropolis_le`: when
`ProbComp.eval (spec.proposal x) = Ψ x` and ratios match on off-diagonal `y ∈ (Ψ x).support`,
the one-step TV error is at most `(1 / 2) ^ precision`. -/
theorem dist_eval_metropolisStepPPT_metropolis_le_of_eq {State : Type} [Fintype State]
    (spec : RationalMetropolisStep State) (Ψ : MarkovChain State) (π : PMF State)
    (precision : ℕ) (x : State)
    (hprop : ProbComp.eval (spec.proposal x) = Ψ x)
    (hratio : ∀ y ∈ (Ψ x).support, y ≠ x →
      MarkovChain.metropolisRatio Ψ π x y =
        (spec.ratioNum x y : ℝ≥0∞) / spec.ratioDen x y) :
    dist (ProbComp.eval (metropolisStepPPT spec precision x)) (MarkovChain.metropolis Ψ π x) ≤
      (1 / 2 : ℝ) ^ precision := by
  simpa only [zero_add] using dist_eval_metropolisStepPPT_metropolis_le spec Ψ π precision x
    (δ_prop := 0) (by rw [hprop, dist_self]) hratio

/-- **Strict PPT certificate for `metropolisStepPPT`**: a uniform rational-ratio Metropolis step
is strict PPT whenever its proposal sampler is strict PPT, its precision is unary polynomial-time,
and its numerator and denominator callbacks are binary polynomial-time. -/
@[program_certificate]
theorem isPPTOn_metropolisStepPPT {α State : Type} {input : α ↪ List Bool}
    {stateEncoding : State ↪ List Bool} {spec : α → RationalMetropolisStep State}
    {precision : α → ℕ}
    (hprec : ComputableInPolyTime precision input encUnary)
    (hprop : IsPPTOn (encProd input stateEncoding) stateEncoding
      (fun p => (spec p.1).proposal p.2))
    (hnum : ComputableInPolyTime
      (fun q : (α × State) × State => (spec q.1.1).ratioNum q.1.2 q.2)
      (encProd (encProd input stateEncoding) stateEncoding) encNat)
    (hden : ComputableInPolyTime
      (fun q : (α × State) × State => (spec q.1.1).ratioDen q.1.2 q.2)
      (encProd (encProd input stateEncoding) stateEncoding) encNat) :
    IsPPTOn (encProd input stateEncoding) stateEncoding
      (fun p => metropolisStepPPT (spec p.1) (precision p.1) p.2) := by
  unfold metropolisStepPPT
  have hcoin : IsPPTOn (encProd (encProd input stateEncoding) stateEncoding) encBool
      (fun q => sampleRationalCoin (precision q.1.1)
        ((spec q.1.1).ratioNum q.1.2 q.2) ((spec q.1.1).ratioDen q.1.2 q.2)) :=
    isPPTOn_sampleRationalCoin
      (hprec.comp ((ComputableInPolyTime.fst (encProd input stateEncoding) stateEncoding).fst'))
      hnum hden
  have hsel : ComputableInPolyTime
      (fun r : ((α × State) × State) × Bool => if r.2 then r.1.2 else r.1.1.2)
      (encProd (encProd (encProd input stateEncoding) stateEncoding) encBool) stateEncoding :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.snd (encProd (encProd input stateEncoding) stateEncoding) encBool)
      ((ComputableInPolyTime.fst _ encBool).snd')
      (((ComputableInPolyTime.fst _ encBool).fst').snd')
  refine hprop.bind_with ?_
  simpa only [bind_pure_comp] using hcoin.map_with hsel

/-! ### Boundary and non-vacuity witnesses -/

/-- Boundary witness: `sampleRationalCoin` handles zero denominator and `a ≥ b` exactly, and
achieves TV error at most `1 / 4 < 1` at `B = 2, a = 1, b = 3`. -/
private example :
    ProbComp.eval (sampleRationalCoin 2 0 0) = PMF.pure false ∧
    ProbComp.eval (sampleRationalCoin 2 3 0) = PMF.pure true ∧
    ProbComp.eval (sampleRationalCoin 2 5 3) = PMF.pure true ∧
    dist (ProbComp.eval (sampleRationalCoin 2 1 3)) (MarkovChain.acceptCoin ((1 : ℝ≥0∞) / 3)) ≤
      (1 / 2 : ℝ) ^ 2 ∧
    ((1 / 2 : ℝ) ^ 2) < 1 := by
  refine ⟨by simp, by simp, ?_, by simpa using dist_eval_sampleRationalCoin_acceptCoin 2 1 3,
    by norm_num⟩
  rw [eval_sampleRationalCoin]
  exact MarkovChain.dyadicRationalCoin_of_le (by omega) (by omega)

/-- Non-vacuity witness: a 2-state symmetric Metropolis step on `Bool` with weights `1` and `2`
matches `MarkovChain.metropolis` within `(1 / 2) ^ 3 = 1 / 8 < 1`. -/
private example :
    let spec : RationalMetropolisStep Bool :=
      RationalMetropolisStep.ofSymmetricWeights (fun _ => ProbComp.uniform Bool)
        (fun b => if b then 2 else 1) (fun _ => 1)
    let Ψ : MarkovChain Bool := ⟨fun _ => PMF.uniformOfFintype Bool⟩
    let π : PMF Bool :=
      PMF.ofFintype (fun b => if b then (2 : ℝ≥0∞) / 3 else 1 / 3) (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.add_div]
        norm_num
        exact ENNReal.div_self (by norm_num) (by norm_num))
    dist (ProbComp.eval (metropolisStepPPT spec 3 false)) (MarkovChain.metropolis Ψ π false) ≤
      (1 / 2 : ℝ) ^ 3 ∧ ((1 / 2 : ℝ) ^ 3) < 1 := by
  intro spec Ψ π
  refine ⟨dist_eval_metropolisStepPPT_metropolis_le_of_eq spec Ψ π 3 false
    (by simp [spec, Ψ]) fun y _ _ => ?_, by norm_num⟩
  have hπ (z : Bool) : π z = (3 : ℝ≥0∞)⁻¹ * (((if z then 2 else 1 : ℕ) : ℝ≥0∞) / (1 : ℕ)) := by
    cases z <;> simp [π, PMF.ofFintype_apply, div_eq_mul_inv, mul_comm]
  exact MarkovChain.metropolisRatio_of_symmetric_natWeights Ψ π
    (ENNReal.inv_ne_zero.mpr (by norm_num))
    (hπ false) (hπ y) Nat.one_ne_zero Nat.one_ne_zero
    (by simp [Ψ]) (by simp [Ψ, PMF.uniformOfFintype_apply])

end Cslib.Probability
