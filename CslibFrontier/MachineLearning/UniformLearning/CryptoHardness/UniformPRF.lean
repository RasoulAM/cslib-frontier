/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import CslibFrontier.MachineLearning.UniformLearning.MembershipOracle
public import CslibFrontier.MachineLearning.UniformLearning.ValidationCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform oracle-PPT learners and PRF unlearnability

A uniform polynomial-time membership-query learner (`UniformQueryLearner`) is a uniform strict
oracle-PPT algorithm (`IsOraclePPTOn`) that receives the input length `n` in unary, makes adaptive
queries to `membershipOracle f`, and outputs a hypothesis code `h : List Bool` evaluatable in
deterministic polynomial time (`ComputableInPolyTime eval Validation.encEval encBool`), including
De Morgan circuit prefixes via `Validation.runCode` (`UniformQueryLearner.ofCircuitCode`).

This module formalizes the forward reduction from pseudorandom functions to uniform
membership-query unlearnability, motivated by the cryptographic unlearnability arguments of
[GGM1986, Section 4, Theorem 4 and Corollary, pp. 802-804] and [Valiant1984, Sections 1 and 3,
CACM pp. 1135, 1137]. Specifically, it supplies three uniform polynomial-time components toward
[#4927](https://github.com/cslib-community/cslib-frontier/issues/4927):

1. **Uniform polynomial-time model.** Both the adaptive query phase and hypothesis evaluation are
   certified by uniform strict polynomial-time Turing-machine bounds (`IsOraclePPTOn` and
   `ComputableInPolyTime`), with no nonuniform circuits or fixed seeds.
2. **Multi-point fresh-sample distinguisher.** Given a learner `L` and polynomial accuracy
   parameters `(c, d)` giving margin `1 / P` with `P = (c + 1) * (n + 1) ^ d`,
   `prfLearnerDistinguisher L c d` runs `L` with length-normalized oracle queries, samples
   `m = 2 * P ^ 2 * (n + 2)` fresh uniform test points, queries the oracle on each, and checks via
   `Validation.check` whether empirical agreement reaches
   `(P + 1) * P * (n + 2) = m * (1 / 2 + 1 / (2 * P))`.
3. **Forward PRF-to-unlearnability reduction.** Against any `BooleanPRF` or
   `PseudorandomFunction`, no uniform oracle-PPT learner even weakly learns any concept family
   containing the PRF support on infinitely many input lengths
   (`BooleanPRF.not_frequently_learnsAt`, `BooleanPRF.not_weaklyUniformQueryLearnable`,
   `BooleanPRF.not_uniformQueryLearnable`, `PseudorandomFunction.not_weaklyUniformQueryLearnable`).

Scope boundaries (remaining open on
[#4927](https://github.com/cslib-community/cslib-frontier/issues/4927)): this module covers only
the forward PRF-to-uniform-query-unlearnability direction and does not formalize the converse
direction of [GGM1986, Section 4, Theorem 4] (from unpredictability to pseudorandomness), the
`P/poly` circuit unlearnability corollaries from PRGs or OWFs ([GGM1986, Section 4, Corollary];
[Valiant1984, Sections 1 and 3]), supersession of
`CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.GGM`, or result registration under
`CslibFrontierResults/Entries/`.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.UniformQueryLearner`: uniform strict oracle-PPT adaptive
  membership-query learner with polynomial-time hypothesis evaluator.
* `Cslib.MachineLearning.UniformLearning.UniformQueryLearner.ofCircuitCode`: constructor for
  learners emitting De Morgan circuit prefixes evaluated by `Validation.runCode`.
* `Cslib.MachineLearning.UniformLearning.UniformQueryLearner.hypothesis`: Boolean function denoted
  by a hypothesis code at arity `n`.
* `Cslib.MachineLearning.UniformLearning.UniformQueryLearner.LearnsAt`: learning a concept class at
  arity `n` with error `ε` and failure probability at most `δ`.
* `Cslib.MachineLearning.UniformLearning.UniformQueryLearnable`: asymptotic uniform oracle-PPT
  learnability with specified error and confidence schedules.
* `Cslib.MachineLearning.UniformLearning.WeaklyUniformQueryLearnable`: asymptotic uniform
  oracle-PPT weak learnability with error `1 / 2 - 1 / p n` and success probability `1 / r n`.
* `Cslib.MachineLearning.UniformLearning.prfDistinguisherMargin`,
  `Cslib.MachineLearning.UniformLearning.prfDistinguisherSamples`,
  `Cslib.MachineLearning.UniformLearning.prfDistinguisherCutoff`,
  `Cslib.MachineLearning.UniformLearning.prfLearnerDistinguisher`: the uniform multi-point
  fresh-sample oracle-PPT distinguisher built from a `UniformQueryLearner`.

## Main results

* `Cslib.MachineLearning.UniformLearning.UniformQueryLearnable.weaklyUniformQueryLearnable`:
  constant-parameter uniform learnability with `ε < 1 / 2` and `δ < 1` implies weak learnability.
* `Cslib.MachineLearning.UniformLearning.isOraclePPT_prfLearnerDistinguisher`: uniform strict
  oracle-PPT certificate for `prfLearnerDistinguisher`.
* Real-game acceptance probability lower bound for a target learned by `L`:
`Cslib.MachineLearning.UniformLearning.succProbability_evalBooleanOracle_prfLearnerDistinguisher_ge`
* `Cslib.MachineLearning.UniformLearning.negligible_booleanPRFIdealGame_prfLearnerDistinguisher`:
  ideal-game acceptance probability of `prfLearnerDistinguisher` against a uniformly random
  Boolean function is negligible.
* `Cslib.MachineLearning.UniformLearning.BooleanPRF.not_frequently_learnsAt`: no uniform
  oracle-PPT learner weakly learns a concept family containing a `BooleanPRF` support on
  infinitely many input lengths (forward PRF-to-unlearnability reduction, motivated by
  [GGM1986, Section 4]).
* `Cslib.MachineLearning.UniformLearning.BooleanPRF.not_weaklyUniformQueryLearnable`,
  `Cslib.MachineLearning.UniformLearning.BooleanPRF.not_uniformQueryLearnable`,
  `Cslib.MachineLearning.UniformLearning.PseudorandomFunction.not_weaklyUniformQueryLearnable`:
  uniform polynomial-time unlearnability of concept families containing any `BooleanPRF` or
  `PseudorandomFunction` (forward direction motivated by [GGM1986, Section 4] and
  [Valiant1984, Sections 1 and 3]).

## References

* Background motivation: [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random
  Functions*][GGM1986], Section 4 (Theorem 4 and Corollary, J. ACM 33(4), pp. 802-804);
  [L. G. Valiant, *A Theory of the Learnable*][Valiant1984], Sections 1 and 3 (CACM 27(11),
  pp. 1135, 1137).
* Reuses in-repo interfaces authored by Jonathan Katz (`PseudorandomFunction.CircuitLowerBound`),
  Olivia Daniels (`UniformLearning.MembershipOracle`), Vincent Liew
  (`UniformLearning.ValidationCircuit`), Phillipp Schoppmann (`Probability.PMF.UniformPi`), and
  Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, and Renfei Zhou (`Probability.PMF.Bind`,
  `Probability.PMF.EventBind`, `Probability.PMF.Union`).
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib.Crypto Cslib.Probability PACLearning Turing.MultiTapeTM Finset
open scoped BigOperators ENNReal NNReal

/-! ### Uniform oracle-PPT membership-query learners -/

/-- A uniform strict oracle-PPT adaptive membership-query learner producing hypothesis codes
evaluatable in deterministic polynomial time. -/
structure UniformQueryLearner where
  /-- Adaptive membership-query algorithm: given input dimension `n` in unary, queries the
  Boolean membership oracle and emits a hypothesis code. -/
  learn : ℕ → FunctionOracleComp Unit (List Bool)
  /-- Uniform strict oracle-PPT certificate for `learn`. -/
  learn_ppt : IsOraclePPTOn encUnary encBits learn
  /-- Deterministic evaluator mapping `(code, input)` to a predicted Boolean label. -/
  eval : List Bool × List Bool → Bool
  /-- Uniform deterministic polynomial-time certificate for `eval`. -/
  eval_ppt : ComputableInPolyTime eval Validation.encEval encBool

namespace UniformQueryLearner

/-- Construct a `UniformQueryLearner` emitting De Morgan circuit prefixes evaluated by
`Validation.runCode`. -/
@[expose] def ofCircuitCode (learn : ℕ → FunctionOracleComp Unit (List Bool))
    (learn_ppt : IsOraclePPTOn encUnary encBits learn) : UniformQueryLearner where
  learn := learn
  learn_ppt := learn_ppt
  eval := Validation.runCode
  eval_ppt := Validation.computableInPolyTime_runCode

/-- The `n`-bit Boolean hypothesis represented by `code` under `L.eval`. -/
def hypothesis (L : UniformQueryLearner) (n : ℕ) (code : List Bool) : BooleanFunction n :=
  fun x => L.eval (code, List.ofFn x)

/-- Pointwise evaluation of `L.hypothesis n code`. -/
@[simp, scoped grind =]
theorem hypothesis_apply (L : UniformQueryLearner) (n : ℕ) (code : List Bool) (x : BitString n) :
    L.hypothesis n code x = L.eval (code, List.ofFn x) := by
  unfold hypothesis
  rfl

/-- On any well-formed De Morgan circuit prefix, `ofCircuitCode` evaluates to the circuit's
Boolean function. -/
theorem hypothesis_ofCircuitCode_evalPrefix
    (learn : ℕ → FunctionOracleComp Unit (List Bool))
    (learn_ppt : IsOraclePPTOn encUnary encBits learn) {n : ℕ}
    (C : Circuits.Circuit Circuits.Boolean.signature n 1) (x : BitString n) :
    (ofCircuitCode learn learn_ppt).hypothesis n (Circuits.Boolean.evalPrefix C) x =
      C.eval Circuits.Boolean.interpretation x 0 :=
  Validation.runCode_evalPrefix C x

/-- `L` learns the concept class `C` at input length `n` with error `ε` and failure probability at
most `δ` when run against `membershipOracle f`. -/
def LearnsAt (L : UniformQueryLearner) (n : ℕ) (C : ConceptClass (BitString n) Bool)
    (ε δ : ℝ) : Prop :=
  ∀ f ∈ C,
    ((ProbComp.eval ((L.learn n).run (membershipOracle f))).toOuterMeasure
      {h | ε < uniformError f (L.hypothesis n h)}).toReal ≤ δ

/-- Characterize `LearnsAt` via the probability of emitting a hypothesis with error above `ε`. -/
theorem learnsAt_iff {L : UniformQueryLearner} {n : ℕ} {C : ConceptClass (BitString n) Bool}
    {ε δ : ℝ} :
    L.LearnsAt n C ε δ ↔ ∀ f ∈ C,
      ((ProbComp.eval ((L.learn n).run (membershipOracle f))).toOuterMeasure
        {h | ε < uniformError f (L.hypothesis n h)}).toReal ≤ δ :=
  Iff.rfl

/-- Learning at arity `n` is monotone in a smaller concept class, larger error, and larger failure
probability. -/
theorem LearnsAt.mono {L : UniformQueryLearner} {n : ℕ}
    {C C' : ConceptClass (BitString n) Bool} {ε ε' δ δ' : ℝ}
    (hL : L.LearnsAt n C ε δ) (hC : C' ⊆ C) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    L.LearnsAt n C' ε' δ' :=
  fun f hf =>
    (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      ((ProbComp.eval _).toOuterMeasure.mono fun _ hh => hε.trans_lt hh)).trans
      ((hL f (hC hf)).trans hδ)

end UniformQueryLearner

/-- A concept family `C` is uniformly oracle-PPT query-learnable with error schedule `ε` and
failure-probability schedule `δ` if some `UniformQueryLearner` achieves `(ε n, δ n)` for all
sufficiently large `n`. -/
def UniformQueryLearnable (C : ∀ n, ConceptClass (BitString n) Bool) (ε δ : ℕ → ℝ) : Prop :=
  ∃ L : UniformQueryLearner, ∀ᶠ n in Filter.atTop, L.LearnsAt n (C n) (ε n) (δ n)

/-- Unfold `UniformQueryLearnable` as existence of an eventually accurate `UniformQueryLearner`. -/
theorem uniformQueryLearnable_iff {C : ∀ n, ConceptClass (BitString n) Bool} {ε δ : ℕ → ℝ} :
    UniformQueryLearnable C ε δ ↔
      ∃ L : UniformQueryLearner, ∀ᶠ n in Filter.atTop, L.LearnsAt n (C n) (ε n) (δ n) :=
  Iff.rfl

/-- `UniformQueryLearnable` is monotone in smaller concept classes and weaker error/confidence
schedules. -/
theorem UniformQueryLearnable.mono {C C' : ∀ n, ConceptClass (BitString n) Bool}
    {ε ε' δ δ' : ℕ → ℝ} (hL : UniformQueryLearnable C ε δ)
    (hC : ∀ᶠ n in Filter.atTop, C' n ⊆ C n) (hε : ∀ᶠ n in Filter.atTop, ε n ≤ ε' n)
    (hδ : ∀ᶠ n in Filter.atTop, δ n ≤ δ' n) :
    UniformQueryLearnable C' ε' δ' := by
  obtain ⟨L, hLe⟩ := hL
  exact ⟨L, by filter_upwards [hLe, hC, hε, hδ] with n hn hCn hεn hδn using hn.mono hCn hεn hδn⟩

/-- A concept family `C` is weakly uniformly oracle-PPT query-learnable if some
`UniformQueryLearner` achieves error `1 / 2 - 1 / p n` with success probability at least `1 / r n`
for polynomially bounded positive `p, r` and all sufficiently large `n`. -/
def WeaklyUniformQueryLearnable (C : ∀ n, ConceptClass (BitString n) Bool) : Prop :=
  ∃ (L : UniformQueryLearner) (p r : ℕ → ℕ),
    PolynomiallyBounded p ∧ PolynomiallyBounded r ∧
      (∀ n, 0 < p n) ∧ (∀ n, 0 < r n) ∧
      ∀ᶠ n in Filter.atTop, L.LearnsAt n (C n) (1 / 2 - 1 / (p n : ℝ)) (1 - 1 / (r n : ℝ))

/-- Unfold `WeaklyUniformQueryLearnable`. -/
theorem weaklyUniformQueryLearnable_iff {C : ∀ n, ConceptClass (BitString n) Bool} :
    WeaklyUniformQueryLearnable C ↔
      ∃ (L : UniformQueryLearner) (p r : ℕ → ℕ),
        PolynomiallyBounded p ∧ PolynomiallyBounded r ∧
          (∀ n, 0 < p n) ∧ (∀ n, 0 < r n) ∧
          ∀ᶠ n in Filter.atTop, L.LearnsAt n (C n) (1 / 2 - 1 / (p n : ℝ)) (1 - 1 / (r n : ℝ)) :=
  Iff.rfl

/-- `WeaklyUniformQueryLearnable` is monotone in smaller concept classes. -/
theorem WeaklyUniformQueryLearnable.mono {C C' : ∀ n, ConceptClass (BitString n) Bool}
    (hL : WeaklyUniformQueryLearnable C) (hC : ∀ᶠ n in Filter.atTop, C' n ⊆ C n) :
    WeaklyUniformQueryLearnable C' := by
  obtain ⟨L, p, r, hp, hr, hp0, hr0, hLe⟩ := hL
  exact ⟨L, p, r, hp, hr, hp0, hr0, by
    filter_upwards [hLe, hC] with n hn hCn using hn.mono hCn le_rfl le_rfl⟩

/-- Constant-parameter uniform learnability with error `ε < 1 / 2` and failure probability `δ < 1`
implies `WeaklyUniformQueryLearnable`. -/
theorem UniformQueryLearnable.weaklyUniformQueryLearnable
    {C : ∀ n, ConceptClass (BitString n) Bool} {ε δ : ℝ}
    (hL : UniformQueryLearnable C (fun _ => ε) (fun _ => δ))
    (hε : ε < 1 / 2) (hδ : δ < 1) :
    WeaklyUniformQueryLearnable C := by
  obtain ⟨L, hLe⟩ := hL
  let P : ℕ := max 1 ⌈(1 / 2 - ε)⁻¹⌉₊
  let R : ℕ := max 1 ⌈(1 - δ)⁻¹⌉₊
  have hPpos : 0 < P := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hRpos : 0 < R := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hεle : ε ≤ 1 / 2 - 1 / (P : ℝ) := by
    have h1 : (1 / 2 - ε)⁻¹ ≤ (P : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 : 1 / (P : ℝ) ≤ 1 / 2 - ε := by
      rw [one_div]
      exact (inv_le_comm₀ (Nat.cast_pos.mpr hPpos) (by linarith)).mpr h1
    linarith
  have hδle : δ ≤ 1 - 1 / (R : ℝ) := by
    have h1 : (1 - δ)⁻¹ ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 : 1 / (R : ℝ) ≤ 1 - δ := by
      rw [one_div]
      exact (inv_le_comm₀ (Nat.cast_pos.mpr hRpos) (by linarith)).mpr h1
    linarith
  refine ⟨L, fun _ => P, fun _ => R, PolynomiallyBounded.const P, PolynomiallyBounded.const R,
    fun _ => hPpos, fun _ => hRpos, ?_⟩
  filter_upwards [hLe] with n hn using hn.mono subset_rfl hεle hδle

/-! ### Multi-point fresh-sample distinguisher -/

/-- Inverse-margin polynomial `P(n) = (c + 1) * (n + 1) ^ d` used by `prfLearnerDistinguisher`. -/
@[expose] def prfDistinguisherMargin (c d n : ℕ) : ℕ :=
  (c + 1) * (n + 1) ^ d

private theorem one_le_prfDistinguisherMargin (c d n : ℕ) : 1 ≤ prfDistinguisherMargin c d n :=
  Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos n))

/-- Number of fresh uniform challenge points `2 * P(n) ^ 2 * (n + 2)` queried by
`prfLearnerDistinguisher`. -/
@[expose] def prfDistinguisherSamples (c d n : ℕ) : ℕ :=
  2 * prfDistinguisherMargin c d n ^ 2 * (n + 2)

/-- Agreement cutoff `(P(n) + 1) * P(n) * (n + 2) = m * (1 / 2 + 1 / (2 * P(n)))` used by
`prfLearnerDistinguisher`. -/
@[expose] def prfDistinguisherCutoff (c d n : ℕ) : ℕ :=
  (prfDistinguisherMargin c d n + 1) * prfDistinguisherMargin c d n * (n + 2)

private def normalizeQuery (n : ℕ) (request : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  List.take 1 <$> ProbOracleComp.query ((), (request.2 ++ List.replicate n false).take n)

private def labelChallengePoint (x : List Bool) :
    FunctionOracleComp Unit (List Bool × Bool) := do
  let reply ← List.take 1 <$> ProbOracleComp.query ((), x)
  pure (x, reply.headD false)

/-- Uniform multi-point fresh-sample distinguisher built from `L : UniformQueryLearner` and
polynomial accuracy parameters `(c, d)`: run `L.learn n` with queries normalized to length `n`,
sample `prfDistinguisherSamples c d n` fresh uniform `n`-bit points, query the oracle on each,
and accept via `Validation.check L.eval` iff empirical agreement reaches
`prfDistinguisherCutoff c d n`. -/
noncomputable def prfLearnerDistinguisher (L : UniformQueryLearner) (c d : ℕ) :
    OracleDistinguisher :=
  fun n _ => do
    let h ← ProbOracleComp.simulate (normalizeQuery n) (L.learn n)
    let zs ← ProbOracleComp.sample
      (OracleComp.replicate (prfDistinguisherSamples c d n) (BitString.sampleList n))
    let rows ← zs.mapM labelChallengePoint
    pure (Validation.check L.eval ⟨prfDistinguisherCutoff c d n, h, rows⟩)

private theorem computableInPolyTime_prfDistinguisherMargin (c d : ℕ) :
    ComputableInPolyTime (prfDistinguisherMargin c d) encUnary encUnary := by
  unfold prfDistinguisherMargin
  have : ∀ k : ℕ, ComputableInPolyTime (fun n : ℕ => (n + 1) ^ k) encUnary encUnary := by
    intro k
    induction k with
    | zero => simpa using ComputableInPolyTime.const (1 : ℕ)
    | succ k ih =>
      simp_rw [pow_succ]
      realize_ppt
  have _ := this d
  realize_ppt

private theorem computableInPolyTime_prfDistinguisherSamples (c d : ℕ) :
    ComputableInPolyTime (prfDistinguisherSamples c d) encUnary encUnary := by
  have _ := computableInPolyTime_prfDistinguisherMargin c d
  unfold prfDistinguisherSamples
  simp_rw [sq]
  realize_ppt

private theorem computableInPolyTime_prfDistinguisherCutoff (c d : ℕ) :
    ComputableInPolyTime (prfDistinguisherCutoff c d) encUnary encUnary := by
  have _ := computableInPolyTime_prfDistinguisherMargin c d
  unfold prfDistinguisherCutoff
  realize_ppt

private theorem computableInPolyTime_checkTriple (L : UniformQueryLearner) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool × Bool) =>
        Validation.check L.eval ⟨p.1, p.2.1, p.2.2⟩)
      (encProd encUnary (encProd encBits Validation.encRows)) encBool := by
  have _ : ComputableInPolyTime L.eval (encProd encBits encBits) encBool := L.eval_ppt
  unfold Validation.check Validation.score Validation.encRows
  polytime

/-- Uniform strict oracle-PPT certificate for `prfLearnerDistinguisher`. -/
theorem isOraclePPT_prfLearnerDistinguisher (L : UniformQueryLearner) (c d : ℕ) :
    IsOraclePPT encBool (prfLearnerDistinguisher L c d) := by
  have hnorm : IsOraclePPTOn
      (encStatelessHandlerCall encUnary (encFinEnum Unit)) encBits
      (fun pair : ℕ × (Unit × List Bool) => normalizeQuery pair.1 pair.2) := by
    unfold normalizeQuery encStatelessHandlerCall
    exact IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hsim : IsOraclePPTOn encUnary encBits
      (fun n => ProbOracleComp.simulate (normalizeQuery n) (L.learn n)) :=
    L.learn_ppt.isOraclePPTOn_simulate ComputableInPolyTime.id' hnorm
  have hsamp : IsPPTOn encUnary (encList encBits)
      (fun n => OracleComp.replicate (prfDistinguisherSamples c d n) (BitString.sampleList n)) := by
    have _ := computableInPolyTime_prfDistinguisherSamples c d
    realize_ppt
  have hlbl : IsOraclePPTOn encBits (encProd encBits encBool) labelChallengePoint := by
    have _ : IsOraclePPTOn (Operation := Unit) encBits encBits
        (fun x => List.take 1 <$> ProbOracleComp.query ((), x)) :=
      IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
    realize_ppt [labelChallengePoint]
  have hchk := computableInPolyTime_checkTriple L
  have hcut := computableInPolyTime_prfDistinguisherCutoff c d
  apply IsOraclePPTOn.isOraclePPT
  unfold prfLearnerDistinguisher
  refine (hsim.preprocess (prepare := Prod.fst) (by realize_ppt)).bind_with
    (middle := encBits) ?_
  refine ((hsamp.isOraclePPTOn.preprocess
    (prepare := fun p : (ℕ × List Bool) × List Bool => p.1.1) (by realize_ppt)).bind_with
      (middle := encList encBits) ?_)
  refine ((IsOraclePPTOn.mapMWith (item := encBits) (output := encProd encBits encBool)
    (by realize_ppt) (hlbl.preprocess (prepare := Prod.snd) (by realize_ppt))).bind_with
      (middle := Validation.encRows) ?_)
  have hprep : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × List (List Bool)) × List (List Bool × Bool) =>
        (prfDistinguisherCutoff c d p.1.1.1.1, p.1.1.2, p.2))
      (encProd (encProd (encProd (encProd encUnary encBits) encBits) (encList encBits))
        Validation.encRows)
      (encProd encUnary (encProd encBits Validation.encRows)) := by
    unfold Validation.encRows
    realize_ppt
  exact (hchk.comp hprep).isOraclePPTOn

/-! ### Exact evaluation law against a fixed Boolean function -/

private theorem eval_replicate_sampleList (m n : ℕ) :
    ProbComp.eval (OracleComp.replicate m (BitString.sampleList n)) =
      (PMF.uniformOfFintype (Fin m → BitString n)).map
        fun z => List.ofFn fun j => List.ofFn (z j) := by
  simpa only [BitString.eval_sampleList, BitString.uniformList] using
    ProbComp.eval_replicate_of_uniform m (BitString.sampleList n) List.ofFn
      (by simp [BitString.eval_sampleList, BitString.uniformList])

private theorem run_normalize_eq_membership (L : UniformQueryLearner) (n : ℕ)
    (f : BooleanFunction n) :
    (ProbOracleComp.simulate (normalizeQuery n) (L.learn n)).run
        (fun req => pure (booleanOracle n f req.2)) =
      (L.learn n).run (membershipOracle f) := by
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext ⟨⟨⟩, w⟩
  simp only [normalizeQuery, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    ← BitString.ofFn_ofList_eq_take, booleanOracle, List.length_ofFn, ↓reduceIte,
    BitString.ofList_ofFn, List.take_succ_cons, List.take_zero, membershipOracle]

private theorem run_mapM_labelChallengePoint {m n : ℕ} (f : BooleanFunction n)
    (z : Fin m → BitString n) :
    ((List.ofFn fun j => List.ofFn (z j)).mapM labelChallengePoint).run
        (fun req => pure (booleanOracle n f req.2)) =
      pure (Validation.rows f z) := by
  simp only [ProbOracleComp.run_mapM, labelChallengePoint, ProbOracleComp.run_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure,
    pure_bind, List.mapM_pure, List.map_ofFn, Function.comp_def, booleanOracle,
    List.length_ofFn, ↓reduceIte, BitString.ofList_ofFn, List.take_succ_cons, List.take_zero,
    List.headD_cons, Validation.rows]

/-- Exact evaluation law of `prfLearnerDistinguisher L c d` against a fixed `f : BooleanFunction n`:
run `L.learn n` against `membershipOracle f`, draw `m` independent uniform points `z`, and test
whether `QueryLearner.agreeCount f (L.hypothesis n h) z` reaches the cutoff. -/
theorem evalBooleanOracle_prfLearnerDistinguisher (L : UniformQueryLearner) (c d n : ℕ)
    (f : BooleanFunction n) :
    evalBooleanOracle (prfLearnerDistinguisher L c d) n f =
      (ProbComp.eval ((L.learn n).run (membershipOracle f))).bind fun h =>
        (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).map fun z =>
          decide (prfDistinguisherCutoff c d n ≤
            QueryLearner.agreeCount f (L.hypothesis n h) z) := by
  simp only [evalBooleanOracle, prfLearnerDistinguisher, ProbOracleComp.run_bind,
    run_normalize_eq_membership, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbComp.eval_bind, eval_replicate_sampleList, PMF.bind_map, Function.comp_def,
    run_mapM_labelChallengePoint, ProbComp.eval_pure, PMF.pure_bind,
    Validation.check, Validation.score_rows _ f (L.hypothesis n _) _ (fun _ => rfl)]
  rfl

/-! ### Real-game acceptance lower bound -/

private theorem two_mul_exp_neg_add_two_le_half (n : ℕ) :
    2 * Real.exp (-((n + 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h3 : (4 : ℝ) ≤ Real.exp ((n + 2 : ℕ) : ℝ) :=
    h2.trans (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_add_left 2 n))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) zero_lt_two]
  linarith

private theorem prfDistinguisherCutoff_eq_samples_mul (c d n : ℕ) :
    (prfDistinguisherCutoff c d n : ℝ) =
      (prfDistinguisherSamples c d n : ℝ) *
        (1 / 2 + 1 / (2 * (prfDistinguisherMargin c d n : ℝ))) := by
  have hPne : (prfDistinguisherMargin c d n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (one_le_prfDistinguisherMargin c d n)).ne'
  unfold prfDistinguisherCutoff prfDistinguisherSamples
  push_cast
  field_simp [hPne]

private theorem hoeffding_exponent_eq (c d n : ℕ) :
    -2 * (prfDistinguisherSamples c d n : ℝ) *
      (1 / (2 * (prfDistinguisherMargin c d n : ℝ))) ^ 2 = -((n + 2 : ℕ) : ℝ) := by
  have hPne : (prfDistinguisherMargin c d n : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (one_le_prfDistinguisherMargin c d n)).ne'
  unfold prfDistinguisherSamples
  push_cast
  field_simp [hPne]

private theorem toOuterMeasure_agreeCount_lt_cutoff_le {n c d : ℕ}
    (f g : BooleanFunction n)
    (herr : uniformError f g ≤ 1 / 2 - 1 / (prfDistinguisherMargin c d n : ℝ)) :
    ((PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).toOuterMeasure
      {z | QueryLearner.agreeCount f g z < prfDistinguisherCutoff c d n}).toReal ≤
      2 * Real.exp (-((n + 2 : ℕ) : ℝ)) := by
  set P : ℕ := prfDistinguisherMargin c d n
  set m : ℕ := prfDistinguisherSamples c d n
  have hH := QueryLearner.toOuterMeasure_agreeCount_dev_le (t := m) f g
    (show 0 ≤ (1 : ℝ) / (2 * P) by positivity)
  rw [hoeffding_exponent_eq c d n] at hH
  have hsub : {z : Fin m → BitString n |
      QueryLearner.agreeCount f g z < prfDistinguisherCutoff c d n} ⊆
      {z | (m : ℝ) * (1 / (2 * P)) ≤
        |(QueryLearner.agreeCount f g z : ℝ) - m * (1 - uniformError f g)|} := by
    intro z hz
    have hzR : (QueryLearner.agreeCount f g z : ℝ) < prfDistinguisherCutoff c d n := by
      exact_mod_cast hz
    have hcut : (prfDistinguisherCutoff c d n : ℝ) =
        (m : ℝ) * (1 / 2 + 1 / (2 * (P : ℝ))) := prfDistinguisherCutoff_eq_samples_mul c d n
    have hm := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α := ℝ) m)
    have hring : (m : ℝ) * (1 - uniformError f g) - (m : ℝ) * (1 / 2 + 1 / (2 * P)) -
        (m : ℝ) * (1 / (2 * P)) = (m : ℝ) * (1 / 2 - 1 / (P : ℝ)) - (m : ℝ) * uniformError f g := by
      ring
    simp only [Set.mem_ofPred_eq]
    refine le_trans ?_ (neg_le_abs _)
    linarith
  ennreal_to_real using ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub).trans hH

/-- **Real-game completeness of `prfLearnerDistinguisher`**: if `L` learns `{f}` with error
`1 / 2 - 1 / prfDistinguisherMargin c d n` and failure probability at most `1 - 1 / r`,
then `prfLearnerDistinguisher L c d` accepts `f` with probability at least `1 / (2 * r)`. -/
theorem succProbability_evalBooleanOracle_prfLearnerDistinguisher_ge
    (L : UniformQueryLearner) (c d n r : ℕ) (f : BooleanFunction n)
    (hL : L.LearnsAt n {f}
      (1 / 2 - 1 / (prfDistinguisherMargin c d n : ℝ)) (1 - 1 / (r : ℝ))) :
    (1 : ℝ) / (2 * r) ≤
      (Game.succProbability (evalBooleanOracle (prfLearnerDistinguisher L c d) n f) : ℝ) := by
  let μ := ProbComp.eval ((L.learn n).run (membershipOracle f))
  let good : Set (List Bool) :=
    {h | uniformError f (L.hypothesis n h) ≤ 1 / 2 - 1 / (prfDistinguisherMargin c d n : ℝ)}
  let test (h : List Bool) : PMF Bool :=
    (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).map fun z =>
      decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f (L.hypothesis n h) z)
  rw [evalBooleanOracle_prfLearnerDistinguisher, Game.coe_succProbability,
    ← PMF.toOuterMeasure_apply_singleton, show (1 : ℝ) / (2 * r) = 1 / (r : ℝ) * (1 / 2) by ring]
  refine PMF.toOuterMeasure_bind_ge_mul μ test good {true} (by norm_num) ?_ fun h _ hh => ?_
  · have hcompl := PMF.toOuterMeasure_toReal_add_compl μ good
    have hbad : (μ.toOuterMeasure goodᶜ).toReal ≤ 1 - 1 / (r : ℝ) := by
      simpa only [good, Set.compl_ofPred, not_le] using hL f (Set.mem_singleton_self f)
    linarith
  · rw [PMF.toOuterMeasure_apply_singleton, PMF.toReal_true_eq_one_sub,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre : (fun z : Fin (prfDistinguisherSamples c d n) → BitString n =>
          decide (prfDistinguisherCutoff c d n ≤
            QueryLearner.agreeCount f (L.hypothesis n h) z)) ⁻¹' {false} =
        {z | QueryLearner.agreeCount f (L.hypothesis n h) z < prfDistinguisherCutoff c d n} := by
      ext z
      simp
    rw [hpre]
    linarith [toOuterMeasure_agreeCount_lt_cutoff_le (c := c) (d := d) f (L.hypothesis n h) hh,
      two_mul_exp_neg_add_two_le_half n]

/-! ### Ideal-game acceptance upper bound via lazy random-oracle completion -/

private def adaptToBitStringOracle (n : ℕ) (prog : FunctionOracleComp Unit (List Bool)) :
    ProbOracleComp (fun _ : BitString n => Bool) (List Bool) :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      fun req => (fun b => [b]) <$> ProbOracleComp.query (BitString.ofList n req.2))
    prog

private theorem interpret_adaptToBitStringOracle (n : ℕ)
    (prog : FunctionOracleComp Unit (List Bool)) (f : BooleanFunction n) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
        (adaptToBitStringOracle n prog) =
      ProbComp.eval (prog.run (membershipOracle f)) := by
  simp only [adaptToBitStringOracle, OracleComp.interpret_interpret,
    OracleComp.interpret_sumHandler, ProbOracleComp.interpret_sample, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, ProbOracleComp.eval_run, membershipOracle, ProbComp.eval_pure]
  exact congrArg (OracleComp.interpret · prog) <| funext fun
    | .inl _ => by simp [ProbComp.unifFin]
    | .inr _ => by simp [OracleComp.sumHandler]

private theorem isQueryBounded_adaptToBitStringOracle {n q : ℕ}
    {prog : FunctionOracleComp Unit (List Bool)} (hq : prog.IsQueryBounded q) :
    (adaptToBitStringOracle n prog).IsQueryBounded q :=
  hq.interpret fun
    | .inl _ => ProbOracleComp.IsQueryBounded.sample _
    | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

private theorem complete_agreeCount_ge_cutoff_le {n c d : ℕ}
    (cache : RandomOracle.Cache (fun _ : BitString n => Bool))
    (g : BooleanFunction n) (z : Fin (prfDistinguisherSamples c d n) → BitString n)
    (hfresh : ∀ j, cache (z j) = none) (hinj : Function.Injective z) :
    (((RandomOracle.complete (fun _ : BitString n => PMF.uniformOfFintype Bool) cache).map
      fun f => decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f g z)).toOuterMeasure
        {true}).toReal ≤ Real.exp (-((n + 2 : ℕ) : ℝ)) := by
  let m : ℕ := prfDistinguisherSamples c d n
  have hH := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin m => PMF.uniformOfFintype Bool)
    (fun j b => if g (z j) = b then (1 : ℝ) else 0) (fun _ b _ => by split_ifs <;> norm_num)
    (show 0 ≤ (1 : ℝ) / (2 * (prfDistinguisherMargin c d n : ℝ)) by positivity)
  rw [Fintype.card_fin, hoeffding_exponent_eq c d n] at hH
  rw [PMF.toOuterMeasure_map_apply, show (fun f => decide (prfDistinguisherCutoff c d n ≤
        QueryLearner.agreeCount f g z)) ⁻¹' {true} = (fun f j => f (z j)) ⁻¹'
        {b | prfDistinguisherCutoff c d n ≤ (Finset.univ.filter fun j => g (z j) = b j).card}
      from Set.ext fun _ => by simp [QueryLearner.agreeCount_eq_card],
    ← PMF.toOuterMeasure_map_apply, RandomOracle.complete, PMF.pi_map_comp_injective _ hinj,
    show (fun j : Fin m => (cache (z j)).elim (PMF.uniformOfFintype Bool) PMF.pure) =
      fun _ => PMF.uniformOfFintype Bool from funext fun j => by simp [hfresh j]]
  refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((PMF.pi _).toOuterMeasure.mono fun b hb => ?_)).trans hH
  have hmean (j : Fin m) : ∑ a : Bool, ((PMF.uniformOfFintype Bool) a).toReal *
      (if g (z j) = a then (1 : ℝ) else 0) = 1 / 2 := by
    cases g (z j) <;> simp [PMF.uniformOfFintype_apply]
  simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.natCast_card_filter, ← mul_add, m,
    ← prfDistinguisherCutoff_eq_samples_mul]
  exact_mod_cast hb

private theorem toOuterMeasure_bad_challenge_le {n m q : ℕ}
    (listCache : List (BitString n × Bool)) (hlen : listCache.length ≤ q) :
    ((PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {z | ¬ ((∀ j, RandomOracle.ofList listCache (z j) = none) ∧
        Function.Injective z)}).toReal ≤
      ((m * q + m ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  have hhit := PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le
    (fun _ : Fin m => listCache.map Prod.fst)
  have hcol := PMF.toOuterMeasure_not_injective_uniformOfFintype_le (Fin m) (BitString n)
  ennreal_to_real at hhit hcol
  simp only [List.length_map, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hhit hcol
  refine (PMF.toOuterMeasure_toReal_le_add (PMF.uniformOfFintype _)
    (s := {z | ∃ j, z j ∈ listCache.map Prod.fst}) (t := {z | ¬ Function.Injective z})
    fun z hz => by
      simp only [Set.mem_ofPred_eq, not_and_or, not_forall, RandomOracle.ofList,
        ← Option.isSome_iff_ne_none, List.lookup_isSome_iff, List.mem_map, Prod.exists, beq_iff_eq,
        @eq_comm _ (z _)] at hz ⊢
      exact hz).trans ?_
  refine (add_le_add hhit hcol).trans ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left m hlen)
    ((Nat.choose_two_right m ▸ Nat.div_le_self _ 2).trans
      ((Nat.mul_le_mul_left m (Nat.sub_le m 1)).trans_eq (sq m).symm))

private theorem ideal_cache_step_le {n c d q : ℕ}
    (listCache : List (BitString n × Bool)) (g : BooleanFunction n) (hlen : listCache.length ≤ q) :
    (((RandomOracle.complete (fun _ : BitString n => PMF.uniformOfFintype Bool)
      (RandomOracle.ofList listCache)).bind fun f =>
        (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).map fun z =>
          decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f g z)) true).toReal ≤
      Real.exp (-((n + 2 : ℕ) : ℝ)) +
        ((prfDistinguisherSamples c d n * q + prfDistinguisherSamples c d n ^ 2 : ℕ) : ℝ) /
          (2 : ℝ) ^ n := by
  simp only [PMF.map]
  rw [PMF.bind_comm, ← PMF.toOuterMeasure_apply_singleton]
  have hstep := PMF.toOuterMeasure_bind_failure_toReal_le
    (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n))
    (fun z => (RandomOracle.complete (fun _ : BitString n => PMF.uniformOfFintype Bool)
      (RandomOracle.ofList listCache)).map fun f =>
        decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f g z))
    {z | (∀ j, RandomOracle.ofList listCache (z j) = none) ∧ Function.Injective z} {true}
    (Real.exp_pos _).le fun z _ ⟨hfr, hinj⟩ =>
      complete_agreeCount_ge_cutoff_le (RandomOracle.ofList listCache) g z hfr hinj
  rw [Set.compl_ofPred, add_comm] at hstep
  exact hstep.trans (add_le_add_right
    (toOuterMeasure_bad_challenge_le (m := prfDistinguisherSamples c d n) listCache hlen) _)

/-- **Finite-`n` ideal-game soundness of `prfLearnerDistinguisher`**: if `(L.learn n)` makes at most
`q` membership queries, then `prfLearnerDistinguisher L c d` accepts a uniformly random Boolean
function with probability at most `exp(-(n + 2)) + (m * q + m ^ 2) / 2 ^ n`, where
`m = prfDistinguisherSamples c d n`. -/
theorem succProbability_booleanPRFIdealGame_prfLearnerDistinguisher_le
    (L : UniformQueryLearner) (c d n q : ℕ) (hq : (L.learn n).IsQueryBounded q) :
    (Game.succProbability (booleanPRFIdealGame (prfLearnerDistinguisher L c d) n) : ℝ) ≤
      Real.exp (-((n + 2 : ℕ) : ℝ)) +
        ((prfDistinguisherSamples c d n * q + prfDistinguisherSamples c d n ^ 2 : ℕ) : ℝ) /
          (2 : ℝ) ^ n := by
  classical
  let dist : BitString n → PMF Bool := fun _ => PMF.uniformOfFintype Bool
  let prog := adaptToBitStringOracle n (L.learn n)
  let post (h : List Bool) (f : BooleanFunction n) : PMF Bool :=
    (PMF.uniformOfFintype (Fin (prfDistinguisherSamples c d n) → BitString n)).map fun z =>
      decide (prfDistinguisherCutoff c d n ≤ QueryLearner.agreeCount f (L.hypothesis n h) z)
  have heager : booleanPRFIdealGame (prfLearnerDistinguisher L c d) n =
      ((RandomOracle.complete dist (fun _ => none)).bind fun f =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x))
          prog).map (·, f)).bind fun p => post p.1 p.2 := by
    simp only [booleanPRFIdealGame, RandomOracle.complete, dist, Option.elim_none,
      PMF.pi_uniformOfFintype, pmf_norm, Function.comp_def, interpret_adaptToBitStringOracle, prog,
      post]
    exact congrArg _ (funext (evalBooleanOracle_prfLearnerDistinguisher L c d n))
  have hlazy := RandomOracle.run_interpret_answer_complete_prob dist prog (fun _ => none)
  simp only [PMF.monad_bind_eq_bind] at hlazy
  rw [heager, ← hlazy, ← RandomOracle.ofList_nil, ← RandomOracle.run_interpret_memoize_prob,
    Game.coe_succProbability]
  simp only [pmf_norm, Function.comp_def]
  ennreal_to_real using PMF.bind_apply_le_on_support (ProbOracleComp.runWith (memoize dist) prog [])
    (f := fun p => (RandomOracle.complete dist (RandomOracle.ofList p.2)).bind fun f =>
      post p.1 f) (b := true)
    (c := ENNReal.ofReal (Real.exp (-((n + 2 : ℕ) : ℝ)) +
      ((prfDistinguisherSamples c d n * q + prfDistinguisherSamples c d n ^ 2 : ℕ) : ℝ) /
        (2 : ℝ) ^ n)) fun ⟨h, listCache⟩ hp => by
      ennreal_to_real using ideal_cache_step_le (c := c) (d := d) listCache (L.hypothesis n h)
        (by simpa using (RandomOracle.memoize_cache_bounds_prob dist prog (fun _ => 0) q 0
          (isQueryBounded_adaptToBitStringOracle hq)
          (OracleComp.QueriesSatisfy.of_forall (fun | .inl _ => trivial | .inr _ => le_rfl) prog)
          [] listCache h hp).1)

private theorem exp_neg_add_two_le_inv_two_pow (n : ℕ) :
    Real.exp (-((n + 2 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    rw [show (n : ℝ) = n * 1 by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ zero_le_two h1 n
  have h3 : Real.exp (n : ℝ) ≤ Real.exp ((n + 2 : ℕ) : ℝ) :=
    Real.exp_le_exp.mpr (Nat.cast_le (α := ℝ).mpr (Nat.le_add_right n 2))
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (h2.trans h3)

/-- The ideal-game acceptance probability of `prfLearnerDistinguisher L c d` against a uniformly
random Boolean function is negligible. -/
theorem negligible_booleanPRFIdealGame_prfLearnerDistinguisher
    (L : UniformQueryLearner) (c d : ℕ) :
    Negligible fun n =>
      Game.succProbability (booleanPRFIdealGame (prfLearnerDistinguisher L c d) n) := by
  obtain ⟨cq, dq, hq⟩ := L.learn_ppt.query_bounds
  let Q (n : ℕ) : ℕ := cq * (n + 1) ^ dq
  have hQ_bound : ∀ n, (L.learn n).IsQueryBounded (Q n) := fun n => by
    have hb := (hq n).1
    simpa only [encUnary_apply, List.length_replicate, Q] using hb
  let num (n : ℕ) : ℕ :=
    1 + prfDistinguisherSamples c d n * Q n + prfDistinguisherSamples c d n ^ 2
  have hnum_poly : PolynomiallyBounded num := by
    dsimp only [num, prfDistinguisherSamples, prfDistinguisherMargin, Q]
    fun_prop
  have hneg : Negligible fun n => (num n : ℝ≥0) / (2 : ℝ≥0) ^ n := by negligible
  refine negligible_of_le hneg fun n => ?_
  rw [← NNReal.coe_le_coe]
  have hstep := succProbability_booleanPRFIdealGame_prfLearnerDistinguisher_le L c d n (Q n)
    (hQ_bound n)
  have hexp := exp_neg_add_two_le_inv_two_pow n
  refine hstep.trans ?_
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrhs : (((num n : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) =
      ((2 : ℝ) ^ n)⁻¹ +
        ((prfDistinguisherSamples c d n * Q n + prfDistinguisherSamples c d n ^ 2 : ℕ) : ℝ) /
          (2 : ℝ) ^ n := by
    push_cast [num, NNReal.coe_div, NNReal.coe_pow]
    field_simp
    ring
  linarith

/-! ### Uniform PRF unlearnability theorems -/

/-- **Uniform PRF unlearnability (infinitely-often weak form)**: if `D` is a `BooleanPRF` whose
support is eventually contained in the concept family `C`, then no `UniformQueryLearner` weakly
learns `C n` with error `1 / 2 - 1 / p n` and confidence `1 / r n` (for polynomially bounded
eventually positive `p, r`) on infinitely many input lengths `n`.

This is the forward PRF-to-uniform-query-unlearnability direction motivated by
[GGM1986, Section 4, Theorem 4 and Corollary, pp. 802-804] and
[Valiant1984, Sections 1 and 3, CACM pp. 1135, 1137]; the converse direction of GGM Theorem 4 and
the `P/poly` circuit corollaries from PRGs/OWFs remain open on
[#4927](https://github.com/cslib-community/cslib-frontier/issues/4927). -/
theorem BooleanPRF.not_frequently_learnsAt {D : ∀ n, PMF (BooleanFunction n)}
    (hD : BooleanPRF D) {C : ∀ n, ConceptClass (BitString n) Bool}
    (hC : ∀ᶠ n in Filter.atTop, ∀ f ∈ (D n).support, f ∈ C n)
    (L : UniformQueryLearner) {p r : ℕ → ℕ}
    (hp : PolynomiallyBounded p) (hr : PolynomiallyBounded r)
    (hp0 : ∀ᶠ n in Filter.atTop, 0 < p n) (hr0 : ∀ᶠ n in Filter.atTop, 0 < r n) :
    ¬ ∃ᶠ n in Filter.atTop, L.LearnsAt n (C n) (1 / 2 - 1 / (p n : ℝ)) (1 - 1 / (r n : ℝ)) := by
  intro hfreq
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
  let adv := prfLearnerDistinguisher L c d
  have hreal_neg : Negligible fun n => Game.succProbability (booleanPRFRealGame D adv n) := by
    have _ := negligible_booleanPRFIdealGame_prfLearnerDistinguisher L c d
    have _ := hD adv (isOraclePPT_prfLearnerDistinguisher L c d)
    negligible using fun n => Game.succProbability_le_add_of_advantage_le
      (g₀ := booleanPRFRealGame D adv n) (g₁ := booleanPRFIdealGame adv n) le_rfl
  have hsmall := hreal_neg.eventually_le_inv_polynomial
    (p := fun n => 4 * (r n + 1)) (by fun_prop) (fun n => Nat.mul_pos (by decide) (Nat.succ_pos _))
  have hcontra : ∃ᶠ _n : ℕ in Filter.atTop, False := by
    refine (hfreq.and_eventually (hC.and (hsmall.and (hp0.and hr0)))).mono
      fun n ⟨hLn, hCn, hsm, hp0n, hr0n⟩ => ?_
    have hP : p n ≤ prfDistinguisherMargin c d n :=
      (hcd n).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have hmargin : 1 / 2 - 1 / (p n : ℝ) ≤ 1 / 2 - 1 / (prfDistinguisherMargin c d n : ℝ) := by
      have := one_div_le_one_div_of_le (Nat.cast_pos (α := ℝ).mpr hp0n)
        (Nat.cast_le (α := ℝ).mpr hP)
      linarith
    have havg : (1 : ℝ) / (2 * (r n : ℝ)) ≤
        (Game.succProbability (booleanPRFRealGame D adv n) : ℝ) := by
      rw [Game.coe_succProbability, booleanPRFRealGame]
      ennreal_to_real using PMF.le_bind_apply_on_support (D n)
        (f := fun f => evalBooleanOracle adv n f) (b := true)
        (c := ENNReal.ofReal (1 / (2 * (r n : ℝ)))) fun f hf => by
          have hge := succProbability_evalBooleanOracle_prfLearnerDistinguisher_ge L c d n (r n)
            f (hLn.mono (Set.singleton_subset_iff.mpr (hCn f hf)) hmargin le_rfl)
          rw [Game.coe_succProbability] at hge
          ennreal_to_real using hge
    have hrpos : (0 : ℝ) < r n := Nat.cast_pos.mpr hr0n
    have hsmR : (Game.succProbability (booleanPRFRealGame D adv n) : ℝ) ≤
        1 / (4 * ((r n : ℝ) + 1)) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hsm
    have : (4 : ℝ) * ((r n : ℝ) + 1) ≤ 2 * r n :=
      (one_div_le_one_div (by positivity : (0 : ℝ) < 2 * r n)
        (by positivity : (0 : ℝ) < 4 * ((r n : ℝ) + 1))).mp (havg.trans hsmR)
    linarith
  exact hcontra.exists.elim fun _ h => h

/-- **Uniform PRF weak unlearnability**: no concept family eventually containing the support of a
`BooleanPRF` is `WeaklyUniformQueryLearnable` (forward PRF-to-unlearnability direction motivated by
[GGM1986, Section 4] and [Valiant1984, Sections 1 and 3]). -/
theorem BooleanPRF.not_weaklyUniformQueryLearnable {D : ∀ n, PMF (BooleanFunction n)}
    (hD : BooleanPRF D) {C : ∀ n, ConceptClass (BitString n) Bool}
    (hC : ∀ᶠ n in Filter.atTop, ∀ f ∈ (D n).support, f ∈ C n) :
    ¬ WeaklyUniformQueryLearnable C := by
  rintro ⟨L, p, r, hp, hr, hp0, hr0, hLe⟩
  exact BooleanPRF.not_frequently_learnsAt hD hC L hp hr
    (Filter.Eventually.of_forall hp0) (Filter.Eventually.of_forall hr0) hLe.frequently

/-- No concept family eventually containing the support of a `BooleanPRF` is uniformly oracle-PPT
learnable at any constant error `ε < 1 / 2` and failure probability `δ < 1`. -/
theorem BooleanPRF.not_uniformQueryLearnable {D : ∀ n, PMF (BooleanFunction n)}
    (hD : BooleanPRF D) {C : ∀ n, ConceptClass (BitString n) Bool}
    (hC : ∀ᶠ n in Filter.atTop, ∀ f ∈ (D n).support, f ∈ C n) {ε δ : ℝ}
    (hε : ε < 1 / 2) (hδ : δ < 1) :
    ¬ UniformQueryLearnable C (fun _ => ε) (fun _ => δ) :=
  fun hL => BooleanPRF.not_weaklyUniformQueryLearnable hD hC (hL.weaklyUniformQueryLearnable hε hδ)

/-- **Keyed word-PRF unlearnability**: if `family` is a uniform `PseudorandomFunction` and `C n`
eventually contains the first-output-bit functions `KabanetsCai.restriction (family key) n n` for
all `n`-bit keys, then `C` is not `WeaklyUniformQueryLearnable`. -/
theorem PseudorandomFunction.not_weaklyUniformQueryLearnable
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family)
    {C : ∀ n, ConceptClass (BitString n) Bool}
    (hC : ∀ᶠ n in Filter.atTop, ∀ key : List Bool, key.length = n →
      KabanetsCai.restriction (family key) n n ∈ C n) :
    ¬ WeaklyUniformQueryLearnable C := by
  refine BooleanPRF.not_weaklyUniformQueryLearnable hF.booleanPRF ?_
  filter_upwards [hC] with n hCn f hf
  obtain ⟨key, hkey, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
  exact hCn key (BitString.length_of_mem_support_uniformList hkey)

/-! ### Inline non-vacuity witnesses -/

-- Non-vacuity witness: a concrete `UniformQueryLearner` reading the oracle at `0^n` and outputting
-- a 1-bit constant-function code learns the class of constant Boolean functions with zero error
-- and zero failure probability at every input length `n`.
private example :
    WeaklyUniformQueryLearnable (fun n => {f : BooleanFunction n | ∀ x y, f x = f y}) := by
  let learner : UniformQueryLearner := {
    learn := fun n =>
      (fun reply => [reply.headD false]) <$>
        (List.take 1 <$> ProbOracleComp.query ((), List.replicate n false))
    learn_ppt := by
      have hq : IsOraclePPTOn (Operation := Unit) encUnary encBits
          (fun n => List.take 1 <$> ProbOracleComp.query ((), List.replicate n false)) :=
        IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
      exact hq.map (by realize_ppt)
    eval := fun p => p.1.headD false
    eval_ppt := by
      unfold Validation.encEval
      realize_ppt }
  have hlearn : UniformQueryLearnable (fun n => {f : BooleanFunction n | ∀ x y, f x = f y})
      (fun _ => 0) (fun _ => 0) := by
    refine ⟨learner, Filter.Eventually.of_forall fun n f hf => ?_⟩
    have heval : ProbComp.eval ((learner.learn n).run (membershipOracle f)) =
        PMF.pure [f (BitString.ofList n (List.replicate n false))] := by
      simp [learner, ProbOracleComp.run_map, ProbOracleComp.run_query, membershipOracle]
    rw [heval, PMF.toOuterMeasure_pure_apply]
    have hhyp : learner.hypothesis n [f (BitString.ofList n (List.replicate n false))] = f := by
      funext x
      simpa [learner, UniformQueryLearner.hypothesis] using
        hf (BitString.ofList n (List.replicate n false)) x
    simp [hhyp]
  exact hlearn.weaklyUniformQueryLearnable (by norm_num) (by norm_num)

end Cslib.MachineLearning.UniformLearning
