/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.TwoProverGame
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# General finite `k`-player one-round nonlocal games

A **`k`-player one-round nonlocal game** (`Cslib.PCP.KPlayerGame`,
[Buhrman, Fehr, and Schaffner, Section 2.4, Definition 6][BuhrmanFehrSchaffner2014];
[Bavarian, Vidick, and Yuen, Section 3.3][BavarianVidickYuen2015]) consists of a player index type
`P`, per-player question types `Q : P → Type*` and answer types `A : P → Type*`, a joint question
distribution `questions : PMF (∀ i : P, Q i)`, and a verification predicate
`accepts : (∀ i : P, Q i) → (∀ i : P, A i) → Prop`.

This module develops the classical core for arbitrary player index types `P`:

1. **Strategies and classical value**: deterministic winning probability (`KPlayerGame.winProb`),
   general answer-kernel winning probability (`KPlayerGame.answersWinProb`,
   [BuhrmanFehrSchaffner2014, Definitions 7 and 8]), classical value (`KPlayerGame.value`), finite
   attainment (`exists_winProb_eq_value`), exact support characterization (`value_lt_one_iff`),
   and equivalence with shared randomness (`winProb_shared_le_value`,
   [Holenstein, equation (2.5)][Holenstein2009]) and local mixed strategies
   (`winProb_mixed_le_value`, [BuhrmanFehrSchaffner2014, Definition 9]).
2. **Parallel repetition**: `n`-fold conjunctive parallel repetition (`KPlayerGame.pow`), the
   lower bound `value G ^ n ≤ value (G.pow n)` (`pow_value_le_value_pow`), antitonicity
   (`value_pow_antitone`), and exponential decay whenever some question tuple has no accepting
   answer (`value_pow_le_one_sub_pow_of_unsat`, `value_pow_le_exp_of_unsat`).
3. **Structural operations and classes**: player relabeling (`relabel`), coalition bipartition into
   a `TwoProverGame` (`bipartition`, with `value_le_bipartition` and `value_pow_bipartition`), free
   games (`IsFreeGame`), complete-support games (`HasCompleteSupport`,
   [BuhrmanFehrSchaffner2014, Section 3.2, Definition 14]), and `k`-player anchoring (`anchored`,
   [BavarianVidickYuen2015, Section 3.3, Definition 9 and Proposition 10]), including the exact
   answer-kernel and classical value identities `answersWinProb_anchored` and `value_anchored`.

## Main definitions

* `Cslib.PCP.KPlayerGame`: a finite-round multiplayer nonlocal game.
* `Cslib.PCP.KPlayerGame.winProb`, `Cslib.PCP.KPlayerGame.answersWinProb`,
  `Cslib.PCP.KPlayerGame.value`: deterministic and general answer-kernel winning probabilities and
  classical value.
* `Cslib.PCP.KPlayerGame.pow`: `n`-fold conjunctive parallel repetition.
* `Cslib.PCP.KPlayerGame.relabel`, `Cslib.PCP.KPlayerGame.bipartition`: player relabeling and
  coalition bipartition to `TwoProverGame`.
* `Cslib.PCP.KPlayerGame.IsFreeGame`, `Cslib.PCP.KPlayerGame.HasCompleteSupport`: product-question
  and full-support game classes.
* `Cslib.PCP.KPlayerGame.anchored`: `k`-player anchoring transformation.

## Main results

* `Cslib.PCP.KPlayerGame.exists_winProb_eq_value`, `Cslib.PCP.KPlayerGame.value_lt_one_iff`:
  finite attainment and support characterization of classical value.
* `Cslib.PCP.KPlayerGame.winProb_shared_le_value`, `Cslib.PCP.KPlayerGame.winProb_mixed_le_value`:
  shared randomness and local mixed strategies do not increase the classical value.
* `Cslib.PCP.KPlayerGame.pow_value_le_value_pow`, `Cslib.PCP.KPlayerGame.value_pow_antitone`,
  `Cslib.PCP.KPlayerGame.value_pow_le_exp_of_unsat`: basic parallel-repetition inequalities and
  exponential decay from an unsatisfiable question.
* `Cslib.PCP.KPlayerGame.value_le_bipartition`, `Cslib.PCP.KPlayerGame.value_pow_bipartition`:
  coalition bipartition upper bound and parallel-repetition commutation.
* `Cslib.PCP.KPlayerGame.answersWinProb_anchored`, `Cslib.PCP.KPlayerGame.value_anchored`: exact
  `k`-player anchoring value identity `1 - (1 - α)^|P| * (1 - G.value)`.

## References

* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
* [H. Buhrman, S. Fehr, C. Schaffner, *On the Parallel Repetition of Multi-Player Games: The
  No-Signaling Case*][BuhrmanFehrSchaffner2014]
* [M. Bavarian, T. Vidick, H. Yuen, *Anchoring Games for Parallel Repetition* (v1, Sept.
  2015)][BavarianVidickYuen2015]
* Builds on discrete probability infrastructure in `CslibFrontier.Probability.PMF.*` authored by
  Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Samuel Schlesinger, and Renfei Zhou.
-/

public section

namespace Cslib.PCP

open scoped BigOperators ENNReal unitInterval

universe u v w

/-- A **multiplayer one-round nonlocal game** with player set `P`, question alphabets `Q`, and
answer alphabets `A` ([Buhrman, Fehr, and Schaffner, Definition 6][BuhrmanFehrSchaffner2014];
[Bavarian, Vidick, and Yuen, Section 3.3][BavarianVidickYuen2015]): the referee draws a question
tuple from `questions` and accepts the players' answer tuple according to `accepts`. -/
@[ext]
structure KPlayerGame (P : Type u) (Q : P → Type v) (A : P → Type w) where
  /-- The joint probability distribution over question tuples. -/
  questions : PMF (∀ i : P, Q i)
  /-- The verification predicate on question and answer tuples. -/
  accepts : (∀ i : P, Q i) → (∀ i : P, A i) → Prop

namespace KPlayerGame

variable {P : Type u} {Q : P → Type v} {A : P → Type w} (G : KPlayerGame P Q A)

/-! ### Deterministic winning probability, answer kernels, and classical value -/

/-- The probability that a deterministic strategy `f` wins `G`. -/
noncomputable def winProb (f : ∀ i : P, Q i → A i) : ℝ :=
  (G.questions.toOuterMeasure {q | G.accepts q fun i => f i (q i)}).toReal

/-- Unfolding equation for `KPlayerGame.winProb`. -/
@[scoped grind =]
theorem winProb_eq (f : ∀ i : P, Q i → A i) :
    G.winProb f = (G.questions.toOuterMeasure {q | G.accepts q fun i => f i (q i)}).toReal := by
  rw [winProb]

/-- The winning probability of an arbitrary answer kernel `ans : (∀ i, Q i) → PMF (∀ i, A i)`
([Buhrman, Fehr, and Schaffner, Definitions 7 and 8][BuhrmanFehrSchaffner2014]). -/
noncomputable def answersWinProb (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) : ℝ :=
  ((G.questions.bind fun q => (ans q).map (q, ·)).toOuterMeasure
    {qa : (∀ i : P, Q i) × (∀ i : P, A i) | G.accepts qa.1 qa.2}).toReal

/-- Unfolding equation for `KPlayerGame.answersWinProb`. -/
@[scoped grind =]
theorem answersWinProb_eq (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) :
    G.answersWinProb ans =
      ((G.questions.bind fun q => (ans q).map (q, ·)).toOuterMeasure
        {qa : (∀ i : P, Q i) × (∀ i : P, A i) | G.accepts qa.1 qa.2}).toReal := by
  rw [answersWinProb]

/-- The **classical value** of `G`: the supremum of winning probabilities over deterministic
strategies. -/
noncomputable def value : ℝ :=
  ⨆ f : (∀ i : P, Q i → A i), G.winProb f

/-- Unfolding equation for `KPlayerGame.value`. -/
@[scoped grind =]
theorem value_eq : G.value = ⨆ f : (∀ i : P, Q i → A i), G.winProb f := by
  rw [value]

/-- Winning probability of a deterministic strategy is nonnegative. -/
theorem winProb_nonneg (f : ∀ i : P, Q i → A i) : 0 ≤ G.winProb f :=
  ENNReal.toReal_nonneg

/-- Winning probability of a deterministic strategy is at most `1`. -/
theorem winProb_le_one (f : ∀ i : P, Q i → A i) : G.winProb f ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

/-- Winning probability of an answer kernel is nonnegative. -/
theorem answersWinProb_nonneg (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) :
    0 ≤ G.answersWinProb ans :=
  ENNReal.toReal_nonneg

/-- Winning probability of an answer kernel is at most `1`. -/
theorem answersWinProb_le_one (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) :
    G.answersWinProb ans ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

/-- A deterministic answer kernel has the same winning probability as `KPlayerGame.winProb`. -/
@[simp]
theorem answersWinProb_pure (f : ∀ i : P, Q i → A i) :
    G.answersWinProb (fun q => PMF.pure fun i => f i (q i)) = G.winProb f := by
  rw [answersWinProb, winProb]
  have h : (G.questions.bind fun q => (PMF.pure fun i => f i (q i)).map (q, ·)) =
      G.questions.map fun q => (q, fun i => f i (q i)) := by
    simp only [pmf_norm]
    rfl
  rw [h, PMF.toOuterMeasure_map_apply]
  rfl

/-- Explicit finite-sum formula for deterministic winning probability. -/
theorem winProb_eq_sum [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)]
    [∀ q a, Decidable (G.accepts q a)] (f : ∀ i : P, Q i → A i) :
    G.winProb f = ∑ q : ∀ i : P, Q i,
      if G.accepts q (fun i => f i (q i)) then (G.questions q).toReal else 0 := by
  rw [winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : G.accepts q (fun i => f i (q i)) <;> simp [h]

/-- Explicit finite-sum formula for answer-kernel winning probability. -/
theorem answersWinProb_eq_sum [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    [∀ q a, Decidable (G.accepts q a)] (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) :
    G.answersWinProb ans = ∑ q : ∀ i : P, Q i, (G.questions q).toReal *
      ∑ a : ∀ i : P, A i, if G.accepts q a then (ans q a).toReal else 0 := by
  rw [answersWinProb, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.accepts q a <;> simp [h]

/-- Every deterministic strategy wins with probability at most the classical value. -/
theorem winProb_le_value (f : ∀ i : P, Q i → A i) : G.winProb f ≤ G.value :=
  le_ciSup ⟨1, Set.forall_mem_range.mpr G.winProb_le_one⟩ f

/-- The classical value is nonnegative (including when no deterministic strategies exist). -/
theorem value_nonneg : 0 ≤ G.value := by
  rcases isEmpty_or_nonempty (∀ i : P, Q i → A i) with hE | hNe
  · simp [value, Real.sSup_empty]
  · obtain ⟨f⟩ := hNe
    exact (G.winProb_nonneg f).trans (G.winProb_le_value f)

/-- The classical value is at most `1`. -/
theorem value_le_one : G.value ≤ 1 := by
  rcases isEmpty_or_nonempty (∀ i : P, Q i → A i) with hE | hNe
  · simp [value, Real.sSup_empty]
  · exact ciSup_le G.winProb_le_one

scoped grind_pattern winProb_nonneg => G.winProb f
scoped grind_pattern winProb_le_one => G.winProb f
scoped grind_pattern answersWinProb_nonneg => G.answersWinProb ans
scoped grind_pattern answersWinProb_le_one => G.answersWinProb ans
scoped grind_pattern winProb_le_value => G.winProb f
scoped grind_pattern value_nonneg => G.value
scoped grind_pattern value_le_one => G.value

/-- Upper bound on the classical value from a uniform bound over all deterministic strategies. -/
theorem value_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ f : ∀ i : P, Q i → A i, G.winProb f ≤ c) :
    G.value ≤ c := by
  rcases isEmpty_or_nonempty (∀ i : P, Q i → A i) with hE | hNe
  · simpa [value, Real.sSup_empty] using hc
  · exact ciSup_le h

/-- A deterministic strategy wins with probability `1` iff it succeeds on every supported question
tuple. -/
theorem winProb_eq_one_iff (f : ∀ i : P, Q i → A i) :
    G.winProb f = 1 ↔ ∀ q ∈ G.questions.support, G.accepts q fun i => f i (q i) := by
  rw [winProb, ENNReal.toReal_eq_one_iff, PMF.toOuterMeasure_apply_eq_one_iff]
  rfl

/-- Failing on a question tuple `q` lowers a strategy's winning probability by at least
`(G.questions q).toReal`. -/
theorem winProb_le_one_sub_of_not_accepts (f : ∀ i : P, Q i → A i) {q : ∀ i : P, Q i}
    (hfail : ¬ G.accepts q fun i => f i (q i)) :
    G.winProb f ≤ 1 - (G.questions q).toReal := by
  have hq : (G.questions q).toReal ≤
      (G.questions.toOuterMeasure {r | G.accepts r fun i => f i (r i)}ᶜ).toReal := by
    rw [← PMF.toOuterMeasure_apply_singleton G.questions q]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_mono G.questions
      (Set.singleton_subset_iff.mpr hfail)
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_compl] at hq
  rw [winProb]
  linarith

/-- Whenever the question support is finite and answer alphabets are nonempty, some deterministic
strategy attains the classical value. -/
theorem exists_winProb_eq_value_of_finite_support [∀ i, Nonempty (A i)]
    (hfin : G.questions.support.Finite) :
    ∃ f : ∀ i : P, Q i → A i, G.winProb f = G.value := by
  classical
  let S : Finset (∀ i : P, Q i) := hfin.toFinset
  have hmem (f : ∀ i : P, Q i → A i) :
      G.winProb f ∈ (fun T : Finset (∀ i : P, Q i) =>
          (G.questions.toOuterMeasure (T : Set (∀ i : P, Q i))).toReal) ''
        (S.powerset : Set (Finset (∀ i : P, Q i))) := by
    refine ⟨S.filter fun q => G.accepts q fun i => f i (q i),
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ S)), ?_⟩
    dsimp only
    rw [winProb]
    congr 1
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun q => ?_
    by_cases hacc : G.accepts q fun i => f i (q i) <;>
      simp [Set.indicator, S, hacc, eq_comm]
  have hne : Nonempty (∀ i : P, Q i → A i) :=
    ⟨fun i _ => Classical.choice (‹∀ i, Nonempty (A i)› i)⟩
  exact (Set.range_nonempty G.winProb).csSup_mem
    (((S.powerset.finite_toSet).image _).subset (Set.range_subset_iff.mpr hmem))

/-- On finite question and nonempty answer alphabets, some deterministic strategy attains the
classical value. -/
theorem exists_winProb_eq_value [Finite P] [∀ i, Finite (Q i)] [∀ i, Nonempty (A i)] :
    ∃ f : ∀ i : P, Q i → A i, G.winProb f = G.value :=
  G.exists_winProb_eq_value_of_finite_support (Set.toFinite _)

/-- A finite-question game has classical value `1` iff some deterministic strategy succeeds on the
entire question support. -/
theorem value_eq_one_iff [Finite P] [∀ i, Finite (Q i)] :
    G.value = 1 ↔ ∃ f : ∀ i : P, Q i → A i,
      ∀ q ∈ G.questions.support, G.accepts q fun i => f i (q i) := by
  by_cases hA : ∀ i, Nonempty (A i)
  · constructor
    · intro h1
      obtain ⟨f, hf⟩ := G.exists_winProb_eq_value
      exact ⟨f, (G.winProb_eq_one_iff f).mp (hf.trans h1)⟩
    · rintro ⟨f, hf⟩
      exact le_antisymm G.value_le_one (((G.winProb_eq_one_iff f).mpr hf) ▸ G.winProb_le_value f)
  · push Not at hA
    obtain ⟨i₀, hi₀⟩ := hA
    obtain ⟨q₀, _⟩ := G.questions.support_nonempty
    have hE : IsEmpty (∀ i : P, Q i → A i) := ⟨fun f => hi₀.false (f i₀ (q₀ i₀))⟩
    simp [value, Real.sSup_empty]

/-- A finite-question game has classical value strictly less than `1` iff every deterministic
strategy fails on at least one supported question tuple. -/
theorem value_lt_one_iff [Finite P] [∀ i, Finite (Q i)] :
    G.value < 1 ↔ ∀ f : ∀ i : P, Q i → A i,
      ∃ q ∈ G.questions.support, ¬ G.accepts q fun i => f i (q i) := by
  rw [lt_iff_le_and_ne, and_iff_right G.value_le_one, ne_eq, G.value_eq_one_iff]
  push Not
  rfl

/-! ### Shared randomness and local mixed strategies -/

/-- **Shared randomness does not help** ([Holenstein, equation (2.5)][Holenstein2009]): any family
of strategies reading a common random string `r ~ ρ` wins with probability at most `G.value`. -/
theorem winProb_shared_le_value {R : Type*} (ρ : PMF R) (f : ∀ i : P, Q i → R → A i) :
    ((ρ.bind fun r => G.questions.map fun q => (q, fun i => f i (q i) r)).toOuterMeasure
      {qa : (∀ i : P, Q i) × (∀ i : P, A i) | G.accepts qa.1 qa.2}).toReal ≤ G.value := by
  refine ENNReal.toReal_le_of_le_ofReal G.value_nonneg ?_
  rw [PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le ρ fun r => ?_
  rw [PMF.toOuterMeasure_map_apply,
    ← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (G.winProb_le_value fun i x => f i x r)

/-- **Local mixed strategies do not help**
([Buhrman, Fehr, and Schaffner, Definition 9][BuhrmanFehrSchaffner2014]): any classical strategy
combining shared randomness `ρ` with independent local randomized response kernels `strat i` wins
with probability at most `G.value`. -/
theorem winProb_mixed_le_value [Fintype P] [∀ i, Finite (A i)]
    {R : Type*} (ρ : PMF R) (strat : ∀ i : P, Q i → R → PMF (A i)) :
    G.answersWinProb (fun q => ρ.bind fun r => Probability.PMF.pi fun i => strat i (q i) r) ≤
      G.value := by
  classical
  let E : Set ((∀ i : P, Q i) × (∀ i : P, A i)) := {qa | G.accepts qa.1 qa.2}
  have hcomm :
      (G.questions.bind fun q => (ρ.bind fun r => Probability.PMF.pi fun i => strat i (q i) r).map
        (q, ·)) =
      ρ.bind fun r => G.questions.bind fun q =>
        (Probability.PMF.pi fun i => strat i (q i) r).map (q, ·) := by
    simp only [PMF.map_bind]
    exact PMF.bind_comm _ _ _
  rw [answersWinProb, hcomm]
  refine ENNReal.toReal_le_of_le_ofReal G.value_nonneg ?_
  rw [PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le ρ fun r => ?_
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  obtain ⟨q₀, _⟩ := G.questions.support_nonempty
  let a₀ (i : P) : A i := (strat i (q₀ i) r).support_nonempty.choose
  let T (i : P) : Finset (Q i) := S.image (· i)
  let τ : PMF (∀ i : P, {x : Q i // x ∈ T i} → A i) :=
    Probability.PMF.pi fun i => Probability.PMF.pi fun x : {x : Q i // x ∈ T i} => strat i x.val r
  let extS (g : ∀ i : P, {x : Q i // x ∈ T i} → A i) (i : P) (x : Q i) : A i :=
    if hx : x ∈ T i then g i ⟨x, hx⟩ else a₀ i
  have hpi {q : ∀ i : P, Q i} (hq : q ∈ S) :
      Probability.PMF.pi (fun i => strat i (q i) r) = τ.map fun g i => extS g i (q i) := by
    have hqT (i : P) : q i ∈ T i := Finset.mem_image_of_mem _ hq
    rw [show (fun g i => extS g i (q i)) = fun g i => g i ⟨q i, hqT i⟩ from
        funext fun g => funext fun i => by simp [extS, hqT i],
      ← Probability.PMF.pi_map (f := fun i (h : {x : Q i // x ∈ T i} → A i) => h ⟨q i, hqT i⟩)]
    exact congrArg Probability.PMF.pi (funext fun i =>
      (Probability.PMF.pi_map_eval (fun x : {x : Q i // x ∈ T i} => strat i x.val r)
        ⟨q i, hqT i⟩).symm)
  calc ∑ q ∈ S, G.questions q *
          ((Probability.PMF.pi fun i => strat i (q i) r).map (q, ·)).toOuterMeasure E
      = ∑ q ∈ S, G.questions q * (τ.map fun g => (q, fun i => extS g i (q i))).toOuterMeasure E :=
        Finset.sum_congr rfl fun q hq => by
          rw [hpi hq, PMF.map_comp]
          rfl
    _ ≤ ∑' q, G.questions q * (τ.map fun g => (q, fun i => extS g i (q i))).toOuterMeasure E :=
        sum_le_tsum S
    _ = (τ.bind fun g => G.questions.map fun q =>
          (q, fun i => extS g i (q i))).toOuterMeasure E := by
        rw [← PMF.toOuterMeasure_bind_apply]
        congr 2
        simp only [PMF.map, Function.comp_def]
        exact PMF.bind_comm _ _ _
    _ ≤ ENNReal.ofReal G.value :=
        (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          G.value_nonneg).mpr (G.winProb_shared_le_value τ fun i x g => extS g i x)

/-! ### Parallel repetition -/

/-- The **`n`-fold conjunctive parallel repetition** `G^n`
([Bavarian, Vidick, and Yuen, Section 3.3][BavarianVidickYuen2015];
[Buhrman, Fehr, and Schaffner, Section 3.1][BuhrmanFehrSchaffner2014]): `n` independent question
tuples are sampled, player `i` receives all `n` of their questions, and the verifier accepts iff
every coordinate is accepted. -/
noncomputable def pow [Finite P] [∀ i, Finite (Q i)] (n : ℕ) :
    KPlayerGame P (fun i => Fin n → Q i) (fun i => Fin n → A i) where
  questions := (Probability.PMF.pi fun _ : Fin n => G.questions).map fun q i r => q r i
  accepts x a := ∀ r : Fin n, G.accepts (fun i => x i r) (fun i => a i r)

/-- Question law of the `n`-fold parallel repetition `G.pow n`. -/
@[scoped grind =]
theorem pow_questions [Finite P] [∀ i, Finite (Q i)] (n : ℕ) :
    (G.pow n).questions =
      (Probability.PMF.pi fun _ : Fin n => G.questions).map fun q i r => q r i := by
  rw [pow]

/-- The `1`-fold parallel repetition question distribution is `G.questions` wrapped in `Fin 1`. -/
@[simp, scoped grind =]
theorem pow_one_questions [Finite P] [∀ i, Finite (Q i)] :
    (G.pow 1).questions = G.questions.map fun q i _ => q i := by
  have hpi : Probability.PMF.pi (fun _ : Fin 1 => G.questions) =
      G.questions.map fun q _ => q := by
    ext q
    rw [Probability.PMF.pi_apply, Fin.prod_univ_one, PMF.map_apply,
      tsum_eq_single (q 0) fun r hr => ite_eq_right fun h => hr (congrFun h 0).symm]
    exact (ite_eq_left (funext fun r => by rw [Fin.eq_zero r])).symm
  rw [pow_questions, hpi, PMF.map_comp]
  rfl

/-- Acceptance predicate of the `n`-fold parallel repetition `G.pow n`. -/
@[simp]
theorem pow_accepts [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (x : ∀ i : P, Fin n → Q i) (a : ∀ i : P, Fin n → A i) :
    (G.pow n).accepts x a ↔ ∀ r : Fin n, G.accepts (fun i => x i r) (fun i => a i r) := by
  rw [pow]

/-- Support characterization for the `n`-fold parallel repetition `G.pow n`. -/
theorem mem_support_pow_iff [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (x : ∀ i : P, Fin n → Q i) :
    x ∈ (G.pow n).questions.support ↔ ∀ r : Fin n, (fun i => x i r) ∈ G.questions.support := by
  rw [pow_questions, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩ r
    exact (Probability.PMF.mem_support_pi_iff _ _).mp hq r
  · intro hx
    exact ⟨fun r i => x i r, (Probability.PMF.mem_support_pi_iff _ _).mpr hx, rfl⟩

/-- Answering each coordinate independently with `f` wins `G.pow n` with probability
`G.winProb f ^ n`. -/
theorem winProb_pow [Finite P] [∀ i, Finite (Q i)] (n : ℕ) (f : ∀ i : P, Q i → A i) :
    (G.pow n).winProb (fun i x r => f i (x r)) = G.winProb f ^ n := by
  rw [winProb, winProb, pow_questions, PMF.toOuterMeasure_map_apply]
  have h := Cslib.Probability.PMF.toOuterMeasure_pi_forall (fun _ : Fin n => G.questions)
    fun _ => {q | G.accepts q fun i => f i (q i)}
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← ENNReal.toReal_pow, ← h]
  rfl

/-- The `0`-fold parallel repetition is vacuously won with probability `1`. -/
@[simp, scoped grind =]
theorem value_pow_zero [Finite P] [∀ i, Finite (Q i)] : (G.pow 0).value = 1 := by
  refine le_antisymm (G.pow 0).value_le_one ?_
  let f : ∀ i : P, (Fin 0 → Q i) → (Fin 0 → A i) := fun _ _ => Fin.elim0
  have h1 : (G.pow 0).winProb f = 1 :=
    ((G.pow 0).winProb_eq_one_iff f).mpr fun _ _ => (G.pow_accepts 0 _ _).mpr fun r => Fin.elim0 r
  exact h1 ▸ (G.pow 0).winProb_le_value f

/-- The `1`-fold parallel repetition has the exact classical value of `G`. -/
@[simp, scoped grind =]
theorem value_pow_one [Finite P] [∀ i, Finite (Q i)] : (G.pow 1).value = G.value := by
  refine le_antisymm ((G.pow 1).value_le G.value_nonneg fun f => ?_)
    (G.value_le (G.pow 1).value_nonneg fun f => by
      simpa only [G.winProb_pow 1 f, pow_one] using
        (G.pow 1).winProb_le_value fun i x r => f i (x r))
  have hwin : (G.pow 1).winProb f = G.winProb fun i x => f i (fun _ => x) 0 := by
    rw [winProb, G.pow_one_questions, PMF.toOuterMeasure_map_apply, winProb]
    congr 2
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, pow_accepts, Fin.forall_fin_one]
  exact hwin ▸ G.winProb_le_value _

/-- Independent coordinate play shows `G.value ^ n ≤ (G.pow n).value`. -/
theorem pow_value_le_value_pow [Finite P] [∀ i, Finite (Q i)] (n : ℕ) :
    G.value ^ n ≤ (G.pow n).value := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rcases G.value_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow hn.ne']
      exact (G.pow n).value_nonneg
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (continuousAt_pow G.value n) ε hε
      have hne : Nonempty (∀ i : P, Q i → A i) := by
        by_contra hE
        have : IsEmpty (∀ i : P, Q i → A i) := not_nonempty_iff.mp hE
        simp [value, Real.sSup_empty] at hpos
      obtain ⟨f, hf⟩ := exists_lt_of_lt_ciSup
        (max_lt hpos (by linarith : G.value - δ / 2 < G.value))
      have hdist : dist (G.winProb f) G.value < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (G.winProb_le_value f))]
        linarith [le_max_right (0 : ℝ) (G.value - δ / 2)]
      have hpow_dist : |G.winProb f ^ n - G.value ^ n| < ε := by simpa [Real.dist_eq] using hδ hdist
      linarith [(abs_lt.mp hpow_dist).1, G.winProb_pow n f ▸ (G.pow n).winProb_le_value _]

/-- Parallel repetition value is antitone in the number of repetitions: adding more independent
coordinates cannot increase the winning probability. -/
theorem value_pow_antitone [Finite P] [∀ i, Finite (Q i)] :
    Antitone fun n => (G.pow n).value := by
  intro m n hmn
  refine (G.pow n).value_le (G.pow m).value_nonneg fun f => ?_
  let ρ := Probability.PMF.pi fun _ : {r : Fin n // m ≤ r.val} => G.questions
  let eL : {r : Fin n // ¬ m ≤ r.val} ≃ Fin m :=
    { toFun := fun r => ⟨r.val.val, Nat.lt_of_not_ge r.property⟩
      invFun := fun r => ⟨Fin.castLE hmn r, Nat.not_le.mpr r.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let comb (qR : {r : Fin n // m ≤ r.val} → ∀ i : P, Q i) (qL : Fin m → ∀ i : P, Q i) :
      Fin n → ∀ i : P, Q i :=
    (Equiv.piEquivPiSubtypeProd (fun r : Fin n => m ≤ r.val) _).symm (qR, fun r => qL (eL r))
  let fShared : ∀ i : P, (Fin m → Q i) → ({r : Fin n // m ≤ r.val} → ∀ j : P, Q j) →
      Fin m → A i := fun i xL qR r =>
    f i (fun s => if h : m ≤ s.val then qR ⟨s, h⟩ i else xL (eL ⟨s, h⟩)) (Fin.castLE hmn r)
  have hsplit : Probability.PMF.pi (fun _ : Fin n => G.questions) =
      ρ.bind fun qR => (Probability.PMF.pi fun _ : Fin m => G.questions).map (comb qR) := by
    rw [Probability.PMF.pi_eq_bind_map_piEquivPiSubtypeProd_symm (fun r : Fin n => m ≤ r.val),
      ← Probability.PMF.pi_map_comp_equiv G.questions eL]
    simp only [PMF.map_comp]
    rfl
  have hmap :
      (ρ.bind fun qR => (G.pow m).questions.map fun xL => (xL, fun i => fShared i (xL i) qR)) =
      (ρ.bind fun qR => (Probability.PMF.pi fun _ : Fin m => G.questions).map (comb qR)).map
        fun q => (fun i r => q (Fin.castLE hmn r) i,
          fun i r => f i (fun s => q s i) (Fin.castLE hmn r)) := by
    simp only [pow_questions, pmf_norm]
    refine congrArg (PMF.bind ρ) (funext fun qR =>
      congrArg (PMF.bind (Probability.PMF.pi fun _ : Fin m => G.questions))
        (funext fun qL => congrArg PMF.pure (Prod.ext
          (funext fun i => funext fun r => by
            simp [comb, Equiv.piEquivPiSubtypeProd_symm_apply, Nat.not_le.mpr r.isLt, eL])
          (funext fun i => funext fun r => congrArg (fun x => f i x (Fin.castLE hmn r))
            (funext fun s => by
              simp only [comb, Equiv.piEquivPiSubtypeProd_symm_apply]
              split_ifs <;> rfl)))))
  refine le_trans ?_ ((G.pow m).winProb_shared_le_value ρ fShared)
  rw [winProb, pow_questions, hsplit, PMF.toOuterMeasure_map_apply, hmap,
    PMF.toOuterMeasure_map_apply]
  exact Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun q hq =>
    (G.pow_accepts m _ _).mpr fun r => ((G.pow_accepts n _ _).mp hq) (Fin.castLE hmn r)

/-- Any positive number of parallel repetitions has value at most `G.value`. -/
theorem value_pow_le_of_pos [Finite P] [∀ i, Finite (Q i)] {n : ℕ} (hn : 0 < n) :
    (G.pow n).value ≤ G.value :=
  G.value_pow_one ▸ G.value_pow_antitone hn

/-! ### Exponential decay from an unsatisfiable question tuple -/

/-- If a question tuple `q₀` admits no accepting answer tuple at all, then winning `G.pow n`
requires avoiding `q₀` in every coordinate, giving `(G.pow n).value ≤ (1 - μ(q₀)) ^ n`. -/
theorem value_pow_le_one_sub_pow_of_unsat [Finite P] [∀ i, Finite (Q i)] {q₀ : ∀ i : P, Q i}
    (hunsat : ∀ a : ∀ i : P, A i, ¬ G.accepts q₀ a) (n : ℕ) :
    (G.pow n).value ≤ (1 - (G.questions q₀).toReal) ^ n := by
  refine (G.pow n).value_le
    (pow_nonneg (sub_nonneg.mpr (Cslib.Probability.PMF.toReal_apply_le_one _ _)) n) fun f => ?_
  rw [winProb, pow_questions, PMF.toOuterMeasure_map_apply]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _
    (t := {q : Fin n → ∀ i : P, Q i | ∀ r : Fin n, q r ∈ ({q₀}ᶜ : Set (∀ i : P, Q i))})
    fun q hq r hEq => hunsat (fun i => f i (fun s => q s i) r)
      (hEq ▸ ((G.pow_accepts n _ _).mp hq r))).trans_eq ?_
  rw [Cslib.Probability.PMF.toOuterMeasure_pi_forall, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, Cslib.Probability.PMF.toOuterMeasure_toReal_compl,
    PMF.toOuterMeasure_apply_singleton]

/-- Exponential-form decay from an unsatisfiable question tuple `q₀`:
`(G.pow n).value ≤ exp (-μ(q₀) * n)`. -/
theorem value_pow_le_exp_of_unsat [Finite P] [∀ i, Finite (Q i)] {q₀ : ∀ i : P, Q i}
    (hunsat : ∀ a : ∀ i : P, A i, ¬ G.accepts q₀ a) (n : ℕ) :
    (G.pow n).value ≤ Real.exp (-(G.questions q₀).toReal * n) :=
  (G.value_pow_le_one_sub_pow_of_unsat hunsat n).trans <|
    (pow_le_pow_left₀ (b := Real.exp (-(G.questions q₀).toReal))
      (sub_nonneg.mpr (Cslib.Probability.PMF.toReal_apply_le_one _ _))
      (by linarith [Real.add_one_le_exp (-(G.questions q₀).toReal)]) n).trans_eq
      (by rw [← Real.exp_natCast_mul, mul_comm])

/-! ### Player relabeling -/

/-- Relabel the player index set of `G` along an equivalence `e : P' ≃ P`. -/
noncomputable def relabel {P' : Type*} (e : P' ≃ P) :
    KPlayerGame P' (fun i => Q (e i)) (fun i => A (e i)) where
  questions := G.questions.map fun q i => q (e i)
  accepts q a := G.accepts (Equiv.piCongrLeft Q e q) (Equiv.piCongrLeft A e a)

/-- Question law after player relabeling. -/
@[simp, scoped grind =]
theorem relabel_questions {P' : Type*} (e : P' ≃ P) :
    (G.relabel e).questions = G.questions.map fun q i => q (e i) := by
  rw [relabel]

/-- Acceptance predicate after player relabeling. -/
@[simp, scoped grind =]
theorem relabel_accepts {P' : Type*} (e : P' ≃ P)
    (q : ∀ i : P', Q (e i)) (a : ∀ i : P', A (e i)) :
    (G.relabel e).accepts q a ↔
      G.accepts (Equiv.piCongrLeft Q e q) (Equiv.piCongrLeft A e a) := by
  rw [relabel]

/-- Player relabeling preserves deterministic winning probabilities. -/
theorem winProb_relabel {P' : Type*} (e : P' ≃ P) (f : ∀ i : P, Q i → A i) :
    (G.relabel e).winProb (fun i => f (e i)) = G.winProb f := by
  rw [winProb, relabel_questions, PMF.toOuterMeasure_map_apply, winProb]
  congr 2
  ext q
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, relabel_accepts]
  have hq : Equiv.piCongrLeft Q e (fun i => q (e i)) = q :=
    (Equiv.piCongrLeft Q e).apply_symm_apply q
  have ha : Equiv.piCongrLeft A e (fun i => f (e i) (q (e i))) = fun j => f j (q j) :=
    (Equiv.piCongrLeft A e).apply_symm_apply (fun j => f j (q j))
  rw [hq, ha]

/-- Player relabeling preserves the classical value. -/
@[simp, scoped grind =]
theorem value_relabel {P' : Type*} (e : P' ≃ P) : (G.relabel e).value = G.value := by
  let stratEquiv := Equiv.piCongrLeft (fun j => Q j → A j) e
  have hwin (f : ∀ i : P', Q (e i) → A (e i)) :
      (G.relabel e).winProb f = G.winProb (stratEquiv f) := by
    conv_lhs => rw [show f = fun i => stratEquiv f (e i) from (stratEquiv.symm_apply_apply f).symm]
    exact G.winProb_relabel e (stratEquiv f)
  simp only [value, hwin]
  exact stratEquiv.iSup_congr fun _ => rfl

/-- Player relabeling commutes with parallel repetition. -/
theorem relabel_pow [Finite P] [∀ i, Finite (Q i)] {P' : Type*} [Finite P'] (e : P' ≃ P)
    (n : ℕ) :
    (G.relabel e).pow n = (G.pow n).relabel e := by
  ext x a
  · simp only [pow_questions, relabel_questions, Probability.PMF.pi_map, PMF.map_comp]
    rfl
  · simp only [pow_accepts, relabel_accepts]
    refine forall_congr' fun r => ?_
    have hxq : (fun j : P => Equiv.piCongrLeft (fun j => Fin n → Q j) e x j r) =
        Equiv.piCongrLeft Q e (fun i => x i r) := funext fun j => by
      obtain ⟨i, rfl⟩ := e.surjective j
      simp [Equiv.piCongrLeft_apply_apply]
    have hxa : (fun j : P => Equiv.piCongrLeft (fun j => Fin n → A j) e a j r) =
        Equiv.piCongrLeft A e (fun i => a i r) := funext fun j => by
      obtain ⟨i, rfl⟩ := e.surjective j
      simp [Equiv.piCongrLeft_apply_apply]
    rw [hxq, hxa]

/-- Player relabeling commutes with parallel repetition value. -/
@[simp, scoped grind =]
theorem value_pow_relabel [Finite P] [∀ i, Finite (Q i)] {P' : Type*} [Finite P'] (e : P' ≃ P)
    (n : ℕ) :
    ((G.relabel e).pow n).value = (G.pow n).value := by
  rw [G.relabel_pow e n, value_relabel]

/-! ### Coalition bipartition to `TwoProverGame` -/

/-- Merge a coalition `S ⊆ P` and its complement `Sᶜ` into a two-prover game: Alice controls all
players in `S` and Bob controls all players outside `S`. -/
noncomputable def bipartition (S : Set P) :
    TwoProverGame (∀ i : {i // i ∈ S}, Q i.val) (∀ i : {i // i ∉ S}, Q i.val)
      (∀ i : {i // i ∈ S}, A i.val) (∀ i : {i // i ∉ S}, A i.val) where
  questions := G.questions.map fun q => (fun i => q i.val, fun i => q i.val)
  accepts x y a b :=
    open scoped Classical in
    G.accepts ((Equiv.piEquivPiSubtypeProd (· ∈ S) Q).symm (x, y))
      ((Equiv.piEquivPiSubtypeProd (· ∈ S) A).symm (a, b))

/-- Question law of the coalition bipartition `G.bipartition S`. -/
@[simp, scoped grind =]
theorem bipartition_questions (S : Set P) :
    (G.bipartition S).questions =
      G.questions.map fun q => (fun i => q i.val, fun i => q i.val) := by
  rw [bipartition]

/-- Acceptance predicate of the coalition bipartition `G.bipartition S`. -/
@[simp, scoped grind =]
theorem bipartition_accepts (S : Set P)
    (x : ∀ i : {i // i ∈ S}, Q i.val) (y : ∀ i : {i // i ∉ S}, Q i.val)
    (a : ∀ i : {i // i ∈ S}, A i.val) (b : ∀ i : {i // i ∉ S}, A i.val) :
    (G.bipartition S).accepts x y a b ↔
      open scoped Classical in
      G.accepts ((Equiv.piEquivPiSubtypeProd (· ∈ S) Q).symm (x, y))
        ((Equiv.piEquivPiSubtypeProd (· ∈ S) A).symm (a, b)) := by
  rw [bipartition]

/-- Allowing players within each coalition `S` and `Sᶜ` to coordinate cannot decrease the classical
value: `G.value ≤ (G.bipartition S).value`. -/
theorem value_le_bipartition (S : Set P) : G.value ≤ (G.bipartition S).value := by
  classical
  have hle_val (ha : (∀ i : {i // i ∈ S}, Q i.val) → ∀ i : {i // i ∈ S}, A i.val)
      (hb : (∀ i : {i // i ∉ S}, Q i.val) → ∀ i : {i // i ∉ S}, A i.val) :
      (G.bipartition S).winProb ha hb ≤ (G.bipartition S).value := by
    have : Nonempty ((∀ i : {i // i ∉ S}, Q i.val) → ∀ i : {i // i ∉ S}, A i.val) := ⟨hb⟩
    have hsup (ha') : (⨆ hb', (G.bipartition S).winProb ha' hb') ≤ 1 :=
      ciSup_le fun hb' => (G.bipartition S).winProb_le_one ha' hb'
    exact (le_ciSup ⟨1, Set.forall_mem_range.mpr fun hb' =>
        (G.bipartition S).winProb_le_one ha hb'⟩ hb).trans
      (le_ciSup ⟨1, Set.forall_mem_range.mpr hsup⟩ ha)
  have hb_nn : 0 ≤ (G.bipartition S).value := by
    rcases isEmpty_or_nonempty
      ((∀ i : {i // i ∈ S}, Q i.val) → ∀ i : {i // i ∈ S}, A i.val) with hE | ⟨⟨ha⟩⟩
    · simp [TwoProverGame.value, Real.sSup_empty]
    · rcases isEmpty_or_nonempty
        ((∀ i : {i // i ∉ S}, Q i.val) → ∀ i : {i // i ∉ S}, A i.val) with hE' | ⟨⟨hb⟩⟩
      · simp [TwoProverGame.value, Real.sSup_empty]
      · exact ((G.bipartition S).winProb_nonneg ha hb).trans (hle_val ha hb)
  refine G.value_le hb_nn fun f => ?_
  let ha : (∀ i : {i // i ∈ S}, Q i.val) → ∀ i : {i // i ∈ S}, A i.val := fun x i => f i.val (x i)
  let hb : (∀ i : {i // i ∉ S}, Q i.val) → ∀ i : {i // i ∉ S}, A i.val := fun y i => f i.val (y i)
  have hwin : G.winProb f = (G.bipartition S).winProb ha hb := by
    rw [winProb, TwoProverGame.winProb, bipartition_questions, PMF.toOuterMeasure_map_apply]
    congr 2
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, bipartition_accepts]
    have hq : (Equiv.piEquivPiSubtypeProd (· ∈ S) Q).symm (fun i => q i.val, fun i => q i.val) =
        q := (Equiv.piEquivPiSubtypeProd (· ∈ S) Q).symm_apply_apply q
    have ha' : (Equiv.piEquivPiSubtypeProd (· ∈ S) A).symm
        (ha fun i => q i.val, hb fun i => q i.val) = fun i => f i (q i) :=
      (Equiv.piEquivPiSubtypeProd (· ∈ S) A).symm_apply_apply (fun i => f i (q i))
    rw [hq, ha']
  exact hwin ▸ hle_val ha hb

/-- Coalition bipartition commutes with `n`-fold parallel repetition at the level of classical
value. -/
theorem value_pow_bipartition [Finite P] [∀ i, Finite (Q i)] (S : Set P) (n : ℕ) :
    ((G.bipartition S).pow n).value = ((G.pow n).bipartition S).value := by
  classical
  let eA := Equiv.arrowCongr (Equiv.piComm fun (_ : Fin n) (i : {i // i ∈ S}) => Q i.val)
    (Equiv.piComm fun (_ : Fin n) (i : {i // i ∈ S}) => A i.val)
  let eB := Equiv.arrowCongr (Equiv.piComm fun (_ : Fin n) (i : {i // i ∉ S}) => Q i.val)
    (Equiv.piComm fun (_ : Fin n) (i : {i // i ∉ S}) => A i.val)
  have hwin (ha) (hb) :
      ((G.bipartition S).pow n).winProb ha hb =
        ((G.pow n).bipartition S).winProb (eA ha) (eB hb) := by
    rw [TwoProverGame.winProb, TwoProverGame.winProb, TwoProverGame.pow, bipartition_questions,
      bipartition_questions, pow_questions, Probability.PMF.pi_map, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    congr 2
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, bipartition_accepts, pow_accepts]
    refine forall_congr' fun r => ?_
    have hqL : (Equiv.piEquivPiSubtypeProd (· ∈ S) Q).symm
        (fun i => q r i.val, fun i => q r i.val) = q r :=
      (Equiv.piEquivPiSubtypeProd (· ∈ S) Q).symm_apply_apply (q r)
    have hqR : (fun i : P => (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun j => Fin n → Q j)).symm
        (fun i r => q r i.val, fun i r => q r i.val) i r) = q r :=
      funext fun i => congrFun (congrFun ((Equiv.piEquivPiSubtypeProd (· ∈ S)
        (fun j => Fin n → Q j)).symm_apply_apply (fun j s => q s j)) i) r
    have haR : (fun i : P => (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun j => Fin n → A j)).symm
        (eA ha fun i s => q s i.val, eB hb fun i s => q s i.val) i r) =
        (Equiv.piEquivPiSubtypeProd (· ∈ S) A).symm
          (ha (fun s i => q s i.val) r, hb (fun s i => q s i.val) r) := funext fun i => by
      by_cases hi : i ∈ S <;>
        (simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hi, ↓reduceDIte, eA, eB,
          Equiv.arrowCongr_apply]
         rfl)
    rw [hqL, hqR, haR]
  simp only [TwoProverGame.value, hwin]
  simp_rw [eB.iSup_congr fun _ => rfl]
  exact eA.iSup_congr fun _ => rfl

/-! ### Free games and complete-support games -/

/-- A game `G` is **free** if its question distribution is the independent product of its
single-player marginals. -/
def IsFreeGame [Fintype P] [∀ i, Finite (Q i)] : Prop :=
  G.questions = Probability.PMF.pi fun i => G.questions.map fun q => q i

/-- Defining equivalence for `KPlayerGame.IsFreeGame`. -/
theorem isFreeGame_iff [Fintype P] [∀ i, Finite (Q i)] :
    G.IsFreeGame ↔ G.questions = Probability.PMF.pi fun i => G.questions.map fun q => q i := by
  rw [IsFreeGame]

/-- A game is free iff its question distribution is an independent product `PMF.pi μ` for some
family of single-player question laws `μ`. -/
theorem isFreeGame_iff_exists_pi [Fintype P] [∀ i, Finite (Q i)] :
    G.IsFreeGame ↔ ∃ μ : ∀ i : P, PMF (Q i), G.questions = Probability.PMF.pi μ := by
  constructor
  · intro h
    exact ⟨fun i => G.questions.map fun q => q i, G.isFreeGame_iff.mp h⟩
  · rintro ⟨μ, hμ⟩
    rw [isFreeGame_iff, hμ]
    exact congrArg Probability.PMF.pi (funext fun i => (Probability.PMF.pi_map_eval μ i).symm)

/-- Pointwise factorization of question probabilities in a free game. -/
theorem IsFreeGame.questions_apply [Fintype P] [∀ i, Finite (Q i)] {G : KPlayerGame P Q A}
    (hfree : G.IsFreeGame) (q : ∀ i : P, Q i) :
    G.questions q = ∏ i : P, (G.questions.map fun x => x i) (q i) := by
  conv_lhs => rw [G.isFreeGame_iff.mp hfree]
  rw [Probability.PMF.pi_apply]

/-- Parallel repetition preserves freeness. -/
theorem IsFreeGame.pow [Fintype P] [∀ i, Finite (Q i)] {G : KPlayerGame P Q A}
    (hfree : G.IsFreeGame) (n : ℕ) :
    (G.pow n).IsFreeGame := by
  obtain ⟨μ, hμ⟩ := G.isFreeGame_iff_exists_pi.mp hfree
  rw [isFreeGame_iff_exists_pi]
  refine ⟨fun i => Probability.PMF.pi fun _ : Fin n => μ i, ?_⟩
  ext x
  rw [pow_questions, hμ, PMF.map_apply, Probability.PMF.pi_apply]
  rw [tsum_eq_single (fun r i => x i r) fun q hq =>
    ite_eq_right fun h => hq (funext fun r => funext fun i => congrFun (congrFun h i) r).symm]
  simp only [↓reduceIte, Probability.PMF.pi_apply]
  exact Finset.prod_comm

/-- Player relabeling preserves freeness. -/
theorem IsFreeGame.relabel [Fintype P] [∀ i, Finite (Q i)] {P' : Type*} [Fintype P']
    {G : KPlayerGame P Q A} (hfree : G.IsFreeGame) (e : P' ≃ P) :
    (G.relabel e).IsFreeGame := by
  obtain ⟨μ, hμ⟩ := G.isFreeGame_iff_exists_pi.mp hfree
  exact (isFreeGame_iff_exists_pi _).mpr ⟨fun i => μ (e i), by
    rw [relabel_questions, hμ]
    exact Probability.PMF.pi_map_piCongrLeft_symm μ e⟩

/-- A game `G` has **complete support** if every question tuple has positive probability
([Buhrman, Fehr, and Schaffner, Section 3.2, Definition 14][BuhrmanFehrSchaffner2014]). -/
def HasCompleteSupport : Prop :=
  ∀ q : ∀ i : P, Q i, q ∈ G.questions.support

/-- Defining equivalence for `KPlayerGame.HasCompleteSupport`. -/
theorem hasCompleteSupport_iff :
    G.HasCompleteSupport ↔ ∀ q : ∀ i : P, Q i, q ∈ G.questions.support := by
  rw [HasCompleteSupport]

/-- Complete support is equivalent to `G.questions.support = Set.univ`. -/
theorem hasCompleteSupport_iff_support_eq_univ :
    G.HasCompleteSupport ↔ G.questions.support = Set.univ := by
  simp [hasCompleteSupport_iff, Set.eq_univ_iff_forall]

/-- Parallel repetition preserves complete support. -/
theorem HasCompleteSupport.pow [Finite P] [∀ i, Finite (Q i)] {G : KPlayerGame P Q A}
    (hcs : G.HasCompleteSupport) (n : ℕ) :
    (G.pow n).HasCompleteSupport := fun x =>
  (G.mem_support_pow_iff n x).mpr fun r => hcs fun i => x i r

/-- Player relabeling preserves complete support. -/
theorem HasCompleteSupport.relabel {P' : Type*} {G : KPlayerGame P Q A}
    (hcs : G.HasCompleteSupport) (e : P' ≃ P) :
    (G.relabel e).HasCompleteSupport := fun q => by
  rw [relabel_questions, PMF.support_map]
  exact ⟨Equiv.piCongrLeft Q e q, hcs _, (Equiv.piCongrLeft Q e).symm_apply_apply q⟩

/-! ### `k`-player anchoring (`BavarianVidickYuen2015`, Section 3.3) -/

/-- The **`k`-player anchoring transformation** `G_⊥` with anchor probability `α ∈ [0, 1]`
([Bavarian, Vidick, and Yuen, Section 3.3, Def. 9 and Prop. 10][BavarianVidickYuen2015]):
each player's question is independently replaced by `none` (the anchor symbol `⊥`) with probability
`α`, and the referee accepts automatically whenever at least one player receives `none`. -/
noncomputable def anchored [Fintype P] (α : I) :
    KPlayerGame P (fun i => Option (Q i)) A where
  questions :=
    (Probability.PMF.pi fun _ : P => Probability.PMF.coin α).bind fun mask =>
      G.questions.map fun q i => if mask i then none else some (q i)
  accepts q a := ∀ h : ∀ i, (q i).isSome, G.accepts (fun i => (q i).get (h i)) a

/-- Question law of `G.anchored α`. -/
@[scoped grind =]
theorem anchored_questions [Fintype P] (α : I) :
    (G.anchored α).questions =
      (Probability.PMF.pi fun _ : P => Probability.PMF.coin α).bind fun mask =>
        G.questions.map fun q i => if mask i then none else some (q i) := by
  rw [anchored]

/-- General acceptance characterization for `G.anchored α`: the verifier accepts iff, whenever
every player receives an unanchored question, `G` accepts the unwrapped tuple. -/
theorem anchored_accepts_iff [Fintype P] (α : I) (q : ∀ i : P, Option (Q i))
    (a : ∀ i : P, A i) :
    (G.anchored α).accepts q a ↔
      ∀ h : ∀ i, (q i).isSome, G.accepts (fun i => (q i).get (h i)) a := by
  rw [anchored]

/-- When no player receives an anchor, `G.anchored α` uses the original acceptance predicate. -/
@[simp]
theorem anchored_accepts_some [Fintype P] (α : I) (q : ∀ i : P, Q i) (a : ∀ i : P, A i) :
    (G.anchored α).accepts (fun i => some (q i)) a ↔ G.accepts q a := by
  rw [anchored_accepts_iff]
  exact ⟨fun h => h fun _ => rfl, fun h _ => h⟩

/-- Whenever at least one player receives `none`, `G.anchored α` accepts every answer tuple. -/
theorem anchored_accepts_of_none [Fintype P] (α : I) {q : ∀ i : P, Option (Q i)}
    {i : P} (hi : q i = none) (a : ∀ j : P, A j) :
    (G.anchored α).accepts q a := by
  rw [anchored]
  exact fun h => absurd (hi ▸ h i) (by simp)

/-- Pointwise mass formula for the anchored question law matching
[Bavarian, Vidick, and Yuen, Definition 9, equation (7)][BavarianVidickYuen2015]: the anchored
coordinates contribute independent factors `α` and `1 - α`, multiplied by the marginal of `G` on
the unanchored coordinates. -/
theorem anchored_questions_apply [Fintype P] (α : I) (q : ∀ i : P, Option (Q i)) :
    (G.anchored α).questions q =
      (∏ i : P, if (q i).isNone then ENNReal.ofReal (α : ℝ) else ENNReal.ofReal (1 - (α : ℝ))) *
        (G.questions.map fun x (i : {i : P // (q i).isSome}) => x i.val)
          (fun i => (q i.val).get i.property) := by
  classical
  let m₀ : P → Bool := fun i => (q i).isNone
  rw [anchored_questions, PMF.bind_apply, tsum_eq_single m₀]
  · rw [Probability.PMF.pi_apply, PMF.map_apply, PMF.map_apply]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => Probability.PMF.coin_apply α (m₀ i))
      (tsum_congr fun x => ?_)
    have hiff : (q = fun i => if m₀ i then none else some (x i)) ↔
        (fun i : {i : P // (q i).isSome} => (q i.val).get i.property) =
          fun i : {i : P // (q i).isSome} => x i.val := by
      constructor
      · intro h
        funext ⟨i, hi⟩
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hi
        simpa [m₀, hy] using congrFun h i
      · intro h
        funext i
        cases hqi : q i with
        | none => simp [m₀, hqi]
        | some y =>
          have hy := congrFun h ⟨i, by simp [hqi]⟩
          simpa [m₀, hqi] using congrArg some hy
    simp [hiff]
  · intro mask hmask
    have hzero : (G.questions.map fun x i => if mask i then none else some (x i)) q = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      exact fun x => ite_eq_right fun h => hmask (funext fun i => by
        have hi := congrFun h i
        cases hm : mask i <;> simp [m₀, hi, hm])
    rw [hzero, mul_zero]

/-- Special case of `anchored_questions_apply` when no player receives an anchor. -/
theorem anchored_questions_apply_some [Fintype P] (α : I) (q : ∀ i : P, Q i) :
    (G.anchored α).questions (fun i => some (q i)) =
      ENNReal.ofReal (1 - (α : ℝ)) ^ Fintype.card P * G.questions q := by
  classical
  rw [G.anchored_questions_apply α (fun i => some (q i))]
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Finset.prod_const,
    Finset.card_univ, Option.get_some]
  congr 1
  rw [PMF.map_apply, tsum_eq_single q]
  · simp
  · exact fun x hx => ite_eq_right fun h => hx (funext fun i => congrFun h ⟨i, rfl⟩).symm

/-- Complete support is preserved by anchoring for interior rates `0 < α < 1`. -/
theorem HasCompleteSupport.anchored [Fintype P] {G : KPlayerGame P Q A}
    (hcs : G.HasCompleteSupport) {α : I} (h0 : 0 < (α : ℝ)) (h1 : (α : ℝ) < 1) :
    (G.anchored α).HasCompleteSupport := by
  classical
  intro q
  rw [PMF.mem_support_iff, G.anchored_questions_apply α q]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ?_
  · split_ifs
    · exact (ENNReal.ofReal_pos.mpr h0).ne'
    · exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)).ne'
  · rw [← PMF.mem_support_iff, PMF.support_map]
    obtain ⟨x₀, _⟩ := G.questions.support_nonempty
    refine ⟨fun i => (q i).getD (x₀ i), hcs _, funext fun ⟨i, hi⟩ => ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hi
    simp [hv]

/-- Exact answer-kernel winning probability under `k`-player anchoring: the game incurs the original
loss only when none of the `|P|` independent anchor coins lands `true`. -/
theorem answersWinProb_anchored [Fintype P] (α : I)
    (ans : (∀ i : P, Option (Q i)) → PMF (∀ i : P, A i)) :
    (G.anchored α).answersWinProb ans =
      1 - (1 - (α : ℝ)) ^ Fintype.card P *
        (1 - G.answersWinProb fun q => ans fun i => some (q i)) := by
  classical
  let M : PMF (P → Bool) := Probability.PMF.pi fun _ : P => Probability.PMF.coin α
  let E : Set ((∀ i : P, Option (Q i)) × (∀ i : P, A i)) :=
    {qa | (G.anchored α).accepts qa.1 qa.2}
  let R (mask : P → Bool) : PMF ((∀ i : P, Option (Q i)) × (∀ i : P, A i)) :=
    G.questions.bind fun q =>
      let q' : ∀ i : P, Option (Q i) := fun i => if mask i then none else some (q i)
      (ans q').map (q', ·)
  let w : ℝ := G.answersWinProb fun q => ans fun i => some (q i)
  have hscore (mask : P → Bool) :
      ((R mask).toOuterMeasure E).toReal = if mask = fun _ => false then w else 1 := by
    split_ifs with hm
    · subst hm
      let emb : (∀ i : P, Q i) × (∀ i : P, A i) → (∀ i : P, Option (Q i)) × (∀ i : P, A i) :=
        fun qa => (fun i => some (qa.1 i), qa.2)
      have hr : R (fun _ => false) =
          (G.questions.bind fun q => (ans fun i => some (q i)).map (q, ·)).map emb := by
        simp only [R, emb, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      rw [hr, PMF.toOuterMeasure_map_apply]
      dsimp only [w]
      rw [answersWinProb]
      congr 2
      ext ⟨q, a⟩
      simp [E, emb]
    · obtain ⟨i₀, hi₀⟩ : ∃ i, mask i = true := by
        by_contra hall
        push Not at hall
        exact hm (funext fun i => Bool.eq_false_iff.mpr (hall i))
      have hall1 (q : ∀ i : P, Q i) :
          ((ans fun i => if mask i then none else some (q i)).map
            (fun i => if mask i then none else some (q i), ·)).toOuterMeasure E = 1 := by
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_one_iff]
        exact fun a _ => G.anchored_accepts_of_none α (i := i₀) (by simp [hi₀]) a
      rw [show R mask = _ from rfl, PMF.toOuterMeasure_bind_apply]
      simp only [hall1, mul_one, PMF.tsum_coe, ENNReal.toReal_one]
  have hfalse : (M (fun _ => false)).toReal = (1 - (α : ℝ)) ^ Fintype.card P := by
    rw [Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ]
    simp only [Probability.PMF.coin_apply_toReal, Bool.false_eq_true, ↓reduceIte]
  rw [answersWinProb, show ((G.anchored α).questions.bind fun q => (ans q).map (q, ·)) = M.bind R by
    simp only [anchored_questions, M, R, pmf_norm]]
  change ((M.bind R).toOuterMeasure E).toReal = _
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  simp_rw [hscore]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : P => false)), ite_eq_left rfl,
    Finset.sum_congr rfl (g := fun mask => (M mask).toReal) fun mask hm => by
      simp [(Finset.mem_erase.mp hm).1], hfalse]
  have hsplit := Finset.add_sum_erase Finset.univ (fun mask => (M mask).toReal)
    (Finset.mem_univ (fun _ : P => false))
  rw [hfalse] at hsplit
  linarith [Cslib.Probability.PMF.sum_toReal M]

/-- Deterministic winning probability under `k`-player anchoring. -/
theorem winProb_anchored [Fintype P] (α : I) (f : ∀ i : P, Option (Q i) → A i) :
    (G.anchored α).winProb f =
      1 - (1 - (α : ℝ)) ^ Fintype.card P * (1 - G.winProb fun i x => f i (some x)) := by
  rw [← (G.anchored α).answersWinProb_pure f, answersWinProb_anchored]
  dsimp only
  rw [G.answersWinProb_pure fun i x => f i (some x)]

/-- **Multiplayer anchoring classical value identity**
([Bavarian, Vidick, and Yuen, Section 3.3, Proposition 10, equation (8)][BavarianVidickYuen2015]):
`(G.anchored α).value = 1 - (1 - α)^|P| * (1 - G.value)`, valid for all `α ∈ [0, 1]` including
endpoints `0` and `1` and all finite player sets including `|P| = 0`. -/
theorem value_anchored [Fintype P] [∀ i, Nonempty (A i)] (α : I) :
    (G.anchored α).value = 1 - (1 - (α : ℝ)) ^ Fintype.card P * (1 - G.value) := by
  classical
  set c : ℝ := (1 - (α : ℝ)) ^ Fintype.card P
  have hc : 0 ≤ c := pow_nonneg (sub_nonneg.mpr α.property.2) _
  have hc1 : c ≤ 1 := pow_le_one₀ (sub_nonneg.mpr α.property.2) (by linarith [α.property.1])
  let defaultA (i : P) : A i := Classical.choice (‹∀ i, Nonempty (A i)› i)
  have hlower (g : ∀ i : P, Q i → A i) : 1 - c * (1 - G.winProb g) ≤ (G.anchored α).value := by
    let g' : ∀ i : P, Option (Q i) → A i := fun i x => x.elim (defaultA i) (g i)
    simpa only [c, winProb_anchored, g', Option.elim_some] using (G.anchored α).winProb_le_value g'
  refine le_antisymm
    ((G.anchored α).value_le (by nlinarith [G.value_nonneg]) fun f => by
      rw [winProb_anchored]
      nlinarith [G.winProb_le_value fun i x => f i (some x)]) ?_
  rcases hc.eq_or_lt with hzero | hpos
  · simpa only [← hzero, zero_mul, sub_zero] using hlower fun i _ => defaultA i
  · have hG : G.value ≤ 1 - (1 - (G.anchored α).value) / c := G.value_le
      (by
        rw [sub_nonneg, div_le_one hpos]
        nlinarith [(G.anchored α).value_le_one, hlower fun i _ => defaultA i,
          G.winProb_nonneg fun i _ => defaultA i])
      (fun g => by
        rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hpos]
        linarith [hlower g])
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hG 1) hc
    rw [sub_sub_cancel, mul_div_cancel₀ _ hpos.ne'] at hmul
    linarith

/-! ### Inline non-vacuity and boundary witnesses -/

section BoundaryWitnesses

/-- Boundary witness at `k = 0` players: a rejected zero-player game (`value = 0`), including
`anchored` at `α = 1` where `(1 - 1)^0 = 1` preserves the value, and `pow 0` / `pow 3`. -/
private example :
    let G0 : KPlayerGame (Fin 0) (fun _ => Bool) (fun _ => Bool) :=
      { questions := PMF.pure Fin.elim0, accepts := fun _ _ => False }
    G0.value = 0 ∧ (G0.anchored 1).value = 0 ∧ (G0.pow 0).value = 1 ∧ (G0.pow 3).value = 0 := by
  intro G0
  have hv : G0.value = 0 := le_antisymm (G0.value_le le_rfl fun _ => by simp [winProb, G0])
    G0.value_nonneg
  exact ⟨hv, by simp [G0.value_anchored, hv], G0.value_pow_zero, le_antisymm
    ((G0.value_pow_le_one_sub_pow_of_unsat (q₀ := Fin.elim0) (fun _ h => h) 3).trans_eq
      (by simp [G0])) (G0.pow 3).value_nonneg⟩

/-- Boundary witness at `k = 1` player with singleton answer alphabet `Unit`, anchoring endpoints
`α = 0` and `α = 1`, and unsatisfiable-question exponential decay. -/
private example :
    let G1 : KPlayerGame (Fin 1) (fun _ => Bool) (fun _ => Unit) :=
      { questions := (Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩).map fun b _ => b
        accepts := fun q _ => q 0 = true }
    G1.value = 1 / 2 ∧
    (G1.anchored 0).value = 1 / 2 ∧
    (G1.anchored 1).value = 1 ∧
    (G1.pow 2).value ≤ Real.exp (-(1 / 2 : ℝ) * 2) ∧
    G1.IsFreeGame ∧
    G1.HasCompleteSupport := by
  intro G1
  have hinj : Function.Injective (fun (b : Bool) (_ : Fin 1) => b) := fun _ _ h => congrFun h 0
  have hq (b : Bool) : (G1.questions (fun _ => b)).toReal = 1 / 2 := by
    rw [show G1.questions (fun _ => b) = _ from
      Cslib.Probability.PMF.map_apply_of_injective _ hinj b, Probability.PMF.coin_apply_toReal]
    cases b <;> norm_num
  have hv : G1.value = 1 / 2 := by
    have hwin (f : ∀ _ : Fin 1, Bool → Unit) : G1.winProb f = 1 / 2 := by
      rw [G1.winProb_eq_sum]
      have hcard (q : Fin 1 → Bool) :
          (if G1.accepts q (fun i => f i (q i)) then (G1.questions q).toReal else 0) =
          if q = fun _ => true then 1 / 2 else 0 := by
        have hqe : q = fun _ => q 0 := funext fun i => by rw [Fin.eq_zero i]
        by_cases h : q 0 = true
        · rw [hqe, h, ite_eq_left (by simp [G1]), ite_eq_left rfl, hq true]
        · rw [ite_eq_right (by simpa [G1] using h), ite_eq_right fun h' => h (congrFun h' 0)]
      simp only [hcard, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [value, hwin]
  have hfree : G1.IsFreeGame := (isFreeGame_iff_exists_pi G1).mpr
    ⟨fun _ => Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩, by
      ext q
      rw [show q = fun _ => q 0 from funext fun i => by rw [Fin.eq_zero i],
        Probability.PMF.pi_apply, Fin.prod_univ_one]
      exact Cslib.Probability.PMF.map_apply_of_injective _ hinj (q 0)⟩
  have hcs : G1.HasCompleteSupport := fun q => by
    rw [show q = fun _ => q 0 from funext fun i => by rw [Fin.eq_zero i], PMF.mem_support_iff]
    intro h0
    have := hq (q 0)
    simp [h0] at this
  refine ⟨hv, by norm_num [G1.value_anchored, hv], by norm_num [G1.value_anchored, hv],
    ?_, hfree, hcs⟩
  simpa [hq false] using G1.value_pow_le_exp_of_unsat (q₀ := fun _ => false)
    (fun _ h => by simp [G1] at h) 2

end BoundaryWitnesses

end KPlayerGame

end Cslib.PCP
