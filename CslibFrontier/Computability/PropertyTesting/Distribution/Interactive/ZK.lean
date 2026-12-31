/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Block
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.StatisticalDistance.Zero
import Mathlib.Tactic.Linarith

/-!
# Zero-knowledge over samplers for distribution interactive proofs

This module formalizes honest-verifier and malicious-verifier statistical and perfect
zero-knowledge for sample-access distribution interactive proofs. This is an
information-theoretic (sample-complexity only, no running-time bound, worst-case fixed sample
budget) adaptation of the oracle-access zero-knowledge proofs of proximity of Berman, Rothblum,
and Vaikuntanathan [BermanRothblumVaikuntanathan2018, Definitions 10-11, pp. 19:13-19:14] to
unknown discrete distributions accessed through i.i.d. draws `Cslib.Probability.PMF.iid p q`;
because i.i.d. draws from a fixed distribution `p` take no query input, pre-drawing `qV` or
`qSim` samples is distributionally equivalent to adaptive interleaved sampling.

A black-box sample simulator `SampleSimulator α View` draws `qSim` i.i.d. samples from `p` and
applies a Markov kernel `(Fin qSim → α) → PMF View`, producing `S.run p = (iid p S.qSim).bind
S.sim`. A possibly cheating verifier `MaliciousDistVerifier α s Aux View` draws `qV` i.i.d. samples
from `p` and explicit private coins, receives auxiliary input `z : Aux`, runs an adaptive
randomized strategy `MaliciousVerifierStrategy s View`, and outputs an arbitrary view in `View`.
Statistical closeness is expressed via `Cslib.Probability.CloseTo` so arbitrary (including
infinite) view types are supported directly, with exact finite-type bridges to `dist` via
`Cslib.Probability.closeTo_ofReal_iff_dist_le` and exact zero-error equivalence via
`Cslib.Probability.closeTo_zero_iff`.

## Main definitions

* `Cslib.DistributionTesting.Interactive.SampleSimulator`, `SampleSimulator.run`,
  `SampleSimulator.pure`, `SampleSimulator.map`, `SampleSimulator.weaken`,
  `SampleSimulator.prod`, `SampleSimulator.iid`: black-box sample simulators and combinators.
* `Cslib.DistributionTesting.Interactive.MaliciousVerifierStrategy`, `runMaliciousInteraction`,
  `DetVerifierStrategy.toMalicious`, `ProverStrategy.bind`, `MaliciousDistVerifier`,
  `MaliciousDistVerifier.view`, `honestMaliciousVerifier`: adaptive malicious verifier strategies
  and honest-verifier embedding.
* `Cslib.DistributionTesting.Interactive.IsDistIPWith`: prover-pinned distribution interactive
  proof predicate coupling completeness and zero-knowledge to the same honest prover family.
* `Cslib.DistributionTesting.Interactive.IsStatisticalHVZK`, `IsPerfectHVZK`,
  `IsStatisticalMaliciousZK`, `IsPerfectMaliciousZK`: statistical and perfect honest-verifier and
  malicious-verifier zero-knowledge predicates over samplers.
* `Cslib.DistributionTesting.Interactive.DistVerifier.seqCompose`: sequential composition of two
  independent sample-access verifiers over `s₁ ++ s₂`.
* `Cslib.DistributionTesting.Interactive.SampleBasedProver`,
  `SampleBasedProver.toProverStrategy`: honest provers with black-box `qP`-sample access to `p`.

## Main results

* `Cslib.DistributionTesting.Interactive.runMaliciousInteraction_toMalicious`,
  `runMaliciousInteraction_bind`, `runInteraction_bind`, `honestMaliciousVerifier_view`:
  execution identities for malicious and randomized-mixture strategies.
* `Cslib.DistributionTesting.Interactive.IsPerfectHVZK.toStatistical`,
  `isStatisticalHVZK_zero_iff`, `IsPerfectMaliciousZK.toStatistical`,
  `isStatisticalMaliciousZK_zero_iff`, `isStatisticalHVZK_ofReal_iff_dist`,
  `isStatisticalMaliciousZK_ofReal_iff_dist`: perfect-to-statistical and finite-`dist` bridges.
* `Cslib.DistributionTesting.Interactive.IsStatisticalMaliciousZK.toHVZK`,
  `IsPerfectMaliciousZK.toHVZK`: malicious-verifier ZK implies honest-verifier ZK.
* `Cslib.DistributionTesting.Interactive.IsDistIPWith.toIsDistIP`, `IsDistIPWith.mono`:
  forgetting the pinned honest prover and relaxing IP parameters.
* `Cslib.DistributionTesting.Interactive.IsStatisticalHVZK.mono`,
  `IsStatisticalHVZK.mono_property`, `IsPerfectHVZK.mono`, `IsPerfectHVZK.mono_property`,
  `IsStatisticalMaliciousZK.mono`, `IsStatisticalMaliciousZK.mono_property`,
  `IsPerfectMaliciousZK.mono`, `IsPerfectMaliciousZK.mono_property`: budget, error, and property
  monotonicity.
* `Cslib.DistributionTesting.Interactive.IsStatisticalHVZK.seqCompose`,
  `IsPerfectHVZK.seqCompose`, `IsStatisticalHVZK.sim_iid`: sequential composition and `m`-fold
  i.i.d. view simulation adding sample budgets and `CloseTo` errors.
* `Cslib.DistributionTesting.Interactive.SampleBasedProver.isPerfectMaliciousZK`: every
  `qP`-sample prover gives perfect malicious-verifier ZK with simulator budget `qV + qP`.
* `Cslib.DistributionTesting.Interactive.isPerfectMaliciousZK_of_singleton`: every singleton
  property `{q}` admits 0-sample (hence `qV`-sample) perfect malicious-verifier ZK.
* `Cslib.DistributionTesting.Interactive.closeTo_view_of_isStatisticalHVZK`,
  `dist_view_le_of_isStatisticalHVZK`, `closeTo_view_of_isStatisticalMaliciousZK`,
  `dist_view_le_of_isStatisticalMaliciousZK`: Le Cam simulator TV lower bounds transferring view
  distinguishability to `iid p₁ qSim` vs. `iid p₂ qSim`.

## References

* [I. Berman, R. D. Rothblum, V. Vaikuntanathan, *Zero-Knowledge Proofs of Proximity*, ITCS 2018,
  LIPIcs Vol. 94, Art. 19, pp. 19:1-19:20][BermanRothblumVaikuntanathan2018].
* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14][ChiesaGur2018].

Reuses `CslibFrontier.Probability.IID.Block`,
`CslibFrontier.Probability.StatisticalDistance.Zero`, and
`CslibFrontier.Probability.StatisticalDistance.TotalVariation` (authors: Christian Reitwiessner,
Phillipp Schoppmann, Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

universe u v v₁ v₂ w w'

variable {α : Type u}

/-! ### Black-box sample simulators -/

/-- A black-box sample-access simulator with sample budget `qSim`: given `qSim` i.i.d. samples from
the unknown distribution `p : PMF α`, it runs the Markov kernel `sim` to output a simulated view in
`View` [BermanRothblumVaikuntanathan2018, Definition 10]. -/
structure SampleSimulator (α : Type u) (View : Type w) where
  /-- Number of i.i.d. samples drawn from the unknown distribution `p`. -/
  qSim : ℕ
  /-- Randomized simulation kernel from `qSim` i.i.d. samples to a distribution over `View`. -/
  sim : (Fin qSim → α) → PMF View

/-- Output distribution `(iid p S.qSim).bind S.sim` of simulator `S` given sample access to `p`. -/
@[expose] noncomputable def SampleSimulator.run {View : Type w}
    (S : SampleSimulator α View) (p : PMF α) : PMF View :=
  (iid p S.qSim).bind S.sim

/-- A 0-sample simulator that ignores `p` and outputs a fixed distribution `μ`. -/
@[expose] noncomputable def SampleSimulator.pure {View : Type w} (μ : PMF View) :
    SampleSimulator α View where
  qSim := 0
  sim _ := μ

/-- `SampleSimulator.pure` uses `0` samples. -/
@[simp, scoped grind =] theorem SampleSimulator.qSim_pure {View : Type w} (μ : PMF View) :
    (SampleSimulator.pure (α := α) μ).qSim = 0 := rfl

/-- Running `SampleSimulator.pure μ` outputs `μ` identically for every `p`. -/
@[simp, scoped grind =] theorem SampleSimulator.run_pure {View : Type w} (μ : PMF View)
    (p : PMF α) : (SampleSimulator.pure μ).run p = μ := by
  simp [SampleSimulator.run, SampleSimulator.pure, iid]

/-- Post-process the output view of a `SampleSimulator` along a deterministic map `f`. -/
@[expose] noncomputable def SampleSimulator.map {View : Type w} {View' : Type w'}
    (S : SampleSimulator α View) (f : View → View') : SampleSimulator α View' where
  qSim := S.qSim
  sim x := (S.sim x).map f

/-- Post-processing a simulator preserves its sample budget. -/
@[simp, scoped grind =] theorem SampleSimulator.qSim_map {View : Type w} {View' : Type w'}
    (S : SampleSimulator α View) (f : View → View') : (S.map f).qSim = S.qSim := rfl

/-- Running `S.map f` maps `f` over `S.run p`. -/
@[simp, scoped grind =] theorem SampleSimulator.run_map {View : Type w} {View' : Type w'}
    (S : SampleSimulator α View) (f : View → View') (p : PMF α) :
    (S.map f).run p = (S.run p).map f := by
  simp [SampleSimulator.run, SampleSimulator.map, PMF.map_bind]

/-- Pad a simulator's sample budget from `S.qSim` to any `q' ≥ S.qSim` by discarding trailing
samples. -/
@[expose] noncomputable def SampleSimulator.weaken {View : Type w}
    (S : SampleSimulator α View) {q' : ℕ} (hq : S.qSim ≤ q') : SampleSimulator α View where
  qSim := q'
  sim x := S.sim fun i => x (Fin.castLE hq i)

/-- Padding a simulator's sample budget sets `qSim` to `q'`. -/
@[simp, scoped grind =] theorem SampleSimulator.qSim_weaken {View : Type w}
    (S : SampleSimulator α View) {q' : ℕ} (hq : S.qSim ≤ q') : (S.weaken hq).qSim = q' := rfl

/-- Padding a simulator's sample budget preserves its output distribution identically. -/
@[simp, scoped grind =] theorem SampleSimulator.run_weaken {View : Type w}
    (S : SampleSimulator α View) {q' : ℕ} (hq : S.qSim ≤ q') (p : PMF α) :
    (S.weaken hq).run p = S.run p := by
  rw [SampleSimulator.run, SampleSimulator.run, SampleSimulator.weaken]
  conv_rhs => rw [← iid_map_castLE p hq]
  rw [PMF.bind_map]
  rfl

/-- Run two simulators `S₁` and `S₂` on disjoint independent sample blocks and pair their views. -/
@[expose] noncomputable def SampleSimulator.prod {View₁ : Type w} {View₂ : Type w'}
    (S₁ : SampleSimulator α View₁) (S₂ : SampleSimulator α View₂) :
    SampleSimulator α (View₁ × View₂) where
  qSim := S₁.qSim + S₂.qSim
  sim x :=
    (S₁.sim (x ∘ Fin.castAdd S₂.qSim)).bind fun v₁ =>
      (S₂.sim (x ∘ Fin.natAdd S₁.qSim)).map fun v₂ => (v₁, v₂)

/-- The paired simulator `S₁.prod S₂` uses `S₁.qSim + S₂.qSim` samples. -/
@[simp, scoped grind =] theorem SampleSimulator.qSim_prod {View₁ : Type w} {View₂ : Type w'}
    (S₁ : SampleSimulator α View₁) (S₂ : SampleSimulator α View₂) :
    (S₁.prod S₂).qSim = S₁.qSim + S₂.qSim := rfl

/-- Running `S₁.prod S₂` produces independent draws from `S₁.run p` and `S₂.run p`. -/
@[simp, scoped grind =] theorem SampleSimulator.run_prod {View₁ : Type w} {View₂ : Type w'}
    (S₁ : SampleSimulator α View₁) (S₂ : SampleSimulator α View₂) (p : PMF α) :
    (S₁.prod S₂).run p = (S₁.run p).bind fun v₁ => (S₂.run p).map fun v₂ => (v₁, v₂) := by
  rw [SampleSimulator.run, SampleSimulator.run, SampleSimulator.run, SampleSimulator.prod,
    iid_bind_split p S₁.qSim S₂.qSim fun x₁ x₂ =>
      (S₁.sim x₁).bind fun v₁ => (S₂.sim x₂).map fun v₂ => (v₁, v₂)]
  simp only [pmf_norm]
  refine congrArg (iid p S₁.qSim).bind (funext fun x₁ => ?_)
  rw [PMF.bind_comm]

/-- Run a simulator `S` independently on `m` disjoint sample blocks of size `S.qSim`. -/
@[expose] noncomputable def SampleSimulator.iid {View : Type w}
    (S : SampleSimulator α View) (m : ℕ) : SampleSimulator α (Fin m → View) where
  qSim := m * S.qSim
  sim x := piFin fun i : Fin m => S.sim fun j : Fin S.qSim => x (finProdFinEquiv (i, j))

/-- The `m`-fold independent simulator `S.iid m` uses `m * S.qSim` samples. -/
@[simp, scoped grind =] theorem SampleSimulator.qSim_iid {View : Type w}
    (S : SampleSimulator α View) (m : ℕ) : (S.iid m).qSim = m * S.qSim := rfl

/-- Running `S.iid m` produces `m` independent draws from `S.run p`. -/
@[simp, scoped grind =] theorem SampleSimulator.run_iid {View : Type w}
    (S : SampleSimulator α View) (m : ℕ) (p : PMF α) :
    (S.iid m).run p = Cslib.Probability.PMF.iid (S.run p) m := by
  have hblk : (S.iid m).run p =
      ((Cslib.Probability.PMF.iid p (m * S.qSim)).map
        (Cslib.BitString.block (α := α) (m := m) (k := S.qSim))).bind
        fun B => piFin fun i => S.sim (B i) := by
    rw [SampleSimulator.run, SampleSimulator.iid, PMF.bind_map]
    rfl
  rw [hblk, iid_map_block, ← piFin_const, piFin_bind, piFin_const]
  rfl

/-- Data processing for `SampleSimulator` in `CloseTo`: any simulator of budget `≤ qSim` preserves
statistical closeness of `qSim`-sample laws. -/
theorem SampleSimulator.closeTo_run {View : Type w} (S : SampleSimulator α View)
    {qSim : ℕ} (hq : S.qSim ≤ qSim) {p₁ p₂ : PMF α} {ε : ℝ≥0∞}
    (hiid : CloseTo (Cslib.Probability.PMF.iid p₁ qSim) (Cslib.Probability.PMF.iid p₂ qSim) ε) :
    CloseTo (S.run p₁) (S.run p₂) ε := by
  rw [← S.run_weaken hq p₁, ← S.run_weaken hq p₂]
  exact hiid.bind_left (S.weaken hq).sim

/-- Data processing for `SampleSimulator` in the finite total-variation metric `dist`. -/
theorem SampleSimulator.dist_run_le [Fintype α] {View : Type w} [Fintype View]
    (S : SampleSimulator α View) {qSim : ℕ} (hq : S.qSim ≤ qSim) (p₁ p₂ : PMF α) :
    dist (S.run p₁) (S.run p₂) ≤
      dist (Cslib.Probability.PMF.iid p₁ qSim) (Cslib.Probability.PMF.iid p₂ qSim) := by
  rw [← S.run_weaken hq p₁, ← S.run_weaken hq p₂]
  exact dist_bind_le _ _ (S.weaken hq).sim

/-- Generic Le Cam transfer through a sample simulator in `CloseTo`: if `μ₁, μ₂` are each
`δ`-close to `S.run p₁, S.run p₂` with `S.qSim ≤ qSim`, then `μ₁` and `μ₂` are `(ε + 2 * δ)`-close
whenever the `qSim`-sample laws of `p₁` and `p₂` are `ε`-close. -/
theorem SampleSimulator.closeTo_of_closeTo_run {View : Type w} (S : SampleSimulator α View)
    {qSim : ℕ} (hq : S.qSim ≤ qSim) {μ₁ μ₂ : PMF View} {p₁ p₂ : PMF α} {ε δ : ℝ≥0∞}
    (h₁ : CloseTo μ₁ (S.run p₁) δ) (h₂ : CloseTo μ₂ (S.run p₂) δ)
    (hiid : CloseTo (Cslib.Probability.PMF.iid p₁ qSim) (Cslib.Probability.PMF.iid p₂ qSim) ε) :
    CloseTo μ₁ μ₂ (ε + 2 * δ) := by
  have h := (h₁.trans (S.closeTo_run hq hiid)).trans h₂.symm
  have heq : δ + ε + δ = ε + 2 * δ := by
    rw [two_mul]
    ac_rfl
  rwa [heq] at h

/-- Generic Le Cam transfer through a sample simulator in finite `dist`. -/
theorem SampleSimulator.dist_le_of_closeTo_run [Fintype α] {View : Type w} [Fintype View]
    (S : SampleSimulator α View) {qSim : ℕ} (hq : S.qSim ≤ qSim) {μ₁ μ₂ : PMF View}
    {p₁ p₂ : PMF α} {δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : CloseTo μ₁ (S.run p₁) (ENNReal.ofReal δ))
    (h₂ : CloseTo μ₂ (S.run p₂) (ENNReal.ofReal δ)) :
    dist μ₁ μ₂ ≤
      dist (Cslib.Probability.PMF.iid p₁ qSim) (Cslib.Probability.PMF.iid p₂ qSim) + 2 * δ := by
  have hd₁ : dist μ₁ (S.run p₁) ≤ δ := (closeTo_ofReal_iff_dist_le hδ).mp h₁
  have hd₂ : dist (S.run p₂) μ₂ ≤ δ := by
    rw [dist_comm]
    exact (closeTo_ofReal_iff_dist_le hδ).mp h₂
  have hmid := S.dist_run_le hq p₁ p₂
  linarith [dist_triangle μ₁ (S.run p₁) μ₂, dist_triangle (S.run p₁) (S.run p₂) μ₂]

/-! ### Malicious verifier strategies and honest-verifier embedding -/

/-- An adaptive randomized verifier strategy over a round specification `s` producing an arbitrary
output view in `View`, adapting `Cslib.Interactive.VerifierStrategy` to sample-access
distribution protocols [BermanRothblumVaikuntanathan2018, Definition 11]. -/
@[expose, reducible] def MaliciousVerifierStrategy : RoundSpec → Type w → Type w
  | [], View => PMF View
  | .prover M :: s, View => M → PMF (MaliciousVerifierStrategy s View)
  | .verifier Q :: s, View => PMF (Q × MaliciousVerifierStrategy s View)

/-- Execute a prover strategy against an adaptive malicious verifier strategy, returning the joint
distribution of the transcript and the verifier's output view. -/
noncomputable def runMaliciousInteraction {View : Type w} :
    (s : RoundSpec) → ProverStrategy s → MaliciousVerifierStrategy s View →
      PMF (Transcript s × View)
  | [], _, V => V.map ((), ·)
  | .prover _ :: s, P, V =>
      P.bind fun ⟨m, P'⟩ =>
        (V m).bind fun V' =>
          (runMaliciousInteraction s P' V').map fun ⟨τ, v⟩ => ((m, τ), v)
  | .verifier _ :: s, P, V =>
      V.bind fun ⟨q, V'⟩ =>
        (P q).bind fun P' =>
          (runMaliciousInteraction s P' V').map fun ⟨τ, v⟩ => ((q, τ), v)

/-- `runMaliciousInteraction` on an empty protocol pairs `()` with the verifier's output. -/
@[simp, scoped grind =] theorem runMaliciousInteraction_nil {View : Type w}
    (P : ProverStrategy []) (V : MaliciousVerifierStrategy [] View) :
    runMaliciousInteraction [] P V = V.map ((), ·) := by rw [runMaliciousInteraction]

/-- `runMaliciousInteraction` unfolding on a prover turn. -/
@[simp, scoped grind =] theorem runMaliciousInteraction_cons_prover {View : Type w} (M : Type)
    (s : RoundSpec) (P : ProverStrategy (.prover M :: s))
    (V : MaliciousVerifierStrategy (.prover M :: s) View) :
    runMaliciousInteraction (.prover M :: s) P V =
      P.bind fun ⟨m, P'⟩ =>
        (V m).bind fun V' =>
          (runMaliciousInteraction s P' V').map fun ⟨τ, v⟩ => ((m, τ), v) := by
  rw [runMaliciousInteraction]

/-- `runMaliciousInteraction` unfolding on a verifier turn. -/
@[simp, scoped grind =] theorem runMaliciousInteraction_cons_verifier {View : Type w} (Q : Type)
    (s : RoundSpec) (P : ProverStrategy (.verifier Q :: s))
    (V : MaliciousVerifierStrategy (.verifier Q :: s) View) :
    runMaliciousInteraction (.verifier Q :: s) P V =
      V.bind fun ⟨q, V'⟩ =>
        (P q).bind fun P' =>
          (runMaliciousInteraction s P' V').map fun ⟨τ, v⟩ => ((q, τ), v) := by
  rw [runMaliciousInteraction]

/-- Embed a deterministic verifier strategy `V` with post-processing map `out : Transcript s → View`
into `MaliciousVerifierStrategy s View`. -/
@[expose] noncomputable def DetVerifierStrategy.toMalicious {View : Type w} :
    (s : RoundSpec) → DetVerifierStrategy s → (Transcript s → View) →
      MaliciousVerifierStrategy s View
  | [], _, out => PMF.pure (out ())
  | .prover _ :: s, V, out => fun m =>
      PMF.pure (DetVerifierStrategy.toMalicious s (V m) fun τ => out (m, τ))
  | .verifier _ :: s, (q, V'), out =>
      PMF.pure (q, DetVerifierStrategy.toMalicious s V' fun τ => out (q, τ))

/-- Running against an embedded deterministic strategy `V.toMalicious s out` reproduces
`runInteraction s P V` paired with `out`. -/
@[simp, scoped grind =] theorem runMaliciousInteraction_toMalicious {View : Type w} :
    ∀ (s : RoundSpec) (P : ProverStrategy s) (V : DetVerifierStrategy s)
      (out : Transcript s → View),
      runMaliciousInteraction s P (V.toMalicious s out) =
        (runInteraction s P V).map fun τ => (τ, out τ)
  | [], _, _, _ => by
      simp [DetVerifierStrategy.toMalicious]
  | .prover M :: s, P, V, out => by
      simp only [runMaliciousInteraction_cons_prover, DetVerifierStrategy.toMalicious,
        runInteraction_cons_prover, pmf_norm]
      refine congrArg P.bind (funext fun ⟨m, P'⟩ => ?_)
      rw [runMaliciousInteraction_toMalicious s P' (V m) (fun τ => out (m, τ))]
      simp only [pmf_norm]
  | .verifier Q :: s, P, (q, V'), out => by
      simp only [runMaliciousInteraction_cons_verifier, DetVerifierStrategy.toMalicious,
        runInteraction_cons_verifier, pmf_norm]
      refine congrArg (P q).bind (funext fun P' => ?_)
      rw [runMaliciousInteraction_toMalicious s P' V' (fun τ => out (q, τ))]
      simp only [pmf_norm]

/-- Form a randomized mixture `μ`-weighted prover strategy over a family `f : ι → ProverStrategy s`.
At the first turn `μ` is sampled independently of the verifier's state, fixing the index `i` for
all remaining turns. -/
@[expose] noncomputable def ProverStrategy.bind {ι : Type u} (μ : PMF ι) :
    {s : RoundSpec} → (ι → ProverStrategy s) → ProverStrategy s
  | [], _ => ()
  | .prover _ :: _, f => μ.bind f
  | .verifier _ :: _, f => fun q => μ.bind fun i => f i q

/-- Running a mixed prover `ProverStrategy.bind μ f` against any malicious verifier strategy `V`
equals sampling `i ~ μ` upfront and running `f i` against `V`. -/
theorem runMaliciousInteraction_bind {ι : Type u} {View : Type w} (μ : PMF ι)
    (s : RoundSpec) (f : ι → ProverStrategy s) (V : MaliciousVerifierStrategy s View) :
    runMaliciousInteraction s (ProverStrategy.bind μ f) V =
      μ.bind fun i => runMaliciousInteraction s (f i) V := by
  cases s with
  | nil => simp [ProverStrategy.bind]
  | cons t s' =>
    cases t with
    | prover M =>
      simp only [ProverStrategy.bind, runMaliciousInteraction_cons_prover, pmf_norm]
    | verifier Q =>
      simp only [ProverStrategy.bind, runMaliciousInteraction_cons_verifier, pmf_norm]
      exact PMF.bind_comm V μ _

/-- Running a mixed prover `ProverStrategy.bind μ f` against any deterministic verifier strategy `V`
equals sampling `i ~ μ` upfront and running `f i` against `V`. -/
theorem runInteraction_bind {ι : Type u} (μ : PMF ι) (s : RoundSpec)
    (f : ι → ProverStrategy s) (V : DetVerifierStrategy s) :
    runInteraction s (ProverStrategy.bind μ f) V =
      μ.bind fun i => runInteraction s (f i) V := by
  have h := congrArg (PMF.map Prod.fst)
    (runMaliciousInteraction_bind μ s f (V.toMalicious s fun _ => ()))
  simpa only [runMaliciousInteraction_toMalicious, pmf_norm, show (fun x => x) = id from rfl,
    PMF.map_id] using h

/-- A (possibly cheating) sample-access interactive verifier for distributions over `α` with round
specification `s`, auxiliary input type `Aux`, and arbitrary output view type `View`
[BermanRothblumVaikuntanathan2018, Definition 11]. It draws `qV` i.i.d. samples from `p` and
explicit private coins from `coins`, runs `strategy x r z`, and outputs a view in `View`. -/
structure MaliciousDistVerifier (α : Type u) (s : RoundSpec) (Aux : Type v) (View : Type w) where
  /-- Number of i.i.d. samples drawn from the unknown distribution `p`. -/
  qV : ℕ
  /-- Type of the verifier's explicit private random coins. -/
  Coins : Type w
  /-- Distribution of the verifier's explicit private coins. -/
  coins : PMF Coins
  /-- Adaptive randomized verifier strategy given samples, explicit coins, and auxiliary input. -/
  strategy : (Fin qV → α) → Coins → Aux → MaliciousVerifierStrategy s View

/-- Output view distribution of a malicious verifier `Vstar` interacting with prover `P` on
distribution `p` and auxiliary input `z`. -/
@[expose] noncomputable def MaliciousDistVerifier.view {s : RoundSpec} {Aux : Type v}
    {View : Type w} (Vstar : MaliciousDistVerifier.{u, v, w} α s Aux View)
    (p : PMF α) (P : ProverStrategy s) (z : Aux) : PMF View :=
  (iid p Vstar.qV).bind fun x =>
    Vstar.coins.bind fun r =>
      (runMaliciousInteraction s P (Vstar.strategy x r z)).map Prod.snd

/-- Embed an honest `DistVerifier α s` as a `MaliciousDistVerifier` that ignores auxiliary input
`z : Aux` and outputs its exact explicit view `DistView α s V.Coins V.samples`. -/
@[expose] noncomputable def honestMaliciousVerifier {s : RoundSpec} {Aux : Type v₁}
    (V : DistVerifier.{u, v} α s) :
    MaliciousDistVerifier.{u, v₁, max u v} α s Aux (DistView α s V.Coins V.samples) where
  qV := V.samples
  Coins := ULift.{u, v} V.Coins
  coins := V.coins.map ULift.up
  strategy x r _ := (V.strategy x r.down).toMalicious s fun τ => ⟨x, r.down, τ⟩

/-- `honestMaliciousVerifier V` has the same sample budget `V.samples`. -/
@[simp, scoped grind =] theorem honestMaliciousVerifier_qV {s : RoundSpec} {Aux : Type v₁}
    (V : DistVerifier.{u, v} α s) :
    (honestMaliciousVerifier (Aux := Aux) V).qV = V.samples := rfl

/-- The view of `honestMaliciousVerifier V` coincides identically with `V.view p P` for every
auxiliary input `z`. -/
@[simp, scoped grind =] theorem honestMaliciousVerifier_view {s : RoundSpec} {Aux : Type v₁}
    (V : DistVerifier.{u, v} α s) (p : PMF α) (P : ProverStrategy s) (z : Aux) :
    (honestMaliciousVerifier (Aux := Aux) V).view p P z = V.view p P := by
  simp only [MaliciousDistVerifier.view, honestMaliciousVerifier, DistVerifier.view,
    runMaliciousInteraction_toMalicious, pmf_norm]

/-! ### Prover-pinned distribution interactive proofs -/

/-- `IsDistIPWith V P_hon P ε c s_prob` strengthens `IsDistIP V P ε c s_prob` by pinning the
completeness witness to a specific honest prover family `P_hon : PMF α → ProverStrategy s`,
so completeness and zero-knowledge statements share the exact same honest prover object. -/
structure IsDistIPWith [Fintype α] {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (P_hon : PMF α → ProverStrategy s) (P : Set (PMF α)) (ε c s_prob : ℝ) : Prop where
  /-- Every distribution `p ∈ P` is accepted against `P_hon p` with probability at least `c`. -/
  complete : ∀ p ∈ P, c ≤ V.acceptProb p (P_hon p)
  /-- Every distribution `ε`-far from `P` is accepted with probability at most `s_prob` against
  every prover strategy. -/
  sound : ∀ p, FarFrom p P ε → ∀ P_adv : ProverStrategy s, V.acceptProb p P_adv ≤ s_prob

/-- Forgetting the pinned honest prover `P_hon` yields an ordinary `IsDistIP`. -/
theorem IsDistIPWith.toIsDistIP [Fintype α] {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {ε c s_prob : ℝ}
    (h : IsDistIPWith V P_hon P ε c s_prob) : IsDistIP V P ε c s_prob where
  complete p hp := ⟨P_hon p, h.complete p hp⟩
  sound := h.sound

/-- Relaxing proximity, completeness, or soundness parameters preserves `IsDistIPWith`. -/
theorem IsDistIPWith.mono [Fintype α] {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {ε ε' c c' s_prob s_prob' : ℝ}
    (h : IsDistIPWith V P_hon P ε c s_prob) (hε : ε ≤ ε') (hc : c' ≤ c) (hs : s_prob ≤ s_prob') :
    IsDistIPWith V P_hon P ε' c' s_prob' where
  complete p hp := hc.trans (h.complete p hp)
  sound p hfar P_adv := (h.sound p (hfar.mono hε) P_adv).trans hs

/-! ### Zero-knowledge predicates over samplers -/

/-- **Statistical honest-verifier zero knowledge over samplers**
[BermanRothblumVaikuntanathan2018, Definition 10]: there exists a black-box sample simulator `S`
with sample budget at most `qSim` whose output on every `p ∈ P` is within `CloseTo` statistical
distance `δ` of the honest verifier's explicit view `V.view p (P_hon p)`. -/
@[expose] def IsStatisticalHVZK {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (P_hon : PMF α → ProverStrategy s) (P : Set (PMF α)) (qSim : ℕ) (δ : ℝ≥0∞) : Prop :=
  ∃ S : SampleSimulator α (DistView α s V.Coins V.samples),
    S.qSim ≤ qSim ∧ ∀ p ∈ P, CloseTo (V.view p (P_hon p)) (S.run p) δ

/-- **Perfect honest-verifier zero knowledge over samplers**
[BermanRothblumVaikuntanathan2018, Definition 10]: there exists a black-box sample simulator `S`
with sample budget at most `qSim` whose output on every `p ∈ P` equals `V.view p (P_hon p)`
identically. -/
@[expose] def IsPerfectHVZK {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (P_hon : PMF α → ProverStrategy s) (P : Set (PMF α)) (qSim : ℕ) : Prop :=
  ∃ S : SampleSimulator α (DistView α s V.Coins V.samples),
    S.qSim ≤ qSim ∧ ∀ p ∈ P, V.view p (P_hon p) = S.run p

/-- **Statistical malicious-verifier zero knowledge over samplers**
[BermanRothblumVaikuntanathan2018, Definition 11]: for every malicious verifier `Vstar` with
auxiliary input type `Aux` and output view type `View`, and every auxiliary input `z : Aux`, there
exists a black-box sample simulator `S` with sample budget at most `qSim Vstar.qV` whose output on
every `p ∈ P` is within `CloseTo` statistical distance `δ` of `Vstar.view p (P_hon p) z`. -/
@[expose] def IsStatisticalMaliciousZK {s : RoundSpec}
    (P_hon : PMF α → ProverStrategy s) (P : Set (PMF α))
    (Aux : Type v) (View : Type w) (qSim : ℕ → ℕ) (δ : ℝ≥0∞) : Prop :=
  ∀ (Vstar : MaliciousDistVerifier.{u, v, w} α s Aux View) (z : Aux),
    ∃ S : SampleSimulator α View,
      S.qSim ≤ qSim Vstar.qV ∧ ∀ p ∈ P, CloseTo (Vstar.view p (P_hon p) z) (S.run p) δ

/-- **Perfect malicious-verifier zero knowledge over samplers**
[BermanRothblumVaikuntanathan2018, Definition 11]: for every malicious verifier `Vstar` and
auxiliary input `z : Aux`, there exists a black-box sample simulator `S` with sample budget at most
`qSim Vstar.qV` reproducing `Vstar.view p (P_hon p) z` identically for all `p ∈ P`. -/
@[expose] def IsPerfectMaliciousZK {s : RoundSpec}
    (P_hon : PMF α → ProverStrategy s) (P : Set (PMF α))
    (Aux : Type v) (View : Type w) (qSim : ℕ → ℕ) : Prop :=
  ∀ (Vstar : MaliciousDistVerifier.{u, v, w} α s Aux View) (z : Aux),
    ∃ S : SampleSimulator α View,
      S.qSim ≤ qSim Vstar.qV ∧ ∀ p ∈ P, Vstar.view p (P_hon p) z = S.run p

/-- Zero-error statistical HVZK is equivalent to perfect HVZK. -/
@[simp] theorem isStatisticalHVZK_zero_iff {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (P_hon : PMF α → ProverStrategy s) (P : Set (PMF α)) (qSim : ℕ) :
    IsStatisticalHVZK V P_hon P qSim 0 ↔ IsPerfectHVZK V P_hon P qSim := by
  simp only [IsStatisticalHVZK, IsPerfectHVZK, closeTo_zero_iff]

/-- Perfect HVZK implies `0`-error statistical HVZK. -/
theorem IsPerfectHVZK.toStatistical {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {qSim : ℕ}
    (h : IsPerfectHVZK V P_hon P qSim) : IsStatisticalHVZK V P_hon P qSim 0 :=
  (isStatisticalHVZK_zero_iff V P_hon P qSim).mpr h

/-- Zero-error statistical malicious-verifier ZK is equivalent to perfect malicious-verifier ZK. -/
@[simp] theorem isStatisticalMaliciousZK_zero_iff {s : RoundSpec}
    (P_hon : PMF α → ProverStrategy s) (P : Set (PMF α))
    (Aux : Type v) (View : Type w) (qSim : ℕ → ℕ) :
    IsStatisticalMaliciousZK P_hon P Aux View qSim 0 ↔
      IsPerfectMaliciousZK P_hon P Aux View qSim := by
  simp only [IsStatisticalMaliciousZK, IsPerfectMaliciousZK, closeTo_zero_iff]

/-- Perfect malicious-verifier ZK implies `0`-error statistical malicious-verifier ZK. -/
theorem IsPerfectMaliciousZK.toStatistical {s : RoundSpec}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)}
    {Aux : Type v} {View : Type w} {qSim : ℕ → ℕ}
    (h : IsPerfectMaliciousZK P_hon P Aux View qSim) :
    IsStatisticalMaliciousZK P_hon P Aux View qSim 0 :=
  (isStatisticalMaliciousZK_zero_iff P_hon P Aux View qSim).mpr h

/-- Exact finite-view bridge from `IsStatisticalHVZK` (`CloseTo`) to the total-variation metric
`dist`. -/
theorem isStatisticalHVZK_ofReal_iff_dist {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    [Fintype (DistView α s V.Coins V.samples)] (P_hon : PMF α → ProverStrategy s)
    (P : Set (PMF α)) (qSim : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsStatisticalHVZK V P_hon P qSim (ENNReal.ofReal δ) ↔
      ∃ S : SampleSimulator α (DistView α s V.Coins V.samples),
        S.qSim ≤ qSim ∧ ∀ p ∈ P, dist (V.view p (P_hon p)) (S.run p) ≤ δ := by
  simp only [IsStatisticalHVZK, closeTo_ofReal_iff_dist_le hδ]

/-- Exact finite-view bridge from `IsStatisticalMaliciousZK` (`CloseTo`) to the total-variation
metric `dist`. -/
theorem isStatisticalMaliciousZK_ofReal_iff_dist {s : RoundSpec}
    (P_hon : PMF α → ProverStrategy s) (P : Set (PMF α))
    (Aux : Type v) (View : Type w) [Fintype View] (qSim : ℕ → ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsStatisticalMaliciousZK P_hon P Aux View qSim (ENNReal.ofReal δ) ↔
      ∀ (Vstar : MaliciousDistVerifier.{u, v, w} α s Aux View) (z : Aux),
        ∃ S : SampleSimulator α View,
          S.qSim ≤ qSim Vstar.qV ∧ ∀ p ∈ P, dist (Vstar.view p (P_hon p) z) (S.run p) ≤ δ := by
  simp only [IsStatisticalMaliciousZK, closeTo_ofReal_iff_dist_le hδ]

/-- **Malicious ZK implies HVZK (statistical)**: specializing `IsStatisticalMaliciousZK` to
`honestMaliciousVerifier V` yields `IsStatisticalHVZK` with simulator budget `qSim V.samples`. -/
theorem IsStatisticalMaliciousZK.toHVZK {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {Aux : Type v₁} {qSim : ℕ → ℕ}
    {δ : ℝ≥0∞}
    (h : IsStatisticalMaliciousZK P_hon P Aux (DistView α s V.Coins V.samples) qSim δ)
    (z : Aux) : IsStatisticalHVZK V P_hon P (qSim V.samples) δ := by
  obtain ⟨S, hq, hsim⟩ := h (honestMaliciousVerifier V) z
  refine ⟨S, by simpa using hq, fun p hp => ?_⟩
  simpa using hsim p hp

/-- **Malicious ZK implies HVZK (perfect)**: specializing `IsPerfectMaliciousZK` to
`honestMaliciousVerifier V` yields `IsPerfectHVZK` with simulator budget `qSim V.samples`. -/
theorem IsPerfectMaliciousZK.toHVZK {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {Aux : Type v₁} {qSim : ℕ → ℕ}
    (h : IsPerfectMaliciousZK P_hon P Aux (DistView α s V.Coins V.samples) qSim)
    (z : Aux) : IsPerfectHVZK V P_hon P (qSim V.samples) :=
  (isStatisticalHVZK_zero_iff V P_hon P (qSim V.samples)).mp (h.toStatistical.toHVZK z)

/-- Enlarging the sample budget and statistical error preserves `IsStatisticalHVZK`. -/
theorem IsStatisticalHVZK.mono {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {qSim qSim' : ℕ} {δ δ' : ℝ≥0∞}
    (h : IsStatisticalHVZK V P_hon P qSim δ) (hq : qSim ≤ qSim') (hδ : δ ≤ δ') :
    IsStatisticalHVZK V P_hon P qSim' δ' :=
  let ⟨S, hS, hsim⟩ := h
  ⟨S, hS.trans hq, fun p hp => (hsim p hp).mono hδ⟩

/-- Restricting the property preserves `IsStatisticalHVZK`. -/
theorem IsStatisticalHVZK.mono_property {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P P' : Set (PMF α)} {qSim : ℕ} {δ : ℝ≥0∞}
    (h : IsStatisticalHVZK V P_hon P qSim δ) (hP : P' ⊆ P) :
    IsStatisticalHVZK V P_hon P' qSim δ :=
  let ⟨S, hS, hsim⟩ := h
  ⟨S, hS, fun p hp => hsim p (hP hp)⟩

/-- Enlarging the sample budget preserves `IsPerfectHVZK`. -/
theorem IsPerfectHVZK.mono {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {qSim qSim' : ℕ}
    (h : IsPerfectHVZK V P_hon P qSim) (hq : qSim ≤ qSim') :
    IsPerfectHVZK V P_hon P qSim' :=
  let ⟨S, hS, hsim⟩ := h
  ⟨S, hS.trans hq, hsim⟩

/-- Restricting the property preserves `IsPerfectHVZK`. -/
theorem IsPerfectHVZK.mono_property {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P P' : Set (PMF α)} {qSim : ℕ}
    (h : IsPerfectHVZK V P_hon P qSim) (hP : P' ⊆ P) :
    IsPerfectHVZK V P_hon P' qSim :=
  let ⟨S, hS, hsim⟩ := h
  ⟨S, hS, fun p hp => hsim p (hP hp)⟩

/-- Enlarging the simulator budget function and error preserves `IsStatisticalMaliciousZK`. -/
theorem IsStatisticalMaliciousZK.mono {s : RoundSpec}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {Aux : Type v} {View : Type w}
    {qSim qSim' : ℕ → ℕ} {δ δ' : ℝ≥0∞}
    (h : IsStatisticalMaliciousZK P_hon P Aux View qSim δ)
    (hq : ∀ q, qSim q ≤ qSim' q) (hδ : δ ≤ δ') :
    IsStatisticalMaliciousZK P_hon P Aux View qSim' δ' := fun Vstar z =>
  let ⟨S, hS, hsim⟩ := h Vstar z
  ⟨S, hS.trans (hq Vstar.qV), fun p hp => (hsim p hp).mono hδ⟩

/-- Restricting the property preserves `IsStatisticalMaliciousZK`. -/
theorem IsStatisticalMaliciousZK.mono_property {s : RoundSpec}
    {P_hon : PMF α → ProverStrategy s} {P P' : Set (PMF α)} {Aux : Type v} {View : Type w}
    {qSim : ℕ → ℕ} {δ : ℝ≥0∞}
    (h : IsStatisticalMaliciousZK P_hon P Aux View qSim δ) (hP : P' ⊆ P) :
    IsStatisticalMaliciousZK P_hon P' Aux View qSim δ := fun Vstar z =>
  let ⟨S, hS, hsim⟩ := h Vstar z
  ⟨S, hS, fun p hp => hsim p (hP hp)⟩

/-- Enlarging the simulator budget function preserves `IsPerfectMaliciousZK`. -/
theorem IsPerfectMaliciousZK.mono {s : RoundSpec}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {Aux : Type v} {View : Type w}
    {qSim qSim' : ℕ → ℕ}
    (h : IsPerfectMaliciousZK P_hon P Aux View qSim) (hq : ∀ q, qSim q ≤ qSim' q) :
    IsPerfectMaliciousZK P_hon P Aux View qSim' := fun Vstar z =>
  let ⟨S, hS, hsim⟩ := h Vstar z
  ⟨S, hS.trans (hq Vstar.qV), hsim⟩

/-- Restricting the property preserves `IsPerfectMaliciousZK`. -/
theorem IsPerfectMaliciousZK.mono_property {s : RoundSpec}
    {P_hon : PMF α → ProverStrategy s} {P P' : Set (PMF α)} {Aux : Type v} {View : Type w}
    {qSim : ℕ → ℕ}
    (h : IsPerfectMaliciousZK P_hon P Aux View qSim) (hP : P' ⊆ P) :
    IsPerfectMaliciousZK P_hon P' Aux View qSim := fun Vstar z =>
  let ⟨S, hS, hsim⟩ := h Vstar z
  ⟨S, hS, fun p hp => hsim p (hP hp)⟩

/-! ### Sequential HVZK composition and `m`-fold view simulation -/

/-- Combine two explicit verifier views into a view for the sequential composition `s₁ ++ s₂`. -/
@[expose] def DistView.append {s₁ s₂ : RoundSpec} {C₁ : Type v₁} {C₂ : Type v₂} {k₁ k₂ : ℕ}
    (v₁ : DistView α s₁ C₁ k₁) (v₂ : DistView α s₂ C₂ k₂) :
    DistView α (s₁ ++ s₂) (C₁ × C₂) (k₁ + k₂) :=
  ⟨Fin.append v₁.samples v₂.samples, (v₁.coins, v₂.coins),
    transcriptAppend s₁ s₂ v₁.transcript v₂.transcript⟩

/-- The samples of `v₁.append v₂` are `Fin.append v₁.samples v₂.samples`. -/
@[simp, scoped grind =] theorem DistView.samples_append {s₁ s₂ : RoundSpec}
    {C₁ : Type v₁} {C₂ : Type v₂} {k₁ k₂ : ℕ}
    (v₁ : DistView α s₁ C₁ k₁) (v₂ : DistView α s₂ C₂ k₂) :
    (v₁.append v₂).samples = Fin.append v₁.samples v₂.samples := rfl

/-- The private coins of `v₁.append v₂` are `(v₁.coins, v₂.coins)`. -/
@[simp, scoped grind =] theorem DistView.coins_append {s₁ s₂ : RoundSpec}
    {C₁ : Type v₁} {C₂ : Type v₂} {k₁ k₂ : ℕ}
    (v₁ : DistView α s₁ C₁ k₁) (v₂ : DistView α s₂ C₂ k₂) :
    (v₁.append v₂).coins = (v₁.coins, v₂.coins) := rfl

/-- The transcript of `v₁.append v₂` is `transcriptAppend s₁ s₂ v₁.transcript v₂.transcript`. -/
@[simp, scoped grind =] theorem DistView.transcript_append {s₁ s₂ : RoundSpec}
    {C₁ : Type v₁} {C₂ : Type v₂} {k₁ k₂ : ℕ}
    (v₁ : DistView α s₁ C₁ k₁) (v₂ : DistView α s₂ C₂ k₂) :
    (v₁.append v₂).transcript = transcriptAppend s₁ s₂ v₁.transcript v₂.transcript := rfl

/-- Sequential composition of two independent verifiers `V₁` and `V₂` over `s₁ ++ s₂`: draws
`V₁.samples + V₂.samples` independent samples and independent private coins `(r₁, r₂)`, runs `V₁`
on the prefix samples and `V₂` on the suffix samples, and combines verdicts via `comb`. -/
@[expose] noncomputable def DistVerifier.seqCompose {s₁ s₂ : RoundSpec}
    (V₁ : DistVerifier.{u, v₁} α s₁) (V₂ : DistVerifier.{u, v₂} α s₂)
    (comb : Bool → Bool → Bool) : DistVerifier.{u, max v₁ v₂} α (s₁ ++ s₂) where
  samples := V₁.samples + V₂.samples
  Coins := V₁.Coins × V₂.Coins
  coins := V₁.coins.bind fun r₁ => V₂.coins.map fun r₂ => (r₁, r₂)
  strategy x r :=
    (V₁.strategy (fun i => x (Fin.castAdd V₂.samples i)) r.1).append s₁ s₂ fun _ =>
      V₂.strategy (fun j => x (Fin.natAdd V₁.samples j)) r.2
  decide x r τ :=
    let pr := transcriptSplit s₁ s₂ τ
    comb (V₁.decide (fun i => x (Fin.castAdd V₂.samples i)) r.1 pr.1)
      (V₂.decide (fun j => x (Fin.natAdd V₁.samples j)) r.2 pr.2)

/-- `V₁.seqCompose V₂ comb` draws `V₁.samples + V₂.samples` samples. -/
@[simp, scoped grind =] theorem DistVerifier.samples_seqCompose {s₁ s₂ : RoundSpec}
    (V₁ : DistVerifier.{u, v₁} α s₁) (V₂ : DistVerifier.{u, v₂} α s₂)
    (comb : Bool → Bool → Bool) :
    (V₁.seqCompose V₂ comb).samples = V₁.samples + V₂.samples := rfl

/-- The explicit view of `V₁.seqCompose V₂ comb` against `P₁.append s₁ s₂ P₂` is the independent
pairing of `V₁.view p P₁` and `V₂.view p P₂` combined via `DistView.append`. -/
theorem DistVerifier.view_seqCompose {s₁ s₂ : RoundSpec}
    (V₁ : DistVerifier.{u, v₁} α s₁) (V₂ : DistVerifier.{u, v₂} α s₂)
    (comb : Bool → Bool → Bool) (p : PMF α)
    (P₁ : ProverStrategy s₁) (P₂ : ProverStrategy s₂) :
    (V₁.seqCompose V₂ comb).view p (P₁.append s₁ s₂ P₂) =
      ((V₁.view p P₁).bind fun v₁ => (V₂.view p P₂).map fun v₂ => (v₁, v₂)).map
        fun pr => DistView.append pr.1 pr.2 := by
  dsimp only [DistVerifier.view, DistVerifier.seqCompose]
  rw [iid_add_eq_bind_append]
  simp only [pmf_norm, Fin.append_left, Fin.append_right, runInteraction_append,
    runPrefix_append_prover]
  refine congrArg (iid p V₁.samples).bind (funext fun x₁ => ?_)
  rw [PMF.bind_comm (iid p V₂.samples) V₁.coins]
  refine congrArg V₁.coins.bind (funext fun r₁ => ?_)
  refine (congrArg (iid p V₂.samples).bind (funext fun _ => PMF.bind_comm _ _ _)).trans ?_
  exact PMF.bind_comm _ _ _

/-- **Sequential HVZK composition (statistical)**: composing `(qSim₁, δ₁)`-HVZK and
`(qSim₂, δ₂)`-HVZK protocols yields a `(qSim₁ + qSim₂, δ₁ + δ₂)`-HVZK protocol. -/
theorem IsStatisticalHVZK.seqCompose {s₁ s₂ : RoundSpec}
    {V₁ : DistVerifier.{u, v₁} α s₁} {V₂ : DistVerifier.{u, v₂} α s₂}
    {P₁ : PMF α → ProverStrategy s₁} {P₂ : PMF α → ProverStrategy s₂}
    {P : Set (PMF α)} {qSim₁ qSim₂ : ℕ} {δ₁ δ₂ : ℝ≥0∞}
    (h₁ : IsStatisticalHVZK V₁ P₁ P qSim₁ δ₁) (h₂ : IsStatisticalHVZK V₂ P₂ P qSim₂ δ₂)
    (comb : Bool → Bool → Bool) :
    IsStatisticalHVZK (V₁.seqCompose V₂ comb) (fun p => (P₁ p).append s₁ s₂ (P₂ p))
      P (qSim₁ + qSim₂) (δ₁ + δ₂) := by
  obtain ⟨S₁, hq₁, hsim₁⟩ := h₁
  obtain ⟨S₂, hq₂, hsim₂⟩ := h₂
  let S : SampleSimulator α (DistView α (s₁ ++ s₂) (V₁.Coins × V₂.Coins)
      (V₁.samples + V₂.samples)) :=
    (S₁.prod S₂).map fun pr => DistView.append pr.1 pr.2
  refine ⟨S, Nat.add_le_add hq₁ hq₂, fun p hp => ?_⟩
  change CloseTo ((V₁.seqCompose V₂ comb).view p ((P₁ p).append s₁ s₂ (P₂ p))) (S.run p) (δ₁ + δ₂)
  rw [V₁.view_seqCompose V₂ comb p (P₁ p) (P₂ p)]
  dsimp only [S]
  rw [SampleSimulator.run_map, SampleSimulator.run_prod]
  exact ((hsim₁ p hp).bind fun v₁ _ => (hsim₂ p hp).map (v₁, ·)).map _

/-- **Sequential HVZK composition (perfect)**: composing `qSim₁`- and `qSim₂`-perfect HVZK
protocols yields a `(qSim₁ + qSim₂)`-perfect HVZK protocol. -/
theorem IsPerfectHVZK.seqCompose {s₁ s₂ : RoundSpec}
    {V₁ : DistVerifier.{u, v₁} α s₁} {V₂ : DistVerifier.{u, v₂} α s₂}
    {P₁ : PMF α → ProverStrategy s₁} {P₂ : PMF α → ProverStrategy s₂}
    {P : Set (PMF α)} {qSim₁ qSim₂ : ℕ}
    (h₁ : IsPerfectHVZK V₁ P₁ P qSim₁) (h₂ : IsPerfectHVZK V₂ P₂ P qSim₂)
    (comb : Bool → Bool → Bool) :
    IsPerfectHVZK (V₁.seqCompose V₂ comb) (fun p => (P₁ p).append s₁ s₂ (P₂ p))
      P (qSim₁ + qSim₂) := by
  simpa only [← isStatisticalHVZK_zero_iff, zero_add] using
    h₁.toStatistical.seqCompose h₂.toStatistical comb

/-- **`m`-fold i.i.d. view simulation**: `m` independent copies of the honest verifier's view
from a `(qSim, δ)`-statistical HVZK protocol are simulated within error `m * δ` using at most
`m * qSim` samples. -/
theorem IsStatisticalHVZK.sim_iid {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {qSim : ℕ} {δ : ℝ≥0∞}
    (h : IsStatisticalHVZK V P_hon P qSim δ) (m : ℕ) :
    ∃ S_m : SampleSimulator α (Fin m → DistView α s V.Coins V.samples),
      S_m.qSim ≤ m * qSim ∧
        ∀ p ∈ P,
          CloseTo (Cslib.Probability.PMF.iid (V.view p (P_hon p)) m) (S_m.run p) (m * δ) := by
  obtain ⟨S, hq, hsim⟩ := h
  refine ⟨S.iid m, Nat.mul_le_mul_left m hq, fun p hp => ?_⟩
  rw [SampleSimulator.run_iid]
  exact (hsim p hp).iid m

/-! ### Sample-based provers, singleton properties, and Le Cam simulator lower bounds -/

/-- A sample-based honest prover with sample budget `qP`: instead of white-box access to `p`, it
draws `qP` i.i.d. samples from `p` and determines its `ProverStrategy s` solely from those
samples. -/
structure SampleBasedProver (α : Type u) (s : RoundSpec) where
  /-- Number of i.i.d. samples drawn by the prover from `p`. -/
  qP : ℕ
  /-- Prover strategy parameterized solely by the `qP` i.i.d. samples. -/
  strategy : (Fin qP → α) → ProverStrategy s

/-- Realize a `SampleBasedProver` on distribution `p` as a `ProverStrategy s` by mixing over
`iid p P_sb.qP`. -/
@[expose] noncomputable def SampleBasedProver.toProverStrategy {s : RoundSpec}
    (P_sb : SampleBasedProver α s) (p : PMF α) : ProverStrategy s :=
  ProverStrategy.bind (iid p P_sb.qP) P_sb.strategy

/-- **Sample-based prover theorem**: any honest prover with only `qP`-sample access to `p` is
automatically perfectly malicious-verifier zero knowledge for every property `P`, with simulator
sample budget `qSim qV = qV + qP`. -/
theorem SampleBasedProver.isPerfectMaliciousZK {s : RoundSpec}
    (P_sb : SampleBasedProver α s) (P : Set (PMF α)) (Aux : Type v) (View : Type w) :
    IsPerfectMaliciousZK P_sb.toProverStrategy P Aux View (fun qV => qV + P_sb.qP) := by
  intro Vstar z
  refine ⟨⟨Vstar.qV + P_sb.qP, fun xy =>
    Vstar.coins.bind fun r =>
      (runMaliciousInteraction s
        (P_sb.strategy (xy ∘ Fin.natAdd Vstar.qV))
        (Vstar.strategy (xy ∘ Fin.castAdd P_sb.qP) r z)).map Prod.snd⟩,
    le_rfl, fun p _ => ?_⟩
  rw [MaliciousDistVerifier.view, SampleSimulator.run,
    iid_bind_split p Vstar.qV P_sb.qP fun x y =>
      Vstar.coins.bind fun r =>
        (runMaliciousInteraction s (P_sb.strategy y) (Vstar.strategy x r z)).map Prod.snd]
  simp only [SampleBasedProver.toProverStrategy, runMaliciousInteraction_bind, pmf_norm]
  refine congrArg (iid p Vstar.qV).bind (funext fun x => ?_)
  rw [PMF.bind_comm Vstar.coins (iid p P_sb.qP)]

/-- **Singleton-property theorem**: on any singleton property `{q}`, every prover strategy is
perfectly malicious-verifier zero knowledge with `0` oracle samples (and hence with any budget
`qSim`, in particular `qSim qV = qV`, via `IsPerfectMaliciousZK.mono`). -/
theorem isPerfectMaliciousZK_of_singleton {s : RoundSpec}
    (P_hon : PMF α → ProverStrategy s) (q : PMF α) (Aux : Type v) (View : Type w) :
    IsPerfectMaliciousZK P_hon {q} Aux View (fun _ => 0) := by
  intro Vstar z
  refine ⟨SampleSimulator.pure (Vstar.view q (P_hon q) z), le_rfl, fun p hp => ?_⟩
  rcases Set.mem_singleton_iff.mp hp with rfl
  simp

/-- **Le Cam simulator lower bound for HVZK (`CloseTo`)**: if `(V, P_hon)` is `(qSim, δ)`-HVZK on
`P`, then for any `p₁, p₂ ∈ P` whose `qSim`-sample laws are `ε`-close, their honest views are
`(ε + 2 * δ)`-close. -/
theorem closeTo_view_of_isStatisticalHVZK {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {qSim : ℕ} {ε δ : ℝ≥0∞}
    (hzk : IsStatisticalHVZK V P_hon P qSim δ)
    {p₁ p₂ : PMF α} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P)
    (hiid : CloseTo (Cslib.Probability.PMF.iid p₁ qSim) (Cslib.Probability.PMF.iid p₂ qSim) ε) :
    CloseTo (V.view p₁ (P_hon p₁)) (V.view p₂ (P_hon p₂)) (ε + 2 * δ) :=
  let ⟨S, hq, hsim⟩ := hzk
  S.closeTo_of_closeTo_run hq (hsim p₁ hp₁) (hsim p₂ hp₂) hiid

/-- **Le Cam simulator TV lower bound for HVZK (`dist`)**: if `(V, P_hon)` is `(qSim, δ)`-HVZK on
`P` with `0 ≤ δ`, then for any `p₁, p₂ ∈ P`, view distinguishability is bounded by
`dist (iid p₁ qSim) (iid p₂ qSim) + 2 * δ`. -/
theorem dist_view_le_of_isStatisticalHVZK [Fintype α] {s : RoundSpec}
    {V : DistVerifier.{u, v} α s} [Fintype (DistView α s V.Coins V.samples)]
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {qSim : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hzk : IsStatisticalHVZK V P_hon P qSim (ENNReal.ofReal δ))
    {p₁ p₂ : PMF α} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) :
    dist (V.view p₁ (P_hon p₁)) (V.view p₂ (P_hon p₂)) ≤
      dist (Cslib.Probability.PMF.iid p₁ qSim) (Cslib.Probability.PMF.iid p₂ qSim) + 2 * δ :=
  let ⟨S, hq, hsim⟩ := hzk
  S.dist_le_of_closeTo_run hq hδ (hsim p₁ hp₁) (hsim p₂ hp₂)

/-- **Le Cam simulator lower bound for malicious ZK (`CloseTo`)**: under `(qSim, δ)`-malicious ZK,
for every malicious verifier `Vstar` and `z : Aux`, any `p₁, p₂ ∈ P` whose `(qSim Vstar.qV)`-sample
laws are `ε`-close induce `(ε + 2 * δ)`-close malicious views. -/
theorem closeTo_view_of_isStatisticalMaliciousZK {s : RoundSpec}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {Aux : Type v} {View : Type w}
    {qSim : ℕ → ℕ} {ε δ : ℝ≥0∞}
    (hzk : IsStatisticalMaliciousZK P_hon P Aux View qSim δ)
    (Vstar : MaliciousDistVerifier.{u, v, w} α s Aux View) (z : Aux)
    {p₁ p₂ : PMF α} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P)
    (hiid : CloseTo (Cslib.Probability.PMF.iid p₁ (qSim Vstar.qV))
      (Cslib.Probability.PMF.iid p₂ (qSim Vstar.qV)) ε) :
    CloseTo (Vstar.view p₁ (P_hon p₁) z) (Vstar.view p₂ (P_hon p₂) z) (ε + 2 * δ) :=
  let ⟨S, hq, hsim⟩ := hzk Vstar z
  S.closeTo_of_closeTo_run hq (hsim p₁ hp₁) (hsim p₂ hp₂) hiid

/-- **Le Cam simulator TV lower bound for malicious ZK (`dist`)**: under `(qSim, δ)`-malicious ZK
with `0 ≤ δ`, for every `Vstar` and `z : Aux` and all `p₁, p₂ ∈ P`,
`dist (Vstar.view p₁ (P_hon p₁) z) (Vstar.view p₂ (P_hon p₂) z) ≤ dist (iid p₁ (qSim Vstar.qV))
(iid p₂ (qSim Vstar.qV)) + 2 * δ`. -/
theorem dist_view_le_of_isStatisticalMaliciousZK [Fintype α] {s : RoundSpec}
    {P_hon : PMF α → ProverStrategy s} {P : Set (PMF α)} {Aux : Type v} {View : Type w}
    [Fintype View] {qSim : ℕ → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hzk : IsStatisticalMaliciousZK P_hon P Aux View qSim (ENNReal.ofReal δ))
    (Vstar : MaliciousDistVerifier.{u, v, w} α s Aux View) (z : Aux)
    {p₁ p₂ : PMF α} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) :
    dist (Vstar.view p₁ (P_hon p₁) z) (Vstar.view p₂ (P_hon p₂) z) ≤
      dist (Cslib.Probability.PMF.iid p₁ (qSim Vstar.qV))
        (Cslib.Probability.PMF.iid p₂ (qSim Vstar.qV)) + 2 * δ :=
  let ⟨S, hq, hsim⟩ := hzk Vstar z
  S.dist_le_of_closeTo_run hq hδ (hsim p₁ hp₁) (hsim p₂ hp₂)

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness: a 1-sample prover on `Bool` induces perfect malicious ZK with budget
`qV + 1`, hence perfect HVZK with budget `2` against a 1-sample verifier, composes sequentially via
`DistVerifier.seqCompose`, `IsPerfectHVZK.seqCompose`, and `IsStatisticalHVZK.seqCompose`,
satisfies `IsDistIPWith` / `IsDistIPWith.toIsDistIP` on `{pure false}` with completeness `1` and
soundness `1 / 2`, and singleton `{pure false}` admits `0`-sample (hence `id`-budget) perfect
malicious ZK. -/
private example :
    let P_sb : SampleBasedProver Bool [.prover Bool] := ⟨1, fun y => PMF.pure (y 0, ())⟩
    let V : DistVerifier.{0, 0} Bool [.prover Bool] :=
      ⟨1, Unit, PMF.pure (), fun _ _ _ => (), fun x _ τ => decide (x 0 = τ.1)⟩
    let V₂ := V.seqCompose V (· && ·)
    let P₂ : PMF Bool → ProverStrategy ([.prover Bool] ++ [.prover Bool]) :=
      fun p => (P_sb.toProverStrategy p).append [.prover Bool] [.prover Bool]
        (P_sb.toProverStrategy p)
    let V₀ : DistVerifier.{0, 0} Bool [] :=
      ⟨1, Unit, PMF.pure (), fun _ _ => (), fun x _ _ => !(x 0)⟩
    IsPerfectMaliciousZK P_sb.toProverStrategy Set.univ Unit Bool (fun qV => qV + 1) ∧
      IsPerfectHVZK V P_sb.toProverStrategy Set.univ 2 ∧
      V₂.samples = 2 ∧
      IsPerfectHVZK V₂ P₂ Set.univ 4 ∧
      IsStatisticalHVZK V₂ P₂ Set.univ 4 (ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8)) ∧
      IsDistIPWith V₀ (fun _ => ()) {PMF.pure false} (1 / 2) 1 (1 / 2) ∧
      IsDistIP V₀ {PMF.pure false} (1 / 2) 1 (1 / 2) ∧
      IsPerfectMaliciousZK (s := [.prover Bool]) (fun _ => PMF.pure (false, ()))
        {PMF.pure false} Unit Bool id := by
  intro P_sb V V₂ P₂ V₀
  have hHV : IsPerfectHVZK V P_sb.toProverStrategy Set.univ 2 :=
    IsPerfectMaliciousZK.toHVZK (V := V) (P_sb.isPerfectMaliciousZK Set.univ Unit _) ()
  have hStat : IsStatisticalHVZK V P_sb.toProverStrategy Set.univ 2 (ENNReal.ofReal (1 / 8)) :=
    hHV.toStatistical.mono le_rfl zero_le
  have hacc (p : PMF Bool) : V₀.acceptProb p () = (p false).toReal := by
    rw [V₀.acceptProb_eq_bind]
    simp [V₀, iid, PMF.bind_apply]
  have hIP : IsDistIPWith V₀ (fun _ => ()) {PMF.pure false} (1 / 2) 1 (1 / 2) := by
    refine ⟨fun p hp => ?_, fun p hfar _ => ?_⟩
    · rcases Set.mem_singleton_iff.mp hp with rfl
      rw [hacc]
      simp
    · have hdist : 1 / 2 ≤ dist p (PMF.pure false) := hfar (PMF.pure false) rfl
      have hsum : (p true).toReal + (p false).toReal = 1 := by
        simpa [Fintype.sum_bool] using sum_toReal p
      have hle1 : (p false).toReal ≤ 1 := by
        linarith [hsum, ENNReal.toReal_nonneg (a := p true)]
      have hd : dist p (PMF.pure false) = 1 - (p false).toReal := by
        simp only [dist_eq, Fintype.sum_bool, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          ENNReal.toReal_zero, sub_zero, ENNReal.toReal_one, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonpos (sub_nonpos.mpr hle1)]
        linarith
      linarith [hacc p]
  refine ⟨P_sb.isPerfectMaliciousZK Set.univ Unit Bool, hHV, by simp [V₂, V],
    hHV.seqCompose hHV (· && ·), hStat.seqCompose hStat (· && ·), hIP, hIP.toIsDistIP, ?_⟩
  exact (isPerfectMaliciousZK_of_singleton _ (PMF.pure false) Unit Bool).mono
    fun q => Nat.zero_le q

open Classical in
/-- Failing boundary witness: a 0-sample verifier whose white-box prover reveals `decide (p = pure
false)` cannot be `0`-sample statistical HVZK on `Set.univ` at any `δ < 1 / 2`. -/
private example :
    let V : DistVerifier.{0, 0} Bool [.prover Bool] :=
      ⟨0, Unit, PMF.pure (), fun _ _ _ => (), fun _ _ _ => true⟩
    let P_hon : PMF Bool → ProverStrategy [.prover Bool] :=
      fun p => PMF.pure (decide (p = PMF.pure false), ())
    ∀ δ : ℝ, δ < 1 / 2 → ¬ IsStatisticalHVZK V P_hon Set.univ 0 (ENNReal.ofReal δ) := by
  intro V P_hon δ hδ hzk
  have hle := closeTo_view_of_isStatisticalHVZK hzk (p₁ := PMF.pure false) (p₂ := PMF.pure true)
    (ε := 0) (Set.mem_univ _) (Set.mem_univ _) (by simp [iid])
  have hev := hle {v | v.transcript.1 = true}
  have h1 : (V.view (PMF.pure false) (P_hon (PMF.pure false))).toOuterMeasure
      {v | v.transcript.1 = true} = 1 := by
    simp [V, P_hon, DistVerifier.view, iid]
  have h2 : (V.view (PMF.pure true) (P_hon (PMF.pure true))).toOuterMeasure
      {v | v.transcript.1 = true} = 0 := by
    have hne : PMF.pure true ≠ PMF.pure false := fun h => by
      have := congrArg (fun μ => μ true) h
      simp at this
    simp [V, P_hon, DistVerifier.view, iid, hne]
  rw [h1, h2, zero_add, zero_add] at hev
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · have h2δ : (2 : ℝ≥0∞) * ENNReal.ofReal δ = ENNReal.ofReal (2 * δ) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    rw [h2δ, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hev
    linarith
  · rw [ENNReal.ofReal_of_nonpos hδ0.le, mul_zero] at hev
    exact one_ne_zero (le_antisymm hev zero_le)

end Cslib.DistributionTesting.Interactive
