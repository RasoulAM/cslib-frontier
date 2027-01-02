/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Basic
public import CslibFrontier.Computability.Interactive.Plain
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith

/-!
# Public-coin (Arthur-Merlin) sample-access distribution interactive proofs

In a public-coin (Arthur-Merlin) sample-access distribution interactive proof [ChiesaGur2018],
the verifier's messages during the interaction are fresh public challenges drawn from distributions
`samplers : PerVerifier PMF s` that do not depend on the unknown distribution `p` or its samples.
After the interaction produces a transcript `τ : Transcript s`, the verifier draws `samples`
independent samples from `p` and applies a randomized post-interaction decision rule
`decide τ : (Fin samples → α) → PMF Bool`.

Because the interaction transcript depends only on `samplers` and the prover strategy `P`, the
acceptance probability factors cleanly as an expectation over `runPublicCoin s V.samplers P` of
the post-interaction sample tester's acceptance probability
(`DistAMVerifier.acceptProb_eq_expect_decide`).
Every public-coin verifier on finite `α` and `Transcript s` embeds into a general `DistVerifier`
with identical acceptance probability (`DistAMVerifier.acceptProb_toDistVerifier_eq`), plain-model
`Cslib.Interactive.runStrategy` runs with `ProbComp` samplers coincide identically with
`runPublicCoin` (`plainLaw_runStrategy_eq_runPublicCoin`), and sample noise can be amplified
without increasing communication (`DistAMVerifier.amplifySamples`).

## Main definitions

* `Cslib.DistributionTesting.Interactive.PerVerifier`, `Challenges`, `PerVerifier.map`:
  per-verifier-turn challenge containers and functorial mapping.
* `Cslib.DistributionTesting.Interactive.sampleChallenges`, `DetVerifierStrategy.ofChallenges`,
  `runPublicCoin`: public challenge sampling and public-coin transcript execution.
* `Cslib.DistributionTesting.Interactive.DistAMVerifier`, `DistAMVerifier.acceptProb`,
  `IsAMDistIP`: public-coin Arthur-Merlin distribution verifiers and proof-system predicate.
* `Cslib.DistributionTesting.Interactive.DistAMVerifier.toDistVerifier`: embedding into general
  private-coin `DistVerifier`.
* `Cslib.DistributionTesting.Interactive.RoundSpec.toInteractiveSpec`,
  `ProverStrategy.ofInteractive`, `DistAMVerifier.ofProbComp`: bridge to `Cslib.Interactive`.
* `Cslib.DistributionTesting.Interactive.DistAMVerifier.amplifySamples`: communication-free
  sample-only majority amplification.

## Main results

* `Cslib.DistributionTesting.Interactive.runPublicCoin_eq_bind_sampleChallenges`: public-coin
  transcripts equal interacting against pre-sampled public challenges.
* `Cslib.DistributionTesting.Interactive.DistAMVerifier.acceptProb_eq_expect_decide`,
  `acceptProb_eq_sum_decide`: transcript-expectation factorization of AM acceptance probability.
* `Cslib.DistributionTesting.Interactive.DistAMVerifier.acceptProb_toDistVerifier_eq`,
  `isAMDistIP_iff_isDistIP`: exact acceptance-preserving embedding into `DistVerifier`.
* `Cslib.DistributionTesting.Interactive.plainLaw_runStrategy_eq_runPublicCoin`,
  `DistAMVerifier.acceptProb_ofProbComp_ofInteractive`: exact bridge to
  `Cslib.Interactive.runStrategy`.
* `Cslib.DistributionTesting.Interactive.DistAMVerifier.acceptProb_amplifySamples_le`,
  `le_acceptProb_amplifySamples`: communication-free sample-error amplification via
  `PMF.iid_card_ge_le`.

## References

* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14][ChiesaGur2018].

Reuses `CslibFrontier.Probability.PMF`, `CslibFrontier.Probability.PMF.Event`, and
`CslibFrontier.Probability.PMF.EventBind` (authors: Josha Dekker, Devon Tuma, Kexing Ying,
Renfei Zhou, Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability.PMF

universe u

variable {α : Type u}

/-! ### Per-verifier-turn challenges and public-coin execution -/

/-- One value of `F Q` for every verifier turn `.verifier Q` in `s`: the challenges themselves
(`F = id`), their distributions (`F = PMF`), or probabilistic samplers (`F = ProbComp`). -/
@[expose, reducible] def PerVerifier (F : Type → Type) : RoundSpec → Type
  | [] => Unit
  | .prover _ :: s => PerVerifier F s
  | .verifier Q :: s => F Q × PerVerifier F s

/-- Concrete tuple of verifier challenges for a round specification. -/
abbrev Challenges (s : RoundSpec) : Type := PerVerifier id s

/-- Apply a natural transformation `f : ∀ {Q}, F Q → G Q` to every verifier turn in `s`. -/
@[expose] def PerVerifier.map {F G : Type → Type} (f : ∀ {Q}, F Q → G Q) :
    (s : RoundSpec) → PerVerifier F s → PerVerifier G s
  | [], _ => ()
  | .prover _ :: s, smp => PerVerifier.map f s smp
  | .verifier _ :: s, (x, smp) => (f x, PerVerifier.map f s smp)

/-- Sample all public verifier challenges independently in round order. -/
noncomputable def sampleChallenges : (s : RoundSpec) → PerVerifier PMF s → PMF (Challenges s)
  | [], _ => PMF.pure ()
  | .prover _ :: s, smp => sampleChallenges s smp
  | .verifier _ :: s, (μ, smp) => μ.bind fun q => (sampleChallenges s smp).map (q, ·)

/-- Convert a fixed challenge tuple into a deterministic verifier strategy that ignores prover
messages when emitting verifier challenges. -/
def DetVerifierStrategy.ofChallenges : (s : RoundSpec) → Challenges s → DetVerifierStrategy s
  | [], _ => ()
  | .prover _ :: s, ch => fun _ => DetVerifierStrategy.ofChallenges s ch
  | .verifier _ :: s, (q, ch) => (q, DetVerifierStrategy.ofChallenges s ch)

/-- Execute a prover strategy against public-coin challenge samplers `smp`, returning the
resulting transcript distribution. -/
noncomputable def runPublicCoin :
    (s : RoundSpec) → PerVerifier PMF s → ProverStrategy s → PMF (Transcript s)
  | [], _, _ => PMF.pure ()
  | .prover _ :: s, smp, P => P.bind fun ⟨m, P'⟩ => (runPublicCoin s smp P').map (m, ·)
  | .verifier _ :: s, (μ, smp), P =>
      μ.bind fun q => (P q).bind fun P' => (runPublicCoin s smp P').map (q, ·)

/-- `sampleChallenges` on an empty protocol is `PMF.pure ()`. -/
@[simp, scoped grind =] theorem sampleChallenges_nil (smp : PerVerifier PMF []) :
    sampleChallenges [] smp = PMF.pure () := by rw [sampleChallenges]

/-- `sampleChallenges` skips prover turns. -/
@[simp, scoped grind =] theorem sampleChallenges_cons_prover (M : Type) (s : RoundSpec)
    (smp : PerVerifier PMF (.prover M :: s)) :
    sampleChallenges (.prover M :: s) smp = sampleChallenges s smp := by rw [sampleChallenges]

/-- `sampleChallenges` draws the head verifier challenge and then the remaining challenges. -/
@[simp, scoped grind =] theorem sampleChallenges_cons_verifier (Q : Type) (s : RoundSpec)
    (μ : PMF Q) (smp : PerVerifier PMF s) :
    sampleChallenges (.verifier Q :: s) (μ, smp) =
      μ.bind fun q => (sampleChallenges s smp).map (q, ·) := by rw [sampleChallenges]

/-- `DetVerifierStrategy.ofChallenges` on an empty protocol. -/
@[simp, scoped grind =] theorem DetVerifierStrategy.ofChallenges_nil (ch : Challenges []) :
    DetVerifierStrategy.ofChallenges [] ch = () := by rw [DetVerifierStrategy.ofChallenges]

/-- `DetVerifierStrategy.ofChallenges` ignores prover messages. -/
@[simp, scoped grind =] theorem DetVerifierStrategy.ofChallenges_cons_prover (M : Type)
    (s : RoundSpec) (ch : Challenges s) (m : M) :
    DetVerifierStrategy.ofChallenges (.prover M :: s) ch m =
      DetVerifierStrategy.ofChallenges s ch := by rw [DetVerifierStrategy.ofChallenges]

/-- `DetVerifierStrategy.ofChallenges` emits the head challenge on a verifier turn. -/
@[simp, scoped grind =] theorem DetVerifierStrategy.ofChallenges_cons_verifier (Q : Type)
    (s : RoundSpec) (q : Q) (ch : Challenges s) :
    DetVerifierStrategy.ofChallenges (.verifier Q :: s) (q, ch) =
      (q, DetVerifierStrategy.ofChallenges s ch) := by rw [DetVerifierStrategy.ofChallenges]

/-- `runPublicCoin` on an empty protocol returns `PMF.pure ()`. -/
@[simp, scoped grind =] theorem runPublicCoin_nil (smp : PerVerifier PMF [])
    (P : ProverStrategy []) : runPublicCoin [] smp P = PMF.pure () := by rw [runPublicCoin]

/-- `runPublicCoin` unfolding on a prover turn. -/
@[simp, scoped grind =] theorem runPublicCoin_cons_prover (M : Type) (s : RoundSpec)
    (smp : PerVerifier PMF s) (P : ProverStrategy (.prover M :: s)) :
    runPublicCoin (.prover M :: s) smp P =
      P.bind fun ⟨m, P'⟩ => (runPublicCoin s smp P').map (m, ·) := by rw [runPublicCoin]

/-- `runPublicCoin` unfolding on a verifier turn. -/
@[simp, scoped grind =] theorem runPublicCoin_cons_verifier (Q : Type) (s : RoundSpec)
    (μ : PMF Q) (smp : PerVerifier PMF s) (P : ProverStrategy (.verifier Q :: s)) :
    runPublicCoin (.verifier Q :: s) (μ, smp) P =
      μ.bind fun q => (P q).bind fun P' => (runPublicCoin s smp P').map (q, ·) := by
  rw [runPublicCoin]

/-- Running a public-coin interaction online has the exact same transcript law as sampling all
public challenges upfront and executing `runInteraction` against `ofChallenges`. -/
theorem runPublicCoin_eq_bind_sampleChallenges (s : RoundSpec) (smp : PerVerifier PMF s)
    (P : ProverStrategy s) :
    runPublicCoin s smp P =
      (sampleChallenges s smp).bind fun ch =>
        runInteraction s P (DetVerifierStrategy.ofChallenges s ch) := by
  induction s with
  | nil => simp
  | cons t s ih =>
    cases t with
    | prover M =>
      simp only [runPublicCoin_cons_prover, sampleChallenges_cons_prover,
        runInteraction_cons_prover, DetVerifierStrategy.ofChallenges_cons_prover]
      rw [PMF.bind_comm]
      refine congrArg P.bind (funext fun ⟨m, P'⟩ => ?_)
      rw [ih smp P', PMF.map_bind]
    | verifier Q =>
      rcases smp with ⟨μ, smp'⟩
      simp only [runPublicCoin_cons_verifier, sampleChallenges_cons_verifier, pmf_norm]
      refine congrArg μ.bind (funext fun q => ?_)
      simp only [DetVerifierStrategy.ofChallenges, runInteraction_cons_verifier]
      rw [PMF.bind_comm]
      refine congrArg (P q).bind (funext fun P' => ?_)
      rw [ih smp' P', PMF.map_bind]

/-! ### Public-coin Arthur-Merlin distribution verifiers -/

/-- A public-coin (Arthur-Merlin) sample-access distribution verifier for round specification `s`
[ChiesaGur2018, Section 3]. Its challenges are drawn from `samplers` independently of `p` and of
samples; after the transcript is produced, it runs the `samples`-sample rule `decide τ`. -/
structure DistAMVerifier (α : Type u) (s : RoundSpec) where
  /-- Number of i.i.d. samples drawn from `p` after the public-coin interaction. -/
  samples : ℕ
  /-- Public challenge distribution for each verifier turn in `s`. -/
  samplers : PerVerifier PMF s
  /-- Post-interaction randomized sample tester indexed by the complete transcript. -/
  decide : Transcript s → (Fin samples → α) → PMF Bool

/-- Acceptance probability of a public-coin AM verifier `V` interacting with prover `P` on `p`. -/
noncomputable def DistAMVerifier.acceptProb {s : RoundSpec} (V : DistAMVerifier α s)
    (p : PMF α) (P : ProverStrategy s) : ℝ :=
  (((runPublicCoin s V.samplers P).bind fun τ => (iid p V.samples).bind (V.decide τ)) true).toReal

/-- Unfolding lemma for `DistAMVerifier.acceptProb`. -/
theorem DistAMVerifier.acceptProb_eq_bind {s : RoundSpec} (V : DistAMVerifier α s)
    (p : PMF α) (P : ProverStrategy s) :
    V.acceptProb p P =
      (((runPublicCoin s V.samplers P).bind fun τ =>
        (iid p V.samples).bind (V.decide τ)) true).toReal := by
  rw [DistAMVerifier.acceptProb]

/-- Public-coin acceptance probabilities are nonnegative. -/
theorem DistAMVerifier.acceptProb_nonneg {s : RoundSpec} (V : DistAMVerifier α s)
    (p : PMF α) (P : ProverStrategy s) : 0 ≤ V.acceptProb p P :=
  ENNReal.toReal_nonneg

/-- Public-coin acceptance probabilities are at most one. -/
theorem DistAMVerifier.acceptProb_le_one {s : RoundSpec} (V : DistAMVerifier α s)
    (p : PMF α) (P : ProverStrategy s) : V.acceptProb p P ≤ 1 :=
  toReal_apply_le_one _ true

scoped grind_pattern DistAMVerifier.acceptProb_nonneg => V.acceptProb p P
scoped grind_pattern DistAMVerifier.acceptProb_le_one => V.acceptProb p P

/-- **Transcript expectation factorization**: the acceptance probability of a public-coin AM
verifier is the expectation over transcripts of its post-interaction tester's acceptance
probability. -/
theorem DistAMVerifier.acceptProb_eq_expect_decide {s : RoundSpec} (V : DistAMVerifier α s)
    (p : PMF α) (P : ProverStrategy s) :
    V.acceptProb p P =
      ∑' τ : Transcript s,
        (runPublicCoin s V.samplers P τ).toReal *
          Cslib.DistributionTesting.acceptProb (V.decide τ) p := by
  rw [V.acceptProb_eq_bind, bind_apply_toReal_tsum]
  refine tsum_congr fun τ => ?_
  rw [Cslib.DistributionTesting.acceptProb_eq]

/-- Finite-sum transcript factorization when `Transcript s` is a `Fintype`. -/
theorem DistAMVerifier.acceptProb_eq_sum_decide {s : RoundSpec} [Fintype (Transcript s)]
    (V : DistAMVerifier α s) (p : PMF α) (P : ProverStrategy s) :
    V.acceptProb p P =
      ∑ τ : Transcript s,
        (runPublicCoin s V.samplers P τ).toReal *
          Cslib.DistributionTesting.acceptProb (V.decide τ) p := by
  rw [V.acceptProb_eq_expect_decide, tsum_fintype]

/-- `IsAMDistIP V P ε c s_prob` states that the public-coin AM verifier `V` is an interactive proof
for distribution property `P` with proximity `ε`, completeness `c`, and soundness `s_prob`
[ChiesaGur2018, Section 3]. -/
structure IsAMDistIP [Fintype α] {s : RoundSpec} (V : DistAMVerifier α s) (P : Set (PMF α))
    (ε c s_prob : ℝ) : Prop where
  /-- Every distribution in `P` has an honest prover accepted with probability at least `c`. -/
  complete : ∀ p ∈ P, ∃ P_hon : ProverStrategy s, c ≤ V.acceptProb p P_hon
  /-- Every distribution `ε`-far from `P` is accepted with probability at most `s_prob` against
  every prover strategy. -/
  sound : ∀ p, FarFrom p P ε → ∀ P_adv : ProverStrategy s, V.acceptProb p P_adv ≤ s_prob

/-- Embed a public-coin AM verifier on finite `α` and `Transcript s` into a general private-coin
`DistVerifier α s`, bundling the public challenges and the post-interaction decision coins into
`Coins`. -/
@[expose] noncomputable def DistAMVerifier.toDistVerifier [Fintype α] {s : RoundSpec}
    [Fintype (Transcript s)] (V : DistAMVerifier α s) : DistVerifier.{u, u} α s where
  samples := V.samples
  Coins := Challenges s × (Transcript s → (Fin V.samples → α) → Bool)
  coins :=
    (sampleChallenges s V.samplers).bind fun ch =>
      (pi fun τ => pi (V.decide τ)).map (ch, ·)
  strategy _ r := DetVerifierStrategy.ofChallenges s r.1
  decide x r τ := r.2 τ x

/-- Embedding a public-coin AM verifier into `DistVerifier` preserves `acceptProb` identically. -/
@[simp, scoped grind =] theorem DistAMVerifier.acceptProb_toDistVerifier_eq [Fintype α]
    {s : RoundSpec} [Fintype (Transcript s)] (V : DistAMVerifier α s)
    (p : PMF α) (P : ProverStrategy s) :
    V.toDistVerifier.acceptProb p P = V.acceptProb p P := by
  rw [DistVerifier.acceptProb_eq_bind, V.acceptProb_eq_bind]
  congr 2
  have hpi (τ : Transcript s) (x : Fin V.samples → α) :
      (pi fun τ' => pi (V.decide τ')).map (fun f => f τ x) = V.decide τ x := by
    have hcomp :
        ((pi fun τ' => pi (V.decide τ')).map (fun f => f τ)).map (fun g => g x) =
          (pi fun τ' => pi (V.decide τ')).map (fun f => f τ x) := by
      rw [PMF.map_comp]
      rfl
    rw [← hcomp, pi_map_eval, pi_map_eval]
  have hinner (x : Fin V.samples → α) :
      V.toDistVerifier.coins.bind (fun r =>
        (runInteraction s P (V.toDistVerifier.strategy x r)).map fun τ =>
          V.toDistVerifier.decide x r τ) =
        (runPublicCoin s V.samplers P).bind fun τ => V.decide τ x := by
    simp only [DistAMVerifier.toDistVerifier, pmf_norm]
    rw [runPublicCoin_eq_bind_sampleChallenges, PMF.bind_bind]
    refine congrArg (sampleChallenges s V.samplers).bind (funext fun ch => ?_)
    have hmap :
        ((pi fun τ => pi (V.decide τ)).bind fun f =>
            (runInteraction s P (DetVerifierStrategy.ofChallenges s ch)).map fun τ => f τ x) =
          (runInteraction s P (DetVerifierStrategy.ofChallenges s ch)).bind fun τ =>
            (pi fun τ' => pi (V.decide τ')).map fun f => f τ x := by
      pmf_swap
    rw [hmap]
    exact congrArg _ (funext fun τ => hpi τ x)
  exact (congrArg (iid p V.samples).bind (funext hinner)).trans (PMF.bind_comm _ _ _)

/-- A public-coin AM verifier satisfies `IsAMDistIP` iff its embedded `DistVerifier` satisfies
`IsDistIP`. -/
theorem isAMDistIP_iff_isDistIP [Fintype α] {s : RoundSpec} [Fintype (Transcript s)]
    (V : DistAMVerifier α s) (P : Set (PMF α)) (ε c s_prob : ℝ) :
    IsAMDistIP V P ε c s_prob ↔ IsDistIP V.toDistVerifier P ε c s_prob :=
  ⟨fun h =>
      ⟨fun p hp => by simpa only [V.acceptProb_toDistVerifier_eq] using h.complete p hp,
      fun p hfar P_adv => by
        simpa only [V.acceptProb_toDistVerifier_eq] using h.sound p hfar P_adv⟩,
    fun h =>
      ⟨fun p hp => by simpa only [← V.acceptProb_toDistVerifier_eq] using h.complete p hp,
      fun p hfar P_adv => by
        simpa only [← V.acceptProb_toDistVerifier_eq] using h.sound p hfar P_adv⟩⟩

/-! ### Bridge to `Cslib.Interactive` for `ProbComp` samplers -/

/-- Translate a `RoundSpec` to a full-message `Cslib.Interactive.Spec`. -/
@[expose, reducible] def RoundSpec.toInteractiveSpec : RoundSpec → Cslib.Interactive.Spec
  | [] => []
  | .prover M :: s => .prover M (.full M) :: RoundSpec.toInteractiveSpec s
  | .verifier Q :: s => .verifier Q :: RoundSpec.toInteractiveSpec s

/-- Convert `PerVerifier F s` to `Cslib.Interactive.Spec.PerChallenge F s.toInteractiveSpec`. -/
@[expose] def PerVerifier.toPerChallenge {F : Type → Type} :
    (s : RoundSpec) → PerVerifier F s → Cslib.Interactive.Spec.PerChallenge F s.toInteractiveSpec
  | [], _ => ()
  | .prover _ :: s, smp => PerVerifier.toPerChallenge s smp
  | .verifier _ :: s, (x, smp) => (x, PerVerifier.toPerChallenge s smp)

/-- Convert a `Cslib.Interactive.Spec.Transcript s.toInteractiveSpec` to a `Transcript s`. -/
@[expose] def Transcript.ofInteractive :
    (s : RoundSpec) → Cslib.Interactive.Spec.Transcript s.toInteractiveSpec → Transcript s
  | [], _ => ()
  | .prover _ :: s, (m, τ) => (m, Transcript.ofInteractive s τ)
  | .verifier _ :: s, (q, τ) => (q, Transcript.ofInteractive s τ)

/-- Convert a plain-model `Cslib.Interactive.ProverStrategy` with arbitrary result type `β` into
a `ProverStrategy` by evaluating its `ProbOracleComp OracleSpec.empty` steps via
`Cslib.Interactive.plainLaw`. -/
@[expose] noncomputable def ProverStrategy.ofInteractive {β : Type} :
    (s : RoundSpec) →
      Cslib.Interactive.ProverStrategy (ProbOracleComp OracleSpec.empty)
        s.toInteractiveSpec β → ProverStrategy s
  | [], _ => ()
  | .prover _ :: s, st =>
      (Cslib.Interactive.plainLaw st).map fun ⟨m, st'⟩ => (m, ProverStrategy.ofInteractive s st')
  | .verifier _ :: s, st => fun q =>
      (Cslib.Interactive.plainLaw (st q)).map (ProverStrategy.ofInteractive s)

/-- Build a `DistAMVerifier` whose public-coin challenges are specified by `ProbComp` samplers. -/
@[expose] noncomputable def DistAMVerifier.ofProbComp {s : RoundSpec} (k : ℕ)
    (samplers : PerVerifier ProbComp s) (decide : Transcript s → (Fin k → α) → PMF Bool) :
    DistAMVerifier α s where
  samples := k
  samplers := PerVerifier.map (fun c => ProbComp.eval c) s samplers
  decide := decide

/-- **Bridge to `Cslib.Interactive.runStrategy`**: in the plain model, the transcript marginal of
`Cslib.Interactive.runStrategy` against `ProbComp` challenge samplers coincides identically with
`runPublicCoin` against the evaluated `PMF` samplers and translated prover strategy. -/
theorem plainLaw_runStrategy_eq_runPublicCoin {β : Type} (s : RoundSpec)
    (smp : PerVerifier ProbComp s)
    (st : Cslib.Interactive.ProverStrategy (ProbOracleComp OracleSpec.empty)
      s.toInteractiveSpec β) :
    (Cslib.Interactive.plainLaw
      (Cslib.Interactive.runStrategy s.toInteractiveSpec
        (PerVerifier.toPerChallenge s smp) st)).map (fun r => Transcript.ofInteractive s r.1) =
      runPublicCoin s (PerVerifier.map (fun c => ProbComp.eval c) s smp)
        (ProverStrategy.ofInteractive s st) := by
  induction s with
  | nil =>
    simp [Cslib.Interactive.runStrategy, Transcript.ofInteractive, ProverStrategy.ofInteractive]
  | cons t s ih =>
    cases t with
    | prover M =>
      simp only [RoundSpec.toInteractiveSpec, PerVerifier.toPerChallenge,
        Cslib.Interactive.runStrategy, Cslib.Interactive.plainLaw_bind,
        Cslib.Interactive.plainLaw_pure, PMF.map_bind, PMF.pure_map, PerVerifier.map,
        ProverStrategy.ofInteractive, runPublicCoin_cons_prover, PMF.bind_map, Function.comp_def,
        Transcript.ofInteractive]
      refine congrArg (Cslib.Interactive.plainLaw st).bind (funext fun ⟨m, st'⟩ => ?_)
      rw [← ih smp st', PMF.map_comp]
      rfl
    | verifier Q =>
      rcases smp with ⟨c, smp'⟩
      simp only [RoundSpec.toInteractiveSpec, PerVerifier.toPerChallenge,
        Cslib.Interactive.runStrategy, Cslib.Interactive.plainLaw_bind,
        Cslib.Interactive.plainLaw_sample, Cslib.Interactive.plainLaw_pure, PMF.map_bind,
        PMF.pure_map, PerVerifier.map, ProverStrategy.ofInteractive, runPublicCoin_cons_verifier,
        PMF.bind_map, Function.comp_def, Transcript.ofInteractive]
      refine congrArg (ProbComp.eval c).bind (funext fun q => ?_)
      refine congrArg (Cslib.Interactive.plainLaw (st q)).bind (funext fun st' => ?_)
      rw [← ih smp' st', PMF.map_comp]
      rfl

/-- Acceptance probability of `DistAMVerifier.ofProbComp` against a `Cslib.Interactive` prover
strategy equals running `Cslib.Interactive.runStrategy` followed by the post-interaction tester. -/
theorem DistAMVerifier.acceptProb_ofProbComp_ofInteractive {β : Type} {s : RoundSpec} (k : ℕ)
    (smp : PerVerifier ProbComp s) (decide : Transcript s → (Fin k → α) → PMF Bool)
    (p : PMF α)
    (st : Cslib.Interactive.ProverStrategy (ProbOracleComp OracleSpec.empty)
      s.toInteractiveSpec β) :
    (DistAMVerifier.ofProbComp k smp decide).acceptProb p (ProverStrategy.ofInteractive s st) =
      (((Cslib.Interactive.plainLaw
        (Cslib.Interactive.runStrategy s.toInteractiveSpec
          (PerVerifier.toPerChallenge s smp) st)).bind fun r =>
          (iid p k).bind (decide (Transcript.ofInteractive s r.1))) true).toReal := by
  rw [DistAMVerifier.acceptProb_eq_bind]
  dsimp only [DistAMVerifier.ofProbComp]
  rw [← plainLaw_runStrategy_eq_runPublicCoin, PMF.bind_map]
  rfl

/-! ### Communication-free sample-only amplification -/

/-- Amplify the post-interaction sample test of a public-coin AM verifier by running `V.decide τ`
independently on `2 * r` sample blocks and taking majority, with zero change to the round
specification `s` or challenge samplers `V.samplers`. -/
@[expose] noncomputable def DistAMVerifier.amplifySamples {s : RoundSpec}
    (V : DistAMVerifier α s) (r : ℕ) : DistAMVerifier α s where
  samples := 2 * r * V.samples
  samplers := V.samplers
  decide τ := majorityRule (V.decide τ) r

/-- **Communication-free soundness amplification**: sample-only majority amplification drives the
sample-check error on every transcript with `acceptProb (V.decide τ) p ≤ δ ≤ 1 / 2` down to
`(4 * δ * (1 - δ)) ^ r`, leaving only the probability of transcripts exceeding `δ`. -/
theorem DistAMVerifier.acceptProb_amplifySamples_le {s : RoundSpec} (V : DistAMVerifier α s)
    (r : ℕ) (p : PMF α) (P : ProverStrategy s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    (V.amplifySamples r).acceptProb p P ≤
      ((runPublicCoin s V.samplers P).toOuterMeasure
        {τ | δ < Cslib.DistributionTesting.acceptProb (V.decide τ) p}).toReal +
      (4 * δ * (1 - δ)) ^ r := by
  have hpow : 0 ≤ (4 * δ * (1 - δ)) ^ r := pow_nonneg (by nlinarith) r
  have hfail := toOuterMeasure_bind_failure_toReal_le (runPublicCoin s V.samplers P)
    (fun τ => (iid p (2 * r * V.samples)).bind ((V.amplifySamples r).decide τ))
    {τ | Cslib.DistributionTesting.acceptProb (V.decide τ) p ≤ δ} {true} hpow
    (fun τ _ hτ => by
      rw [PMF.toOuterMeasure_apply_singleton]
      have h := acceptProb_majorityRule_le (V.decide τ) r p hτ hδ
      rwa [Cslib.DistributionTesting.acceptProb_eq] at h)
  have hcompl :
      {τ : Transcript s | Cslib.DistributionTesting.acceptProb (V.decide τ) p ≤ δ}ᶜ =
        {τ | δ < Cslib.DistributionTesting.acceptProb (V.decide τ) p} := by
    ext τ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hcompl, PMF.toOuterMeasure_apply_singleton] at hfail
  simpa only [DistAMVerifier.acceptProb_eq_bind, DistAMVerifier.amplifySamples] using hfail

/-- **Communication-free completeness amplification**: sample-only majority amplification drives
the sample-check rejection probability on every transcript with `1 - δ ≤ acceptProb (V.decide τ) p`
down to `(4 * δ * (1 - δ)) ^ r`. -/
theorem DistAMVerifier.le_acceptProb_amplifySamples {s : RoundSpec} (V : DistAMVerifier α s)
    (r : ℕ) (p : PMF α) (P : ProverStrategy s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    1 - ((runPublicCoin s V.samplers P).toOuterMeasure
        {τ | Cslib.DistributionTesting.acceptProb (V.decide τ) p < 1 - δ}).toReal -
      (4 * δ * (1 - δ)) ^ r ≤ (V.amplifySamples r).acceptProb p P := by
  have hpow : 0 ≤ (4 * δ * (1 - δ)) ^ r := pow_nonneg (by nlinarith) r
  have hfail := toOuterMeasure_bind_failure_toReal_le (runPublicCoin s V.samplers P)
    (fun τ => (iid p (2 * r * V.samples)).bind ((V.amplifySamples r).decide τ))
    {τ | 1 - δ ≤ Cslib.DistributionTesting.acceptProb (V.decide τ) p} {false} hpow
    (fun τ _ hτ => by
      rw [PMF.toOuterMeasure_apply_singleton]
      have hge := le_acceptProb_majorityRule (V.decide τ) r p hτ hδ
      rw [Cslib.DistributionTesting.acceptProb_eq] at hge
      dsimp only [DistAMVerifier.amplifySamples] at hge ⊢
      have hsum := toReal_true_add_toReal_false
        ((iid p (2 * r * V.samples)).bind (majorityRule (V.decide τ) r))
      linarith)
  have hcompl :
      {τ : Transcript s | 1 - δ ≤ Cslib.DistributionTesting.acceptProb (V.decide τ) p}ᶜ =
        {τ | Cslib.DistributionTesting.acceptProb (V.decide τ) p < 1 - δ} := by
    ext τ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hcompl, PMF.toOuterMeasure_apply_singleton] at hfail
  dsimp only [DistAMVerifier.amplifySamples] at hfail
  have hsum := toReal_true_add_toReal_false
    ((runPublicCoin s V.samplers P).bind fun τ =>
      (iid p (2 * r * V.samples)).bind (majorityRule (V.decide τ) r))
  rw [DistAMVerifier.acceptProb_eq_bind]
  dsimp only [DistAMVerifier.amplifySamples]
  linarith

/-- If every supported transcript has sample acceptance probability at most `δ ≤ 1 / 2`, then
`V.amplifySamples r` has acceptance probability at most `(4 * δ * (1 - δ)) ^ r`. -/
theorem DistAMVerifier.acceptProb_amplifySamples_le_of_forall {s : RoundSpec}
    (V : DistAMVerifier α s) (r : ℕ) (p : PMF α) (P : ProverStrategy s) {δ : ℝ}
    (hδ : δ ≤ 1 / 2)
    (hall : ∀ τ ∈ (runPublicCoin s V.samplers P).support,
      Cslib.DistributionTesting.acceptProb (V.decide τ) p ≤ δ) :
    (V.amplifySamples r).acceptProb p P ≤ (4 * δ * (1 - δ)) ^ r := by
  have hδ0 : 0 ≤ δ := by
    obtain ⟨τ, hτ⟩ := (runPublicCoin s V.samplers P).support_nonempty
    have h0 : 0 ≤ Cslib.DistributionTesting.acceptProb (V.decide τ) p := by
      rw [Cslib.DistributionTesting.acceptProb_eq]
      exact ENNReal.toReal_nonneg
    exact h0.trans (hall τ hτ)
  have hzero : (runPublicCoin s V.samplers P).toOuterMeasure
      {τ | δ < Cslib.DistributionTesting.acceptProb (V.decide τ) p} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro τ hsupp hτ
    exact (not_lt.mpr (hall τ hsupp)) hτ
  have h := V.acceptProb_amplifySamples_le r p P hδ0 hδ
  rw [hzero, ENNReal.toReal_zero, zero_add] at h
  exact h

/-- If every supported transcript has sample acceptance probability at least `1 - δ` (`δ ≤ 1 / 2`),
then `V.amplifySamples r` has acceptance probability at least `1 - (4 * δ * (1 - δ)) ^ r`. -/
theorem DistAMVerifier.le_acceptProb_amplifySamples_of_forall {s : RoundSpec}
    (V : DistAMVerifier α s) (r : ℕ) (p : PMF α) (P : ProverStrategy s) {δ : ℝ}
    (hδ : δ ≤ 1 / 2)
    (hall : ∀ τ ∈ (runPublicCoin s V.samplers P).support,
      1 - δ ≤ Cslib.DistributionTesting.acceptProb (V.decide τ) p) :
    1 - (4 * δ * (1 - δ)) ^ r ≤ (V.amplifySamples r).acceptProb p P := by
  have hδ0 : 0 ≤ δ := by
    obtain ⟨τ, hτ⟩ := (runPublicCoin s V.samplers P).support_nonempty
    have h1 : Cslib.DistributionTesting.acceptProb (V.decide τ) p ≤ 1 := by
      rw [Cslib.DistributionTesting.acceptProb_eq]
      exact toReal_apply_le_one _ true
    linarith [hall τ hτ]
  have hzero : (runPublicCoin s V.samplers P).toOuterMeasure
      {τ | Cslib.DistributionTesting.acceptProb (V.decide τ) p < 1 - δ} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro τ hsupp hτ
    exact (not_lt.mpr (hall τ hsupp)) hτ
  have h := V.le_acceptProb_amplifySamples r p P hδ0 hδ
  rw [hzero, ENNReal.toReal_zero, sub_zero] at h
  exact h

/-! ### Boundary witness -/

/-- Boundary witness: for a 0-sample coin-guessing AM verifier (`samples = 0`), sample-only
amplification `amplifySamples r` with `r = 1` does not eliminate coin-flip soundness error. -/
private example :
    ∃ (V : DistAMVerifier Bool [.verifier Bool, .prover Bool])
      (P : ProverStrategy [.verifier Bool, .prover Bool]),
      V.samples = 0 ∧ (V.amplifySamples 1).acceptProb (PMF.pure false) P = 1 / 2 := by
  let fair : PMF Bool :=
    PMF.ofFintype (fun _ => (1 / 2 : ENNReal)) <| by
      rw [Fintype.sum_bool]
      exact ENNReal.add_halves 1
  let V : DistAMVerifier Bool [.verifier Bool, .prover Bool] :=
    ⟨0, (fair, ()), fun τ _ => PMF.pure (decide (τ.1 = τ.2.1))⟩
  let P : ProverStrategy [.verifier Bool, .prover Bool] :=
    fun _ => PMF.pure (PMF.pure (false, ()))
  refine ⟨V, P, rfl, ?_⟩
  rw [DistAMVerifier.acceptProb_eq_sum_decide]
  have hdec (b : Bool) :
      Cslib.DistributionTesting.acceptProb (majorityRule (V.decide (b, (false, ()))) 1)
        (PMF.pure false) = if b = false then 1 else 0 := by
    rw [Cslib.DistributionTesting.acceptProb_eq, iid_bind_majorityRule]
    cases b <;> simp [V, iid, Finset.filter_nonempty_iff, Fin.exists_fin_two]
  have hrun (b m : Bool) :
      runPublicCoin [.verifier Bool, .prover Bool] V.samplers P (b, (m, ())) =
        if m = false then (1 / 2 : ENNReal) else 0 := by
    rw [runPublicCoin_cons_verifier]
    cases b <;> cases m <;> simp [P, fair, PMF.bind_apply]
  dsimp only [DistAMVerifier.amplifySamples]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, hrun, hdec]
  norm_num

end Cslib.DistributionTesting.Interactive
