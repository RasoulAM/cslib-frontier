/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Block
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StochasticDomination.BernoulliAzuma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error amplification for distribution testers, MA testers, and distribution IPs

This module proves soundness and completeness amplification across all three tiers of the
sample-access distribution testing hierarchy [ChiesaGur2018]:

1. **Standard testers (`IsTester.amplify`)**: running `majorityRule T r` on `2 * r` fresh sample
   blocks boosts any `(2 / 3, 1 / 3)` distribution tester to completeness `1 - (8 / 9) ^ r` and
   soundness `(8 / 9) ^ r`.
2. **MA distribution testers (`MADistVerifier.amplify`, `IsMADistTester.amplify`)**: running
   `majorityRule (M.verify π) r` amplifies error to `(4 * δ * (1 - δ)) ^ r` while keeping the
   exact same proof type `Proof` (zero proof-size blowup).
3. **General private-coin distribution IPs (`DistVerifier.repeatSeq`)**: repeating `V`
   sequentially `m` times with independent fresh sample blocks and verifier coins preserves
   soundness against arbitrary *adaptive* cheating provers whose later-round strategies may depend
   arbitrarily on all earlier transcripts (a standard information-theoretic amplification theorem
   complementing the MA/AM amplification sketches in [ChiesaGur2018, Section 5.2]):
   * With perfect completeness (`c = 1`), AND-repetition (`thresh = m`) preserves completeness `1`
     and drives adaptive soundness down to `s_prob ^ m` (`IsDistIP.repeatSeq_and`).
   * For any gap `s_prob < c_prob` and repetition count `m`, threshold repetition at
     `⌈m * (c_prob + s_prob) / 2⌉₊` drives both completeness and adaptive soundness errors down
     exponentially via the adapted Bernoulli Azuma-Chernoff bounds
     `Cslib.Probability.azuma_bernoulli_upper` and `Cslib.Probability.azuma_bernoulli_lower`
     (`IsDistIP.repeatSeq`).

## Main definitions

* `Cslib.DistributionTesting.Interactive.MADistVerifier.amplify`: proof-preserving majority
  amplification for MA distribution verifiers.
* `Cslib.DistributionTesting.Interactive.repeatSpec`: `m`-fold sequential concatenation of a
  `RoundSpec`.
* `Cslib.DistributionTesting.Interactive.DetVerifierStrategy.repeatSeq`,
  `ProverStrategy.repeatSeq`, `transcriptRepeatSplit`: sequential repetition strategies and
  transcript decomposition.
* `Cslib.DistributionTesting.Interactive.DistVerifier.repeatSeq`: `m`-fold sequential threshold
  repetition of a general private-coin `DistVerifier`.

## Main results

* `Cslib.DistributionTesting.Interactive.IsTester.amplify`: majority amplification for standard
  `Cslib.DistributionTesting.IsTester`.
* `Cslib.DistributionTesting.Interactive.IsMADistTester.amplify`: proof-preserving majority
  amplification for `IsMADistTester`.
* `Cslib.DistributionTesting.Interactive.HasCommBound.repeatSpec`: `m`-fold communication bound.
* `Cslib.DistributionTesting.Interactive.DistVerifier.acceptProb_repeatSeq_all_eq_pow`,
  `acceptProb_repeatSeq_all_le`, `IsDistIP.repeatSeq_and`: exact `s_prob ^ m` adaptive
  AND-repetition for perfect-completeness distribution IPs.
* `Cslib.DistributionTesting.Interactive.DistVerifier.acceptProb_repeatSeq_le_exp`,
  `le_acceptProb_repeatSeq_exp`, `IsDistIP.repeatSeq`: adaptive sequential threshold amplification
  via `Cslib.Probability.azuma_bernoulli_upper` and `azuma_bernoulli_lower`.

## References

* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14][ChiesaGur2018].

Reuses `CslibFrontier.Probability.Azuma`, `CslibFrontier.Probability.IID.Block`,
`CslibFrontier.Probability.StochasticDomination.Adapted`,
`CslibFrontier.Probability.StochasticDomination.BernoulliAzuma`, `CslibFrontier.Probability.PMF`,
`CslibFrontier.Probability.PMF.Event`, and `CslibFrontier.Probability.PMF.EventBind` (authors:
Christian Reitwiessner, Edward Lockhart, Josha Dekker, Devon Tuma, Kexing Ying, Renfei Zhou,
Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability Cslib.Probability.PMF

universe u v

variable {α : Type u}

/-! ### Majority amplification for standard and MA testers -/

/-- **Majority amplification for standard testers**: repeating a `(2 / 3, 1 / 3)` distribution
tester `2 * r` times on fresh sample blocks yields completeness at least `1 - (8 / 9) ^ r` and
soundness at most `(8 / 9) ^ r`. -/
theorem IsTester.amplify [Fintype α] {k : ℕ} {T : (Fin k → α) → PMF Bool} {P : Set (PMF α)}
    {ε : ℝ} (hT : Cslib.DistributionTesting.IsTester T P ε) (r : ℕ) :
    (∀ p ∈ P, 1 - (8 / 9 : ℝ) ^ r ≤ Cslib.DistributionTesting.acceptProb (majorityRule T r) p) ∧
      (∀ p, FarFrom p P ε →
        Cslib.DistributionTesting.acceptProb (majorityRule T r) p ≤ (8 / 9 : ℝ) ^ r) := by
  have hconst : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 := by norm_num
  refine ⟨fun p hp => ?_, fun p hfar => ?_⟩
  · have h1 : 1 - (1 / 3 : ℝ) ≤ Cslib.DistributionTesting.acceptProb T p := by
      linarith [hT.accept p hp]
    simpa only [hconst] using le_acceptProb_majorityRule T r p h1 (by norm_num)
  · simpa only [hconst] using acceptProb_majorityRule_le T r p (hT.reject p hfar) (by norm_num)

/-- Amplify an MA distribution verifier by running `M.verify π` independently on `2 * r` fresh
sample blocks and taking majority, preserving the exact proof type `Proof`. -/
@[expose] noncomputable def MADistVerifier.amplify {Proof : Type}
    (M : MADistVerifier α Proof) (r : ℕ) : MADistVerifier α Proof where
  samples := 2 * r * M.samples
  verify π := majorityRule (M.verify π) r

/-- **Proof-preserving majority amplification for MA testers**: repeating an MA verifier with error
`δ ≤ 1 / 2` across `2 * r` fresh sample blocks drives both errors to `(4 * δ * (1 - δ)) ^ r`
without changing `Proof`. -/
theorem IsMADistTester.amplify [Fintype α] {Proof : Type} {M : MADistVerifier α Proof}
    {P : Set (PMF α)} {ε δ : ℝ} (hM : IsMADistTester M P ε (1 - δ) δ) (hδ : δ ≤ 1 / 2)
    (r : ℕ) :
    IsMADistTester (M.amplify r) P ε (1 - (4 * δ * (1 - δ)) ^ r) ((4 * δ * (1 - δ)) ^ r) where
  complete p hp := by
    obtain ⟨π, hπ⟩ := hM.complete p hp
    rw [MADistVerifier.acceptProb_eq] at hπ
    exact ⟨π, by
      rw [MADistVerifier.acceptProb_eq]
      exact le_acceptProb_majorityRule (M.verify π) r p hπ hδ⟩
  sound p hfar π := by
    have hπ := hM.sound p hfar π
    rw [MADistVerifier.acceptProb_eq] at hπ ⊢
    exact acceptProb_majorityRule_le (M.verify π) r p hπ hδ

/-! ### Sequential repetition of general distribution IPs -/

/-- The `m`-fold sequential concatenation of a round specification `s`. -/
@[expose] def repeatSpec (s : RoundSpec) : ℕ → RoundSpec
  | 0 => []
  | m + 1 => s ++ repeatSpec s m

/-- `repeatSpec s 0 = []`. -/
@[simp, scoped grind =] theorem repeatSpec_zero (s : RoundSpec) : repeatSpec s 0 = [] := rfl

/-- `repeatSpec s (m + 1) = s ++ repeatSpec s m`. -/
@[simp, scoped grind =] theorem repeatSpec_succ (s : RoundSpec) (m : ℕ) :
    repeatSpec s (m + 1) = s ++ repeatSpec s m := rfl

/-- Sequential repetition multiplies prover rounds by `m`. -/
@[simp, scoped grind =] theorem roundCount_repeatSpec (s : RoundSpec) (m : ℕ) :
    roundCount (repeatSpec s m) = m * roundCount s := by
  induction m with
  | zero => simp
  | succ m ih => simp only [repeatSpec_succ, roundCount_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Sequential repetition multiplies total messages by `m`. -/
@[simp, scoped grind =] theorem msgCount_repeatSpec (s : RoundSpec) (m : ℕ) :
    msgCount (repeatSpec s m) = m * msgCount s := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [msgCount, repeatSpec_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Sequential repetition scales communication complexity by `m`. -/
theorem HasCommBound.repeatSpec {s : RoundSpec} {c : ℕ} (h : HasCommBound s c) (m : ℕ) :
    HasCommBound (repeatSpec s m) (m * c) := by
  induction m with
  | zero => simpa using hasCommBound_nil
  | succ m ih =>
    simpa only [repeatSpec_succ, Nat.succ_mul, Nat.add_comm] using h.append ih

/-- Compose `m` independent deterministic verifier strategies sequentially. -/
@[expose] def DetVerifierStrategy.repeatSeq {s : RoundSpec} :
    (m : ℕ) → (Fin m → DetVerifierStrategy s) → DetVerifierStrategy (repeatSpec s m)
  | 0, _ => ()
  | m + 1, vs =>
      (vs 0).append s (repeatSpec s m) fun _ => DetVerifierStrategy.repeatSeq m (Fin.tail vs)

/-- Repeat a single-execution honest prover strategy `P` independently `m` times sequentially. -/
@[expose] noncomputable def ProverStrategy.repeatSeq {s : RoundSpec} :
    (m : ℕ) → ProverStrategy s → ProverStrategy (repeatSpec s m)
  | 0, _ => ()
  | m + 1, P => P.append s (repeatSpec s m) (ProverStrategy.repeatSeq m P)

/-- Split a transcript of `repeatSpec s m` into its `m` individual execution transcripts. -/
@[expose] def transcriptRepeatSplit {s : RoundSpec} :
    (m : ℕ) → Transcript (repeatSpec s m) → Fin m → Transcript s
  | 0, _ => Fin.elim0
  | m + 1, τ =>
      let p := transcriptSplit s (repeatSpec s m) τ
      Fin.cons p.1 (transcriptRepeatSplit m p.2)

/-- Splitting a `0`-fold repeated transcript yields `Fin.elim0`. -/
@[simp, scoped grind =] theorem transcriptRepeatSplit_zero {s : RoundSpec}
    (τ : Transcript (repeatSpec s 0)) :
    transcriptRepeatSplit 0 τ = Fin.elim0 := rfl

/-- Splitting a concatenated `(m + 1)`-fold transcript yields `Fin.cons` of the head and tail. -/
@[simp, scoped grind =] theorem transcriptRepeatSplit_succ_append {s : RoundSpec} (m : ℕ)
    (τ₀ : Transcript s) (τ_rest : Transcript (repeatSpec s m)) :
    transcriptRepeatSplit (m + 1) (transcriptAppend s (repeatSpec s m) τ₀ τ_rest) =
      Fin.cons τ₀ (transcriptRepeatSplit m τ_rest) := by
  simp [transcriptRepeatSplit]

/-- Sequential `m`-fold threshold repetition of a general private-coin verifier `V`: runs `m`
independent copies of `V` in sequence (fresh sample blocks and fresh coins per copy) and accepts
when at least `thresh` copies accept. -/
@[expose] noncomputable def DistVerifier.repeatSeq {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (m thresh : ℕ) : DistVerifier.{u, v} α (repeatSpec s m) where
  samples := m * V.samples
  Coins := Fin m → V.Coins
  coins := iid V.coins m
  strategy x r :=
    DetVerifierStrategy.repeatSeq m fun i =>
      V.strategy (fun j => x (finProdFinEquiv (i, j))) (r i)
  decide x r τ :=
    Decidable.decide (thresh ≤ (Finset.univ.filter fun i : Fin m =>
      V.decide (fun j => x (finProdFinEquiv (i, j))) (r i) (transcriptRepeatSplit m τ i) =
        true).card)

/-! ### Verdict-vector factorization and adapted sequential Markov process -/

/-- Prepend a head transcript to an `m`-fold transcript, typed directly at
`repeatSpec s (m + 1)`. -/
private def transcriptRepeatCons {s : RoundSpec} (m : ℕ) (τ₀ : Transcript s)
    (τ_rest : Transcript (repeatSpec s m)) : Transcript (repeatSpec s (m + 1)) :=
  transcriptAppend s (repeatSpec s m) τ₀ τ_rest

private theorem transcriptRepeatSplit_cons_eq {s : RoundSpec} (m : ℕ) (τ₀ : Transcript s)
    (τ_rest : Transcript (repeatSpec s m)) :
    transcriptRepeatSplit (m + 1) (transcriptRepeatCons m τ₀ τ_rest) =
      Fin.cons τ₀ (transcriptRepeatSplit m τ_rest) :=
  transcriptRepeatSplit_succ_append m τ₀ τ_rest

/-- Execute the first copy of an `(m + 1)`-fold repeated interaction, typed directly at
`repeatSpec s (m + 1)` so tactic rewrites never cross `repeatSpec` unfolding. -/
private noncomputable def runFirstCopy {s : RoundSpec} (m : ℕ)
    (P : ProverStrategy (repeatSpec s (m + 1))) (v₀ : DetVerifierStrategy s) :
    PMF (Transcript s × ProverStrategy (repeatSpec s m)) :=
  runPrefix s (repeatSpec s m) P v₀

private theorem runFirstCopy_map_fst {s : RoundSpec} (m : ℕ)
    (P : ProverStrategy (repeatSpec s (m + 1))) (v₀ : DetVerifierStrategy s) :
    (runFirstCopy m P v₀).map Prod.fst = runInteraction s (P.prefix s (repeatSpec s m)) v₀ :=
  runPrefix_map_fst s (repeatSpec s m) P v₀

private theorem runFirstCopy_repeatSeq {s : RoundSpec} (m : ℕ) (P : ProverStrategy s)
    (v₀ : DetVerifierStrategy s) :
    runFirstCopy m (P.repeatSeq (m + 1)) v₀ = (runInteraction s P v₀).map (·, P.repeatSeq m) :=
  runPrefix_append_prover s (repeatSpec s m) P (P.repeatSeq m) v₀

/-- Exact distribution of the `m` individual Boolean verdicts generated by `V.repeatSeq` against
an arbitrary adaptive prover strategy `P : ProverStrategy (repeatSpec s m)`. -/
private noncomputable def repeatVerdicts {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) : (m : ℕ) → ProverStrategy (repeatSpec s m) → PMF (Fin m → Bool)
  | 0, _ => PMF.pure Fin.elim0
  | m + 1, P =>
      (iid p V.samples).bind fun x₀ =>
        V.coins.bind fun r₀ =>
          (runFirstCopy m P (V.strategy x₀ r₀)).bind fun ⟨τ₀, P_rest⟩ =>
            (repeatVerdicts V p m P_rest).map (Fin.cons (V.decide x₀ r₀ τ₀))

/-- Single-execution Boolean verdict distribution of `V` against `P` on `p`. -/
private noncomputable def oneTrial {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (P : ProverStrategy s) : PMF Bool :=
  (iid p V.samples).bind fun x =>
    V.coins.bind fun r =>
      (runInteraction s P (V.strategy x r)).map fun τ => V.decide x r τ

private theorem oneTrial_apply_true {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (P : ProverStrategy s) :
    ((oneTrial V p P) true).toReal = V.acceptProb p P :=
  (V.acceptProb_eq_bind p P).symm

/-- First-copy verdict and adaptive continuation strategy for `(m + 1)`-fold repetition. -/
private noncomputable def firstRoundOutcome {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (m : ℕ) (P : ProverStrategy (repeatSpec s (m + 1))) :
    PMF (Bool × ProverStrategy (repeatSpec s m)) :=
  (iid p V.samples).bind fun x₀ =>
    V.coins.bind fun r₀ =>
      (runFirstCopy m P (V.strategy x₀ r₀)).map fun ⟨τ₀, P_rest⟩ =>
        (V.decide x₀ r₀ τ₀, P_rest)

private theorem firstRoundOutcome_true_le {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) {s_prob : ℝ} (hs0 : 0 ≤ s_prob)
    (hsound : ∀ P' : ProverStrategy s, V.acceptProb p P' ≤ s_prob) (m : ℕ)
    (P : ProverStrategy (repeatSpec s (m + 1))) :
    (firstRoundOutcome V p m P).toOuterMeasure {q | q.1 = true} ≤ ENNReal.ofReal s_prob := by
  have hfst : (firstRoundOutcome V p m P).map Prod.fst =
      oneTrial V p (P.prefix s (repeatSpec s m)) := by
    simp only [firstRoundOutcome, oneTrial, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (iid p V.samples).bind (funext fun x₀ =>
      congrArg V.coins.bind (funext fun r₀ => ?_))
    rw [← runFirstCopy_map_fst, PMF.map_comp]
    rfl
  have hmarg : (firstRoundOutcome V p m P).toOuterMeasure {q | q.1 = true} =
      oneTrial V p (P.prefix s (repeatSpec s m)) true := by
    rw [← hfst, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmarg]
  refine (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hs0).mpr ?_
  rw [oneTrial_apply_true]
  exact hsound (P.prefix s (repeatSpec s m))

private theorem runInteraction_repeatSeq_succ {s : RoundSpec} (m : ℕ)
    (P : ProverStrategy (repeatSpec s (m + 1)))
    (v₀ : DetVerifierStrategy s) (vs : Fin m → DetVerifierStrategy s) :
    runInteraction (repeatSpec s (m + 1)) P
        (DetVerifierStrategy.repeatSeq (m + 1) (Fin.cons v₀ vs)) =
      (runFirstCopy m P v₀).bind fun ⟨τ₀, P_rest⟩ =>
        (runInteraction (repeatSpec s m) P_rest (DetVerifierStrategy.repeatSeq m vs)).map
          (transcriptRepeatCons m τ₀) :=
  runInteraction_append s (repeatSpec s m) P v₀ (fun _ => DetVerifierStrategy.repeatSeq m vs)

private theorem verdicts_from_blocks {s : RoundSpec} (V : DistVerifier.{u, v} α s) (p : PMF α)
    (m : ℕ) (P : ProverStrategy (repeatSpec s m)) :
    (iid (iid p V.samples) m).bind (fun X =>
      (iid V.coins m).bind fun r =>
        (runInteraction (repeatSpec s m) P
          (DetVerifierStrategy.repeatSeq m fun i => V.strategy (X i) (r i))).map fun τ i =>
            V.decide (X i) (r i) (transcriptRepeatSplit m τ i)) =
      repeatVerdicts V p m P := by
  induction m with
  | zero =>
    simp only [iid, DetVerifierStrategy.repeatSeq, PMF.pure_bind, repeatVerdicts]
    have hrun : runInteraction (repeatSpec s 0) P () =
        PMF.pure (show Transcript (repeatSpec s 0) from ()) :=
      runInteraction_nil P ()
    rw [hrun, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ m ih =>
    simp only [iid, repeatVerdicts, pmf_norm]
    refine congrArg (iid p V.samples).bind (funext fun x₀ => ?_)
    rw [PMF.bind_comm]
    refine congrArg V.coins.bind (funext fun r₀ => ?_)
    have hstep (X_rest : Fin m → Fin V.samples → α) (r_rest : Fin m → V.Coins) :
        (runInteraction (repeatSpec s (m + 1)) P
            (DetVerifierStrategy.repeatSeq (m + 1) fun i =>
              V.strategy ((Fin.cons x₀ X_rest : Fin (m + 1) → _) i)
                ((Fin.cons r₀ r_rest : Fin (m + 1) → _) i))).map (fun τ i =>
              V.decide ((Fin.cons x₀ X_rest : Fin (m + 1) → _) i)
                ((Fin.cons r₀ r_rest : Fin (m + 1) → _) i)
                (transcriptRepeatSplit (m + 1) τ i)) =
          (runFirstCopy m P (V.strategy x₀ r₀)).bind fun ⟨τ₀, P_rest⟩ =>
            ((runInteraction (repeatSpec s m) P_rest
                (DetVerifierStrategy.repeatSeq m fun i =>
                  V.strategy (X_rest i) (r_rest i))).map fun τ_rest i =>
                V.decide (X_rest i) (r_rest i) (transcriptRepeatSplit m τ_rest i)).map
              (Fin.cons (V.decide x₀ r₀ τ₀)) := by
      have hcons :
          (fun i => V.strategy ((Fin.cons x₀ X_rest : Fin (m + 1) → _) i)
              ((Fin.cons r₀ r_rest : Fin (m + 1) → _) i)) =
            Fin.cons (V.strategy x₀ r₀) (fun i => V.strategy (X_rest i) (r_rest i)) :=
        funext fun i => by cases i using Fin.cases <;> rfl
      rw [hcons, runInteraction_repeatSeq_succ, PMF.map_bind]
      refine congrArg (runFirstCopy m P (V.strategy x₀ r₀)).bind (funext fun ⟨τ₀, P_rest⟩ => ?_)
      simp only [PMF.map_comp, Function.comp_def, transcriptRepeatSplit_cons_eq]
      exact congrArg (PMF.map · _) (funext fun _ => funext fun i => by
        cases i using Fin.cases <;> rfl)
    simp_rw [hstep]
    simp_rw [PMF.bind_comm (iid V.coins m)]
    rw [PMF.bind_comm]
    refine congrArg (runFirstCopy m P (V.strategy x₀ r₀)).bind (funext fun ⟨τ₀, P_rest⟩ => ?_)
    simp only [← PMF.map_bind, ih P_rest]

private theorem acceptProb_repeatSeq_eq_repeatVerdicts {s : RoundSpec}
    (V : DistVerifier.{u, v} α s) (m thresh : ℕ) (p : PMF α)
    (P : ProverStrategy (repeatSpec s m)) :
    (V.repeatSeq m thresh).acceptProb p P =
      ((repeatVerdicts V p m P).toOuterMeasure
        {v | thresh ≤ (Finset.univ.filter fun i => v i = true).card}).toReal := by
  rw [DistVerifier.acceptProb_eq_bind]
  dsimp only [DistVerifier.repeatSeq]
  rw [← PMF.toOuterMeasure_apply_singleton,
    show ((iid p (m * V.samples)).bind _) =
        (repeatVerdicts V p m P).map
          (fun v => decide (thresh ≤ (Finset.univ.filter fun i => v i = true).card)) by
      rw [← verdicts_from_blocks V p m P, ← iid_map_block p m V.samples, PMF.map_bind, PMF.bind_map]
      refine congrArg (iid p (m * V.samples)).bind (funext fun x => ?_)
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rfl,
    PMF.toOuterMeasure_map_apply]
  congr 2
  ext v
  simp

/-- Repeating an honest prover `P.repeatSeq m` produces `m` i.i.d. draws of `oneTrial V p P`. -/
private theorem repeatVerdicts_repeatSeq_prover {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) (P : ProverStrategy s) (m : ℕ) :
    repeatVerdicts V p m (P.repeatSeq m) = iid (oneTrial V p P) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [repeatVerdicts, runFirstCopy_repeatSeq, ih, iid, oneTrial, pmf_norm]

/-! ### Exact AND-repetition (`thresh = m`) -/

/-- A Boolean `m`-tuple has at least `m` entries equal to `true` iff every entry is `true`. -/
private theorem setOf_card_filter_true_ge_eq_singleton (m : ℕ) :
    {v : Fin m → Bool | m ≤ (Finset.univ.filter fun i => v i = true).card} = {fun _ => true} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have hcard : (Finset.univ.filter fun i : Fin m => v i = true).card =
        (Finset.univ : Finset (Fin m)).card :=
      le_antisymm (Finset.card_filter_le _ _) (by simpa using h)
    have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    funext i
    have hi : i ∈ Finset.univ.filter fun i : Fin m => v i = true := by
      rw [hall]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · rintro rfl
    simp

/-- For an independently repeated honest prover `P.repeatSeq m`, the AND-repetition
`V.repeatSeq m m` accepts with exact probability `(V.acceptProb p P) ^ m`. -/
theorem DistVerifier.acceptProb_repeatSeq_all_eq_pow {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (m : ℕ) (p : PMF α) (P : ProverStrategy s) :
    (V.repeatSeq m m).acceptProb p (P.repeatSeq m) = (V.acceptProb p P) ^ m := by
  rw [acceptProb_repeatSeq_eq_repeatVerdicts, repeatVerdicts_repeatSeq_prover,
    setOf_card_filter_true_ge_eq_singleton, PMF.toOuterMeasure_apply_singleton, iid_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, oneTrial_apply_true]

/-- **Adaptive AND-repetition soundness**: if every single-execution prover strategy is accepted
with probability at most `s_prob` on `p`, then EVERY adaptive cheating prover strategy on
`V.repeatSeq m m` is accepted with probability at most `s_prob ^ m`. -/
theorem DistVerifier.acceptProb_repeatSeq_all_le {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) {s_prob : ℝ}
    (hsound : ∀ P' : ProverStrategy s, V.acceptProb p P' ≤ s_prob) (m : ℕ)
    (P_adv : ProverStrategy (repeatSpec s m)) :
    (V.repeatSeq m m).acceptProb p P_adv ≤ s_prob ^ m := by
  induction m with
  | zero =>
    rw [acceptProb_repeatSeq_eq_repeatVerdicts]
    simpa only [pow_zero] using toOuterMeasure_toReal_le_one _ _
  | succ m ih =>
    have hs0 : 0 ≤ s_prob :=
      (V.acceptProb_nonneg p (P_adv.prefix s (repeatSpec s m))).trans (hsound _)
    rw [acceptProb_repeatSeq_eq_repeatVerdicts, setOf_card_filter_true_ge_eq_singleton,
      PMF.toOuterMeasure_apply_singleton]
    refine ENNReal.toReal_le_of_le_ofReal (pow_nonneg hs0 (m + 1)) ?_
    have hrep : repeatVerdicts V p (m + 1) P_adv =
        (firstRoundOutcome V p m P_adv).bind fun q =>
          (repeatVerdicts V p m q.2).map (Fin.cons q.1) := by
      simp only [repeatVerdicts, firstRoundOutcome, pmf_norm]
    rw [hrep, ← PMF.toOuterMeasure_apply_singleton, pow_succ', ENNReal.ofReal_mul hs0]
    refine toOuterMeasure_bind_le_mul_ennreal (firstRoundOutcome V p m P_adv)
      (fun q => (repeatVerdicts V p m q.2).map (Fin.cons q.1))
      {q | q.1 = true} {fun _ => true}
      (q₁ := ENNReal.ofReal s_prob) (q₂ := ENNReal.ofReal (s_prob ^ m))
      (firstRoundOutcome_true_le V p hs0 hsound m P_adv) ?_ ?_
    · rintro ⟨b₀, P_rest⟩ _ hb₀
      simp only [Set.mem_ofPred_eq] at hb₀
      subst hb₀
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : Fin.cons true ⁻¹' ({fun _ => true} : Set (Fin (m + 1) → Bool)) =
          {fun _ => true} := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => funext fun i => by simpa using congrFun h i.succ, fun h => by
          subst h
          exact funext fun i => by cases i using Fin.cases <;> rfl⟩
      rw [hpre, ← setOf_card_filter_true_ge_eq_singleton]
      have hih := ih P_rest
      rw [acceptProb_repeatSeq_eq_repeatVerdicts] at hih
      exact (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (pow_nonneg hs0 m)).mpr hih
    · rintro ⟨b₀, P_rest⟩ _ hb₀
      simp only [Set.mem_ofPred_eq, Bool.not_eq_true] at hb₀
      subst hb₀
      rw [PMF.toOuterMeasure_map_apply]
      have hempty : Fin.cons false ⁻¹' ({fun _ => true} : Set (Fin (m + 1) → Bool)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun v hv => by
          have h0 := congrFun (Set.mem_singleton_iff.mp hv) 0
          simp at h0
      rw [hempty, MeasureTheory.measure_empty]

/-- **Perfect-completeness sequential AND-repetition**: when `c = 1`, `m`-fold AND-repetition
preserves completeness `1` and reduces adaptive soundness to `s_prob ^ m`. -/
theorem IsDistIP.repeatSeq_and [Fintype α] {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P : Set (PMF α)} {ε s_prob : ℝ} (h : IsDistIP V P ε 1 s_prob) (m : ℕ) :
    IsDistIP (V.repeatSeq m m) P ε 1 (s_prob ^ m) where
  complete p hp := by
    obtain ⟨P_hon, hP⟩ := h.complete p hp
    have h1 : V.acceptProb p P_hon = 1 := le_antisymm (V.acceptProb_le_one p P_hon) hP
    refine ⟨P_hon.repeatSeq m, ?_⟩
    rw [V.acceptProb_repeatSeq_all_eq_pow, h1, one_pow]
  sound p hfar P_adv := V.acceptProb_repeatSeq_all_le p (h.sound p hfar) m P_adv

/-! ### Adaptive threshold repetition via `azuma_bernoulli_upper` and `azuma_bernoulli_lower` -/

/-- Transition kernel of a time-homogeneous Markov chain cast as a `seqProcess` step function. -/
private def markovStep {S : Type*} (s₀ : S) (T : S → PMF S) : ∀ t : ℕ, (Fin t → S) → PMF S
  | 0, _ => T s₀
  | t + 1, h => T (h (Fin.last t))

private theorem seqProcess_markovStep_succ {S : Type*} (T : S → PMF S) :
    ∀ (n : ℕ) (s₀ : S),
      seqProcess (markovStep s₀ T) (n + 1) =
        (T s₀).bind fun a => (seqProcess (markovStep a T) n).map (Fin.cons a)
  | 0, s₀ => by
    simp only [seqProcess, markovStep, PMF.pure_bind, PMF.pure_map]
    refine congrArg (PMF.map · _) (funext fun a => funext fun i => ?_)
    fin_cases i
    rfl
  | n + 1, s₀ => by
    rw [seqProcess, seqProcess_markovStep_succ T n s₀, PMF.bind_bind]
    refine congrArg (T s₀).bind (funext fun a => ?_)
    simp only [PMF.bind_map, Function.comp_def, seqProcess, PMF.map_bind]
    refine congrArg (seqProcess (markovStep a T) n).bind (funext fun h => ?_)
    have hstep : markovStep s₀ T (n + 1) (Fin.cons a h) = markovStep a T n h := by
      cases n with
      | zero => rfl
      | succ k =>
        simp only [markovStep]
        rfl
    rw [hstep, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun x => funext fun i => ?_)
    cases i using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast j =>
      rw [Fin.snoc_castSucc]
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => simp [Fin.snoc_castSucc]

/-- Remaining-copy state `(k, (b, P))` bundling the last repetition verdict `b` with the prover's
continuation strategy `P : ProverStrategy (repeatSpec s k)`. -/
private abbrev RepeatState (s : RoundSpec) : Type :=
  Σ k : ℕ, Bool × ProverStrategy (repeatSpec s k)

/-- One sequential repetition transition on `RepeatState s`, decrementing `k + 1` to `k`. -/
private noncomputable def repeatStepOne {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) : RepeatState s → PMF (RepeatState s)
  | ⟨0, _⟩ => PMF.pure ⟨0, (false, ())⟩
  | ⟨k + 1, (_, P)⟩ => (firstRoundOutcome V p k P).map fun q => ⟨k, q⟩

private theorem seqProcess_repeatStepOne_map_verdict {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (p : PMF α) :
    ∀ (m : ℕ) (b₀ : Bool) (P₀ : ProverStrategy (repeatSpec s m)),
      (seqProcess (markovStep ⟨m, (b₀, P₀)⟩ (repeatStepOne V p)) m).map (fun h i => (h i).2.1) =
        repeatVerdicts V p m P₀
  | 0, b₀, P₀ => by
    simp only [seqProcess, PMF.pure_map, repeatVerdicts]
    exact congrArg PMF.pure (funext fun i => i.elim0)
  | m + 1, b₀, P₀ => by
    rw [seqProcess_markovStep_succ, PMF.map_bind]
    simp only [repeatStepOne, firstRoundOutcome, repeatVerdicts, pmf_norm]
    refine congrArg (iid p V.samples).bind (funext fun x₀ =>
      congrArg V.coins.bind (funext fun r₀ =>
        congrArg (runFirstCopy m P₀ (V.strategy x₀ r₀)).bind
          (funext fun ⟨τ₀, P_rest⟩ => ?_)))
    rw [← seqProcess_repeatStepOne_map_verdict V p m (V.decide x₀ r₀ τ₀) P_rest, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun h => funext fun i => ?_)
    cases i using Fin.cases <;> rfl

private theorem repeatStepOne_true_le {s : RoundSpec} (V : DistVerifier.{u, v} α s) (p : PMF α)
    {s_prob : ℝ} (hs0 : 0 ≤ s_prob)
    (hsound : ∀ P' : ProverStrategy s, V.acceptProb p P' ≤ s_prob) (st : RepeatState s) :
    ((repeatStepOne V p st).toOuterMeasure {st' | st'.2.1 = true}).toReal ≤ s_prob := by
  rcases st with ⟨_ | k, ⟨b, P⟩⟩
  · simp [repeatStepOne, PMF.toOuterMeasure_pure_apply, hs0]
  · rw [repeatStepOne, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_le_of_le_ofReal hs0 (firstRoundOutcome_true_le V p hs0 hsound k P)

/-- **Adaptive sequential soundness tail** via `Cslib.Probability.azuma_bernoulli_upper`: if every
single-execution prover is accepted with probability at most `s_prob` on `p`, then for every
adaptive cheating prover `P_adv` and every `Δ > 0` with `m * s_prob + Δ ≤ thresh`,
`V.repeatSeq m thresh` accepts with probability at most
`exp (-(Δ ^ 2 / (2 * (m * s_prob) + 2 * Δ)))`. -/
theorem DistVerifier.acceptProb_repeatSeq_le_exp {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (m thresh : ℕ) (p : PMF α) {s_prob Δ : ℝ} (hΔ : 0 < Δ)
    (hthresh : (m : ℝ) * s_prob + Δ ≤ thresh)
    (hsound : ∀ P' : ProverStrategy s, V.acceptProb p P' ≤ s_prob)
    (P_adv : ProverStrategy (repeatSpec s m)) :
    (V.repeatSeq m thresh).acceptProb p P_adv ≤
      Real.exp (-(Δ ^ 2 / (2 * ((m : ℝ) * s_prob) + 2 * Δ))) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.cast_zero, zero_mul, zero_add] at hthresh
    have hpos : 0 < thresh := Nat.cast_pos.mp (hΔ.trans_le hthresh)
    rw [acceptProb_repeatSeq_eq_repeatVerdicts]
    have hempty : {v : Fin 0 → Bool | thresh ≤ (Finset.univ.filter fun i => v i = true).card} =
        ∅ := Set.eq_empty_of_forall_notMem fun v hv => by
      simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.card_empty] at hv
      omega
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hs0 : 0 ≤ s_prob := by
      rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨k, rfl⟩
      exact (V.acceptProb_nonneg p (P_adv.prefix s (repeatSpec s k))).trans (hsound _)
    rw [acceptProb_repeatSeq_eq_repeatVerdicts,
      ← seqProcess_repeatStepOne_map_verdict V p m false P_adv, PMF.toOuterMeasure_map_apply]
    let step := markovStep (⟨m, (false, P_adv)⟩ : RepeatState s) (repeatStepOne V p)
    let E : ∀ t : ℕ, (Fin t → RepeatState s) → Set (RepeatState s) :=
      fun _ _ => {st | st.2.1 = true}
    have hsub :
        (fun h : Fin m → RepeatState s => fun i => (h i).2.1) ⁻¹'
          {v | thresh ≤ (Finset.univ.filter fun i => v i = true).card} ⊆
        {h | (m : ℝ) * s_prob + Δ ≤ (seqCount E m h : ℝ)} := by
      intro h hh
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hh ⊢
      have hcnt : seqCount E m h =
          (Finset.univ.filter fun i : Fin m => (h i).2.1 = true).card := by
        simp only [seqCount, E, Set.mem_ofPred_eq, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : (h i).2.1 = true <;> simp [hi]
      rw [hcnt]
      have hcast : (thresh : ℝ) ≤
          ((Finset.univ.filter fun i : Fin m => (h i).2.1 = true).card : ℝ) :=
        Nat.cast_le.mpr hh
      linarith
    have haz := azuma_bernoulli_upper step E (fun _ => s_prob) m (fun _ _ => hs0)
      (fun t _ h _ => by
        cases t with
        | zero => exact repeatStepOne_true_le V p hs0 hsound _
        | succ t' => exact repeatStepOne_true_le V p hs0 hsound _) hΔ
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at haz
    exact (toOuterMeasure_toReal_mono (seqProcess step m) hsub).trans haz

/-- **Sequential completeness tail** via `Cslib.Probability.azuma_bernoulli_lower`: if an honest
prover `P_hon` is accepted with probability at least `c_prob`, then for every `Δ > 0` with
`∀ k : ℕ, k < thresh → (k : ℝ) ≤ m * c_prob - Δ`, the repeated honest prover `P_hon.repeatSeq m`
is accepted by `V.repeatSeq m thresh` with probability at least
`1 - exp (-(Δ ^ 2 / (2 * (m * (1 - c_prob)) + 2 * Δ)))`. -/
theorem DistVerifier.le_acceptProb_repeatSeq_exp {s : RoundSpec} (V : DistVerifier.{u, v} α s)
    (m thresh : ℕ) (p : PMF α) {c_prob Δ : ℝ} (hΔ : 0 < Δ)
    (hthresh : ∀ k : ℕ, k < thresh → (k : ℝ) ≤ (m : ℝ) * c_prob - Δ)
    (P_hon : ProverStrategy s) (hcomp : c_prob ≤ V.acceptProb p P_hon) :
    1 - Real.exp (-(Δ ^ 2 / (2 * ((m : ℝ) * (1 - c_prob)) + 2 * Δ))) ≤
      (V.repeatSeq m thresh).acceptProb p (P_hon.repeatSeq m) := by
  have hc1 : c_prob ≤ 1 := hcomp.trans (V.acceptProb_le_one p P_hon)
  rw [acceptProb_repeatSeq_eq_repeatVerdicts, repeatVerdicts_repeatSeq_prover, iid_eq_seqProcess]
  let step : ∀ t : ℕ, (Fin t → Bool) → PMF Bool := fun _ _ => oneTrial V p P_hon
  let E : ∀ t : ℕ, (Fin t → Bool) → Set Bool := fun _ _ => {true}
  let A : Set (Fin m → Bool) := {v | thresh ≤ (Finset.univ.filter fun i => v i = true).card}
  have hsub : Aᶜ ⊆ {h | (seqCount E m h : ℝ) ≤ (m : ℝ) * c_prob - Δ} := by
    intro h hh
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hh ⊢
    have hcnt : seqCount E m h = (Finset.univ.filter fun i : Fin m => h i = true).card := by
      simp only [seqCount, E, Set.mem_singleton_iff, Finset.card_filter]
    rw [hcnt]
    exact hthresh _ hh
  have haz := azuma_bernoulli_lower step E (fun _ => c_prob) m (fun _ _ => hc1)
    (fun _ _ _ _ => by
      simpa only [step, E, PMF.toOuterMeasure_apply_singleton, oneTrial_apply_true] using hcomp) hΔ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at haz
  have hden : (m : ℝ) - (m : ℝ) * c_prob = (m : ℝ) * (1 - c_prob) := by ring
  rw [hden] at haz
  have hfail := (toOuterMeasure_toReal_mono (seqProcess step m) hsub).trans haz
  linarith [toOuterMeasure_toReal_add_compl (seqProcess step m) A]

/-- **Adaptive sequential amplification for general distribution IPs**: given any gap
`s_prob < c_prob` and repetition count `m`, sequential repetition at threshold
`⌈m * (c_prob + s_prob) / 2⌉₊` achieves completeness at least
`1 - exp (-(m * (c_prob - s_prob) ^ 2 / (4 * (2 - c_prob - s_prob))))` and adaptive soundness at
most `exp (-(m * (c_prob - s_prob) ^ 2 / (4 * (c_prob + s_prob))))`. -/
theorem IsDistIP.repeatSeq [Fintype α] {s : RoundSpec} {V : DistVerifier.{u, v} α s}
    {P : Set (PMF α)} {ε c_prob s_prob : ℝ} (h : IsDistIP V P ε c_prob s_prob)
    (hgap : s_prob < c_prob) (m : ℕ) :
    IsDistIP (V.repeatSeq m ⌈(m : ℝ) * ((c_prob + s_prob) / 2)⌉₊) P ε
      (1 - Real.exp (-((m : ℝ) * (c_prob - s_prob) ^ 2 / (4 * (2 - c_prob - s_prob)))))
      (Real.exp (-((m : ℝ) * (c_prob - s_prob) ^ 2 / (4 * (c_prob + s_prob))))) := by
  rcases m with _ | k
  · refine ⟨fun p _ => ⟨(), ?_⟩, fun p _ P_adv => ?_⟩
    · simpa using (V.repeatSeq 0 0).acceptProb_nonneg p ()
    · simpa using (V.repeatSeq 0 0).acceptProb_le_one p P_adv
  · have hmR : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    let Δ : ℝ := ((k + 1 : ℕ) : ℝ) * (c_prob - s_prob) / 2
    have hΔ : 0 < Δ := by
      have : 0 < c_prob - s_prob := sub_pos.mpr hgap
      positivity
    have hmid : ((k + 1 : ℕ) : ℝ) * s_prob + Δ =
        ((k + 1 : ℕ) : ℝ) * ((c_prob + s_prob) / 2) := by ring
    have hmid_c : ((k + 1 : ℕ) : ℝ) * c_prob - Δ =
        ((k + 1 : ℕ) : ℝ) * ((c_prob + s_prob) / 2) := by ring
    refine ⟨fun p hp => ?_, fun p hfar P_adv => ?_⟩
    · obtain ⟨P_hon, hP⟩ := h.complete p hp
      have hc1 : c_prob ≤ 1 := hP.trans (V.acceptProb_le_one p P_hon)
      have hlow := V.le_acceptProb_repeatSeq_exp (k + 1)
        ⌈((k + 1 : ℕ) : ℝ) * ((c_prob + s_prob) / 2)⌉₊ p hΔ
        (fun j hj => hmid_c.symm ▸ (Nat.lt_ceil.mp hj).le) P_hon hP
      have hexp : Δ ^ 2 / (2 * (((k + 1 : ℕ) : ℝ) * (1 - c_prob)) + 2 * Δ) =
          ((k + 1 : ℕ) : ℝ) * (c_prob - s_prob) ^ 2 / (4 * (2 - c_prob - s_prob)) := by
        have hpos : (2 - c_prob - s_prob : ℝ) ≠ 0 := by linarith
        field_simp [Δ, hmR.ne', hpos]
        ring
      exact ⟨P_hon.repeatSeq (k + 1), hexp ▸ hlow⟩
    · have hs0 : 0 ≤ s_prob :=
        (V.acceptProb_nonneg p (P_adv.prefix s (repeatSpec s k))).trans (h.sound p hfar _)
      have hup := V.acceptProb_repeatSeq_le_exp (k + 1)
        ⌈((k + 1 : ℕ) : ℝ) * ((c_prob + s_prob) / 2)⌉₊ p hΔ
        (hmid.symm ▸ Nat.le_ceil _) (h.sound p hfar) P_adv
      have hexp : Δ ^ 2 / (2 * (((k + 1 : ℕ) : ℝ) * s_prob) + 2 * Δ) =
          ((k + 1 : ℕ) : ℝ) * (c_prob - s_prob) ^ 2 / (4 * (c_prob + s_prob)) := by
        have hpos : (c_prob + s_prob : ℝ) ≠ 0 := by linarith
        field_simp [Δ, hmR.ne', hpos]
        ring
      exact hexp ▸ hup

/-! ### Non-vacuity and concrete-parameter witness -/

/-- Concrete-parameter witness: applying `IsDistIP.repeatSeq_and` to a 1-sample verifier testing
`{PMF.pure true}` at `ε = 1 / 2` boosts `(c = 1, s = 1 / 2)` to `(c = 1, s = 1 / 8)` in `3`
repetitions. -/
private example :
    ∃ V : DistVerifier.{0, 0} Bool [],
      (V.repeatSeq 3 3).samples = 3 ∧
        IsDistIP (V.repeatSeq 3 3) {PMF.pure true} (1 / 2) 1 (1 / 8) := by
  let V : DistVerifier.{0, 0} Bool [] :=
    ⟨1, Unit, PMF.pure (), fun _ _ => (), fun x _ _ => x 0⟩
  have hacc (p : PMF Bool) : V.acceptProb p () = (p true).toReal := by
    rw [V.acceptProb_eq_bind]
    simp [V, iid]
  have hbase : IsDistIP V {PMF.pure true} (1 / 2) 1 (1 / 2) := by
    refine ⟨fun p hp => ⟨(), ?_⟩, fun p hfar _ => ?_⟩
    · rcases Set.mem_singleton_iff.mp hp with rfl
      rw [hacc]
      simp
    · have hdist : 1 / 2 ≤ dist p (PMF.pure true) := hfar (PMF.pure true) rfl
      have hd : dist p (PMF.pure true) = 1 - (p true).toReal := by
        rw [dist_eq, Fintype.sum_bool, PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ (by decide),
          ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonpos (sub_nonpos.mpr (toReal_apply_le_one p true))]
        linarith [toReal_true_add_toReal_false p]
      linarith [hacc p]
  exact ⟨V, rfl, by
    simpa only [show ((1 / 2 : ℝ) ^ 3) = 1 / 8 by norm_num] using hbase.repeatSeq_and 3⟩

end Cslib.DistributionTesting.Interactive
