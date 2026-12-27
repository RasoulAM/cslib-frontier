/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sequential
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security and Attacks for Interactive Sigma Protocols

Resource-indexed concrete HVZK (`Game.IndistinguishableWithin`), concrete-to-asymptotic bridges,
and sharp challenge-guessing and honest-prover bounds on `SigmaProtocol.soundGame` for
`CslibFrontier/Crypto/Protocols/SigmaProtocol/Interactive.lean`:

1. **Concrete HVZK bounds and breaks**: `interactiveHVZKRealGame` vs. `interactiveHVZKSimGame`
   achieves `Game.IndistinguishableWithin` with error `ε` over arbitrary `{Within}`
   (`indistinguishableWithin_interactiveHVZK_of_hvzk`). For indexed protocol families,
   `interactiveWordHVZKRealGame` vs. `interactiveWordHVZKSimGame` lifts
   `Interactive.SimulatorRealizedBy` (`EfficientSpecialHVZK.efficientHVZK`) to
   `Game.IndistinguishableWithin` and bridges to asymptotic `Game.Indistinguishable`
   (`indistinguishable_interactiveWordHVZK_of_negligible`). Conversely,
   `interactiveAcceptDistinguisher` separates any rejecting simulator from a complete protocol with
   advantage `1` (`advantage_interactiveHVZK_accept_rejecting_sim_eq_one`).
2. **Sharp `1 / |C|` vs. `= 1` attacks on `P.soundGame` and asymptotic bridge**: complementing
   `SpecialSoundness.succWithin_soundGame` on `y ∉ Interactive.language (Function.swap R)`
   (bridging to asymptotic `Game.Indistinguishable` in
   `indistinguishable_interactiveSoundGame_of_negligible` when
   `(Fintype.card (CF (idx n)) : ℝ≥0)⁻¹` is negligible), `interactiveFixedProver` and
   `interactiveSimGuessProver` achieve exact probability `(Fintype.card C : ℝ≥0)⁻¹`
   (`succProbability_soundGame_fixedProver_of_specialSoundness`,
   `succProbability_soundGame_simGuessProver`), while `P.toInteractiveProver` adapted to `Unit`
   achieves exact probability `1` (`succProbability_soundGame_honest`).

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.interactiveHVZKRealGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveHVZKSimGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveWordHVZKRealGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveWordHVZKSimGame`: concrete interactive HVZK
  games on transcripts and encoded transcripts.
* `Cslib.Crypto.Protocols.SigmaProtocol.interactiveAcceptDistinguisher`: explicit transcript-
  acceptance distinguisher for HVZK breaks.
* `Cslib.Crypto.Protocols.SigmaProtocol.interactiveFixedProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.interactiveSimGuessProver`: explicit `1 / |C|`
  challenge-guessing cheating provers for `P.soundGame`.
* `Cslib.Crypto.Protocols.SigmaProtocol.indexedInteractiveSoundGame`: indexed soundness experiment
  wrapping `P.soundGame`.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_interactiveHVZK_of_hvzk`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_interactiveWordHVZK`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishable_interactiveWordHVZK_of_negligible`:
  concrete interactive HVZK transfers and asymptotic bridge.
* `Cslib.Crypto.Protocols.SigmaProtocol.succProbability_interactiveHVZKRealGame_accept_eq_one`,
  `Cslib.Crypto.Protocols.SigmaProtocol.advantage_interactiveHVZK_accept_rejecting_sim_eq_one`:
  advantage-`1` concrete HVZK separation against rejecting simulators.
* `Cslib.Crypto.Protocols.SigmaProtocol.succProbability_soundGame_fixedProver_of_specialSoundness`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succProbability_soundGame_simGuessProver`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succProbability_soundGame_honest`: exact
  `(Fintype.card C : ℝ≥0)⁻¹` cheating-prover and `= 1` honest-prover bounds on `P.soundGame`.
* `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishable_interactiveSoundGame_of_negligible`:
  concrete-to-asymptotic interactive soundness bridge via
  `SpecialSoundness.succWithin_soundGame`.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Interactive Spec Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section InteractiveHVZK

variable {X Y T C Z : Type} (P : SigmaProtocol X Y T C Z) [Fintype C] [Nonempty C]

/-- Real interactive transcript distinguishing game for `P.toInteractiveReduction sampleCommit`
on `(y, x)`. -/
@[expose] noncomputable def interactiveHVZKRealGame
    (sampleCommit : X → Y → ProbComp (T × P.State)) (y : Y) (x : X)
    (D : Transcript P.interactiveSpec → ProbComp Bool) (_n : ℕ) : Game := do
  let exec ← World.plain.eval ((P.toInteractiveReduction sampleCommit).run y x)
  ProbComp.eval (D exec.transcript)

/-- Simulated interactive transcript distinguishing game for `P.interactiveSim simComp y`. -/
@[expose] noncomputable def interactiveHVZKSimGame
    (simComp : Y → C → ProbComp (T × Z)) (y : Y)
    (D : Transcript P.interactiveSpec → ProbComp Bool) (_n : ℕ) : Game := do
  let τ ← ProbComp.eval (P.interactiveSim simComp y)
  ProbComp.eval (D τ)

private theorem interactiveHVZKRealGame_eq_bind
    (sampleCommit : X → Y → ProbComp (T × P.State)) (y : Y) (x : X)
    (D : Transcript P.interactiveSpec → ProbComp Bool) (n : ℕ) :
    P.interactiveHVZKRealGame sampleCommit y x D n =
      ((World.plain.eval ((P.toInteractiveReduction sampleCommit).run y x)).map
        Execution.transcript).bind
        fun τ => ProbComp.eval (D τ) := by
  simp only [interactiveHVZKRealGame, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]

variable {P}

/-- **Concrete HVZK transfer from `Reduction.HVZK`**: over any `{Resource}` and `{Within}`,
`ε`-HVZK transfers to `Game.IndistinguishableWithin` with error `ε`. -/
theorem indistinguishableWithin_interactiveHVZK_of_hvzk {R : X → Y → Prop}
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    {simComp : Y → C → ProbComp (T × Z)} {ε : ℝ≥0}
    (hzk : (P.toInteractiveReduction sampleCommit).HVZK (Function.swap R)
      (P.interactiveSim simComp) ε)
    {x : X} {y : Y} (hxy : R x y) {Resource : Type*}
    (Within : ℕ → Resource → (Transcript P.interactiveSpec → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (P.interactiveHVZKRealGame sampleCommit y x)
      (P.interactiveHVZKSimGame simComp y) Within (fun _ _ => ε) := by
  intro n _ D _
  rw [P.interactiveHVZKRealGame_eq_bind sampleCommit y x D n]
  exact Game.advantage_bind_le_of_closeTo (hzk y x hxy) fun τ => ProbComp.eval (D τ)

section Distinguishers

variable (P)

/-- Deterministic transcript-acceptance distinguisher testing `P.verify` on the transcript
projections. -/
@[expose] def interactiveAcceptDistinguisher (y : Y)
    (τ : Transcript P.interactiveSpec) : ProbComp Bool :=
  pure (P.verify y (P.commitOfTranscript τ) (P.challengeOfTranscript τ) (P.responseOfTranscript τ))

variable {P}

/-- On a complete protocol with realized commitments and valid witness `(x, y)`,
`P.interactiveAcceptDistinguisher y` accepts honest transcripts with probability `1`. -/
theorem succProbability_interactiveHVZKRealGame_accept_eq_one {R : X → Y → Prop}
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    (h : P.Complete R) (hcommit : P.CommitRealizedBy sampleCommit)
    {x : X} {y : Y} (hxy : R x y) (n : ℕ) :
    Game.succProbability (P.interactiveHVZKRealGame sampleCommit y x
      (P.interactiveAcceptDistinguisher y) n) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [P.interactiveHVZKRealGame_eq_bind,
    P.map_transcript_eval_toInteractiveReduction_run hcommit, interactiveAcceptDistinguisher] with
    ⟨_, ⟨⟨t, c, z⟩, htcz, rfl⟩, rfl⟩
  have hacc : P.verify y t c z = true := h.accepts_of_mem_support_conversation hxy htcz
  simp [hacc, commitOfTranscript, challengeOfTranscript, responseOfTranscript,
    transcriptOfConversation]

/-- If `simComp y c` always emits rejecting transcripts for every `c`, then
`P.interactiveAcceptDistinguisher y` separates real from simulated transcripts with exact
distinguishing advantage `1`. -/
theorem advantage_interactiveHVZK_accept_rejecting_sim_eq_one {R : X → Y → Prop}
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    {simComp : Y → C → ProbComp (T × Z)}
    (h : P.Complete R) (hcommit : P.CommitRealizedBy sampleCommit)
    {x : X} {y : Y} (hxy : R x y)
    (hrej : ∀ c, ∀ tz ∈ (ProbComp.eval (simComp y c)).support, ¬ P.Accepts y tz.1 c tz.2)
    (n : ℕ) :
    Game.advantage
        (P.interactiveHVZKRealGame sampleCommit y x (P.interactiveAcceptDistinguisher y) n)
        (P.interactiveHVZKSimGame simComp y (P.interactiveAcceptDistinguisher y) n) =
      1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_)
    (fun b hb => ?_)
  · simpa [Game.succProbability_eq_one_iff.mp
      (P.succProbability_interactiveHVZKRealGame_accept_eq_one h hcommit hxy n)] using hb
  · supp_cases hb [interactiveHVZKSimGame, P.eval_interactiveSim, interactiveAcceptDistinguisher]
      with ⟨_, ⟨c, tz, htz, rfl⟩, rfl⟩
    have hno : P.verify y tz.1 c tz.2 = false := Bool.eq_false_iff.mpr (hrej c tz htz)
    simp [hno]

end Distinguishers

end InteractiveHVZK

section WordFamilyHVZK

variable {I : Type} {XF YF TF CF ZF : I → Type}
  (PF : ∀ i, SigmaProtocol (XF i) (YF i) (TF i) (CF i) (ZF i))
  [∀ i, Fintype (CF i)] [∀ i, Nonempty (CF i)]

/-- Word-level real interactive HVZK game for an indexed protocol family at parameter sequence
`idx : ℕ → I` with valid witness-statement pair `(relX n, relY n)`. -/
@[expose] noncomputable def interactiveWordHVZKRealGame
    (enc : Encoding I YF TF CF ZF)
    (sampleCommit : ∀ i, XF i → YF i → ProbComp (TF i × (PF i).State))
    (idx : ℕ → I) (relX : ∀ n, XF (idx n)) (relY : ∀ n, YF (idx n))
    (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game := do
  let exec ← World.plain.eval
    (((PF (idx n)).toInteractiveReduction (sampleCommit (idx n))).run (relY n) (relX n))
  ProbComp.eval (D n ((enc.toInteractiveEncoding PF).transcript (idx n) exec.transcript))

/-- Word-level simulated interactive HVZK game invoking `simWord : I × List Bool → ProbComp (List
Bool)` on `(idx n, enc.statement (idx n) (relY n))`. -/
@[expose] noncomputable def interactiveWordHVZKSimGame
    (enc : Encoding I YF TF CF ZF)
    (simWord : I × List Bool → ProbComp (List Bool))
    (idx : ℕ → I) (relY : ∀ n, YF (idx n))
    (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game := do
  let w ← ProbComp.eval (simWord (idx n, (enc.toInteractiveEncoding PF).statement (idx n) (relY n)))
  ProbComp.eval (D n w)

/-- **Concrete word-level HVZK transfer**: `HVZK` and `Interactive.SimulatorRealizedBy` (as
supplied by `EfficientHVZK`, without requiring `IsPPTOn`) on an indexed protocol family yield
`Game.IndistinguishableWithin` between encoded honest and simulated interactive transcripts with
error `fun n _ => εBound n` over arbitrary `{Within}`. -/
theorem indistinguishableWithin_interactiveWordHVZK
    {RF : ∀ i, XF i → YF i → Prop} {enc : Encoding I YF TF CF ZF}
    {sampleCommit : ∀ i, XF i → YF i → ProbComp (TF i × (PF i).State)}
    {Sim : ∀ i, YF i → ProbComp (Transcript (PF i).interactiveSpec)}
    {simWord : I × List Bool → ProbComp (List Bool)}
    {ε δ : I → ℝ≥0∞} {εBound : ℕ → ℝ≥0}
    (hzk : ∀ i, ((PF i).toInteractiveReduction (sampleCommit i)).HVZK (Function.swap (RF i))
      (Sim i) (ε i))
    (hreal : Interactive.SimulatorRealizedBy (enc.toInteractiveEncoding PF) Sim simWord δ)
    (idx : ℕ → I) (relX : ∀ n, XF (idx n)) (relY : ∀ n, YF (idx n))
    (hrel : ∀ n, RF (idx n) (relX n) (relY n))
    (hbound : ∀ n, ε (idx n) + δ (idx n) ≤ εBound n)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (interactiveWordHVZKRealGame PF enc sampleCommit idx relX relY)
      (interactiveWordHVZKSimGame PF enc simWord idx relY) Within (fun n _ => εBound n) := by
  intro n _ D _
  have hclose := (Interactive.SimulatorRealizedBy.closeTo_run hzk hreal (hrel n)).mono (hbound n)
  have hreal_eq :
      interactiveWordHVZKRealGame PF enc sampleCommit idx relX relY D n =
        (((World.plain.eval (((PF (idx n)).toInteractiveReduction (sampleCommit (idx n))).run
            (relY n) (relX n))).map Execution.transcript).map
          ((enc.toInteractiveEncoding PF).transcript (idx n))).bind
          fun w => ProbComp.eval (D n w) := by
    simp only [interactiveWordHVZKRealGame, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def]
  rw [hreal_eq]
  exact Game.advantage_bind_le_of_closeTo hclose fun w => ProbComp.eval (D n w)

/-- **Concrete-to-asymptotic word-level HVZK bridge**: if `εBound` is negligible in `n`, the
concrete `Game.IndistinguishableWithin` bound bridges to asymptotic `Game.Indistinguishable` against
arbitrary distinguishers. -/
theorem indistinguishable_interactiveWordHVZK_of_negligible
    {RF : ∀ i, XF i → YF i → Prop} {enc : Encoding I YF TF CF ZF}
    {sampleCommit : ∀ i, XF i → YF i → ProbComp (TF i × (PF i).State)}
    {Sim : ∀ i, YF i → ProbComp (Transcript (PF i).interactiveSpec)}
    {simWord : I × List Bool → ProbComp (List Bool)}
    {ε δ : I → ℝ≥0∞} {εBound : ℕ → ℝ≥0}
    (hzk : ∀ i, ((PF i).toInteractiveReduction (sampleCommit i)).HVZK (Function.swap (RF i))
      (Sim i) (ε i))
    (hreal : Interactive.SimulatorRealizedBy (enc.toInteractiveEncoding PF) Sim simWord δ)
    (idx : ℕ → I) (relX : ∀ n, XF (idx n)) (relY : ∀ n, YF (idx n))
    (hrel : ∀ n, RF (idx n) (relX n) (relY n))
    (hbound : ∀ n, ε (idx n) + δ (idx n) ≤ εBound n) (hneg : Negligible εBound) :
    Game.Indistinguishable (interactiveWordHVZKRealGame PF enc sampleCommit idx relX relY)
      (interactiveWordHVZKSimGame PF enc simWord idx relY) (fun _ => True) :=
  (indistinguishableWithin_interactiveWordHVZK PF hzk hreal idx relX relY hrel hbound
    (Resource := Unit) (fun _ _ _ => True)).indistinguishable
    (fun _ => True)
    (fun _ _ => ⟨fun _ => (), trivial, Filter.Eventually.of_forall fun _ => trivial⟩)
    (fun _ _ => hneg)

end WordFamilyHVZK

section InteractiveSoundness

variable {X Y T C Z : Type} (P : SigmaProtocol X Y T C Z) [Fintype C] [Nonempty C]

/-- Fixed-transcript challenge-guessing cheating prover sending `t₀` and replying `z₀` to every
challenge, formatted for `P.soundGame`. -/
@[expose] def interactiveFixedProver (t₀ : T) (z₀ : Z) (_ : ℕ) :
    ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit) :=
  pure (show ProbOracleComp OracleSpec.empty
      (T × (C → ProbOracleComp OracleSpec.empty
        (ProbOracleComp OracleSpec.empty (Z × Unit)))) from
    pure (t₀, fun _ =>
      pure (show ProbOracleComp OracleSpec.empty (Z × Unit) from pure (z₀, ()))))

/-- Challenge-guessing cheating prover that samples `(t₀, z₀) ← simComp y c₀`, commits to `t₀`,
and replies with `z₀` regardless of the verifier's challenge, formatted for `P.soundGame`. -/
@[expose] def interactiveSimGuessProver (simComp : Y → C → ProbComp (T × Z))
    (y : Y) (c₀ : C) (_ : ℕ) :
    ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) P.interactiveSpec Unit) :=
  pure (show ProbOracleComp OracleSpec.empty
      (T × (C → ProbOracleComp OracleSpec.empty
        (ProbOracleComp OracleSpec.empty (Z × Unit)))) from do
    let tz ← ProbOracleComp.sample (simComp y c₀)
    return (tz.1, fun _ =>
      pure (show ProbOracleComp OracleSpec.empty (Z × Unit) from pure (tz.2, ()))))

private theorem soundGame_interactiveFixedProver (y : Y) (t₀ : T) (z₀ : Z) (n : ℕ) :
    P.soundGame y (P.interactiveFixedProver t₀ z₀) n =
      (PMF.uniformOfFintype C).map fun c => decide (P.Accepts y t₀ c z₀) := by
  have hsamplers : P.toInteractiveVerifier.samplers = (ProbComp.uniform C, ()) := rfl
  rw [soundGame, World.plain_eval_execute, hsamplers]
  simp only [pmf_norm, interactiveFixedProver, runStrategy, plainLaw_bind, plainLaw_pure,
    plainLaw_sample, ProbComp.eval_uniform, toInteractiveVerifier_outputOn,
    commitOfTranscript, challengeOfTranscript, responseOfTranscript, Accepts, PMF.map,
    Function.comp_def]
  congr 1 with c
  by_cases hv : P.verify y t₀ c z₀ = true <;> simp [hv]

private theorem soundGame_interactiveSimGuessProver (simComp : Y → C → ProbComp (T × Z))
    (y : Y) (c₀ : C) (n : ℕ) :
    P.soundGame y (P.interactiveSimGuessProver simComp y c₀) n =
      (ProbComp.eval (simComp y c₀)).bind fun tz =>
        P.soundGame y (P.interactiveFixedProver tz.1 tz.2) n := by
  have hsamplers : P.toInteractiveVerifier.samplers = (ProbComp.uniform C, ()) := rfl
  rw [soundGame, World.plain_eval_execute, hsamplers]
  simp only [pmf_norm, interactiveSimGuessProver, runStrategy, plainLaw_bind, plainLaw_pure,
    plainLaw_sample, ProbComp.eval_uniform]
  refine congrArg ((ProbComp.eval (simComp y c₀)).bind) (funext fun tz => ?_)
  rw [soundGame_interactiveFixedProver]
  simp only [PMF.map, toInteractiveVerifier_outputOn, commitOfTranscript,
    challengeOfTranscript, responseOfTranscript, Accepts, Function.comp_def]
  congr 1 with c
  by_cases hv : P.verify y tz.1 c tz.2 = true <;> simp [hv]

/-- **Exact `1 / |C|` challenge-guessing prover attack**: whenever `(t₀, z₀)` is accepted by `P`
at `c₀` and no other challenge in `C`, `P.interactiveFixedProver t₀ z₀` succeeds in `P.soundGame y`
with exact probability `(Fintype.card C : ℝ≥0)⁻¹`. -/
theorem succProbability_soundGame_fixedProver_of_unique {y : Y} {t₀ : T} {c₀ : C} {z₀ : Z}
    (hiff : ∀ c, P.Accepts y t₀ c z₀ ↔ c = c₀) (n : ℕ) :
    Game.succProbability (P.soundGame y (P.interactiveFixedProver t₀ z₀) n) =
      (Fintype.card C : ℝ≥0)⁻¹ := by
  classical
  rw [P.soundGame_interactiveFixedProver, Game.succProbability,
    Probability.PMF.map_apply_eq_of_unique _ (a₀ := c₀) (decide_eq_true ((hiff c₀).mpr rfl))
      fun c _ hc => (hiff c).mp (of_decide_eq_true hc)]
  simp [PMF.uniformOfFintype_apply]

/-- **Exact `1 / |C|` challenge-guessing prover attack**: under `SpecialSoundness` on a false
statement `y ∉ Interactive.language (Function.swap R)`, any pair `(t₀, z₀)` accepting at guessed
challenge `c₀` makes `P.interactiveFixedProver t₀ z₀` win `P.soundGame y` with exact probability
`(Fintype.card C : ℝ≥0)⁻¹`. -/
theorem succProbability_soundGame_fixedProver_of_specialSoundness
    {W : Type} {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W}
    (h : P.SpecialSoundness R extract) {y : Y} (hy : y ∉ Interactive.language (Function.swap R))
    {t₀ : T} {c₀ : C} {z₀ : Z} (hacc : P.Accepts y t₀ c₀ z₀) (n : ℕ) :
    Game.succProbability (P.soundGame y (P.interactiveFixedProver t₀ z₀) n) =
      (Fintype.card C : ℝ≥0)⁻¹ :=
  P.succProbability_soundGame_fixedProver_of_unique (fun c =>
    ⟨fun hc => by by_contra hne; exact hy (h.exists_witness hne hc hacc), fun hc => hc ▸ hacc⟩) n

/-- **Exact `1 / |C|` simulator-backed guessing attack**: when `simComp y c₀` emits accepting
conversations on `c₀`, `P.interactiveSimGuessProver simComp y c₀` succeeds in `P.soundGame y` with
exact probability `(Fintype.card C : ℝ≥0)⁻¹` on any false statement `y`. -/
theorem succProbability_soundGame_simGuessProver
    {W : Type} {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W}
    (h : P.SpecialSoundness R extract) {y : Y} (hy : y ∉ Interactive.language (Function.swap R))
    {simComp : Y → C → ProbComp (T × Z)} {c₀ : C}
    (hacc : ∀ tz ∈ (ProbComp.eval (simComp y c₀)).support, P.Accepts y tz.1 c₀ tz.2) (n : ℕ) :
    Game.succProbability (P.soundGame y (P.interactiveSimGuessProver simComp y c₀) n) =
      (Fintype.card C : ℝ≥0)⁻¹ := by
  have hfixed : ∀ tz ∈ (ProbComp.eval (simComp y c₀)).support,
      P.soundGame y (P.interactiveFixedProver tz.1 tz.2) n true = (Fintype.card C : ℝ≥0∞)⁻¹ := by
    intro tz htz
    ennreal_to_nnreal [Game.succProbability]
    exact P.succProbability_soundGame_fixedProver_of_specialSoundness h hy (hacc tz htz) n
  ennreal_to_nnreal [Game.succProbability, P.soundGame_interactiveSimGuessProver] using
    le_antisymm
      (Probability.PMF.bind_apply_le_on_support (ProbComp.eval (simComp y c₀)) fun tz htz =>
        (hfixed tz htz).le)
      (Probability.PMF.le_bind_apply_on_support (ProbComp.eval (simComp y c₀)) fun tz htz =>
        (hfixed tz htz).ge)

/-- **Exact `= 1` honest witness-knowing prover**: on a complete protocol with realized
commitment sampler `sampleCommit` and valid witness-statement pair `R x y`,
`P.toInteractiveProver sampleCommit y x` (with `Unit` result) succeeds in `P.soundGame y` with
probability `1`. -/
theorem succProbability_soundGame_honest {R : X → Y → Prop}
    {sampleCommit : X → Y → ProbComp (T × P.State)}
    (h : P.Complete R) (hcommit : P.CommitRealizedBy sampleCommit)
    {x : X} {y : Y} (hxy : R x y) (n : ℕ) :
    Game.succProbability (P.soundGame y
      (fun _ => P.toInteractiveProver sampleCommit y x >>= fun st =>
        ProverStrategy.bindLeaf P.interactiveSpec st fun _ _ => pure ()) n) = 1 := by
  have hbind (st : ProverStrategy (ProbOracleComp OracleSpec.empty)
      P.interactiveSpec (Unit × Unit)) :
      plainLaw (ProverStrategy.bindLeaf P.interactiveSpec st (fun _ _ => pure ()) >>=
          runStrategy P.interactiveSpec P.toInteractiveVerifier.samplers) =
        (plainLaw (runStrategy P.interactiveSpec P.toInteractiveVerifier.samplers st)).map
          fun r => (r.1, ()) :=
    plainLaw_bindLeaf_pure_run P.interactiveSpec P.toInteractiveVerifier.samplers st
      (fun _ _ => ())
  have hlaw :
      plainLaw ((P.toInteractiveProver sampleCommit y x >>= fun st =>
          ProverStrategy.bindLeaf P.interactiveSpec st fun _ _ => pure ()) >>=
        runStrategy P.interactiveSpec P.toInteractiveVerifier.samplers) =
        (P.conversation x y).map fun tcz => (P.transcriptOfConversation tcz, ()) := by
    rw [bind_assoc, plainLaw_bind]
    simp_rw [hbind]
    rw [← PMF.map_bind, ← plainLaw_bind,
      P.plainLaw_toInteractiveProver_runStrategy hcommit y x, PMF.map_comp]
    rfl
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [soundGame, World.plain_eval_execute, hlaw] with
    ⟨_, ⟨_, ⟨⟨t, c, z⟩, htcz, rfl⟩, rfl⟩, rfl⟩
  have hacc : P.verify y t c z = true := h.accepts_of_mem_support_conversation hxy htcz
  simp [toInteractiveVerifier_outputOn, commitOfTranscript, challengeOfTranscript,
    responseOfTranscript, transcriptOfConversation, hacc]

end InteractiveSoundness

section InteractiveSoundnessBridge

variable {I : Type} {XF YF TF CF ZF : I → Type}
  (PF : ∀ i, SigmaProtocol (XF i) (YF i) (TF i) (CF i) (ZF i))
  [∀ i, Fintype (CF i)] [∀ i, Nonempty (CF i)]

/-- Indexed interactive soundness game wrapping `(PF (idx n)).soundGame` at parameter sequence
`idx : ℕ → I` and false statement `y n : YF (idx n)`. -/
@[expose] noncomputable def indexedInteractiveSoundGame (idx : ℕ → I)
    (y : ∀ n, YF (idx n))
    (A : ∀ n, ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (PF (idx n)).interactiveSpec Unit))
    (n : ℕ) : Game :=
  (PF (idx n)).soundGame (y n) (fun _ => A n) n

/-- **Concrete-to-asymptotic interactive soundness bridge**: if every `PF (idx n)` has
`SpecialSoundness` on `y n ∉ Interactive.language (Function.swap (RF (idx n)))` and
`(Fintype.card (CF (idx n)) : ℝ≥0)⁻¹` is negligible in `n`, then `indexedInteractiveSoundGame`
satisfies `Game.Indistinguishable` against arbitrary prover families. -/
theorem indistinguishable_interactiveSoundGame_of_negligible {WF : I → Type}
    {RF : ∀ i, WF i → YF i → Prop}
    {extract : ∀ i, YF i → TF i → CF i → ZF i → CF i → ZF i → WF i}
    (idx : ℕ → I) (hsound : ∀ n, (PF (idx n)).SpecialSoundness (RF (idx n)) (extract (idx n)))
    (y : ∀ n, YF (idx n))
    (hy : ∀ n, y n ∉ Interactive.language (Function.swap (RF (idx n))))
    (hneg : Negligible fun n => (Fintype.card (CF (idx n)) : ℝ≥0)⁻¹) :
    Game.Indistinguishable (indexedInteractiveSoundGame PF idx y) (fun _ _ => PMF.pure false)
      (fun _ => True) := by
  refine Game.SuccWithin.indistinguishable_pure_false (Resource := Unit)
    (Within := fun _ _ _ => True)
    (ε := fun n _ => (Fintype.card (CF (idx n)) : ℝ≥0)⁻¹) (fun _ => True) ?_
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩) (fun _ _ => hneg)
  intro n _ A _
  exact (hsound n).succWithin_soundGame (Within := fun _ (_ : Unit) _ => True) (hy n)
    n () (fun _ => A n) trivial

end InteractiveSoundnessBridge

end Cslib.Crypto.Protocols.SigmaProtocol
