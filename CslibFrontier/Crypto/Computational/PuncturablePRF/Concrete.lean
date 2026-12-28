/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.PuncturablePRF.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security for word-level GGM puncturable PRFs

This module gives finite-control concrete `(k, s, t, ε)` transfers from pseudorandom generators to
word-level GGM selective punctured-point pseudorandomness (`GGM.SelectivePuncturedSecure`, factor
`2 * dyadicSize (inLen n)`) and co-path pseudorandomness (`GGM.CopathSecure`, factor
`dyadicSize (inLen n)`) in the framework of `Game.IndistinguishableWithin`.

Because `WithinPPRFControl` and `WithinDistinguisherControl` track machine dimensions
`(tapes, states)` independent of `n` and the adversary together with halting step profiles, these
concrete transfers block exponential lookup-table non-uniformity and recover asymptotic uniform
strict-PPT security (`selectivePuncturedSecure_of_controlWithin`, `copathSecure_of_controlWithin`).
We also provide domain-boundary exactness theorems (`inLen n = 0` yields exact `0` advantage)
and explicit finite-control sharpness/refutation witnesses via `zeroDoubler`.

## Main definitions

* `Cslib.Crypto.GGM.WithinPPRFControl`, `Cslib.Crypto.GGM.WithinPPRFControlUpTo`: concrete
  finite-control admissibility predicates on two-stage PPRF adversaries (`StageControlProfile` and
  scalar `StageControlBudgets`).
* `Cslib.Crypto.GGM.zeroDoubler`, `Cslib.Crypto.GGM.zeroTargetAdversary`,
  `Cslib.Crypto.GGM.zeroCopathAdversary`: degenerate PRG and explicit strict-PPT / finite-control
  attackers achieving exact `1 - (1 / 2) ^ n` distinguishing advantage.

## Main results

* `Cslib.Crypto.TwoStage.IsPPT.exists_withinPPRFControl`: uniform strict-PPT extraction into
  `WithinPPRFControl`.

* `Cslib.Crypto.GGM.exists_withinControlProfile_pprfHopDistinguisher`,
  `Cslib.Crypto.GGM.exists_withinControlProfile_pprfCopathDistinguisher`: explicit finite-control
  wrapper bounds for `pprfHopDistinguisher` independent of the adversary and parameter `n`.
* `Cslib.Crypto.GGM.pprfSelective_indistinguishableWithin`,
  `Cslib.Crypto.GGM.pprfSelective_indistinguishableWithin_upTo`: finite-control concrete selective
  punctured-point PRF transfers (`2 * dyadicSize (inLen n) * ε`).
* `Cslib.Crypto.GGM.pprfCopath_indistinguishableWithin`,
  `Cslib.Crypto.GGM.pprfCopath_indistinguishableWithin_upTo`: finite-control concrete co-path
  transfers (`dyadicSize (inLen n) * ε`).
* `Cslib.Crypto.GGM.advantage_pprfSelective_inLen_zero`,
  `Cslib.Crypto.GGM.advantage_pprfCopath_inLen_zero`: exact `0` advantage at `inLen n = 0`.
* `Cslib.Crypto.GGM.selectivePuncturedSecure_of_controlWithin`,
  `Cslib.Crypto.GGM.copathSecure_of_controlWithin`: asymptotic recovery of uniform strict-PPT
  selective and co-path pseudorandomness.
* `Cslib.Crypto.GGM.not_pprfSelective_indistinguishableWithin_zeroDoubler`,
  `Cslib.Crypto.GGM.not_prg_indistinguishableWithin_zeroDoubler`,
  `Cslib.Crypto.GGM.not_pprfCopath_indistinguishableWithin_zeroDoubler`: concrete refutations.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986].
* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025].
-/

public section

namespace Cslib.Crypto.GGM

open Probability Probability.ControlTime Encryption Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control predicates for two-stage PPRF adversaries -/

/-- A two-stage PPRF adversary satisfies `StageControlProfile` `B` at security parameter `n`. -/
@[expose] def WithinPPRFControl {I₂ σ : Type} (encI₂ : I₂ ↪ List Bool) (encσ : σ ↪ List Bool)
    (n : ℕ) (B : StageControlProfile)
    (adversary : ℕ → TwoStage Unit (List Bool) I₂ Bool σ) : Prop :=
  WithinControlProfile (encProd encUnary encUnit) (encProd encBits encσ) n B.choose
      (fun ⟨k, u⟩ => (adversary k).choose u) ∧
    WithinControlProfile (encProd encUnary (encProd encσ encI₂)) encBool n B.guess
      (fun ⟨k, state, inp⟩ => (adversary k).guess state inp)

/-- A two-stage PPRF adversary satisfies scalar finite-control budgets `B` up to encoded length
thresholds `chooseLen n` and `guessLen n B.choose.steps`. -/
@[expose] def WithinPPRFControlUpTo {I₂ σ : Type} (encI₂ : I₂ ↪ List Bool)
    (encσ : σ ↪ List Bool) (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ)
    (B : StageControlBudgets) (adversary : ℕ → TwoStage Unit (List Bool) I₂ Bool σ) : Prop :=
  WithinControlProfileUpTo (encProd encUnary encUnit) (encProd encBits encσ) chooseLen n
      B.choose (fun ⟨k, u⟩ => (adversary k).choose u) ∧
    WithinControlProfileUpTo (encProd encUnary (encProd encσ encI₂)) encBool
      (fun k => guessLen k B.choose.steps) n B.guess
      (fun ⟨k, state, inp⟩ => (adversary k).guess state inp)

end Cslib.Crypto.GGM

namespace Cslib.Crypto

open Probability Probability.ControlTime Encryption Turing.MultiTapeTM

/-- Extract a uniform `StageControlProfile` from a uniform strict-PPT two-stage adversary. -/
theorem TwoStage.IsPPT.exists_withinPPRFControl {I₂ σ : Type} {encI₂ : I₂ ↪ List Bool}
    {encσ : σ ↪ List Bool} {adversary : ℕ → TwoStage Unit (List Bool) I₂ Bool σ}
    (hA : TwoStage.IsPPT encUnit encBits encI₂ encBool encσ adversary) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∀ n, GGM.WithinPPRFControl encI₂ encσ n B adversary := by
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hA.choose
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn hA.guess
  exact ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

end Cslib.Crypto

namespace Cslib.Crypto.GGM

open Probability Probability.ControlTime Encryption Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control wrapper for the PPRF single-hop distinguisher -/

section Wrapper

private noncomputable def pprfHopGlue (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (idealLeaf : Bool) : (ℕ × List Bool) × List Bool → ProbComp (Option PuncturedChallenge)
  | ⟨⟨n, challenge⟩, xStar⟩ => do
    let depth ← ProbComp.sampleDyadicIndex (inLen n)
    if depth < inLen n ∧ xStar.length = inLen n then
      let front ← OracleComp.replicate depth (BitString.sampleList n)
      let bit := xStar.getD depth false
      let sib := selectChild n challenge (!bit)
      let next := selectChild n challenge bit
      let back := ggmPunctureWord generator next (xStar.drop (depth + 1))
      let pk : PuncturedKeyWord := ⟨xStar, front ++ sib :: back.copath⟩
      let y ← if idealLeaf then BitString.sampleList n
              else pure (eval generator next (xStar.drop (depth + 1)))
      return some ⟨pk, y⟩
    else
      return none

private theorem isPPTOn_pprfHopGlue {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) (idealLeaf : Bool) :
    IsPPTOn (encProd (encProd encUnary encBits) encBits)
      (encOption encPuncturedChallenge) (pprfHopGlue generator inLen idealLeaf) := by
  have _ := computableInPolyTime_eval hgenerator
  have _ := computableInPolyTime_ggmPunctureWord hgenerator
  have _ : IsPPTOn encUnary encUnary (fun n => ProbComp.sampleDyadicIndex (inLen n)) :=
    Probability.isPPTOn_sampleDyadicIndex hinLen
  cases idealLeaf <;> realize_ppt [pprfHopGlue]

private def pprfPrepChoose : ℕ × List Bool → ℕ × Unit := fun ⟨n, _⟩ => (n, ())

private def pprfGlueArg {σ : Type} : (ℕ × List Bool) × (List Bool × σ) → (ℕ × List Bool) × List Bool
  | ⟨x, xStar, _⟩ => (x, xStar)

private theorem computableInPolyTime_pprfGlueArg {σ : Type} (encσ : σ ↪ List Bool) :
    ComputableInPolyTime (pprfGlueArg (σ := σ))
      (encProd (encProd encUnary encBits) (encProd encBits encσ))
      (encProd (encProd encUnary encBits) encBits) := by
  unfold pprfGlueArg
  polytime

private abbrev defaultChallenge : PuncturedChallenge := ⟨⟨[], []⟩, []⟩

private def pprfPrepGuessSelective {σ : Type} :
    ((ℕ × List Bool) × (List Bool × σ)) × Option PuncturedChallenge →
      ℕ × σ × PuncturedChallenge
  | ⟨⟨⟨n, _⟩, _, state⟩, opt⟩ => (n, state, opt.getD defaultChallenge)

private def pprfPrepGuessCopath {σ : Type} :
    ((ℕ × List Bool) × (List Bool × σ)) × Option PuncturedChallenge →
      ℕ × σ × PuncturedKeyWord
  | ⟨⟨⟨n, _⟩, _, state⟩, opt⟩ => (n, state, (opt.getD defaultChallenge).key)

private def pprfPost {σ : Type} :
    (((ℕ × List Bool) × (List Bool × σ)) × Option PuncturedChallenge) × Bool → Bool
  | ⟨⟨_, opt⟩, b⟩ => opt.isSome && b

private theorem computableInPolyTime_pprfPrepChoose :
    ComputableInPolyTime pprfPrepChoose (encProd encUnary encBits) (encProd encUnary encUnit) := by
  realize_ppt [pprfPrepChoose]

private theorem computableInPolyTime_pprfPrepGuessSelective {σ : Type} (encσ : σ ↪ List Bool) :
    ComputableInPolyTime (pprfPrepGuessSelective (σ := σ))
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encσ))
        (encOption encPuncturedChallenge))
      (encProd encUnary (encProd encσ encPuncturedChallenge)) := by
  realize_ppt [pprfPrepGuessSelective, defaultChallenge]

private theorem computableInPolyTime_pprfPrepGuessCopath {σ : Type} (encσ : σ ↪ List Bool) :
    ComputableInPolyTime (pprfPrepGuessCopath (σ := σ))
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encσ))
        (encOption encPuncturedChallenge))
      (encProd encUnary (encProd encσ encPuncturedKeyWord)) := by
  realize_ppt [pprfPrepGuessCopath, defaultChallenge]

private theorem computableInPolyTime_pprfPost {σ : Type} (encσ : σ ↪ List Bool) :
    ComputableInPolyTime (pprfPost (σ := σ))
      (encProd (encProd (encProd (encProd encUnary encBits) (encProd encBits encσ))
        (encOption encPuncturedChallenge)) encBool) encBool := by
  realize_ppt [pprfPost]

private theorem eval_pprfWrapper_eq {I₂ σ : Type} (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool) (adversary : ℕ → TwoStage Unit (List Bool) I₂ Bool σ)
    (proj : PuncturedChallenge → I₂) (n : ℕ) (challenge : List Bool) :
    ProbComp.eval (do
      let choice ← (adversary n).choose ()
      let opt ← pprfHopGlue generator inLen idealLeaf ((n, challenge), choice.1)
      let b ← (adversary n).guess choice.2 (proj (opt.getD defaultChallenge))
      return pprfPost ((((n, challenge), choice), opt), b)) =
    ProbComp.eval (pprfHopDistinguisher generator inLen idealLeaf
      (fun k => ⟨(adversary k).choose, fun st pc => (adversary k).guess st (proj pc)⟩)
      n challenge) := by
  rw [eval_pprfHopDistinguisher]
  simp only [pprfHopGlue, pprfPost, rhl_inline, -Tactic.PRHL.bindAssocNamed]
  rhl_swap left depth to_front
  refine congrArg _ (funext fun depth => ?_)
  by_cases hdepth : depth < inLen n
  · simp only [hdepth, true_and, ↓reduceIte, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨xStar, state⟩ => ?_)
    by_cases hlen : xStar.length = inLen n
    · cases idealLeaf <;>
        simp only [hlen, Bool.false_eq_true, ↓reduceIte, Option.getD_some, Option.isSome_some,
          Bool.true_and, rhl_inline, -Tactic.PRHL.bindAssocNamed]
    · simp only [hlen, ↓reduceIte, Option.isSome_none, Bool.false_and, PMF.bind_const, rhl_inline]
  · simp only [hdepth, false_and, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      Option.isSome_none, Bool.false_and, PMF.bind_const]

end Wrapper

/-- **Finite-control wrapper bound for `pprfHopDistinguisher` (selective PPRF)**: fixed
overheads `(kGlue, sGlue, c, d)` independent of `adversary`, `n`, and `idealLeaf` lift any
`WithinPPRFControl` adversary to `WithinDistinguisherControl`. -/
theorem exists_withinControlProfile_pprfHopDistinguisher {σ : Type} (encσ : σ ↪ List Bool)
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
        (B : StageControlProfile) (idealLeaf : Bool),
        WithinPPRFControl encPuncturedChallenge encσ n B adversary →
        WithinDistinguisherControl n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (pprfHopDistinguisher generator inLen idealLeaf adversary) := by
  have hwrap (idealLeaf : Bool) := exists_twoStage_controlTime
    (hprep₁ := computableInPolyTime_pprfPrepChoose)
    (hglue := (isPPTOn_pprfHopGlue hgenerator hinLen idealLeaf).preprocess
      (computableInPolyTime_pprfGlueArg encσ))
    (hprep₂ := computableInPolyTime_pprfPrepGuessSelective encσ)
    (hpost := computableInPolyTime_pprfPost encσ)
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, h₀⟩ := hwrap false
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := hwrap true
  refine ⟨k₀ + k₁, s₀ + s₁, c₀ + c₁, d₀ + d₁, by omega, by omega,
    fun n adversary B idealLeaf ⟨hchoose, hguess⟩ => ?_⟩
  have hev (x : ℕ × List Bool) :
      ProbComp.eval (do
        let c₁ ← (adversary (pprfPrepChoose x).1).choose (pprfPrepChoose x).2
        let g ← pprfHopGlue generator inLen idealLeaf (pprfGlueArg (x, c₁))
        let c₂ ← (adversary (pprfPrepGuessSelective ((x, c₁), g)).1).guess
          (pprfPrepGuessSelective ((x, c₁), g)).2.1
          (pprfPrepGuessSelective ((x, c₁), g)).2.2
        pure (pprfPost (((x, c₁), g), c₂))) =
      ProbComp.eval (pprfHopDistinguisher generator inLen idealLeaf adversary x.1 x.2) := by
    have hev := eval_pprfWrapper_eq generator inLen idealLeaf adversary id x.1 x.2
    have hadv : (fun k => (⟨(adversary k).choose,
        fun st pc => (adversary k).guess st (id pc)⟩ :
          TwoStage Unit (List Bool) PuncturedChallenge Bool σ)) = adversary := rfl
    rw [hadv] at hev
    simpa only [pprfPrepChoose, pprfGlueArg, pprfPrepGuessSelective, id_eq] using hev
  have hmono {k' s' c' d' : ℕ} (hk : k' ≤ k₀ + k₁) (hs : s' ≤ s₀ + s₁)
      (hc : c' ≤ c₀ + c₁) (hd : d' ≤ d₀ + d₁) {p}
      (hp : WithinControlProfile (encProd encUnary encBits) encBool n
        (twoStageWrapperControlProfile k' s' c' d' B) p) :
      WithinControlProfile (encProd encUnary encBits) encBool n
        (twoStageWrapperControlProfile (k₀ + k₁) (s₀ + s₁) (c₀ + c₁) (d₀ + d₁) B) p :=
    hp.mono (by dsimp only [twoStageWrapperControlProfile]; omega)
      (by dsimp only [twoStageWrapperControlProfile]; omega) fun _ =>
      twoStageWrapperSteps_le hc hd (fun _ => le_rfl) (fun _ => le_rfl) _
  cases idealLeaf
  · exact (hmono (by omega) (by omega) (by omega) (by omega)
      (h₀ n B _ _ hchoose hguess)).congr hev
  · exact (hmono (by omega) (by omega) (by omega) (by omega)
      (h₁ n B _ _ hchoose hguess)).congr hev

/-- **Finite-control wrapper bound for `pprfHopDistinguisher … false (ignoreValue adversary)`
(co-path PPRF)**: fixed overheads `(kGlue, sGlue, c, d)` lift any `WithinPPRFControl` co-path
adversary to `WithinDistinguisherControl`. -/
theorem exists_withinControlProfile_pprfCopathDistinguisher {σ : Type} (encσ : σ ↪ List Bool)
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ)
        (B : StageControlProfile),
        WithinPPRFControl encPuncturedKeyWord encσ n B adversary →
        WithinDistinguisherControl n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (pprfHopDistinguisher generator inLen false (ignoreValue adversary)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_twoStage_controlTime
    (hprep₁ := computableInPolyTime_pprfPrepChoose)
    (hglue := (isPPTOn_pprfHopGlue hgenerator hinLen false).preprocess
      (computableInPolyTime_pprfGlueArg encσ))
    (hprep₂ := computableInPolyTime_pprfPrepGuessCopath encσ)
    (hpost := computableInPolyTime_pprfPost encσ)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B ⟨hchoose, hguess⟩ => ?_⟩
  refine (hwrap n B (fun ⟨k, u⟩ => (adversary k).choose u)
    (fun ⟨k, state, pk⟩ => (adversary k).guess state pk) hchoose hguess).congr fun x => ?_
  have hev := eval_pprfWrapper_eq generator inLen false adversary (fun pc => pc.key) x.1 x.2
  have hign : (fun k => (⟨(adversary k).choose,
      fun st pc => (adversary k).guess st pc.key⟩ :
        TwoStage Unit (List Bool) PuncturedChallenge Bool σ)) = ignoreValue adversary := rfl
  rw [hign] at hev
  simpa only [pprfPrepChoose, pprfGlueArg, pprfPrepGuessCopath] using hev

/-! ### Finite-control concrete transfers and asymptotic recovery -/

private theorem pprfSelective_bound_of_hops {σ : Type} (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n : ℕ) {err : ℝ≥0}
    (h0 : Game.advantage
      (ProbComp.eval (prgRealGame generator
        (pprfHopDistinguisher generator inLen false adversary) n))
      (ProbComp.eval (prgIdealGame (fun m => 2 * m)
        (pprfHopDistinguisher generator inLen false adversary) n)) ≤ err)
    (h1 : Game.advantage
      (ProbComp.eval (prgRealGame generator
        (pprfHopDistinguisher generator inLen true adversary) n))
      (ProbComp.eval (prgIdealGame (fun m => 2 * m)
        (pprfHopDistinguisher generator inLen true adversary) n)) ≤ err) :
    Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame generator inLen adversary n))
        (ProbComp.eval (pprfSelectiveIdealGame generator inLen adversary n)) ≤
      2 * dyadicSize (inLen n) * err := by
  refine (advantage_pprfSelective_le generator inLen adversary n).trans ?_
  have hsum :
      Game.advantage
          (ProbComp.eval (prgRealGame generator
            (pprfHopDistinguisher generator inLen false adversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher generator inLen false adversary) n)) +
        Game.advantage
          (ProbComp.eval (prgRealGame generator
            (pprfHopDistinguisher generator inLen true adversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher generator inLen true adversary) n)) ≤
        2 * err := by
    rw [two_mul]
    exact add_le_add h0 h1
  calc
    (dyadicSize (inLen n) : ℝ≥0) * (_ + _) ≤ (dyadicSize (inLen n) : ℝ≥0) * (2 * err) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * dyadicSize (inLen n) * err := by ring

/-- **Finite-control concrete `(k, s, t, ε)` transfer for selective punctured-point PRF security**:
concrete `WithinDistinguisherControl` PRG advantage bound `ε` yields selective PPRF error
`2 * dyadicSize (inLen n) * ε n (twoStageWrapperControlProfile kGlue sGlue c d B)`. -/
theorem pprfSelective_indistinguishableWithin {σ : Type} (encσ : σ ↪ List Bool)
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame generator D n))
      (fun D n => ProbComp.eval (prgIdealGame (fun m => 2 * m) D n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (pprfSelectiveRealGame generator inLen A n))
        (fun A n => ProbComp.eval (pprfSelectiveIdealGame generator inLen A n))
        (WithinPPRFControl encPuncturedChallenge encσ)
        fun n B =>
          2 * dyadicSize (inLen n) * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    exists_withinControlProfile_pprfHopDistinguisher encσ hgenerator hinLen
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA =>
    pprfSelective_bound_of_hops generator inLen adversary n
      (hprg n _ _ (htime n adversary B false hA))
      (hprg n _ _ (htime n adversary B true hA))⟩

/-- **Scalar finite-control concrete `(k, s, t, ε)` transfer for selective punctured-point PRF
security** with separate `(choose, guess)` `StageControlBudgets`. -/
theorem pprfSelective_indistinguishableWithin_upTo {σ : Type} (encσ : σ ↪ List Bool)
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {maxLen : ℕ → ℕ} {ε : ℕ → StageControlBudget → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame generator D n))
      (fun D n => ProbComp.eval (prgIdealGame (fun m => 2 * m) D n))
      (fun n b D => WithinControlProfileUpTo (encProd encUnary encBits) encBool maxLen n b
        fun x => D x.1 x.2)
      ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (pprfSelectiveRealGame generator inLen A n))
        (fun A n => ProbComp.eval (pprfSelectiveIdealGame generator inLen A n))
        (WithinPPRFControlUpTo encPuncturedChallenge encσ
          (fun n => gluePoly c d (maxLen n))
          (fun n tChoose => stageGuessControlLen c d tChoose (maxLen n)))
        fun n B =>
          2 * dyadicSize (inLen n) *
            ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    exists_withinControlProfile_pprfHopDistinguisher encσ hgenerator hinLen
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA =>
    pprfSelective_bound_of_hops generator inLen adversary n
      (hprg n _ _ (withinControlProfileUpTo_of_twoStageControl
        (fun B' h₁ h₂ => htime n adversary B' false ⟨h₁, h₂⟩) hA.1 hA.2))
      (hprg n _ _ (withinControlProfileUpTo_of_twoStageControl
        (fun B' h₁ h₂ => htime n adversary B' true ⟨h₁, h₂⟩) hA.1 hA.2))⟩

/-- **Finite-control concrete `(k, s, t, ε)` transfer for co-path pseudorandomness**: factor
`dyadicSize (inLen n)` (sharper by a factor of `2` than the selective leaf-and-key transfer). -/
theorem pprfCopath_indistinguishableWithin {σ : Type} (encσ : σ ↪ List Bool)
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame generator D n))
      (fun D n => ProbComp.eval (prgIdealGame (fun m => 2 * m) D n))
      WithinDistinguisherControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (pprfCopathRealGame generator inLen A n))
        (fun A n => ProbComp.eval (pprfCopathIdealGame inLen A n))
        (WithinPPRFControl encPuncturedKeyWord encσ)
        fun n B =>
          dyadicSize (inLen n) * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    exists_withinControlProfile_pprfCopathDistinguisher encσ hgenerator hinLen
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA => ?_⟩
  rw [advantage_pprfCopath_eq]
  push_cast
  exact mul_le_mul_of_nonneg_left (hprg n _ _ (htime n adversary B hA)) (Nat.cast_nonneg _)

/-- **Scalar finite-control concrete `(k, s, t, ε)` transfer for co-path pseudorandomness**. -/
theorem pprfCopath_indistinguishableWithin_upTo {σ : Type} (encσ : σ ↪ List Bool)
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {maxLen : ℕ → ℕ} {ε : ℕ → StageControlBudget → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame generator D n))
      (fun D n => ProbComp.eval (prgIdealGame (fun m => 2 * m) D n))
      (fun n b D => WithinControlProfileUpTo (encProd encUnary encBits) encBool maxLen n b
        fun x => D x.1 x.2)
      ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (pprfCopathRealGame generator inLen A n))
        (fun A n => ProbComp.eval (pprfCopathIdealGame inLen A n))
        (WithinPPRFControlUpTo encPuncturedKeyWord encσ
          (fun n => gluePoly c d (maxLen n))
          (fun n tChoose => stageGuessControlLen c d tChoose (maxLen n)))
        fun n B =>
          dyadicSize (inLen n) *
            ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    exists_withinControlProfile_pprfCopathDistinguisher encσ hgenerator hinLen
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hA => ?_⟩
  rw [advantage_pprfCopath_eq]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (hprg n _ _ (withinControlProfileUpTo_of_twoStageControl
      (fun B' h₁ h₂ => htime n adversary B' ⟨h₁, h₂⟩) hA.1 hA.2))
    (Nat.cast_nonneg _)

/-- Recover uniform strict-PPT `GGM.SelectivePuncturedSecure` from concrete
`WithinDistinguisherControl` PRG bounds negligible along polynomially bounded step profiles. -/
theorem selectivePuncturedSecure_of_controlWithin {generator : List Bool → List Bool}
    {inLen : ℕ → ℕ} (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) {ε : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame generator D n))
      (fun D n => ProbComp.eval (prgIdealGame (fun m => 2 * m) D n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    SelectivePuncturedSecure generator inLen := by
  intro σ encσ adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinPPRFControl
  obtain ⟨kGlue, sGlue, c, d, -, -, hbound⟩ :=
    pprfSelective_indistinguishableWithin encσ hgenerator hinLen hprg
  have hpoly : PolynomiallyBounded (twoStageWrapperControlProfile kGlue sGlue c d B).profile :=
    polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂
  have _ := hneg _ hpoly
  negligible using fun n => hbound n B adversary (hwB n)

/-- Recover uniform strict-PPT `GGM.CopathSecure` from concrete `WithinDistinguisherControl` PRG
bounds negligible along polynomially bounded step profiles. -/
theorem copathSecure_of_controlWithin {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) {ε : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame generator D n))
      (fun D n => ProbComp.eval (prgIdealGame (fun m => 2 * m) D n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    CopathSecure generator inLen := by
  intro σ encσ adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinPPRFControl
  obtain ⟨kGlue, sGlue, c, d, -, -, hbound⟩ :=
    pprfCopath_indistinguishableWithin encσ hgenerator hinLen hprg
  have hpoly : PolynomiallyBounded (twoStageWrapperControlProfile kGlue sGlue c d B).profile :=
    polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂
  have _ := hneg _ hpoly
  negligible using fun n => hbound n B adversary (hwB n)

/-! ### Domain-boundary exactness -/

/-- When `inLen n = 0`, the selective punctured-point game has exact `0` advantage for every
(even unbounded) adversary: the single `0`-bit target `[]` evaluates directly at the uniform
root key on both sides. -/
theorem advantage_pprfSelective_inLen_zero {σ : Type} (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    {n : ℕ} (hzero : inLen n = 0) :
    Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame generator inLen adversary n))
        (ProbComp.eval (pprfSelectiveIdealGame generator inLen adversary n)) = 0 := by
  suffices h :
      ProbComp.eval (pprfSelectiveRealGame generator inLen adversary n) =
        ProbComp.eval (pprfSelectiveIdealGame generator inLen adversary n) by
    rw [h, Game.advantage_self]
  simp only [pprfSelectiveRealGame, pprfSelectiveIdealGame, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨xStar, state⟩ => ?_)
  by_cases hlen : xStar.length = inLen n
  · obtain rfl : xStar = [] := List.length_eq_zero_iff.mp (hlen.trans hzero)
    simp only [hlen, ↓reduceIte, ggmPunctureWord_nil, eval_nil, ProbComp.eval_bind]
    rw [PMF.bind_const]
  · simp [hlen]

/-- When `inLen n = 0`, the co-path game has exact `0` advantage for every adversary: the empty
co-path is identical on both sides. -/
theorem advantage_pprfCopath_inLen_zero {σ : Type} (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (adversary : ℕ → TwoStage Unit (List Bool) PuncturedKeyWord Bool σ)
    {n : ℕ} (hzero : inLen n = 0) :
    Game.advantage
        (ProbComp.eval (pprfCopathRealGame generator inLen adversary n))
        (ProbComp.eval (pprfCopathIdealGame inLen adversary n)) = 0 := by
  suffices h :
      ProbComp.eval (pprfCopathRealGame generator inLen adversary n) =
        ProbComp.eval (pprfCopathIdealGame inLen adversary n) by
    rw [h, Game.advantage_self]
  simp only [pprfCopathRealGame, pprfCopathIdealGame, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨xStar, state⟩ => ?_)
  by_cases hlen : xStar.length = inLen n
  · obtain rfl : xStar = [] := List.length_eq_zero_iff.mp (hlen.trans hzero)
    simp only [hlen, hzero, ↓reduceIte, ggmPunctureWord_nil, OracleComp.replicate_zero,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [PMF.bind_const]
  · simp [hlen]

/-! ### Concrete sharpness and refutation witnesses -/

/-- Degenerate length-doubling generator outputting all `false` bits. -/
@[expose] def zeroDoubler (seed : List Bool) : List Bool := List.replicate (2 * seed.length) false

/-- `zeroDoubler` is deterministic polynomial time. -/
theorem computableInPolyTime_zeroDoubler : ComputableInPolyTime zeroDoubler encBits encBits :=
  (ComputableInPolyTime.bitsReplicate false).comp
    (by fun_prop : ComputableInPolyTime (fun seed : List Bool => 2 * seed.length) encBits encUnary)

/-- Explicit two-stage selective attacker that commits to `0^n` and accepts iff the challenge
value equals `0^n`. -/
@[expose] def zeroTargetAdversary (n : ℕ) :
    TwoStage Unit (List Bool) PuncturedChallenge Bool Unit where
  choose _ := pure (List.replicate n false, ())
  guess _ challenge := pure (decide (challenge.value = List.replicate n false))

/-- `zeroTargetAdversary` is uniform strict PPT. -/
theorem isPPT_zeroTargetAdversary :
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encUnit zeroTargetAdversary where
  choose := by realize_ppt [zeroTargetAdversary]
  guess := by realize_ppt [zeroTargetAdversary]

/-- Explicit two-stage co-path attacker that commits to `0^n` and accepts iff the first sibling
entry in `pk.copath` equals `0^n`. -/
@[expose] def zeroCopathAdversary (n : ℕ) :
    TwoStage Unit (List Bool) PuncturedKeyWord Bool Unit where
  choose _ := pure (List.replicate n false, ())
  guess _ pk := pure (decide (pk.copath.head? = some (List.replicate n false)))

/-- `zeroCopathAdversary` is uniform strict PPT. -/
theorem isPPT_zeroCopathAdversary :
    TwoStage.IsPPT encUnit encBits encPuncturedKeyWord encBool encUnit zeroCopathAdversary where
  choose := by realize_ppt [zeroCopathAdversary]
  guess := by
    have _ : ComputableInPolyTime
        (fun p : ℕ × Unit × PuncturedKeyWord => p.2.2.copath.head?)
        (encProd encUnary (encProd encUnit encPuncturedKeyWord)) (encOption encBits) := by
      have hcop : ComputableInPolyTime (fun p : ℕ × Unit × PuncturedKeyWord => p.2.2.copath)
          (encProd encUnary (encProd encUnit encPuncturedKeyWord)) (encList encBits) := by
        fun_prop
      exact (ComputableInPolyTime.head? encBits).comp hcop
    realize_ppt [zeroCopathAdversary]

private theorem child_zeroDoubler_eq {seed : List Bool} {b : Bool} :
    child zeroDoubler seed b = List.replicate seed.length false := by
  cases b <;>
    simp [child, selectChild, zeroDoubler, List.drop_replicate, List.take_replicate,
      show 2 * seed.length - seed.length = seed.length by lia,
      min_eq_left (by lia : seed.length ≤ 2 * seed.length)]

private theorem eval_zeroDoubler_replicate {key : List Bool} {k : ℕ} (hk : 1 ≤ k) :
    eval zeroDoubler key (List.replicate k false) = List.replicate key.length false := by
  cases k with
  | zero => lia
  | succ m =>
    clear hk
    rw [List.replicate_succ, eval_cons, child_zeroDoubler_eq]
    induction m with
    | zero => simp [eval_nil]
    | succ m ih =>
      rw [List.replicate_succ, eval_cons, child_zeroDoubler_eq, List.length_replicate, ih]

private theorem eval_bind_uniformList_decide_replicate_eq (n : ℕ) :
    (((BitString.uniformList n).bind fun y =>
      PMF.pure (decide (y = List.replicate n false))) true).toReal = (1 / 2 : ℝ) ^ n := by
  have heq :
      ((BitString.uniformList n).bind fun y =>
        PMF.pure (decide (y = List.replicate n false))) true =
        BitString.uniformList n (List.replicate n false) := by
    rw [PMF.bind_apply, tsum_eq_single (List.replicate n false)]
    · simp
    · intro y hy; simp [hy]
  rw [heq, BitString.uniformList_apply]
  simp [one_div, inv_pow]

/-- Under `zeroDoubler`, `zeroTargetAdversary` achieves exact distinguishing advantage
`1 - (1 / 2) ^ n` for every `n : ℕ`. -/
theorem advantage_pprfSelective_zeroDoubler (n : ℕ) :
    (Game.advantage
      (ProbComp.eval (pprfSelectiveRealGame zeroDoubler id zeroTargetAdversary n))
      (ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id zeroTargetAdversary n)) : ℝ) =
      1 - (1 / 2 : ℝ) ^ n := by
  have hreal :
      ProbComp.eval (pprfSelectiveRealGame zeroDoubler id zeroTargetAdversary n) true = 1 := by
    simp only [pprfSelectiveRealGame, zeroTargetAdversary, id_eq, List.length_replicate, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList,
      PMF.bind_apply]
    have hterm (key : List Bool) :
        (BitString.uniformList n) key *
            (PMF.pure (decide (eval zeroDoubler key (List.replicate n false) =
              List.replicate n false))) true =
          (BitString.uniformList n) key := by
      by_cases hk : (BitString.uniformList n) key = 0
      · simp [hk]
      · have hlen := BitString.length_of_mem_support_uniformList (by simpa using hk)
        cases n with
        | zero =>
          obtain rfl : key = [] := List.length_eq_zero_iff.mp hlen
          simp [eval_nil]
        | succ m =>
          simp [eval_zeroDoubler_replicate (Nat.succ_le_succ (Nat.zero_le m)), hlen]
    rw [tsum_congr hterm]
    exact PMF.tsum_coe _
  have hideal :
      (ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id zeroTargetAdversary n) true).toReal =
        (1 / 2 : ℝ) ^ n := by
    simp only [pprfSelectiveIdealGame, zeroTargetAdversary, id_eq, List.length_replicate,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    have hbind :
        ((BitString.uniformList n).bind fun _ =>
          (BitString.uniformList n).bind fun a_1 =>
            PMF.pure (decide (a_1 = List.replicate n false))) =
          (BitString.uniformList n).bind fun a_1 =>
            PMF.pure (decide (a_1 = List.replicate n false)) :=
      PMF.bind_const _ _
    rw [hbind]
    exact eval_bind_uniformList_decide_replicate_eq n
  simp only [Game.coe_advantage, Game.coe_succProbability, hreal, ENNReal.toReal_one, hideal]
  exact abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))

/-- Under `zeroDoubler`, `zeroCopathAdversary` achieves exact distinguishing advantage
`1 - (1 / 2) ^ n` for every `n : ℕ`. -/
theorem advantage_pprfCopath_zeroDoubler (n : ℕ) :
    (Game.advantage
      (ProbComp.eval (pprfCopathRealGame zeroDoubler id zeroCopathAdversary n))
      (ProbComp.eval (pprfCopathIdealGame id zeroCopathAdversary n)) : ℝ) =
      1 - (1 / 2 : ℝ) ^ n := by
  cases n with
  | zero =>
    simp [pprfCopathRealGame, pprfCopathIdealGame, zeroCopathAdversary, ggmPunctureWord_nil]
  | succ m =>
    have hreal :
        ProbComp.eval (pprfCopathRealGame zeroDoubler id zeroCopathAdversary (m + 1)) true = 1 := by
      simp only [pprfCopathRealGame, zeroCopathAdversary, id_eq, List.length_replicate, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList,
        PMF.bind_apply]
      have hterm (key : List Bool) :
          (BitString.uniformList (m + 1)) key *
              (PMF.pure (decide ((ggmPunctureWord zeroDoubler key
                (List.replicate (m + 1) false)).copath.head? =
                some (List.replicate (m + 1) false)))) true =
            (BitString.uniformList (m + 1)) key := by
        by_cases hk : (BitString.uniformList (m + 1)) key = 0
        · simp [hk]
        · have hlen := BitString.length_of_mem_support_uniformList (by simpa using hk)
          simp [List.replicate_succ, ggmPunctureWord_cons, child_zeroDoubler_eq, hlen]
      rw [tsum_congr hterm]
      exact PMF.tsum_coe _
    have hideal :
        (ProbComp.eval (pprfCopathIdealGame id zeroCopathAdversary (m + 1)) true).toReal =
          (1 / 2 : ℝ) ^ (m + 1) := by
      simp only [pprfCopathIdealGame, zeroCopathAdversary, id_eq, List.length_replicate, ↓reduceIte,
        OracleComp.replicate_succ, rhl_inline, -Tactic.PRHL.bindAssocNamed,
        BitString.eval_sampleList, List.head?_cons, PMF.bind_const, Option.some.injEq]
      exact eval_bind_uniformList_decide_replicate_eq (m + 1)
    simp only [Game.coe_advantage, Game.coe_succProbability, hreal, ENNReal.toReal_one, hideal]
    exact abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))

/-- Concrete finite-control refutation of selective PPRF indistinguishability for `zeroDoubler`:
the explicit uniform `StageControlProfile` `B` of `zeroTargetAdversary` satisfies
`1 - (1 / 2) ^ n ≤ ε n B` for every `n : ℕ`. -/
theorem not_pprfSelective_indistinguishableWithin_zeroDoubler :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∀ {ε : ℕ → StageControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (pprfSelectiveRealGame zeroDoubler id A n))
          (fun A n => ProbComp.eval (pprfSelectiveIdealGame zeroDoubler id A n))
          (WithinPPRFControl encPuncturedChallenge encUnit) ε →
        ∀ n : ℕ, 1 - (1 / 2 : ℝ) ^ n ≤ ε n B := by
  obtain ⟨B, hB₁, hB₂, hwB⟩ := isPPT_zeroTargetAdversary.exists_withinPPRFControl
  refine ⟨B, hB₁, hB₂, fun {ε} hsec n =>
    (advantage_pprfSelective_zeroDoubler n).symm.le.trans ?_⟩
  exact_mod_cast hsec n B zeroTargetAdversary (hwB n)

/-- Concrete PRG refutation via the PPRF reduction: `zeroDoubler` cannot satisfy concrete
`WithinDistinguisherControl` PRG indistinguishability with `2 * dyadicSize n * ε < 1 - (1 / 2) ^ n`
against the wrapped `zeroTargetAdversary` profile. -/
theorem not_prg_indistinguishableWithin_zeroDoubler :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
        PolynomiallyBounded B.guess.profile ∧
        ∀ {ε : ℕ → ControlProfile → ℝ≥0},
          Game.IndistinguishableWithin
            (fun D n => ProbComp.eval (prgRealGame zeroDoubler D n))
            (fun D n => ProbComp.eval (prgIdealGame (fun m => 2 * m) D n))
            WithinDistinguisherControl ε →
          ∀ n : ℕ,
            1 - (1 / 2 : ℝ) ^ n ≤
              2 * (dyadicSize n : ℝ) * ε n (twoStageWrapperControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, htime⟩ :=
    exists_withinControlProfile_pprfHopDistinguisher encUnit computableInPolyTime_zeroDoubler
      (by realize_ppt : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary)
  obtain ⟨B, hB₁, hB₂, hwB⟩ := isPPT_zeroTargetAdversary.exists_withinPPRFControl
  refine ⟨kGlue, sGlue, c, d, hc, hd, B, hB₁, hB₂, fun {ε} hprg n => ?_⟩
  have hle := pprfSelective_bound_of_hops zeroDoubler id zeroTargetAdversary n
    (hprg n _ _ (htime n zeroTargetAdversary B false (hwB n)))
    (hprg n _ _ (htime n zeroTargetAdversary B true (hwB n)))
  exact (advantage_pprfSelective_zeroDoubler n).symm.le.trans (by exact_mod_cast hle)

/-- Concrete finite-control refutation of co-path indistinguishability for `zeroDoubler`:
the explicit uniform `StageControlProfile` `B` of `zeroCopathAdversary` satisfies
`1 - (1 / 2) ^ n ≤ ε n B` for every `n : ℕ`. -/
theorem not_pprfCopath_indistinguishableWithin_zeroDoubler :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∀ {ε : ℕ → StageControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (pprfCopathRealGame zeroDoubler id A n))
          (fun A n => ProbComp.eval (pprfCopathIdealGame id A n))
          (WithinPPRFControl encPuncturedKeyWord encUnit) ε →
        ∀ n : ℕ, 1 - (1 / 2 : ℝ) ^ n ≤ ε n B := by
  obtain ⟨B, hB₁, hB₂, hwB⟩ := isPPT_zeroCopathAdversary.exists_withinPPRFControl
  refine ⟨B, hB₁, hB₂, fun {ε} hsec n =>
    (advantage_pprfCopath_zeroDoubler n).symm.le.trans ?_⟩
  exact_mod_cast hsec n B zeroCopathAdversary (hwB n)

private theorem not_negligible_of_half_le_advantage {f : ℕ → ℝ≥0}
    (hle : ∀ n : ℕ, 1 - (1 / 2 : ℝ) ^ n ≤ f n) :
    ¬ Negligible f := by
  refine not_negligible_of_eventually_ge (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    ((Filter.eventually_ge_atTop 1).mono fun n hn => ?_)
  rw [← NNReal.coe_le_coe]
  have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact (by norm_num at hpow ⊢; linarith : ((1 / 2 : ℝ≥0) : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ n).trans
    (hle n)

/-- `zeroDoubler` does not achieve asymptotic `GGM.SelectivePuncturedSecure`. -/
theorem not_selectivePuncturedSecure_zeroDoubler : ¬ SelectivePuncturedSecure zeroDoubler id :=
  fun hsec => not_negligible_of_half_le_advantage
    (fun n => (advantage_pprfSelective_zeroDoubler n).ge)
    (hsec encUnit zeroTargetAdversary isPPT_zeroTargetAdversary)

/-- `zeroDoubler` does not achieve asymptotic `GGM.CopathSecure`. -/
theorem not_copathSecure_zeroDoubler : ¬ CopathSecure zeroDoubler id :=
  fun hsec => not_negligible_of_half_le_advantage (fun n => (advantage_pprfCopath_zeroDoubler n).ge)
    (hsec encUnit zeroCopathAdversary isPPT_zeroCopathAdversary)

end Cslib.Crypto.GGM
