/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.FrameproofCode
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Concrete collusion-framing security and sharpness for frameproof codes

This module packages the combinatorial collusion-resistance criterion `IsFrameproof` of
`CslibFrontier/Crypto/Primitives/FrameproofCode.lean` into a concrete resource-indexed security
game (`framingGame`, `Cslib.Crypto.Game.SuccWithin`) and explicit probability-`1` constant-witness
attacks (`framingForager`).

* **Submission and winning condition:** `FramingAttempt` pairs a colluding coalition `coalition`
  with a candidate pirate word `word`, and `FramingAttempt.IsValid` states the winning condition
  (`coalition ⊆ Γ`, `coalition.card ≤ c`, `word ∈ Γ`, `word ∉ coalition`, and
  `InFeasibleSet coalition word`), evaluated once by `framingGame` and shared by every proof.
* **Positive transfer:** `succWithin_framingGame_of_isFrameproof` lifts `(∀ n, IsFrameproof (c n)
  (Γ n))` to a `0`-error `Game.SuccWithin` bound against arbitrary `{Within}`. Combinatorial
  criteria in `FrameproofCode.lean` (`IsIPP.isFrameproof`, `IsTraceable.isIPP`,
  `isFrameproof_of_hammingDist`, `isFrameproof_reedSolomon`) feed directly into this theorem.
* **Negative bounds and witness admission:** `eval_framingGame_forager` and
  `succProbability_framingGame_forager_eq_one` show that any valid `FramingAttempt` defines a
  constant adversary `framingForager` winning with probability `1`; when `IsFrameproof` fails,
  `exists_framingForager_of_not_isFrameproof` exhibits such an attacker, and
  `not_succWithin_framingGame_of_forager` refutes `Game.SuccWithin (framingGame c Γ) Within ε`
  conditionally under explicit witness admission (`Within n r (framingForager attempt)`) and strict
  threshold (`ε n r < 1`) hypotheses (for an empty admitted class `Within`, `Game.SuccWithin` holds
  vacuously).
* **Empty-coordinate boundary:** when `ι` is empty, `inFeasibleSet_empty_iff` gives
  `InFeasibleSet ∅ w`, so at budget `0` any nonempty code `Γ n` admits the valid framing attempt
  `⟨∅, w⟩` (`w ∈ Γ n`), yielding framing probability `1`.

## Main definitions

* `Cslib.Crypto.Primitives.FrameproofCode.FramingAttempt`: framing submission with named fields
  `coalition` and `word`.
* `Cslib.Crypto.Primitives.FrameproofCode.FramingAttempt.IsValid`: single winning predicate for a
  framing submission against `(c, Γ)`.
* `Cslib.Crypto.Primitives.FrameproofCode.framingGame`: coalitional framing game evaluating
  `FramingAttempt.IsValid (c n) (Γ n)`.
* `Cslib.Crypto.Primitives.FrameproofCode.framingForager`: deterministic adversary returning a fixed
  `FramingAttempt`.

## Main results

* `Cslib.Crypto.Primitives.FrameproofCode.FramingAttempt.not_isValid_of_isFrameproof`:
  `c`-frameproof codes admit no valid framing attempt.
* `Cslib.Crypto.Primitives.FrameproofCode.succWithin_framingGame_of_isFrameproof`:
  `c n`-frameproofness gives `0`-error concrete `Game.SuccWithin` against arbitrary `{Within}`.
* `Cslib.Crypto.Primitives.FrameproofCode.succProbability_framingGame_forager_eq_one`,
  `Cslib.Crypto.Primitives.FrameproofCode.not_succWithin_framingGame_of_forager`,
  `Cslib.Crypto.Primitives.FrameproofCode.exists_framingForager_of_not_isFrameproof`: exact
  probability-`1` framing attacks and conditional `Game.SuccWithin` refutations (requiring witness
  admission `Within n r (framingForager attempt)` and `ε n r < 1`) when `IsFrameproof` fails.
-/

public section

namespace Cslib.Crypto.Primitives.FrameproofCode

open Cslib.Crypto Probability
open scoped NNReal

section FramingGame

variable {ι α : Type*}

/-- Framing attempt submitted by an adversary, naming the colluding coalition and candidate pirate
word. -/
structure FramingAttempt (ι α : Type*) where
  /-- Coalition of colluding codewords. -/
  coalition : Finset (ι → α)
  /-- Candidate pirate word produced by the coalition. -/
  word : ι → α

/-- Winning condition for a framing attempt against code `Γ` and coalition-size bound `c`:
`attempt.coalition ⊆ Γ`, `attempt.coalition.card ≤ c`, `attempt.word ∈ Γ`,
`attempt.word ∉ attempt.coalition`, and `InFeasibleSet attempt.coalition attempt.word`. -/
@[expose] def FramingAttempt.IsValid (c : ℕ) (Γ : Finset (ι → α))
    (attempt : FramingAttempt ι α) : Prop :=
  attempt.coalition ⊆ Γ ∧ attempt.coalition.card ≤ c ∧ attempt.word ∈ Γ ∧
    attempt.word ∉ attempt.coalition ∧ InFeasibleSet attempt.coalition attempt.word

/-- A `c`-frameproof code admits no valid framing attempt. -/
theorem FramingAttempt.not_isValid_of_isFrameproof {c : ℕ} {Γ : Finset (ι → α)}
    (hfp : IsFrameproof c Γ) (attempt : FramingAttempt ι α) :
    ¬ attempt.IsValid c Γ := by
  rintro ⟨hCsub, hCcard, hwΓ, hwC, hwFeas⟩
  exact hwC (hfp attempt.coalition hCsub hCcard attempt.word hwΓ hwFeas)

/-- Coalitional framing game for code family `Γ` and coalition-size bound `c`: adversary `A`
outputs a `FramingAttempt` and wins when `attempt.IsValid (c n) (Γ n)`. -/
@[expose] noncomputable def framingGame (c : ℕ → ℕ) (Γ : ℕ → Finset (ι → α))
    (A : ℕ → ProbComp (FramingAttempt ι α)) (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (ProbComp.eval (A n)).map fun attempt => decide (attempt.IsValid (c n) (Γ n))

/-- Deterministic framing adversary outputting a fixed `FramingAttempt`. -/
@[expose] def framingForager (attempt : FramingAttempt ι α) : ℕ → ProbComp (FramingAttempt ι α) :=
  fun _ => pure attempt

@[simp]
theorem eval_framingGame_forager (c : ℕ → ℕ) (Γ : ℕ → Finset (ι → α))
    (attempt : FramingAttempt ι α) (n : ℕ) :
    framingGame c Γ (framingForager attempt) n =
      @PMF.pure Bool
        (@decide (attempt.IsValid (c n) (Γ n)) (Classical.propDecidable _)) := by
  simp only [framingGame, framingForager, pmf_norm]

/-- Exact probability-`1` framing attack when `attempt.IsValid (c n) (Γ n)` holds. -/
theorem succProbability_framingGame_forager_eq_one {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)}
    {attempt : FramingAttempt ι α} {n : ℕ} (hvalid : attempt.IsValid (c n) (Γ n)) :
    Game.succProbability (framingGame c Γ (framingForager attempt) n) = 1 :=
  Game.succProbability_eq_one_iff.mpr <| by
    rw [eval_framingGame_forager, @decide_eq_true _ (Classical.propDecidable _) hvalid]

/-- When `Γ n` is `c n`-frameproof at every parameter `n`, every adversary has success probability
`0` in `framingGame c Γ`. -/
theorem succWithin_framingGame_of_isFrameproof {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (FramingAttempt ι α)) → Prop}
    {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)}
    (hfp : ∀ n, IsFrameproof (c n) (Γ n)) :
    Game.SuccWithin (framingGame c Γ) Within (fun _ _ => 0) :=
  fun n _ _ _ => (Game.succProbability_eq_zero_of_support <| by
    simp [framingGame, FramingAttempt.not_isValid_of_isFrameproof (hfp n)]).le

/-- Conditional refutation over arbitrary `{Within}`: if `attempt.IsValid (c n) (Γ n)` holds and
`framingForager attempt` is admitted within budget at `(n, r)` with `ε n r < 1`, then
`Game.SuccWithin (framingGame c Γ) Within ε` fails. -/
theorem not_succWithin_framingGame_of_forager {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (FramingAttempt ι α)) → Prop}
    {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)} {ε : ℕ → Resource → ℝ≥0}
    {attempt : FramingAttempt ι α} {n : ℕ} {r : Resource}
    (hvalid : attempt.IsValid (c n) (Γ n))
    (hw : Within n r (framingForager attempt)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (framingGame c Γ) Within ε := by
  intro hsucc
  have hle := hsucc n r (framingForager attempt) hw
  rw [succProbability_framingGame_forager_eq_one hvalid] at hle
  exact not_lt_of_ge hle hlt

/-- If `Γ n` fails `c n`-frameproofness, there exists an explicit `framingForager` achieving
success probability `1`. -/
theorem exists_framingForager_of_not_isFrameproof {c : ℕ → ℕ} {Γ : ℕ → Finset (ι → α)} {n : ℕ}
    (hnfp : ¬ IsFrameproof (c n) (Γ n)) :
    ∃ attempt : FramingAttempt ι α,
      Game.succProbability (framingGame c Γ (framingForager attempt) n) = 1 := by
  unfold IsFrameproof at hnfp
  push Not at hnfp
  obtain ⟨C, hCsub, hCcard, w, hwΓ, hwFeas, hwC⟩ := hnfp
  exact ⟨⟨C, w⟩, succProbability_framingGame_forager_eq_one ⟨hCsub, hCcard, hwΓ, hwC, hwFeas⟩⟩

end FramingGame

end Cslib.Crypto.Primitives.FrameproofCode
