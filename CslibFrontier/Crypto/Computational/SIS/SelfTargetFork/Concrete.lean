/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.SelfTargetFork
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete Zero-Query Guessing Boundary for `SelfTargetMSIS`

Packages the `SelfTargetMSIS` random-oracle game of
`CslibFrontier/Crypto/Computational/SIS/SelfTargetFork.lean` (`[BaiEtAl2021Dilithium]`, §6.1) as
`selfTargetGame`, exposes the deterministic `0`-query adversary `zeroQueryGuessAdversary z₀`
outputting `([], Fin.snoc (fun _ : Fin k => 0) z₀)`, and proves the `|C|⁻¹` lower bound refuting
any concrete `Game.SuccWithin` bound strictly below `|C|⁻¹` that admits
`zeroQueryGuessAdversary z₀` whenever there exists an in-radius expanded challenge
`expand c₀ = some (fun j => (z₀ j : ZMod q))` (in particular, any nonzero challenge in a
Dilithium/ML-DSA challenge ball `B_τ` with `τ > 0` and `radius ≥ 1`).

## Scope note on `SelfTarget.accepts` and nonzero witnesses

`SelfTarget.accepts` in `SelfTargetFork.lean` checks only `(∀ i j, |y i j| ≤ radius)` and
`expand c = some (fun j => (y (Fin.last k) j : ZMod q))`, without an explicit `y ≠ 0` guard: thus
`y = 0` is accepted whenever `0 ∈ Im(expand)` (even at `radius = 0`). Whenever `0 ∉ Im(expand)`
(such as `SampleInBall` into `B_τ` with `τ > 0` and `q > 1`), every accepted witness is
automatically nonzero (`y ≠ 0`) and `radius = 0` has exact success probability `0`
(`succProbability_selfTargetGame_zero_radius_eq_zero`).

## Main definitions

* `Cslib.Crypto.ModuleSIS.SelfTarget.selfTargetGame`: the `SelfTargetMSIS` ROM experiment
  packaged as a `Game`.
* `Cslib.Crypto.ModuleSIS.SelfTarget.zeroQueryGuessAdversary`: deterministic `0`-query adversary
  parameterized by `z₀ : Fin n → ℤ`, returning `([], Fin.snoc (fun _ : Fin k => 0) z₀)`.

## Main results

* `Cslib.Crypto.ModuleSIS.SelfTarget.isQueryBounded_zeroQueryGuessAdversary`:
  `zeroQueryGuessAdversary z₀` makes `0` oracle queries on every matrix and coin state.
* `Cslib.Crypto.ModuleSIS.SelfTarget.inv_card_le_succProbability_selfTargetGame_zeroQueryGuess`:
  `|C|⁻¹ ≤ succProbability` lower bound whenever `z₀` satisfies `∀ j, |z₀ j| ≤ radius` and
  `expand c₀ = some (fun j => (z₀ j : ZMod q))`.
* `Cslib.Crypto.ModuleSIS.SelfTarget.not_selfTarget_succWithin_of_zeroQueryGuess`: concrete
  `Game.SuccWithin` refutation for arbitrary `(Within, ε)` admitting `zeroQueryGuessAdversary z₀`
  with `ε κ r < |C|⁻¹` and an in-radius expanded challenge `z₀`.
* `Cslib.Crypto.ModuleSIS.SelfTarget.succProbability_selfTargetGame_zero_radius_eq_zero`:
  when `0 ∉ Im(expand)`, every adversary has exact success probability `0` at `radius = 0`.

## References

* [S. Bai et al., *CRYSTALS-Dilithium Algorithm Specifications and Supporting
  Documentation*][BaiEtAl2021Dilithium] (§6.1, Classical Hardness of SelfTargetMSIS)
-/

public section

namespace Cslib.Crypto.ModuleSIS.SelfTarget

open Probability OracleComp Protocols
open scoped ENNReal NNReal

section ConcreteZeroQuery

/-- The `SelfTargetMSIS` ROM experiment packaged as a `Game`: draw a public matrix `A ← matrices`,
run `game expand radius coins adv A` against a lazy random oracle, and verify `accepts`. -/
@[expose] noncomputable def selfTargetGame {d k n q : ℕ} {C Coins : Type}
    [Fintype C] [Nonempty C] (expand : C → Option (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins) (adv : Adversary d k n q C Coins) (_ : ℕ) : Game :=
  matrices.bind (game expand radius coins adv)

/-- Deterministic `0`-query self-target adversary guessing the empty message and witness
`Fin.snoc (fun _ : Fin k => 0) z₀` with last polynomial `z₀` (nonzero whenever `z₀ ≠ 0`). -/
@[expose] def zeroQueryGuessAdversary {d k n q : ℕ} {C Coins : Type}
    (z₀ : Fin n → ℤ) : Adversary d k n q C Coins :=
  fun _ _ => pure ([], Fin.snoc (fun _ : Fin k => 0) z₀)

/-- `zeroQueryGuessAdversary z₀` makes `0` random-oracle queries for every matrix and coin outcome.
-/
theorem isQueryBounded_zeroQueryGuessAdversary {d k n q : ℕ} {C Coins : Type}
    (z₀ : Fin n → ℤ) (A : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)) (s : Coins) :
    (zeroQueryGuessAdversary (d := d) (k := k) (n := n) (q := q) (C := C) (Coins := Coins)
      z₀ A s).IsQueryBounded 0 :=
  .pure _ 0

/-- **`0`-query guessing lower bound**: for any integer challenge polynomial `z₀` within `radius`
satisfying `expand c₀ = some (fun j => (z₀ j : ZMod q))` (covering nonzero challenges in `B_τ` for
`τ > 0`, `radius ≥ 1` where `0 ∉ Im(expand)`), `zeroQueryGuessAdversary z₀` succeeds in
`selfTargetGame` with probability at least `|C|⁻¹` at every security parameter `κ`. -/
theorem inv_card_le_succProbability_selfTargetGame_zeroQueryGuess {d k n q : ℕ} {C Coins : Type}
    [Fintype C] [Nonempty C]
    (expand : C → Option (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins) (z₀ : Fin n → ℤ) (hz₀ : ∀ j, |z₀ j| ≤ radius)
    (c₀ : C) (hc₀ : expand c₀ = some (fun j => (z₀ j : ZMod q))) (κ : ℕ) :
    (Fintype.card C : ℝ≥0)⁻¹ ≤
      Game.succProbability (selfTargetGame expand radius matrices coins
        (zeroQueryGuessAdversary z₀) κ) := by
  classical
  let y₀ : Fin (k + 1) → Fin n → ℤ := Fin.snoc (fun _ : Fin k => 0) z₀
  have hbd : ∀ i j, |y₀ i j| ≤ (radius : ℤ) := by
    intro i j
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simpa [y₀] using hz₀ j
    · simp [y₀]
  have hacc : accepts expand radius y₀ c₀ = true := by
    simp [accepts, hbd, y₀, hc₀]
  have htot : ((Fintype.card C : ℝ≥0∞)⁻¹) ≤
      (selfTargetGame expand radius matrices coins (zeroQueryGuessAdversary z₀) κ) true := by
    rw [selfTargetGame]
    refine Probability.PMF.le_bind_apply_on_support matrices fun A _ => ?_
    rw [game]
    refine Probability.PMF.le_bind_apply_on_support coins fun _ _ => ?_
    let pt : Point d n q := ⟨[], product A y₀⟩
    have hfresh : ROMSignature.oracle C pt [] =
        (PMF.uniformOfFintype C).bind fun c => PMF.pure (c, [(pt, c)]) :=
      ROMSignature.run_oracle_of_lookup_eq_none rfl
    simp only [zeroQueryGuessAdversary, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, OracleComp.interpret_pure, StateT.run_pure,
      PMF.pure_bind, hfresh, PMF.bind_bind, PMF.bind_apply, PMF.pure_apply, y₀, pt]
    refine le_trans ?_ (le_tsum _ c₀)
    simp [hacc, y₀, PMF.uniformOfFintype_apply]
  ennreal_to_nnreal [Game.succProbability] using htot

/-- **Concrete `0`-query guessing refutation**: for any `(Within, ε)` admitting
`zeroQueryGuessAdversary z₀` at `(κ, r)` with `ε κ r < |C|⁻¹`, `Game.SuccWithin` fails whenever
`z₀` lies within `radius` and `expand c₀ = some (fun j => (z₀ j : ZMod q))`. -/
theorem not_selfTarget_succWithin_of_zeroQueryGuess {d k n q : ℕ} {C Coins : Type}
    {Resource : Type*} [Fintype C] [Nonempty C]
    (expand : C → Option (Fin n → ZMod q)) (radius : ℕ)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins)
    {Within : ℕ → Resource → Adversary d k n q C Coins → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (z₀ : Fin n → ℤ) (hz₀ : ∀ j, |z₀ j| ≤ radius)
    (c₀ : C) (hc₀ : expand c₀ = some (fun j => (z₀ j : ZMod q)))
    (hadmit : Within κ r (zeroQueryGuessAdversary z₀))
    (hε : ε κ r < (Fintype.card C : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (selfTargetGame expand radius matrices coins) Within ε := by
  intro h
  have hle := (inv_card_le_succProbability_selfTargetGame_zeroQueryGuess expand radius matrices
    coins z₀ hz₀ c₀ hc₀ κ).trans (h κ r (zeroQueryGuessAdversary z₀) hadmit)
  exact not_lt_of_ge hle hε

/-- When `0 ∉ Im(expand)`, every accepting witness is nonzero and `selfTargetGame` at `radius = 0`
has exact success probability `0` for every adversary. -/
theorem succProbability_selfTargetGame_zero_radius_eq_zero
    {d k n q : ℕ} {C Coins : Type} [Fintype C] [Nonempty C]
    (expand : C → Option (Fin n → ZMod q))
    (hzero : ∀ c, expand c ≠ some 0)
    (matrices : PMF (Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)))
    (coins : PMF Coins) (adv : Adversary d k n q C Coins) (κ : ℕ) :
    Game.succProbability (selfTargetGame expand 0 matrices coins adv κ) = 0 := by
  have hrej (y : Fin (k + 1) → Fin n → ℤ) (c : C) : accepts expand 0 y c = false := by
    rw [accepts, decide_eq_false_iff_not]
    rintro ⟨hbd, hexp⟩
    have hy0 : (fun j => (y (Fin.last k) j : ZMod q)) = 0 := by
      funext j
      have h0 : y (Fin.last k) j = 0 := abs_nonpos_iff.mp (by simpa using hbd (Fin.last k) j)
      simp [h0]
    exact hzero c (hy0 ▸ hexp)
  have hgameA (A : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)) :
      game expand 0 coins adv A = PMF.pure false := by
    simp only [game, hrej, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.bind_const]
  have hgame : selfTargetGame expand 0 matrices coins adv κ = PMF.pure false := by
    rw [selfTargetGame, show game expand 0 coins adv = fun _ => PMF.pure false from funext hgameA,
      PMF.bind_const]
  simp [Game.succProbability, hgame, PMF.pure_apply]

end ConcreteZeroQuery

end Cslib.Crypto.ModuleSIS.SelfTarget
