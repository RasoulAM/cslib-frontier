/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Uniform index guessing over optional and multi-slot witnesses

Guessing-loss lemmas relating a winning event that yields an optional or bounded-index witness to
the experiment that draws a uniform index in advance. They complement
`CslibFrontier.Crypto.Game.UniformGuess` (guessing an independent uniform secret) and
`CslibFrontier.Crypto.Game.Hybrid` (`Game.sum_succProbability_le_mul_uniform`) without dependent
equality casts on `Fin`:

* `succProbability_map_isSome_eq_card_mul_uniform_guess` lifts
  `Probability.PMF.map_fst_apply_true_eq_card_mul_uniform_guess` to `Game.succProbability` on
  `PMF (Option ι)`.
* `succProbability_map_le_mul_uniform_of_exists` combines a pointwise existential cover over
  indices `j < k` (`k ≤ N`, including `k = 0` and padded ranges such as `dyadicSize k`) with
  per-slot `Game.succProbability` bounds against a uniform draw from `Fin N`.

This module is library infrastructure with no new definitions or cited theorem endpoints.

## Main results

* `Cslib.Crypto.Game.succProbability_map_isSome_eq_card_mul_uniform_guess`: exact `|ι|`-factor
  `ℝ≥0` identity for guessing a `some`-valued witness in `PMF (Option ι)`.
* `Cslib.Crypto.Game.succProbability_map_le_mul_uniform_of_exists`: `N`-factor `ℝ≥0` guessing
  bound from a `j < k` (`k ≤ N`) witness cover and per-slot game bounds.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Exact uniform-guessing identity for an optional witness: the probability that
`μ : PMF (Option ι)` produces `some _` equals `Fintype.card ι` times the probability that an
independent uniform draw `j : ι` matches it. -/
theorem succProbability_map_isSome_eq_card_mul_uniform_guess {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (μ : PMF (Option ι)) :
    succProbability (μ.map Option.isSome) =
      (Fintype.card ι : ℝ≥0) *
        succProbability ((PMF.uniformOfFintype ι).bind fun j =>
          μ.map fun o => decide (o = some j)) := by
  have ⟨i₀⟩ : Nonempty ι := inferInstance
  have hmatch (j : ι) (o : Option ι) :
      (o.isSome && decide (o.getD i₀ = j)) = decide (o = some j) := by
    cases o <;> simp
  have h : (μ.map Option.isSome) true =
      (Fintype.card ι : ℝ≥0∞) *
        ((PMF.uniformOfFintype ι).bind fun j => μ.map fun o => decide (o = some j)) true := by
    simpa only [PMF.map_comp, Function.comp_def, hmatch] using
      Probability.PMF.map_fst_apply_true_eq_card_mul_uniform_guess
        (μ.map fun o => (o.isSome, o.getD i₀))
  ennreal_to_nnreal [succProbability] using h

/-- Multi-slot uniform guessing bound with optional range padding (`k ≤ N`): if every supported
outcome of `μ` satisfying `win` satisfies `slotWin j` for some `j < k`, and each slot game
`μ.map (slotWin j)` succeeds with probability at most `trial j`, then `μ.map win` succeeds with
probability at most `N` times running `trial` at a uniform index in `Fin N`. -/
theorem succProbability_map_le_mul_uniform_of_exists {α : Type*} {k N : ℕ} [NeZero N]
    (hk : k ≤ N) (μ : PMF α) {win : α → Bool} (slotWin : ℕ → α → Bool) (trial : ℕ → Game)
    (hcover : ∀ a ∈ μ.support, win a = true → ∃ j < k, slotWin j a = true)
    (hslot : ∀ j < k, succProbability (μ.map (slotWin j)) ≤ succProbability (trial j)) :
    succProbability (μ.map win) ≤
      (N : ℝ≥0) * succProbability ((PMF.uniformOfFintype (Fin N)).bind fun i => trial i.val) := by
  have hsum : (μ.map win) true ≤ ∑ j ∈ Finset.range k, (μ.map (slotWin j)) true :=
    Probability.PMF.map_true_le_sum μ (Finset.range k) fun a ha hw =>
      let ⟨j, hj, hja⟩ := hcover a ha hw
      ⟨j, Finset.mem_range.mpr hj, hja⟩
  have hnn : succProbability (μ.map win) ≤
      ∑ j ∈ Finset.range k, succProbability (μ.map (slotWin j)) := by
    ennreal_to_nnreal [succProbability] using hsum
  exact hnn.trans <|
    (Finset.sum_le_sum fun j hj => hslot j (Finset.mem_range.mp hj)).trans
      (sum_succProbability_le_mul_uniform (Finset.range k) (Finset.range_mono hk) trial)

-- Boundary witness: empty witness range `k = 0` inside a nonempty padded domain `N = 1`.
private example (trial : ℕ → Game) :
    succProbability ((PMF.pure ()).map fun _ => false) ≤
      (1 : ℝ≥0) * succProbability ((PMF.uniformOfFintype (Fin 1)).bind fun i => trial i.val) := by
  simpa only [Nat.cast_one] using
    succProbability_map_le_mul_uniform_of_exists (k := 0) (N := 1) (Nat.zero_le 1)
      (PMF.pure ()) (fun _ _ => false) trial
      (fun _ _ h => (Bool.false_ne_true h).elim) (fun _ hj => (Nat.not_lt_zero _ hj).elim)

-- Boundary witness: `Option.none` and `Option.some` on `Fin 3` are both exact.
private example :
    (succProbability ((PMF.pure (none : Option (Fin 3))).map Option.isSome) =
      (3 : ℝ≥0) * succProbability ((PMF.uniformOfFintype (Fin 3)).bind
        fun j => (PMF.pure (none : Option (Fin 3))).map fun o => decide (o = some j))) ∧
    (succProbability ((PMF.pure (some (1 : Fin 3))).map Option.isSome) =
      (3 : ℝ≥0) * succProbability ((PMF.uniformOfFintype (Fin 3)).bind
        fun j => (PMF.pure (some (1 : Fin 3))).map fun o => decide (o = some j))) :=
  ⟨by simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      succProbability_map_isSome_eq_card_mul_uniform_guess (PMF.pure (none : Option (Fin 3))),
   by simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      succProbability_map_isSome_eq_card_mul_uniform_guess (PMF.pure (some (1 : Fin 3)))⟩

end Cslib.Crypto.Game
