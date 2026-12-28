/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.HORS
public import CslibFrontier.Probability.Product
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PRHL

/-!
# Concrete query-bounded and parameter-indexed subset-resilience security for HORS signatures

This module lifts the finite combinatorial subset-resilience core in
`CslibFrontier/Crypto/Primitives/HORS.lean` into concrete `Game.SuccWithin` bounds over
arbitrary concrete resource predicates `(Resource, Within)`, together with tightness and
non-vacuity boundary refutations:

* **Single-challenge concrete subset resilience** (`succWithin_horsTupleSubsetGame`,
  `succWithin_horsPowersetSubsetGame`): bounds `((r n * k n) / t n) ^ k n` (with replacement) and
  `Nat.choose (r n * k n) (k n) / Nat.choose (t n) (k n)` (without replacement) for any strategy
  choosing `r n` revealed messages before a fresh random `k n`-index target hash.
* **Multi-query `q n`-attempt union bounds** (`succWithin_horsTupleMultiQueryGame`,
  `succWithin_horsPowersetMultiQueryGame`): factor-`q n` concrete union bounds across `q n`
  independent fresh target index draws.
* **Revealed-key subset-covering unforgeability** (`succWithin_horsSubsetForgeryGame`): connects
  HORS verification (`verify`, `pkGen`) and the injective-key converse
  (`subset_of_verify_of_injective_pk`) to bound any `HorsForgeryAdversary` choosing `r n` revealed
  messages by `((r n * k n) / t n) ^ k n`.
* **Non-vacuity boundary refutations** (`not_succWithin_horsTupleSubsetGame_of_cover`,
  `not_succWithin_horsTupleSubsetGame_zero`): verify failure at probability `1` when `r * k ≥ t`
  covers `Fin t` or when `k = 0`.

## Scope

* Message selection is non-adaptive: `A n` (or `A.chooseMsgs n`) commits to `r n` revealed
  messages once before the target hash `h` (or `hStar`) is sampled (adaptive signing-oracle and
  hash-based signature reductions are tracked in #5293, #5776, and #4088).
* `horsTupleMultiQueryGame` and `horsPowersetMultiQueryGame` model `q n` independent non-adaptive
  target draws (`Fin (q n)`), rather than adaptive signing oracle queries (#5293, #5776, #4088).
* `horsSubsetForgeryGame` formalizes revealed-key subset-covering unforgeability:
  `succWithin_horsSubsetForgeryGame` assumes injective `pkGen (f n) (sk n)` and explicitly
  requires the adversary to output revealed secret keys (`∀ i, ∃ idx ∈ revealedIndices (H n) msgs,
  σ i = sk n idx`). It does not model one-wayness of `f` or full EUF-CMA security against
  key-inverting adversaries (tracked in #5293 and #5776).

## Main definitions

* `Cslib.Crypto.HORS.horsTupleSubsetGame`,
  `Cslib.Crypto.HORS.horsTupleMultiQueryGame`: single- and `q`-attempt tuple subset-resilience
  games.
* `Cslib.Crypto.HORS.horsPowersetSubsetGame`,
  `Cslib.Crypto.HORS.horsPowersetMultiQueryGame`: single- and `q`-attempt distinct-`k`-subset
  games.
* `Cslib.Crypto.HORS.HorsForgeryAdversary`,
  `Cslib.Crypto.HORS.horsSubsetForgeryGame`: revealed-key forgery adversary and `Game`.

## Main results

* `Cslib.Crypto.HORS.succWithin_horsTupleSubsetGame`,
  `Cslib.Crypto.HORS.succWithin_horsTupleMultiQueryGame`,
  `Cslib.Crypto.HORS.succWithin_horsPowersetSubsetGame`,
  `Cslib.Crypto.HORS.succWithin_horsPowersetMultiQueryGame`,
  `Cslib.Crypto.HORS.succWithin_horsSubsetForgeryGame`: concrete `Game.SuccWithin` bounds.
* `Cslib.Crypto.HORS.not_succWithin_horsTupleSubsetGame_of_cover`,
  `Cslib.Crypto.HORS.not_succWithin_horsTupleSubsetGame_zero`: boundary refutations.
-/

public section

namespace Cslib.Crypto.HORS

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section SubsetGames

/-- Single-challenge with-replacement HORS subset-resilience `Game`: an adversary distribution `A n`
chooses `r n` signed messages `msgs`, and wins if a fresh uniform `k n`-tuple lands in
`revealedIndices (H n) msgs`. -/
@[expose] noncomputable def horsTupleSubsetGame {M : ℕ → Type} (r t k : ℕ → ℕ) [∀ n, NeZero (t n)]
    (H : ∀ n, M n → Fin (k n) → Fin (t n)) (A : ∀ n, PMF (Fin (r n) → M n)) (n : ℕ) :
    Game :=
  (A n).bind fun msgs =>
    (PMF.uniformOfFintype (Fin (k n) → Fin (t n))).map fun h =>
      decide (∀ i : Fin (k n), h i ∈ revealedIndices (H n) msgs)

/-- Multi-attempt with-replacement HORS subset-resilience `Game` over `q n` independent fresh
uniform `k n`-tuples. -/
@[expose] noncomputable def horsTupleMultiQueryGame {M : ℕ → Type} (r t k q : ℕ → ℕ)
    [∀ n, NeZero (t n)] (H : ∀ n, M n → Fin (k n) → Fin (t n)) (A : ∀ n, PMF (Fin (r n) → M n))
    (n : ℕ) : Game :=
  (A n).bind fun msgs =>
    (PMF.uniformOfFintype (Fin (q n) → Fin (k n) → Fin (t n))).map fun hs =>
      decide (∃ u : Fin (q n), ∀ i : Fin (k n), hs u i ∈ revealedIndices (H n) msgs)

/-- Single-challenge without-replacement HORS subset-resilience `Game`: an adversary `A n`
chooses `r n` messages, and wins if a fresh uniform distinct `k n`-subset of `Fin (t n)` lands
inside `revealedIndices (H n) msgs`. -/
@[expose] noncomputable def horsPowersetSubsetGame {M : ℕ → Type} (r t k : ℕ → ℕ)
    (hk : ∀ n, k n ≤ t n) (H : ∀ n, M n → Fin (k n) → Fin (t n))
    (A : ∀ n, PMF (Fin (r n) → M n)) (n : ℕ) : Game :=
  (A n).bind fun msgs =>
    (PMF.uniformOfFinset ((Finset.univ : Finset (Fin (t n))).powersetCard (k n))
      (Finset.powersetCard_nonempty.mpr ((hk n).trans_eq
        ((Finset.card_univ (α := Fin (t n))).trans (Fintype.card_fin (t n))).symm))).map
      fun S => decide (S ⊆ revealedIndices (H n) msgs)

/-- Multi-attempt without-replacement HORS subset-resilience `Game` over `q n` independent fresh
uniform distinct `k n`-subsets of `Fin (t n)`. -/
@[expose] noncomputable def horsPowersetMultiQueryGame {M : ℕ → Type} (r t k q : ℕ → ℕ)
    (hk : ∀ n, k n ≤ t n) (H : ∀ n, M n → Fin (k n) → Fin (t n))
    (A : ∀ n, PMF (Fin (r n) → M n)) (n : ℕ) : Game :=
  let draw := PMF.uniformOfFinset ((Finset.univ : Finset (Fin (t n))).powersetCard (k n))
    (Finset.powersetCard_nonempty.mpr
      ((hk n).trans_eq ((Finset.card_univ (α := Fin (t n))).trans (Fintype.card_fin (t n))).symm))
  (A n).bind fun msgs =>
    (Cslib.Probability.PMF.pi (fun _ : Fin (q n) => draw)).map fun Ss =>
      decide (∃ u : Fin (q n), Ss u ⊆ revealedIndices (H n) msgs)

/-- Concrete `Game.SuccWithin` bound `((r n * k n) / t n) ^ (k n)` for `horsTupleSubsetGame` over
arbitrary `(Resource, Within)`. -/
theorem succWithin_horsTupleSubsetGame {M : ℕ → Type} {Resource : Type*}
    (r t k : ℕ → ℕ) [∀ n, NeZero (t n)] (H : ∀ n, M n → Fin (k n) → Fin (t n))
    {Within : ℕ → Resource → (∀ n, PMF (Fin (r n) → M n)) → Prop} :
    Game.SuccWithin (horsTupleSubsetGame r t k H) Within
      (fun n _ => (((r n * k n : ℕ) : ℝ≥0) / (t n : ℝ≥0)) ^ (k n)) := by
  intro n _ A _
  dsimp only [horsTupleSubsetGame]
  have hle : ((A n).bind fun msgs =>
      (PMF.uniformOfFintype (Fin (k n) → Fin (t n))).map fun h =>
        decide (∀ i : Fin (k n), h i ∈ revealedIndices (H n) msgs)) true ≤
      (((r n * k n : ℕ) : ℝ≥0∞) / (t n : ℝ≥0∞)) ^ (k n) :=
    Cslib.Probability.PMF.bind_apply_le_on_support (A n) fun msgs _ => by
      rw [PMF.map, Function.comp_def, Cslib.Probability.PMF.bind_pure_decide_apply_true]
      simpa only [decide_eq_true_eq] using uniformTuple_subset_revealedIndices_le (H n) msgs
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Concrete `q n`-attempt union bound `q n * ((r n * k n) / t n) ^ (k n)` in `Game.SuccWithin`
for `horsTupleMultiQueryGame` over arbitrary `(Resource, Within)`. -/
theorem succWithin_horsTupleMultiQueryGame {M : ℕ → Type} {Resource : Type*}
    (r t k q : ℕ → ℕ) [∀ n, NeZero (t n)] (H : ∀ n, M n → Fin (k n) → Fin (t n))
    {Within : ℕ → Resource → (∀ n, PMF (Fin (r n) → M n)) → Prop} :
    Game.SuccWithin (horsTupleMultiQueryGame r t k q H) Within
      (fun n _ => (q n : ℝ≥0) * (((r n * k n : ℕ) : ℝ≥0) / (t n : ℝ≥0)) ^ (k n)) := by
  intro n _ A _
  dsimp only [horsTupleMultiQueryGame]
  have hle := Cslib.Probability.PMF.bind_apply_le_on_support (A n) (f := fun msgs =>
      (PMF.uniformOfFintype (Fin (q n) → Fin (k n) → Fin (t n))).map fun hs =>
        decide (∃ u : Fin (q n), ∀ i : Fin (k n), hs u i ∈ revealedIndices (H n) msgs))
      (c := (q n : ℝ≥0∞) * ((((r n * k n : ℕ) : ℝ≥0∞) / (t n : ℝ≥0∞)) ^ (k n))) fun msgs _ => by
    rw [PMF.map, Function.comp_def, Cslib.Probability.PMF.bind_pure_decide_apply_true,
      ← Cslib.Probability.PMF.pi_uniformOfFintype]
    refine (Cslib.Probability.PMF.toOuterMeasure_pi_exists_le
      (fun _ : Fin (q n) => PMF.uniformOfFintype (Fin (k n) → Fin (t n)))
      (fun _ => {h : Fin (k n) → Fin (t n) |
        ∀ i : Fin (k n), h i ∈ revealedIndices (H n) msgs})).trans ?_
    calc
      ∑ _u : Fin (q n), (PMF.uniformOfFintype (Fin (k n) → Fin (t n))).toOuterMeasure
          {h | ∀ i : Fin (k n), h i ∈ revealedIndices (H n) msgs}
        ≤ ∑ _u : Fin (q n), ((((r n * k n : ℕ) : ℝ≥0∞) / (t n : ℝ≥0∞)) ^ (k n)) :=
          Finset.sum_le_sum fun _ _ => uniformTuple_subset_revealedIndices_le (H n) msgs
      _ = (q n : ℝ≥0∞) * ((((r n * k n : ℕ) : ℝ≥0∞) / (t n : ℝ≥0∞)) ^ (k n)) := by
          simp
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Concrete `Game.SuccWithin` bound `Nat.choose (r n * k n) (k n) / Nat.choose (t n) (k n)`
for without-replacement `horsPowersetSubsetGame` over arbitrary `(Resource, Within)`. -/
theorem succWithin_horsPowersetSubsetGame {M : ℕ → Type} {Resource : Type*}
    (r t k : ℕ → ℕ) (hk : ∀ n, k n ≤ t n) (H : ∀ n, M n → Fin (k n) → Fin (t n))
    {Within : ℕ → Resource → (∀ n, PMF (Fin (r n) → M n)) → Prop} :
    Game.SuccWithin (horsPowersetSubsetGame r t k hk H) Within
      (fun n _ => (Nat.choose (r n * k n) (k n) : ℝ≥0) / (Nat.choose (t n) (k n) : ℝ≥0)) := by
  intro n _ A _
  dsimp only [horsPowersetSubsetGame]
  have hcho_ne : Nat.choose (t n) (k n) ≠ 0 := (Nat.choose_pos (hk n)).ne'
  have hle := Cslib.Probability.PMF.bind_apply_le_on_support (A n) (f := fun msgs =>
      (PMF.uniformOfFinset ((Finset.univ : Finset (Fin (t n))).powersetCard (k n))
        (Finset.powersetCard_nonempty.mpr
          ((hk n).trans_eq ((Finset.card_univ (α := Fin (t n))).trans
            (Fintype.card_fin (t n))).symm))).map
        fun S => decide (S ⊆ revealedIndices (H n) msgs))
      (c := (Nat.choose (r n * k n) (k n) : ℝ≥0∞) / (Nat.choose (t n) (k n) : ℝ≥0∞))
      fun msgs _ => by
    rw [PMF.map, Function.comp_def, Cslib.Probability.PMF.bind_pure_decide_apply_true]
    simpa only [decide_eq_true_eq] using uniformPowerset_subset_revealedIndices_le (hk n) (H n) msgs
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Concrete `q n`-attempt without-replacement union bound
`q n * (Nat.choose (r n * k n) (k n) / Nat.choose (t n) (k n))` in `Game.SuccWithin` over
arbitrary `(Resource, Within)`. -/
theorem succWithin_horsPowersetMultiQueryGame {M : ℕ → Type} {Resource : Type*}
    (r t k q : ℕ → ℕ) (hk : ∀ n, k n ≤ t n) (H : ∀ n, M n → Fin (k n) → Fin (t n))
    {Within : ℕ → Resource → (∀ n, PMF (Fin (r n) → M n)) → Prop} :
    Game.SuccWithin (horsPowersetMultiQueryGame r t k q hk H) Within
      (fun n _ =>
        (q n : ℝ≥0) * ((Nat.choose (r n * k n) (k n) : ℝ≥0) / (Nat.choose (t n) (k n) : ℝ≥0))) := by
  intro n _ A _
  dsimp only [horsPowersetMultiQueryGame]
  have hcho_ne : Nat.choose (t n) (k n) ≠ 0 := (Nat.choose_pos (hk n)).ne'
  have hle := Cslib.Probability.PMF.bind_apply_le_on_support (A n) (f := fun msgs =>
      (Cslib.Probability.PMF.pi (fun _ : Fin (q n) =>
        PMF.uniformOfFinset ((Finset.univ : Finset (Fin (t n))).powersetCard (k n))
          (Finset.powersetCard_nonempty.mpr
            ((hk n).trans_eq ((Finset.card_univ (α := Fin (t n))).trans
              (Fintype.card_fin (t n))).symm)))).map
        fun Ss => decide (∃ u : Fin (q n), Ss u ⊆ revealedIndices (H n) msgs))
      (c := (q n : ℝ≥0∞) *
        ((Nat.choose (r n * k n) (k n) : ℝ≥0∞) / (Nat.choose (t n) (k n) : ℝ≥0∞)))
      fun msgs _ => by
    rw [PMF.map, Function.comp_def, Cslib.Probability.PMF.bind_pure_decide_apply_true]
    let draw := PMF.uniformOfFinset ((Finset.univ : Finset (Fin (t n))).powersetCard (k n))
      (Finset.powersetCard_nonempty.mpr
        ((hk n).trans_eq ((Finset.card_univ (α := Fin (t n))).trans
          (Fintype.card_fin (t n))).symm))
    refine (Cslib.Probability.PMF.toOuterMeasure_pi_exists_le (fun _ : Fin (q n) => draw)
      (fun _ => {S : Finset (Fin (t n)) | S ⊆ revealedIndices (H n) msgs})).trans ?_
    calc
      ∑ _u : Fin (q n), draw.toOuterMeasure
          {S : Finset (Fin (t n)) | S ⊆ revealedIndices (H n) msgs}
        ≤ ∑ _u : Fin (q n),
            ((Nat.choose (r n * k n) (k n) : ℝ≥0∞) / (Nat.choose (t n) (k n) : ℝ≥0∞)) :=
          Finset.sum_le_sum fun _ _ => uniformPowerset_subset_revealedIndices_le (hk n) (H n) msgs
      _ = (q n : ℝ≥0∞) *
            ((Nat.choose (r n * k n) (k n) : ℝ≥0∞) / (Nat.choose (t n) (k n) : ℝ≥0∞)) := by
          simp
  ennreal_to_nnreal [Game.succProbability] using hle

end SubsetGames

section ForgeryGames

/-- Randomized adversary for `horsSubsetForgeryGame`, committing non-adaptively to a
distribution `chooseMsgs n` over `r n` prior signed messages and then producing a revealed-key
forgery `forgeSig n msgs hStar`. -/
structure HorsForgeryAdversary (M SK : ℕ → Type) (r t k : ℕ → ℕ) where
  /-- Distribution over `r n` prior queried messages at parameter `n`. -/
  chooseMsgs : ∀ n, PMF (Fin (r n) → M n)
  /-- Revealed-key forgery strategy producing `k n` candidate secret-key components. -/
  forgeSig : ∀ n, (Fin (r n) → M n) → (Fin (k n) → Fin (t n)) → PMF (Fin (k n) → SK n)

/-- Revealed-key HORS forgery `Game`: an adversary `A : HorsForgeryAdversary M SK r t k` outputs
prior-message distribution `A.chooseMsgs n` and forgery map `A.forgeSig n msgs hStar`; it wins when
the output signature verifies under `H_updated` (replacing `mStar n` with fresh uniform `hStar`) and
uses only keys revealed by `msgs`. -/
@[expose] noncomputable def horsSubsetForgeryGame {M SK PK : ℕ → Type} [∀ n, DecidableEq (M n)]
    [∀ n, DecidableEq (SK n)] [∀ n, DecidableEq (PK n)] (r t k : ℕ → ℕ) [∀ n, NeZero (t n)]
    (f : ∀ n, SK n → PK n) (sk : ∀ n, Fin (t n) → SK n)
    (H : ∀ n, M n → Fin (k n) → Fin (t n)) (mStar : ∀ n, M n)
    (A : HorsForgeryAdversary M SK r t k) (n : ℕ) : Game :=
  (A.chooseMsgs n).bind fun msgs =>
    (PMF.uniformOfFintype (Fin (k n) → Fin (t n))).bind fun hStar =>
      (A.forgeSig n msgs hStar).map fun σ =>
        decide (verify (f n) (pkGen (f n) (sk n)) (Function.update (H n) (mStar n) hStar)
            (mStar n) σ ∧
          ∀ i : Fin (k n), ∃ idx ∈ revealedIndices (H n) msgs, σ i = sk n idx)

/-- **Revealed-key subset-covering unforgeability:** concrete `Game.SuccWithin` bound for
`horsSubsetForgeryGame`: when `pkGen (f n) (sk n)` is injective, any `HorsForgeryAdversary`
succeeds with probability at most `((r n * k n) / t n) ^ (k n)`. (Assumes revealed-key outputs
`σ i = sk n idx` baked into `horsSubsetForgeryGame`, not one-wayness of `f`; full one-wayness and
EUF-CMA HORS security is tracked in #5293 and #5776.) -/
theorem succWithin_horsSubsetForgeryGame {M SK PK : ℕ → Type} {Resource : Type*}
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (SK n)] [∀ n, DecidableEq (PK n)]
    (r t k : ℕ → ℕ) [∀ n, NeZero (t n)]
    (f : ∀ n, SK n → PK n) (sk : ∀ n, Fin (t n) → SK n)
    (hpk : ∀ n, Function.Injective (pkGen (f n) (sk n)))
    (H : ∀ n, M n → Fin (k n) → Fin (t n)) (mStar : ∀ n, M n)
    {Within : ℕ → Resource → HorsForgeryAdversary M SK r t k → Prop} :
    Game.SuccWithin (horsSubsetForgeryGame r t k f sk H mStar) Within
      (fun n _ => (((r n * k n : ℕ) : ℝ≥0) / (t n : ℝ≥0)) ^ (k n)) := by
  intro n _ A _
  dsimp only [horsSubsetForgeryGame]
  have hle := Cslib.Probability.PMF.bind_apply_le_on_support (A.chooseMsgs n) (f := fun msgs =>
      (PMF.uniformOfFintype (Fin (k n) → Fin (t n))).bind fun hStar =>
        (A.forgeSig n msgs hStar).map fun σ =>
          decide (verify (f n) (pkGen (f n) (sk n)) (Function.update (H n) (mStar n) hStar)
              (mStar n) σ ∧
            ∀ i : Fin (k n), ∃ idx ∈ revealedIndices (H n) msgs, σ i = sk n idx))
      (c := (((r n * k n : ℕ) : ℝ≥0∞) / (t n : ℝ≥0∞)) ^ (k n)) fun msgs _ => by
    refine (Cslib.Probability.PMF.bind_apply_mono_on_support
      (PMF.uniformOfFintype (Fin (k n) → Fin (t n)))
      (g := fun hStar => PMF.pure (decide (∀ i : Fin (k n), hStar i ∈ revealedIndices (H n) msgs)))
      true (fun hStar _ => ?_)).trans ?_
    · by_cases hcov : ∀ i : Fin (k n), hStar i ∈ revealedIndices (H n) msgs
      · rw [decide_eq_true hcov]
        simp only [PMF.pure_apply, ↓reduceIte]
        exact PMF.coe_le_one _ _
      · rw [decide_eq_false hcov]
        simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
        refine le_of_eq (Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun σ _ hwin => ?_)
        obtain ⟨h1, h2⟩ := of_decide_eq_true hwin
        exact hcov fun i => by
          simpa only [Function.update_self] using subset_of_verify_of_injective_pk (hpk n) h1 h2 i
    · rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
      exact uniformTuple_subset_revealedIndices_le (H n) msgs
  ennreal_to_nnreal [Game.succProbability] using hle

end ForgeryGames

section BoundaryRefutations

/-- When a message tuple `msgs₀` covers all of `Fin (t n₀)`, any adversary whose distribution at
`n₀` equals `PMF.pure msgs₀` wins `horsTupleSubsetGame` with probability `1`, refuting
`Game.SuccWithin` at every threshold `ε n₀ r₀ < 1`. -/
theorem not_succWithin_horsTupleSubsetGame_of_cover {M : ℕ → Type} {Resource : Type*}
    (r t k : ℕ → ℕ) [∀ n, NeZero (t n)] (H : ∀ n, M n → Fin (k n) → Fin (t n))
    (Within : ℕ → Resource → (∀ n, PMF (Fin (r n) → M n)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (msgs₀ : Fin (r n₀) → M n₀) (hcov : ∀ x : Fin (t n₀), x ∈ revealedIndices (H n₀) msgs₀)
    (A : ∀ n, PMF (Fin (r n) → M n)) (hA : A n₀ = PMF.pure msgs₀)
    (hw : Within n₀ r₀ A) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (horsTupleSubsetGame r t k H) Within ε := by
  intro hsucc
  exact not_le_of_gt hε (by
    simpa only [horsTupleSubsetGame, hA, PMF.map, rhl_inline, hcov, implies_true, decide_true,
      PMF.bind_const, Game.succProbability_pure_true] using hsucc n₀ r₀ A hw)

/-- When `k n₀ = 0`, every tuple `h : Fin 0 → Fin (t n₀)` vacuously lies in `revealedIndices`, so
every adversary `A` wins `horsTupleSubsetGame` with probability `1`, refuting `Game.SuccWithin` at
every threshold `ε n₀ r₀ < 1`. -/
theorem not_succWithin_horsTupleSubsetGame_zero {M : ℕ → Type} {Resource : Type*}
    (r t k : ℕ → ℕ) [∀ n, NeZero (t n)] (H : ∀ n, M n → Fin (k n) → Fin (t n))
    (Within : ℕ → Resource → (∀ n, PMF (Fin (r n) → M n)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (hk : k n₀ = 0)
    (A : ∀ n, PMF (Fin (r n) → M n)) (hw : Within n₀ r₀ A) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (horsTupleSubsetGame r t k H) Within ε := by
  intro hsucc
  have : IsEmpty (Fin (k n₀)) := hk ▸ Fin.isEmpty
  exact not_le_of_gt hε (by
    simpa only [horsTupleSubsetGame, PMF.map, rhl_inline, IsEmpty.forall_iff, decide_true,
      PMF.bind_const, Game.succProbability_pure_true] using hsucc n₀ r₀ A hw)

end BoundaryRefutations

end Cslib.Crypto.HORS
