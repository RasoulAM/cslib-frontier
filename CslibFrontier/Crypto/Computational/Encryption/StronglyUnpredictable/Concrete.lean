/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete ciphertext-hit and collision bounds for strongly unpredictable encryption

Packages `CiphertextHitBound`, `CiphertextHitBound.collision_le`, and `StronglyUnpredictable` from
`CslibFrontier.Crypto.Computational.Encryption.StronglyUnpredictable` into `Game.SuccWithin`,
establishes concrete-to-asymptotic bridges, and exhibits exact `= 1` target-hit and collision
attacks whenever an encryption output distribution is a non-error point mass `PMF.pure (some c)`.
Single-parameter `Game.SuccWithin` bounds fail whenever one `(n, r)` parameter admits such a
point mass with `ε n r < 1`, whereas asymptotic `StronglyUnpredictable` fails whenever some nonzero
constant threshold `δ` is reached at arbitrarily large parameters (`∃ᶠ n in Filter.atTop`), and in
particular for point masses (`δ = 1`).

## Main definitions

* `Cslib.Crypto.Encryption.ciphertextHitGame`: concrete target-hit experiment against an
  `Option`-abstaining selector `A` (returning `false` on `none` so empty fibers at other indices do
  not empty the adversary type).
* `Cslib.Crypto.Encryption.ciphertextCollisionGame`: concrete two-ciphertext non-error collision
  experiment against an `Option`-abstaining pair selector `A` (returning `false` on `none`).
* `Cslib.Crypto.Encryption.deterministicHitAttack`: single-index attack deterministically
  submitting `some (pk, m, c)` at parameter `n₀` and `none` elsewhere.
* `Cslib.Crypto.Encryption.deterministicCollisionAttack`: single-index attack deterministically
  submitting `some ((pk, m), (pk, m))` at parameter `n₀` and `none` elsewhere.

## Main results

* `Cslib.Crypto.Encryption.succProbability_ciphertextHitGame_of_eval_pure`,
  `Cslib.Crypto.Encryption.succProbability_ciphertextHitGame_le`,
  `Cslib.Crypto.Encryption.ciphertextHit_succWithin_of_bound`: point evaluation (for any selector
  whose evaluated law at `n` is `PMF.pure (some (pk, m, cStar))`) and `Game.SuccWithin` bound for
  `ciphertextHitGame`.
* `Cslib.Crypto.Encryption.succProbability_ciphertextCollisionGame_le`,
  `Cslib.Crypto.Encryption.ciphertextCollision_succWithin_of_bound`: `Game.SuccWithin` lifting of
  `CiphertextHitBound.collision_le`.
* `Cslib.Crypto.Encryption.stronglyUnpredictable_of_ciphertextHit_succWithin`,
  `Cslib.Crypto.Encryption.stronglyUnpredictable_indistinguishable_collision`:
  concrete-to-asymptotic `StronglyUnpredictable` and collision indistinguishability bridges.
* `Cslib.Crypto.Encryption.succProbability_deterministicHitAttack`,
  `Cslib.Crypto.Encryption.succProbability_deterministicCollisionAttack`,
  `Cslib.Crypto.Encryption.not_ciphertextHit_succWithin_of_deterministic`,
  `Cslib.Crypto.Encryption.not_ciphertextCollision_succWithin_of_deterministic`: exact `= 1`
  single-parameter `Game.SuccWithin` refutations when `ProbComp.eval (encrypt n₀ pk m)` is a
  point mass `PMF.pure (some c)` (requiring no witnesses on other, possibly empty fibers).
* `Cslib.Crypto.Encryption.not_stronglyUnpredictable_of_frequently_ge`,
  `Cslib.Crypto.Encryption.not_stronglyUnpredictable_of_frequently_pointMass`: asymptotic refutation
  whenever a nonzero ciphertext hit threshold `δ` (or a `PMF.pure (some c)` point mass) occurs at
  arbitrarily large security parameters.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section
  21.4.1 (p. 872) and Section 21.9.6 (p. 897).
-/

public section

namespace Cslib.Crypto.Encryption

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete hit and collision games -/

/-- Target-hit experiment for strongly unpredictable ciphertexts: an adversary chooses
`some (pk, m, cStar)` at parameter `n` (or abstains with `none`, losing immediately so empty fibers
at other indices cannot vacuously empty the adversary type), and wins iff `encrypt n pk m` outputs
`some cStar`. -/
@[expose] noncomputable def ciphertextHitGame {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    (encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n)))
    (A : ∀ n, ProbComp (Option (PK n × Msg n × C n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let choice ← A n
    match choice with
    | none => return false
    | some (pk, m, cStar) =>
      let c ← encrypt n pk m
      return decide (c = some cStar)

/-- Two-ciphertext collision experiment corresponding to `CiphertextHitBound.collision_le`: an
adversary chooses `some ((pk₁, m₁), (pk₂, m₂))` at parameter `n` (or abstains with `none`, losing
immediately so empty fibers at other indices cannot vacuously empty the adversary type), and wins
iff two independent encryptions collide on a non-error (`some`) ciphertext. -/
@[expose] noncomputable def ciphertextCollisionGame {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)]
    (encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n)))
    (A : ∀ n, ProbComp (Option ((PK n × Msg n) × (PK n × Msg n)))) (n : ℕ) : Game :=
  ProbComp.eval do
    let choice ← A n
    match choice with
    | none => return false
    | some ((pk₁, m₁), (pk₂, m₂)) =>
      let c₁ ← encrypt n pk₁ m₁
      let c₂ ← encrypt n pk₂ m₂
      return decide (c₁ = c₂ ∧ c₁.isSome)

private theorem succProbability_hit_point {PK Msg C : Type} [DecidableEq C]
    (encrypt : PK → Msg → ProbComp (Option C)) (pk : PK) (m : Msg) (cStar : C) :
    Experiment.succProbability (do
      let c ← encrypt pk m
      return decide (c = some cStar)) =
      ((ProbComp.eval (encrypt pk m)) (some cStar)).toNNReal := by
  simp only [Experiment.succProbability, Game.succProbability, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_pure_decide_eq_apply_true']

/-- On any selector `A` whose evaluated law at `n` equals `PMF.pure (some (pk, m, cStar))`,
`ciphertextHitGame` succeeds with probability
`((ProbComp.eval (encrypt n pk m)) (some cStar)).toNNReal`. -/
theorem succProbability_ciphertextHitGame_of_eval_pure {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)]
    (encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n)))
    {A : ∀ n, ProbComp (Option (PK n × Msg n × C n))} {n : ℕ}
    {pk : PK n} {m : Msg n} {cStar : C n}
    (hA : ProbComp.eval (A n) = PMF.pure (some (pk, m, cStar))) :
    Game.succProbability (ciphertextHitGame encrypt A n) =
      ((ProbComp.eval (encrypt n pk m)) (some cStar)).toNNReal := by
  unfold ciphertextHitGame
  rw [ProbComp.eval_bind, hA, PMF.pure_bind]
  exact succProbability_hit_point (encrypt n) pk m cStar

/-- Every selector `A` has `ciphertextHitGame` success probability at most `ε` under
`CiphertextHitBound (encrypt n) ε`. -/
theorem succProbability_ciphertextHitGame_le {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))} {n : ℕ} {ε : ℝ≥0}
    (hbound : CiphertextHitBound (encrypt n) ε)
    (A : ∀ n, ProbComp (Option (PK n × Msg n × C n))) :
    Game.succProbability (ciphertextHitGame encrypt A n) ≤ ε := by
  refine Experiment.succProbability_bind_le_of_support (A n)
    (fun choice => match choice with
      | none => return false
      | some (pk, m, cStar) => do
        let c ← encrypt n pk m
        return decide (c = some cStar)) ?_
  rintro (_ | ⟨pk, m, cStar⟩) _
  · simp [Experiment.succProbability, Game.succProbability]
  · exact (succProbability_hit_point (encrypt n) pk m cStar).le.trans (hbound pk m cStar)

/-- Concrete `Game.SuccWithin` bound for `ciphertextHitGame` over arbitrary `{Within}` from
`CiphertextHitBound`. -/
theorem ciphertextHit_succWithin_of_bound {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    {Resource : Type*} {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (Within : ℕ → Resource → (∀ n, ProbComp (Option (PK n × Msg n × C n))) → Prop)
    {ε : ℕ → ℝ≥0} (hbound : ∀ n, CiphertextHitBound (encrypt n) (ε n)) :
    Game.SuccWithin (ciphertextHitGame encrypt) Within (fun n _ => min 1 (ε n)) :=
  fun n _ A _ => le_min (Game.succProbability_le_one _) (succProbability_ciphertextHitGame_le
    (hbound n) A)

/-- Every pair selector `A` has `ciphertextCollisionGame` success probability at most `ε` under
`CiphertextHitBound (encrypt n) ε`, lifting `CiphertextHitBound.collision_le`. -/
theorem succProbability_ciphertextCollisionGame_le {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {n : ℕ} {ε : ℝ≥0} (hbound : CiphertextHitBound (encrypt n) ε)
    (A : ∀ n, ProbComp (Option ((PK n × Msg n) × (PK n × Msg n)))) :
    Game.succProbability (ciphertextCollisionGame encrypt A n) ≤ ε := by
  refine Experiment.succProbability_bind_le_of_support (A n)
    (fun choice => match choice with
      | none => return false
      | some ((pk₁, m₁), (pk₂, m₂)) => do
        let c₁ ← encrypt n pk₁ m₁
        let c₂ ← encrypt n pk₂ m₂
        return decide (c₁ = c₂ ∧ c₁.isSome)) ?_
  rintro (_ | ⟨⟨pk₁, m₁⟩, ⟨pk₂, m₂⟩⟩) _
  · simp [Experiment.succProbability, Game.succProbability]
  · exact hbound.collision_le pk₁ pk₂ m₁ m₂

/-- Concrete `Game.SuccWithin` bound for `ciphertextCollisionGame` over arbitrary `{Within}` from
`CiphertextHitBound.collision_le`. -/
theorem ciphertextCollision_succWithin_of_bound {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (Within : ℕ → Resource → (∀ n, ProbComp (Option ((PK n × Msg n) × (PK n × Msg n)))) → Prop)
    {ε : ℕ → ℝ≥0} (hbound : ∀ n, CiphertextHitBound (encrypt n) (ε n)) :
    Game.SuccWithin (ciphertextCollisionGame encrypt) Within (fun n _ => min 1 (ε n)) :=
  fun n _ A _ => le_min (Game.succProbability_le_one _)
    (succProbability_ciphertextCollisionGame_le (hbound n) A)

/-! ### Concrete-to-asymptotic bridges for `StronglyUnpredictable` -/

/-- **Concrete-to-asymptotic bridge for `StronglyUnpredictable`:** if `ciphertextHitGame encrypt`
satisfies `Game.SuccWithin` against `Within` with error `ε`, and one resource schedule `r` gives
negligible error while `Within n (r n)` admits an execution whose evaluated output at parameter `n`
is the point mass `PMF.pure (some (pk, m, c))`, then `encrypt` is `StronglyUnpredictable`. -/
theorem stronglyUnpredictable_of_ciphertextHit_succWithin {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {Within : ℕ → Resource → (∀ n, ProbComp (Option (PK n × Msg n × C n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsucc : Game.SuccWithin (ciphertextHitGame encrypt) Within ε)
    (hsched : ∃ r : ℕ → Resource,
      Negligible (fun n => ε n (r n)) ∧
        ∀ n (pk : PK n) (m : Msg n) (c : C n),
          ∃ A, Within n (r n) A ∧ ProbComp.eval (A n) = PMF.pure (some (pk, m, c))) :
    StronglyUnpredictable encrypt := by
  rcases hsched with ⟨r, hneg, hwithin⟩
  refine StronglyUnpredictable.of_bound hneg fun n pk m c => ?_
  rcases hwithin n pk m c with ⟨A, hw, hA⟩
  have hs := hsucc n (r n) A hw
  rwa [succProbability_ciphertextHitGame_of_eval_pure encrypt hA] at hs

/-- Asymptotic `StronglyUnpredictable` implies `ciphertextCollisionGame` is indistinguishable from
`PMF.pure false` against arbitrary selector distributions. -/
theorem stronglyUnpredictable_indistinguishable_collision {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (hsu : StronglyUnpredictable encrypt)
    (Admissible : (∀ n, ProbComp (Option ((PK n × Msg n) × (PK n × Msg n)))) → Prop) :
    Game.Indistinguishable (ciphertextCollisionGame encrypt) (fun _ _ => PMF.pure false)
      Admissible := by
  rcases hsu with ⟨ε, hneg, hbound⟩
  exact Game.Indistinguishable.of_negligible_succProbability fun A _ =>
    negligible_of_le hneg fun n => succProbability_ciphertextCollisionGame_le (hbound n) A

/-! ### Exact `= 1` point-mass attacks over arbitrary `{Within}` -/

/-- Target-hit attack deterministically submitting `some (pk, m, c)` at parameter `n₀` and
abstaining with `none` at all `n ≠ n₀` (requiring no witnesses on other, possibly empty fibers). -/
@[expose] def deterministicHitAttack {PK Msg C : ℕ → Type} (n₀ : ℕ)
    (pk : PK n₀) (m : Msg n₀) (c : C n₀) :
    ∀ n, ProbComp (Option (PK n × Msg n × C n)) :=
  fun n => if h : n₀ = n then h ▸ pure (some (pk, m, c)) else pure none

/-- Collision attack deterministically submitting `some ((pk, m), (pk, m))` at parameter `n₀` and
abstaining with `none` at all `n ≠ n₀` (requiring no witnesses on other, possibly empty fibers). -/
@[expose] def deterministicCollisionAttack {PK Msg : ℕ → Type} (n₀ : ℕ)
    (pk : PK n₀) (m : Msg n₀) :
    ∀ n, ProbComp (Option ((PK n × Msg n) × (PK n × Msg n))) :=
  fun n => if h : n₀ = n then h ▸ pure (some ((pk, m), (pk, m))) else pure none

/-- On any `(n₀, pk, m)` whose evaluated ciphertext distribution equals `PMF.pure (some c)`,
`deterministicHitAttack n₀ pk m c` hits `some c` at parameter `n₀` with exact probability `1`. -/
theorem succProbability_deterministicHitAttack {PK Msg C : ℕ → Type} [∀ n, DecidableEq (C n)]
    (encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n)))
    (n₀ : ℕ) (pk : PK n₀) (m : Msg n₀) (c : C n₀)
    (hdet : ProbComp.eval (encrypt n₀ pk m) = PMF.pure (some c)) :
    Game.succProbability (ciphertextHitGame encrypt (deterministicHitAttack n₀ pk m c) n₀) =
      1 := by
  have hA : ProbComp.eval (deterministicHitAttack n₀ pk m c n₀) = PMF.pure (some (pk, m, c)) := by
    simp [deterministicHitAttack]
  rw [succProbability_ciphertextHitGame_of_eval_pure encrypt hA, hdet, PMF.pure_apply]
  simp

/-- On any `(n₀, pk, m)` whose evaluated ciphertext distribution equals `PMF.pure (some c₀)`,
`deterministicCollisionAttack n₀ pk m` wins `ciphertextCollisionGame` at parameter `n₀` with exact
probability `1`. -/
theorem succProbability_deterministicCollisionAttack {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] (encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n)))
    (n₀ : ℕ) (pk : PK n₀) (m : Msg n₀) {c₀ : C n₀}
    (hdet : ProbComp.eval (encrypt n₀ pk m) = PMF.pure (some c₀)) :
    Game.succProbability (ciphertextCollisionGame encrypt (deterministicCollisionAttack n₀ pk m)
      n₀) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp [ciphertextCollisionGame, deterministicCollisionAttack, ProbComp.eval_bind, PMF.pure_bind,
    hdet]

/-- Exact `= 1` single-parameter hit refutation over arbitrary `{Within}` whenever some `(n₀, r)`
admits a selector `A` with evaluated law `PMF.pure (some (pk, m, c))` at `n₀` (for example
`deterministicHitAttack n₀ pk m c`), `ProbComp.eval (encrypt n₀ pk m) = PMF.pure (some c)`, and
`ε n₀ r < 1` (requiring no witnesses on other, possibly empty fibers). -/
theorem not_ciphertextHit_succWithin_of_deterministic {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {Within : ℕ → Resource → (∀ n, ProbComp (Option (PK n × Msg n × C n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ (n₀ : ℕ) (r : Resource) (pk : PK n₀) (m : Msg n₀) (c : C n₀)
      (A : ∀ n, ProbComp (Option (PK n × Msg n × C n))),
      ProbComp.eval (encrypt n₀ pk m) = PMF.pure (some c) ∧
      ProbComp.eval (A n₀) = PMF.pure (some (pk, m, c)) ∧ Within n₀ r A ∧ ε n₀ r < 1) :
    ¬ Game.SuccWithin (ciphertextHitGame encrypt) Within ε := by
  rcases hadm with ⟨n₀, r, pk, m, c, A, hdet, hA, hw, hlt⟩
  refine Game.SuccWithin.not_of_lt n₀ r A hw ?_
  rw [succProbability_ciphertextHitGame_of_eval_pure encrypt hA, hdet, PMF.pure_apply]
  simpa using hlt

/-- Exact `= 1` single-parameter collision refutation over arbitrary `{Within}` whenever some
`(n₀, r)` admits a pair selector `A` with evaluated law `PMF.pure (some ((pk, m), (pk, m)))` at
`n₀` (for example `deterministicCollisionAttack n₀ pk m`),
`ProbComp.eval (encrypt n₀ pk m) = PMF.pure (some c₀)`, and `ε n₀ r < 1` (requiring no witnesses
on other, possibly empty fibers). -/
theorem not_ciphertextCollision_succWithin_of_deterministic {PK Msg C : ℕ → Type}
    [∀ n, DecidableEq (C n)] {Resource : Type*}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {Within : ℕ → Resource → (∀ n, ProbComp (Option ((PK n × Msg n) × (PK n × Msg n)))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ (n₀ : ℕ) (r : Resource) (pk : PK n₀) (m : Msg n₀) (c₀ : C n₀)
      (A : ∀ n, ProbComp (Option ((PK n × Msg n) × (PK n × Msg n)))),
      ProbComp.eval (encrypt n₀ pk m) = PMF.pure (some c₀) ∧
      ProbComp.eval (A n₀) = PMF.pure (some ((pk, m), (pk, m))) ∧ Within n₀ r A ∧ ε n₀ r < 1) :
    ¬ Game.SuccWithin (ciphertextCollisionGame encrypt) Within ε := by
  rcases hadm with ⟨n₀, r, pk, m, c₀, A, hdet, hA, hw, hlt⟩
  refine Game.SuccWithin.not_of_lt n₀ r A hw ?_
  have h1 : Game.succProbability (ciphertextCollisionGame encrypt A n₀) = 1 := by
    rw [Game.succProbability_eq_one_iff]
    simp [ciphertextCollisionGame, ProbComp.eval_bind, hA, PMF.pure_bind, hdet]
  rwa [h1]

/-- Any scheme whose non-error ciphertext hit probability reaches a nonzero constant `δ : ℝ≥0`
at arbitrarily large parameters fails asymptotic `StronglyUnpredictable`. -/
theorem not_stronglyUnpredictable_of_frequently_ge {PK Msg C : ℕ → Type}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    {δ : ℝ≥0} (hδ : δ ≠ 0)
    (hfreq : ∃ᶠ n in Filter.atTop,
      ∃ (pk : PK n) (m : Msg n) (c : C n),
        δ ≤ ((ProbComp.eval (encrypt n pk m)) (some c)).toNNReal) :
    ¬ StronglyUnpredictable encrypt := by
  rintro ⟨ε, hneg, hbound⟩
  exact not_negligible_of_frequently_ge hδ
    (hfreq.mono fun n ⟨pk, m, c, hle⟩ => hle.trans (hbound n pk m c)) hneg

/-- Any scheme whose evaluated ciphertext distribution equals a non-error point mass
`PMF.pure (some c)` at arbitrarily large parameters fails asymptotic `StronglyUnpredictable`. -/
theorem not_stronglyUnpredictable_of_frequently_pointMass {PK Msg C : ℕ → Type}
    {encrypt : ∀ n, PK n → Msg n → ProbComp (Option (C n))}
    (hfreq : ∃ᶠ n in Filter.atTop,
      ∃ (pk : PK n) (m : Msg n) (c : C n),
        ProbComp.eval (encrypt n pk m) = PMF.pure (some c)) :
    ¬ StronglyUnpredictable encrypt :=
  not_stronglyUnpredictable_of_frequently_ge one_ne_zero
    (hfreq.mono fun _ ⟨pk, m, c, heval⟩ => ⟨pk, m, c, by simp [heval, PMF.pure_apply]⟩)

end Cslib.Crypto.Encryption
