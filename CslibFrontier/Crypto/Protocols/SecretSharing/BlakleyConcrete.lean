/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Blakley
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval

/-!
# Concrete Bounds and Separations for Blakley Secret Sharing

Provides resource-indexed (`Game.SuccWithin`, `Game.IndistinguishableWithin`) correctness,
uniform-view privacy, uniform-secret guessing security, and sharp threshold/rank separations over
`CslibFrontier.Crypto.Protocols.SecretSharing.Blakley`, reusing `accessSchemeViewGame`,
`accessSchemeView_indistinguishableWithin`, `accessSchemeReconstructDistinguisher`, and
`advantage_accessSchemeViewGame_authorized` from
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete` (`#4088`, `#5684`).

* **Concrete `0`-error reconstruction (`blakleyReconstructErrorGame`,
  `succWithin_blakleyReconstruct`, `blakleySolveOn`, `blakleySolveOn_eq_of_isUnit`,
  `blakleySolveOn_eq_of_linearIndependent`, `blakleySolveOnErrorGame`,
  `succWithin_blakleySolveOn_of_linearIndependent`):** `0`-failure reconstruction for
  `t + 1 ≤ S.card` under `BlakleyParams` and for any single `(t + 1)`-coalition whose normal
  vectors are linearly independent (`IsUnit det`), contrasted with `= 1` failure via
  `blakleyConstOneSecretAdv` when `det = 0`
  (`succProbability_blakleySolveOnErrorGame_of_det_eq_zero`).
* **Concrete uniform-secret guessing (`blakleyUniformGuessGame`,
  `succWithin_blakleyUniformGuess`):** exact `|F|⁻¹` uniform-secret guessing security for any
  `T.card ≤ t` over arbitrary `{Resource : Type*} {Within}` via
  `Game.succProbability_uniform_bind_le_of_closeTo` (concrete view privacy for unauthorized
  coalitions of `blakleyAccessScheme` and `blakleyMSP` follows directly from
  `AccessStructure.Concrete.accessSchemeView_indistinguishableWithin`).
* **Computable separations (`dotProduct_blakley_share_eq`, `blakleyLinearDistinguisher`,
  `blakleyLinearPredictAdversary`, `blakleyShareViewGame`,
  `advantage_blakleyUniformView_authorized`, `advantage_blakleyShareView_of_span_e0`,
  `succProbability_blakleyLinearPredict`, `blakleyLeakVsUniformGame`,
  `indistinguishableWithin_blakleyLeakVsUniform_of_valid`,
  `advantage_blakleyLeakVsUniform_of_span_e0`):** `= 1` authorized breaks (including the `t = 0`
  singleton regime), `= 1` deterministic leakage when `e₀` lies in a coalition's normal span
  (violating `tail_linearIndependent`), and exact `1 - |F|⁻¹` fixed-vs-uniform leakage separating
  valid `BlakleyParams` (`0`) from degenerate-tail normals. Callers compose directly with
  `Game.IndistinguishableWithin.not_of_lt` and `Game.SuccWithin.not_of_lt` to refute security below
  these bounds.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped Matrix ENNReal NNReal

section ConcreteReconstruction

/-- Concrete reconstruction failure game for `BlakleyParams`: an adversary outputs `(s, r)` and
wins (`true`) when `blakleyReconstruct` on `S κ` fails to recover `s`. -/
@[expose] noncomputable def blakleyReconstructErrorGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ} (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (S : ∀ κ, Finset (Fin (n κ)))
    (adversary : ∀ κ, ProbComp (F κ × (Fin (t κ) → F κ))) (κ : ℕ) : Game := do
  let sr ← ProbComp.eval (adversary κ)
  PMF.pure (decide (blakleyReconstruct (params κ) (S κ)
    (fun i => blakleyShare (params κ) sr.2 sr.1 i.val) ≠ sr.1))

/-- Exact `0`-error reconstruction under `BlakleyParams` whenever `t κ + 1 ≤ (S κ).card`, over
arbitrary `{Resource} {Within}`. -/
theorem succWithin_blakleyReconstruct {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ} (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, t κ + 1 ≤ (S κ).card)
    (Within : ℕ → Resource → (∀ κ, ProbComp (F κ × (Fin (t κ) → F κ))) → Prop) :
    Game.SuccWithin (blakleyReconstructErrorGame params S) Within (fun _ _ => 0) :=
  fun κ _ _ _ => (Game.succProbability_eq_zero_of_support fun _ hb => by
    simpa [blakleyReconstructErrorGame, PMF.monad_bind_eq_bind,
      blakleyReconstruct_share_eq (params κ) (hS κ)] using hb).le

/-- Direct matrix-inversion solver for coordinate `0` on a single `(t + 1)`-coalition `S` of
unbundled normal vectors `normal : Fin n → Fin (t + 1) → F`. Unlike `blakleyReconstructPointOn` in
`Blakley.lean` (which requires bundled `BlakleyParams` and returns the full `Fin (t + 1) → F`
point), `blakleySolveOn` takes raw normals so both single-coalition recovery and singular `det = 0`
failures can be stated uniformly. -/
@[expose] noncomputable def blakleySolveOn {F : Type*} [Field F] {t n : ℕ}
    (normal : Fin n → Fin (t + 1) → F) (S : Finset (Fin n)) (hS : S.card = t + 1)
    (shares : ↥S → F) : F :=
  ((blakleySubmatrix normal S hS)⁻¹ *ᵥ fun j => shares (S.orderIsoOfFin hS j)) 0

/-- If `IsUnit (blakleySubmatrix normal S hS).det`, `blakleySolveOn` recovers `s` exactly from
hyperplane shares `dotProduct (normal i) (Fin.cons s r)`. -/
theorem blakleySolveOn_eq_of_isUnit {F : Type*} [Field F] {t n : ℕ}
    {normal : Fin n → Fin (t + 1) → F} {S : Finset (Fin n)} {hS : S.card = t + 1}
    (hunit : IsUnit (blakleySubmatrix normal S hS).det) (r : Fin t → F) (s : F) :
    blakleySolveOn normal S hS (fun i => dotProduct (normal i.val) (Fin.cons s r)) = s := by
  let M := blakleySubmatrix normal S hS
  have hvec : (fun j => dotProduct (normal (S.orderIsoOfFin hS j).val) (Fin.cons s r)) =
      M *ᵥ Fin.cons s r :=
    rfl
  change (M⁻¹ *ᵥ fun j => dotProduct (normal (S.orderIsoOfFin hS j).val) (Fin.cons s r)) 0 = s
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
  rfl

/-- If the `t + 1` normals of `S` are linearly independent in `Fin (t + 1) → F`, `blakleySolveOn`
recovers `s` exactly for every `(r, s)`. -/
theorem blakleySolveOn_eq_of_linearIndependent {F : Type*} [Field F] {t n : ℕ}
    {normal : Fin n → Fin (t + 1) → F} {S : Finset (Fin n)} {hS : S.card = t + 1}
    (hlin : LinearIndependent F (fun i : ↥S => normal i.val)) (r : Fin t → F) (s : F) :
    blakleySolveOn normal S hS (fun i => dotProduct (normal i.val) (Fin.cons s r)) = s := by
  let e : Fin (t + 1) ≃ ↥S := (S.orderIsoOfFin hS).toEquiv
  have hrow : LinearIndependent F (blakleySubmatrix normal S hS).row := hlin.comp e e.injective
  have hunit : IsUnit (blakleySubmatrix normal S hS).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrow)
  exact blakleySolveOn_eq_of_isUnit hunit r s

/-- Concrete reconstruction failure game for `blakleySolveOn` on an unbundled family `normal`. -/
@[expose] noncomputable def blakleySolveOnErrorGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, (S κ).card = t κ + 1)
    (adversary : ∀ κ, ProbComp (F κ × (Fin (t κ) → F κ))) (κ : ℕ) : Game := do
  let sr ← ProbComp.eval (adversary κ)
  PMF.pure (decide (blakleySolveOn (normal κ) (S κ) (hS κ)
    (fun i => dotProduct (normal κ i.val) (Fin.cons sr.1 sr.2)) ≠ sr.1))

/-- Exact `0`-error reconstruction for `blakleySolveOn` whenever `S κ` has `t κ + 1` linearly
independent normals, over arbitrary `{Resource} {Within}`. -/
theorem succWithin_blakleySolveOn_of_linearIndependent {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, (S κ).card = t κ + 1)
    (hlin : ∀ κ, LinearIndependent (F κ) (fun i : ↥(S κ) => normal κ i.val))
    (Within : ℕ → Resource → (∀ κ, ProbComp (F κ × (Fin (t κ) → F κ))) → Prop) :
    Game.SuccWithin (blakleySolveOnErrorGame normal S hS) Within (fun _ _ => 0) :=
  fun κ _ _ _ => (Game.succProbability_eq_zero_of_support fun _ hb => by
    simpa [blakleySolveOnErrorGame, PMF.monad_bind_eq_bind,
      blakleySolveOn_eq_of_linearIndependent (hlin κ)] using hb).le

/-- Computable `0`-coin constant plaintext-and-randomness adversary outputting `(1, 0)`. -/
@[expose] def blakleyConstOneSecretAdv (F : ℕ → Type) [∀ κ, One (F κ)] [∀ κ, Zero (F κ)]
    (t : ℕ → ℕ) : ∀ κ, ProbComp (F κ × (Fin (t κ) → F κ)) :=
  fun _ => pure (1, fun _ => 0)

/-- When `blakleySubmatrix (normal κ) (S κ) (hS κ)` is singular (`det = 0`), `blakleySolveOn`
evaluates to `0` on all shares, so `blakleyConstOneSecretAdv` causes reconstruction failure with
exact probability `= 1`. Compose with `Game.SuccWithin.not_of_lt` to refute security below `1`. -/
theorem succProbability_blakleySolveOnErrorGame_of_det_eq_zero
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (S : ∀ κ, Finset (Fin (n κ))) (hS : ∀ κ, (S κ).card = t κ + 1) (κ : ℕ)
    (hdet : (blakleySubmatrix (normal κ) (S κ) (hS κ)).det = 0) :
    Game.succProbability
      (blakleySolveOnErrorGame normal S hS (blakleyConstOneSecretAdv F t) κ) = 1 := by
  exact Game.succProbability_eq_one_of_support fun _ hb => by
    simpa [blakleySolveOnErrorGame, blakleyConstOneSecretAdv, PMF.monad_bind_eq_bind,
      blakleySolveOn, Matrix.inv_def, hdet] using hb

end ConcreteReconstruction

section ConcreteGuessing

/-- Uniform-secret guessing game for unbundled normal vectors `normal` and randomness source `Q`:
samples a uniform secret `s ← uniformOfFintype F` and key `r ← Q κ`, gives the adversary
coalition `T κ`'s view, and succeeds (`true`) when the guess equals `s`. -/
@[expose] noncomputable def blakleyUniformGuessGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ)))
    (adversary : ∀ κ, (↥(T κ) → F κ) → ProbComp (F κ)) (κ : ℕ) : Game := do
  let s ← PMF.uniformOfFintype (F κ)
  let r ← Q κ
  let v : ↥(T κ) → F κ := fun i => dotProduct (normal κ i.val) (Fin.cons s r)
  let g ← ProbComp.eval (adversary κ v)
  PMF.pure (decide (g = s))

/-- **Exact `|F|⁻¹` uniform-secret guessing security** for any unauthorized coalition
`(T κ).card ≤ t κ` under `BlakleyParams`, over arbitrary `{Resource} {Within}`. -/
theorem succWithin_blakleyUniformGuess {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ}
    (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (T : ∀ κ, Finset (Fin (n κ))) (hT : ∀ κ, (T κ).card ≤ t κ)
    (Within : ℕ → Resource → (∀ κ, (↥(T κ) → F κ) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin
      (blakleyUniformGuessGame (fun κ => (params κ).normal)
        (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) T)
      Within (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) := by
  intro κ _ adversary _
  have hclose : ∀ s : F κ, CloseTo
      (AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin (t κ) → F κ))
        (blakleyShare (params κ)) (T κ) s)
      (PMF.uniformOfFintype (↥(T κ) → F κ)) (0 : ℝ≥0) := fun s => by
    rw [blakley_viewDist_eq_uniform (params κ) (T κ) (hT κ) s]
    exact CloseTo.refl _
  simpa [Game.succProbability, blakleyUniformGuessGame, AccessStructure.viewDistOf, blakleyShare,
    PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, add_zero] using
    Game.succProbability_uniform_bind_le_of_closeTo
      (AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin (t κ) → F κ))
        (blakleyShare (params κ)) (T κ))
      (PMF.uniformOfFintype (↥(T κ) → F κ)) hclose (fun v => ProbComp.eval (adversary κ v))

end ConcreteGuessing

section ConcreteSeparations

/-- **Authorized-coalition `= 1` view break** for `blakleyUniformAccessScheme`, delegating directly
to `AccessStructure.Concrete.advantage_accessSchemeViewGame_authorized` whenever
`t κ + 1 ≤ (S κ).card` and `s₀ κ ≠ s₁ κ`. Compose with `Game.IndistinguishableWithin.not_of_lt`
to refute concrete privacy below `1`. -/
theorem advantage_blakleyUniformView_authorized
    {F : ℕ → Type*} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ} (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (S : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, F κ) (κ : ℕ)
    (D : ∀ k, ((i : S k) → F k) → Game)
    (hD : ∀ v, D κ v = ProbComp.eval (accessSchemeReconstructDistinguisher
      ((blakleyUniformAccessScheme (params κ)).reconstruct (S κ)) (s₁ κ) v))
    (hm : s₀ κ ≠ s₁ κ) (hS : t κ + 1 ≤ (S κ).card) :
    Game.advantage
      (accessSchemeViewGame (fun k => blakleyUniformAccessScheme (params k))
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) S s₀ s₁ false D κ)
      (accessSchemeViewGame (fun k => blakleyUniformAccessScheme (params k))
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) S s₀ s₁ true D κ) = 1 :=
  advantage_accessSchemeViewGame_authorized
    (fun k => blakleyUniformAccessScheme (params k))
    (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) S s₀ s₁ κ D hD hm
    (by
      simp only [blakleyUniformAccessScheme, blakleyAccessScheme, AccessScheme.monoSources_access,
        AccessStructure.threshold_authorized_iff]
      exact hS)

/-- If `∑ i : ↥T, w i • normal i.val = Pi.single 0 1`, `dotProduct w` recovers `s` exactly for
every randomness vector `r`. -/
theorem dotProduct_blakley_share_eq {F : Type*} [Semiring F] {t n : ℕ}
    {normal : Fin n → Fin (t + 1) → F} {T : Finset (Fin n)} {w : ↥T → F}
    (hspan : ∑ i : ↥T, w i • normal i.val = Pi.single (0 : Fin (t + 1)) (1 : F))
    (r : Fin t → F) (s : F) :
    dotProduct w (fun i => dotProduct (normal i.val) (Fin.cons s r)) = s := by
  have h0 : ∑ i : ↥T, w i * normal i.val 0 = 1 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hspan 0
  have hsucc : ∀ j : Fin t, ∑ i : ↥T, w i * normal i.val j.succ = 0 := fun j => by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.succ_ne_zero j] using
      congrFun hspan j.succ
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have hterm0 : ∑ i : ↥T, w i * (normal i.val 0 * s) = s := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, h0, one_mul]
  have htermRest : ∑ i : ↥T, ∑ j : Fin t, w i * (normal i.val j.succ * r j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, hsucc j, zero_mul]
  rw [hterm0, htermRest, add_zero]

/-- Computable `0`-coin distinguisher running `dotProduct (w κ)` and testing equality against
`m₁ κ`. -/
@[expose] def blakleyLinearDistinguisher {F : ℕ → Type} [∀ κ, Semiring (F κ)]
    [∀ κ, DecidableEq (F κ)] {n : ℕ → ℕ}
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ) (m₁ : ∀ κ, F κ)
    (κ : ℕ) (v : ↥(T κ) → F κ) : ProbComp Bool :=
  accessSchemeReconstructDistinguisher (dotProduct (w κ)) (m₁ κ) v

/-- Computable `0`-coin linear secret-prediction adversary returning `dotProduct (w κ) v`. -/
@[expose] def blakleyLinearPredictAdversary {F : ℕ → Type} [∀ κ, Semiring (F κ)] {n : ℕ → ℕ}
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ)
    (κ : ℕ) (v : ↥(T κ) → F κ) : ProbComp (F κ) :=
  pure (dotProduct (w κ) v)

/-- Unbundled view distinguishing game over raw normal vectors `normal` and key source `Q`,
matching `accessSchemeViewGame (blakleyUniformAccessScheme params) ...` when `params` is valid. -/
@[expose] noncomputable def blakleyShareViewGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, F κ) (b : Bool)
    (D : ∀ κ, (↥(T κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  ((Q κ).map fun r (i : T κ) =>
    dotProduct (normal κ i.val) (Fin.cons (if b then s₁ κ else s₀ κ) r)).bind
      fun v => ProbComp.eval (D κ v)

/-- Whenever `e₀` lies in the span of `T κ`'s normals (`∑ i, w κ i • normal κ i = Pi.single 0 1`),
`blakleyLinearDistinguisher` achieves exact distinguishing advantage `= 1` between `s₀ κ ≠ s₁ κ`
for every key source `Q κ` (including degenerate `T.card ≤ t` violating `tail_linearIndependent`
and the `t = 0` singleton regime). Compose with `Game.IndistinguishableWithin.not_of_lt` to
refute view privacy below `1`. -/
theorem advantage_blakleyShareView_of_span_e0
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)] {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ)
    (s₀ s₁ : ∀ κ, F κ) (κ : ℕ)
    (hspan : ∑ i : ↥(T κ), w κ i • normal κ i.val = Pi.single (0 : Fin (t κ + 1)) (1 : F κ))
    (hm : s₀ κ ≠ s₁ κ) :
    Game.advantage
      (blakleyShareViewGame normal Q T s₀ s₁ false (blakleyLinearDistinguisher T w s₁) κ)
      (blakleyShareViewGame normal Q T s₀ s₁ true (blakleyLinearDistinguisher T w s₁) κ) = 1 := by
  simp only [blakleyShareViewGame, blakleyLinearDistinguisher,
    accessSchemeReconstructDistinguisher, PMF.bind_map, Function.comp_def, ProbComp.eval_pure,
    dotProduct_blakley_share_eq hspan]
  exact Game.advantage_eq_one_of_support Bool.false_ne_true
    (fun _ hb => by simpa [hm] using hb) (fun _ hb => by simpa using hb)

/-- Whenever `e₀` lies in `T κ`'s normal span, computable `blakleyLinearPredictAdversary` wins
`blakleyUniformGuessGame` with exact probability `= 1` (contrasting with `≤ |F|⁻¹` under valid
`BlakleyParams`). Compose with `Game.SuccWithin.not_of_lt` to refute guessing security below `1`.
-/
theorem succProbability_blakleyLinearPredict
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ) (κ : ℕ)
    (hspan : ∑ i : ↥(T κ), w κ i • normal κ i.val = Pi.single (0 : Fin (t κ + 1)) (1 : F κ)) :
    Game.succProbability
      (blakleyUniformGuessGame normal Q T (blakleyLinearPredictAdversary T w) κ) = 1 := by
  exact Game.succProbability_eq_one_of_support fun _ hb => by
    simpa [blakleyUniformGuessGame, blakleyLinearPredictAdversary, PMF.monad_bind_eq_bind,
      dotProduct_blakley_share_eq hspan] using hb

/-- Fixed-secret (`b = false`, secret `s₀ κ`) vs uniform-secret (`b = true`, `s ← uniformOfFintype`)
view distinguishing game over `normal` and key source `Q`. -/
@[expose] noncomputable def blakleyLeakVsUniformGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {t n : ℕ → ℕ} (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (s₀ : ∀ κ, F κ) (b : Bool)
    (D : ∀ κ, (↥(T κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game := do
  let s ← if b then PMF.uniformOfFintype (F κ) else PMF.pure (s₀ κ)
  let r ← Q κ
  ProbComp.eval (D κ fun i => dotProduct (normal κ i.val) (Fin.cons s r))

/-- Under valid `BlakleyParams`, every unauthorized coalition (`(T κ).card ≤ t κ`) has `0`
concrete advantage in `blakleyLeakVsUniformGame` over arbitrary `{Resource} {Within}`. -/
theorem indistinguishableWithin_blakleyLeakVsUniform_of_valid {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {t n : ℕ → ℕ} (params : ∀ κ, BlakleyParams (F κ) (t κ) (n κ))
    (T : ∀ κ, Finset (Fin (n κ))) (hT : ∀ κ, (T κ).card ≤ t κ) (s₀ : ∀ κ, F κ)
    (Within : ℕ → Resource → (∀ κ, (↥(T κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (blakleyLeakVsUniformGame (fun κ => (params κ).normal)
        (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) T s₀ false)
      (blakleyLeakVsUniformGame (fun κ => (params κ).normal)
        (fun κ => PMF.uniformOfFintype (Fin (t κ) → F κ)) T s₀ true)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  have hlaw : ∀ s : F κ,
      ((PMF.uniformOfFintype (Fin (t κ) → F κ)).bind fun r =>
        ProbComp.eval (D κ fun i => dotProduct ((params κ).normal i.val) (Fin.cons s r))) =
        (PMF.uniformOfFintype (↥(T κ) → F κ)).bind fun v => ProbComp.eval (D κ v) := fun s => by
    have hu := blakley_viewDist_eq_uniform (params κ) (T κ) (hT κ) s
    dsimp only [AccessStructure.viewDistOf, blakleyShare] at hu
    rw [← hu, PMF.bind_map]
    rfl
  have h0 :
      blakleyLeakVsUniformGame (fun k => (params k).normal)
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) T s₀ false D κ =
        (PMF.uniformOfFintype (↥(T κ) → F κ)).bind fun v => ProbComp.eval (D κ v) := by
    dsimp only [blakleyLeakVsUniformGame]
    simp only [PMF.monad_bind_eq_bind, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
    exact hlaw (s₀ κ)
  have h1 :
      blakleyLeakVsUniformGame (fun k => (params k).normal)
        (fun k => PMF.uniformOfFintype (Fin (t k) → F k)) T s₀ true D κ =
        (PMF.uniformOfFintype (↥(T κ) → F κ)).bind fun v => ProbComp.eval (D κ v) := by
    dsimp only [blakleyLeakVsUniformGame]
    simp only [PMF.monad_bind_eq_bind, ↓reduceIte, hlaw, PMF.bind_const]
  rw [h0, h1, Game.advantage_self]

/-- When `e₀` lies in `T κ`'s normal span (e.g. degenerate `Fin.tail (normal i₀) = 0` or `t κ = 0`),
computable `blakleyLinearDistinguisher` achieves exact advantage `1 - |F κ|⁻¹`
(`(Fintype.card (F κ) - 1 : ℝ≥0) / Fintype.card (F κ)`) in `blakleyLeakVsUniformGame`. Compose
with `Game.IndistinguishableWithin.not_of_lt` to refute leakage security below `1 - |F κ|⁻¹`. -/
theorem advantage_blakleyLeakVsUniform_of_span_e0
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {t n : ℕ → ℕ}
    (normal : ∀ κ, Fin (n κ) → Fin (t κ + 1) → F κ)
    (Q : ∀ κ, PMF (Fin (t κ) → F κ))
    (T : ∀ κ, Finset (Fin (n κ))) (w : ∀ κ, ↥(T κ) → F κ) (s₀ : ∀ κ, F κ) (κ : ℕ)
    (hspan : ∑ i : ↥(T κ), w κ i • normal κ i.val = Pi.single (0 : Fin (t κ + 1)) (1 : F κ)) :
    Game.advantage
      (blakleyLeakVsUniformGame normal Q T s₀ false (blakleyLinearDistinguisher T w s₀) κ)
      (blakleyLeakVsUniformGame normal Q T s₀ true (blakleyLinearDistinguisher T w s₀) κ) =
      (Fintype.card (F κ) - 1 : ℝ≥0) / Fintype.card (F κ) := by
  have hbody (s : F κ) :
      ((Q κ).bind fun r => ProbComp.eval (blakleyLinearDistinguisher T w s₀ κ
        fun i => dotProduct (normal κ i.val) (Fin.cons s r))) =
        PMF.pure (decide (s = s₀ κ)) := by
    simp_rw [blakleyLinearDistinguisher, accessSchemeReconstructDistinguisher, ProbComp.eval_pure,
      dotProduct_blakley_share_eq hspan, PMF.bind_const]
  have hsucc0 :
      Game.succProbability
        (blakleyLeakVsUniformGame normal Q T s₀ false (blakleyLinearDistinguisher T w s₀) κ) =
        1 := by
    exact Game.succProbability_eq_one_of_support fun _ hb => by
      simpa [blakleyLeakVsUniformGame, PMF.monad_bind_eq_bind, hbody] using hb
  have hsucc1 :
      Game.succProbability
        (blakleyLeakVsUniformGame normal Q T s₀ true (blakleyLinearDistinguisher T w s₀) κ) =
        (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
    rw [Game.succProbability_eq_iff_apply_true_eq]
    dsimp only [blakleyLeakVsUniformGame]
    simp only [PMF.monad_bind_eq_bind, ↓reduceIte, hbody]
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (s₀ κ)]
    · simp [PMF.uniformOfFintype_apply]
    · intro s _ hs
      simp [PMF.pure_apply, hs]
    · simp
  have hcard : (1 : ℝ≥0) ≤ Fintype.card (F κ) := by
    exact_mod_cast Fintype.card_pos (α := F κ)
  have hne : (Fintype.card (F κ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F κ)
  rw [← NNReal.coe_inj, Game.coe_advantage, hsucc0, hsucc1]
  push_cast [hcard]
  have hle : ((Fintype.card (F κ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := F κ))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  field_simp [hne]

end ConcreteSeparations

end Cslib.Crypto.Protocols.SecretSharing
