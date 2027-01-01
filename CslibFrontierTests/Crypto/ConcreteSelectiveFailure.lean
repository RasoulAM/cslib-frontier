/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.PIR.SelectiveFailure
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Crypto.Protocols.SelectiveFailure.Concrete

/-!
# Tests: concrete selective-failure security games and refutations

Validates the protocol-agnostic concrete bridge in
`CslibFrontier.Crypto.Protocols.SelectiveFailure.Concrete`:
* Non-PIR `indexedPayloadModel`: quantitative distinguishing refutation (`ε < advantage`),
  quantitative hidden-bit guessing refutation (`ε < (1 + advantage) / 2`), and deterministic `< 1`
  refutations.
* Passive-view PIR immunity (`PIR.twoServer`): concrete `0`-advantage indistinguishability and
  `1 / 2`-guessing security via dot notation on `Model.IsSelectiveFailureFree`.
* Row-flip attack on `((twoServer (Fin 2)).rows (Fin 2))` in `(true, false)` orientation: exact
  negated-bit guessing probability `1` (`coe_succProbability_selectiveFailureGuessGame_not`), plus
  distinguishing and guessing refutations.
* Single-server `lagrangeShiftAttack` (`Δ = 2`) on the non-aborting `decide (· = 1)` totalization
  of Shamir PIR (`SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2) (p := 5)`) in
  `(false, true)` orientation: exact direct guessing probability `1`, distinguishing refutation,
  and guessing refutations; contrasted on the exact same `ZMod 5` attack with concrete
  `0`-advantage indistinguishability and `1 / 2`-guessing immunity under field-valued and aborting
  `Option Bool` Lagrange decoding.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteSelectiveFailure

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
  Cslib.Crypto.Protocols.SelectiveFailure Cslib.Crypto.Protocols.PIR
open scoped NNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Non-PIR `indexedPayloadModel` quantitative and deterministic refutations -/

theorem indexedPayload_not_indistinguishableWithin :
    let m : Fin 2 → Fin 4 → Bool := fun _ s => decide (s = 0)
    let M := indexedPayloadModel m
    let dev := indexedPayloadPerturb m 0 0 false
    ¬ Game.IndistinguishableWithin (M.selectiveFailureDistGame dev (fun _ => 0))
        (M.selectiveFailureDistGame dev (fun _ => 1)) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (3 / 4 : ℝ≥0)) :=
  Model.not_selectiveFailureDist_indistinguishableWithin_lt
    (indexedPayloadModel fun (_ : Fin 2) (s : Fin 4) => decide (s = 0))
    (n := 0) (r := ()) trivial (by
      have hadv : (indexedPayloadModel fun (_ : Fin 2) (s : Fin 4) => decide (s = 0)).advantage
          (indexedPayloadPerturb (fun (_ : Fin 2) (s : Fin 4) => decide (s = 0)) 0 0 false)
          (fun _ => 0) (fun _ => 1) = 1 :=
        advantage_indexedPayload_eq_one _ 0 0 (by decide) rfl (by decide)
      rw [hadv]
      norm_num)

theorem indexedPayload_not_guess_succWithin :
    let m : Fin 2 → Fin 4 → Bool := fun _ s => decide (s = 0)
    let M := indexedPayloadModel m
    let dev := indexedPayloadPerturb m 0 0 false
    ¬ Game.SuccWithin (M.selectiveFailureGuessGame dev (fun _ => 0) (fun _ => 1))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) :=
  Model.not_selectiveFailureGuess_succWithin_lt
    (indexedPayloadModel fun (_ : Fin 2) (s : Fin 4) => decide (s = 0))
    (n := 0) (r := ()) trivial trivial (by
      have hadv : (indexedPayloadModel fun (_ : Fin 2) (s : Fin 4) => decide (s = 0)).advantage
          (indexedPayloadPerturb (fun (_ : Fin 2) (s : Fin 4) => decide (s = 0)) 0 0 false)
          (fun _ => 0) (fun _ => 1) = 1 :=
        advantage_indexedPayload_eq_one _ 0 0 (by decide) rfl (by decide)
      rw [hadv]
      norm_num)

theorem indexedPayload_det_not_guess_succWithin :
    let m : Fin 2 → Fin 4 → Bool := fun _ s => decide (s = 0)
    let M := indexedPayloadModel m
    let dev := indexedPayloadPerturb m 0 0 false
    ¬ Game.SuccWithin (M.selectiveFailureGuessGame dev (fun _ => 1) (fun _ => 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) :=
  (isDeterministicAttack_indexedPayload (fun (_ : Fin 2) (s : Fin 4) => decide (s = 0))
    0 0 (by decide)).not_selectiveFailureGuess_succWithin_lt
    (w₀ := fun _ => (1 : Fin 4)) (w₁ := fun _ => (0 : Fin 4))
    (by decide) (n := 0) (r := ()) trivial (by norm_num)

/-! ### 2. Selective-failure immunity of `PIR.twoServer` via `Model.IsSelectiveFailureFree` -/

theorem twoServer_indistinguishableWithin
    (x : Fin 4 → Bool) (s₀ : Bool) (malAns : (Fin 4 → Bool) → Bool) (i₀ i₁ : Fin 4) :
    Game.IndistinguishableWithin
      (((twoServer (Fin 4)).selectiveFailureModel x).selectiveFailureDistGame (s₀, malAns) i₀)
      (((twoServer (Fin 4)).selectiveFailureModel x).selectiveFailureDistGame (s₀, malAns) i₁)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  (isSelectiveFailureFree_twoServer x).indistinguishableWithin (s₀, malAns) i₀ i₁ _

theorem twoServer_guess_succWithin
    (x : Fin 4 → Bool) (s₀ : Bool) (malAns : (Fin 4 → Bool) → Bool) (i₀ i₁ : Fin 4) :
    Game.SuccWithin
      (((twoServer (Fin 4)).selectiveFailureModel x).selectiveFailureGuessGame (s₀, malAns) i₀ i₁)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  (isSelectiveFailureFree_twoServer x).guess_succWithin (s₀, malAns) i₀ i₁ _

/-! ### 3. `rowsFlipAttack` in `(true, false)` orientation -/

theorem rowsFlip_guess_succProbability_eq_one (x : Fin 2 × Fin 2 → Bool) :
    let base := twoServer (Fin 2)
    let P := base.rows (Fin 2)
    let dev := (false, base.rowsFlipAttack x false 0)
    (Game.succProbability
        ((P.selectiveFailureModel x).selectiveFailureGuessGame dev (0, 0) (1, 0)
          (fun fail => pure (!fail)) 0) : ℝ) = 1 := by
  intro base P dev
  have hdet : (P.selectiveFailureModel x).IsDeterministicAttack dev
      (fun ji => decide (ji.1 = 0)) :=
    IndexedScheme.isDeterministicAttack_rows isCorrect_twoServer
      (IndexedScheme.hasXorReconstruct_twoServer (Fin 2)) x false 0
  rw [Model.coe_succProbability_selectiveFailureGuessGame_not,
    hdet.failureProb_eq_one rfl, hdet.failureProb_eq_zero (by decide)]
  norm_num

theorem rowsFlip_not_indistinguishableWithin (x : Fin 2 × Fin 2 → Bool) :
    let base := twoServer (Fin 2)
    let P := base.rows (Fin 2)
    let dev := (false, base.rowsFlipAttack x false 0)
    ¬ Game.IndistinguishableWithin
        ((P.selectiveFailureModel x).selectiveFailureDistGame dev (0, 0))
        ((P.selectiveFailureModel x).selectiveFailureDistGame dev (1, 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  intro base P dev
  have hdet : (P.selectiveFailureModel x).IsDeterministicAttack dev
      (fun ji => decide (ji.1 = 0)) :=
    IndexedScheme.isDeterministicAttack_rows isCorrect_twoServer
      (IndexedScheme.hasXorReconstruct_twoServer (Fin 2)) x false 0
  exact hdet.not_selectiveFailureDist_indistinguishableWithin_lt
    (w₀ := (0, 0)) (w₁ := (1, 0)) (by decide) (n := 0) (r := ()) trivial (by norm_num)

theorem rowsFlip_not_guess_succWithin (x : Fin 2 × Fin 2 → Bool) :
    let base := twoServer (Fin 2)
    let P := base.rows (Fin 2)
    let dev := (false, base.rowsFlipAttack x false 0)
    ¬ Game.SuccWithin
        ((P.selectiveFailureModel x).selectiveFailureGuessGame dev (0, 0) (1, 0))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  intro base P dev
  have hdet : (P.selectiveFailureModel x).IsDeterministicAttack dev
      (fun ji => decide (ji.1 = 0)) :=
    IndexedScheme.isDeterministicAttack_rows isCorrect_twoServer
      (IndexedScheme.hasXorReconstruct_twoServer (Fin 2)) x false 0
  exact hdet.not_selectiveFailureGuess_succWithin_lt
    (w₀ := (0, 0)) (w₁ := (1, 0)) (by decide) (n := 0) (r := ()) trivial (by norm_num)

/-! ### 4. Indicator-decoded vs. shift-invariant Shamir PIR (`Δ = 2` over `ZMod 5`) -/

theorem shamir_guess_succProbability_eq_one :
    let params :=
      SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2) (p := 5) (by decide) (by decide)
    let P := PIR.shamir (Fin 3) params
    let x : Fin 3 → Bool := fun i => decide (i = 2)
    let dev : Fin 2 × ((Fin 3 → ZMod 5) → ZMod 5) :=
      (0, P.lagrangeShiftAttack params x 0 (2 : ZMod 5))
    (Game.succProbability
        ((P.selectiveFailureModel x).selectiveFailureGuessGame dev 0 2 pure 0) : ℝ) = 1 := by
  intro params P x dev
  have hdet : (P.selectiveFailureModel x).IsDeterministicAttack dev x :=
    PIR.isDeterministicAttack_shamir params x 0 (by decide) (by decide)
  rw [Model.coe_succProbability_selectiveFailureGuessGame_pure,
    hdet.failureProb_eq_zero (by decide), hdet.failureProb_eq_one rfl]
  norm_num

theorem shamir_not_indistinguishableWithin :
    let params :=
      SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2) (p := 5) (by decide) (by decide)
    let P := PIR.shamir (Fin 3) params
    let x : Fin 3 → Bool := fun i => decide (i = 2)
    let dev : Fin 2 × ((Fin 3 → ZMod 5) → ZMod 5) :=
      (0, P.lagrangeShiftAttack params x 0 (2 : ZMod 5))
    ¬ Game.IndistinguishableWithin
        ((P.selectiveFailureModel x).selectiveFailureDistGame dev 0)
        ((P.selectiveFailureModel x).selectiveFailureDistGame dev 2)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  intro params P x dev
  have hdet : (P.selectiveFailureModel x).IsDeterministicAttack dev x :=
    PIR.isDeterministicAttack_shamir params x 0 (by decide) (by decide)
  exact hdet.not_selectiveFailureDist_indistinguishableWithin_lt
    (w₀ := (0 : Fin 3)) (w₁ := (2 : Fin 3)) (by decide) (n := 0) (r := ()) trivial (by norm_num)

theorem shamir_not_guess_succWithin :
    let params :=
      SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2) (p := 5) (by decide) (by decide)
    let P := PIR.shamir (Fin 3) params
    let x : Fin 3 → Bool := fun i => decide (i = 2)
    let dev : Fin 2 × ((Fin 3 → ZMod 5) → ZMod 5) :=
      (0, P.lagrangeShiftAttack params x 0 (2 : ZMod 5))
    ¬ Game.SuccWithin
        ((P.selectiveFailureModel x).selectiveFailureGuessGame dev 0 2)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  intro params P x dev
  have hdet : (P.selectiveFailureModel x).IsDeterministicAttack dev x :=
    PIR.isDeterministicAttack_shamir params x 0 (by decide) (by decide)
  exact hdet.not_selectiveFailureGuess_succWithin_lt
    (w₀ := (0 : Fin 3)) (w₁ := (2 : Fin 3)) (by decide) (n := 0) (r := ()) trivial (by norm_num)

theorem shamir_field_indistinguishableWithin_and_guess_succWithin :
    let params :=
      SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2) (p := 5) (by decide) (by decide)
    let P := PIR.shamir (Fin 3) params
    let x : Fin 3 → Bool := fun i => decide (i = 2)
    let M := P.lagrangeDecodedModel params id (fun b => if b then (1 : ZMod 5) else 0) x
    let dev : Fin 2 × ((Fin 3 → ZMod 5) → ZMod 5) :=
      (0, P.lagrangeShiftAttack params x 0 (2 : ZMod 5))
    Game.IndistinguishableWithin
        (M.selectiveFailureDistGame dev 0)
        (M.selectiveFailureDistGame dev 2)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (M.selectiveFailureGuessGame dev 0 2)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro params P x M dev
  have hsff : M.IsSelectiveFailureFree :=
    PIR.isSelectiveFailureFree_shamir_field params (by decide) x
  exact ⟨hsff.indistinguishableWithin dev 0 2 _, hsff.guess_succWithin dev 0 2 _⟩

theorem shamir_optionBool_indistinguishableWithin_and_guess_succWithin :
    let params :=
      SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 2) (p := 5) (by decide) (by decide)
    let P := PIR.shamir (Fin 3) params
    let x : Fin 3 → Bool := fun i => decide (i = 2)
    let M := P.lagrangeDecodedModel params IndexedScheme.lagrangeDecodeOptionBool some x
    let dev : Fin 2 × ((Fin 3 → ZMod 5) → ZMod 5) :=
      (0, P.lagrangeShiftAttack params x 0 (2 : ZMod 5))
    Game.IndistinguishableWithin
        (M.selectiveFailureDistGame dev 0)
        (M.selectiveFailureDistGame dev 2)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (M.selectiveFailureGuessGame dev 0 2)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro params P x M dev
  have hsff : M.IsSelectiveFailureFree :=
    PIR.isSelectiveFailureFree_shamir_optionBool params (by decide) x
  exact ⟨hsff.indistinguishableWithin dev 0 2 _, hsff.guess_succWithin dev 0 2 _⟩

end CslibFrontierTests.Crypto.ConcreteSelectiveFailure
