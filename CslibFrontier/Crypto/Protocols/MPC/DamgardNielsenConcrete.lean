/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.DamgardNielsen
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security Bounds and Threshold Separations for Passive Damgård-Nielsen MPC

This module lifts the Damgård-Nielsen double-sharing, Vandermonde extraction, and passive
(semi-honest) static 1-round online multiplication guarantees of
`CslibFrontier.Crypto.Protocols.MPC.DamgardNielsen` to concrete, resource-parameterized
`Game.IndistinguishableWithin` and `Game.SuccWithin` statements over arbitrary `{Resource : Type*}`
and `{Within}`, together with matching lower bounds, sharp threshold-violation breaks, and an
active-deviation break showing why the multiplication security statements require passive
(semi-honest) static corruptions.

## Scope and gaps

* **Passive (semi-honest) static corruption for `dn07MulProtocol`:**
  All positive concrete multiplication privacy and reconstruction-correctness statements
  (`dn07Mul_of_shares_semiHonestStatic_indistinguishableWithin`,
  `dn07Mul_semiHonestStatic_indistinguishableWithin`,
  `dn07MulSharedInput_sim_semiHonestStatic_indistinguishableWithin`,
  `dn07MulSharedInput_semiHonestStatic_indistinguishableWithin`, and
  `dn07MulReconFailure_semiHonest_succWithin`) hold only under passive (semi-honest) static
  corruptions (and honest execution for reconstruction). Because `dn07MulFinish` interpolates all
  `m` broadcast values without degree-`2t` verification or dispute control, even a single actively
  corrupted party below threshold shifting its broadcast by `δ ≠ 0` corrupts output reconstruction
  and breaks active simulation with probability `1`
  (`succProbability_dn07MulActiveShiftFailureGame_eq_one`, `advantage_dn07MulActiveShift_eq_one`).
* **Ideal-oracle hybrid model and uncertified simulator:**
  The positive passive (semi-honest) static `dn07MulProtocol` privacy statements run in the ideal
  `doubleShareWorld` oracle model with the uncertified `noncomputable` `ProbComp` simulators
  `dn07MulSim` and `dn07MulSharedInputSim`, and the concrete guessing/indistinguishability bounds
  hold information-theoretically against arbitrary (including unbounded) `Within`-admissible
  adversaries (`#5285`).
* **Dealing-phase corruption model:**
  `vandermondeExtract_indistinguishableWithin` lifts `eval_map_vandermondeExtract_dealWithCorrupt`
  on extracted shares for static deterministic valid dealings (`dealWithCorrupt`) without modeling
  dealing-phase views. `vandermondeExtractDealingView_indistinguishableWithin` and
  `vandermondeExtractCoordGuess_succWithin` strengthen this to rushing probabilistic valid
  dealings (`dealWithRushingCorrupt`) and expose the full coalition view `RushingDealingView`
  (`honView`, complete corrupt `DealtDoubleShare` dealings `corr`, and arbitrary adversary
  state/coins `advState : Aux`, deterministically projecting via `dealingTranscript` to
  `fun j : Fin (m κ) => (I κ).restrict (dealt j)`, still assuming corrupted dealers supply valid
  `DealtDoubleShare` instances rather than an interactive complaint/dispute VSS subprotocol).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareRealJointGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareIdealJointGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareUniformSim`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareGuessGame`: single double-sharing joint
  and secret-guessing concrete games.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.sampleDoubleShareBatchRealJointGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.sampleDoubleShareBatchUniformJointGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtractDealingViewRealGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtractDealingViewIdealGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtractCoordGuessGame`: batched
  double-sharing and full-coalition-view rushing Vandermonde-extraction games.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulOutputDist`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulSharedInputRealGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulSharedInputOutputSimGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulSharedInputSim`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulReconFailureGame`: passive (semi-honest)
  static DN07 multiplication games.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareReconstructGuesser`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareJointReconstructTest`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtractReconstructGuesser`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtractDealingViewReconstructTest`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulInput2ReconstructTest`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulPlaintextLeakGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulPlaintextLeakTest`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulActiveShiftFailureGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulActiveShiftJointGame`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulOutputCheckTest`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.paramsTwoOne`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.zeroDoubleShareWorld`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulTwoOneFailureGame`: threshold-violation,
  below-threshold plaintext-leakage, active broadcast-shift, and `m = 2, t = 1` failure
  witnesses.

## Main results

* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.sampleDoubleShare_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.succProbability_doubleShareGuessGame_eq_inv`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.doubleShareGuess_succWithin`: `0`-error joint
  indistinguishability and exact `(Fintype.card (F κ) : ℝ≥0)⁻¹` guessing security when
  `I.card ≤ threshold`.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtract_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.sampleDoubleShareBatch_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtractDealingView_indistinguishableWithin`,
  `succProbability_vandermondeExtractCoordGuessGame_eq_inv`, and
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.vandermondeExtractCoordGuess_succWithin`:
  `0`-error batch extraction equivalence, `0`-error rushing full-coalition-view joint
  indistinguishability, and exact `(Fintype.card (F κ) : ℝ≥0)⁻¹` per-coordinate guessing bounds
  given the full coalition view `RushingDealingView`.
* `dn07Mul_of_shares_semiHonestStatic_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07Mul_semiHonestStatic_indistinguishableWithin`,
  `dn07MulSharedInput_sim_semiHonestStatic_indistinguishableWithin`,
  `dn07MulSharedInput_semiHonestStatic_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.dn07MulReconFailure_semiHonest_succWithin`:
  `0`-error passive (semi-honest) static DN07 privacy and `0`-error honest output reconstruction
  when `2 * threshold < m`.
* Threshold-violation and active-deviation lower bounds (`Shamir.authorized`,
  `threshold + 1 ≤ I.card`, giving `1` guessing probability on `sampleDoubleShare` and
  `vandermondeExtract`, `1 - |F|⁻¹` view-simulation advantage, and `1` shared-input separation;
  active broadcast shift `δ ≠ 0` by a single party giving failure probability `1` and active
  simulation advantage `1`; and `2 * threshold ≥ m` at `t = 1, m = 2` giving failure probability
  `1`):
  `succProbability_doubleShareGuessGame_reconstruct_eq_one`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.advantage_doubleShareJoint_reconstruct_of_authorized`,
  `succProbability_vandermondeExtractCoordGuessGame_reconstruct_eq_one`,
  `advantage_vandermondeExtractDealingView_reconstruct_of_authorized`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.advantage_dn07MulSharedInputReal_eq_one`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.exists_advantage_dn07MulPlaintextLeak_ge`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.reconstruct_dn07MulFinish_activeShift`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.succProbability_dn07MulActiveShiftFailureGame_eq_one`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.advantage_dn07MulActiveShift_eq_one`,
  `Cslib.Crypto.Protocols.MPC.DamgardNielsen.succProbability_dn07MulTwoOneFailureGame_eq_one`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.DamgardNielsen

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal

/-! ### Shared uniform-product guessing probability helper -/

private theorem eval_bind_uniformProd_guess_eq_inv {α F V : Type} [Fintype F] [Nonempty F]
    [DecidableEq F] [Fintype V] [Nonempty V] (μ : PMF α) (extract : α → F × V)
    (hunif : μ.map extract = PMF.uniformOfFintype (F × V)) (D : V → ProbComp F) :
    Game.succProbability
      (μ.bind fun a => (D (extract a).2).eval.map fun guess => decide (guess = (extract a).1)) =
      (Fintype.card F : ℝ≥0)⁻¹ := by
  refine (congrArg Game.succProbability ?_).trans
    (Game.succProbability_bind_uniformOfFintype_decide_eq (PMF.uniformOfFintype V)
      fun v => (D v).eval)
  refine (PMF.bind_map μ extract
    fun p => (D p.2).eval.map fun g => decide (g = p.1)).symm.trans ?_
  rw [hunif, ← PMF.uniformOfFintype_prod F V]
  simp only [rhl_inline]
  rhl_swap left x to_front

/-! ### 1. Single double-sharing (`sampleDoubleShare`) concrete security -/

/-- Real `(secret, I.restrict sh)` joint experiment for `sampleDoubleShare`. -/
@[expose] noncomputable def doubleShareRealJointGame
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ))
    (D : ∀ κ, F κ × (I κ → DoubleShare (F κ)) → ProbComp Bool) (κ : ℕ) : Game :=
  (sampleDoubleShare (params κ) (h2t κ)).eval.bind fun sh =>
    (D κ (Shamir.Polynomial.reconstruct (params κ).point (degTShares sh),
      (I κ).restrict sh)).eval

/-- Simulated `(uniform secret, S)` joint experiment for `sampleDoubleShare` against an arbitrary
view simulator `S`. -/
@[expose] noncomputable def doubleShareIdealJointGame
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (I : ∀ κ, Finset (Party κ)) (S : ∀ κ, ProbComp (I κ → DoubleShare (F κ)))
    (D : ∀ κ, F κ × (I κ → DoubleShare (F κ)) → ProbComp Bool) (κ : ℕ) : Game :=
  (ProbComp.eval do
    let secret ← ProbComp.uniform (F κ)
    let view ← S κ
    return (secret, view)).bind fun p => (D κ p).eval

/-- Canonical uniform simulator for `I`-restricted `DoubleShare` tuples. -/
@[expose] noncomputable def doubleShareUniformSim
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (Party κ)]
    (I : ∀ κ, Finset (Party κ)) (κ : ℕ) : ProbComp (I κ → DoubleShare (F κ)) :=
  ProbComp.uniform (I κ → DoubleShare (F κ))

/-- **Concrete `0`-error joint privacy of `sampleDoubleShare`:** whenever
`(I κ).card ≤ (params κ).threshold`, `doubleShareRealJointGame` and
`doubleShareIdealJointGame` with `doubleShareUniformSim` are `0`-indistinguishable over arbitrary
`{Resource}` and `{Within}`. -/
theorem sampleDoubleShare_indistinguishableWithin {Resource : Type*}
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (Within : ℕ → Resource →
      (∀ κ, F κ × (I κ → DoubleShare (F κ)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (doubleShareRealJointGame params h2t I)
      (doubleShareIdealJointGame I (doubleShareUniformSim I))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  rw [doubleShareRealJointGame, doubleShareIdealJointGame, doubleShareUniformSim]
  simp only [bind_pure_comp, ProbComp.eval_uniform, PMF.uniformOfFintype_prod,
    ← eval_map_secret_and_restrict_sampleDoubleShare (params κ) (h2t κ) (I κ) (hI κ), rhl_inline]
  exact (Game.advantage_self _).le

/-- Secret-guessing game for `sampleDoubleShare`: adversary `D κ` observes `(I κ).restrict sh`
and tries to output `Shamir.Polynomial.reconstruct (params κ).point (degTShares sh)`. -/
@[expose] noncomputable def doubleShareGuessGame
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ))
    (D : ∀ κ, (I κ → DoubleShare (F κ)) → ProbComp (F κ)) (κ : ℕ) : Game :=
  (sampleDoubleShare (params κ) (h2t κ)).eval.bind fun sh =>
    (D κ ((I κ).restrict sh)).eval.map fun guess =>
      decide (guess = Shamir.Polynomial.reconstruct (params κ).point (degTShares sh))

/-- Exact guessing probability `(Fintype.card (F κ) : ℝ≥0)⁻¹` for any guesser `D` when
`(I κ).card ≤ (params κ).threshold`. -/
theorem succProbability_doubleShareGuessGame_eq_inv
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (D : ∀ κ, (I κ → DoubleShare (F κ)) → ProbComp (F κ))
    (κ : ℕ) (hI : (I κ).card ≤ (params κ).threshold) :
    Game.succProbability (doubleShareGuessGame params h2t I D κ) =
      (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
  classical
  exact eval_bind_uniformProd_guess_eq_inv (sampleDoubleShare (params κ) (h2t κ)).eval
    (fun sh => (Shamir.Polynomial.reconstruct (params κ).point (degTShares sh),
      (I κ).restrict sh))
    (eval_map_secret_and_restrict_sampleDoubleShare (params κ) (h2t κ) (I κ) hI) (D κ)

/-- **Concrete secret-guessing bound for `sampleDoubleShare`:** for `I.card ≤ threshold` and
arbitrary `{Resource}` / `{Within}`, every guesser succeeds with probability at most `|F κ|⁻¹`. -/
theorem doubleShareGuess_succWithin {Resource : Type*}
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (Within : ℕ → Resource → (∀ κ, (I κ → DoubleShare (F κ)) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin (doubleShareGuessGame params h2t I) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) := fun κ _ D _ =>
  (succProbability_doubleShareGuessGame_eq_inv params h2t I D κ (hI κ)).le

/-! ### 2. Batched double-sharing and Vandermonde extraction concrete security -/

/-- **Concrete `0`-error Vandermonde corruption extraction:** for `I.card ≤ threshold`
and fixed, valid (`DealtDoubleShare`) double-sharings `adv` dealt by the corrupt coalition `I`,
`vandermondeExtract` applied to `dealWithCorrupt` is `0`-indistinguishable from honest
`sampleDoubleShareBatch` over arbitrary `{Resource, Within}`. -/
theorem vandermondeExtract_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (adv : ∀ κ, I κ → DealtDoubleShare (params κ)
      ((Fintype.card_fin (m κ)).symm ▸ h2t κ))
    (Within : ℕ → Resource →
      (∀ κ, (Fin (m κ - (params κ).threshold) → Fin (m κ) → DoubleShare (F κ)) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((dealWithCorrupt (params κ) (h2t κ) (I κ) (adv κ)).eval.map
          (vandermondeExtract (params κ))).bind fun sh => (D κ sh).eval)
      (fun D κ =>
        (sampleDoubleShareBatch (params κ) (h2t κ) (m κ - (params κ).threshold)).eval.bind
          fun sh => (D κ sh).eval)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  simp only [eval_map_vandermondeExtract_dealWithCorrupt (params κ) (h2t κ) (I κ) (hI κ) (adv κ)]
  exact (Game.advantage_self _).le

/-- Real batch `(secrets, coalition views)` experiment for `sampleDoubleShareBatch`. -/
@[expose] noncomputable def sampleDoubleShareBatchRealJointGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (k : ℕ → ℕ) (I : ∀ κ, Finset (Fin (m κ)))
    (D : ∀ κ, (Fin (k κ) → F κ) × (Fin (k κ) → I κ → DoubleShare (F κ)) → ProbComp Bool)
    (κ : ℕ) : Game :=
  (sampleDoubleShareBatch (params κ) (h2t κ) (k κ)).eval.bind fun sh =>
    (D κ (fun l => Shamir.Polynomial.reconstruct (params κ).point (degTShares (sh l)),
      fun l => (I κ).restrict (sh l))).eval

/-- Uniform independent baseline for batch `(secrets, coalition views)`. -/
@[expose] noncomputable def sampleDoubleShareBatchUniformJointGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (k : ℕ → ℕ) (I : ∀ κ, Finset (Fin (m κ)))
    (D : ∀ κ, (Fin (k κ) → F κ) × (Fin (k κ) → I κ → DoubleShare (F κ)) → ProbComp Bool)
    (κ : ℕ) : Game :=
  (PMF.uniformOfFintype ((Fin (k κ) → F κ) × (Fin (k κ) → I κ → DoubleShare (F κ)))).bind
    fun p => (D κ p).eval

/-- **Concrete `0`-error joint privacy of `sampleDoubleShareBatch`:** for `I.card ≤ threshold`,
all `k κ` degree-`t` secrets and coalition views are jointly uniform and independent with `0`
distinguishing error over arbitrary `{Resource, Within}`. -/
theorem sampleDoubleShareBatch_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (k : ℕ → ℕ) (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (Within : ℕ → Resource →
      (∀ κ, (Fin (k κ) → F κ) × (Fin (k κ) → I κ → DoubleShare (F κ)) → ProbComp Bool) →
        Prop) :
    Game.IndistinguishableWithin
      (sampleDoubleShareBatchRealJointGame params h2t k I)
      (sampleDoubleShareBatchUniformJointGame k I)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  simp only [sampleDoubleShareBatchRealJointGame, sampleDoubleShareBatchUniformJointGame,
    ← eval_map_secrets_and_restrict_sampleDoubleShareBatch (params κ) (h2t κ) (I κ) (hI κ),
    rhl_inline]
  exact (Game.advantage_self _).le

/-- Real joint `(extracted secrets, full rushing coalition view)` experiment for
`dealWithRushingCorrupt` followed by `vandermondeExtract`, handing `D κ` the full
`RushingDealingView` (`honView`, complete corrupt dealings `corr`, and `advState : Aux κ`). -/
@[expose] noncomputable def vandermondeExtractDealingViewRealGame
    {F Aux : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ)))
    (adv : ∀ κ, HonestDealingView (F κ) (I κ) →
      ProbComp (((i : I κ) → DealtDoubleShare (params κ)
        ((Fintype.card_fin (m κ)).symm ▸ h2t κ)) × Aux κ))
    (D : ∀ κ, (Fin (m κ - (params κ).threshold) → F κ) ×
      RushingDealingView (params κ) (h2t κ) (I κ) (Aux κ) → ProbComp Bool)
    (κ : ℕ) : Game :=
  (dealWithRushingCorrupt (params κ) (h2t κ) (I κ) (adv κ)).eval.bind fun res =>
    let sh := vandermondeExtract (params κ) res.1
    (D κ (fun l => Shamir.Polynomial.reconstruct (params κ).point (degTShares (sh l)),
      res.2)).eval

/-- Ideal joint `(uniform extracted secrets, simulated full rushing coalition view)` experiment
for `dealWithRushingCorrupt` using `dealWithRushingCorruptView`. -/
@[expose] noncomputable def vandermondeExtractDealingViewIdealGame
    {F Aux : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ)))
    (adv : ∀ κ, HonestDealingView (F κ) (I κ) →
      ProbComp (((i : I κ) → DealtDoubleShare (params κ)
        ((Fintype.card_fin (m κ)).symm ▸ h2t κ)) × Aux κ))
    (D : ∀ κ, (Fin (m κ - (params κ).threshold) → F κ) ×
      RushingDealingView (params κ) (h2t κ) (I κ) (Aux κ) → ProbComp Bool)
    (κ : ℕ) : Game :=
  (ProbComp.eval do
    let secrets ← ProbComp.uniform (Fin (m κ - (params κ).threshold) → F κ)
    let view ← dealWithRushingCorruptView (params κ) (h2t κ) (I κ) (adv κ)
    return (secrets, view)).bind fun p => (D κ p).eval

/-- **Concrete `0`-error joint privacy of rushing Vandermonde extraction with full coalition
view:** when `I.card ≤ threshold`, the `m - threshold` extracted secrets and the full rushing
coalition view `RushingDealingView` (`honView`, complete corrupt dealings `corr`, and `advState`)
are `0`-indistinguishable from independent uniform secrets paired with `dealWithRushingCorruptView`
over arbitrary `{Resource, Within}`. -/
theorem vandermondeExtractDealingView_indistinguishableWithin {Resource : Type*}
    {F Aux : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (adv : ∀ κ, HonestDealingView (F κ) (I κ) →
      ProbComp (((i : I κ) → DealtDoubleShare (params κ)
        ((Fintype.card_fin (m κ)).symm ▸ h2t κ)) × Aux κ))
    (Within : ℕ → Resource →
      (∀ κ, (Fin (m κ - (params κ).threshold) → F κ) ×
        RushingDealingView (params κ) (h2t κ) (I κ) (Aux κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (vandermondeExtractDealingViewRealGame params h2t I adv)
      (vandermondeExtractDealingViewIdealGame params h2t I adv)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  rw [vandermondeExtractDealingViewRealGame, vandermondeExtractDealingViewIdealGame]
  have hmap :
      ((dealWithRushingCorrupt (params κ) (h2t κ) (I κ) (adv κ)).eval.bind fun res =>
        let sh := vandermondeExtract (params κ) res.1
        (D κ (fun l => Shamir.Polynomial.reconstruct (params κ).point (degTShares (sh l)),
          res.2)).eval) =
      ((dealWithRushingCorrupt (params κ) (h2t κ) (I κ) (adv κ)).eval.map fun res =>
        (fun l => Shamir.Polynomial.reconstruct (params κ).point
            (degTShares (vandermondeExtract (params κ) res.1 l)),
          res.2)).bind fun p => (D κ p).eval := by
    simp only [rhl_inline]
  rw [hmap, eval_map_secrets_and_dealingView_dealWithRushingCorrupt
    (params κ) (h2t κ) (I κ) (hI κ) (adv κ)]
  simp only [bind_pure_comp, ProbComp.eval_uniform, rhl_inline]
  exact (Game.advantage_self _).le

/-- End-to-end guessing game for extracted slot `l₀ κ` of `vandermondeExtract` under
`dealWithRushingCorrupt`: adversary `D κ` observes the full rushing coalition view
`RushingDealingView` (all raw honest-to-corrupt shares `honView`, complete corrupt dealings `corr`
with secrets, polynomials, and outgoing shares, and adversary state/coins `advState : Aux κ`) and
tries to guess the reconstructed degree-`t` secret of `sh (l₀ κ)`. -/
@[expose] noncomputable def vandermondeExtractCoordGuessGame
    {F Aux : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ)))
    (adv : ∀ κ, HonestDealingView (F κ) (I κ) →
      ProbComp (((i : I κ) → DealtDoubleShare (params κ)
        ((Fintype.card_fin (m κ)).symm ▸ h2t κ)) × Aux κ))
    (l₀ : ∀ κ, Fin (m κ - (params κ).threshold))
    (D : ∀ κ, RushingDealingView (params κ) (h2t κ) (I κ) (Aux κ) → ProbComp (F κ))
    (κ : ℕ) : Game :=
  (dealWithRushingCorrupt (params κ) (h2t κ) (I κ) (adv κ)).eval.bind fun res =>
    let sh := vandermondeExtract (params κ) res.1
    (D κ res.2).eval.map fun guess =>
      decide (guess = Shamir.Polynomial.reconstruct (params κ).point
        (degTShares (sh (l₀ κ))))

/-- End-to-end exact guessing probability `(Fintype.card (F κ) : ℝ≥0)⁻¹` for slot `l₀ κ` of
`vandermondeExtract` under `dealWithRushingCorrupt` given the full coalition view
`RushingDealingView` when `(I κ).card ≤ (params κ).threshold`. -/
theorem succProbability_vandermondeExtractCoordGuessGame_eq_inv
    {F Aux : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ)))
    (adv : ∀ κ, HonestDealingView (F κ) (I κ) →
      ProbComp (((i : I κ) → DealtDoubleShare (params κ)
        ((Fintype.card_fin (m κ)).symm ▸ h2t κ)) × Aux κ))
    (l₀ : ∀ κ, Fin (m κ - (params κ).threshold))
    (D : ∀ κ, RushingDealingView (params κ) (h2t κ) (I κ) (Aux κ) → ProbComp (F κ))
    (κ : ℕ) (hI : (I κ).card ≤ (params κ).threshold) :
    Game.succProbability (vandermondeExtractCoordGuessGame params h2t I adv l₀ D κ) =
      (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
  refine (congrArg Game.succProbability ?_).trans
    (Game.succProbability_bind_uniformOfFintype_decide_eq
      (dealWithRushingCorruptView (params κ) (h2t κ) (I κ) (adv κ)).eval
      fun v => (D κ v).eval)
  have hmap :
      vandermondeExtractCoordGuessGame params h2t I adv l₀ D κ =
      ((dealWithRushingCorrupt (params κ) (h2t κ) (I κ) (adv κ)).eval.map fun res =>
        (fun l => Shamir.Polynomial.reconstruct (params κ).point
            (degTShares (vandermondeExtract (params κ) res.1 l)),
          res.2)).bind fun p =>
        (D κ p.2).eval.map fun guess => decide (guess = p.1 (l₀ κ)) := by
    simp only [vandermondeExtractCoordGuessGame, rhl_inline]
  rw [hmap, eval_map_secrets_and_dealingView_dealWithRushingCorrupt
    (params κ) (h2t κ) (I κ) hI (adv κ)]
  have hproj :
      (((PMF.uniformOfFintype (Fin (m κ - (params κ).threshold) → F κ)).bind fun secrets =>
        (dealWithRushingCorruptView (params κ) (h2t κ) (I κ) (adv κ)).eval.map (secrets, ·)).bind
          fun p => (D κ p.2).eval.map fun guess => decide (guess = p.1 (l₀ κ))) =
      ((PMF.uniformOfFintype (Fin (m κ - (params κ).threshold) → F κ)).map
        fun secrets => secrets (l₀ κ)).bind fun s =>
          (dealWithRushingCorruptView (params κ) (h2t κ) (I κ) (adv κ)).eval.bind fun v =>
            (D κ v).eval.map fun guess => decide (guess = s) := by
    simp only [rhl_inline]
  rw [hproj,
    PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (m κ - (params κ).threshold) => F κ)
      (l₀ κ), PMF.bind_comm]

/-- **Concrete `|F κ|⁻¹` guessing security after rushing Vandermonde extraction:** for
`I.card ≤ threshold`, no `Within`-admissible adversary given the full rushing coalition view
`RushingDealingView` guesses any extracted double-share secret with probability exceeding
`(Fintype.card (F κ) : ℝ≥0)⁻¹`. -/
theorem vandermondeExtractCoordGuess_succWithin {Resource : Type*}
    {F Aux : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (adv : ∀ κ, HonestDealingView (F κ) (I κ) →
      ProbComp (((i : I κ) → DealtDoubleShare (params κ)
        ((Fintype.card_fin (m κ)).symm ▸ h2t κ)) × Aux κ))
    (l₀ : ∀ κ, Fin (m κ - (params κ).threshold))
    (Within : ℕ → Resource →
      (∀ κ, RushingDealingView (params κ) (h2t κ) (I κ) (Aux κ) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin (vandermondeExtractCoordGuessGame params h2t I adv l₀) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) := fun κ _ D _ =>
  (succProbability_vandermondeExtractCoordGuessGame_eq_inv
    params h2t I adv l₀ D κ (hI κ)).le

/-! ### 3. Passive (semi-honest) static DN07 Online Multiplication (`dn07MulProtocol`) security -/

/-- **Concrete `0`-error passive (semi-honest) static privacy of `dn07MulProtocol` on degree-`t`
shares:** whenever `2 * (params κ).threshold < m κ` and inputs are degree-`t` Shamir sharings of
`(a κ, b κ)`, the ideal joint execution with `dn07MulSim` and the passive real joint execution in
`doubleShareWorld` are `0`-indistinguishable for every static coalition `I κ` (no threshold bound
on `I κ` needed) over arbitrary `{Resource, Within}`. Holds only under passive (semi-honest) static
corruption. -/
theorem dn07Mul_of_shares_semiHonestStatic_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (r₁ r₂ : ∀ κ, Shamir.Randomness (params κ)) (a b : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (dn07MulFunctionality (params κ)) (I κ)
          (dn07MulSim (params κ) (h2t κ) (I κ)) (fun j =>
            (Shamir.share (params κ) (r₁ κ) (a κ) j,
              Shamir.share (params κ) (r₂ κ) (b κ) j)) >>= D κ))
      (fun D κ =>
        ((dn07MulProtocol (params κ)).realJoint (doubleShareWorld (params κ) (h2t κ)) (I κ)
          fun j => (Shamir.share (params κ) (r₁ κ) (a κ) j,
            Shamir.share (params κ) (r₂ κ) (b κ) j)).bind
          fun res => (D κ res).eval)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  simp only [ProbComp.eval_bind, idealJoint_eq_realJoint_dn07MulProtocol_of_shares]
  exact (Game.advantage_self _).le

/-- **Concrete `0`-error passive (semi-honest) static privacy of `dn07MulProtocol` at
`2 * threshold + 1 = m`:** for arbitrary inputs `xy` and passive static coalitions `I κ`, the
ideal and passive real joint distributions are `0`-indistinguishable over arbitrary
`{Resource, Within}`. -/
theorem dn07Mul_semiHonestStatic_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t1 : ∀ κ, 2 * (params κ).threshold + 1 = m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (xy : ∀ κ, Fin (m κ) → F κ × F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (dn07MulFunctionality (params κ)) (I κ)
          (dn07MulSim (params κ) (Nat.lt_of_succ_le (h2t1 κ).le) (I κ)) (xy κ) >>= D κ))
      (fun D κ =>
        ((dn07MulProtocol (params κ)).realJoint
          (doubleShareWorld (params κ) (Nat.lt_of_succ_le (h2t1 κ).le)) (I κ)
          (xy κ)).bind fun res => (D κ res).eval)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  simp only [ProbComp.eval_bind,
    perfectSemiHonestPrivate_dn07Mul (params κ) (Nat.lt_of_succ_le (h2t1 κ).le) (h2t1 κ)
      (I κ) (xy κ)]
  exact (Game.advantage_self _).le

/-- Ideal output-share distribution for multiplying `a` and `b`: uniformly shared `prod` under
degree-`t` Shamir randomness. -/
@[expose] noncomputable def dn07MulOutputDist {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (prod : F) : PMF (Fin m → F) :=
  (PMF.uniformOfFintype (Shamir.Randomness params)).map fun rOut => Shamir.share params rOut prod

/-- Passive (semi-honest) static real joint execution (`Protocol.realJoint`) of `dn07MulProtocol`
on freshly sampled degree-`t` Shamir sharings of secret inputs `(a κ, b κ)`. -/
@[expose] noncomputable def dn07MulSharedInputRealGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (a b : ∀ κ, F κ)
    (D : ∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
      (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  ((PMF.uniformOfFintype (Shamir.Randomness (params κ))).bind fun r₁ =>
    (PMF.uniformOfFintype (Shamir.Randomness (params κ))).bind fun r₂ =>
      (dn07MulProtocol (params κ)).realJoint (doubleShareWorld (params κ) (h2t κ)) (I κ) fun j =>
        (Shamir.share (params κ) r₁ (a κ) j, Shamir.share (params κ) r₂ (b κ) j)).bind
    fun res => (D κ res).eval

/-- Secret-level passive (semi-honest) static simulation game against a coalition simulator `S κ`
receiving only the corrupted coalition's ideal output shares `(I κ).restrict out` for
`out ← dn07MulOutputDist (params κ) (a κ * b κ)`. -/
@[expose] noncomputable def dn07MulSharedInputOutputSimGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ))) (I : ∀ κ, Finset (Fin (m κ)))
    (S : ∀ κ, (I κ → F κ) → ProbComp ((i : I κ) → PartyView (fun _ => F κ × F κ)
      (fun _ => Unit) (dn07MulSchedule (F κ) (m κ)) i))
    (a b : ∀ κ, F κ)
    (D : ∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
      (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  ((dn07MulOutputDist (params κ) (a κ * b κ)).bind fun out =>
    (ProbComp.eval (S κ ((I κ).restrict out))).map (·, out)).bind fun res => (D κ res).eval

private theorem realJoint_dn07Mul_sharedInput_eq_ideal {F : Type} [Field F] [Fintype F]
    {m : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold) (a b : F) :
    ((PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r₁ =>
      (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r₂ =>
        (dn07MulProtocol params).realJoint (doubleShareWorld params h2t) I fun j =>
          (Shamir.share params r₁ a j, Shamir.share params r₂ b j)) =
      (dn07MulOutputDist params (a * b)).bind fun out =>
        (PMF.uniformOfFintype (I → F)).bind fun xI =>
          (PMF.uniformOfFintype (I → F)).bind fun yI =>
            (ProbComp.eval (dn07MulSim params h2t I (fun i => (xI i, yI i))
              (I.restrict out))).map (·, out) := by
  simp_rw [← idealJoint_eq_realJoint_dn07MulProtocol_of_shares params h2t I _ _ a b,
    eval_idealJoint, dn07MulFunctionality,
    Shamir.reconstruct_mul_share_eq_mul params (by simpa [Fintype.card_fin] using h2t) _ _ a b]
  simp only [dn07MulOutputDist, bind_pure_comp, rhl_inline, ProbComp.eval_uniform]
  nth_rw 1 [← Shamir.uniformOfFintype_map_restrict_share params I hI a]
  rw [← Shamir.uniformOfFintype_map_restrict_share params I hI b]
  have hres (r₁ r₂ : Shamir.Randomness params) :
      I.restrict (fun j => (Shamir.share params r₁ a j, Shamir.share params r₂ b j)) =
        fun i => (Shamir.share params r₁ a i.val, Shamir.share params r₂ b i.val) := rfl
  simp_rw [hres]
  simp only [rhl_inline]
  rhl_swap left x to_front

/-- Canonical secret-level passive (semi-honest) static coalition simulator when
`(I κ).card ≤ (params κ).threshold`: given only the coalition's ideal output shares
`outI : I → F`, samples uniform coalition input shares `(xI, yI)` and delegates to `dn07MulSim`. -/
@[expose] noncomputable def dn07MulSharedInputSim {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (outI : I → F) :
    ProbComp ((i : I) → PartyView (fun _ => F × F) (fun _ => Unit)
      (dn07MulSchedule F m) i) := do
  let xI ← ProbComp.uniform (I → F)
  let yI ← ProbComp.uniform (I → F)
  dn07MulSim params h2t I (fun i => (xI i, yI i)) outI

/-- **Concrete `0`-error passive (semi-honest) static simulation below threshold for secret-shared
DN07 multiplication:** when `2 * threshold < m` and `I.card ≤ threshold`, `dn07MulSharedInputSim`
achieves `0`-error indistinguishability against passive static corruptions over arbitrary
`{Resource, Within}`. -/
theorem dn07MulSharedInput_sim_semiHonestStatic_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (a b : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame params h2t I a b)
      (dn07MulSharedInputOutputSimGame params I
        (fun κ => dn07MulSharedInputSim (params κ) (h2t κ) (I κ)) a b)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  simp only [dn07MulSharedInputRealGame, dn07MulSharedInputOutputSimGame,
    realJoint_dn07Mul_sharedInput_eq_ideal (params κ) (h2t κ) (I κ) (hI κ) (a κ) (b κ),
    dn07MulSharedInputSim, ProbComp.eval_uniform, rhl_inline]
  exact (Game.advantage_self _).le

/-- **Concrete `0`-error passive (semi-honest) static shared-input indistinguishability below
threshold:** for a static passive coalition `I` with `I.card ≤ threshold`, `2 * threshold < m`,
and any input pairs `(a₀, b₀)` and `(a₁, b₁)` with `a₀ κ * b₀ κ = a₁ κ * b₁ κ`, the passive real
shared-input executions have `0` distinguishing advantage. -/
theorem dn07MulSharedInput_semiHonestStatic_indistinguishableWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ))) (hI : ∀ κ, (I κ).card ≤ (params κ).threshold)
    (a₀ b₀ a₁ b₁ : ∀ κ, F κ) (hprod : ∀ κ, a₀ κ * b₀ κ = a₁ κ * b₁ κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
        (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (dn07MulSharedInputRealGame params h2t I a₀ b₀)
      (dn07MulSharedInputRealGame params h2t I a₁ b₁)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  simp only [dn07MulSharedInputRealGame,
    realJoint_dn07Mul_sharedInput_eq_ideal (params κ) (h2t κ) (I κ) (hI κ), hprod κ]
  exact (Game.advantage_self _).le

/-- Passive (semi-honest) reconstruction-failure game for `dn07MulProtocol` on degree-`t` input
shares `(a, b)`: succeeds (`true`) iff the reconstructed output does not equal `a * b`. -/
@[expose] noncomputable def dn07MulReconFailureGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (r₁ r₂ : ∀ κ, Shamir.Randomness (params κ)) (a b : ∀ κ, F κ) (κ : ℕ) : Game :=
  ((dn07MulProtocol (params κ)).evalWith (doubleShareWorld (params κ) (h2t κ)) fun j =>
    (Shamir.share (params κ) (r₁ κ) (a κ) j, Shamir.share (params κ) (r₂ κ) (b κ) j)).map
    fun res => decide (Shamir.Polynomial.reconstruct (params κ).point res.2 ≠ a κ * b κ)

/-- **Concrete `0`-error passive (semi-honest) reconstruction correctness (`Game.SuccWithin` bound
`0` on failure):** when `2 * (params κ).threshold < m κ` and all parties execute `dn07MulProtocol`
honestly, `dn07MulReconFailureGame` succeeds with probability `0` over arbitrary
`{Resource, Within}`. -/
theorem dn07MulReconFailure_semiHonest_succWithin {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (r₁ r₂ : ∀ κ, Shamir.Randomness (params κ)) (a b : ∀ κ, F κ)
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (fun _ κ => dn07MulReconFailureGame params h2t r₁ r₂ a b κ) Within
      (fun _ _ => 0) := by
  intro κ _ _ _
  refine (Game.succProbability_eq_zero_of_support fun out hout => ?_).le
  supp_cases hout [dn07MulReconFailureGame] with ⟨res, hmem, rfl⟩
  simp [reconstruct_output_dn07MulProtocol (params κ) (h2t κ) (r₁ κ) (r₂ κ) (a κ) (b κ) hmem]

/-! ### 4. Sharp concrete threshold-violation separations (`t + 1 ≤ I.card` and `2 * t ≥ m`) -/

/-- Reconstructing guesser for `sampleDoubleShare` that interpolates `(v i).degT` across an
authorized coalition `I`. -/
@[expose] noncomputable def doubleShareReconstructGuesser
    {F Party : Type} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) :
    (I → DoubleShare F) → ProbComp F :=
  fun v => pure (Shamir.reconstruct params I fun i => (v i).degT)

/-- **Exact probability-`1` recovery above threshold for `sampleDoubleShare`:** whenever
`Shamir.authorized (params κ) (I κ)` (`threshold + 1 ≤ card`), `doubleShareReconstructGuesser` wins
`doubleShareGuessGame` with probability `1`. -/
theorem succProbability_doubleShareGuessGame_reconstruct_eq_one
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (κ : ℕ) (hI : Shamir.authorized (params κ) (I κ)) :
    Game.succProbability
      (doubleShareGuessGame params h2t I
        (fun κ' => doubleShareReconstructGuesser (params κ') (I κ')) κ) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [doubleShareGuessGame, sampleDoubleShare, doubleShareReconstructGuesser] with
    ⟨_, ⟨dd, rfl⟩, rfl⟩
  simp [Finset.restrict, Shamir.reconstruct_share_eq_secret (params κ) dd.randT dd.secret hI]

/-- Joint-distribution test checking whether `(v i).degT` reconstructs `secret`. -/
@[expose] noncomputable def doubleShareJointReconstructTest
    {F Party : Type} [Field F] [Fintype Party] [DecidableEq F]
    (params : Shamir.Params F Party) (I : Finset Party) :
    F × (I → DoubleShare F) → ProbComp Bool :=
  fun (secret, v) => pure (decide (Shamir.reconstruct params I (fun i => (v i).degT) = secret))

/-- **Exact advantage `1 - |F|⁻¹` separation against any view simulator above threshold:** when
`Shamir.authorized (params κ) (I κ)`, `doubleShareJointReconstructTest` distinguishes real
`(secret, view)` from `(uniform, S κ)` for any independent simulator `S` with advantage
`1 - |F κ|⁻¹`. -/
theorem advantage_doubleShareJoint_reconstruct_of_authorized
    {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (F κ)]
    (params : ∀ κ, Shamir.Params (F κ) (Party κ))
    (h2t : ∀ κ, 2 * (params κ).threshold < Fintype.card (Party κ))
    (I : ∀ κ, Finset (Party κ)) (S : ∀ κ, ProbComp (I κ → DoubleShare (F κ)))
    (κ : ℕ) (hI : Shamir.authorized (params κ) (I κ)) :
    Game.advantage
      (doubleShareRealJointGame params h2t I
        (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ)
      (doubleShareIdealJointGame I S
        (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ) =
      1 - (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
  have hreal : Game.succProbability (doubleShareRealJointGame params h2t I
      (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ) = 1 :=
    (congrArg Game.succProbability (by
      simp only [doubleShareRealJointGame, doubleShareJointReconstructTest, doubleShareGuessGame,
        doubleShareReconstructGuesser, rhl_inline, Finset.restrict]
      congr 1)).trans
      (succProbability_doubleShareGuessGame_reconstruct_eq_one params h2t I κ hI)
  have hideal : Game.succProbability (doubleShareIdealJointGame I S
      (fun κ' => doubleShareJointReconstructTest (params κ') (I κ')) κ) =
      (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
    refine (congrArg Game.succProbability ?_).trans
      (Game.succProbability_bind_uniformOfFintype_decide_eq (S κ).eval
        fun v => PMF.pure (Shamir.reconstruct (params κ) (I κ) fun i => (v i).degT))
    simp only [doubleShareIdealJointGame, doubleShareJointReconstructTest, rhl_inline,
      ProbComp.eval_uniform]
    rhl_swap left view to_front
  have hle : (Fintype.card (F κ) : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
  simp [Game.advantage, hreal, hideal, NNReal.nnDist_eq, tsub_eq_zero_of_le hle]

/-- Reconstructing guesser for `vandermondeExtractCoordGuessGame`: projects the full coalition
view `view : RushingDealingView params h2t I Aux` via `view.dealingTranscript`, linearly combines
the `m`-dealer shares using row `l₀` of `vandermondeExtractMatrix`, and interpolates the resulting
degree-`t` shares across an authorized coalition `I`. -/
@[expose] noncomputable def vandermondeExtractReconstructGuesser
    {F Aux : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (l₀ : Fin (m - params.threshold)) :
    RushingDealingView params h2t I Aux → ProbComp F :=
  fun view => pure (Shamir.reconstruct params I fun i =>
    (∑ j : Fin m, vandermondeExtractMatrix params l₀ j • view.dealingTranscript j i).degT)

/-- **Exact probability-`1` recovery above threshold for `vandermondeExtractCoordGuessGame`:**
whenever `Shamir.authorized (params κ) (I κ)` (`threshold + 1 ≤ card`),
`vandermondeExtractReconstructGuesser` recovers slot `l₀ κ`'s extracted secret from the coalition's
full rushing view `RushingDealingView` with probability `1` against any rushing adversary `adv`. -/
theorem succProbability_vandermondeExtractCoordGuessGame_reconstruct_eq_one
    {F Aux : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ)))
    (adv : ∀ κ, HonestDealingView (F κ) (I κ) →
      ProbComp (((i : I κ) → DealtDoubleShare (params κ)
        ((Fintype.card_fin (m κ)).symm ▸ h2t κ)) × Aux κ))
    (l₀ : ∀ κ, Fin (m κ - (params κ).threshold)) (κ : ℕ)
    (hI : Shamir.authorized (params κ) (I κ)) :
    Game.succProbability
      (vandermondeExtractCoordGuessGame params h2t I adv l₀
        (fun κ' => vandermondeExtractReconstructGuesser
          (params κ') (h2t κ') (I κ') (l₀ κ')) κ) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [vandermondeExtractCoordGuessGame, dealWithRushingCorrupt,
    vandermondeExtractReconstructGuesser] with ⟨_, ⟨hon, ca, _, rfl⟩, rfl⟩
  let d : Fin (m κ) → DealtDoubleShare (params κ) ((Fintype.card_fin (m κ)).symm ▸ h2t κ) :=
    fun j => if hj : j ∈ I κ then ca.1 ⟨j, hj⟩ else hon ⟨j, Finset.mem_compl.mpr hj⟩
  have hdealt (j : Fin (m κ)) :
      (if hj : j ∈ I κ then (ca.1 ⟨j, hj⟩).deal
        else (hon ⟨j, Finset.mem_compl.mpr hj⟩).deal) = (d j).deal := by
    dsimp only [d]
    split_ifs <;> rfl
  have htr (j : Fin (m κ)) :
      (⟨fun k => (I κ).restrict (hon k).deal, ca.1, ca.2⟩ :
        RushingDealingView (params κ) (h2t κ) (I κ) (Aux κ)).dealingTranscript j =
      (I κ).restrict (d j).deal := by
    by_cases hj : j ∈ I κ <;> simp [d, hj]
  set comb : DealtDoubleShare (params κ) ((Fintype.card_fin (m κ)).symm ▸ h2t κ) :=
    ∑ j : Fin (m κ), vandermondeExtractMatrix (params κ) (l₀ κ) j • d j
  have hex : vandermondeExtract (params κ) (fun j => (d j).deal) (l₀ κ) = comb.deal :=
    vandermondeExtract_deal (params κ) (h2t κ) d (l₀ κ)
  have hsh : (fun i : I κ =>
      (∑ j : Fin (m κ), vandermondeExtractMatrix (params κ) (l₀ κ) j •
        (I κ).restrict (d j).deal i).degT) =
      fun i : I κ => Shamir.share (params κ) comb.randT comb.secret i.val := funext fun i => by
    have hpt := congrFun hex i.val
    simpa [vandermondeExtract, Finset.restrict, DealtDoubleShare.deal_degT] using
      congrArg DoubleShare.degT hpt
  simp only [hdealt, hex, DealtDoubleShare.reconstruct_degT_deal, htr, hsh,
    Shamir.reconstruct_share_eq_secret (params κ) comb.randT comb.secret hI, decide_true]

/-- Joint-distribution test for `vandermondeExtractDealingViewRealGame`: projects the full
coalition view via `view.dealingTranscript`, linearly combines row `l₀` of
`vandermondeExtractMatrix`, interpolates the degree-`t` shares across `I`, and compares against
`secrets l₀`. -/
@[expose] noncomputable def vandermondeExtractDealingViewReconstructTest
    {F Aux : Type} [Field F] [DecidableEq F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (l₀ : Fin (m - params.threshold)) :
    (Fin (m - params.threshold) → F) × RushingDealingView params h2t I Aux → ProbComp Bool :=
  fun (secrets, view) =>
    pure (decide (Shamir.reconstruct params I (fun i =>
      (∑ j : Fin m, vandermondeExtractMatrix params l₀ j • view.dealingTranscript j i).degT) =
      secrets l₀))

/-- **Exact advantage `1 - |F|⁻¹` separation above threshold for
`vandermondeExtractDealingViewRealGame`:** whenever `Shamir.authorized (params κ) (I κ)`
(`threshold + 1 ≤ card`), `vandermondeExtractDealingViewReconstructTest` separates
`vandermondeExtractDealingViewRealGame` from `vandermondeExtractDealingViewIdealGame` with exact
advantage `1 - |F κ|⁻¹` against any rushing adversary `adv`. -/
theorem advantage_vandermondeExtractDealingView_reconstruct_of_authorized
    {F Aux : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (I : ∀ κ, Finset (Fin (m κ)))
    (adv : ∀ κ, HonestDealingView (F κ) (I κ) →
      ProbComp (((i : I κ) → DealtDoubleShare (params κ)
        ((Fintype.card_fin (m κ)).symm ▸ h2t κ)) × Aux κ))
    (l₀ : ∀ κ, Fin (m κ - (params κ).threshold)) (κ : ℕ)
    (hI : Shamir.authorized (params κ) (I κ)) :
    Game.advantage
      (vandermondeExtractDealingViewRealGame params h2t I adv
        (fun κ' => vandermondeExtractDealingViewReconstructTest
          (params κ') (h2t κ') (I κ') (l₀ κ')) κ)
      (vandermondeExtractDealingViewIdealGame params h2t I adv
        (fun κ' => vandermondeExtractDealingViewReconstructTest
          (params κ') (h2t κ') (I κ') (l₀ κ')) κ) =
      1 - (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
  have hreal : Game.succProbability (vandermondeExtractDealingViewRealGame params h2t I adv
      (fun κ' => vandermondeExtractDealingViewReconstructTest
        (params κ') (h2t κ') (I κ') (l₀ κ')) κ) = 1 :=
    (congrArg Game.succProbability (by
      simp only [vandermondeExtractDealingViewRealGame,
        vandermondeExtractDealingViewReconstructTest, vandermondeExtractCoordGuessGame,
        vandermondeExtractReconstructGuesser, rhl_inline])).trans
      (succProbability_vandermondeExtractCoordGuessGame_reconstruct_eq_one
        params h2t I adv l₀ κ hI)
  have hideal : Game.succProbability (vandermondeExtractDealingViewIdealGame params h2t I adv
      (fun κ' => vandermondeExtractDealingViewReconstructTest
        (params κ') (h2t κ') (I κ') (l₀ κ')) κ) =
      (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
    refine (congrArg Game.succProbability ?_).trans
      (Game.succProbability_bind_uniformOfFintype_decide_eq
        (dealWithRushingCorruptView (params κ) (h2t κ) (I κ) (adv κ)).eval
        fun v => PMF.pure (Shamir.reconstruct (params κ) (I κ) fun i =>
          (∑ j : Fin (m κ),
            vandermondeExtractMatrix (params κ) (l₀ κ) j • v.dealingTranscript j i).degT))
    have hproj :
        vandermondeExtractDealingViewIdealGame params h2t I adv
          (fun κ' => vandermondeExtractDealingViewReconstructTest
            (params κ') (h2t κ') (I κ') (l₀ κ')) κ =
        ((PMF.uniformOfFintype (Fin (m κ - (params κ).threshold) → F κ)).map
          fun secrets => secrets (l₀ κ)).bind fun s =>
            (dealWithRushingCorruptView (params κ) (h2t κ) (I κ) (adv κ)).eval.bind fun v =>
              PMF.pure (decide (Shamir.reconstruct (params κ) (I κ) (fun i =>
                (∑ j : Fin (m κ),
                  vandermondeExtractMatrix (params κ) (l₀ κ) j •
                    v.dealingTranscript j i).degT) = s)) := by
      simp only [vandermondeExtractDealingViewIdealGame,
        vandermondeExtractDealingViewReconstructTest, bind_pure_comp, ProbComp.eval_uniform,
        rhl_inline]
    rw [hproj,
      PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (m κ - (params κ).threshold) => F κ)
        (l₀ κ), PMF.bind_comm]
    simp only [rhl_inline]
  have hle : (Fintype.card (F κ) : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
  simp [Game.advantage, hreal, hideal, NNReal.nnDist_eq, tsub_eq_zero_of_le hle]

/-- Distinguisher for `dn07MulSharedInputRealGame` reconstructing the second shared input from
`I`'s views and comparing against `target`. -/
@[expose] noncomputable def dn07MulInput2ReconstructTest
    {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (I : Finset (Fin m)) (target : F) :
    ((i : I) → PartyView (fun _ => F × F) (fun _ => Unit) (dn07MulSchedule F m) i) ×
      (Fin m → F) → ProbComp Bool :=
  fun res => pure (decide (Shamir.reconstruct params I (fun i => (res.1 i).input.2) = target))

/-- **Exact advantage-`1` input recovery above threshold for `dn07MulSharedInputRealGame`:** when
`Shamir.authorized (params κ) (I κ)` (`threshold + 1 ≤ card`) and `b₀ κ ≠ b₁ κ`,
`dn07MulInput2ReconstructTest` separates real shared-input executions with advantage `1`. -/
theorem advantage_dn07MulSharedInputReal_eq_one
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (a₀ b₀ a₁ b₁ : ∀ κ, F κ) (κ : ℕ) (hI : Shamir.authorized (params κ) (I κ))
    (hne : b₀ κ ≠ b₁ κ) :
    Game.advantage
      (dn07MulSharedInputRealGame params h2t I a₀ b₀
        (fun κ' => dn07MulInput2ReconstructTest (params κ') (I κ') (b₀ κ')) κ)
      (dn07MulSharedInputRealGame params h2t I a₁ b₁
        (fun κ' => dn07MulInput2ReconstructTest (params κ') (I κ') (b₀ κ')) κ) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [dn07MulSharedInputRealGame, Protocol.realJoint, Protocol.evalWith_eq,
      dn07MulInput2ReconstructTest]
    simp [Finset.restrict, Shamir.reconstruct_share_eq_secret (params κ) _ (b₀ κ) hI]
  · supp_cases hb [dn07MulSharedInputRealGame, Protocol.realJoint, Protocol.evalWith_eq,
      dn07MulInput2ReconstructTest]
    simp [Finset.restrict, Shamir.reconstruct_share_eq_secret (params κ) _ (b₁ κ) hI, hne.symm]

/-- Broken multiplication game that outputs fresh degree-`t` shares of `a κ * b κ` while leaking
the plaintext product `a κ * b κ` in each corrupted party's view. -/
@[expose] noncomputable def dn07MulPlaintextLeakGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (I : ∀ κ, Finset (Fin (m κ))) (a b : ∀ κ, F κ)
    (D : ∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
      (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  ((dn07MulOutputDist (params κ) (a κ * b κ)).map fun out =>
    (fun i : I κ =>
      oracleBroadcastView (spec := doubleShareSpec (F κ) (m κ)) () i.val (a κ * b κ, 0)
        ⟨out i.val, 0⟩ (fun _ => 0), out)).bind
    fun res => (D κ res).eval

/-- Distinguisher checking whether corrupted party `i₀`'s view `.input.1` field equals the
reconstructed output product `Shamir.Polynomial.reconstruct params.point res.2`. -/
@[expose] noncomputable def dn07MulPlaintextLeakTest
    {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (I : Finset (Fin m)) (i₀ : I) :
    ((i : I) → PartyView (fun _ => F × F) (fun _ => Unit) (dn07MulSchedule F m) i) ×
      (Fin m → F) → ProbComp Bool :=
  fun res =>
    pure (decide ((res.1 i₀).input.1 = Shamir.Polynomial.reconstruct params.point res.2))

/-- **Below-threshold plaintext-product leakage separation (`1 - |F|⁻¹` lower bound):** when
`(I κ).card ≤ (params κ).threshold`, no coalition simulator `S : ∀ κ, (I κ → F κ) → ProbComp (...)`
receiving only `(I κ).restrict out` can simulate plaintext `a * b` leakage across secret inputs
with advantage below `1 - (Fintype.card (F κ) : ℝ≥0)⁻¹`. -/
theorem exists_advantage_dn07MulPlaintextLeak_ge
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (I : ∀ κ, Finset (Fin (m κ))) (i₀ : ∀ κ, I κ)
    (S : ∀ κ, (I κ → F κ) → ProbComp ((i : I κ) → PartyView (fun _ => F κ × F κ)
      (fun _ => Unit) (dn07MulSchedule (F κ) (m κ)) i))
    (κ : ℕ) (hI : (I κ).card ≤ (params κ).threshold) :
    ∃ a : ∀ κ', F κ',
      1 - (Fintype.card (F κ) : ℝ≥0)⁻¹ ≤
        Game.advantage
          (dn07MulPlaintextLeakGame params I a (fun _ => 1)
            (fun κ' => dn07MulPlaintextLeakTest (params κ') (I κ') (i₀ κ')) κ)
          (dn07MulSharedInputOutputSimGame params I S a (fun _ => 1)
            (fun κ' => dn07MulPlaintextLeakTest (params κ') (I κ') (i₀ κ')) κ) := by
  let D : ∀ κ', ((i : I κ') → PartyView (fun _ => F κ' × F κ') (fun _ => Unit)
      (dn07MulSchedule (F κ') (m κ')) i) × (Fin (m κ') → F κ') → ProbComp Bool :=
    fun κ' => dn07MulPlaintextLeakTest (params κ') (I κ') (i₀ κ')
  let μ : PMF (F κ) := (PMF.uniformOfFintype (I κ → F κ)).bind fun outI =>
    (ProbComp.eval (S κ outI)).map fun v => (v (i₀ κ)).input.1
  have hreal (a : ∀ κ', F κ') :
      dn07MulPlaintextLeakGame params I a (fun _ => 1) D κ = PMF.pure true := by
    simp only [dn07MulPlaintextLeakGame, dn07MulOutputDist, D, dn07MulPlaintextLeakTest,
      oracleBroadcastView, Shamir.Polynomial.reconstruct_share_eq_secret (params κ), rhl_inline,
      PMF.bind_const, decide_true]
  have hsim (a : ∀ κ', F κ') :
      dn07MulSharedInputOutputSimGame params I S a (fun _ => 1) D κ =
        μ.map fun g => decide (g = a κ) := by
    simp only [dn07MulSharedInputOutputSimGame, dn07MulOutputDist, D, dn07MulPlaintextLeakTest,
      μ, mul_one, rhl_inline, Shamir.Polynomial.reconstruct_share_eq_secret (params κ)]
    rw [← Shamir.uniformOfFintype_map_restrict_share (params κ) (I κ) hI (a κ)]
    simp only [rhl_inline]
    rfl
  obtain ⟨a₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun x : F κ => (μ x).toNNReal)
    Finset.univ_nonempty
  let aFam : ∀ κ', F κ' := fun κ' => if h : κ' = κ then h ▸ a₀ else 0
  have haFam : aFam κ = a₀ := by simp [aFam]
  refine ⟨aFam, ?_⟩
  have hsum : (∑ x : F κ, (μ x).toNNReal) = 1 := by
    have htsum : (∑ x : F κ, μ x) = 1 := by simpa [tsum_fintype] using μ.tsum_coe
    simpa [← ENNReal.toNNReal_sum (fun _ _ => PMF.apply_ne_top _ _)] using
      congrArg ENNReal.toNNReal htsum
  have hle : (μ a₀).toNNReal ≤ (Fintype.card (F κ) : ℝ≥0)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    calc (μ a₀).toNNReal * (Fintype.card (F κ) : ℝ≥0)
        = ∑ _ : F κ, (μ a₀).toNNReal := by simp [mul_comm]
      _ ≤ ∑ x : F κ, (μ x).toNNReal := Finset.sum_le_sum fun x hx => hmin x hx
      _ = 1 := hsum
  have hsucc : Game.succProbability
      (dn07MulSharedInputOutputSimGame params I S aFam (fun _ => 1) D κ) =
      (μ a₀).toNNReal := by
    rw [hsim aFam, haFam, Game.succProbability]
    simp [PMF.map_apply, tsum_fintype]
  rw [hreal aFam, Game.advantage_pure_true_left, Game.failProbability_eq, hsucc]
  exact tsub_le_tsub_left hle 1

/-- Active broadcast-shift algebraic law for `dn07MulFinish`: if all honest parties follow
`dn07MulStep` on degree-`t` Shamir inputs `(a, b)` with a valid `DealtDoubleShare`, while party
`i₀` shifts its broadcast message by `δ`, all-party Lagrange reconstruction of the outputs yields
`a * b + Shamir.Polynomial.lagrangeWeightAtZero params.point i₀ * δ`. -/
theorem reconstruct_dn07MulFinish_activeShift {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (r₁ r₂ : Shamir.Randomness params) (a b : F)
    (d : DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t))
    (i₀ : Fin m) (δ : F) :
    let xy : Fin m → F × F := fun j => (Shamir.share params r₁ a j, Shamir.share params r₂ b j)
    let msgs : Fin m → F := fun j =>
      dn07MulStep (xy j) (d.deal j).deg2T + if j = i₀ then δ else 0
    let out : Fin m → F := fun i => dn07MulFinish params msgs (d.deal i).degT
    Shamir.Polynomial.reconstruct params.point out =
      a * b + Shamir.Polynomial.lagrangeWeightAtZero params.point i₀ * δ := by
  intro xy msgs out
  let dp := doubleParams params ((Fintype.card_fin m).symm ▸ h2t)
  have hhon : (fun j => dn07MulStep (xy j) (d.deal j).deg2T) =
      Shamir.share dp (Shamir.mulTailCoeffs a r₁ b r₂ - d.rand2T) (a * b - d.secret) := by
    funext j
    simp only [dn07MulStep, xy, DealtDoubleShare.deal_deg2T,
      (Shamir.eval_sharingPolynomial_mul params r₁ r₂ a b j).symm]
    exact (Shamir.share_sub dp _ d.rand2T (a * b) d.secret j).symm
  have hrecMsgs : Shamir.Polynomial.reconstruct params.point msgs =
      (a * b - d.secret) + Shamir.Polynomial.lagrangeWeightAtZero params.point i₀ * δ := by
    rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
    simp only [msgs, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm δ]
    rw [← Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero, hhon,
      Shamir.Polynomial.reconstruct_share_eq_secret dp]
  have hout : out = Shamir.share params d.randT
      (a * b + Shamir.Polynomial.lagrangeWeightAtZero params.point i₀ * δ) := by
    funext i
    simp only [out, dn07MulFinish, hrecMsgs, DealtDoubleShare.deal_degT]
    rw [add_comm, ← Shamir.share_add_const params d.randT d.secret]
    congr 1
    ring
  rw [hout]
  exact Shamir.Polynomial.reconstruct_share_eq_secret params d.randT _

/-- Active-deviation reconstruction-failure game for `dn07MulProtocol`: party `i₀ κ` shifts its
broadcast `dn07MulStep` message by `δ κ`, and the game succeeds (`true`) iff the reconstructed
output differs from `a κ * b κ`. -/
@[expose] noncomputable def dn07MulActiveShiftFailureGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (r₁ r₂ : ∀ κ, Shamir.Randomness (params κ)) (a b : ∀ κ, F κ)
    (i₀ : ∀ κ, Fin (m κ)) (δ : ∀ κ, F κ) (κ : ℕ) : Game :=
  (sampleDoubleShare (params κ) ((Fintype.card_fin (m κ)).symm ▸ h2t κ)).eval.map fun sh =>
    let xy : Fin (m κ) → F κ × F κ := fun j =>
      (Shamir.share (params κ) (r₁ κ) (a κ) j, Shamir.share (params κ) (r₂ κ) (b κ) j)
    let msgs : Fin (m κ) → F κ := fun j =>
      dn07MulStep (xy j) (sh j).deg2T + if j = i₀ κ then δ κ else 0
    let out : Fin (m κ) → F κ := fun i => dn07MulFinish (params κ) msgs (sh i).degT
    decide (Shamir.Polynomial.reconstruct (params κ).point out ≠ a κ * b κ)

/-- **Exact probability-`1` active-deviation output corruption for `dn07MulProtocol`:** even when
`2 * (params κ).threshold < m κ` and only a single party `i₀ κ` deviates by adding `δ κ ≠ 0` to
its broadcast `dn07MulStep` message, the reconstructed output disagrees with `a κ * b κ` with
probability `1`. -/
theorem succProbability_dn07MulActiveShiftFailureGame_eq_one
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ)
    (r₁ r₂ : ∀ κ, Shamir.Randomness (params κ)) (a b : ∀ κ, F κ)
    (i₀ : ∀ κ, Fin (m κ)) (δ : ∀ κ, F κ) (κ : ℕ) (hδ : δ κ ≠ 0) :
    Game.succProbability (dn07MulActiveShiftFailureGame params h2t r₁ r₂ a b i₀ δ κ) = 1 := by
  refine Game.succProbability_eq_one_of_support fun out hout => ?_
  supp_cases hout [dn07MulActiveShiftFailureGame, sampleDoubleShare] with ⟨_, ⟨dd, rfl⟩, rfl⟩
  rw [reconstruct_dn07MulFinish_activeShift (params κ) (h2t κ) (r₁ κ) (r₂ κ) (a κ) (b κ) dd
    (i₀ κ) (δ κ)]
  have hne : Shamir.Polynomial.lagrangeWeightAtZero (params κ).point (i₀ κ) * δ κ ≠ 0 :=
    mul_ne_zero (Shamir.Polynomial.lagrangeWeightAtZero_ne_zero (params κ).point_injective
      (params κ).point_nonzero (i₀ κ)) hδ
  simp [hne]

/-- Active-deviation joint execution of `dn07MulProtocol` on freshly sampled degree-`t` Shamir
sharings of `(a κ, b κ)` in which party `i₀ κ` shifts its broadcast `dn07MulStep` message by
`δ κ`. -/
@[expose] noncomputable def dn07MulActiveShiftJointGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (a b : ∀ κ, F κ) (i₀ : ∀ κ, Fin (m κ)) (δ : ∀ κ, F κ)
    (D : ∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Unit)
      (dn07MulSchedule (F κ) (m κ)) i) × (Fin (m κ) → F κ) → ProbComp Bool) (κ : ℕ) : Game :=
  ((PMF.uniformOfFintype (Shamir.Randomness (params κ))).bind fun r₁ =>
    (PMF.uniformOfFintype (Shamir.Randomness (params κ))).bind fun r₂ =>
      (sampleDoubleShare (params κ) ((Fintype.card_fin (m κ)).symm ▸ h2t κ)).eval.map fun sh =>
        let xy : Fin (m κ) → F κ × F κ := fun j =>
          (Shamir.share (params κ) r₁ (a κ) j, Shamir.share (params κ) r₂ (b κ) j)
        let msgs : Fin (m κ) → F κ := fun j =>
          dn07MulStep (xy j) (sh j).deg2T + if j = i₀ κ then δ κ else 0
        (fun i : I κ => oracleBroadcastView (spec := doubleShareSpec (F κ) (m κ)) ()
           i.val (xy i.val) (sh i.val) msgs,
         fun i => dn07MulFinish (params κ) msgs (sh i).degT)).bind
    fun res => (D κ res).eval

/-- Distinguisher checking whether the reconstructed output shares differ from `target`. -/
@[expose] noncomputable def dn07MulOutputCheckTest
    {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (I : Finset (Fin m)) (target : F) :
    ((i : I) → PartyView (fun _ => F × F) (fun _ => Unit) (dn07MulSchedule F m) i) ×
      (Fin m → F) → ProbComp Bool :=
  fun res => pure (decide (Shamir.Polynomial.reconstruct params.point res.2 ≠ target))

/-- **Exact advantage-`1` active-simulation break for `dn07MulProtocol`:** whenever
`2 * (params κ).threshold < m κ` and party `i₀ κ` shifts its broadcast message by `δ κ ≠ 0`,
`dn07MulOutputCheckTest` distinguishes `dn07MulActiveShiftJointGame` from
`dn07MulSharedInputOutputSimGame` against every ideal simulator `S` with advantage `1`. -/
theorem advantage_dn07MulActiveShift_eq_one
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ → ℕ} (params : ∀ κ, Shamir.Params (F κ) (Fin (m κ)))
    (h2t : ∀ κ, 2 * (params κ).threshold < m κ) (I : ∀ κ, Finset (Fin (m κ)))
    (S : ∀ κ, (I κ → F κ) → ProbComp ((i : I κ) → PartyView (fun _ => F κ × F κ)
      (fun _ => Unit) (dn07MulSchedule (F κ) (m κ)) i))
    (a b : ∀ κ, F κ) (i₀ : ∀ κ, Fin (m κ)) (δ : ∀ κ, F κ) (κ : ℕ) (hδ : δ κ ≠ 0) :
    Game.advantage
      (dn07MulActiveShiftJointGame params h2t I a b i₀ δ
        (fun κ' => dn07MulOutputCheckTest (params κ') (I κ') (a κ' * b κ')) κ)
      (dn07MulSharedInputOutputSimGame params I S a b
        (fun κ' => dn07MulOutputCheckTest (params κ') (I κ') (a κ' * b κ')) κ) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b' hb' => ?_)
    fun b' hb' => ?_
  · supp_cases hb' [dn07MulActiveShiftJointGame, sampleDoubleShare, dn07MulOutputCheckTest] with
      ⟨_, ⟨r₁, r₂, _, ⟨dd, rfl⟩, rfl⟩, rfl⟩
    rw [reconstruct_dn07MulFinish_activeShift (params κ) (h2t κ) r₁ r₂ (a κ) (b κ) dd
      (i₀ κ) (δ κ)]
    have hne : Shamir.Polynomial.lagrangeWeightAtZero (params κ).point (i₀ κ) * δ κ ≠ 0 :=
      mul_ne_zero (Shamir.Polynomial.lagrangeWeightAtZero_ne_zero (params κ).point_injective
        (params κ).point_nonzero (i₀ κ)) hδ
    simp [hne]
  · supp_cases hb' [dn07MulSharedInputOutputSimGame, dn07MulOutputDist,
      dn07MulOutputCheckTest] with ⟨_, ⟨_, ⟨rOut, rfl⟩, _, _, rfl⟩, rfl⟩
    simp [Shamir.Polynomial.reconstruct_share_eq_secret (params κ) rOut (a κ * b κ)]

/-- Minimal `(m = 2, t = 1)` Shamir parameter instance violating `2 * t < m`, over any field
`F` of characteristic different from `2` (`h2 : (2 : F) ≠ 0`). -/
@[expose] def paramsTwoOne (F : Type) [Field F] (h2 : (2 : F) ≠ 0) : Shamir.Params F (Fin 2) where
  threshold := 1
  threshold_lt_card := by decide
  point i := if i.val = 0 then (1 : F) else 2
  point_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hij
      exact absurd (by linear_combination -hij : (1 : F) = 0) one_ne_zero
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hij
      exact absurd (by linear_combination hij : (1 : F) = 0) one_ne_zero
    · rfl
  point_nonzero := by
    intro i
    fin_cases i
    · exact one_ne_zero
    · exact h2

/-- Trivial valid `(0, 0)` double-sharing oracle world for `m` parties. -/
@[expose] def zeroDoubleShareWorld (F : Type) [Zero F] (m : ℕ) :
    MultiOracleWorld (doubleShareSpec F m) :=
  fun _ _ => pure fun _ => ⟨0, 0⟩

/-- Reconstruction-failure game at the `2 * t = m = 2` boundary (`a = 1, b = 1`). -/
@[expose] noncomputable def dn07MulTwoOneFailureGame
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (h2 : ∀ κ, (2 : F κ) ≠ 0) (κ : ℕ) : Game :=
  let p := paramsTwoOne (F κ) (h2 κ)
  ((dn07MulProtocol p).evalWith (zeroDoubleShareWorld (F κ) 2) fun j =>
    (Shamir.share p (fun _ => 1) 1 j, Shamir.share p (fun _ => 1) 1 j)).map
    fun res => decide (Shamir.Polynomial.reconstruct p.point res.2 ≠ (1 : F κ) * 1)

/-- **Exact probability-`1` multiplication error at `2 * t ≥ m` (`m = 2, t = 1`):** even with
valid `(0, 0)` double-shares, `dn07MulProtocol` reconstructs `-1 ≠ 1 * 1` when `(2 : F κ) ≠ 0`. -/
theorem succProbability_dn07MulTwoOneFailureGame_eq_one
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (h2 : ∀ κ, (2 : F κ) ≠ 0) (κ : ℕ) :
    Game.succProbability (dn07MulTwoOneFailureGame h2 κ) = 1 := by
  simp only [dn07MulTwoOneFailureGame, evalWith_dn07MulProtocol, zeroDoubleShareWorld, rhl_inline,
    Game.succProbability, PMF.pure_apply]
  set p := paramsTwoOne (F κ) (h2 κ)
  have htail (c : F κ) : Shamir.Polynomial.tailPolynomial 1 (fun _ => c) = Polynomial.C c :=
    congrArg Subtype.val (((Polynomial.degreeLTEquiv (F κ) 1).symm_apply_eq
      (y := ⟨Polynomial.C c, Polynomial.mem_degreeLT.mpr
        (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr zero_lt_one))⟩)).mpr
      (funext fun ⟨k, hk⟩ => by simp [Polynomial.degreeLTEquiv, Nat.lt_one_iff.mp hk]))
  have hmsgs : (fun j : Fin 2 => dn07MulStep
      (Shamir.share p (fun _ => 1) 1 j, Shamir.share p (fun _ => 1) 1 j) 0) =
      Shamir.share p (fun _ => 5) (-1) := by
    ext j
    fin_cases j <;>
      simp only [dn07MulStep, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval,
        htail, Polynomial.eval_C, p, paramsTwoOne, Nat.one_ne_zero, ↓reduceIte] <;>
      ring
  have hrec : Shamir.Polynomial.reconstruct p.point (fun _ : Fin 2 =>
      dn07MulFinish p (Shamir.share p (fun _ => 5) (-1)) 0) = -1 := by
    simpa only [dn07MulFinish, Shamir.Polynomial.reconstruct_share_eq_secret p (fun _ => 5) (-1),
      add_zero, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval,
      Shamir.Polynomial.tailPolynomial_zero, Polynomial.eval_zero, mul_zero] using
      Shamir.Polynomial.reconstruct_share_eq_secret p 0 (-1)
  simp [hmsgs, hrec, show (-1 : F κ) ≠ 1 from fun h => h2 κ (by linear_combination -h)]

end Cslib.Crypto.Protocols.MPC.DamgardNielsen
