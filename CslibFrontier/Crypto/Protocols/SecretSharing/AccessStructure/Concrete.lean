/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete View Indistinguishability for Access-Structure Secret Sharing

Resource-indexed concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` games, privacy
transfers, secret-prediction bounds, and distinguishing separations for
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme`s and unbundled sharing families (Part of #4088).

Given key-source distributions `P`, observed party coalitions `I`, and a secret pair `(m₀, m₁)`,
`shareViewGame share P I m₀ m₁ b D κ` samples a view under challenge bit `b` (`m₁ κ` when `true`,
`m₀ κ` when `false`) and passes it to a Boolean distinguisher
`D κ : ((i : I κ) → Share κ i.val) → Game` (`PMF Bool`); `accessSchemeViewGame S` specializes this
to `fun κ => (S κ).share`, aligning directly with
`Cslib.Crypto.StatisticallyIndistinguishable.indistinguishable` and `Cslib.Crypto.Distributional`.

Because view privacy and statistical privacy of an `AccessScheme` are information-theoretic
(`AccessScheme.viewDist_eq_of_not_authorized`, `StatisticallyPrivate`),
`accessSchemeView_indistinguishableWithin`, `statisticallyPrivate_indistinguishableWithin`, and
`accessSchemePredict_succWithin` yield uniform bounds over every adversary admissibility predicate
`Within` without encoded machine-cost certificates. Conversely, the negative bounds
`advantage_accessSchemeViewGame_reconstruct`, `advantage_accessSchemeViewGame_authorized`, and
`succProbability_accessSchemePredictGame_authorized` evaluate explicit distinguishers or
predictors using a supplied reconstruction map `rec` (or `(S κ).reconstruct` on an authorized
coalition); callers refuting `Game.IndistinguishableWithin` or `Game.SuccWithin` via `.not_of_lt`
must supply a `Within κ r D` admissibility witness and receive no encoded Turing-machine or
Word-RAM running-time certificate (note also that individual schemes' `reconstruct` maps, such as
`linearReconstruct` or `blakleyReconstruct`, may themselves be `noncomputable`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.shareViewGame`: concrete Boolean view game for unbundled
  sharing families `share`.
* `Cslib.Crypto.Protocols.SecretSharing.accessSchemeViewGame`: specialization of `shareViewGame`
  to families of `AccessScheme`s.
* `Cslib.Crypto.Protocols.SecretSharing.accessSchemeReconstructDistinguisher`: computable
  `ProbComp Bool` distinguisher running a supplied coalition reconstructor `rec`.
* `Cslib.Crypto.Protocols.SecretSharing.accessSchemePredictGame`: concrete uniform-secret
  prediction game against an `AccessScheme` coalition view.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.accessSchemeView_indistinguishableWithin`: unauthorized
  coalitions under allowed key sources have zero concrete `Game.IndistinguishableWithin` advantage
  for arbitrary `Within`.
* `Cslib.Crypto.Protocols.SecretSharing.statisticallyPrivate_indistinguishableWithin`:
  `StatisticallyPrivate` sharing families satisfy concrete `δ κ`-advantage
  `Game.IndistinguishableWithin` for arbitrary `Within`.
* `Cslib.Crypto.Protocols.SecretSharing.advantage_accessSchemeViewGame_reconstruct`: any
  reconstructor recovering distinct secrets `m₀ κ ≠ m₁ κ` across `(P κ).support` yields concrete
  distinguishing advantage `1`.
* `Cslib.Crypto.Protocols.SecretSharing.advantage_accessSchemeViewGame_authorized`: specialization
  to authorized coalitions via `(S κ).reconstruct` and `AccessScheme.reconstruct_view_eq_secret`.
* `Cslib.Crypto.Protocols.SecretSharing.accessSchemePredict_succWithin`: unauthorized coalitions
  under allowed key sources have uniform-secret guessing probability at most `|Secret κ|⁻¹` for
  arbitrary `Within`.
* `Cslib.Crypto.Protocols.SecretSharing.succProbability_accessSchemePredictGame_authorized`:
  authorized coalitions whose predictor implements `(S κ).reconstruct (I κ)` succeed with
  probability `1`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Section 22.5 (unauthorized guessing bound).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability
open scoped ENNReal NNReal

section ConcreteViewGame

/-- Concrete Boolean view-distinguishing experiment for an unbundled sharing family `share`, key
distributions `P`, observed coalitions `I`, secrets `(m₀, m₁)`, and challenge bit `b`. -/
@[expose] noncomputable def shareViewGame
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    (share : ∀ κ, Key κ → Secret κ → (i : Party κ) → Share κ i)
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (m₀ m₁ : ∀ κ, Secret κ) (b : Bool)
    (D : ∀ κ, ((i : I κ) → Share κ i.val) → Game) (κ : ℕ) : Game :=
  (AccessStructure.viewDistOf (P κ) (share κ) (I κ) (if b then m₁ κ else m₀ κ)).bind (D κ)

/-- Concrete Boolean view-distinguishing experiment for a family of `AccessScheme`s `S`, key
distributions `P`, observed coalitions `I`, challenge secret pair `(m₀, m₁)`, and challenge bit
`b` (`shareViewGame` specialized to `fun κ => (S κ).share`). -/
@[expose] noncomputable def accessSchemeViewGame
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (m₀ m₁ : ∀ κ, Secret κ) (b : Bool)
    (D : ∀ κ, ((i : I κ) → Share κ i.val) → Game) (κ : ℕ) : Game :=
  shareViewGame (fun κ => (S κ).share) P I m₀ m₁ b D κ

/-- Unauthorized coalitions `I` under allowed key distributions `P` achieve zero concrete
`Game.IndistinguishableWithin` advantage in `accessSchemeViewGame` for every adversary predicate
`Within`. -/
theorem accessSchemeView_indistinguishableWithin
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*} {Resource : Type*}
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (hP : ∀ κ, P κ ∈ (S κ).sources)
    (hI : ∀ κ, ¬ (S κ).access.authorized (I κ))
    (m₀ m₁ : ∀ κ, Secret κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → Share κ i.val) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame S P I m₀ m₁ false)
      (accessSchemeViewGame S P I m₀ m₁ true)
      Within (fun _ _ => 0) := by
  intro κ _ D _
  simp only [accessSchemeViewGame, shareViewGame, Bool.false_eq_true, ↓reduceIte]
  change Game.advantage
      (((S κ).viewDist (P κ) (I κ) (m₀ κ)).bind (D κ))
      (((S κ).viewDist (P κ) (I κ) (m₁ κ)).bind (D κ)) ≤ 0
  simp only [(S κ).viewDist_eq_of_not_authorized (hP κ) (hI κ) (m₀ κ) (m₁ κ),
    Game.advantage_self, le_refl]

/-- Distinguishing `ProbComp Bool` test running a reconstructor `rec` on a view `v` and checking
whether the recovered secret equals `m₁`. Computability depends on `rec` and `[DecidableEq Secret]`,
and no machine-cost certificate is attached. -/
@[expose] def accessSchemeReconstructDistinguisher {View Secret : Type*} [DecidableEq Secret]
    (rec : View → Secret) (m₁ : Secret) (v : View) : ProbComp Bool :=
  pure (decide (rec v = m₁))

/-- If `D κ` implements `accessSchemeReconstructDistinguisher rec (m₁ κ)` at parameter `κ`,
`m₀ κ ≠ m₁ κ`, and `rec` recovers `m₀ κ` and `m₁ κ` on all keys in `(P κ).support`, then `D`
attains concrete distinguishing advantage `1` in `accessSchemeViewGame` at `κ`. -/
theorem advantage_accessSchemeViewGame_reconstruct
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (m₀ m₁ : ∀ κ, Secret κ) (κ : ℕ)
    [DecidableEq (Secret κ)]
    (rec : ((i : I κ) → Share κ i.val) → Secret κ)
    (D : ∀ k, ((i : I k) → Share k i.val) → Game)
    (hD : ∀ v, D κ v = ProbComp.eval (accessSchemeReconstructDistinguisher rec (m₁ κ) v))
    (hm : m₀ κ ≠ m₁ κ)
    (hrec₀ : ∀ key ∈ (P κ).support, rec ((S κ).view (I κ) key (m₀ κ)) = m₀ κ)
    (hrec₁ : ∀ key ∈ (P κ).support, rec ((S κ).view (I κ) key (m₁ κ)) = m₁ κ) :
    Game.advantage (accessSchemeViewGame S P I m₀ m₁ false D κ)
      (accessSchemeViewGame S P I m₀ m₁ true D κ) = 1 := by
  apply Game.advantage_eq_one_of_support Bool.false_ne_true
  all_goals
    intro b hb
    supp_cases hb [accessSchemeViewGame, shareViewGame, AccessStructure.viewDistOf, hD,
      accessSchemeReconstructDistinguisher] with ⟨_, ⟨key, hkey, rfl⟩, rfl⟩
  · exact decide_eq_false fun h => hm ((hrec₀ key hkey).symm.trans h)
  · exact decide_eq_true (hrec₁ key hkey)

/-- Authorized-coalition specialization of `advantage_accessSchemeViewGame_reconstruct` using
`(S κ).reconstruct (I κ)` and `AccessScheme.reconstruct_view_eq_secret`. -/
theorem advantage_accessSchemeViewGame_authorized
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ))
    (I : ∀ κ, Finset (Party κ))
    (m₀ m₁ : ∀ κ, Secret κ) (κ : ℕ)
    [DecidableEq (Secret κ)]
    (D : ∀ k, ((i : I k) → Share k i.val) → Game)
    (hD : ∀ v, D κ v =
      ProbComp.eval (accessSchemeReconstructDistinguisher ((S κ).reconstruct (I κ)) (m₁ κ) v))
    (hm : m₀ κ ≠ m₁ κ)
    (hauth : (S κ).access.authorized (I κ)) :
    Game.advantage (accessSchemeViewGame S P I m₀ m₁ false D κ)
      (accessSchemeViewGame S P I m₀ m₁ true D κ) = 1 :=
  advantage_accessSchemeViewGame_reconstruct S P I m₀ m₁ κ ((S κ).reconstruct (I κ)) D hD hm
    (fun key _ => (S κ).reconstruct_view_eq_secret key (m₀ κ) hauth)
    (fun key _ => (S κ).reconstruct_view_eq_secret key (m₁ κ) hauth)

/-- **`StatisticallyPrivate` implies concrete `Game.IndistinguishableWithin` with bound `δ κ`**
across every resource type `Resource` and predicate `Within`. -/
theorem statisticallyPrivate_indistinguishableWithin
    {Secret Key : ℕ → Type*} {Party : ℕ → Type} {Share : ∀ κ, Party κ → Type} {Resource : Type*}
    [∀ κ, DecidableEq (Party κ)] [∀ κ i, Fintype (Share κ i)]
    {A : ∀ κ, AccessStructure (Party κ)} {sources : ∀ κ, SourceClass (Key κ)}
    {share : ∀ κ, Key κ → Secret κ → (i : Party κ) → Share κ i} {δ : ℕ → ℝ≥0}
    (h : ∀ κ, StatisticallyPrivate (A κ) (sources κ) (share κ) (δ κ))
    (P : ∀ κ, PMF (Key κ)) (hP : ∀ κ, P κ ∈ sources κ)
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, ¬ (A κ).authorized (I κ))
    (m₀ m₁ : ∀ κ, Secret κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → Share κ i.val) → Game) → Prop) :
    Game.IndistinguishableWithin
      (shareViewGame share P I m₀ m₁ false)
      (shareViewGame share P I m₀ m₁ true)
      Within (fun κ _ => δ κ) := fun κ _ D _ => by
  have hle := Game.advantage_bind_le_of_closeTo
    (Probability.closeTo_of_dist_le (h κ (P κ) (hP κ) (I κ) (hI κ) (m₀ κ) (m₁ κ))) (D κ)
  simpa only [shareViewGame, Bool.false_eq_true, ↓reduceIte] using hle

end ConcreteViewGame

section ConcretePredictGame

/-- Concrete uniform-secret prediction game against an `AccessScheme` coalition view. -/
@[expose] noncomputable def accessSchemePredictGame
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    [∀ κ, Fintype (Secret κ)] [∀ κ, Nonempty (Secret κ)] [∀ κ, DecidableEq (Secret κ)]
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (A : ∀ κ, ((i : I κ) → Share κ i.val) → ProbComp (Secret κ)) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (Secret κ)).bind fun s =>
    ((S κ).viewDist (P κ) (I κ) s).bind fun v =>
      (ProbComp.eval (A κ v)).map fun guess => decide (guess = s)

/-- **Concrete `|Secret|⁻¹` secret-prediction bound:** against any unauthorized coalition `I κ`
under any allowed source `P κ ∈ (S κ).sources`, every randomized `ProbComp` guesser within any
predicate `Within` succeeds with probability at most `|Secret κ|⁻¹`. -/
theorem accessSchemePredict_succWithin
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*} {Resource : Type*}
    [∀ κ, Fintype (Secret κ)] [∀ κ, Nonempty (Secret κ)] [∀ κ, DecidableEq (Secret κ)]
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (hP : ∀ κ, P κ ∈ (S κ).sources)
    (hI : ∀ κ, ¬ (S κ).access.authorized (I κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → Share κ i.val) → ProbComp (Secret κ)) → Prop) :
    Game.SuccWithin (accessSchemePredictGame S P I) Within
      (fun κ _ => (Fintype.card (Secret κ) : ℝ≥0)⁻¹) := by
  intro κ _ A _
  obtain ⟨m₀⟩ := ‹∀ κ, Nonempty (Secret κ)› κ
  have hview : ∀ s : Secret κ, (S κ).viewDist (P κ) (I κ) s = (S κ).viewDist (P κ) (I κ) m₀ :=
    fun s => (S κ).viewDist_eq_of_not_authorized (hP κ) (hI κ) s m₀
  have hsucc : Game.succProbability (accessSchemePredictGame S P I A κ) =
      (Fintype.card (Secret κ) : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, accessSchemePredictGame]
    simp_rw [hview]
    rw [PMF.bind_comm]
    have hconst : ∀ v : (i : I κ) → Share κ i.val,
        ((PMF.uniformOfFintype (Secret κ)).bind fun s =>
          (ProbComp.eval (A κ v)).map fun guess => decide (guess = s)) true =
          (Fintype.card (Secret κ) : ℝ≥0∞)⁻¹ := fun v => by
      simp only [← PMF.bind_pure_comp, Function.comp_def]
      rw [PMF.bind_comm, PMF.bind_apply]
      simp_rw [PMF.uniformOfFintype_bind_decide_eq_apply_true]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp only [PMF.bind_apply, hconst, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  exact hsucc.le

/-- **Concrete `= 1` prediction on authorized coalitions:** if `A κ` agrees in distribution with
`(S κ).reconstruct (I κ)` on an authorized coalition `(S κ).access.authorized (I κ)`, then `A`
predicts a uniform secret with probability `1` under any key distribution `P`. -/
theorem succProbability_accessSchemePredictGame_authorized
    {Secret Key Party : ℕ → Type*} {Share : ∀ κ, Party κ → Type*}
    [∀ κ, Fintype (Secret κ)] [∀ κ, Nonempty (Secret κ)] [∀ κ, DecidableEq (Secret κ)]
    (S : ∀ κ, AccessScheme (Secret κ) (Key κ) (Party κ) (Share κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ)) (κ : ℕ)
    (A : ∀ k, ((i : I k) → Share k i.val) → ProbComp (Secret k))
    (hA : ∀ v, ProbComp.eval (A κ v) = PMF.pure ((S κ).reconstruct (I κ) v))
    (hauth : (S κ).access.authorized (I κ)) :
    Game.succProbability (accessSchemePredictGame S P I A κ) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [accessSchemePredictGame, AccessScheme.viewDist, AccessStructure.viewDistOf, hA]
    with ⟨s, _, ⟨key, _, rfl⟩, rfl⟩
  exact decide_eq_true ((S κ).reconstruct_view_eq_secret key s hauth)

end ConcretePredictGame

end Cslib.Crypto.Protocols.SecretSharing
