/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerGame.NoSignaling
public import Mathlib.Order.Fin.SuccAboveOrderIso
import CslibFrontier.Computability.PCP.KPlayerGame.NoSignalingRepetition
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Probability.Product.Reindex

/-!
# Non-decaying multiplayer no-signaling parallel repetition counterexamples (Holmgren-Yang 2019)

Formalizes the multiplayer (`k ≥ 3`) non-decaying no-signaling parallel repetition counterexamples
of [Holmgren and Yang, ECCC TR18-121 / STOC 2019][HolmgrenYang2019] in the information-theoretic
model (no computational bound): full no-signaling strategies constrain all query tuples,
honest-referee no-signaling strategies constrain only supported query tuples, and sub-no-signaling
strategies use sub-probability answer weights dominated by coalition marginal majorants. All
`KPlayerGame` instances here use deterministic acceptance predicates, and `tensor` and
`distributedPow` use common question and answer alphabets across blocks.

* **Structural no-signaling API** (Section 6.2, Definition 6.3 and Proposition 6.4, pp. 21-23):
  exact tensor and distributed-repetition multiplicativity (`noSignalingValue_tensor`,
  `noSignalingValue_distributedPow`, `noSignalingValue_pow_distributedPow`) specialized to
  deterministic acceptance and common alphabets.
* **Proposition 4.1 and Definition 4.2** (pp. 10-11): the concrete `antiCorrelationGame k`
  uniformly omits one player (fixing that player's unused answer preserves value); the source states
  strict separation `honestRefereeNSValue = subNoSignalingValue = 1` vs `noSignalingValue < 1` for
  `k ≥ 3` and proves the upper bound `≤ 2 / k`, while the Lean theorems extend this to exact
  equality `= 2 / k` and include `k = 2` using the existing classical lower bound
  `value_antiCorrelationGame`.
* **Section 1.2.1 explicit `3`-player extension** (pp. 4-6): proves the value inequality
  `(1 / 3) * G.honestRefereeNSValue ≤ G.noSignalingValue` specialized to deterministic acceptance
  (the source proves pointwise domination in finite games with `[0, 1]`-valued payoffs).
* **Section 6.1, Proposition 6.1 and Construction 6.2** (starting on p. 20, proof continuing on
  p. 21): proves exact `((antiCorrelationGame 3).pow n).noSignalingValue = 2 / 3` for every `n ≥ 1`
  via one shared random tag across rounds and fresh draws within each round, including on
  off-support inputs.
* **Section 6, Theorem 4** (exact `(2 / 3) ^ ⌊k / 3⌋` statement on p. 20; distributed-repetition
  proof in Section 6.2, pp. 21-23): for each `k ≥ 3`, selects one `k`-player game
  `nonDecayingNoSignalingGame k` (before quantifying over `n ≥ 1`) with constant parallel-repetition
  no-signaling value `(2 / 3) ^ (k / 3) < 1` for every `n ≥ 1`.

## Main definitions

* `Cslib.PCP.KPlayerGame.tensor`, `Cslib.PCP.KPlayerNoSignalingStrategy.tensor`,
  `Cslib.PCP.KPlayerGame.trivialGame`, `Cslib.PCP.KPlayerGame.distributedPow`: disjoint-player
  tensor product, dummy-player game, and `m`-fold distributed repetition (common alphabets,
  deterministic acceptance).
* `Cslib.PCP.KPlayerGame.antiCorrelationHonestRefereeStrategy`: perfect honest-referee strategy.
* `Cslib.PCP.KPlayerGame.antiCorrelationThreeRound`,
  `Cslib.PCP.KPlayerGame.antiCorrelationThreePowStrategy`: Construction 6.2 strategy.
* `Cslib.PCP.KPlayerGame.nonDecayingNoSignalingGame`: explicit `k`-player counterexample game.

## Main results

* `Cslib.PCP.KPlayerGame.noSignalingValue_tensor`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_distributedPow`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_pow_distributedPow`: structural no-signaling identities
  (Section 6.2, Proposition 6.4).
* `Cslib.PCP.KPlayerGame.honestRefereeNSValue_antiCorrelationGame`,
  `Cslib.PCP.KPlayerGame.subNoSignalingValue_antiCorrelationGame`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_antiCorrelationGame`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_antiCorrelationGame_lt_one`: Holmgren-Yang Prop. 4.1
  (with exact `= 2 / k` and `k = 2` Lean extensions).
* `Cslib.PCP.KPlayerGame.one_third_mul_honestRefereeNSValue_le_noSignalingValue`: Holmgren-Yang
  Section 1.2.1 explicit `3`-player extension value inequality (deterministic acceptance).
* `Cslib.PCP.KPlayerGame.noSignalingValue_pow_antiCorrelationGame_three`: Holmgren-Yang Prop. 6.1.
* `Cslib.PCP.KPlayerGame.noSignalingValue_pow_nonDecayingNoSignalingGame`,
  `Cslib.PCP.KPlayerGame.exists_nonDecaying_noSignaling_game`: Holmgren-Yang Theorem 4.

## References

* [J. Holmgren and L. Yang, *The Parallel Repetition of Non-Signaling Games: Counterexamples and a
  Dichotomy*, STOC 2019; full version ECCC TR18-121 (*Characterizing Parallel Repetition of
  Non-Signaling Games: Counterexamples and a Dichotomy Theorem*, 2018, 25 pp.)][HolmgrenYang2019]
  (Section 1.2.1 pp. 4-6; Section 4 Proposition 4.1 and Definition 4.2 pp. 10-11; Section 6
  Theorem 4 p. 20; Section 6.1 Proposition 6.1 and Construction 6.2 pp. 20-21; Section 6.2
  Definition 6.3, Proposition 6.4, and Proof of Theorem 4 pp. 21-23).
* Builds on `CslibFrontier.Probability.PMF.UniformImage` authored by Christian Reitwiessner,
  `CslibFrontier.Probability.PMF.EventBind` authored by Samuel Schlesinger and Renfei Zhou, and
  `CslibFrontier.Probability.PMF.{Event,Uniform}` authored by Josha Dekker, Devon Tuma, Kexing
  Ying, Karn Seth, Samuel Schlesinger, and Renfei Zhou.
-/

public section

namespace Cslib.PCP

open Finset
open scoped BigOperators ENNReal

universe u v w

/-! ### Structural no-signaling API: tensor product and distributed repetition -/

namespace KPlayerNoSignalingStrategy

/-- Disjoint-player tensor product of two no-signaling strategies on shared alphabets. -/
noncomputable def tensor {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (S₁ : KPlayerNoSignalingStrategy P₁ (fun _ => Q₀) (fun _ => A₀))
    (S₂ : KPlayerNoSignalingStrategy P₂ (fun _ => Q₀) (fun _ => A₀)) :
    KPlayerNoSignalingStrategy (P₁ ⊕ P₂) (fun _ => Q₀) (fun _ => A₀) where
  answers q := (S₁.answers (q ∘ Sum.inl)).bind fun a₁ =>
    (S₂.answers (q ∘ Sum.inr)).map (Sum.elim a₁)
  noSignaling := (KPlayerGame.isNoSignaling_iff _).mpr fun T q₁ q₂ hq => by
    let T₁ : Set P₁ := Sum.inl ⁻¹' T
    let T₂ : Set P₂ := Sum.inr ⁻¹' T
    let comb (b₁ : ∀ i : T₁, A₀) (b₂ : ∀ j : T₂, A₀) (x : T) : A₀ :=
      match x with | ⟨.inl i, hx⟩ => b₁ ⟨i, hx⟩ | ⟨.inr j, hx⟩ => b₂ ⟨j, hx⟩
    have hfac (q : P₁ ⊕ P₂ → Q₀) :
        ((S₁.answers (q ∘ Sum.inl)).bind fun a₁ => (S₂.answers (q ∘ Sum.inr)).map (Sum.elim a₁)
          ).map (fun a (x : T) => a x.val) =
        ((S₁.answers (q ∘ Sum.inl)).map fun a₁ (i : T₁) => a₁ i.val).bind fun b₁ =>
          ((S₂.answers (q ∘ Sum.inr)).map fun a₂ (j : T₂) => a₂ j.val).map (comb b₁) := by
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun a₁ => congrArg (PMF.map · _) (funext fun a₂ =>
        funext fun ⟨x, hx⟩ => by cases x <;> rfl))
    have h1 := (KPlayerGame.isNoSignaling_iff S₁.answers).mp S₁.noSignaling T₁
      (q₁ ∘ Sum.inl) (q₂ ∘ Sum.inl) fun i hi => hq (.inl i) hi
    have h2 := (KPlayerGame.isNoSignaling_iff S₂.answers).mp S₂.noSignaling T₂
      (q₁ ∘ Sum.inr) (q₂ ∘ Sum.inr) fun j hj => hq (.inr j) hj
    rw [hfac q₁, hfac q₂, h1, h2]

/-- Pointwise evaluation of `KPlayerNoSignalingStrategy.tensor`. -/
@[simp, scoped grind =]
theorem tensor_answers {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (S₁ : KPlayerNoSignalingStrategy P₁ (fun _ => Q₀) (fun _ => A₀))
    (S₂ : KPlayerNoSignalingStrategy P₂ (fun _ => Q₀) (fun _ => A₀)) (q : P₁ ⊕ P₂ → Q₀) :
    (S₁.tensor S₂).answers q =
      (S₁.answers (q ∘ Sum.inl)).bind fun a₁ => (S₂.answers (q ∘ Sum.inr)).map (Sum.elim a₁) := by
  rw [tensor]

end KPlayerNoSignalingStrategy

namespace KPlayerGame

section StructuralNS

/-- Disjoint-player tensor product of two games sharing question alphabet `Q₀` and answer alphabet
`A₀`: independent question tuples and deterministic conjunctive acceptance. -/
noncomputable def tensor {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (G₁ : KPlayerGame P₁ (fun _ => Q₀) (fun _ => A₀))
    (G₂ : KPlayerGame P₂ (fun _ => Q₀) (fun _ => A₀)) :
    KPlayerGame (P₁ ⊕ P₂) (fun _ => Q₀) (fun _ => A₀) where
  questions := G₁.questions.bind fun q₁ => G₂.questions.map (Sum.elim q₁)
  accepts q a := G₁.accepts (q ∘ Sum.inl) (a ∘ Sum.inl) ∧ G₂.accepts (q ∘ Sum.inr) (a ∘ Sum.inr)

/-- Question law of `KPlayerGame.tensor`. -/
@[scoped grind =]
theorem tensor_questions {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (G₁ : KPlayerGame P₁ (fun _ => Q₀) (fun _ => A₀))
    (G₂ : KPlayerGame P₂ (fun _ => Q₀) (fun _ => A₀)) :
    (G₁.tensor G₂).questions = G₁.questions.bind fun q₁ => G₂.questions.map (Sum.elim q₁) := by
  rw [tensor]

/-- Acceptance predicate of `KPlayerGame.tensor`. -/
@[simp]
theorem tensor_accepts {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (G₁ : KPlayerGame P₁ (fun _ => Q₀) (fun _ => A₀))
    (G₂ : KPlayerGame P₂ (fun _ => Q₀) (fun _ => A₀))
    (q : P₁ ⊕ P₂ → Q₀) (a : P₁ ⊕ P₂ → A₀) :
    (G₁.tensor G₂).accepts q a ↔
      G₁.accepts (q ∘ Sum.inl) (a ∘ Sum.inl) ∧ G₂.accepts (q ∘ Sum.inr) (a ∘ Sum.inr) := by
  rw [tensor]

/-- Tensor product commutes with parallel repetition. -/
theorem tensor_pow {P₁ P₂ : Type*} {Q₀ A₀ : Type*} [Finite P₁] [Finite P₂] [Finite Q₀]
    (G₁ : KPlayerGame P₁ (fun _ => Q₀) (fun _ => A₀))
    (G₂ : KPlayerGame P₂ (fun _ => Q₀) (fun _ => A₀)) (n : ℕ) :
    (G₁.tensor G₂).pow n = (G₁.pow n).tensor (G₂.pow n) := by
  have hq : ((G₁.tensor G₂).pow n).questions = ((G₁.pow n).tensor (G₂.pow n)).questions := by
    rw [pow_questions, tensor_questions, tensor_questions, pow_questions, pow_questions,
      ← Probability.PMF.piFin_eq_pi, ← Probability.PMF.piFin_eq_pi, ← Probability.PMF.piFin_eq_pi]
    have hbind : Probability.PMF.piFin (fun _ : Fin n =>
          G₁.questions.bind fun q₁ => G₂.questions.map (Sum.elim q₁)) =
        (Probability.PMF.piFin fun _ : Fin n => G₁.questions).bind fun q₁ =>
          (Probability.PMF.piFin fun _ : Fin n => G₂.questions).map fun q₂ r =>
            Sum.elim (q₁ r) (q₂ r) := by
      ext v
      have hsplit : v = fun r => Sum.elim (fun i => v r (.inl i)) (fun j => v r (.inr j)) :=
        funext fun r => funext fun x => by cases x <;> rfl
      rw [Probability.PMF.piFin_apply,
        Cslib.Probability.PMF.bind_map_apply_eq_of_unique _
          (a₀ := fun r i => v r (.inl i)) (b₀ := fun r j => v r (.inr j)) hsplit.symm,
        Probability.PMF.piFin_apply, Probability.PMF.piFin_apply, ← Finset.prod_mul_distrib]
      · refine Finset.prod_congr rfl fun r _ => ?_
        exact Cslib.Probability.PMF.bind_map_apply_eq_of_unique _
          (a₀ := fun i => v r (.inl i)) (b₀ := fun j => v r (.inr j))
          (funext fun x => by cases x <;> rfl) fun a₁ _ a₂ _ h =>
          ⟨funext fun i => congrFun h (.inl i), funext fun j => congrFun h (.inr j)⟩
      · intro a₁ _ a₂ _ h
        exact ⟨funext fun r => funext fun i => congrFun (congrFun h r) (.inl i),
          funext fun r => funext fun j => congrFun (congrFun h r) (.inr j)⟩
    rw [hbind]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun q₁ => congrArg (PMF.map · _) (funext fun q₂ =>
      funext fun x => by cases x <;> rfl))
  have ha : ((G₁.tensor G₂).pow n).accepts = ((G₁.pow n).tensor (G₂.pow n)).accepts := by
    funext x a
    simp only [pow_accepts, tensor_accepts, forall_and]
    rfl
  exact KPlayerGame.ext hq ha

/-- Product no-signaling strategies have multiplicative winning probability under `tensor`. -/
@[simp, scoped grind =]
theorem noSignalingWinProb_tensor {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (G₁ : KPlayerGame P₁ (fun _ => Q₀) (fun _ => A₀))
    (G₂ : KPlayerGame P₂ (fun _ => Q₀) (fun _ => A₀))
    (S₁ : KPlayerNoSignalingStrategy P₁ (fun _ => Q₀) (fun _ => A₀))
    (S₂ : KPlayerNoSignalingStrategy P₂ (fun _ => Q₀) (fun _ => A₀)) :
    (G₁.tensor G₂).noSignalingWinProb (S₁.tensor S₂) =
      G₁.noSignalingWinProb S₁ * G₂.noSignalingWinProb S₂ := by
  let μ₁ := G₁.questions.bind fun q₁ => (S₁.answers q₁).map (q₁, ·)
  let μ₂ := G₂.questions.bind fun q₂ => (S₂.answers q₂).map (q₂, ·)
  let comb (p : ((P₁ → Q₀) × (P₁ → A₀)) × ((P₂ → Q₀) × (P₂ → A₀))) :
      (P₁ ⊕ P₂ → Q₀) × (P₁ ⊕ P₂ → A₀) :=
    (Sum.elim p.1.1 p.2.1, Sum.elim p.1.2 p.2.2)
  have hlaw : ((G₁.tensor G₂).questions.bind fun q => ((S₁.tensor S₂).answers q).map (q, ·)) =
      (μ₁.bind fun p₁ => μ₂.map (p₁, ·)).map comb := by
    simp only [μ₁, μ₂, tensor_questions, KPlayerNoSignalingStrategy.tensor_answers, PMF.bind_bind,
      PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, Sum.elim_inl, Sum.elim_inr, comb]
    refine congrArg (PMF.bind G₁.questions) (funext fun q₁ => ?_)
    exact PMF.bind_comm G₂.questions (S₁.answers q₁) _
  rw [noSignalingWinProb_eq, noSignalingWinProb_eq, noSignalingWinProb_eq, answersWinProb_eq,
    answersWinProb_eq, answersWinProb_eq, hlaw, PMF.toOuterMeasure_map_apply,
    show comb ⁻¹' {qa | (G₁.tensor G₂).accepts qa.1 qa.2} =
      {p₁ | G₁.accepts p₁.1 p₁.2} ×ˢ {p₂ | G₂.accepts p₂.1 p₂.2} by
      ext ⟨⟨q₁, a₁⟩, ⟨q₂, a₂⟩⟩
      simp [comb, Function.comp_def],
    Cslib.Probability.PMF.toOuterMeasure_bind_pair_prod, ENNReal.toReal_mul]

/-- Conditional `P₂`-marginal no-signaling strategy obtained from a strategy on `P₁ ⊕ P₂` by fixing
`q₁` and conditioning on `G₁` accepting `q₁`. -/
private noncomputable def condRightNS {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (G₁ : KPlayerGame P₁ (fun _ => Q₀) (fun _ => A₀))
    (S : KPlayerNoSignalingStrategy (P₁ ⊕ P₂) (fun _ => Q₀) (fun _ => A₀)) (q₁ : P₁ → Q₀)
    (hpos : ∀ q₂ : P₂ → Q₀, ∃ a ∈ {a : P₁ ⊕ P₂ → A₀ | G₁.accepts q₁ (a ∘ Sum.inl)},
      a ∈ (S.answers (Sum.elim q₁ q₂)).support) :
    KPlayerNoSignalingStrategy P₂ (fun _ => Q₀) (fun _ => A₀) where
  answers q₂ := ((S.answers (Sum.elim q₁ q₂)).filter
    {a | G₁.accepts q₁ (a ∘ Sum.inl)} (hpos q₂)).map (· ∘ Sum.inr)
  noSignaling := (isNoSignaling_iff _).mpr fun T₂ q₂ q₂' hq₂ => by
    let T : Set (P₁ ⊕ P₂) := Set.range Sum.inl ∪ Sum.inr '' T₂
    let E : Set (∀ x : T, A₀) := {b | G₁.accepts q₁ fun i => b ⟨.inl i, Or.inl ⟨i, rfl⟩⟩}
    let projT (a : P₁ ⊕ P₂ → A₀) (x : T) : A₀ := a x.val
    let proj₂ (b : ∀ x : T, A₀) (j : T₂) : A₀ := b ⟨.inr j.val, Or.inr ⟨j.val, j.property, rfl⟩⟩
    have hpre : projT ⁻¹' E = {a : P₁ ⊕ P₂ → A₀ | G₁.accepts q₁ (a ∘ Sum.inl)} := rfl
    have hT : (S.answers (Sum.elim q₁ q₂)).map projT = (S.answers (Sum.elim q₁ q₂')).map projT :=
      (isNoSignaling_iff S.answers).mp S.noSignaling T _ _ fun x hx => by
        rcases hx with ⟨i, rfl⟩ | ⟨j, hj, rfl⟩
        · rfl
        · exact hq₂ j hj
    have hE (r : P₂ → Q₀) : ∃ b ∈ E, b ∈ ((S.answers (Sum.elim q₁ r)).map projT).support := by
      obtain ⟨a, haE, haS⟩ := hpos r
      exact ⟨projT a, haE, (PMF.mem_support_map_iff _ _ _).mpr ⟨a, haS, rfl⟩⟩
    have hfac (r : P₂ → Q₀) :
        (((S.answers (Sum.elim q₁ r)).filter {a | G₁.accepts q₁ (a ∘ Sum.inl)} (hpos r)).map
          (· ∘ Sum.inr)).map (fun a (j : T₂) => a j.val) =
        (((S.answers (Sum.elim q₁ r)).map projT).filter E (hE r)).map proj₂ := by
      rw [Cslib.Probability.PMF.filter_map _ projT E (hE r) (hpre.symm ▸ hpos r), PMF.map_comp,
        PMF.map_comp]
      rfl
    rw [hfac q₂, hfac q₂']
    congr 1
    simp only [hT]

/-- Left-player marginal of a no-signaling strategy on `P₁ ⊕ P₂` (independent of `q₂`). -/
private noncomputable def leftMarginalNS {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (S : KPlayerNoSignalingStrategy (P₁ ⊕ P₂) (fun _ => Q₀) (fun _ => A₀)) (q₂₀ : P₂ → Q₀) :
    KPlayerNoSignalingStrategy P₁ (fun _ => Q₀) (fun _ => A₀) where
  answers q₁ := (S.answers (Sum.elim q₁ q₂₀)).map (· ∘ Sum.inl)
  noSignaling := (isNoSignaling_iff _).mpr fun T₁ q₁ q₁' hq₁ => by
    have hfac (q : P₁ → Q₀) : ((S.answers (Sum.elim q q₂₀)).map (· ∘ Sum.inl)).map
        (fun a (i : T₁) => a i.val) = ((S.answers (Sum.elim q q₂₀)).map
          fun a (x : (Sum.inl '' T₁ : Set (P₁ ⊕ P₂))) => a x.val).map
          fun b i => b ⟨.inl i.val, ⟨i.val, i.property, rfl⟩⟩ := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [hfac q₁, hfac q₁']
    refine congrArg (PMF.map _) ((isNoSignaling_iff S.answers).mp S.noSignaling
      (Sum.inl '' T₁) _ _ ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact hq₁ i hi

/-- `ENNReal` series expansion of `KPlayerGame.noSignalingWinProb`. -/
private theorem ofReal_noSignalingWinProb_eq_tsum {P : Type*} {Q : P → Type*} {A : P → Type*}
    (G : KPlayerGame P Q A) (S : KPlayerNoSignalingStrategy P Q A) :
    ENNReal.ofReal (G.noSignalingWinProb S) =
      ∑' q, G.questions q * (S.answers q).toOuterMeasure {a | G.accepts q a} := by
  rw [noSignalingWinProb_eq, answersWinProb_eq,
    ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
    PMF.toOuterMeasure_bind_apply]
  exact tsum_congr fun q => congrArg _ (by
    rw [PMF.toOuterMeasure_map_apply]
    rfl)

/-- Upper bound for tensor no-signaling strategies: every no-signaling strategy on `G₁.tensor G₂`
wins with probability at most `G₁.noSignalingValue * G₂.noSignalingValue`. -/
theorem noSignalingWinProb_tensor_le {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (G₁ : KPlayerGame P₁ (fun _ => Q₀) (fun _ => A₀))
    (G₂ : KPlayerGame P₂ (fun _ => Q₀) (fun _ => A₀))
    (S : KPlayerNoSignalingStrategy (P₁ ⊕ P₂) (fun _ => Q₀) (fun _ => A₀)) :
    (G₁.tensor G₂).noSignalingWinProb S ≤ G₁.noSignalingValue * G₂.noSignalingValue := by
  obtain ⟨q₂₀, _⟩ := G₂.questions.support_nonempty
  let S₁ := leftMarginalNS S q₂₀
  let p₁ (q₁ : P₁ → Q₀) : ℝ≥0∞ := (S₁.answers q₁).toOuterMeasure {a₁ | G₁.accepts q₁ a₁}
  have hp₁_eq (q₁ : P₁ → Q₀) (q₂ : P₂ → Q₀) :
      p₁ q₁ = (S.answers (Sum.elim q₁ q₂)).toOuterMeasure {a | G₁.accepts q₁ (a ∘ Sum.inl)} := by
    have hT := (isNoSignaling_iff S.answers).mp S.noSignaling (Set.range Sum.inl)
      (Sum.elim q₁ q₂) (Sum.elim q₁ q₂₀) fun _ ⟨_, h⟩ => h ▸ rfl
    have hmarg : (S.answers (Sum.elim q₁ q₂)).map (· ∘ Sum.inl) = S₁.answers q₁ := by
      simpa only [S₁, leftMarginalNS, PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun b (i : P₁) => b ⟨.inl i, ⟨i, rfl⟩⟩) hT
    dsimp only [p₁]
    rw [← hmarg, PMF.toOuterMeasure_map_apply]
    rfl
  have hstep (q₁ : P₁ → Q₀) :
      ∑' q₂, G₂.questions q₂ * (S.answers (Sum.elim q₁ q₂)).toOuterMeasure
        {a | G₁.accepts q₁ (a ∘ Sum.inl) ∧ G₂.accepts q₂ (a ∘ Sum.inr)} ≤
      p₁ q₁ * ENNReal.ofReal G₂.noSignalingValue := by
    by_cases h0 : p₁ q₁ = 0
    · rw [h0, zero_mul]
      refine le_of_eq (tsum_eq_zero_iff.mpr fun q₂ => ?_)
      have hle : (S.answers (Sum.elim q₁ q₂)).toOuterMeasure
          {a | G₁.accepts q₁ (a ∘ Sum.inl) ∧ G₂.accepts q₂ (a ∘ Sum.inr)} ≤ p₁ q₁ :=
        (hp₁_eq q₁ q₂).symm ▸ MeasureTheory.OuterMeasure.mono _ fun _ h => h.1
      rw [h0, nonpos_iff_eq_zero] at hle
      rw [hle, mul_zero]
    · have hpos (q₂ : P₂ → Q₀) :
          ∃ a ∈ {a : P₁ ⊕ P₂ → A₀ | G₁.accepts q₁ (a ∘ Sum.inl)},
            a ∈ (S.answers (Sum.elim q₁ q₂)).support :=
        let ⟨a, haS, haE⟩ := Set.not_disjoint_iff.mp
          ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).not.mp (hp₁_eq q₁ q₂ ▸ h0))
        ⟨a, haE, haS⟩
      let S₂ := condRightNS G₁ S q₁ hpos
      have hfac (q₂ : P₂ → Q₀) : (S.answers (Sum.elim q₁ q₂)).toOuterMeasure
          {a | G₁.accepts q₁ (a ∘ Sum.inl) ∧ G₂.accepts q₂ (a ∘ Sum.inr)} =
          p₁ q₁ * (S₂.answers q₂).toOuterMeasure {a₂ | G₂.accepts q₂ a₂} := by
        rw [hp₁_eq q₁ q₂, mul_comm, show (S₂.answers q₂).toOuterMeasure {a₂ | G₂.accepts q₂ a₂} =
            ((S.answers (Sum.elim q₁ q₂)).filter {a | G₁.accepts q₁ (a ∘ Sum.inl)}
              (hpos q₂)).toOuterMeasure {a | G₂.accepts q₂ (a ∘ Sum.inr)} from
              PMF.toOuterMeasure_map_apply _ _ _,
          Cslib.Probability.PMF.toOuterMeasure_filter_mul_eq_inter]
        rfl
      simp_rw [hfac, mul_left_comm (G₂.questions _), ENNReal.tsum_mul_left,
        ← ofReal_noSignalingWinProb_eq_tsum G₂ S₂]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (G₂.noSignalingWinProb_le_noSignalingValue S₂)) bot_le
  rw [noSignalingWinProb_eq, answersWinProb_eq, tensor_questions, PMF.bind_bind,
    PMF.toOuterMeasure_bind_apply]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg G₁.noSignalingValue_nonneg G₂.noSignalingValue_nonneg) <|
    (tsum_le_tsum fun q₁ => ?_).trans <| by
      rw [ENNReal.tsum_mul_right, ← ofReal_noSignalingWinProb_eq_tsum G₁ S₁,
        ← ENNReal.ofReal_mul (G₁.noSignalingWinProb_nonneg S₁)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (G₁.noSignalingWinProb_le_noSignalingValue S₁) G₂.noSignalingValue_nonneg)
  rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((tsum_congr fun q₂ => congrArg _ <|
    (PMF.toOuterMeasure_map_apply _ _ _).trans rfl).le.trans (hstep q₁)) bot_le

/-- **Exact no-signaling multiplicativity under disjoint-player tensor product** (zero finiteness
hypotheses): `(G₁.tensor G₂).noSignalingValue = G₁.noSignalingValue * G₂.noSignalingValue`. -/
@[simp, scoped grind =]
theorem noSignalingValue_tensor {P₁ P₂ : Type*} {Q₀ A₀ : Type*}
    (G₁ : KPlayerGame P₁ (fun _ => Q₀) (fun _ => A₀))
    (G₂ : KPlayerGame P₂ (fun _ => Q₀) (fun _ => A₀)) :
    (G₁.tensor G₂).noSignalingValue = G₁.noSignalingValue * G₂.noSignalingValue := by
  refine le_antisymm ((G₁.tensor G₂).noSignalingValue_le
    (mul_nonneg G₁.noSignalingValue_nonneg G₂.noSignalingValue_nonneg)
    (G₁.noSignalingWinProb_tensor_le G₂)) ?_
  rcases G₂.noSignalingValue_nonneg.eq_or_lt with h0 | h2pos
  · simpa only [← h0, mul_zero] using (G₁.tensor G₂).noSignalingValue_nonneg
  · refine (le_div_iff₀ h2pos).mp <| G₁.noSignalingValue_le
      (div_nonneg (G₁.tensor G₂).noSignalingValue_nonneg h2pos.le) fun S₁ =>
      (le_div_iff₀ h2pos).mpr ?_
    rcases (G₁.noSignalingWinProb_nonneg S₁).eq_or_lt with h10 | h1pos
    · simpa only [← h10, zero_mul] using (G₁.tensor G₂).noSignalingValue_nonneg
    · rw [mul_comm, ← le_div_iff₀ h1pos]
      refine G₂.noSignalingValue_le (div_nonneg (G₁.tensor G₂).noSignalingValue_nonneg h1pos.le)
        fun S₂ => (le_div_iff₀ h1pos).mpr ?_
      rw [mul_comm, ← G₁.noSignalingWinProb_tensor G₂ S₁ S₂]
      exact (G₁.tensor G₂).noSignalingWinProb_le_noSignalingValue (S₁.tensor S₂)

/-- Dummy-player game on player set `P` with constant question `q₀` that always accepts. -/
noncomputable def trivialGame (P : Type*) (Q₀ A₀ : Type*) (q₀ : Q₀) :
    KPlayerGame P (fun _ => Q₀) (fun _ => A₀) where
  questions := PMF.pure fun _ => q₀
  accepts _ _ := True

/-- Question law of `KPlayerGame.trivialGame`. -/
@[simp, scoped grind =]
theorem trivialGame_questions (P : Type*) (Q₀ A₀ : Type*) (q₀ : Q₀) :
    (trivialGame P Q₀ A₀ q₀).questions = PMF.pure fun _ => q₀ := by
  rw [trivialGame]

/-- Acceptance predicate of `KPlayerGame.trivialGame`. -/
@[simp, scoped grind =]
theorem trivialGame_accepts (P : Type*) (Q₀ A₀ : Type*) (q₀ : Q₀)
    (q : P → Q₀) (a : P → A₀) : (trivialGame P Q₀ A₀ q₀).accepts q a ↔ True := by
  rw [trivialGame]

/-- Any game whose acceptance predicate is tautological has no-signaling value `1` whenever answers
exist. -/
@[simp, scoped grind =]
theorem noSignalingValue_trivialGame (P : Type*) (Q₀ A₀ : Type*) [Nonempty A₀] (q₀ : Q₀) :
    (trivialGame P Q₀ A₀ q₀).noSignalingValue = 1 := by
  refine le_antisymm (trivialGame P Q₀ A₀ q₀).noSignalingValue_le_one ?_
  let f : P → Q₀ → A₀ := fun _ _ => Classical.arbitrary A₀
  have h1 : (trivialGame P Q₀ A₀ q₀).winProb f = 1 :=
    ((trivialGame P Q₀ A₀ q₀).winProb_eq_one_iff f).mpr fun _ _ => trivial
  exact h1 ▸ ((trivialGame P Q₀ A₀ q₀).winProb_le_value f).trans
    (trivialGame P Q₀ A₀ q₀).value_le_noSignalingValue

/-- Parallel repetition of `trivialGame` still has no-signaling value `1`. -/
@[simp, scoped grind =]
theorem noSignalingValue_pow_trivialGame (P : Type*) [Finite P] (Q₀ A₀ : Type*)
    [Finite Q₀] [Nonempty A₀] (q₀ : Q₀) (n : ℕ) :
    ((trivialGame P Q₀ A₀ q₀).pow n).noSignalingValue = 1 := by
  refine le_antisymm ((trivialGame P Q₀ A₀ q₀).pow n).noSignalingValue_le_one ?_
  let f : P → (Fin n → Q₀) → (Fin n → A₀) := fun _ _ _ => Classical.arbitrary A₀
  have h1 : ((trivialGame P Q₀ A₀ q₀).pow n).winProb f = 1 :=
    (((trivialGame P Q₀ A₀ q₀).pow n).winProb_eq_one_iff f).mpr fun _ _ =>
      ((trivialGame P Q₀ A₀ q₀).pow_accepts n _ _).mpr fun _ => trivial
  exact h1 ▸ (((trivialGame P Q₀ A₀ q₀).pow n).winProb_le_value f).trans
    ((trivialGame P Q₀ A₀ q₀).pow n).value_le_noSignalingValue

/-- **`m`-fold distributed repetition** ([Holmgren and Yang, ECCC TR18-121, Section 6.2,
Definition 6.3, p. 21][HolmgrenYang2019]): `m` independent disjoint copies of a game `G` with
deterministic acceptance and common question/answer alphabets `Q₀`, `A₀` across players, played in
parallel by `Fin m × P` players. -/
noncomputable def distributedPow {P : Type*} {Q₀ A₀ : Type*} [Finite P] [Finite Q₀]
    (G : KPlayerGame P (fun _ => Q₀) (fun _ => A₀)) (m : ℕ) :
    KPlayerGame (Fin m × P) (fun _ => Q₀) (fun _ => A₀) where
  questions := (Probability.PMF.pi fun _ : Fin m => G.questions).map fun q p => q p.1 p.2
  accepts q a := ∀ c : Fin m, G.accepts (fun i => q (c, i)) (fun i => a (c, i))

/-- Question law of `KPlayerGame.distributedPow`. -/
@[scoped grind =]
theorem distributedPow_questions {P : Type*} {Q₀ A₀ : Type*} [Finite P] [Finite Q₀]
    (G : KPlayerGame P (fun _ => Q₀) (fun _ => A₀)) (m : ℕ) :
    (G.distributedPow m).questions =
      (Probability.PMF.pi fun _ : Fin m => G.questions).map fun q p => q p.1 p.2 := by
  rw [distributedPow]

/-- Acceptance predicate of `KPlayerGame.distributedPow`. -/
@[simp]
theorem distributedPow_accepts {P : Type*} {Q₀ A₀ : Type*} [Finite P] [Finite Q₀]
    (G : KPlayerGame P (fun _ => Q₀) (fun _ => A₀)) (m : ℕ)
    (q : Fin m × P → Q₀) (a : Fin m × P → A₀) :
    (G.distributedPow m).accepts q a ↔
      ∀ c : Fin m, G.accepts (fun i => q (c, i)) (fun i => a (c, i)) := by
  rw [distributedPow]

/-- Distributed repetition commutes with parallel repetition. -/
theorem distributedPow_pow {P : Type*} {Q₀ A₀ : Type*} [Finite P] [Finite Q₀]
    (G : KPlayerGame P (fun _ => Q₀) (fun _ => A₀)) (m n : ℕ) :
    (G.distributedPow m).pow n = (G.pow n).distributedPow m := by
  have hq : ((G.distributedPow m).pow n).questions = ((G.pow n).distributedPow m).questions := by
    rw [pow_questions, distributedPow_questions, distributedPow_questions, pow_questions,
      Probability.PMF.pi_map, Probability.PMF.pi_map, PMF.map_comp, PMF.map_comp,
      ← Probability.PMF.pi_map_curry (fun _ : Fin n × Fin m => G.questions),
      ← Probability.PMF.pi_map_curry (fun _ : Fin m × Fin n => G.questions),
      ← Probability.PMF.pi_map_comp_equiv G.questions (Equiv.prodComm (Fin n) (Fin m)),
      PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  have ha : ((G.distributedPow m).pow n).accepts = ((G.pow n).distributedPow m).accepts := by
    funext x a
    simp only [pow_accepts, distributedPow_accepts]
    exact propext forall_comm
  exact KPlayerGame.ext hq ha

/-- **Holmgren-Yang Proposition 6.4** ([Holmgren and Yang, ECCC TR18-121, Section 6.2,
Proposition 6.4, pp. 21-23][HolmgrenYang2019]): exact full no-signaling value multiplicativity of
`m`-fold distributed repetition, `(G.distributedPow m).noSignalingValue = G.noSignalingValue ^ m`,
specialized to deterministic acceptance and common alphabets (with no computational bound). -/
@[simp, scoped grind =]
theorem noSignalingValue_distributedPow {P : Type*} {Q₀ A₀ : Type*} [Finite P] [Finite Q₀]
    (G : KPlayerGame P (fun _ => Q₀) (fun _ => A₀)) (m : ℕ) :
    (G.distributedPow m).noSignalingValue = G.noSignalingValue ^ m := by
  induction m with
  | zero =>
    refine le_antisymm (G.distributedPow 0).noSignalingValue_le_one ?_
    let f : Fin 0 × P → Q₀ → A₀ := fun p => Fin.elim0 p.1
    have h1 : (G.distributedPow 0).winProb f = 1 :=
      ((G.distributedPow 0).winProb_eq_one_iff f).mpr fun _ _ =>
        (G.distributedPow_accepts 0 _ _).mpr fun c => Fin.elim0 c
    simpa only [pow_zero] using h1 ▸ ((G.distributedPow 0).winProb_le_value f).trans
      (G.distributedPow 0).value_le_noSignalingValue
  | succ m ih =>
    let e : (Fin (m + 1) × P) ≃ (P ⊕ (Fin m × P)) :=
      { toFun := fun p => Fin.cases (.inl p.2) (fun j => .inr (j, p.2)) p.1
        invFun := Sum.elim (fun i => (0, i)) (fun p => (p.1.succ, p.2))
        left_inv := fun ⟨c, i⟩ => Fin.cases rfl (fun _ => rfl) c
        right_inv := fun x => by cases x <;> rfl }
    have hgame : G.distributedPow (m + 1) = (G.tensor (G.distributedPow m)).relabel e := by
      have hq : (G.distributedPow (m + 1)).questions =
          ((G.tensor (G.distributedPow m)).relabel e).questions := by
        rw [distributedPow_questions, relabel_questions, tensor_questions, distributedPow_questions,
          ← Probability.PMF.piFin_eq_pi, ← Probability.PMF.piFin_eq_pi, Probability.PMF.piFin,
          PMF.map_bind, PMF.map_bind]
        refine congrArg (PMF.bind G.questions) (funext fun q₀ => ?_)
        simp only [PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.map · _) (funext fun qs => funext fun ⟨c, i⟩ => ?_)
        refine Fin.cases ?_ (fun j => ?_) c <;> simp [e]
      have ha : (G.distributedPow (m + 1)).accepts =
          ((G.tensor (G.distributedPow m)).relabel e).accepts := by
        funext q a
        simp only [distributedPow_accepts, relabel_accepts, tensor_accepts, Fin.forall_fin_succ]
        refine propext (and_congr ?_ (forall_congr' fun j => ?_))
        · exact iff_of_eq (congrArg₂ G.accepts
            (funext fun i => by simp [Equiv.piCongrLeft_apply, e])
            (funext fun i => by simp [Equiv.piCongrLeft_apply, e]))
        · exact iff_of_eq (congrArg₂ G.accepts
            (funext fun i => by simp [Equiv.piCongrLeft_apply, e])
            (funext fun i => by simp [Equiv.piCongrLeft_apply, e]))
      exact KPlayerGame.ext hq ha
    rw [hgame, noSignalingValue_relabel, noSignalingValue_tensor, ih, pow_succ']

/-- Parallel repetition of a distributed repetition has no-signaling value
`(G.pow n).noSignalingValue ^ m`. -/
@[simp, scoped grind =]
theorem noSignalingValue_pow_distributedPow {P : Type*} {Q₀ A₀ : Type*} [Finite P] [Finite Q₀]
    (G : KPlayerGame P (fun _ => Q₀) (fun _ => A₀)) (m n : ℕ) :
    ((G.distributedPow m).pow n).noSignalingValue = (G.pow n).noSignalingValue ^ m := by
  rw [distributedPow_pow, noSignalingValue_distributedPow]

end StructuralNS

/-! ### Holmgren-Yang Proposition 4.1: `antiCorrelationGame k` separation -/

section AntiCorrelationProp41

/-- Uniform-permutation answer distribution on the `n + 1` players receiving `true`. -/
private noncomputable def antiCorrAns {n : ℕ} (ℓ : Fin (n + 2)) :
    PMF (Fin (n + 2) → Fin (n + 1)) :=
  (Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (n + 1)))).map fun σ i =>
    if hi : i ∈ ({ℓ}ᶜ : Finset (Fin (n + 2))) then
      σ ((Fin.succAboveOrderIso ℓ).symm ⟨i, hi⟩)
    else 0

/-- Answer kernel for `antiCorrelationHonestRefereeStrategy`. -/
private noncomputable def antiCorrHonestAns :
    (k : ℕ) → 2 ≤ k → (Fin k → Bool) → PMF (Fin k → Fin (k - 1))
  | n + 2, _, q =>
    open scoped Classical in
    if h : ∃ ℓ : Fin (n + 2), q = antiCorrelationQuestion ℓ then antiCorrAns h.choose
    else PMF.pure fun _ => (0 : Fin (n + 1))

/-- Honest-referee no-signaling proof for `antiCorrelationHonestRefereeStrategy`. -/
private theorem antiCorrelationHonestRefereeStrategy_noSignaling (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (S : Set (Fin k)) (q₁ q₂ : Fin k → Bool)
    (hq₁ : q₁ ∈ (antiCorrelationGame k).questions.support)
    (hq₂ : q₂ ∈ (antiCorrelationGame k).questions.support) (hS : ∀ i ∈ S, q₁ i = q₂ i) :
    ((antiCorrHonestAns k hk q₁).map fun a (i : S) => a i.val) =
      ((antiCorrHonestAns k hk q₂).map fun a (i : S) => a i.val) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨ℓ₁, rfl⟩ := (mem_support_antiCorrelationGame_iff (n + 2) q₁).mp hq₁
  obtain ⟨ℓ₂, rfl⟩ := (mem_support_antiCorrelationGame_iff (n + 2) q₂).mp hq₂
  have h1 : ∃ ℓ : Fin (n + 2), antiCorrelationQuestion ℓ₁ = antiCorrelationQuestion ℓ := ⟨ℓ₁, rfl⟩
  have h2 : ∃ ℓ : Fin (n + 2), antiCorrelationQuestion ℓ₂ = antiCorrelationQuestion ℓ := ⟨ℓ₂, rfl⟩
  have hc₁ : h1.choose = ℓ₁ := (antiCorrelationQuestion_injective h1.choose_spec).symm
  have hc₂ : h2.choose = ℓ₂ := (antiCorrelationQuestion_injective h2.choose_spec).symm
  rcases eq_or_ne ℓ₁ ℓ₂ with rfl | hne
  · rfl
  · have hnot₁ (i : Fin (n + 2)) (hi : i ∈ S) : i ∈ ({ℓ₁}ᶜ : Finset (Fin (n + 2))) := by
      refine Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun heq => ?_)
      simpa [heq, antiCorrelationQuestion_apply, hne] using hS i hi
    have hnot₂ (i : Fin (n + 2)) (hi : i ∈ S) : i ∈ ({ℓ₂}ᶜ : Finset (Fin (n + 2))) := by
      refine Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun heq => ?_)
      simpa [heq, antiCorrelationQuestion_apply, hne.symm] using hS i hi
    let e₁ := (Fin.succAboveOrderIso ℓ₁).symm
    let e₂ := (Fin.succAboveOrderIso ℓ₂).symm
    let S₁ : Finset (Fin (n + 1)) := Finset.univ.filter fun x => (e₁.symm x).val ∈ S
    let S₂ : Finset (Fin (n + 1)) := Finset.univ.filter fun x => (e₂.symm x).val ∈ S
    let fS : {x : Fin (n + 1) // x ∈ S₁} ≃ {x : Fin (n + 1) // x ∈ S₂} :=
      { toFun := fun ⟨x, hx⟩ => ⟨e₂ ⟨(e₁.symm x).val, hnot₂ _ (Finset.mem_filter.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hx).2]⟩⟩
        invFun := fun ⟨y, hy⟩ => ⟨e₁ ⟨(e₂.symm y).val, hnot₁ _ (Finset.mem_filter.mp hy).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hy).2]⟩⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨_, _⟩ => Subtype.ext (by simp) }
    let fC : {x : Fin (n + 1) // x ∉ S₁} ≃ {x : Fin (n + 1) // x ∉ S₂} :=
      Fintype.equivOfCardEq (by
        simp [Fintype.card_subtype_compl,
          show S₁.card = S₂.card by simpa using Fintype.card_congr fS])
    let τ : Equiv.Perm (Fin (n + 1)) :=
      (Equiv.sumCompl (· ∈ S₁)).symm.trans
        ((Equiv.sumCongr fS fC).trans (Equiv.sumCompl (· ∈ S₂)))
    have hτ (i : Fin (n + 2)) (hi : i ∈ S) : τ (e₁ ⟨i, hnot₁ i hi⟩) = e₂ ⟨i, hnot₂ i hi⟩ := by
      have hmem : e₁ ⟨i, hnot₁ i hi⟩ ∈ S₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩
      simp [τ, Equiv.sumCompl_symm_apply_of_pos hmem, fS]
    simp only [antiCorrHonestAns, h1, h2, ↓reduceDIte]
    rw [hc₁, hc₂]
    simp only [antiCorrAns, PMF.map_comp]
    conv_lhs =>
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulRight τ), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun σ => funext fun ⟨i, hi⟩ => ?_)
    simp only [Function.comp_apply, Equiv.coe_mulRight, eq_true (hnot₁ i hi),
      eq_true (hnot₂ i hi), ↓reduceDIte]
    exact congrArg σ (hτ i hi)

/-- Perfect honest-referee no-signaling strategy for `antiCorrelationGame k` (`k ≥ 2`): on the
supported query omitting player `ℓ`, draws a uniform bijection from the `k - 1` active players
receiving `true` onto `Fin (k - 1)` and fixes the omitted player `ℓ`'s unused answer to `0`
(preserving value because `antiCorrelationGame` never inspects player `ℓ`'s answer)
([Holmgren and Yang, ECCC TR18-121, Section 4, Proposition 4.1, pp. 10-11][HolmgrenYang2019]). -/
noncomputable def antiCorrelationHonestRefereeStrategy (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    HonestRefereeNoSignalingStrategy (antiCorrelationGame k) where
  answers := antiCorrHonestAns k hk
  noSignaling := antiCorrelationHonestRefereeStrategy_noSignaling k hk

/-- Pointwise evaluation of `antiCorrelationHonestRefereeStrategy` on supported queries. -/
@[simp]
theorem antiCorrelationHonestRefereeStrategy_answers (n : ℕ) (ℓ : Fin (n + 2)) :
    (antiCorrelationHonestRefereeStrategy (n + 2) (by omega)).answers (antiCorrelationQuestion ℓ) =
      (Probability.PMF.uniformOfFintype (Equiv.Perm (Fin (n + 1)))).map fun σ i =>
        if hi : i ∈ ({ℓ}ᶜ : Finset (Fin (n + 2))) then
          σ ((Fin.succAboveOrderIso ℓ).symm ⟨i, hi⟩)
        else 0 := by
  classical
  have h : ∃ ℓ' : Fin (n + 2), antiCorrelationQuestion ℓ = antiCorrelationQuestion ℓ' := ⟨ℓ, rfl⟩
  have hc : h.choose = ℓ := (antiCorrelationQuestion_injective h.choose_spec).symm
  dsimp only [antiCorrelationHonestRefereeStrategy, antiCorrHonestAns]
  rw [dite_eq_left_of_eq_true (eq_true h), hc]
  rfl

/-- **Holmgren-Yang Proposition 4.1 (honest-referee value)** ([Holmgren and Yang, ECCC TR18-121,
Section 4, Proposition 4.1, pp. 10-11][HolmgrenYang2019]): for every `k ≥ 2`,
`(antiCorrelationGame k).honestRefereeNSValue = 1` (constraining supported queries; `k = 2` extends
the source's `k ≥ 3` statement). -/
@[simp, scoped grind =]
theorem honestRefereeNSValue_antiCorrelationGame (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    (antiCorrelationGame k).honestRefereeNSValue = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine le_antisymm (antiCorrelationGame (n + 2)).honestRefereeNSValue_le_one ?_
  have h1 : (antiCorrelationGame (n + 2)).honestRefereeNSWinProb
      (antiCorrelationHonestRefereeStrategy (n + 2) hk) = 1 := by
    rw [honestRefereeNSWinProb_eq, answersWinProb_eq, ENNReal.toReal_eq_one_iff,
      PMF.toOuterMeasure_apply_eq_one_iff]
    rintro ⟨q, a⟩ hqa
    obtain ⟨q', hq', ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp hqa
    obtain ⟨ℓ, rfl⟩ := (mem_support_antiCorrelationGame_iff (n + 2) q').mp hq'
    rw [antiCorrelationHonestRefereeStrategy_answers, PMF.mem_support_map_iff] at ha
    obtain ⟨a', ha', hpair⟩ := ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨σ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha'
    rw [Set.mem_ofPred_eq, antiCorrelationGame_accepts]
    intro i j hij hi hj
    simp only [antiCorrelationQuestion_apply, decide_eq_true_eq] at hi hj
    have hi' : i ∈ ({ℓ}ᶜ : Finset (Fin (n + 2))) :=
      Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hi)
    have hj' : j ∈ ({ℓ}ᶜ : Finset (Fin (n + 2))) :=
      Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hj)
    simp only [eq_true hi', eq_true hj', ↓reduceDIte]
    intro hEq
    exact hij (congrArg Subtype.val ((Fin.succAboveOrderIso ℓ).symm.injective (σ.injective hEq)))
  exact h1 ▸ (antiCorrelationGame (n + 2)).honestRefereeNSWinProb_le_honestRefereeNSValue _

/-- **Holmgren-Yang Proposition 4.1 (sub-no-signaling value)** ([Holmgren and Yang, ECCC TR18-121,
Section 3 Proposition 3.6 and Section 4 Proposition 4.1, pp. 10-11][HolmgrenYang2019]): for every
`k ≥ 2`, `(antiCorrelationGame k).subNoSignalingValue = 1` (sub-probability answer weights with
coalition majorants; `k = 2` extends the source's `k ≥ 3` statement). -/
@[simp, scoped grind =]
theorem subNoSignalingValue_antiCorrelationGame (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    (antiCorrelationGame k).subNoSignalingValue = 1 :=
  le_antisymm (antiCorrelationGame k).subNoSignalingValue_le_one
    (honestRefereeNSValue_antiCorrelationGame k hk ▸
      (antiCorrelationGame k).honestRefereeNSValue_le_subNoSignalingValue)

/-- **Holmgren-Yang Proposition 4.1 (no-signaling upper bound)** ([Holmgren and Yang, ECCC
TR18-121, Section 4, Proposition 4.1, p. 11][HolmgrenYang2019]): by comparing every supported
query against the all-`true` query under full no-signaling (all queries constrained, no
computational bound) and applying the pigeonhole principle on `Fin k → Fin (k - 1)`, every full
no-signaling strategy wins `antiCorrelationGame k` with probability at most `2 / k`. -/
theorem noSignalingWinProb_antiCorrelationGame_le (k : ℕ) [NeZero k]
    (S : KPlayerNoSignalingStrategy (Fin k) (fun _ => Bool) (fun _ => Fin (k - 1))) :
    (antiCorrelationGame k).noSignalingWinProb S ≤ 2 / (k : ℝ) := by
  classical
  let qAll : Fin k → Bool := fun _ => true
  have hmarg (ℓ : Fin k) :
      ((S.answers (antiCorrelationQuestion ℓ)).toOuterMeasure
        {a | (antiCorrelationGame k).accepts (antiCorrelationQuestion ℓ) a}).toReal =
      ((S.answers qAll).toOuterMeasure
        {a | (antiCorrelationGame k).accepts (antiCorrelationQuestion ℓ) a}).toReal := by
    let T : Set (Fin k) := {i | i ≠ ℓ}
    let E : Set (∀ i : T, Fin (k - 1)) := {b | ∀ i j : T, i ≠ j → b i ≠ b j}
    have hpre : (fun a (i : T) => a i.val) ⁻¹' E =
        {a | (antiCorrelationGame k).accepts (antiCorrelationQuestion ℓ) a} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, antiCorrelationGame_accepts,
        antiCorrelationQuestion_apply, decide_eq_true_eq, E]
      exact ⟨fun h i j hij hi hj => h ⟨i, hi⟩ ⟨j, hj⟩ (fun hEq => hij (congrArg Subtype.val hEq)),
        fun h ⟨i, hi⟩ ⟨j, hj⟩ hij => h i j (fun hEq => hij (Subtype.ext hEq)) hi hj⟩
    have hT := (isNoSignaling_iff S.answers).mp S.noSignaling T (antiCorrelationQuestion ℓ) qAll
      fun i hi => by simp [antiCorrelationQuestion_apply, show i ≠ ℓ from hi, qAll]
    rw [← hpre, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply, hT]
  have hpigeon (a : Fin k → Fin (k - 1)) :
      (Finset.univ.filter fun ℓ : Fin k =>
        (antiCorrelationGame k).accepts (antiCorrelationQuestion ℓ) a).card ≤ 2 := by
    have hpos := NeZero.pos k
    obtain ⟨i₀, j₀, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt a
      (by simpa only [Fintype.card_fin] using (by omega : k - 1 < k))
    refine (Finset.card_le_card (t := {i₀, j₀}) fun ℓ hℓ => ?_).trans Finset.card_le_two
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, antiCorrelationGame_accepts] at hℓ
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hℓ i₀ j₀ hne (by simp [Ne.symm hnot.1]) (by simp [Ne.symm hnot.2]) heq
  rw [noSignalingWinProb_eq, answersWinProb_eq, antiCorrelationGame_questions, PMF.bind_map,
    Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  have hsum : ∑ ℓ : Fin k, (Probability.PMF.uniformOfFintype (Fin k) ℓ).toReal *
      (((S.answers (antiCorrelationQuestion ℓ)).map (antiCorrelationQuestion ℓ, ·)).toOuterMeasure
        {qa | (antiCorrelationGame k).accepts qa.1 qa.2}).toReal =
      (k : ℝ)⁻¹ * ∑ a : Fin k → Fin (k - 1), (S.answers qAll a).toReal *
        ((Finset.univ.filter fun ℓ : Fin k =>
          (antiCorrelationGame k).accepts (antiCorrelationQuestion ℓ) a).card : ℝ) := by
    simp_rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum, PMF.toOuterMeasure_map_apply,
      show ∀ ℓ, (fun a => (antiCorrelationQuestion ℓ, a)) ⁻¹'
        {qa | (antiCorrelationGame k).accepts qa.1 qa.2} =
        {a | (antiCorrelationGame k).accepts (antiCorrelationQuestion ℓ) a} from fun _ => rfl,
      hmarg, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by simp [Finset.sum_ite, mul_comm])
  dsimp only [Function.comp_def]
  rw [hsum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (by exact_mod_cast hpigeon a : (_ : ℝ) ≤ 2) ENNReal.toReal_nonneg) (by positivity)).trans_eq ?_
  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal]
  ring

/-- **Exact no-signaling value of `antiCorrelationGame k`** (`k ≥ 2`):
`(antiCorrelationGame k).noSignalingValue = 2 / k`. Proposition 4.1
([Holmgren and Yang, ECCC TR18-121, Section 4, pp. 10-11][HolmgrenYang2019]) proves the upper bound
`≤ 2 / k` for `k ≥ 3`; exact equality and `k = 2` are Lean extensions combining that upper bound
with the existing classical lower bound `value_antiCorrelationGame`. -/
theorem noSignalingValue_antiCorrelationGame (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    (antiCorrelationGame k).noSignalingValue = 2 / (k : ℝ) :=
  le_antisymm
    ((antiCorrelationGame k).noSignalingValue_le (by positivity)
      (noSignalingWinProb_antiCorrelationGame_le k))
    (value_antiCorrelationGame k hk ▸ (antiCorrelationGame k).value_le_noSignalingValue)

/-- **Holmgren-Yang Proposition 4.1 (strict separation)** ([Holmgren and Yang, ECCC TR18-121,
Section 4, Proposition 4.1, pp. 10-11][HolmgrenYang2019]): for every `k ≥ 3`,
`(antiCorrelationGame k).noSignalingValue < 1` while `honestRefereeNSValue = 1`. -/
theorem noSignalingValue_antiCorrelationGame_lt_one (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    (antiCorrelationGame k).noSignalingValue < 1 := by
  rw [noSignalingValue_antiCorrelationGame k (by omega), div_lt_one (by positivity)]
  exact_mod_cast (by omega : 2 < k)

/-- Exact no-signaling value of the three-player anti-correlation game is `2 / 3`. -/
@[simp, scoped grind =]
theorem noSignalingValue_antiCorrelationGame_three :
    (antiCorrelationGame 3).noSignalingValue = 2 / 3 := by
  simpa using noSignalingValue_antiCorrelationGame 3 (by omega)

end AntiCorrelationProp41

/-! ### Explicit `3`-player honest-referee extension (Holmgren-Yang Section 1.2.1) -/

section ThreePlayerExtension

/-- Pack three dependent answers into a `Fin 3`-indexed answer tuple. -/
private def fin3Tuple {A : Fin 3 → Type w} (a0 : A 0) (a1 : A 1) (a2 : A 2) : ∀ i : Fin 3, A i
  | 0 => a0
  | 1 => a1
  | 2 => a2

/-- Extract the two non-`i` coordinates `(f (i + 1), f (i + 2))` of a `Fin 3`-indexed tuple. -/
private def pairOf {F : Fin 3 → Type*} (i : Fin 3) (f : ∀ j : Fin 3, F j) :
    F (i + 1) × F (i + 2) :=
  (f (i + 1), f (i + 2))

/-- For `Fin 3`, two distributions have equal `{j | j ≠ i}`-marginals iff they have equal
`pairOf i`-marginals. -/
private theorem map_ne_eq_of_map_pairOf {F : Fin 3 → Type*} (i : Fin 3)
    {μ₁ μ₂ : PMF (∀ j : Fin 3, F j)} (h : μ₁.map (pairOf i) = μ₂.map (pairOf i)) :
    μ₁.map (fun a (j : {j : Fin 3 // j ≠ i}) => a j.val) =
      μ₂.map (fun a (j : {j : Fin 3 // j ≠ i}) => a j.val) := by
  let recPair : F (i + 1) × F (i + 2) → ∀ j : {j : Fin 3 // j ≠ i}, F j.val := fun p ⟨j, hj⟩ =>
    if h1 : j = i + 1 then h1 ▸ p.1
    else if h2 : j = i + 2 then h2 ▸ p.2
    else absurd (by fin_cases i <;> fin_cases j <;> simp_all) hj
  have hfac (μ : PMF (∀ j : Fin 3, F j)) :
      μ.map (fun a (j : {j : Fin 3 // j ≠ i}) => a j.val) = (μ.map (pairOf i)).map recPair := by
    rw [PMF.map_comp]
    refine congrArg (PMF.map · μ) (funext fun a => funext fun ⟨j, hj⟩ => ?_)
    fin_cases i <;> fin_cases j <;> simp [recPair, pairOf] at hj ⊢
  rw [hfac μ₁, hfac μ₂, h]

/-- Consistent single-player and pairwise marginal families extending an honest-referee
no-signaling strategy `H` on a `3`-player game to all question pairs. -/
private theorem exists_consistent_marginals_three {Q : Fin 3 → Type v} {A : Fin 3 → Type w}
    (G : KPlayerGame (Fin 3) Q A) (H : HonestRefereeNoSignalingStrategy G) :
    ∃ (μ₁ : ∀ i : Fin 3, Q i → PMF (A i))
      (μ₂ : ∀ i : Fin 3, Q (i + 1) → Q (i + 2) → PMF (A (i + 1) × A (i + 2))),
      (∀ (i : Fin 3) {q : ∀ j : Fin 3, Q j}, q ∈ G.questions.support →
        μ₂ i (q (i + 1)) (q (i + 2)) = (H.answers q).map fun a => (a (i + 1), a (i + 2))) ∧
      (∀ (i : Fin 3) (x₁ : Q (i + 1)) (x₂ : Q (i + 2)),
        (μ₂ i x₁ x₂).map Prod.fst = μ₁ (i + 1) x₁) ∧
      (∀ (i : Fin 3) (x₁ : Q (i + 1)) (x₂ : Q (i + 2)),
        (μ₂ i x₁ x₂).map Prod.snd = μ₁ (i + 2) x₂) := by
  classical
  let a₀ := (H.answers G.questions.support_nonempty.choose).support_nonempty.choose
  let μ₁ (i : Fin 3) (x : Q i) : PMF (A i) :=
    if h : ∃ q ∈ G.questions.support, q i = x then (H.answers h.choose).map (· i)
    else PMF.pure (a₀ i)
  have hμ₁ (i : Fin 3) {q : ∀ j : Fin 3, Q j} (hq : q ∈ G.questions.support) :
      μ₁ i (q i) = (H.answers q).map (· i) := by
    have hex : ∃ q' ∈ G.questions.support, q' i = q i := ⟨q, hq, rfl⟩
    have hns := H.noSignaling {i} hex.choose q hex.choose_spec.1 hq fun j hj =>
      Set.mem_singleton_iff.mp hj ▸ hex.choose_spec.2
    simpa only [μ₁, hex, ↓reduceDIte, PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun b : ∀ j : ({i} : Set (Fin 3)), A j.val => b ⟨i, rfl⟩) hns
  let μ₂ (i : Fin 3) (x₁ : Q (i + 1)) (x₂ : Q (i + 2)) : PMF (A (i + 1) × A (i + 2)) :=
    if h : ∃ q ∈ G.questions.support, q (i + 1) = x₁ ∧ q (i + 2) = x₂ then
      (H.answers h.choose).map fun a => (a (i + 1), a (i + 2))
    else (μ₁ (i + 1) x₁).bind fun b₁ => (μ₁ (i + 2) x₂).map (b₁, ·)
  refine ⟨μ₁, μ₂, fun i {q} hq => ?_, fun i x₁ x₂ => ?_, fun i x₁ x₂ => ?_⟩
  · have hex : ∃ q' ∈ G.questions.support, q' (i + 1) = q (i + 1) ∧ q' (i + 2) = q (i + 2) :=
      ⟨q, hq, rfl, rfl⟩
    have hns := H.noSignaling {i + 1, i + 2} hex.choose q hex.choose_spec.1 hq fun j hj =>
      hj.elim (fun h => h ▸ hex.choose_spec.2.1) (fun h => h ▸ hex.choose_spec.2.2)
    simpa only [μ₂, hex, ↓reduceDIte, PMF.map_comp, Function.comp_def] using congrArg (PMF.map
      fun b : ∀ j : ({i + 1, i + 2} : Set (Fin 3)), A j.val =>
        (b ⟨i + 1, Or.inl rfl⟩, b ⟨i + 2, Or.inr rfl⟩)) hns
  · dsimp only [μ₂]
    split_ifs with hex
    · simpa only [← hex.choose_spec.2.1, PMF.map_comp, Function.comp_def] using
        (hμ₁ (i + 1) hex.choose_spec.1).symm
    · exact Cslib.Probability.PMF.map_fst_bind_pair _ _
  · dsimp only [μ₂]
    split_ifs with hex
    · simpa only [← hex.choose_spec.2.2, PMF.map_comp, Function.comp_def] using
        (hμ₁ (i + 2) hex.choose_spec.1).symm
    · simp only [Cslib.Probability.PMF.map_snd_bind_pair, PMF.bind_const]

/-- Product law from pairing an independent draw `ν` with the first marginal of `μ`. -/
private theorem bind_map_right_fst {α β γ : Type*} {μ : PMF (α × β)} {ν₁ : PMF α} (ν : PMF γ)
    (h : μ.map Prod.fst = ν₁) :
    (μ.bind fun ab => ν.map fun c => (c, ab.1)) = ν.bind fun c => ν₁.map (c, ·) := by
  rw [← h]
  simp only [PMF.map]
  rw [PMF.bind_comm]
  simp only [PMF.bind_bind, Function.comp_def, PMF.pure_bind]

/-- Product law from pairing the second marginal of `μ` with an independent draw `ν`. -/
private theorem bind_map_snd_left {α β γ : Type*} {μ : PMF (α × β)} {ν₂ : PMF β} (ν : PMF γ)
    (h : μ.map Prod.snd = ν₂) :
    (μ.bind fun ab => ν.map fun c => (ab.2, c)) = ν₂.bind fun b => ν.map (b, ·) := by
  rw [← h, PMF.bind_map]
  rfl

/-- **Holmgren-Yang Section 1.2.1 explicit `3`-player extension** ([Holmgren and Yang, ECCC
TR18-121, Section 1.2.1, pp. 4-6][HolmgrenYang2019]): every honest-referee no-signaling strategy `H`
(constrained on supported queries) for a `3`-player game with deterministic acceptance extends to a
full no-signaling strategy (constrained on all queries, no computational bound) with winning
probability at least `(1 / 3) * G.honestRefereeNSWinProb H`. Specialized here to the value
inequality for deterministic acceptance; the source proves pointwise domination in finite games
with `[0, 1]`-valued payoffs. -/
theorem exists_noSignaling_extension_three {Q : Fin 3 → Type v} {A : Fin 3 → Type w}
    (G : KPlayerGame (Fin 3) Q A) (H : HonestRefereeNoSignalingStrategy G) :
    ∃ S : KPlayerNoSignalingStrategy (Fin 3) Q A,
      (1 / 3 : ℝ) * G.honestRefereeNSWinProb H ≤ G.noSignalingWinProb S := by
  classical
  obtain ⟨μ₁, μ₂, hμ₂, hμ₂_fst, hμ₂_snd⟩ := G.exists_consistent_marginals_three H
  let ans (q : ∀ j : Fin 3, Q j) : PMF (∀ j : Fin 3, A j) :=
    (Probability.PMF.uniformOfFintype (Fin 3)).bind fun b =>
      if q ∈ G.questions.support then if b = 0 then H.answers q else (μ₁ 0 (q 0)).bind fun a0 =>
        (μ₁ 1 (q 1)).bind fun a1 => (μ₁ 2 (q 2)).map (fin3Tuple a0 a1 ·)
      else match b with
        | 0 => (μ₂ 2 (q 0) (q 1)).bind fun ab => (μ₁ 2 (q 2)).map (fin3Tuple ab.1 ab.2 ·)
        | 1 => (μ₂ 1 (q 2) (q 0)).bind fun ca => (μ₁ 1 (q 1)).map fun a1 => fin3Tuple ca.2 a1 ca.1
        | 2 => (μ₂ 0 (q 1) (q 2)).bind fun bc => (μ₁ 0 (q 0)).map fun a0 => fin3Tuple a0 bc.1 bc.2
  have hmarg (i : Fin 3) (q : ∀ j : Fin 3, Q j) :
      (ans q).map (pairOf i) = (Probability.PMF.uniformOfFintype (Fin 3)).bind fun b =>
        if b = 0 then μ₂ i (q (i + 1)) (q (i + 2))
        else (μ₁ (i + 1) (q (i + 1))).bind fun b₁ => (μ₁ (i + 2) (q (i + 2))).map (b₁, ·) := by
    by_cases hqs : q ∈ G.questions.support
    · simp only [ans, hqs, ↓reduceIte, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      split_ifs with hb
      · exact (hμ₂ i hqs).symm
      · rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp only [pairOf, PMF.map_bind, PMF.map_comp, Function.comp_def, fin3Tuple,
            Fin.reduceAdd]
        · exact PMF.bind_const _ _
        · rw [PMF.bind_comm (μ₁ 0 (q 0)) (μ₁ 1 (q 1)), PMF.bind_const]
          exact PMF.bind_comm _ _ _
        · exact congrArg (PMF.bind _) (funext fun a0 =>
            congrArg (PMF.bind _) (funext fun a1 => PMF.map_const _ (a0, a1)))
    · simp only [ans, hqs, ↓reduceIte, PMF.map_bind]
      rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (match i with
        | 0 => Equiv.swap (0 : Fin 3) 2 | 1 => Equiv.swap 0 1 | 2 => Equiv.refl _)]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases b <;> decide : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
        simp only [pairOf, fin3Tuple, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.refl_apply, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
          show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide, Fin.reduceEq, Fin.reduceAdd, ↓reduceIte,
          PMF.map_bind, PMF.map_comp, Function.comp_def] <;>
        first
        | exact (Cslib.Probability.PMF.bind_map_const _ _ id).trans (PMF.map_id _)
        | exact bind_map_right_fst _ (hμ₂_fst _ _ _)
        | exact bind_map_snd_left _ (hμ₂_snd _ _ _)
  refine ⟨KPlayerNoSignalingStrategy.ofSingleUpdate ans <| (isSingleUpdateNoSignaling_iff ans).mpr
    fun i q x' => map_ne_eq_of_map_pairOf i <| by
      rw [hmarg i q, hmarg i (Function.update q i x'),
        Function.update_of_ne (by fin_cases i <;> decide : i + 1 ≠ i),
        Function.update_of_ne (by fin_cases i <;> decide : i + 2 ≠ i)], ?_⟩
  rw [noSignalingWinProb_eq, honestRefereeNSWinProb_eq, answersWinProb_eq, answersWinProb_eq,
    KPlayerNoSignalingStrategy.ofSingleUpdate_answers,
    ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun q => if hqs : q ∈ G.questions.support then by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (by
        simp only [ans, hqs, ↓reduceIte, PMF.map_bind, PMF.toOuterMeasure_bind_apply]
        exact (le_tsum (f := fun b : Fin 3 => Probability.PMF.uniformOfFintype (Fin 3) b * _) 0
          ).trans_eq' (by simp [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin])) bot_le
    else by simp [(PMF.apply_eq_zero_iff G.questions q).mpr hqs])

/-- **Holmgren-Yang Section 1.2.1 value inequality** ([Holmgren and Yang, ECCC TR18-121,
Section 1.2.1, pp. 4-6][HolmgrenYang2019]): for every `3`-player game `G` with deterministic
acceptance, `(1 / 3) * G.honestRefereeNSValue ≤ G.noSignalingValue` (specialized to deterministic
acceptance; the source proves pointwise domination in finite games with `[0, 1]`-valued payoffs). -/
theorem one_third_mul_honestRefereeNSValue_le_noSignalingValue {Q : Fin 3 → Type v}
    {A : Fin 3 → Type w} (G : KPlayerGame (Fin 3) Q A) :
    (1 / 3 : ℝ) * G.honestRefereeNSValue ≤ G.noSignalingValue := by
  have h : G.honestRefereeNSValue ≤ 3 * G.noSignalingValue :=
    G.honestRefereeNSValue_le (by linarith [G.noSignalingValue_nonneg]) fun H => by
      obtain ⟨S, hS⟩ := G.exists_noSignaling_extension_three H
      linarith [G.noSignalingWinProb_le_noSignalingValue S]
  linarith

/-- Immediate corollary of Section 1.2.1 + Proposition 3.5 + Proposition 4.1:
`1 / 3 ≤ ((antiCorrelationGame 3).pow n).noSignalingValue` for every `n : ℕ`. -/
theorem one_third_le_noSignalingValue_pow_antiCorrelationGame_three (n : ℕ) :
    (1 / 3 : ℝ) ≤ ((antiCorrelationGame 3).pow n).noSignalingValue := by
  have h1 : (1 : ℝ) ≤ ((antiCorrelationGame 3).pow n).honestRefereeNSValue := by
    simpa only [honestRefereeNSValue_antiCorrelationGame 3 (by omega), one_pow] using
      (antiCorrelationGame 3).pow_honestRefereeNSValue_le_honestRefereeNSValue_pow n
  linarith [((antiCorrelationGame 3).pow n).one_third_mul_honestRefereeNSValue_le_noSignalingValue]

end ThreePlayerExtension

/-! ### Holmgren-Yang Proposition 6.1 and Construction 6.2 (`(antiCorrelationGame 3).pow n`) -/

section Construction62

/-- Two-player single-round anti-correlated distribution (`(u, 1 - u)` if both questions are `true`,
independent uniform otherwise). -/
private noncomputable def pairAnti (b₁ b₂ : Bool) : PMF (Fin 2 × Fin 2) :=
  (Probability.PMF.uniformOfFintype (Fin 2 × Fin 2)).map fun uv =>
    (uv.1, if b₁ && b₂ then 1 - uv.1 else uv.2)

/-- Two-player single-round equal distribution (`(u, u)` if both questions are `true`, independent
uniform otherwise). -/
private noncomputable def pairEq (b₁ b₂ : Bool) : PMF (Fin 2 × Fin 2) :=
  (Probability.PMF.uniformOfFintype (Fin 2 × Fin 2)).map fun uv =>
    (uv.1, if b₁ && b₂ then uv.1 else uv.2)

/-- Single-round `3`-player kernel for Construction 6.2
([Holmgren and Yang, ECCC TR18-121, Section 6.1, pp. 20-21][HolmgrenYang2019]): given the shared
random tag `b : Fin 3`, draws fresh uniform randomness within the round for every query (including
off-support inputs), running the player-`b` pivot kernel when `allTrue = true` and the correlated
(`b = 0`) or anti-correlated (`b ≠ 0`) kernel when `allTrue = false`. -/
noncomputable def antiCorrelationThreeRound (allTrue : Bool) (b : Fin 3) (q : Fin 3 → Bool) :
    PMF (Fin 3 → Fin 2) :=
  (Probability.PMF.uniformOfFintype (Fin 2 × Fin 2 × Fin 2)).map fun ⟨u, v, w⟩ =>
    if allTrue then
      let f : Fin 3 → Fin 2 := ![u, if q b && q (b + 1) then 1 - u else v,
        if q b && q (b + 2) then 1 - u else if q (b + 1) && q (b + 2) then v else w]
      fun i => f (i - b)
    else
      let flip (x : Fin 2) : Fin 2 := if b = 0 then x else 1 - x
      if q 0 && q 1 then ![u, flip u, w]
      else if q 0 && q 2 then ![u, v, flip u]
      else if q 1 && q 2 then ![u, v, flip v]
      else ![u, v, w]

/-- Unfolding equation for `KPlayerGame.antiCorrelationThreeRound`. -/
@[scoped grind =]
theorem antiCorrelationThreeRound_eq (allTrue : Bool) (b : Fin 3) (q : Fin 3 → Bool) :
    antiCorrelationThreeRound allTrue b q =
      (Probability.PMF.uniformOfFintype (Fin 2 × Fin 2 × Fin 2)).map fun ⟨u, v, w⟩ =>
        if allTrue then
          let f : Fin 3 → Fin 2 := ![u, if q b && q (b + 1) then 1 - u else v,
            if q b && q (b + 2) then 1 - u else if q (b + 1) && q (b + 2) then v else w]
          fun i => f (i - b)
        else
          let flip (x : Fin 2) : Fin 2 := if b = 0 then x else 1 - x
          if q 0 && q 1 then ![u, flip u, w]
          else if q 0 && q 2 then ![u, v, flip u]
          else if q 1 && q 2 then ![u, v, flip v]
          else ![u, v, w] := by
  rw [antiCorrelationThreeRound]

/-- Single-round `pairOf i` marginals of `antiCorrelationThreeRound` in both regimes. -/
private theorem antiCorrelationThreeRound_marginals (i b : Fin 3) (q : Fin 3 → Bool) :
    ((antiCorrelationThreeRound true (i + b) q).map (pairOf i) =
      if b = 0 then pairEq (q (i + 1)) (q (i + 2)) else pairAnti (q (i + 1)) (q (i + 2))) ∧
    ((q 0 && q 1 && q 2) = false → (antiCorrelationThreeRound false b q).map (pairOf i) =
      if b = 0 then pairEq (q (i + 1)) (q (i + 2)) else pairAnti (q (i + 1)) (q (i + 2))) := by
  have hq : q = ![q 0, q 1, q 2] := funext fun j => by fin_cases j <;> rfl
  rw [hq]
  generalize q 0 = b0
  generalize q 1 = b1
  generalize q 2 = b2
  constructor
  · by_cases hb : b = 0 <;>
      simp only [antiCorrelationThreeRound_eq, pairEq, pairAnti, PMF.map_comp, hb, ↓reduceIte] <;>
      refine Cslib.Probability.PMF.uniformOfFintype_map_eq_of_card _ _ fun c => by
        revert hb i b b0 b1 b2 c
        decide
  · intro hfalse
    by_cases hb : b = 0 <;>
      simp only [antiCorrelationThreeRound_eq, pairEq, pairAnti, PMF.map_comp, hb, ↓reduceIte] <;>
      refine Cslib.Probability.PMF.uniformOfFintype_map_eq_of_card _ _ fun c => by
        revert hfalse hb i b b0 b1 b2 c
        decide

/-- Answer kernel for Construction 6.2 (`antiCorrelationThreePowStrategy`). -/
private noncomputable def antiCorrThreeAns (n : ℕ) (x : Fin 3 → Fin n → Bool) :
    PMF (Fin 3 → Fin n → Fin 2) :=
  (Probability.PMF.uniformOfFintype (Fin 3)).bind fun b =>
    (Probability.PMF.piFin fun r : Fin n =>
      antiCorrelationThreeRound (decide (∃ s : Fin n, x 0 s && x 1 s && x 2 s)) b
        (fun i => x i r)).map fun a i r => a r i

/-- Single-update no-signaling proof for `antiCorrelationThreePowStrategy`. -/
private theorem antiCorrelationThreePowStrategy_noSignaling (n : ℕ) :
    IsSingleUpdateNoSignaling (antiCorrThreeAns n) :=
  (isSingleUpdateNoSignaling_iff _).mpr fun i x x' => map_ne_eq_of_map_pairOf i <| by
    have hmarg (y : Fin 3 → Fin n → Bool) :
        (antiCorrThreeAns n y).map (pairOf i) =
        ((Probability.PMF.uniformOfFintype (Fin 3)).bind fun b =>
          (Probability.PMF.piFin fun r : Fin n =>
            if b = 0 then pairEq (y (i + 1) r) (y (i + 2) r)
            else pairAnti (y (i + 1) r) (y (i + 2) r)).map
            fun v => (fun r => (v r).1, fun r => (v r).2)) := by
      simp only [antiCorrThreeAns, PMF.map_bind, PMF.map_comp]
      have htr (μ : Fin n → PMF (Fin 3 → Fin 2)) :
          (Probability.PMF.piFin μ).map (pairOf i ∘ fun a j r => a r j) =
            (Probability.PMF.piFin fun r => (μ r).map (pairOf i)).map
              fun v => (fun r => (v r).1, fun r => (v r).2) := by
        rw [Probability.PMF.piFin_map, PMF.map_comp]
        rfl
      simp_rw [htr]
      by_cases hall : ∃ s : Fin n, y 0 s && y 1 s && y 2 s
      · rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft i)]
        exact congrArg (PMF.bind _) (funext fun b => congrArg (PMF.map _)
          (congrArg Probability.PMF.piFin (funext fun r => by
            simpa only [hall, decide_true, Equiv.coe_addLeft] using
              (antiCorrelationThreeRound_marginals i b (fun j => y j r)).1)))
      · exact congrArg (PMF.bind _) (funext fun b => congrArg (PMF.map _)
          (congrArg Probability.PMF.piFin (funext fun r => by
            simpa only [hall, decide_false] using
              (antiCorrelationThreeRound_marginals i b (fun j => y j r)).2
                (Bool.eq_false_iff.mpr fun ht => hall ⟨r, ht⟩))))
    rw [hmarg x, hmarg (Function.update x i x'),
      Function.update_of_ne (by fin_cases i <;> decide : i + 1 ≠ i),
      Function.update_of_ne (by fin_cases i <;> decide : i + 2 ≠ i)]

/-- **Holmgren-Yang Construction 6.2** ([Holmgren and Yang, ECCC TR18-121, Section 6.1,
pp. 20-21][HolmgrenYang2019], starting on printed p. 20 with proof continuing on p. 21): explicit
full no-signaling strategy for `(antiCorrelationGame 3).pow n` (all queries constrained, no
computational bound) that draws one shared random tag `b : Fin 3` across all `n` rounds and fresh
independent per-round draws via `antiCorrelationThreeRound`, including on off-support inputs,
achieving winning probability at least `2 / 3` (exact `2 / 3` for `n ≥ 1`). -/
noncomputable def antiCorrelationThreePowStrategy (n : ℕ) :
    KPlayerNoSignalingStrategy (Fin 3) (fun _ => Fin n → Bool) (fun _ => Fin n → Fin 2) :=
  KPlayerNoSignalingStrategy.ofSingleUpdate (antiCorrThreeAns n)
    (antiCorrelationThreePowStrategy_noSignaling n)

/-- Pointwise evaluation of `antiCorrelationThreePowStrategy`. -/
@[scoped grind =]
theorem antiCorrelationThreePowStrategy_answers (n : ℕ) (x : Fin 3 → Fin n → Bool) :
    (antiCorrelationThreePowStrategy n).answers x =
      (Probability.PMF.uniformOfFintype (Fin 3)).bind fun b =>
        (Probability.PMF.piFin fun r : Fin n =>
          antiCorrelationThreeRound (decide (∃ s : Fin n, x 0 s && x 1 s && x 2 s)) b
            (fun i => x i r)).map fun a i r => a r i := by
  rw [antiCorrelationThreePowStrategy, KPlayerNoSignalingStrategy.ofSingleUpdate_answers,
    antiCorrThreeAns]

/-- Construction 6.2 ([Holmgren and Yang, ECCC TR18-121, Section 6.1, pp. 20-21][HolmgrenYang2019])
achieves winning probability at least `2 / 3` in `(antiCorrelationGame 3).pow n` for every
`n : ℕ`. -/
theorem two_thirds_le_noSignalingWinProb_antiCorrelationGame_three_pow (n : ℕ) :
    (2 / 3 : ℝ) ≤ ((antiCorrelationGame 3).pow n).noSignalingWinProb
      (antiCorrelationThreePowStrategy n) := by
  have hround_win (ℓ b : Fin 3) (hb : b ≠ 0) (a : Fin 3 → Fin 2)
      (ha : a ∈ (antiCorrelationThreeRound false b (antiCorrelationQuestion ℓ)).support) :
      (antiCorrelationGame 3).accepts (antiCorrelationQuestion ℓ) a := by
    simp only [antiCorrelationThreeRound_eq, PMF.mem_support_map_iff] at ha
    obtain ⟨⟨u, v, w⟩, -, rfl⟩ := ha
    rw [antiCorrelationGame_accepts]
    intro i j hij hi hj
    simp only [antiCorrelationQuestion_apply] at hi hj ⊢
    revert ℓ b hb u v w i j hij hi hj
    decide
  rw [noSignalingWinProb_eq, answersWinProb_eq,
    ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_bind_apply]
  have hpt (x : Fin 3 → Fin n → Bool) (hx : x ∈ ((antiCorrelationGame 3).pow n).questions.support) :
      ENNReal.ofReal (2 / 3 : ℝ) ≤ (((antiCorrelationThreePowStrategy n).answers x).map
        (x, ·)).toOuterMeasure {qa | ((antiCorrelationGame 3).pow n).accepts qa.1 qa.2} := by
    have hno : ¬ ∃ s : Fin n, x 0 s && x 1 s && x 2 s := by
      rintro ⟨s, hs⟩
      obtain ⟨ℓ, hℓ⟩ := (mem_support_antiCorrelationGame_iff 3 _).mp
        (((antiCorrelationGame 3).mem_support_pow_iff n x).mp hx s)
      rw [congrFun hℓ 0, congrFun hℓ 1, congrFun hℓ 2] at hs
      simp only [antiCorrelationQuestion_apply] at hs
      clear hℓ hx
      revert ℓ hs
      decide
    rw [antiCorrelationThreePowStrategy_answers, PMF.map_bind, PMF.toOuterMeasure_bind_apply]
    have hwin12 (b : Fin 3) (hb : b ≠ 0) :
        (((Probability.PMF.piFin fun r : Fin n =>
            antiCorrelationThreeRound (decide (∃ s : Fin n, x 0 s && x 1 s && x 2 s)) b
              (fun i => x i r)).map fun a i r => a r i).map (x, ·)).toOuterMeasure
            {qa | ((antiCorrelationGame 3).pow n).accepts qa.1 qa.2} = 1 := by
      rw [PMF.toOuterMeasure_apply_eq_one_iff]
      rintro ⟨x', a'⟩ hmem
      simp only [hno, decide_false, PMF.map_comp, PMF.mem_support_map_iff] at hmem
      obtain ⟨a, ha, hpair⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rw [Set.mem_ofPred_eq, pow_accepts]
      intro r
      obtain ⟨ℓ, hℓ⟩ := (mem_support_antiCorrelationGame_iff 3 _).mp
        (((antiCorrelationGame 3).mem_support_pow_iff n x).mp hx r)
      have har := (Probability.PMF.mem_support_piFin_iff _ _).mp ha r
      rw [hℓ] at har ⊢
      exact hround_win ℓ b hb (a r) har
    rw [tsum_fintype, Fin.sum_univ_three, hwin12 1 (by decide), hwin12 2 (by decide)]
    simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, mul_one]
    rw [show ENNReal.ofReal (2 / 3 : ℝ) = (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ by
      rw [show (2 / 3 : ℝ) = 3⁻¹ + 3⁻¹ by ring, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat], add_assoc]
    exact le_add_self
  rw [show ENNReal.ofReal (2 / 3 : ℝ) =
      ∑' x, ((antiCorrelationGame 3).pow n).questions x * ENNReal.ofReal (2 / 3 : ℝ) by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]]
  exact tsum_le_tsum fun x => by
    by_cases hx : x ∈ ((antiCorrelationGame 3).pow n).questions.support
    · exact mul_le_mul_of_nonneg_left (hpt x hx) bot_le
    · simp [(PMF.apply_eq_zero_iff _ x).mpr hx]

/-- **Holmgren-Yang Proposition 6.1** ([Holmgren and Yang, ECCC TR18-121, Section 6.1,
pp. 20-21][HolmgrenYang2019], Proposition 6.1 and Construction 6.2 starting on printed p. 20 with
proof continuing on p. 21): for every `n ≥ 1`, the `n`-fold parallel repetition of the `3`-player
anti-correlation game has exact full no-signaling value `2 / 3`. -/
theorem noSignalingValue_pow_antiCorrelationGame_three {n : ℕ} (hn : 1 ≤ n) :
    ((antiCorrelationGame 3).pow n).noSignalingValue = 2 / 3 :=
  le_antisymm
    (((antiCorrelationGame 3).noSignalingValue_pow_antitone hn).trans_eq
      ((antiCorrelationGame 3).noSignalingValue_pow_one.trans
        noSignalingValue_antiCorrelationGame_three))
    ((two_thirds_le_noSignalingWinProb_antiCorrelationGame_three_pow n).trans
      (((antiCorrelationGame 3).pow n).noSignalingWinProb_le_noSignalingValue _))

end Construction62

/-! ### Holmgren-Yang Theorem 4: non-decaying `k`-player games for all `k ≥ 3` -/

section Theorem4

/-- **Explicit `k`-player non-decaying no-signaling game** ([Holmgren and Yang, ECCC TR18-121,
Section 6 Theorem 4 p. 20 and Section 6.2 Definition 6.3 and Proof of Theorem 4
pp. 21-23][HolmgrenYang2019]): `k / 3` disjoint copies of `antiCorrelationGame 3` tensored with
`k % 3` dummy players (deterministic acceptance and common alphabets `Bool`, `Fin 2`). -/
noncomputable def nonDecayingNoSignalingGame (k : ℕ) :
    KPlayerGame (Fin k) (fun _ => Bool) (fun _ => Fin 2) :=
  (((antiCorrelationGame 3).distributedPow (k / 3)).tensor
    (trivialGame (Fin (k % 3)) Bool (Fin 2) false)).relabel
    ((finCongr (Nat.div_add_mod' k 3).symm).trans
      ((finSumFinEquiv (m := k / 3 * 3) (n := k % 3)).symm.trans
        (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))))

/-- Unfolding equation for `KPlayerGame.nonDecayingNoSignalingGame`. -/
@[scoped grind =]
theorem nonDecayingNoSignalingGame_eq (k : ℕ) :
    nonDecayingNoSignalingGame k =
      (((antiCorrelationGame 3).distributedPow (k / 3)).tensor
        (trivialGame (Fin (k % 3)) Bool (Fin 2) false)).relabel
        ((finCongr (Nat.div_add_mod' k 3).symm).trans
          ((finSumFinEquiv (m := k / 3 * 3) (n := k % 3)).symm.trans
            (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))) := by
  rw [nonDecayingNoSignalingGame]

/-- **Holmgren-Yang Theorem 4 (exact value formula)** ([Holmgren and Yang, ECCC TR18-121,
Section 6 Theorem 4 p. 20 and Section 6.2 Definition 6.3, Proposition 6.4, and Proof of Theorem 4
pp. 21-23][HolmgrenYang2019]): for every `k : ℕ` and every `n ≥ 1`,
`((nonDecayingNoSignalingGame k).pow n).noSignalingValue = (2 / 3) ^ (k / 3)`, matching the exact
`(2 / 3) ^ ⌊k / 3⌋` formula stated on printed p. 20. -/
theorem noSignalingValue_pow_nonDecayingNoSignalingGame (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((nonDecayingNoSignalingGame k).pow n).noSignalingValue = (2 / 3 : ℝ) ^ (k / 3) := by
  rw [nonDecayingNoSignalingGame_eq,
    relabel_pow (((antiCorrelationGame 3).distributedPow (k / 3)).tensor
      (trivialGame (Fin (k % 3)) Bool (Fin 2) false)),
    noSignalingValue_relabel, tensor_pow, noSignalingValue_tensor,
    noSignalingValue_pow_distributedPow, noSignalingValue_pow_trivialGame, mul_one,
    noSignalingValue_pow_antiCorrelationGame_three hn]

/-- Exact single-shot no-signaling value of `nonDecayingNoSignalingGame k`: `(2 / 3) ^ (k / 3)`. -/
@[simp, scoped grind =]
theorem noSignalingValue_nonDecayingNoSignalingGame (k : ℕ) :
    (nonDecayingNoSignalingGame k).noSignalingValue = (2 / 3 : ℝ) ^ (k / 3) := by
  rw [← (nonDecayingNoSignalingGame k).noSignalingValue_pow_one]
  exact noSignalingValue_pow_nonDecayingNoSignalingGame k le_rfl

/-- For every `k ≥ 3` and every `n ≥ 1`, `nonDecayingNoSignalingGame k` has no-signaling value
strictly less than `1` yet invariant across all `n ≥ 1` parallel repetitions. -/
theorem noSignalingValue_pow_nonDecayingNoSignalingGame_lt_one {k : ℕ} (hk : 3 ≤ k)
    {n : ℕ} (hn : 1 ≤ n) :
    ((nonDecayingNoSignalingGame k).pow n).noSignalingValue < 1 := by
  rw [noSignalingValue_pow_nonDecayingNoSignalingGame k hn]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.div_pos hk (by omega)).ne'

/-- **Holmgren-Yang Theorem 4** ([Holmgren and Yang, ECCC TR18-121, Section 6 Theorem 4 p. 20 and
Section 6.2 Definition 6.3, Proposition 6.4, and Proof of Theorem 4 pp. 21-23][HolmgrenYang2019]):
for each `k ≥ 3`, selects one finite `k`-player game `G` (before quantifying over `n ≥ 1`, with
deterministic acceptance and common alphabets, under full no-signaling with no computational bound)
such that `G.noSignalingValue < 1` and `(G.pow n).noSignalingValue = (2 / 3) ^ (k / 3)` for every
`n ≥ 1`. -/
theorem exists_nonDecaying_noSignaling_game {k : ℕ} (hk : 3 ≤ k) :
    ∃ G : KPlayerGame (Fin k) (fun _ => Bool) (fun _ => Fin 2),
      G.noSignalingValue < 1 ∧
      ∀ n : ℕ, 1 ≤ n → (G.pow n).noSignalingValue = (2 / 3 : ℝ) ^ (k / 3) :=
  ⟨nonDecayingNoSignalingGame k,
    (nonDecayingNoSignalingGame k).noSignalingValue_pow_one ▸
      noSignalingValue_pow_nonDecayingNoSignalingGame_lt_one hk le_rfl,
    fun _ hn => noSignalingValue_pow_nonDecayingNoSignalingGame k hn⟩

end Theorem4

/-! ### Inline non-vacuity and boundary witnesses -/

section BoundaryWitnesses

/-- Boundary witness distinguishing `k = 2` (`antiCorrelationGame 2` has `noSignalingValue = 1`),
`k = 3` single-shot vs zero rounds (`n = 0`, value `1`) vs `n = 100` (`2 / 3`), one padded block
(`k = 4`, `n = 100`, value `2 / 3`), and two blocks (`k = 6`, `n = 100`, value `4 / 9`). -/
private example :
    (antiCorrelationGame 2).noSignalingValue = 1 ∧
    (antiCorrelationGame 3).honestRefereeNSValue = 1 ∧
    (antiCorrelationGame 3).noSignalingValue = 2 / 3 ∧
    ((antiCorrelationGame 3).pow 0).noSignalingValue = 1 ∧
    ((antiCorrelationGame 3).pow 100).noSignalingValue = 2 / 3 ∧
    ((nonDecayingNoSignalingGame 4).pow 100).noSignalingValue = 2 / 3 ∧
    ((nonDecayingNoSignalingGame 6).pow 100).noSignalingValue = 4 / 9 := by
  refine ⟨by norm_num [noSignalingValue_antiCorrelationGame 2 (by omega)],
    honestRefereeNSValue_antiCorrelationGame 3 (by omega),
    noSignalingValue_antiCorrelationGame_three,
    (antiCorrelationGame 3).noSignalingValue_pow_zero,
    noSignalingValue_pow_antiCorrelationGame_three (by omega),
    by norm_num [noSignalingValue_pow_nonDecayingNoSignalingGame 4 (n := 100) (by omega)],
    by norm_num [noSignalingValue_pow_nonDecayingNoSignalingGame 6 (n := 100) (by omega)]⟩

end BoundaryWitnesses

end KPlayerGame

end Cslib.PCP
