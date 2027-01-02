/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerGame.Quantum
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Multipartite no-signaling, honest-referee, and sub-no-signaling strategies

Completes `value ≤ quantumValue ≤ commutingValue ≤ noSignalingValue ≤ 1`, adds the honest-referee
and sub-no-signaling relaxations ([Holmgren and Yang, TR18-121, Sec. 3][HolmgrenYang2019]), and
constructs the PR-box separation on CHSH
([Barrett et al., Sec. I][BarrettLindenMassarPironioPopescuRoberts2005]).

## Main definitions

* `Cslib.PCP.KPlayerGame.IsNoSignaling`, `Cslib.PCP.KPlayerGame.IsSingleUpdateNoSignaling`:
  full subset and single-player question-update no-signaling conditions.
* `Cslib.PCP.KPlayerNoSignalingStrategy`, `Cslib.PCP.KPlayerGame.noSignalingWinProb`,
  `Cslib.PCP.KPlayerGame.noSignalingValue`, `Cslib.PCP.KPlayerCommutingStrategy.toNoSignaling`:
  no-signaling strategies, value, and commuting lift ([Buhrman et al.][BuhrmanFehrSchaffner2014];
  [Holmgren and Yang, Defs. 2.5-2.6][HolmgrenYang2019]).
* `Cslib.PCP.HonestRefereeNoSignalingStrategy`, `Cslib.PCP.KPlayerGame.honestRefereeNSValue`,
  `Cslib.PCP.SubNoSignalingStrategy`, `Cslib.PCP.KPlayerGame.subNoSignalingValue`:
  honest-referee and sub-no-signaling relaxations (Holmgren-Yang Defs. 3.1 and 3.3).
* `Cslib.PCP.KPlayerGame.prBox`: Popescu-Rohrlich box winning CHSH with probability `1`.

## Main results

* `Cslib.PCP.KPlayerGame.isNoSignaling_iff_singleUpdate`,
  `Cslib.PCP.KPlayerGame.commutingValue_le_noSignalingValue`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_pow_one`,
  `Cslib.PCP.KPlayerGame.pow_noSignalingValue_le_noSignalingValue_pow`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_pow_antitone`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_anchored`: equivalence, hierarchy, repetition, anchoring.
* `Cslib.PCP.KPlayerGame.pow_honestRefereeNSValue_le_honestRefereeNSValue_pow`,
  `Cslib.PCP.KPlayerGame.subNoSignalingValue_eq_one_iff_honestRefereeNSValue_eq_one`:
  Holmgren-Yang Propositions 3.5 and 3.6.
* `Cslib.PCP.KPlayerGame.noSignalingValue_ofTwoProverGame_chsh`,
  `Cslib.PCP.KPlayerGame.commutingValue_lt_noSignalingValue_chsh`: PR-box CHSH separation.

## References

* [Barrett et al. (2005)][BarrettLindenMassarPironioPopescuRoberts2005]
* [Buhrman, Fehr, and Schaffner (2014)][BuhrmanFehrSchaffner2014]
* [Holmgren and Yang (2019)][HolmgrenYang2019]
* Builds on `CslibFrontier.Computability.PCP.KPlayerGame.Quantum` and discrete probability
  infrastructure in `CslibFrontier.Probability.PMF.*` authored by Josha Dekker, Devon Tuma,
  Kexing Ying, Karn Seth, Samuel Schlesinger, and Renfei Zhou.
-/

public section

namespace Cslib.PCP

open scoped BigOperators ENNReal unitInterval

universe u v w

/-! ### Full subset no-signaling and single-player question-update invariance -/

namespace KPlayerGame

variable {P : Type u} {Q : P → Type v} {A : P → Type w}

/-- Full subset **no-signaling** ([Buhrman et al., Def. 11][BuhrmanFehrSchaffner2014];
[Holmgren and Yang, Def. 2.5][HolmgrenYang2019]). -/
def IsNoSignaling (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) : Prop :=
  ∀ (S : Set P) (q₁ q₂ : ∀ i : P, Q i), (∀ i ∈ S, q₁ i = q₂ i) →
    (ans q₁).map (fun a (i : S) => a i.val) = (ans q₂).map (fun a (i : S) => a i.val)

/-- Defining equivalence for `KPlayerGame.IsNoSignaling`. -/
theorem isNoSignaling_iff (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) :
    IsNoSignaling ans ↔ ∀ (S : Set P) (q₁ q₂ : ∀ i : P, Q i), (∀ i ∈ S, q₁ i = q₂ i) →
      (ans q₁).map (fun a (i : S) => a i.val) = (ans q₂).map (fun a (i : S) => a i.val) := by
  rw [IsNoSignaling]

/-- Single-player question-update invariance on all complementary players. -/
def IsSingleUpdateNoSignaling [DecidableEq P] (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) : Prop :=
  ∀ (i : P) (q : ∀ j : P, Q j) (x' : Q i),
    (ans q).map (fun a (j : {j : P // j ≠ i}) => a j.val) =
      (ans (Function.update q i x')).map (fun a (j : {j : P // j ≠ i}) => a j.val)

/-- Defining equivalence for `KPlayerGame.IsSingleUpdateNoSignaling`. -/
theorem isSingleUpdateNoSignaling_iff [DecidableEq P]
    (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) :
    IsSingleUpdateNoSignaling ans ↔ ∀ (i : P) (q : ∀ j : P, Q j) (x' : Q i),
      (ans q).map (fun a (j : {j : P // j ≠ i}) => a j.val) =
        (ans (Function.update q i x')).map (fun a (j : {j : P // j ≠ i}) => a j.val) := by
  rw [IsSingleUpdateNoSignaling]

/-- For finite `P`, full subset no-signaling equals single-player question-update invariance. -/
theorem isNoSignaling_iff_singleUpdate [Finite P] [DecidableEq P]
    (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) :
    IsNoSignaling ans ↔ IsSingleUpdateNoSignaling ans := by
  classical
  have : Fintype P := Fintype.ofFinite P
  refine ⟨fun h i q x' => h {j | j ≠ i} q (Function.update q i x') fun _ hj =>
      (Function.update_of_ne hj _ _).symm,
    fun h S q₁ q₂ hq => ?_⟩
  have hstep : ∀ (D : Finset P) (r : ∀ i : P, Q i), (∀ i ∈ D, i ∉ S) →
      (ans r).map (fun a (i : S) => a i.val) =
        (ans fun i => if i ∈ D then q₂ i else r i).map (fun a (i : S) => a i.val) := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ _ => by simp
    | @insert i₀ D hi₀ ih =>
      intro r hDS
      have hi₀S : i₀ ∉ S := hDS i₀ (Finset.mem_insert_self _ _)
      let r' := Function.update r i₀ (q₂ i₀)
      let proj : (∀ j : {j : P // j ≠ i₀}, A j.val) → ∀ i : S, A i.val :=
        fun b i => b ⟨i.val, fun heq => hi₀S (heq ▸ i.property)⟩
      have hfac (q : ∀ i : P, Q i) : (ans q).map (fun a (i : S) => a i.val) =
          ((ans q).map fun a (j : {j : P // j ≠ i₀}) => a j.val).map proj := by
        rw [PMF.map_comp]
        rfl
      refine ((hfac r).trans ((congrArg (PMF.map proj) (h i₀ r (q₂ i₀))).trans (hfac r').symm)
        ).trans ((ih r' fun i hi => hDS i (Finset.mem_insert_of_mem hi)).trans
        (congrArg (fun q => (ans q).map _) (funext fun i => ?_)))
      by_cases hD : i ∈ D
      · simp [hD]
      · rcases eq_or_ne i i₀ with rfl | hi <;> [simp [hD, r']; simp [hD, hi, r']]
  have hD := hstep (Finset.univ.filter fun i : P => q₁ i ≠ q₂ i) q₁ fun i hi hiS =>
    (Finset.mem_filter.mp hi).2 (hq i hiS)
  exact hD.trans (congrArg (fun q => (ans q).map _) (funext fun i => by
    by_cases heq : q₁ i = q₂ i <;> simp [heq]))

/-- Marginalization of a coordinatewise product answer distribution onto a player subset `T`. -/
private theorem map_subset_piFin_transpose {n : ℕ} (μ : Fin n → PMF (∀ i : P, A i)) (T : Set P) :
    ((Probability.PMF.piFin μ).map fun a i r => a r i).map (fun a (i : T) => a i.val) =
      (Probability.PMF.piFin fun r : Fin n => (μ r).map fun a (i : T) => a i.val).map
        (fun b (i : T) r => b r i) := by
  rw [PMF.map_comp, Probability.PMF.piFin_map μ (fun _ a (i : T) => a i.val), PMF.map_comp]
  rfl

end KPlayerGame

/-! ### Multipartite no-signaling strategies -/

/-- A **multipartite no-signaling strategy** ([Buhrman et al., Def. 11][BuhrmanFehrSchaffner2014];
[Holmgren and Yang, Def. 2.5][HolmgrenYang2019];
[Barrett et al., Secs. II.A and III][BarrettLindenMassarPironioPopescuRoberts2005]). -/
@[ext]
structure KPlayerNoSignalingStrategy (P : Type u) (Q : P → Type v) (A : P → Type w) where
  /-- Joint answer distribution on question tuple `q`. -/
  answers : (∀ i : P, Q i) → PMF (∀ i : P, A i)
  /-- Full subset no-signaling constraint. -/
  noSignaling : KPlayerGame.IsNoSignaling answers

namespace KPlayerNoSignalingStrategy

variable {P : Type u} {Q : P → Type v} {A : P → Type w}

/-- Construct a no-signaling strategy from single-player question-update invariance. -/
def ofSingleUpdate [Finite P] [DecidableEq P] (answers : (∀ i : P, Q i) → PMF (∀ i : P, A i))
    (h : KPlayerGame.IsSingleUpdateNoSignaling answers) : KPlayerNoSignalingStrategy P Q A :=
  ⟨answers, (KPlayerGame.isNoSignaling_iff_singleUpdate answers).mpr h⟩

/-- Pointwise evaluation of `ofSingleUpdate`. -/
@[simp, scoped grind =]
theorem ofSingleUpdate_answers [Finite P] [DecidableEq P]
    (answers : (∀ i : P, Q i) → PMF (∀ i : P, A i))
    (h : KPlayerGame.IsSingleUpdateNoSignaling answers) :
    (ofSingleUpdate answers h).answers = answers := by rw [ofSingleUpdate]

/-- Embed a deterministic strategy as a no-signaling strategy. -/
noncomputable def ofDeterministic (f : ∀ i : P, Q i → A i) : KPlayerNoSignalingStrategy P Q A :=
  ⟨fun q => PMF.pure fun i => f i (q i), fun _ _ _ hq => by
    simp only [PMF.pure_map]
    exact congrArg PMF.pure (funext fun ⟨i, hi⟩ => congrArg (f i) (hq i hi))⟩

/-- Pointwise evaluation of `ofDeterministic`. -/
@[simp, scoped grind =]
theorem ofDeterministic_answers (f : ∀ i : P, Q i → A i) (q : ∀ i : P, Q i) :
    (ofDeterministic f).answers q = PMF.pure fun i => f i (q i) := by rw [ofDeterministic]

/-- Local pre- and post-processing of a no-signaling strategy preserves no-signaling. -/
noncomputable def comapMap {Q' : P → Type*} {A' : P → Type*} (S : KPlayerNoSignalingStrategy P Q A)
    (fq : ∀ i : P, Q' i → Q i) (fa : ∀ i : P, A i → A' i) : KPlayerNoSignalingStrategy P Q' A' where
  answers q := (S.answers fun i => fq i (q i)).map fun a i => fa i (a i)
  noSignaling T q₁ q₂ hq := by
    have hfac (q : ∀ i : P, Q' i) : ((S.answers fun i => fq i (q i)).map fun a i =>
        fa i (a i)).map (fun a (i : T) => a i.val) =
        ((S.answers fun i => fq i (q i)).map fun a (i : T) => a i.val).map fun b i =>
          fa i.val (b i) := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [hfac q₁, hfac q₂, S.noSignaling T _ _ fun i hi => congrArg (fq i) (hq i hi)]

/-- Pointwise evaluation of `comapMap`. -/
@[simp, scoped grind =]
theorem comapMap_answers {Q' : P → Type*} {A' : P → Type*} (S : KPlayerNoSignalingStrategy P Q A)
    (fq : ∀ i : P, Q' i → Q i) (fa : ∀ i : P, A i → A' i) (q : ∀ i : P, Q' i) :
    (S.comapMap fq fa).answers q =
      (S.answers fun i => fq i (q i)).map fun a i => fa i (a i) := by rw [comapMap]

/-- Product `n`-fold repetition of a no-signaling strategy. -/
noncomputable def pow (S : KPlayerNoSignalingStrategy P Q A) (n : ℕ) :
    KPlayerNoSignalingStrategy P (fun i => Fin n → Q i) (fun i => Fin n → A i) where
  answers x := (Probability.PMF.piFin fun r : Fin n => S.answers fun i => x i r).map
    fun a i r => a r i
  noSignaling T _ _ hx := by
    rw [KPlayerGame.map_subset_piFin_transpose, KPlayerGame.map_subset_piFin_transpose]
    exact congrArg (PMF.map _) (congrArg Probability.PMF.piFin (funext fun r =>
      S.noSignaling T _ _ fun i hi => congrFun (hx i hi) r))

/-- Pointwise evaluation of `KPlayerNoSignalingStrategy.pow`. -/
@[simp, scoped grind =]
theorem pow_answers (S : KPlayerNoSignalingStrategy P Q A) (n : ℕ) (x : ∀ i : P, Fin n → Q i) :
    (S.pow n).answers x =
      (Probability.PMF.piFin fun r : Fin n => S.answers fun i => x i r).map fun a i r => a r i := by
  rw [pow]

end KPlayerNoSignalingStrategy

namespace KPlayerCommutingStrategy

variable {P : Type u} {Q : P → Type v} {A : P → Type w} {𝒜 : Type*} [Fintype P] [DecidableEq P]
  [∀ i, Fintype (A i)] [Ring 𝒜] [StarRing 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [Algebra ℂ 𝒜]
  [TopologicalSpace 𝒜] [ContinuousFunctionalCalculus ℝ 𝒜 IsSelfAdjoint]

/-- Every commuting-operator strategy induces a no-signaling strategy with identical answer laws. -/
noncomputable def toNoSignaling (S : KPlayerCommutingStrategy P Q A 𝒜) :
    KPlayerNoSignalingStrategy P Q A := ⟨S.answers, fun T _ _ hq => S.answers_map_subset T hq⟩

/-- `toNoSignaling` preserves the answer distributions identically. -/
@[simp, scoped grind =]
theorem toNoSignaling_answers (S : KPlayerCommutingStrategy P Q A 𝒜) :
    S.toNoSignaling.answers = S.answers := by rw [toNoSignaling]

end KPlayerCommutingStrategy

/-! ### Game-level no-signaling value, hierarchy, parallel repetition, and anchoring -/

namespace KPlayerGame

variable {P : Type u} {Q : P → Type v} {A : P → Type w} (G : KPlayerGame P Q A)

/-- Winning probability of a no-signaling strategy `S` in `G`. -/
noncomputable def noSignalingWinProb (S : KPlayerNoSignalingStrategy P Q A) : ℝ :=
  G.answersWinProb S.answers

/-- Unfolding equation for `KPlayerGame.noSignalingWinProb`. -/
@[scoped grind =]
theorem noSignalingWinProb_eq (S : KPlayerNoSignalingStrategy P Q A) :
    G.noSignalingWinProb S = G.answersWinProb S.answers := by rw [noSignalingWinProb]

/-- No-signaling winning probability is nonnegative. -/
theorem noSignalingWinProb_nonneg (S : KPlayerNoSignalingStrategy P Q A) :
    0 ≤ G.noSignalingWinProb S := G.answersWinProb_nonneg _

/-- No-signaling winning probability is at most `1`. -/
theorem noSignalingWinProb_le_one (S : KPlayerNoSignalingStrategy P Q A) :
    G.noSignalingWinProb S ≤ 1 := G.answersWinProb_le_one _

/-- Deterministic no-signaling embedding preserves winning probability. -/
@[simp, scoped grind =]
theorem noSignalingWinProb_ofDeterministic (f : ∀ i : P, Q i → A i) :
    G.noSignalingWinProb (KPlayerNoSignalingStrategy.ofDeterministic f) = G.winProb f := by
  rw [noSignalingWinProb_eq, show (KPlayerNoSignalingStrategy.ofDeterministic f).answers = _ from
    funext (KPlayerNoSignalingStrategy.ofDeterministic_answers f), G.answersWinProb_pure]

/-- Commuting-to-no-signaling embedding preserves winning probability. -/
@[simp, scoped grind =]
theorem noSignalingWinProb_toNoSignaling {𝒜 : Type*} [Fintype P] [DecidableEq P]
    [∀ i, Fintype (A i)] [Ring 𝒜] [StarRing 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [Algebra ℂ 𝒜] [TopologicalSpace 𝒜] [ContinuousFunctionalCalculus ℝ 𝒜 IsSelfAdjoint]
    (S : KPlayerCommutingStrategy P Q A 𝒜) :
    G.noSignalingWinProb S.toNoSignaling = G.commutingWinProb S := by
  rw [noSignalingWinProb_eq, commutingWinProb_eq, KPlayerCommutingStrategy.toNoSignaling_answers]

/-- The **no-signaling value** `v_ns(G)` ([Buhrman et al., Def. 11][BuhrmanFehrSchaffner2014];
[Holmgren and Yang, Def. 2.6][HolmgrenYang2019]). -/
noncomputable def noSignalingValue : ℝ :=
  ⨆ S : KPlayerNoSignalingStrategy P Q A, G.noSignalingWinProb S

/-- Unfolding equation for `KPlayerGame.noSignalingValue`. -/
@[scoped grind =]
theorem noSignalingValue_eq : G.noSignalingValue =
    ⨆ S : KPlayerNoSignalingStrategy P Q A, G.noSignalingWinProb S := by rw [noSignalingValue]

/-- Every no-signaling strategy wins with probability at most `G.noSignalingValue`. -/
theorem noSignalingWinProb_le_noSignalingValue (S : KPlayerNoSignalingStrategy P Q A) :
    G.noSignalingWinProb S ≤ G.noSignalingValue :=
  le_ciSup ⟨1, Set.forall_mem_range.mpr G.noSignalingWinProb_le_one⟩ S

/-- Upper bound on `G.noSignalingValue` from a uniform bound over all no-signaling strategies. -/
theorem noSignalingValue_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S : KPlayerNoSignalingStrategy P Q A, G.noSignalingWinProb S ≤ c) :
    G.noSignalingValue ≤ c := Real.iSup_le h hc

/-- The no-signaling value is nonnegative. -/
theorem noSignalingValue_nonneg : 0 ≤ G.noSignalingValue :=
  Real.iSup_nonneg G.noSignalingWinProb_nonneg

/-- The no-signaling value is at most `1`. -/
theorem noSignalingValue_le_one : G.noSignalingValue ≤ 1 :=
  G.noSignalingValue_le zero_le_one G.noSignalingWinProb_le_one

scoped grind_pattern noSignalingWinProb_nonneg => G.noSignalingWinProb S
scoped grind_pattern noSignalingWinProb_le_one => G.noSignalingWinProb S
scoped grind_pattern noSignalingWinProb_le_noSignalingValue => G.noSignalingWinProb S
scoped grind_pattern noSignalingValue_nonneg => G.noSignalingValue
scoped grind_pattern noSignalingValue_le_one => G.noSignalingValue

/-- Classical value is at most no-signaling value. -/
theorem value_le_noSignalingValue : G.value ≤ G.noSignalingValue :=
  G.value_le G.noSignalingValue_nonneg fun f =>
    G.noSignalingWinProb_ofDeterministic f ▸ G.noSignalingWinProb_le_noSignalingValue _

/-- **Commuting-operator value is at most no-signaling value**: `ω_qc(G) ≤ v_ns(G)`. -/
theorem commutingValue_le_noSignalingValue [Fintype P] [DecidableEq P] [∀ i, Fintype (A i)] :
    G.commutingValue ≤ G.noSignalingValue :=
  G.commutingValue_le G.noSignalingValue_nonneg fun _ _ _ _ S =>
    G.noSignalingWinProb_toNoSignaling S ▸ G.noSignalingWinProb_le_noSignalingValue S.toNoSignaling

/-- **Entangled-to-no-signaling** monotonicity `ω*(G) ≤ v_ns(G)`. -/
theorem quantumValue_le_noSignalingValue [Fintype P] [DecidableEq P] [∀ i, Fintype (A i)] :
    G.quantumValue ≤ G.noSignalingValue :=
  G.quantumValue_le_commutingValue.trans G.commutingValue_le_noSignalingValue

/-- Product no-signaling repetition wins `G.pow n` with probability `G.noSignalingWinProb S ^ n`. -/
theorem noSignalingWinProb_pow [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (S : KPlayerNoSignalingStrategy P Q A) :
    (G.pow n).noSignalingWinProb (S.pow n) = G.noSignalingWinProb S ^ n := by
  rw [noSignalingWinProb_eq, noSignalingWinProb_eq]
  exact G.answersWinProb_pow n S.answers

/-- `0`-fold parallel repetition has no-signaling value `1`. -/
@[simp, scoped grind =]
theorem noSignalingValue_pow_zero [Finite P] [∀ i, Finite (Q i)] :
    (G.pow 0).noSignalingValue = 1 :=
  le_antisymm (G.pow 0).noSignalingValue_le_one
    (G.value_pow_zero ▸ (G.pow 0).value_le_noSignalingValue)

/-- The `1`-fold parallel repetition has the exact no-signaling value of `G`. -/
@[simp, scoped grind =]
theorem noSignalingValue_pow_one [Finite P] [∀ i, Finite (Q i)] :
    (G.pow 1).noSignalingValue = G.noSignalingValue := by
  refine le_antisymm ((G.pow 1).noSignalingValue_le G.noSignalingValue_nonneg fun S => ?_)
    (G.noSignalingValue_le (G.pow 1).noSignalingValue_nonneg fun S => by
      simpa only [G.noSignalingWinProb_pow 1 S, pow_one] using
        (G.pow 1).noSignalingWinProb_le_noSignalingValue (S.pow 1))
  let S' := S.comapMap (fun _ x _ => x) (fun _ a => a 0)
  have hwin : (G.pow 1).noSignalingWinProb S = G.noSignalingWinProb S' := by
    rw [noSignalingWinProb_eq, noSignalingWinProb_eq, answersWinProb_eq, answersWinProb_eq,
      G.pow_one_questions, PMF.bind_map,
      show (G.questions.bind fun q => (S'.answers q).map (q, ·)) =
        (G.questions.bind fun q => (S.answers fun i _ => q i).map ((fun i (_ : Fin 1) => q i), ·)
          ).map fun qa => (fun i => qa.1 i 0, fun i => qa.2 i 0) by
      simp only [S', KPlayerNoSignalingStrategy.comapMap_answers, PMF.map_bind, PMF.map_comp,
        Function.comp_def], PMF.toOuterMeasure_map_apply]
    exact congrArg ENNReal.toReal (congrArg (PMF.toOuterMeasure _) (by
      ext ⟨x, a⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, pow_accepts, Fin.forall_fin_one]))
  exact hwin ▸ G.noSignalingWinProb_le_noSignalingValue S'

/-- Supermultiplicativity reduction for `iSup`-defined game values. -/
private theorem pow_value_le_of_pow_winProb {α : Type*} (w : α → ℝ) {v W : ℝ} {n : ℕ}
    (hv : 0 ≤ v) (hW : 0 ≤ W) (hw : ∀ s, 0 ≤ w s) (h0 : n = 0 → 1 ≤ W)
    (hv_le : ∀ b, 0 ≤ b → (∀ s, w s ≤ b) → v ≤ b) (hpow : ∀ s, w s ^ n ≤ W) : v ^ n ≤ W := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using h0 rfl
  · simpa [Real.rpow_natCast] using (Real.le_rpow_inv_iff_of_pos hv hW (Nat.cast_pos.mpr hn)).mp <|
      hv_le _ (Real.rpow_nonneg hW _) fun s =>
        (Real.le_rpow_inv_iff_of_pos (hw s) hW (Nat.cast_pos.mpr hn)).mpr <| by
          simpa [Real.rpow_natCast] using hpow s

/-- Independent repetition gives `G.noSignalingValue ^ n ≤ (G.pow n).noSignalingValue`. -/
theorem pow_noSignalingValue_le_noSignalingValue_pow [Finite P] [∀ i, Finite (Q i)] (n : ℕ) :
    G.noSignalingValue ^ n ≤ (G.pow n).noSignalingValue :=
  pow_value_le_of_pow_winProb G.noSignalingWinProb G.noSignalingValue_nonneg
    (G.pow n).noSignalingValue_nonneg G.noSignalingWinProb_nonneg (fun h => h ▸ by simp)
    (fun _ => G.noSignalingValue_le) fun S =>
      G.noSignalingWinProb_pow n S ▸ (G.pow n).noSignalingWinProb_le_noSignalingValue (S.pow n)

/-- No-signaling parallel repetition value is antitone in the number of repetitions. -/
theorem noSignalingValue_pow_antitone [Finite P] [∀ i, Finite (Q i)] :
    Antitone fun n => (G.pow n).noSignalingValue :=
  antitone_nat_of_succ_le fun n =>
    (G.pow (n + 1)).noSignalingValue_le (G.pow n).noSignalingValue_nonneg fun S =>
      G.answersWinProb_pow_succ_le_of_forall n S.answers fun q0 =>
        (G.pow n).noSignalingWinProb_le_noSignalingValue
          (S.comapMap (fun i x => Fin.cons (q0 i) x) fun _ => Fin.tail)

/-- **Multiplayer anchoring no-signaling value identity**. -/
theorem noSignalingValue_anchored [Fintype P] [∀ i, Nonempty (A i)] (α : I) :
    (G.anchored α).noSignalingValue =
      1 - (1 - (α : ℝ)) ^ Fintype.card P * (1 - G.noSignalingValue) := by
  obtain ⟨q₀, _⟩ := G.questions.support_nonempty
  set c : ℝ := (1 - (α : ℝ)) ^ Fintype.card P
  have hc : 0 ≤ c := pow_nonneg (sub_nonneg.mpr α.property.2) _
  have hc1 : c ≤ 1 := pow_le_one₀ (sub_nonneg.mpr α.property.2) (by linarith [α.property.1])
  have hlower (S : KPlayerNoSignalingStrategy P Q A) :
      1 - c * (1 - G.noSignalingWinProb S) ≤ (G.anchored α).noSignalingValue := by
    let S' := S.comapMap (fun i (x : Option (Q i)) => x.getD (q₀ i)) fun _ => id
    have hwin : (G.anchored α).noSignalingWinProb S' = 1 - c * (1 - G.noSignalingWinProb S) := by
      rw [noSignalingWinProb_eq, G.answersWinProb_anchored α]
      simp only [S', KPlayerNoSignalingStrategy.comapMap_answers, Option.getD_some,
        show (fun a : ∀ i : P, A i => fun i => id (a i)) = id from rfl, PMF.map_id,
        noSignalingWinProb_eq, c]
    exact hwin ▸ (G.anchored α).noSignalingWinProb_le_noSignalingValue S'
  have hlower0 : 1 - c ≤ (G.anchored α).noSignalingValue := by
    let S₀ := KPlayerNoSignalingStrategy.ofDeterministic (Q := Q) fun i _ =>
      Classical.choice (‹∀ i, Nonempty (A i)› i)
    nlinarith [hlower S₀, G.noSignalingWinProb_nonneg S₀]
  refine le_antisymm
    ((G.anchored α).noSignalingValue_le (by nlinarith [G.noSignalingValue_nonneg]) fun S => by
      rw [noSignalingWinProb_eq, G.answersWinProb_anchored α]
      have hle : G.answersWinProb (fun q => S.answers fun i => some (q i)) ≤
          G.noSignalingValue := by
        simpa only [noSignalingWinProb_eq, show (S.comapMap (fun _ => some) fun _ => id).answers =
          fun q => S.answers fun i => some (q i) from funext fun _ => PMF.map_id _] using
          G.noSignalingWinProb_le_noSignalingValue (S.comapMap (fun _ => some) fun _ => id)
      nlinarith) ?_
  rcases hc.eq_or_lt with hzero | hpos
  · simpa [← hzero] using hlower0
  · have hG : G.noSignalingValue ≤ 1 - (1 - (G.anchored α).noSignalingValue) / c :=
      G.noSignalingValue_le (sub_nonneg.mpr <| (div_le_one hpos).mpr (by linarith)) fun S => by
        rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hpos]
        linarith [hlower S]
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hG 1) hc
    rw [sub_sub_cancel, mul_div_cancel₀ _ hpos.ne'] at hmul
    linarith

end KPlayerGame

/-! ### Honest-referee and sub-no-signaling strategies (`HolmgrenYang2019`, Section 3) -/

/-- Honest-referee no-signaling strategy ([Holmgren and Yang, Def. 3.3][HolmgrenYang2019]). -/
@[ext]
structure HonestRefereeNoSignalingStrategy {P : Type u} {Q : P → Type v} {A : P → Type w}
    (G : KPlayerGame P Q A) where
  /-- Joint answer distribution on question tuple `q`. -/
  answers : (∀ i : P, Q i) → PMF (∀ i : P, A i)
  /-- Honest-referee no-signaling constraint on supported question tuples. -/
  noSignaling : ∀ (S : Set P) (q₁ q₂ : ∀ i : P, Q i),
    q₁ ∈ G.questions.support → q₂ ∈ G.questions.support → (∀ i ∈ S, q₁ i = q₂ i) →
    (answers q₁).map (fun a (i : S) => a i.val) = (answers q₂).map (fun a (i : S) => a i.val)

/-- Every full no-signaling strategy is honest-referee no-signaling for any game `G`. -/
def KPlayerNoSignalingStrategy.toHonestReferee {P : Type u} {Q : P → Type v} {A : P → Type w}
    (G : KPlayerGame P Q A) (S : KPlayerNoSignalingStrategy P Q A) :
    HonestRefereeNoSignalingStrategy G :=
  ⟨S.answers, fun T q₁ q₂ _ _ hq => S.noSignaling T q₁ q₂ hq⟩

/-- Pointwise evaluation of `KPlayerNoSignalingStrategy.toHonestReferee`. -/
@[simp, scoped grind =]
theorem KPlayerNoSignalingStrategy.toHonestReferee_answers {P : Type u} {Q : P → Type v}
    {A : P → Type w} (G : KPlayerGame P Q A) (S : KPlayerNoSignalingStrategy P Q A) :
    (S.toHonestReferee G).answers = S.answers := by rw [toHonestReferee]

namespace HonestRefereeNoSignalingStrategy

variable {P : Type u} {Q : P → Type v} {A : P → Type w} {G : KPlayerGame P Q A}

/-- Product `n`-fold repetition of an honest-referee no-signaling strategy. -/
noncomputable def pow [Finite P] [∀ i, Finite (Q i)]
    (S : HonestRefereeNoSignalingStrategy G) (n : ℕ) :
    HonestRefereeNoSignalingStrategy (G.pow n) where
  answers x := (Probability.PMF.piFin fun r : Fin n => S.answers fun i => x i r).map
    fun a i r => a r i
  noSignaling T x₁ x₂ hx₁ hx₂ hq := by
    rw [KPlayerGame.map_subset_piFin_transpose, KPlayerGame.map_subset_piFin_transpose]
    exact congrArg (PMF.map _) (congrArg Probability.PMF.piFin (funext fun r =>
      S.noSignaling T _ _ ((G.mem_support_pow_iff n x₁).mp hx₁ r)
        ((G.mem_support_pow_iff n x₂).mp hx₂ r) fun i hi => congrFun (hq i hi) r))

/-- Pointwise evaluation of `HonestRefereeNoSignalingStrategy.pow`. -/
@[simp, scoped grind =]
theorem pow_answers [Finite P] [∀ i, Finite (Q i)]
    (S : HonestRefereeNoSignalingStrategy G) (n : ℕ) (x : ∀ i : P, Fin n → Q i) :
    (S.pow n).answers x =
      (Probability.PMF.piFin fun r : Fin n => S.answers fun i => x i r).map fun a i r => a r i := by
  rw [pow]

end HonestRefereeNoSignalingStrategy

/-- Sub-no-signaling strategy ([Holmgren and Yang, Def. 3.1][HolmgrenYang2019]). -/
@[ext]
structure SubNoSignalingStrategy (P : Type u) (Q : P → Type v) (A : P → Type w)
    [Fintype P] [DecidableEq P] [∀ i, Fintype (A i)] where
  /-- Sub-probability weight assigned to answer tuple `a` on question tuple `q`. -/
  prob : (∀ i : P, Q i) → (∀ i : P, A i) → ℝ
  /-- All weights are nonnegative. -/
  prob_nonneg : ∀ q a, 0 ≤ prob q a
  /-- Sub-no-signaling marginal dominance across all player subsets. -/
  subNoSignaling : ∀ (S : Set P) (qS : ∀ i : S, Q i.val),
    ∃ μ : PMF (∀ i : S, A i.val), ∀ (q : ∀ i : P, Q i), (∀ i : S, q i.val = qS i) →
      ∀ (aS : ∀ i : S, A i.val),
        (∑ a : ∀ i : P, A i,
          open scoped Classical in if (fun i : S => a i.val) = aS then prob q a else 0) ≤
          (μ aS).toReal

namespace SubNoSignalingStrategy

variable {P : Type u} {Q : P → Type v} {A : P → Type w}
  [Fintype P] [DecidableEq P] [∀ i, Fintype (A i)]

/-- On every question tuple `q`, sub-no-signaling weights sum to at most `1` (`S = ∅`). -/
theorem sum_prob_le_one (S : SubNoSignalingStrategy P Q A) (q : ∀ i : P, Q i) :
    ∑ a : ∀ i : P, A i, S.prob q a ≤ 1 := by
  obtain ⟨μ, hμ⟩ := S.subNoSignaling ∅ (fun i => nomatch i.property)
  let e0 : ∀ i : (∅ : Set P), A i.val := fun i => nomatch i.property
  have h1 := hμ q (fun i => nomatch i.property) e0
  simp only [(show ∀ a : ∀ i : P, A i, (fun i : (∅ : Set P) => a i.val) = e0 from fun _ =>
    funext fun i => nomatch i.property), ↓reduceIte] at h1
  exact h1.trans (Cslib.Probability.PMF.toReal_apply_le_one μ e0)

/-- Every sub-no-signaling weight is at most `1`. -/
theorem prob_le_one (S : SubNoSignalingStrategy P Q A) (q : ∀ i : P, Q i) (a : ∀ i : P, A i) :
    S.prob q a ≤ 1 :=
  (Finset.single_le_sum (fun b _ => S.prob_nonneg q b) (Finset.mem_univ a)).trans
    (S.sum_prob_le_one q)

end SubNoSignalingStrategy

namespace HonestRefereeNoSignalingStrategy

variable {P : Type u} {Q : P → Type v} {A : P → Type w} [Fintype P] [DecidableEq P]
  [∀ i, Fintype (A i)] {G : KPlayerGame P Q A}

/-- Zero out unsupported question tuples to embed an honest-referee strategy. -/
noncomputable def toSubNoSignaling (S : HonestRefereeNoSignalingStrategy G) :
    SubNoSignalingStrategy P Q A :=
  open scoped Classical in
  { prob := fun q a => if q ∈ G.questions.support then (S.answers q a).toReal else 0
    prob_nonneg := fun _ _ => by split_ifs <;> positivity
    subNoSignaling := fun T qT => by
      by_cases hex : ∃ q₀ ∈ G.questions.support, ∀ i : T, q₀ i.val = qT i
      · obtain ⟨q₀, hq₀, hq₀T⟩ := hex
        refine ⟨(S.answers q₀).map (fun a (i : T) => a i.val), fun q hq aT => ?_⟩
        by_cases hqs : q ∈ G.questions.support
        · rw [← S.noSignaling T q q₀ hqs hq₀ fun i hi => (hq ⟨i, hi⟩).trans (hq₀T ⟨i, hi⟩).symm,
            PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => by
              split_ifs <;> simp [PMF.apply_ne_top]]
          refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
          by_cases ha : (fun i : T => a i.val) = aT <;> [simp [hqs, ha]; simp [ha, Ne.symm ha]]
        · simp [hqs]
      · let a₀ := (S.answers G.questions.support_nonempty.choose).support_nonempty.choose
        exact ⟨PMF.pure fun i : T => a₀ i.val, fun q hq _ => by
          simp [show q ∉ G.questions.support from fun hqs => hex ⟨q, hqs, hq⟩]⟩ }

/-- Pointwise evaluation of `HonestRefereeNoSignalingStrategy.toSubNoSignaling`. -/
@[simp, scoped grind =]
theorem toSubNoSignaling_prob (S : HonestRefereeNoSignalingStrategy G) (q : ∀ i : P, Q i)
    (a : ∀ i : P, A i) : S.toSubNoSignaling.prob q a = open scoped Classical in
      if q ∈ G.questions.support then (S.answers q a).toReal else 0 := by rw [toSubNoSignaling]

end HonestRefereeNoSignalingStrategy

namespace KPlayerGame

variable {P : Type u} {Q : P → Type v} {A : P → Type w} (G : KPlayerGame P Q A)

section HonestRefereeAndSubNS

/-- Winning probability of an honest-referee no-signaling strategy `S` in `G`. -/
noncomputable def honestRefereeNSWinProb (S : HonestRefereeNoSignalingStrategy G) : ℝ :=
  G.answersWinProb S.answers

/-- Unfolding equation for `KPlayerGame.honestRefereeNSWinProb`. -/
@[scoped grind =]
theorem honestRefereeNSWinProb_eq (S : HonestRefereeNoSignalingStrategy G) :
    G.honestRefereeNSWinProb S = G.answersWinProb S.answers := by rw [honestRefereeNSWinProb]

/-- Honest-referee winning probability is nonnegative. -/
theorem honestRefereeNSWinProb_nonneg (S : HonestRefereeNoSignalingStrategy G) :
    0 ≤ G.honestRefereeNSWinProb S := G.answersWinProb_nonneg _

/-- Honest-referee winning probability is at most `1`. -/
theorem honestRefereeNSWinProb_le_one (S : HonestRefereeNoSignalingStrategy G) :
    G.honestRefereeNSWinProb S ≤ 1 := G.answersWinProb_le_one _

/-- Honest-referee value `v_{hr-ns}(G)` ([Holmgren and Yang, Def. 3.3][HolmgrenYang2019]). -/
noncomputable def honestRefereeNSValue : ℝ :=
  ⨆ S : HonestRefereeNoSignalingStrategy G, G.honestRefereeNSWinProb S

/-- Unfolding equation for `KPlayerGame.honestRefereeNSValue`. -/
@[scoped grind =]
theorem honestRefereeNSValue_eq : G.honestRefereeNSValue =
    ⨆ S : HonestRefereeNoSignalingStrategy G, G.honestRefereeNSWinProb S := by
  rw [honestRefereeNSValue]

/-- Every honest-referee strategy wins with probability at most `G.honestRefereeNSValue`. -/
theorem honestRefereeNSWinProb_le_honestRefereeNSValue (S : HonestRefereeNoSignalingStrategy G) :
    G.honestRefereeNSWinProb S ≤ G.honestRefereeNSValue :=
  le_ciSup ⟨1, Set.forall_mem_range.mpr G.honestRefereeNSWinProb_le_one⟩ S

/-- Upper bound on `G.honestRefereeNSValue` from a uniform strategy bound. -/
theorem honestRefereeNSValue_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S : HonestRefereeNoSignalingStrategy G, G.honestRefereeNSWinProb S ≤ c) :
    G.honestRefereeNSValue ≤ c := Real.iSup_le h hc

/-- The honest-referee no-signaling value is nonnegative. -/
theorem honestRefereeNSValue_nonneg : 0 ≤ G.honestRefereeNSValue :=
  Real.iSup_nonneg G.honestRefereeNSWinProb_nonneg

/-- The honest-referee no-signaling value is at most `1`. -/
theorem honestRefereeNSValue_le_one : G.honestRefereeNSValue ≤ 1 :=
  G.honestRefereeNSValue_le zero_le_one G.honestRefereeNSWinProb_le_one

/-- Full no-signaling value is at most honest-referee no-signaling value. -/
theorem noSignalingValue_le_honestRefereeNSValue : G.noSignalingValue ≤ G.honestRefereeNSValue :=
  G.noSignalingValue_le G.honestRefereeNSValue_nonneg fun S =>
    G.honestRefereeNSWinProb_le_honestRefereeNSValue (S.toHonestReferee G)

/-- Product repetition of an honest-referee strategy wins with probability `w^n`. -/
theorem honestRefereeNSWinProb_pow [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (S : HonestRefereeNoSignalingStrategy G) :
    (G.pow n).honestRefereeNSWinProb (S.pow n) = G.honestRefereeNSWinProb S ^ n := by
  rw [honestRefereeNSWinProb_eq, honestRefereeNSWinProb_eq]
  exact G.answersWinProb_pow n S.answers

/-- **Holmgren-Yang Proposition 3.5** ([Holmgren and Yang, TR18-121, p. 10][HolmgrenYang2019]). -/
theorem pow_honestRefereeNSValue_le_honestRefereeNSValue_pow [Finite P] [∀ i, Finite (Q i)]
    (n : ℕ) :
    G.honestRefereeNSValue ^ n ≤ (G.pow n).honestRefereeNSValue :=
  pow_value_le_of_pow_winProb G.honestRefereeNSWinProb G.honestRefereeNSValue_nonneg
    (G.pow n).honestRefereeNSValue_nonneg G.honestRefereeNSWinProb_nonneg
    (fun h => h ▸ G.noSignalingValue_pow_zero ▸ (G.pow 0).noSignalingValue_le_honestRefereeNSValue)
    (fun _ => G.honestRefereeNSValue_le) fun S => G.honestRefereeNSWinProb_pow n S ▸
      (G.pow n).honestRefereeNSWinProb_le_honestRefereeNSValue (S.pow n)

variable [Fintype P] [DecidableEq P] [∀ i, Fintype (A i)]

/-- Winning probability of a sub-no-signaling strategy `S` in `G`. -/
noncomputable def subNoSignalingWinProb (S : SubNoSignalingStrategy P Q A) : ℝ :=
  open scoped Classical in (∑' q : ∀ i : P, Q i, G.questions q *
    ENNReal.ofReal (∑ a : ∀ i : P, A i, if G.accepts q a then S.prob q a else 0)).toReal

/-- Unfolding equation for `KPlayerGame.subNoSignalingWinProb`. -/
@[scoped grind =]
theorem subNoSignalingWinProb_eq (S : SubNoSignalingStrategy P Q A) :
    G.subNoSignalingWinProb S = open scoped Classical in (∑' q : ∀ i : P, Q i, G.questions q *
      ENNReal.ofReal (∑ a : ∀ i : P, A i, if G.accepts q a then S.prob q a else 0)).toReal := by
  rw [subNoSignalingWinProb]

/-- Sub-no-signaling winning probability is nonnegative. -/
theorem subNoSignalingWinProb_nonneg (S : SubNoSignalingStrategy P Q A) :
    0 ≤ G.subNoSignalingWinProb S := ENNReal.toReal_nonneg

/-- Sub-no-signaling winning probability is at most `1`. -/
theorem subNoSignalingWinProb_le_one (S : SubNoSignalingStrategy P Q A) :
    G.subNoSignalingWinProb S ≤ 1 := by
  classical
  rw [subNoSignalingWinProb_eq]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one <|
    (tsum_le_tsum (g := fun q => G.questions q * 1) fun q => mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_one.mpr <| (Finset.sum_le_sum fun a _ => by
        split_ifs <;> [exact le_rfl; exact S.prob_nonneg q a]).trans (S.sum_prob_le_one q))
      bot_le).trans_eq (by simp [PMF.tsum_coe])

/-- Explicit finite-sum formula for `subNoSignalingWinProb`. -/
theorem subNoSignalingWinProb_eq_sum [∀ i, Fintype (Q i)] [∀ q a, Decidable (G.accepts q a)]
    (S : SubNoSignalingStrategy P Q A) :
    G.subNoSignalingWinProb S = ∑ q : ∀ i : P, Q i, (G.questions q).toReal *
      ∑ a : ∀ i : P, A i, if G.accepts q a then S.prob q a else 0 := by
  classical
  rw [subNoSignalingWinProb_eq, tsum_fintype]
  ennreal_to_real
  refine Finset.sum_congr rfl fun q _ => congrArg _ <|
    (ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ => by
      split_ifs <;> [exact S.prob_nonneg q a; exact le_rfl])).trans <|
    Finset.sum_congr rfl fun a _ => by by_cases h : G.accepts q a <;> simp [h]

/-- Embedding an honest-referee strategy into sub-no-signaling preserves winning probability. -/
@[simp, scoped grind =]
theorem subNoSignalingWinProb_toSubNoSignaling (S : HonestRefereeNoSignalingStrategy G) :
    G.subNoSignalingWinProb S.toSubNoSignaling = G.honestRefereeNSWinProb S := by
  classical
  rw [subNoSignalingWinProb_eq, honestRefereeNSWinProb_eq, answersWinProb_eq,
    PMF.toOuterMeasure_bind_apply]
  refine congrArg ENNReal.toReal (tsum_congr fun q => ?_)
  by_cases hqs : q ∈ G.questions.support
  · rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun a _ => by
        split_ifs <;> [exact S.toSubNoSignaling.prob_nonneg q a; exact le_rfl]]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by
      by_cases hacc : G.accepts q a <;>
        simp [hacc, hqs, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)])
  · simp [(PMF.apply_eq_zero_iff G.questions q).mpr hqs]

/-- The **sub-no-signaling value** `v_sns(G)` ([Holmgren and Yang, Def. 3.1][HolmgrenYang2019]). -/
noncomputable def subNoSignalingValue : ℝ :=
  ⨆ S : SubNoSignalingStrategy P Q A, G.subNoSignalingWinProb S

/-- Unfolding equation for `KPlayerGame.subNoSignalingValue`. -/
@[scoped grind =]
theorem subNoSignalingValue_eq : G.subNoSignalingValue =
    ⨆ S : SubNoSignalingStrategy P Q A, G.subNoSignalingWinProb S := by rw [subNoSignalingValue]

/-- Every sub-no-signaling strategy wins with probability at most `G.subNoSignalingValue`. -/
theorem subNoSignalingWinProb_le_subNoSignalingValue (S : SubNoSignalingStrategy P Q A) :
    G.subNoSignalingWinProb S ≤ G.subNoSignalingValue :=
  le_ciSup ⟨1, Set.forall_mem_range.mpr G.subNoSignalingWinProb_le_one⟩ S

/-- Upper bound on `G.subNoSignalingValue` from a uniform strategy bound. -/
theorem subNoSignalingValue_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S : SubNoSignalingStrategy P Q A, G.subNoSignalingWinProb S ≤ c) :
    G.subNoSignalingValue ≤ c := Real.iSup_le h hc

/-- The sub-no-signaling value is nonnegative. -/
theorem subNoSignalingValue_nonneg : 0 ≤ G.subNoSignalingValue :=
  Real.iSup_nonneg G.subNoSignalingWinProb_nonneg

/-- The sub-no-signaling value is at most `1`. -/
theorem subNoSignalingValue_le_one : G.subNoSignalingValue ≤ 1 :=
  G.subNoSignalingValue_le zero_le_one G.subNoSignalingWinProb_le_one

scoped grind_pattern honestRefereeNSWinProb_nonneg => G.honestRefereeNSWinProb S
scoped grind_pattern honestRefereeNSWinProb_le_one => G.honestRefereeNSWinProb S
scoped grind_pattern honestRefereeNSWinProb_le_honestRefereeNSValue => G.honestRefereeNSWinProb S
scoped grind_pattern honestRefereeNSValue_nonneg => G.honestRefereeNSValue
scoped grind_pattern honestRefereeNSValue_le_one => G.honestRefereeNSValue
scoped grind_pattern subNoSignalingWinProb_nonneg => G.subNoSignalingWinProb S
scoped grind_pattern subNoSignalingWinProb_le_one => G.subNoSignalingWinProb S
scoped grind_pattern subNoSignalingWinProb_le_subNoSignalingValue => G.subNoSignalingWinProb S
scoped grind_pattern subNoSignalingValue_nonneg => G.subNoSignalingValue
scoped grind_pattern subNoSignalingValue_le_one => G.subNoSignalingValue

/-- Honest-referee no-signaling value is at most sub-no-signaling value. -/
theorem honestRefereeNSValue_le_subNoSignalingValue :
    G.honestRefereeNSValue ≤ G.subNoSignalingValue :=
  G.honestRefereeNSValue_le G.subNoSignalingValue_nonneg fun S =>
    G.subNoSignalingWinProb_toSubNoSignaling S ▸
      G.subNoSignalingWinProb_le_subNoSignalingValue S.toSubNoSignaling

/-- Linear-inequality characterization of sub-no-signaling weights. -/
theorem subNoSignaling_iff_forall_choice [∀ i, Nonempty (A i)]
    (p : (∀ i : P, Q i) → (∀ i : P, A i) → ℝ) (hp : ∀ q a, 0 ≤ p q a) :
    (∀ (S : Set P) (qS : ∀ i : S, Q i.val),
      ∃ μ : PMF (∀ i : S, A i.val), ∀ (q : ∀ i : P, Q i), (∀ i : S, q i.val = qS i) →
        ∀ (aS : ∀ i : S, A i.val), (∑ a : ∀ i : P, A i,
          open scoped Classical in if (fun i : S => a i.val) = aS then p q a else 0) ≤
          (μ aS).toReal) ↔
    (∀ (S : Set P) (qS : ∀ i : S, Q i.val) (f : (∀ i : S, A i.val) → ∀ i : P, Q i),
      (∀ aS (i : S), f aS i.val = qS i) →
      open scoped Classical in ∑ aS : ∀ i : S, A i.val, ∑ a : ∀ i : P, A i,
        (if (fun i : S => a i.val) = aS then p (f aS) a else 0) ≤ 1) := by
  classical
  refine ⟨fun h S qS f hf => ?_, fun h S qS => ?_⟩
  · obtain ⟨μ, hμ⟩ := h S qS
    exact (Finset.sum_le_sum fun aS _ => hμ (f aS) (hf aS) aS).trans_eq
      (Cslib.Probability.PMF.sum_toReal μ)
  · let extQ : Set (∀ i : P, Q i) := {q | ∀ i : S, q i.val = qS i}
    by_cases hne : extQ.Nonempty
    · let marg (q : ∀ i : P, Q i) (aS : ∀ i : S, A i.val) : ℝ :=
        ∑ a : ∀ i : P, A i, if (fun i : S => a i.val) = aS then p q a else 0
      have hmarg_nn (q) (aS) : 0 ≤ marg q aS :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hp _ _; exact le_rfl]
      have hbdd (aS) : BddAbove ((marg · aS) '' extQ) := ⟨1, by
        rintro _ ⟨q, hq, rfl⟩
        exact (Finset.single_le_sum (fun b _ => hmarg_nn q b) (Finset.mem_univ aS)).trans
          (h S qS (fun _ => q) fun _ => hq)⟩
      let m (aS : ∀ i : S, A i.val) : ℝ := sSup ((marg · aS) '' extQ)
      have hm_le (q) (hq : q ∈ extQ) (aS) : marg q aS ≤ m aS := le_csSup (hbdd aS) ⟨q, hq, rfl⟩
      have hsum_le : ∑ aS : ∀ i : S, A i.val, m aS ≤ 1 := by
        by_contra hgt
        let ε : ℝ := (∑ aS, m aS - 1) / (Fintype.card (∀ i : S, A i.val) + 1 : ℝ)
        have hε : 0 < ε := div_pos (sub_pos.mpr (not_le.mp hgt)) (by positivity)
        have hex (aS) : ∃ q ∈ extQ, m aS - ε < marg q aS := by
          obtain ⟨_, ⟨q, hq, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image _) (sub_lt_self _ hε)
          exact ⟨q, hq, hlt⟩
        choose f hf_mem hf_lt using hex
        have hsum_lt : ∑ aS, (m aS - ε) ≤ 1 :=
          (Finset.sum_le_sum fun aS _ => (hf_lt aS).le).trans (h S qS f hf_mem)
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
        have hmul : (Fintype.card (∀ i : S, A i.val) + 1 : ℝ) * ε = ∑ aS, m aS - 1 :=
          mul_div_cancel₀ _ (by positivity)
        linarith
      let a₀ : ∀ i : S, A i.val := fun i => Classical.choice (‹∀ i, Nonempty (A i)› i.val)
      let w (aS : ∀ i : S, A i.val) : ℝ := m aS + if aS = a₀ then 1 - ∑ b, m b else 0
      have hw_nn (aS) : 0 ≤ w aS :=
        add_nonneg ((hmarg_nn hne.choose aS).trans (hm_le hne.choose hne.choose_spec aS)) <| by
          split_ifs <;> linarith
      refine ⟨PMF.ofFintype (fun aS => ENNReal.ofReal (w aS)) <| by
        rw [← ENNReal.ofReal_sum_of_nonneg fun aS _ => hw_nn aS,
          show ∑ aS, w aS = 1 by simp [w, Finset.sum_add_distrib], ENNReal.ofReal_one],
        fun q hq aS => ?_⟩
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn aS)]
      exact (hm_le q hq aS).trans <| le_add_of_nonneg_right <| by split_ifs <;> linarith
    · exact ⟨PMF.pure fun i : S => Classical.choice (‹∀ i, Nonempty (A i)› i.val),
        fun q hq _ => absurd ⟨q, hq⟩ hne⟩

/-- On nonempty finite answer alphabets, `G.subNoSignalingValue` is attained by a strategy. -/
theorem exists_subNoSignalingWinProb_eq_subNoSignalingValue [∀ i, Nonempty (A i)] :
    ∃ S : SubNoSignalingStrategy P Q A, G.subNoSignalingWinProb S = G.subNoSignalingValue := by
  classical
  let K : Set ((∀ i : P, Q i) → (∀ i : P, A i) → ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ∩
      ⋂ (S : Set P) (qS : ∀ i : S, Q i.val) (f : (∀ i : S, A i.val) → ∀ i : P, Q i)
        (_ : ∀ aS (i : S), f aS i.val = qS i),
        {p | ∑ aS : ∀ i : S, A i.val, ∑ a : ∀ i : P, A i,
          (if (fun i : S => a i.val) = aS then p (f aS) a else 0) ≤ 1}
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).inter_right <|
      isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun f =>
        isClosed_iInter fun _ => isClosed_le (continuous_finsetSum _ fun aS _ =>
          continuous_finsetSum _ fun a _ => by
            by_cases h : (fun i : S => a i.val) = aS <;> simp only [h, ↓reduceIte] <;>
              [exact (continuous_apply a).comp (continuous_apply (f aS)); exact continuous_const])
          continuous_const
  let mkS (p : (∀ i : P, Q i) → (∀ i : P, A i) → ℝ) (hp : p ∈ K) : SubNoSignalingStrategy P Q A :=
    { prob := p, prob_nonneg := fun q a => (hp.1 q trivial a trivial).1
      subNoSignaling := (subNoSignaling_iff_forall_choice p fun q a =>
        (hp.1 q trivial a trivial).1).mpr fun S qS f hf => by
        have hm := hp.2
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hm
        exact hm S qS f hf }
  let obj (p : (∀ i : P, Q i) → (∀ i : P, A i) → ℝ) : ℝ :=
    ∑' q : ∀ i : P, Q i, (G.questions q).toReal *
      ∑ a : ∀ i : P, A i, if G.accepts q a then p q a else 0
  have hobj_cont : ContinuousOn obj K :=
    continuousOn_tsum (u := fun q => (G.questions q).toReal)
      (fun q => (continuous_const.mul <| continuous_finsetSum _ fun a _ => by
        by_cases h : G.accepts q a <;> simp only [h, ↓reduceIte] <;>
          [exact (continuous_apply a).comp (continuous_apply q); exact continuous_const]
        ).continuousOn)
      (Cslib.Probability.PMF.summable_toReal G.questions) fun q p hp => by
        have hnn : 0 ≤ ∑ a : ∀ i : P, A i, if G.accepts q a then p q a else 0 :=
          Finset.sum_nonneg fun a _ => by split_ifs <;> [exact (hp.1 q trivial a trivial).1; rfl]
        have hle1 : (∑ a : ∀ i : P, A i, if G.accepts q a then p q a else 0) ≤ 1 :=
          (Finset.sum_le_sum fun a _ => by
            split_ifs <;> [exact le_rfl; exact (hp.1 q trivial a trivial).1]).trans
            ((mkS p hp).sum_prob_le_one q)
        rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hnn)]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1
  have hobj_eq (S : SubNoSignalingStrategy P Q A) : G.subNoSignalingWinProb S = obj S.prob := by
    rw [subNoSignalingWinProb_eq]
    ennreal_to_real
    exact tsum_congr fun q => congrArg _ <| ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ => by
      split_ifs <;> [exact S.prob_nonneg q a; exact le_rfl])
  obtain ⟨p₀, hp₀K, hp₀_max⟩ := hK_compact.exists_isMaxOn
    ⟨fun _ _ => 0, fun _ _ _ _ => ⟨le_rfl, zero_le_one⟩, by simp⟩ hobj_cont
  let S₀ : SubNoSignalingStrategy P Q A := mkS p₀ hp₀K
  refine ⟨S₀, le_antisymm (G.subNoSignalingWinProb_le_subNoSignalingValue S₀)
    (G.subNoSignalingValue_le (G.subNoSignalingWinProb_nonneg S₀) fun S => ?_)⟩
  rw [hobj_eq S, hobj_eq S₀]
  exact hp₀_max ⟨fun q _ a _ => ⟨S.prob_nonneg q a, S.prob_le_one q a⟩, by
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using
      (subNoSignaling_iff_forall_choice S.prob S.prob_nonneg).mp S.subNoSignaling⟩

/-- A value-`1` sub-no-signaling strategy induces a value-`1` honest-referee strategy. -/
theorem exists_honestRefereeNSWinProb_eq_one_of_subNoSignaling {S : SubNoSignalingStrategy P Q A}
    (hS1 : G.subNoSignalingWinProb S = 1) :
    ∃ H : HonestRefereeNoSignalingStrategy G, G.honestRefereeNSWinProb H = 1 := by
  classical
  let g (r : ∀ i : P, Q i) : ℝ≥0∞ := ENNReal.ofReal (∑ a : ∀ i : P, A i, S.prob r a)
  have hg_le (r : ∀ i : P, Q i) : g r ≤ 1 := ENNReal.ofReal_le_one.mpr (S.sum_prob_le_one r)
  have htsum1 : ∑' r : ∀ i : P, Q i, G.questions r * g r = 1 :=
    le_antisymm ((tsum_le_tsum (g := G.questions) fun r =>
      mul_le_of_le_one_right' (hg_le r)).trans_eq G.questions.tsum_coe) <|
    ((ENNReal.ofReal_one.symm.trans (congrArg ENNReal.ofReal
      (subNoSignalingWinProb_eq G S ▸ hS1).symm)).trans_le ENNReal.ofReal_toReal_le).trans
    (tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal <|
      Finset.sum_le_sum fun a _ => by split_ifs <;> [exact le_rfl; exact S.prob_nonneg r a]) bot_le)
  have hsum_all (q : ∀ i : P, Q i) (hq : q ∈ G.questions.support) :
      ∑ a : ∀ i : P, A i, S.prob q a = 1 := by
    have hmul_eq : G.questions q * g q = G.questions q := by
      by_contra hne
      have h1' := (tsum_eq_add_tsum_ite (f := fun r => G.questions r * g r) q).symm.trans htsum1
      have h2' := (tsum_eq_add_tsum_ite (f := G.questions) q).symm.trans G.questions.tsum_coe
      exact lt_irrefl (1 : ℝ≥0∞) <| h1'.symm.trans_lt <| (ENNReal.add_lt_add_of_lt_of_le
        (ENNReal.add_ne_top.mp (h1'.trans_ne ENNReal.one_ne_top)).2
        (lt_of_le_of_ne (mul_le_of_le_one_right' (hg_le q)) hne)
        (tsum_le_tsum fun r => by
          by_cases hr : r = q <;> simp [hr, mul_le_of_le_one_right' (hg_le r)])).trans_eq h2'
    have hgq : g q = 1 := (ENNReal.mul_right_inj ((PMF.mem_support_iff G.questions q).mp hq)
      (PMF.apply_ne_top _ _)).mp (by simpa using hmul_eq)
    exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ => S.prob_nonneg q a)).symm.trans
      (by simpa [g] using congrArg ENNReal.toReal hgq)
  let a₀S := (S.subNoSignaling Set.univ fun i =>
    G.questions.support_nonempty.choose i.val).choose.support_nonempty.choose
  let ans (q : ∀ i : P, Q i) : PMF (∀ i : P, A i) :=
    if hq : q ∈ G.questions.support then
      PMF.ofFintype (fun a => ENNReal.ofReal (S.prob q a)) <| by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => S.prob_nonneg q _, hsum_all q hq,
          ENNReal.ofReal_one]
    else PMF.pure fun i => a₀S ⟨i, trivial⟩
  let H : HonestRefereeNoSignalingStrategy G := ⟨ans, fun T q₁ q₂ hq₁ hq₂ hq => by
    obtain ⟨μ, hμ⟩ := S.subNoSignaling T (fun i : T => q₁ i.val)
    have hmarg (q) (hqs : q ∈ G.questions.support) (hqT : ∀ i : T, q i.val = q₁ i.val) :
        (ans q).map (fun a (i : T) => a i.val) = μ := by
      have hsum_eq : (∑ aT, ∑ a, if (fun i : T => a i.val) = aT then S.prob q a else 0) =
          ∑ aT, (μ aT).toReal := by
        rw [Finset.sum_comm]
        simp [hsum_all q hqs, Cslib.Probability.PMF.sum_toReal]
      ext aT
      rw [PMF.map_apply, tsum_fintype, ← ENNReal.ofReal_toReal (PMF.apply_ne_top μ aT),
        ← (Finset.sum_eq_sum_iff_of_le fun b _ => hμ q hqT b).mp hsum_eq aT (Finset.mem_univ aT),
        ENNReal.ofReal_sum_of_nonneg fun a _ => by
          split_ifs <;> [exact S.prob_nonneg q a; exact le_rfl]]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [ans, hqs, ↓reduceDIte, PMF.ofFintype_apply, eq_comm]
        split_ifs <;> simp
    rw [hmarg q₁ hq₁ fun _ => rfl, hmarg q₂ hq₂ fun i => (hq i.val i.property).symm]⟩
  refine ⟨H, (G.subNoSignalingWinProb_toSubNoSignaling H).symm.trans <| hS1 ▸ ?_⟩
  rw [subNoSignalingWinProb_eq, subNoSignalingWinProb_eq]
  refine congrArg ENNReal.toReal (tsum_congr fun q => ?_)
  by_cases hqs : q ∈ G.questions.support
  · exact congrArg (G.questions q * ENNReal.ofReal ·) (Finset.sum_congr rfl fun a _ => by
      simp only [HonestRefereeNoSignalingStrategy.toSubNoSignaling_prob, hqs, ↓reduceIte, H, ans,
        ↓reduceDIte, PMF.ofFintype_apply, ENNReal.toReal_ofReal (S.prob_nonneg q a)])
  · simp [(PMF.apply_eq_zero_iff G.questions q).mpr hqs]

/-- **Holmgren-Yang Proposition 3.6** ([Holmgren and Yang, TR18-121, p. 10][HolmgrenYang2019]). -/
theorem subNoSignalingValue_eq_one_iff_honestRefereeNSValue_eq_one :
    G.subNoSignalingValue = 1 ↔ G.honestRefereeNSValue = 1 := by
  refine ⟨fun h1 => ?_, fun h1 => le_antisymm G.subNoSignalingValue_le_one
    (h1 ▸ G.honestRefereeNSValue_le_subNoSignalingValue)⟩
  by_cases hA : ∀ i : P, Nonempty (A i)
  · obtain ⟨S, hS⟩ := G.exists_subNoSignalingWinProb_eq_subNoSignalingValue
    obtain ⟨H, hH⟩ := G.exists_honestRefereeNSWinProb_eq_one_of_subNoSignaling (hS.trans h1)
    exact le_antisymm G.honestRefereeNSValue_le_one
      (hH ▸ G.honestRefereeNSWinProb_le_honestRefereeNSValue H)
  · obtain ⟨i₀, hi₀⟩ : ∃ i : P, IsEmpty (A i) := by
      simpa only [not_forall, not_nonempty_iff] using hA
    have : IsEmpty (SubNoSignalingStrategy P Q A) := ⟨fun S => hi₀.false <|
      (S.subNoSignaling Set.univ fun i => G.questions.support_nonempty.choose i.val
        ).choose.support_nonempty.choose ⟨i₀, trivial⟩⟩
    simp [subNoSignalingValue, Real.sSup_empty] at h1

end HonestRefereeAndSubNS

/-! ### Popescu-Rohrlich box separation on CHSH (`BarrettLindenMassarPironioPopescuRoberts2005`) -/

/-- **Popescu-Rohrlich box** ([Barrett et al.][BarrettLindenMassarPironioPopescuRoberts2005]). -/
noncomputable def prBox :
    KPlayerNoSignalingStrategy (Fin 2) (KPlayerXORGame.twoPlayerAlph Bool Bool)
      (KPlayerXORGame.twoPlayerAlph Bool Bool) :=
  KPlayerNoSignalingStrategy.ofSingleUpdate
    (fun q => (Probability.PMF.uniformOfFintype Bool).map fun r =>
      (piFinTwoEquiv (KPlayerXORGame.twoPlayerAlph Bool Bool)).symm (r, r ^^ (q 0 && q 1))) <| by
    intro i q _
    have hmap_xor (b : Bool) : (Probability.PMF.uniformOfFintype Bool).map (· ^^ b) =
        Probability.PMF.uniformOfFintype Bool := by
      refine PMF.ext fun y => ?_
      rw [show y = ((y ^^ b) ^^ b) by cases b <;> cases y <;> rfl,
        Cslib.Probability.PMF.map_apply_of_injective _ (fun r₁ r₂ h => by
          cases b <;> cases r₁ <;> cases r₂ <;> simp_all) (y ^^ b)]
      simp [Probability.PMF.uniformOfFintype_apply]
    fin_cases i
    · dsimp only [Fin.zero_eta]
      let g : Bool → ∀ j : {j : Fin 2 // j ≠ 0}, KPlayerXORGame.twoPlayerAlph Bool Bool j.val :=
        fun c j => match j with | ⟨0, hne⟩ => absurd rfl hne | ⟨1, _⟩ => c
      have h0 (x : Bool) :
          ((Probability.PMF.uniformOfFintype Bool).map fun r : Bool =>
              (piFinTwoEquiv (KPlayerXORGame.twoPlayerAlph Bool Bool)).symm (r, r ^^ x)).map
            (fun a (j : {j : Fin 2 // j ≠ 0}) => a j.val) =
          (Probability.PMF.uniformOfFintype Bool).map g := by
        rw [PMF.map_comp]
        conv_rhs => rw [← hmap_xor x, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun _ => funext fun ⟨j, hne⟩ => by
          fin_cases j <;> [exact absurd rfl hne; rfl])
      rw [h0 (q 0 && q 1), h0]
    · dsimp only [Fin.mk_one]
      rw [PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun _ => funext fun ⟨j, hne⟩ => by
        fin_cases j <;> [rfl; exact absurd rfl hne])

/-- Evaluation of `prBox.answers` on any binary question pair. -/
@[simp, scoped grind =]
theorem prBox_answers (q : ∀ i : Fin 2, KPlayerXORGame.twoPlayerAlph Bool Bool i) :
    prBox.answers q = (Probability.PMF.uniformOfFintype Bool).map fun r =>
      (piFinTwoEquiv (KPlayerXORGame.twoPlayerAlph Bool Bool)).symm (r, r ^^ (q 0 && q 1)) := by
  rw [prBox]
  rfl

/-- The Popescu-Rohrlich box wins CHSH with probability `1`. -/
theorem noSignalingWinProb_chsh_prBox :
    (ofTwoProverGame TwoProverGame.chsh).noSignalingWinProb prBox = 1 := by
  rw [noSignalingWinProb_eq, answersWinProb_eq, PMF.toOuterMeasure_bind_apply]
  have h1 (q : ∀ i : Fin 2, KPlayerXORGame.twoPlayerAlph Bool Bool i) :
      ((prBox.answers q).map (q, ·)).toOuterMeasure
        {qa | (ofTwoProverGame TwoProverGame.chsh).accepts qa.1 qa.2} = 1 := by
    rw [prBox_answers, PMF.map_comp, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_eq_one_iff]
    intro r _
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, ofTwoProverGame_accepts,
      TwoProverGame.chsh]
    change (r ^^ (r ^^ (q 0 && q 1))) = (q 0 && q 1)
    cases r <;> cases q 0 <;> cases q 1 <;> decide
  simp only [h1, mul_one, PMF.tsum_coe, ENNReal.toReal_one]

/-- **No-signaling value of CHSH is `1`**
([Barrett et al., Section I, p. 2][BarrettLindenMassarPironioPopescuRoberts2005]). -/
@[simp, scoped grind =]
theorem noSignalingValue_ofTwoProverGame_chsh :
    (ofTwoProverGame TwoProverGame.chsh).noSignalingValue = 1 :=
  le_antisymm (ofTwoProverGame TwoProverGame.chsh).noSignalingValue_le_one
    (noSignalingWinProb_chsh_prBox ▸
      (ofTwoProverGame TwoProverGame.chsh).noSignalingWinProb_le_noSignalingValue prBox)

/-- **Strict separation on CHSH**: `commutingValue = cos²(π / 8) < 1 = noSignalingValue`. -/
theorem commutingValue_lt_noSignalingValue_chsh :
    (ofTwoProverGame TwoProverGame.chsh).commutingValue <
      (ofTwoProverGame TwoProverGame.chsh).noSignalingValue := by
  rw [commutingValue_ofTwoProverGame, TwoProverGame.commutingValue_chsh,
    noSignalingValue_ofTwoProverGame_chsh]
  have hd : Real.sqrt 2 / 2 = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
    simpa [Real.cos_pi_div_four, show 2 * (Real.pi / 8) = Real.pi / 4 by ring] using
      Real.cos_two_mul (Real.pi / 8)
  nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-! ### Inline non-vacuity and boundary witnesses -/

private example :
    let G0 : KPlayerGame (Fin 0) (fun _ => Bool) (fun _ => Bool) :=
      { questions := PMF.pure Fin.elim0, accepts := fun _ _ => False }
    (ofTwoProverGame TwoProverGame.chsh).value < (ofTwoProverGame TwoProverGame.chsh).quantumValue ∧
    (ofTwoProverGame TwoProverGame.chsh).commutingValue <
      (ofTwoProverGame TwoProverGame.chsh).noSignalingValue ∧
    G0.noSignalingValue = 0 ∧ (G0.anchored 1).noSignalingValue = 0 ∧
    ghzGame.subNoSignalingValue = 1 := by
  intro G0
  have h0 : G0.noSignalingValue = 0 := le_antisymm
    (G0.noSignalingValue_le le_rfl fun _ => by simp [noSignalingWinProb_eq, answersWinProb_eq, G0])
    G0.noSignalingValue_nonneg
  exact ⟨by rw [value_ofTwoProverGame, quantumValue_ofTwoProverGame]
            exact TwoProverGame.value_chsh_lt_quantumValue_chsh,
    commutingValue_lt_noSignalingValue_chsh, h0, by simp [G0.noSignalingValue_anchored, h0],
    ghzGame.subNoSignalingValue_eq_one_iff_honestRefereeNSValue_eq_one.mpr <|
      le_antisymm ghzGame.honestRefereeNSValue_le_one
        ((quantumValue_ghzGame ▸ ghzGame.quantumValue_le_noSignalingValue).trans
          ghzGame.noSignalingValue_le_honestRefereeNSValue)⟩

end KPlayerGame

end Cslib.PCP
