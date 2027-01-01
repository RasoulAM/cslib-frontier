/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.SDP.BasicCSP
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Basic
public import Cslib.Probability.PMF
import CslibFrontier.Foundations.LinearAlgebra.GramVectors
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lasserre SDP hierarchy with global cardinality constraints

Defines global-cardinality CSPs (`CardinalitySpec`, `CardinalityGCSP`, `IsBalanced`,
`IsEpsBalanced`, `balancedOpt`, `minBalancedOpt`) and the `r`-round Lasserre SDP hierarchy
(`LasserreSolution`) with consistent `PMF` local distributions, moment vectors, and division-free
global cardinality constraints (`SatisfiesCardinality`), following
[RaghavendraTan2012, Section 3, pp. 7--9; Proposition 5.1, p. 11] and
[BarakRaghavendraSteurer2011, Sections 3.2--3.3, p. 8]. Proves relaxation soundness
(`balancedOpt_le_lasserreOpt`, `lasserreMinOpt_le_minBalancedOpt`), `BasicSdpSolution` projection
(`toBasicSdp_obj`), Boolean SoS bridge (`ofBoolSOS`, `ofBoolSOS_assignProb`), conditioning
(`conditionSet`, `conditionSucc`, `conditionSet_satisfiesCardinality`,
`sum_assignProb_mul_conditionSet_obj`, `sum_varProb_mul_conditionSucc_obj`), Boolean `{±1}` vector
extraction (`pairCutProb_eq_norm_sub_sq_div_four`, `inner_boolOrthVec_eq`), and PSD pairwise
covariance (`covMatrix_posSemidef`).

## References

* [P. Raghavendra, N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*][RaghavendraTan2012], Definitions 3.1--3.4, Section 3, and Proposition 5.1.
* [B. Barak, P. Raghavendra, D. Steurer, *Rounding Semidefinite Programming Hierarchies via Global
  Correlation*][BarakRaghavendraSteurer2011], Sections 3.2--3.3 (p. 8).
* [J. B. Lasserre, *An Explicit Exact SDP Relaxation for Nonlinear 0-1 Programs*][Lasserre2001].

Built atop `CslibFrontier` foundations by Samuel Schlesinger (`BasicCSP`, `SumOfSquares.Basic`,
`Probability.Conditioning.Observation`, `Probability.PMF.{Expect, Map, ToReal}`,
`Tactic.TotalDegree`), Karn Seth (`SheraliAdams.Basic`), Vincent Liew (`GramVectors`), and
Renfei Zhou (`Probability.PMF.Expect`), together with upstream `Cslib.Probability.PMF`.
-/

public section

open Finset Cslib.Probability Cslib.Probability.PMF Cslib.Logic.PL
open scoped RealInnerProductSpace BigOperators ENNReal

namespace Cslib.Algorithms.Optimization.SDP.Cardinality

/-! ### Subset assignment restriction, gluing, and joint probabilities -/
section SubsetAssign
variable {V D : Type*}
/-- Restrict a local assignment `γ : T → D` along `S ⊆ T`. -/
@[expose] def restrictAssign {S T : Finset V} (h : S ⊆ T) (γ : ↥T → D) : ↥S → D :=
  fun v => γ ⟨v.val, h v.property⟩
@[simp, scoped grind =] theorem restrictAssign_apply {S T : Finset V} (h : S ⊆ T) (γ : ↥T → D)
    (v : ↥S) : restrictAssign h γ v = γ ⟨v.val, h v.property⟩ := rfl
/-- Two local assignments `α : S → D` and `β : T → D` agree if they match on `S ∩ T`. -/
def AssignAgree {S T : Finset V} (α : ↥S → D) (β : ↥T → D) : Prop :=
  ∀ (v : V) (hS : v ∈ S) (hT : v ∈ T), α ⟨v, hS⟩ = β ⟨v, hT⟩
theorem assignAgree_iff {S T : Finset V} (α : ↥S → D) (β : ↥T → D) :
    AssignAgree α β ↔ ∀ (v : V) (hS : v ∈ S) (hT : v ∈ T), α ⟨v, hS⟩ = β ⟨v, hT⟩ := Iff.rfl
theorem AssignAgree.symm {S T : Finset V} {α : ↥S → D} {β : ↥T → D} (h : AssignAgree α β) :
    AssignAgree β α := fun v hT hS => (h v hS hT).symm
variable [DecidableEq V]
private def singletonEquiv (i : V) : D ≃ (↥({i} : Finset V) → D) where
  toFun a _ := a
  invFun α := α ⟨i, mem_singleton_self i⟩
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_, hv⟩ => by rcases mem_singleton.mp hv with rfl; rfl
theorem restrictAssign_pair_injective (S T : Finset V) :
    Function.Injective (fun γ : ↥(S ∪ T) → D =>
      (restrictAssign subset_union_left γ, restrictAssign subset_union_right γ)) :=
  fun _ _ h => funext fun ⟨v, hv⟩ => (mem_union.mp hv).elim
    (fun hvS => congrFun (congrArg Prod.fst h) ⟨v, hvS⟩)
    (fun hvT => congrFun (congrArg Prod.snd h) ⟨v, hvT⟩)
/-- Glue `α : S → D` and `β : T → D` onto `S ∪ T`, preferring `α` on `S ∩ T`. -/
@[expose] def glueAssign {S T : Finset V} (α : ↥S → D) (β : ↥T → D) : ↥(S ∪ T) → D :=
  fun v => if h : v.val ∈ S then α ⟨v.val, h⟩
    else β ⟨v.val, (mem_union.mp v.property).resolve_left h⟩
@[simp, scoped grind =] theorem restrictAssign_left_glueAssign {S T : Finset V} (α : ↥S → D)
    (β : ↥T → D) : restrictAssign subset_union_left (glueAssign α β) = α :=
  funext fun ⟨_, hv⟩ => by simp [restrictAssign, glueAssign, hv]
theorem restrictAssign_right_glueAssign {S T : Finset V} {α : ↥S → D} {β : ↥T → D}
    (h : AssignAgree α β) : restrictAssign subset_union_right (glueAssign α β) = β :=
  funext fun ⟨v, hv⟩ => by
    by_cases hvS : v ∈ S <;> simp [restrictAssign, glueAssign, hvS, (h v · hv)]
theorem restrictAssign_pair_eq_iff {S T : Finset V} (γ : ↥(S ∪ T) → D) (α : ↥S → D) (β : ↥T → D) :
    (restrictAssign subset_union_left γ = α ∧ restrictAssign subset_union_right γ = β) ↔
      AssignAgree α β ∧ γ = glueAssign α β :=
  ⟨fun ⟨h1, h2⟩ =>
    have hag : AssignAgree α β := fun v hS hT => by rw [← h1, ← h2]; rfl
    ⟨hag, restrictAssign_pair_injective S T (Prod.ext
      (h1.trans (restrictAssign_left_glueAssign ..).symm)
      (h2.trans (restrictAssign_right_glueAssign hag).symm))⟩,
   fun ⟨hag, h⟩ => h ▸ ⟨restrictAssign_left_glueAssign α β, restrictAssign_right_glueAssign hag⟩⟩
theorem assignAgree_glueAssign_left {S T₁ T₂ : Finset V} {α : ↥S → D} {α₁ : ↥T₁ → D}
    {α₂ : ↥T₂ → D} (h : AssignAgree α α₁) :
    AssignAgree (glueAssign α α₁) α₂ ↔ AssignAgree α α₂ ∧ AssignAgree α₁ α₂ := by
  refine ⟨fun hL => ⟨fun v hS h2 => by simpa [glueAssign, hS] using hL v (mem_union_left T₁ hS) h2,
      fun v h1 h2 => ?_⟩, fun ⟨h02, h12⟩ v hU h2 => ?_⟩
  · by_cases hS : v ∈ S <;>
      simpa [glueAssign, hS, (h v · h1)] using hL v (mem_union_right S h1) h2
  · by_cases hS : v ∈ S
    · simp [glueAssign, hS, h02 v hS h2]
    · simp [glueAssign, hS, h12 v ((mem_union.mp hU).resolve_left hS) h2]
theorem assignAgree_glueAssign_right {S T₁ T₂ : Finset V} {α : ↥S → D} {α₁ : ↥T₁ → D}
    {α₂ : ↥T₂ → D} (h : AssignAgree α₁ α₂) :
    AssignAgree α (glueAssign α₁ α₂) ↔ AssignAgree α α₁ ∧ AssignAgree α α₂ :=
  ⟨fun hR => let ⟨h1, h2⟩ := (assignAgree_glueAssign_left h).mp hR.symm; ⟨h1.symm, h2.symm⟩,
   fun ⟨h1, h2⟩ => ((assignAgree_glueAssign_left h).mpr ⟨h1.symm, h2.symm⟩).symm⟩
/-- Joint probability `Pr_{μ}[X_S = α ∧ X_T = β]` under `μ : PMF (↥(S ∪ T) → D)`. -/
noncomputable def jointAssignProb {S T : Finset V} (μ : PMF (↥(S ∪ T) → D))
    (α : ↥S → D) (β : ↥T → D) : ℝ :=
  open Classical in if AssignAgree α β then (μ (glueAssign α β)).toReal else 0
theorem jointAssignProb_def {S T : Finset V} (μ : PMF (↥(S ∪ T) → D)) (α : ↥S → D) (β : ↥T → D) :
    jointAssignProb μ α β =
      open Classical in if AssignAgree α β then (μ (glueAssign α β)).toReal else 0 := by rfl
theorem jointAssignProb_nonneg {S T : Finset V} (μ : PMF (↥(S ∪ T) → D))
    (α : ↥S → D) (β : ↥T → D) : 0 ≤ jointAssignProb μ α β := by
  classical dsimp only [jointAssignProb]; split_ifs <;> positivity
scoped grind_pattern jointAssignProb_nonneg => jointAssignProb μ α β
theorem jointAssignProb_of_agree {S T : Finset V} (μ : PMF (↥(S ∪ T) → D))
    {α : ↥S → D} {β : ↥T → D} (h : AssignAgree α β) :
    jointAssignProb μ α β = (μ (glueAssign α β)).toReal := by
  classical simp only [jointAssignProb, h, ↓reduceIte]
theorem jointAssignProb_of_not_agree {S T : Finset V} (μ : PMF (↥(S ∪ T) → D))
    {α : ↥S → D} {β : ↥T → D} (h : ¬ AssignAgree α β) : jointAssignProb μ α β = 0 := by
  classical simp only [jointAssignProb, h, ↓reduceIte]
theorem jointAssignProb_eq_map_apply {S T : Finset V} (μ : PMF (↥(S ∪ T) → D))
    (α : ↥S → D) (β : ↥T → D) :
    jointAssignProb μ α β = ((μ.map fun γ =>
      (restrictAssign subset_union_left γ,
       restrictAssign subset_union_right γ)) (α, β)).toReal := by
  by_cases h : AssignAgree α β
  · rw [jointAssignProb_of_agree μ h,
      show (α, β) = (restrictAssign subset_union_left (glueAssign α β),
        restrictAssign subset_union_right (glueAssign α β)) from
        Prod.ext (restrictAssign_left_glueAssign α β).symm (restrictAssign_right_glueAssign h).symm]
    exact congrArg ENNReal.toReal
      (map_apply_of_injective μ (restrictAssign_pair_injective S T) (glueAssign α β)).symm
  · rw [jointAssignProb_of_not_agree μ h, PMF.map_apply, ← ENNReal.toReal_zero]
    refine congrArg ENNReal.toReal (tsum_eq_zero_iff.mpr fun γ => ?_).symm
    split_ifs with heq
    · exact absurd ((restrictAssign_pair_eq_iff γ α β).mp (Prod.mk.inj heq.symm)).1 h
    · rfl
theorem jointAssignProb_pure {S T : Finset V} (σ : V → D) (α : ↥S → D) (β : ↥T → D) :
    jointAssignProb (PMF.pure (fun v : ↥(S ∪ T) => σ v.val)) α β =
      open Classical in if α = (fun v : ↥S => σ v.val) ∧ β = (fun v : ↥T => σ v.val)
        then 1 else 0 := by
  classical
  rw [jointAssignProb_eq_map_apply, show (PMF.pure _).map _ = PMF.pure _ from PMF.pure_bind _ _,
    PMF.pure_apply, show (restrictAssign subset_union_left (fun v : ↥(S ∪ T) => σ v.val),
      restrictAssign subset_union_right (fun v : ↥(S ∪ T) => σ v.val)) =
      (fun v : ↥S => σ v.val, fun v : ↥T => σ v.val) from rfl]
  by_cases h : α = (fun v : ↥S => σ v.val) ∧ β = (fun v : ↥T => σ v.val) <;>
    simp [h, Prod.mk.injEq]
end SubsetAssign

/-! ### Global cardinality specifications and balanced optima -/
/-- Global cardinality specification: vertex probability distribution `vertexWeight` and target
fraction vector `target` [RaghavendraTan2012, Definitions 3.1 and 3.3, p. 7]. -/
@[ext] structure CardinalitySpec (V D : Type*) [Fintype V] [Fintype D] where
  /-- Vertex probability distribution `W : V → ℝ`. -/
  vertexWeight : V → ℝ
  /-- Target domain fractions `c : D → ℝ`. -/
  target : D → ℝ
  /-- Every vertex weight is nonnegative. -/
  vertexWeight_nonneg : ∀ i, 0 ≤ vertexWeight i
  /-- Vertex weights sum to `1`. -/
  sum_vertexWeight : ∑ i : V, vertexWeight i = 1
  /-- Every target fraction is nonnegative. -/
  target_nonneg : ∀ a, 0 ≤ target a
  /-- Target fractions sum to `1`. -/
  sum_target : ∑ a : D, target a = 1
namespace CardinalitySpec
variable {V D : Type*} [Fintype V] [Fintype D]
/-- Uniform-vertex cardinality specification with target distribution `c`. -/
noncomputable def uniform [Nonempty V] (c : D → ℝ) (hc0 : ∀ a, 0 ≤ c a)
    (hc1 : ∑ a : D, c a = 1) : CardinalitySpec V D where
  vertexWeight _ := (Fintype.card V : ℝ)⁻¹
  target := c
  vertexWeight_nonneg _ := by positivity
  sum_vertexWeight := by simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := V))]
  target_nonneg := hc0
  sum_target := hc1
@[simp, scoped grind =] theorem uniform_vertexWeight [Nonempty V] (c : D → ℝ)
    (hc0 : ∀ a, 0 ≤ c a) (hc1 : ∑ a : D, c a = 1) (i : V) :
    (uniform (V := V) c hc0 hc1).vertexWeight i = (Fintype.card V : ℝ)⁻¹ := by rfl
@[simp, scoped grind =] theorem uniform_target [Nonempty V] (c : D → ℝ)
    (hc0 : ∀ a, 0 ≤ c a) (hc1 : ∑ a : D, c a = 1) (a : D) :
    (uniform (V := V) c hc0 hc1).target a = c a := by rfl
/-- Uniform bisection specification over `Bool` [RaghavendraTan2012, Definition 3.4, p. 7]. -/
noncomputable def bisection [Nonempty V] : CardinalitySpec V Bool :=
  uniform (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by norm_num)
@[simp, scoped grind =] theorem bisection_target [Nonempty V] (b : Bool) :
    (bisection (V := V)).target b = 1 / 2 := by rfl
@[simp, scoped grind =] theorem bisection_vertexWeight [Nonempty V] (i : V) :
    (bisection (V := V)).vertexWeight i = (Fintype.card V : ℝ)⁻¹ := by rfl
/-- Weighted fraction of vertices assigned value `a` by `σ`. -/
noncomputable def labelWeight (spec : CardinalitySpec V D) (σ : V → D) (a : D) : ℝ :=
  open Classical in ∑ i : V, if σ i = a then spec.vertexWeight i else 0
theorem labelWeight_def [DecidableEq D] (spec : CardinalitySpec V D) (σ : V → D) (a : D) :
    spec.labelWeight σ a = ∑ i : V, if σ i = a then spec.vertexWeight i else 0 := by
  classical exact sum_congr rfl fun i _ => by split_ifs <;> rfl
/-- Exact global cardinality satisfaction [RaghavendraTan2012, Definition 3.1, p. 7]. -/
def IsBalanced (spec : CardinalitySpec V D) (σ : V → D) : Prop :=
  ∀ a : D, spec.labelWeight σ a = spec.target a
theorem isBalanced_iff (spec : CardinalitySpec V D) (σ : V → D) :
    spec.IsBalanced σ ↔ ∀ a : D, spec.labelWeight σ a = spec.target a := Iff.rfl
/-- Approximate `ε`-balance of `σ` relative to `spec.target`. -/
def IsEpsBalanced (spec : CardinalitySpec V D) (ε : ℝ) (σ : V → D) : Prop :=
  ∀ a : D, |spec.labelWeight σ a - spec.target a| ≤ ε
theorem isEpsBalanced_iff (spec : CardinalitySpec V D) (ε : ℝ) (σ : V → D) :
    spec.IsEpsBalanced ε σ ↔ ∀ a : D, |spec.labelWeight σ a - spec.target a| ≤ ε := Iff.rfl
theorem IsBalanced.isEpsBalanced {spec : CardinalitySpec V D} {σ : V → D}
    (h : spec.IsBalanced σ) : spec.IsEpsBalanced 0 σ := fun a => by simp [h a]
theorem IsEpsBalanced.mono {spec : CardinalitySpec V D} {ε ε' : ℝ} {σ : V → D}
    (h : spec.IsEpsBalanced ε σ) (hle : ε ≤ ε') : spec.IsEpsBalanced ε' σ :=
  fun a => (h a).trans hle
end CardinalitySpec
/-- A weighted arity-`k` GCSP instance with a global cardinality specification
[RaghavendraTan2012, Definitions 3.1 and 3.3, p. 7]. -/
@[ext] structure CardinalityGCSP (V D : Type*) [Fintype V] [Fintype D] (k : ℕ) where
  /-- Underlying weighted generalized CSP instance. -/
  gcsp : WeightedGCSP V D k
  /-- Global cardinality specification on `V` and `D`. -/
  cardSpec : CardinalitySpec V D
namespace CardinalityGCSP
variable {V D : Type*} [Fintype V] [Fintype D] {k : ℕ}
/-- Maximum weighted payoff over balanced integral assignments. -/
noncomputable def balancedOpt (I : CardinalityGCSP V D k) : ℝ :=
  sSup (I.gcsp.eval '' {σ : V → D | I.cardSpec.IsBalanced σ})
theorem balancedOpt_def (I : CardinalityGCSP V D k) :
    I.balancedOpt = sSup (I.gcsp.eval '' {σ : V → D | I.cardSpec.IsBalanced σ}) := by rfl
/-- Minimum weighted payoff over balanced integral assignments. -/
noncomputable def minBalancedOpt (I : CardinalityGCSP V D k) : ℝ :=
  sInf (I.gcsp.eval '' {σ : V → D | I.cardSpec.IsBalanced σ})
theorem minBalancedOpt_def (I : CardinalityGCSP V D k) :
    I.minBalancedOpt = sInf (I.gcsp.eval '' {σ : V → D | I.cardSpec.IsBalanced σ}) := by rfl
theorem eval_le_balancedOpt (I : CardinalityGCSP V D k) {σ : V → D}
    (hσ : I.cardSpec.IsBalanced σ) : I.gcsp.eval σ ≤ I.balancedOpt :=
  le_csSup ((Set.toFinite _).image I.gcsp.eval).bddAbove ⟨σ, hσ, rfl⟩
theorem minBalancedOpt_le_eval (I : CardinalityGCSP V D k) {σ : V → D}
    (hσ : I.cardSpec.IsBalanced σ) : I.minBalancedOpt ≤ I.gcsp.eval σ :=
  csInf_le ((Set.toFinite _).image I.gcsp.eval).bddBelow ⟨σ, hσ, rfl⟩
theorem balancedOpt_le_integralOpt (I : CardinalityGCSP V D k)
    (hbal : ∃ σ, I.cardSpec.IsBalanced σ) : I.balancedOpt ≤ I.gcsp.integralOpt :=
  let ⟨σ₀, hσ₀⟩ := hbal
  csSup_le ⟨I.gcsp.eval σ₀, σ₀, hσ₀, rfl⟩ fun _ ⟨σ, _, h⟩ => h ▸ I.gcsp.eval_le_integralOpt σ
end CardinalityGCSP

/-! ### `r`-round Lasserre SDP hierarchy -/
/-- Feasible solution to the `r`-round Lasserre SDP hierarchy over variables `V`, domain `D`,
and real inner product space `E` [RaghavendraTan2012, Section 3, p. 8;
BarakRaghavendraSteurer2011, Sections 3.2--3.3, p. 8]. The moment-product identity `inner_vec_eq`
is enforced on pairs with `(S ∪ T).card ≤ r` (the local-distribution view of BRS11 Section 3.2 and
RT12 Section 3, weaker on `|S ∪ T| > r` than full degree-`2r` sum-of-squares while strengthening
positive conditioning and rounding bounds; `ofBoolSOS` embeds degree-`2r` Boolean sum-of-squares
pseudo-expectations into this structure). -/
structure LasserreSolution (V D : Type*) [DecidableEq V] (r : ℕ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Distinguished unit anchor vector `I` corresponding to `v_{∅, ∅}`. -/
  unitVec : E
  /-- Consistent local probability distribution `μ_S` on `S → D` for `|S| ≤ r`. -/
  localDist : ∀ (S : Finset V), S.card ≤ r → PMF (↥S → D)
  /-- Lasserre SDP vectors `v_{S, α}` for `|S| ≤ r` and `α : S → D`. -/
  vec : ∀ (S : Finset V), S.card ≤ r → (↥S → D) → E
  /-- Local distributions are consistent under subset restriction. -/
  localDist_consistent : ∀ {S T : Finset V} (hS : S.card ≤ r) (hT : T.card ≤ r) (hST : S ⊆ T),
    (localDist T hT).map (restrictAssign hST) = localDist S hS
  /-- The anchor vector equals the empty-set vector `v_{∅, ∅}`. -/
  unitVec_eq : unitVec = vec ∅ (by simp) isEmptyElim
  /-- Pairwise inner products match joint local probabilities on `S ∪ T`. -/
  inner_vec_eq : ∀ {S T : Finset V} (hST : (S ∪ T).card ≤ r) (α : ↥S → D) (β : ↥T → D),
    ⟪vec S ((card_le_card subset_union_left).trans hST) α,
     vec T ((card_le_card subset_union_right).trans hST) β⟫ =
      jointAssignProb (localDist (S ∪ T) hST) α β
namespace LasserreSolution
variable {V D : Type*} [DecidableEq V] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section Basic
variable (sol : LasserreSolution V D r E)
/-- Real-valued probability `Pr_{μ_S}[X_S = α]`. -/
noncomputable def assignProb (S : Finset V) (hS : S.card ≤ r) (α : ↥S → D) : ℝ :=
  (sol.localDist S hS α).toReal
theorem assignProb_def (S : Finset V) (hS : S.card ≤ r) (α : ↥S → D) :
    sol.assignProb S hS α = (sol.localDist S hS α).toReal := by rfl
theorem assignProb_nonneg (S : Finset V) (hS : S.card ≤ r) (α : ↥S → D) :
    0 ≤ sol.assignProb S hS α := ENNReal.toReal_nonneg
scoped grind_pattern assignProb_nonneg => sol.assignProb S hS α
theorem assignProb_le_one (S : Finset V) (hS : S.card ≤ r) (α : ↥S → D) :
    sol.assignProb S hS α ≤ 1 := toReal_apply_le_one _ _
scoped grind_pattern assignProb_le_one => sol.assignProb S hS α
@[simp] theorem sum_assignProb_eq_one [Fintype D] (S : Finset V) (hS : S.card ≤ r) :
    ∑ α : ↥S → D, sol.assignProb S hS α = 1 := sum_toReal _
@[simp, scoped grind =] theorem assignProb_empty (h0 : (∅ : Finset V).card ≤ r) :
    sol.assignProb ∅ h0 isEmptyElim = 1 := by
  have h1 := (sol.localDist ∅ h0).tsum_coe
  rw [tsum_fintype, Fintype.sum_unique,
    show (default : ↥(∅ : Finset V) → D) = isEmptyElim from Subsingleton.elim ..] at h1
  simp [assignProb, h1]
theorem localDist_eq_of_eq {S T : Finset V} (h : S = T) (hS : S.card ≤ r) (hT : T.card ≤ r)
    (α : ↥S → D) (β : ↥T → D) (hαβ : ∀ v (hv : v ∈ S), α ⟨v, hv⟩ = β ⟨v, h ▸ hv⟩) :
    sol.localDist S hS α = sol.localDist T hT β := by
  subst h; exact congrArg (sol.localDist S hS) (funext fun ⟨v, hv⟩ => hαβ v hv)
theorem vec_eq_of_eq {S T : Finset V} (h : S = T) (hS : S.card ≤ r) (hT : T.card ≤ r)
    (α : ↥S → D) (β : ↥T → D) (hαβ : ∀ v (hv : v ∈ S), α ⟨v, hv⟩ = β ⟨v, h ▸ hv⟩) :
    sol.vec S hS α = sol.vec T hT β := by
  subst h; exact congrArg (sol.vec S hS) (funext fun ⟨v, hv⟩ => hαβ v hv)
@[scoped grind =] theorem inner_vec_self (S : Finset V) (hS : S.card ≤ r) (α : ↥S → D) :
    ⟪sol.vec S hS α, sol.vec S hS α⟫ = sol.assignProb S hS α :=
  (sol.inner_vec_eq (by simpa using hS) α α).trans
    ((jointAssignProb_of_agree _ fun _ _ _ => rfl).trans <| congrArg ENNReal.toReal <|
      sol.localDist_eq_of_eq (union_self S) _ hS _ α fun _ hv => by
        simp [glueAssign, show _ ∈ S by simpa using hv])
@[simp, scoped grind =] theorem norm_vec_sq (S : Finset V) (hS : S.card ≤ r) (α : ↥S → D) :
    ‖sol.vec S hS α‖ ^ 2 = sol.assignProb S hS α := by
  rw [← real_inner_self_eq_norm_sq, sol.inner_vec_self]
theorem inner_vec_eq_zero_of_ne (S : Finset V) (hS : S.card ≤ r) {α β : ↥S → D} (hne : α ≠ β) :
    ⟪sol.vec S hS α, sol.vec S hS β⟫ = 0 :=
  (sol.inner_vec_eq (by simpa using hS) α β).trans
    (jointAssignProb_of_not_agree _ fun hag => hne (funext fun ⟨v, hv⟩ => hag v hv hv))
@[scoped grind =] theorem inner_unitVec_self : ⟪sol.unitVec, sol.unitVec⟫ = 1 := by
  rw [sol.unitVec_eq, sol.inner_vec_self, sol.assignProb_empty]
@[simp, scoped grind =] theorem norm_unitVec : ‖sol.unitVec‖ = 1 := by
  nlinarith [norm_nonneg sol.unitVec, real_inner_self_eq_norm_sq sol.unitVec,
    sol.inner_unitVec_self]
@[simp, scoped grind =] theorem inner_vec_unitVec (S : Finset V) (hS : S.card ≤ r) (α : ↥S → D) :
    ⟪sol.vec S hS α, sol.unitVec⟫ = sol.assignProb S hS α := by
  rw [sol.unitVec_eq]
  exact (sol.inner_vec_eq (by simpa using hS) α isEmptyElim).trans
    ((jointAssignProb_of_agree _ fun _ _ hE => absurd hE (notMem_empty _)).trans <|
      congrArg ENNReal.toReal <| sol.localDist_eq_of_eq (union_empty S) _ hS _ α fun _ hv => by
        simp [glueAssign, show _ ∈ S by simpa using hv])
@[simp] theorem sum_vec_eq_unitVec [Fintype D] (S : Finset V) (hS : S.card ≤ r) :
    ∑ α : ↥S → D, sol.vec S hS α = sol.unitVec := by
  classical
  have h1 : ⟪∑ α : ↥S → D, sol.vec S hS α, ∑ β : ↥S → D, sol.vec S hS β⟫ = 1 := by
    rw [sum_inner]
    simp_rw [inner_sum]
    rw [sum_congr rfl fun α _ => sum_eq_single_of_mem α (mem_univ α)
      fun β _ hβα => sol.inner_vec_eq_zero_of_ne S hS hβα.symm]
    simp [sol.sum_assignProb_eq_one]
  refine sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h1, sum_inner,
    sol.inner_unitVec_self]
  simp [sol.inner_vec_unitVec, sol.sum_assignProb_eq_one]
  norm_num

/-! ### Single-variable and pairwise marginals -/
/-- Single-variable marginal distribution `μ_i` on `D` (for `1 ≤ r`). -/
noncomputable def varDist (h1 : 1 ≤ r) (i : V) : PMF D :=
  (sol.localDist {i} (by simpa using h1)).map (singletonEquiv i).symm
theorem varDist_def (h1 : 1 ≤ r) (i : V) :
    sol.varDist h1 i =
      (sol.localDist {i} (by simpa using h1)).map fun α => α ⟨i, mem_singleton_self i⟩ := by rfl
@[simp, scoped grind =] theorem varDist_apply (h1 : 1 ≤ r) (i : V) (a : D) :
    sol.varDist h1 i a = sol.localDist {i} (by simpa using h1) (fun _ => a) :=
  map_apply_of_injective _ (singletonEquiv i).symm.injective (fun _ => a)
/-- Single-variable probability `Pr[X_i = a]`. -/
noncomputable def varProb (h1 : 1 ≤ r) (i : V) (a : D) : ℝ := (sol.varDist h1 i a).toReal
theorem varProb_def (h1 : 1 ≤ r) (i : V) (a : D) :
    sol.varProb h1 i a = (sol.varDist h1 i a).toReal := by rfl
@[scoped grind =] theorem varProb_eq_assignProb (h1 : 1 ≤ r) (i : V) (a : D) :
    sol.varProb h1 i a = sol.assignProb {i} (by simpa using h1) (fun _ => a) := by
  rw [varProb, varDist_apply, assignProb]
theorem varProb_nonneg (h1 : 1 ≤ r) (i : V) (a : D) : 0 ≤ sol.varProb h1 i a :=
  ENNReal.toReal_nonneg
scoped grind_pattern varProb_nonneg => sol.varProb h1 i a
theorem varProb_le_one (h1 : 1 ≤ r) (i : V) (a : D) : sol.varProb h1 i a ≤ 1 :=
  toReal_apply_le_one _ _
scoped grind_pattern varProb_le_one => sol.varProb h1 i a
@[simp] theorem sum_varProb_eq_one [Fintype D] (h1 : 1 ≤ r) (i : V) :
    ∑ a : D, sol.varProb h1 i a = 1 := sum_toReal _
/-- Single-variable SDP vector `v_{i, a}`. -/
noncomputable def varVec (h1 : 1 ≤ r) (i : V) (a : D) : E :=
  sol.vec {i} (by simpa using h1) (fun _ => a)
theorem varVec_def (h1 : 1 ≤ r) (i : V) (a : D) :
    sol.varVec h1 i a = sol.vec {i} (by simpa using h1) (fun _ => a) := by rfl
theorem varVec_orth (h1 : 1 ≤ r) (i : V) {a b : D} (hab : a ≠ b) :
    ⟪sol.varVec h1 i a, sol.varVec h1 i b⟫ = 0 :=
  sol.inner_vec_eq_zero_of_ne {i} (by simpa using h1) fun h =>
    hab (congrFun h ⟨i, mem_singleton_self i⟩)
@[simp] theorem sum_varVec_eq_unitVec [Fintype D] (h1 : 1 ≤ r) (i : V) :
    ∑ a : D, sol.varVec h1 i a = sol.unitVec :=
  (Fintype.sum_equiv (singletonEquiv i) _ (sol.vec {i} (by simpa using h1)) fun _ => rfl).trans
    (sol.sum_vec_eq_unitVec {i} (by simpa using h1))
@[simp, scoped grind =] theorem inner_varVec_unitVec (h1 : 1 ≤ r) (i : V) (a : D) :
    ⟪sol.varVec h1 i a, sol.unitVec⟫ = sol.varProb h1 i a := by
  rw [varVec, sol.inner_vec_unitVec, varProb_eq_assignProb]
theorem map_eval_localDist_eq_varDist {S : Finset V} (hS : S.card ≤ r) {i : V} (hi : i ∈ S) :
    (sol.localDist S hS).map (fun γ => γ ⟨i, hi⟩) =
      sol.varDist ((one_le_card.mpr ⟨i, hi⟩).trans hS) i := by
  rw [varDist, ← sol.localDist_consistent (by simpa using (one_le_card.mpr ⟨i, hi⟩).trans hS) hS
    (singleton_subset_iff.mpr hi), PMF.map_comp]; rfl
/-- Pairwise joint distribution `μ_{i, j}` on `D × D` (for `2 ≤ r`). -/
noncomputable def pairDist (h2 : 2 ≤ r) (i j : V) : PMF (D × D) :=
  (sol.localDist {i, j} (card_le_two.trans h2)).map fun α => (α ⟨i, by simp⟩, α ⟨j, by simp⟩)
theorem pairDist_def (h2 : 2 ≤ r) (i j : V) : sol.pairDist h2 i j =
    (sol.localDist {i, j} (card_le_two.trans h2)).map
      fun α => (α ⟨i, by simp⟩, α ⟨j, by simp⟩) := by rfl
/-- Pairwise probability `Pr[X_i = a ∧ X_j = b]`. -/
noncomputable def pairProb (h2 : 2 ≤ r) (i j : V) (a b : D) : ℝ :=
  (sol.pairDist h2 i j (a, b)).toReal
theorem pairProb_def (h2 : 2 ≤ r) (i j : V) (a b : D) :
    sol.pairProb h2 i j a b = (sol.pairDist h2 i j (a, b)).toReal := by rfl
theorem map_pair_localDist_eq_pairDist {S : Finset V} (hS : S.card ≤ r) (h2 : 2 ≤ r)
    {i j : V} (hi : i ∈ S) (hj : j ∈ S) :
    (sol.localDist S hS).map (fun γ => (γ ⟨i, hi⟩, γ ⟨j, hj⟩)) = sol.pairDist h2 i j := by
  rw [pairDist, ← sol.localDist_consistent (card_le_two.trans h2) hS
    (insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩), PMF.map_comp]; rfl
@[simp, scoped grind =] theorem pairDist_map_fst (h2 : 2 ≤ r) (i j : V) :
    (sol.pairDist h2 i j).map Prod.fst = sol.varDist (by omega) i := by
  rw [pairDist, PMF.map_comp]
  exact sol.map_eval_localDist_eq_varDist (card_le_two.trans h2) (by simp)
@[simp, scoped grind =] theorem pairDist_map_snd (h2 : 2 ≤ r) (i j : V) :
    (sol.pairDist h2 i j).map Prod.snd = sol.varDist (by omega) j := by
  rw [pairDist, PMF.map_comp]
  exact sol.map_eval_localDist_eq_varDist (card_le_two.trans h2) (by simp)
@[simp, scoped grind =] theorem pairDist_swap (h2 : 2 ≤ r) (i j : V) :
    (sol.pairDist h2 i j).map Prod.swap = sol.pairDist h2 j i := by
  rw [pairDist, PMF.map_comp]
  exact sol.map_pair_localDist_eq_pairDist (card_le_two.trans h2) h2 (by simp) (by simp)
theorem pairProb_symm (h2 : 2 ≤ r) (i j : V) (a b : D) :
    sol.pairProb h2 i j a b = sol.pairProb h2 j i b a := by
  rw [pairProb, pairProb, ← sol.pairDist_swap h2 i j]
  exact congrArg ENNReal.toReal (map_apply_of_injective _ Prod.swap_injective (a, b)).symm
@[simp, scoped grind =] theorem inner_varVec_eq_pairProb (h2 : 2 ≤ r) (i j : V) (a b : D) :
    ⟪sol.varVec (by omega) i a, sol.varVec (by omega) j b⟫ = sol.pairProb h2 i j a b := by
  have hU : (({i} : Finset V) ∪ {j}).card ≤ r := (card_union_le {i} {j}).trans (by simpa using h2)
  refine (sol.inner_vec_eq hU (fun _ => a) (fun _ => b)).trans ?_
  rw [jointAssignProb_eq_map_apply, pairProb, ← sol.map_pair_localDist_eq_pairDist hU h2
    (mem_union_left {j} (mem_singleton_self i)) (mem_union_right {i} (mem_singleton_self j))]
  let e := Equiv.prodCongr (singletonEquiv (D := D) i).symm (singletonEquiv (D := D) j).symm
  have hmap : ((sol.localDist ({i} ∪ {j}) hU).map fun γ =>
      (restrictAssign subset_union_left γ, restrictAssign subset_union_right γ)).map e =
      (sol.localDist ({i} ∪ {j}) hU).map fun γ =>
        (γ ⟨i, mem_union_left _ (mem_singleton_self i)⟩,
         γ ⟨j, mem_union_right _ (mem_singleton_self j)⟩) := by rw [PMF.map_comp]; rfl
  rw [← hmap]
  exact congrArg ENNReal.toReal (map_apply_of_injective _ e.injective (fun _ => a, fun _ => b)).symm
@[simp] theorem sum_pairProb_right [Fintype D] (h2 : 2 ≤ r) (i j : V) (a : D) :
    ∑ b : D, sol.pairProb h2 i j a b = sol.varProb (by omega) i a := by
  classical
  rw [varProb, ← sol.pairDist_map_fst h2 i j, map_apply_toReal, Fintype.sum_prod_type,
    sum_eq_single a (fun _ _ ha' => sum_eq_zero fun _ _ => by simp [Ne.symm ha']) (by simp)]
  simp [pairProb]

/-! ### Division-free global cardinality constraints and objectives -/
/-- Division-free global cardinality constraint: for `|S| + 1 ≤ r`, `α : S → D`, and `a : D`,
`∑ j, W j * Pr[X_S = α ∧ X_j = a] = c a * Pr[X_S = α]` [RaghavendraTan2012, Section 3, p. 8]. -/
def SatisfiesCardinality [Fintype V] [Fintype D] (spec : CardinalitySpec V D) : Prop :=
  ∀ (S : Finset V) (hS : S.card + 1 ≤ r) (α : ↥S → D) (a : D),
    ∑ j : V, spec.vertexWeight j *
        jointAssignProb (sol.localDist (S ∪ {j})
          ((card_union_le S {j}).trans (by simpa using hS))) α (fun _ => a) =
      spec.target a * sol.assignProb S (Nat.le_of_succ_le hS) α
theorem satisfiesCardinality_iff [Fintype V] [Fintype D] (spec : CardinalitySpec V D) :
    sol.SatisfiesCardinality spec ↔
      ∀ (S : Finset V) (hS : S.card + 1 ≤ r) (α : ↥S → D) (a : D),
        ∑ j : V, spec.vertexWeight j *
            jointAssignProb (sol.localDist (S ∪ {j})
              ((card_union_le S {j}).trans (by simpa using hS))) α (fun _ => a) =
          spec.target a * sol.assignProb S (Nat.le_of_succ_le hS) α := Iff.rfl
theorem SatisfiesCardinality.sum_vertexWeight_mul_varProb [Fintype V] [Fintype D]
    {sol : LasserreSolution V D r E} {spec : CardinalitySpec V D}
    (hcard : sol.SatisfiesCardinality spec) (h1 : 1 ≤ r) (a : D) :
    ∑ j : V, spec.vertexWeight j * sol.varProb h1 j a = spec.target a := by
  have h := hcard ∅ (by simpa using h1) isEmptyElim a
  rw [sol.assignProb_empty, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun j _ => congrArg (spec.vertexWeight j * ·) ?_
  rw [jointAssignProb_of_agree _ (fun _ hE => absurd hE (notMem_empty _)),
    varProb_eq_assignProb, assignProb]
  exact congrArg ENNReal.toReal (sol.localDist_eq_of_eq (empty_union {j}) _ _ _ _
    fun _ _ => by simp [glueAssign]) |>.symm
/-- Induced local distribution on `Fin k → D` for constraint `c` of a `WeightedGCSP`. -/
noncomputable def constraintDist {k : ℕ} (I : WeightedGCSP V D k) (hk : k ≤ r)
    (c : Fin I.constraints.length) : PMF (Fin k → D) :=
  (sol.localDist (univ.image (I.constraints.get c).scope)
    ((card_image_le.trans (by simp)).trans hk)).map
    fun γ t => γ ⟨(I.constraints.get c).scope t, mem_image_of_mem _ (mem_univ t)⟩
theorem constraintDist_def {k : ℕ} (I : WeightedGCSP V D k) (hk : k ≤ r)
    (c : Fin I.constraints.length) : sol.constraintDist I hk c =
      (sol.localDist (univ.image (I.constraints.get c).scope)
        ((card_image_le.trans (by simp)).trans hk)).map
        fun γ t => γ ⟨(I.constraints.get c).scope t, mem_image_of_mem _ (mem_univ t)⟩ := by rfl
/-- Lasserre SDP objective on `I : WeightedGCSP V D k` [RaghavendraTan2012, Section 3, p. 8]. -/
noncomputable def obj [Fintype D] {k : ℕ} (I : WeightedGCSP V D k) (hk : k ≤ r) : ℝ :=
  ∑ c : Fin I.constraints.length, (I.constraints.get c).weight *
    ∑ x : Fin k → D, (sol.constraintDist I hk c x).toReal * (I.constraints.get c).payoff x
theorem obj_def [Fintype D] {k : ℕ} (I : WeightedGCSP V D k) (hk : k ≤ r) :
    sol.obj I hk = ∑ c : Fin I.constraints.length, (I.constraints.get c).weight *
      ∑ x : Fin k → D, (sol.constraintDist I hk c x).toReal * (I.constraints.get c).payoff x := by
  rfl
theorem obj_le_totalWeight_mul [Fintype D] {k : ℕ} {I : WeightedGCSP V D k} {L U : ℝ} (hk : k ≤ r)
    (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) : sol.obj I hk ≤ I.totalWeight * U := by
  rw [obj, WeightedGCSP.totalWeight_eq_sum_fin, sum_mul]
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (I.nonnegWeights_iff_get.mp hw c)
  exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    ((I.payoffBounded_iff_get L U).mp hb c x).2 ENNReal.toReal_nonneg).trans_eq
    (by rw [← sum_mul, sum_toReal, one_mul])
theorem totalWeight_mul_le_obj [Fintype D] {k : ℕ} {I : WeightedGCSP V D k} {L U : ℝ} (hk : k ≤ r)
    (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) : I.totalWeight * L ≤ sol.obj I hk := by
  rw [obj, WeightedGCSP.totalWeight_eq_sum_fin, sum_mul]
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (I.nonnegWeights_iff_get.mp hw c)
  exact (by rw [← sum_mul, sum_toReal, one_mul] : L = ∑ x, _ * L).trans_le
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((I.payoffBounded_iff_get L U).mp hb c x).1 ENNReal.toReal_nonneg)

/-! ### Round restriction, integral embedding, and `BasicSdpSolution` projection -/
/-- Restrict an `r`-round Lasserre solution to `r' ≤ r`. -/
noncomputable def restrict {r' : ℕ} (hrr' : r' ≤ r) : LasserreSolution V D r' E where
  unitVec := sol.unitVec
  localDist S hS := sol.localDist S (hS.trans hrr')
  vec S hS := sol.vec S (hS.trans hrr')
  localDist_consistent hS hT hST := sol.localDist_consistent (hS.trans hrr') (hT.trans hrr') hST
  unitVec_eq := sol.unitVec_eq
  inner_vec_eq hST α β := sol.inner_vec_eq (hST.trans hrr') α β
@[simp, scoped grind =] theorem restrict_unitVec {r' : ℕ} (hrr' : r' ≤ r) :
    (sol.restrict hrr').unitVec = sol.unitVec := by rfl
@[simp, scoped grind =] theorem restrict_localDist {r' : ℕ} (hrr' : r' ≤ r) (S : Finset V)
    (hS : S.card ≤ r') : (sol.restrict hrr').localDist S hS = sol.localDist S (hS.trans hrr') := by
  rfl
@[simp, scoped grind =] theorem restrict_vec {r' : ℕ} (hrr' : r' ≤ r) (S : Finset V)
    (hS : S.card ≤ r') (α : ↥S → D) :
    (sol.restrict hrr').vec S hS α = sol.vec S (hS.trans hrr') α := by rfl
@[simp, scoped grind =] theorem restrict_pairDist {r' : ℕ} (hrr' : r' ≤ r) (h2 : 2 ≤ r')
    (i j : V) : (sol.restrict hrr').pairDist h2 i j = sol.pairDist (h2.trans hrr') i j := by rfl
@[simp, scoped grind =] theorem restrict_obj [Fintype D] {r' k : ℕ} (hrr' : r' ≤ r)
    (I : WeightedGCSP V D k) (hk : k ≤ r') :
    (sol.restrict hrr').obj I hk = sol.obj I (hk.trans hrr') := by rfl
@[simp, scoped grind =] theorem restrict_assignProb {r' : ℕ} (hrr' : r' ≤ r) (S : Finset V)
    (hS : S.card ≤ r') (α : ↥S → D) :
    (sol.restrict hrr').assignProb S hS α = sol.assignProb S (hS.trans hrr') α := by rfl
@[simp, scoped grind =] theorem restrict_varProb {r' : ℕ} (hrr' : r' ≤ r) (h1 : 1 ≤ r') (i : V)
    (a : D) : (sol.restrict hrr').varProb h1 i a = sol.varProb (h1.trans hrr') i a := by rfl
@[simp, scoped grind =] theorem restrict_pairProb {r' : ℕ} (hrr' : r' ≤ r) (h2 : 2 ≤ r')
    (i j : V) (a b : D) :
    (sol.restrict hrr').pairProb h2 i j a b = sol.pairProb (h2.trans hrr') i j a b := by rfl
theorem restrict_satisfiesCardinality [Fintype V] [Fintype D] {sol : LasserreSolution V D r E}
    {spec : CardinalitySpec V D} (hcard : sol.SatisfiesCardinality spec) {r' : ℕ} (hrr' : r' ≤ r) :
    (sol.restrict hrr').SatisfiesCardinality spec := fun S hS α a => hcard S (hS.trans hrr') α a
/-- Project an `r`-round Lasserre solution (`r ≥ max 2 k`) to a `BasicSdpSolution` on `I`. -/
noncomputable def toBasicSdp [Fintype D] {k : ℕ} (I : WeightedGCSP V D k) (h2 : 2 ≤ r)
    (hk : k ≤ r) : BasicSdpSolution I E where
  unitVec := sol.unitVec
  vec i a := sol.varVec (by omega) i a
  localDist c x := (sol.constraintDist I hk c x).toReal
  unitVec_norm := sol.norm_unitVec
  vec_orth i _ _ hab := sol.varVec_orth (by omega) i hab
  sum_vec_eq_unitVec i := sol.sum_varVec_eq_unitVec (by omega) i
  localDist_nonneg _ _ := ENNReal.toReal_nonneg
  localDist_sum_eq_one _ := sum_toReal _
  inner_eq_localPairProb c t s a b := by
    classical
    rw [sol.inner_varVec_eq_pairProb h2, localPairProb_def, pairProb,
      ← show (sol.constraintDist I hk c).map (fun x => (x t, x s)) =
          sol.pairDist h2 ((I.constraints.get c).scope t) ((I.constraints.get c).scope s) from by
        rw [constraintDist, PMF.map_comp]
        exact sol.map_pair_localDist_eq_pairDist ((card_image_le.trans (by simp)).trans hk) h2
          (mem_image_of_mem _ (mem_univ t)) (mem_image_of_mem _ (mem_univ s)), map_apply_toReal]
    exact sum_congr rfl fun x _ => by by_cases h : x t = a ∧ x s = b <;> simp [h, eq_comm]
@[simp, scoped grind =] theorem toBasicSdp_unitVec [Fintype D] {k : ℕ} (I : WeightedGCSP V D k)
    (h2 : 2 ≤ r) (hk : k ≤ r) : (sol.toBasicSdp I h2 hk).unitVec = sol.unitVec := by rfl
@[simp, scoped grind =] theorem toBasicSdp_vec [Fintype D] {k : ℕ} (I : WeightedGCSP V D k)
    (h2 : 2 ≤ r) (hk : k ≤ r) (i : V) (a : D) :
    (sol.toBasicSdp I h2 hk).vec i a = sol.varVec (by omega) i a := by rfl
@[simp, scoped grind =] theorem toBasicSdp_localDist [Fintype D] {k : ℕ} (I : WeightedGCSP V D k)
    (h2 : 2 ≤ r) (hk : k ≤ r) (c : Fin I.constraints.length) (x : Fin k → D) :
    (sol.toBasicSdp I h2 hk).localDist c x = (sol.constraintDist I hk c x).toReal := by rfl
@[simp, scoped grind =] theorem toBasicSdp_obj [Fintype D] {k : ℕ} (I : WeightedGCSP V D k)
    (h2 : 2 ≤ r) (hk : k ≤ r) : (sol.toBasicSdp I h2 hk).obj = sol.obj I hk := by
  rw [BasicSdpSolution.obj_def, obj_def]; rfl
theorem obj_le_sdpValue [Fintype D] {k : ℕ} (I : WeightedGCSP V D k) (h2 : 2 ≤ r) (hk : k ≤ r) :
    sol.obj I hk ≤ I.sdpValue :=
  (sol.toBasicSdp_obj I h2 hk) ▸ (sol.toBasicSdp I h2 hk).obj_le_sdpValue
/-- Finite-dimensional Euclidean realization with identical local distributions. -/
theorem exists_euclidean_same_localDist [Finite V] [Finite D] :
    ∃ (n : ℕ) (sol' : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
      ∀ (S : Finset V) (hS : S.card ≤ r), sol'.localDist S hS = sol.localDist S hS := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype D := Fintype.ofFinite D
  let Idx := Σ S : {S : Finset V // S.card ≤ r}, ↥S.val → D
  obtain ⟨w, hw⟩ := Cslib.exists_gram_vectors
    (fun p q : Idx => ⟪sol.vec p.1.val p.1.property p.2, sol.vec q.1.val q.1.property q.2⟫)
    (fun _ _ => real_inner_comm ..) fun x => by
      have h : 0 ≤ ‖∑ p : Idx, x p • sol.vec p.1.val p.1.property p.2‖ ^ 2 := sq_nonneg _
      rw [← real_inner_self_eq_norm_sq, sum_inner] at h
      exact h.trans_eq (sum_congr rfl fun p _ => by
        rw [inner_sum]
        exact sum_congr rfl fun q _ => by simp [inner_smul_left, inner_smul_right]; ring)
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let wFin (p : Idx) : EuclideanSpace ℝ (Fin (Fintype.card Idx)) :=
    WithLp.toLp 2 (fun k => (w p) (e.symm k))
  exact ⟨Fintype.card Idx,
    ⟨wFin ⟨⟨∅, by simp⟩, isEmptyElim⟩, sol.localDist, fun S hS α => wFin ⟨⟨S, hS⟩, α⟩,
      sol.localDist_consistent, rfl, fun hST α β => by
        rw [PiLp.inner_apply, Fintype.sum_equiv e.symm (fun k => ⟪(wFin _) k, (wFin _) k⟫)
          (fun i => ⟪(w _) i, (w _) i⟫) fun _ => rfl, ← PiLp.inner_apply, ← hw]
        exact sol.inner_vec_eq hST α β⟩, fun _ _ => rfl⟩
end Basic
/-- Embed an integral assignment `σ : V → D` into an `r`-round Lasserre solution. -/
noncomputable def ofIntegral (r : ℕ) {u : E} (hu : ‖u‖ = 1) (σ : V → D) :
    LasserreSolution V D r E where
  unitVec := u
  localDist S _ := PMF.pure (fun v : ↥S => σ v.val)
  vec S _ α := open Classical in if α = (fun v : ↥S => σ v.val) then u else 0
  localDist_consistent _ _ _ := PMF.pure_bind _ _
  unitVec_eq := by
    classical simp [Subsingleton.elim (isEmptyElim : ↥(∅ : Finset V) → D) (fun v => σ v.val)]
  inner_vec_eq {S T} _ α β := by
    classical
    rw [jointAssignProb_pure]
    by_cases hα : α = fun v : ↥S => σ v.val <;> by_cases hβ : β = fun v : ↥T => σ v.val <;>
      simp [hα, hβ, hu]
@[simp, scoped grind =] theorem ofIntegral_unitVec (r : ℕ) {u : E} (hu : ‖u‖ = 1) (σ : V → D) :
    (ofIntegral r hu σ).unitVec = u := by rfl
@[simp, scoped grind =] theorem ofIntegral_localDist (r : ℕ) {u : E} (hu : ‖u‖ = 1) (σ : V → D)
    (S : Finset V) (hS : S.card ≤ r) :
    (ofIntegral r hu σ).localDist S hS = PMF.pure (fun v : ↥S => σ v.val) := by rfl
theorem ofIntegral_vec (r : ℕ) {u : E} (hu : ‖u‖ = 1) (σ : V → D) (S : Finset V) (hS : S.card ≤ r)
    (α : ↥S → D) : (ofIntegral r hu σ).vec S hS α =
      open Classical in if α = (fun v : ↥S => σ v.val) then u else 0 := by rfl
@[simp, scoped grind =] theorem ofIntegral_assignProb [DecidableEq D] (r : ℕ) {u : E}
    (hu : ‖u‖ = 1) (σ : V → D) (S : Finset V) (hS : S.card ≤ r) (α : ↥S → D) :
    (ofIntegral r hu σ).assignProb S hS α = if α = (fun v : ↥S => σ v.val) then 1 else 0 := by
  classical rw [assignProb, ofIntegral_localDist, PMF.pure_apply]; split_ifs <;> simp
@[simp, scoped grind =] theorem ofIntegral_obj [Fintype D] (r : ℕ) {u : E} (hu : ‖u‖ = 1)
    (σ : V → D) {k : ℕ} (I : WeightedGCSP V D k) (hk : k ≤ r) :
    (ofIntegral r hu σ).obj I hk = I.eval σ := by
  classical
  rw [obj, WeightedGCSP.eval_eq_sum_fin]
  refine sum_congr rfl fun c _ => ?_
  rw [show (ofIntegral r hu σ).constraintDist I hk c =
      PMF.pure (fun t => σ ((I.constraints.get c).scope t)) from PMF.pure_bind _ _]
  simp only [PMF.pure_apply, WeightedPayoffConstraint.eval]
  rw [sum_eq_single (fun t => σ ((I.constraints.get c).scope t))
    (fun _ _ hx => by simp only [hx, ↓reduceIte, ENNReal.toReal_zero, zero_mul]) (by simp)]
  simp
theorem ofIntegral_satisfiesCardinality [Fintype V] [Fintype D] (r : ℕ) {u : E} (hu : ‖u‖ = 1)
    {spec : CardinalitySpec V D} {σ : V → D} (hσ : spec.IsBalanced σ) :
    (ofIntegral r hu σ).SatisfiesCardinality spec := by
  classical
  intro S hS α a
  have hpair (j : V) : jointAssignProb ((ofIntegral r hu σ).localDist (S ∪ {j})
      ((card_union_le S {j}).trans (by simpa using hS))) α (fun _ => a) =
      if α = (fun v : ↥S => σ v.val) ∧ σ j = a then 1 else 0 := by
    rw [ofIntegral_localDist, jointAssignProb_pure]
    simp [show ((fun _ : ↥({j} : Finset V) => a) = fun v => σ v.val) ↔ σ j = a from
      ⟨fun h => (congrFun h ⟨j, mem_singleton_self j⟩).symm,
        fun h => (singletonEquiv j).symm.injective (by simpa [singletonEquiv] using h.symm)⟩]
  rw [ofIntegral_assignProb]
  by_cases hα : α = fun v : ↥S => σ v.val
  · simp_rw [hpair, hα, true_and]
    simpa [mul_ite] using (spec.labelWeight_def σ a).symm.trans (hσ a)
  · simp_rw [hpair, hα]
    simp
end LasserreSolution
namespace CardinalityGCSP
variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] {k : ℕ}
/-- Optimal maximization value of the `r`-round Lasserre SDP with global cardinality constraints. -/
noncomputable def lasserreOpt (I : CardinalityGCSP V D k) (r : ℕ) (hk : k ≤ r) : ℝ :=
  sSup {v : ℝ | ∃ (n : ℕ) (sol : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
    sol.SatisfiesCardinality I.cardSpec ∧ sol.obj I.gcsp hk = v}
theorem lasserreOpt_def (I : CardinalityGCSP V D k) (r : ℕ) (hk : k ≤ r) :
    I.lasserreOpt r hk =
      sSup {v : ℝ | ∃ (n : ℕ) (sol : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
        sol.SatisfiesCardinality I.cardSpec ∧ sol.obj I.gcsp hk = v} := by rfl
/-- Optimal minimization value of the `r`-round Lasserre SDP with global cardinality constraints. -/
noncomputable def lasserreMinOpt (I : CardinalityGCSP V D k) (r : ℕ) (hk : k ≤ r) : ℝ :=
  sInf {v : ℝ | ∃ (n : ℕ) (sol : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
    sol.SatisfiesCardinality I.cardSpec ∧ sol.obj I.gcsp hk = v}
theorem lasserreMinOpt_def (I : CardinalityGCSP V D k) (r : ℕ) (hk : k ≤ r) :
    I.lasserreMinOpt r hk =
      sInf {v : ℝ | ∃ (n : ℕ) (sol : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
        sol.SatisfiesCardinality I.cardSpec ∧ sol.obj I.gcsp hk = v} := by rfl
section LasserreOpt
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem abs_obj_le_bound (I : CardinalityGCSP V D k) (hk : k ≤ r)
    (sol : LasserreSolution V D r E) :
    |sol.obj I.gcsp hk| ≤ ∑ c : Fin I.gcsp.constraints.length,
      |(I.gcsp.constraints.get c).weight| *
        ∑ x : Fin k → D, |(I.gcsp.constraints.get c).payoff x| :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun c _ => by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun x _ => ?_)
      (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) (toReal_apply_le_one _ _)
private theorem mem_lasserreObjSet (I : CardinalityGCSP V D k) (hk : k ≤ r)
    (sol : LasserreSolution V D r E) (hcard : sol.SatisfiesCardinality I.cardSpec) :
    sol.obj I.gcsp hk ∈ {v : ℝ | ∃ (n : ℕ) (s : LasserreSolution V D r (EuclideanSpace ℝ (Fin n))),
      s.SatisfiesCardinality I.cardSpec ∧ s.obj I.gcsp hk = v} := by
  obtain ⟨n, sol', hdist⟩ := sol.exists_euclidean_same_localDist
  exact ⟨n, sol', fun S hS α a => by
    simpa only [jointAssignProb_def, LasserreSolution.assignProb_def, hdist] using hcard S hS α a,
    by simp only [LasserreSolution.obj_def, LasserreSolution.constraintDist_def, hdist]⟩
theorem obj_le_lasserreOpt (I : CardinalityGCSP V D k) (hk : k ≤ r)
    (sol : LasserreSolution V D r E) (hcard : sol.SatisfiesCardinality I.cardSpec) :
    sol.obj I.gcsp hk ≤ I.lasserreOpt r hk :=
  le_csSup ⟨_, fun _ ⟨_, s, _, h⟩ => h ▸ (le_abs_self _).trans (abs_obj_le_bound I hk s)⟩
    (mem_lasserreObjSet I hk sol hcard)
theorem lasserreMinOpt_le_obj (I : CardinalityGCSP V D k) (hk : k ≤ r)
    (sol : LasserreSolution V D r E) (hcard : sol.SatisfiesCardinality I.cardSpec) :
    I.lasserreMinOpt r hk ≤ sol.obj I.gcsp hk :=
  csInf_le ⟨_, fun _ ⟨_, s, _, h⟩ =>
      h ▸ neg_le_of_neg_le ((neg_le_abs _).trans (abs_obj_le_bound I hk s))⟩
    (mem_lasserreObjSet I hk sol hcard)
end LasserreOpt
private theorem exists_ofIntegral_balanced (I : CardinalityGCSP V D k) (r : ℕ) (hk : k ≤ r)
    {σ : V → D} (hσ : I.cardSpec.IsBalanced σ) :
    ∃ sol : LasserreSolution V D r ℝ, sol.SatisfiesCardinality I.cardSpec ∧
      sol.obj I.gcsp hk = I.gcsp.eval σ :=
  ⟨LasserreSolution.ofIntegral r (u := (1 : ℝ)) (by simp) σ,
    LasserreSolution.ofIntegral_satisfiesCardinality r (by simp) hσ,
    LasserreSolution.ofIntegral_obj r (by simp) σ I.gcsp hk⟩
/-- Relaxation soundness for maximization: `balancedOpt ≤ lasserreOpt r`. -/
theorem balancedOpt_le_lasserreOpt (I : CardinalityGCSP V D k) (r : ℕ) (hk : k ≤ r)
    (hbal : ∃ σ, I.cardSpec.IsBalanced σ) : I.balancedOpt ≤ I.lasserreOpt r hk :=
  let ⟨σ₀, hσ₀⟩ := hbal
  csSup_le ⟨I.gcsp.eval σ₀, σ₀, hσ₀, rfl⟩ fun _ ⟨_, hσ, h⟩ =>
    let ⟨sol, hc, ho⟩ := exists_ofIntegral_balanced I r hk hσ
    h ▸ ho ▸ I.obj_le_lasserreOpt hk sol hc
/-- Relaxation soundness for minimization: `lasserreMinOpt r ≤ minBalancedOpt`. -/
theorem lasserreMinOpt_le_minBalancedOpt (I : CardinalityGCSP V D k) (r : ℕ) (hk : k ≤ r)
    (hbal : ∃ σ, I.cardSpec.IsBalanced σ) : I.lasserreMinOpt r hk ≤ I.minBalancedOpt :=
  let ⟨σ₀, hσ₀⟩ := hbal
  le_csInf ⟨I.gcsp.eval σ₀, σ₀, hσ₀, rfl⟩ fun _ ⟨_, hσ, h⟩ =>
    let ⟨sol, hc, ho⟩ := exists_ofIntegral_balanced I r hk hσ
    h ▸ ho ▸ I.lasserreMinOpt_le_obj hk sol hc
end CardinalityGCSP

/-! ### Bridge from Boolean Sum-of-Squares `PseudoExpectation`s (`ofBoolSOS`) -/
section BoolSOSBridge
open MvPolynomial
private noncomputable def boolLit {V : Type*} (v : V) (b : Bool) : MvPolynomial V ℝ :=
  if b then X v else 1 - X v
private theorem totalDegree_prod_boolLit_le {V : Type*} (s : Finset V) (f : V → Bool) :
    (∏ v ∈ s, boolLit v (f v)).totalDegree ≤ s.card :=
  (totalDegree_finsetProd _ _).trans <|
    (sum_le_card_nsmul s _ 1 fun v _ => by cases f v <;> total_degree [boolLit]).trans_eq (by simp)
private theorem pseudoExpectation_mul_boolLit_pair {V : Type*} {F : List (MvPolynomial V ℝ)}
    {d : ℕ} (E : SOS.PseudoExpectation F d) (hbool : ∀ v : V, X v ^ 2 - X v ∈ F)
    (v : V) (b₁ b₂ : Bool) (q : MvPolynomial V ℝ) (hq : q.totalDegree + 2 ≤ d) :
    E.toLinearMap (q * (boolLit v b₁ * boolLit v b₂)) =
      if b₁ = b₂ then E.toLinearMap (q * boolLit v b₁) else 0 := by
  have hz := E.map_mul_eq_zero _ (hbool v) q (by total_degree)
  cases b₁ <;> cases b₂ <;> simp only [boolLit, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  · rw [show q * ((1 - X v) * (1 - X v)) = q * (1 - X v) + q * (X v ^ 2 - X v) by ring,
      map_add, hz, add_zero]
  · rw [show q * ((1 - X v) * X v) = -(q * (X v ^ 2 - X v)) by ring, map_neg, hz, neg_zero]
  · rw [show q * (X v * (1 - X v)) = -(q * (X v ^ 2 - X v)) by ring, map_neg, hz, neg_zero]
  · rw [show q * (X v * X v) = q * X v + q * (X v ^ 2 - X v) by ring, map_add, hz, add_zero]
private theorem pseudoExpectation_prod_boolLit_mul {V : Type*} [DecidableEq V]
    {F : List (MvPolynomial V ℝ)} {d : ℕ} (E : SOS.PseudoExpectation F d)
    (hbool : ∀ v : V, X v ^ 2 - X v ∈ F) (g : V → Bool) (T : Finset V) :
    ∀ (S : Finset V) (f : V → Bool), S.card + T.card ≤ d →
      E.toLinearMap ((∏ v ∈ S, boolLit v (f v)) * ∏ v ∈ T, boolLit v (g v)) =
        if ∀ v ∈ S, v ∈ T → f v = g v then
          E.toLinearMap (∏ v ∈ S ∪ T, boolLit v (if v ∈ S then f v else g v))
        else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    intro S f _
    simp only [prod_empty, mul_one, notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      union_empty]
    exact congrArg E.toLinearMap (prod_congr rfl fun v hv => by simp [hv])
  | @insert w T hw ih =>
    intro S f hcard
    rw [card_insert_of_notMem hw] at hcard
    by_cases hwS : w ∈ S
    · let q := (∏ v ∈ S.erase w, boolLit v (f v)) * ∏ v ∈ T, boolLit v (g v)
      have hq' : q.totalDegree ≤ (S.erase w).card + T.card := (totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_prod_boolLit_le _ f) (totalDegree_prod_boolLit_le _ g))
      have hq : q.totalDegree + 2 ≤ d := by
        have := card_erase_of_mem hwS
        have := card_pos.mpr ⟨w, hwS⟩
        omega
      rw [← mul_prod_erase S _ hwS, prod_insert hw,
        show boolLit w (f w) * (∏ v ∈ S.erase w, boolLit v (f v)) *
            (boolLit w (g w) * ∏ v ∈ T, boolLit v (g v)) = q * (boolLit w (f w) * boolLit w (g w))
          by dsimp only [q]; ring,
        pseudoExpectation_mul_boolLit_pair E hbool w (f w) (g w) q hq]
      by_cases hfg : f w = g w
      · rw [ite_eq_left hfg, show q * boolLit w (f w) =
            (∏ v ∈ S, boolLit v (f v)) * ∏ v ∈ T, boolLit v (g v) by
            dsimp only [q]; rw [← mul_prod_erase S _ hwS]; ring,
          ih S f (by omega), show S ∪ insert w T = S ∪ T by ext v; simp [hwS]]
        exact if_congr ⟨fun h v hvS hv => (mem_insert.mp hv).elim (· ▸ hfg) (h v hvS),
          fun h v hvS hvT => h v hvS (mem_insert_of_mem hvT)⟩ rfl rfl
      · rw [ite_eq_right hfg, ite_eq_right fun h => hfg (h w hwS (mem_insert_self w T))]
    · let f' := Function.update f w (g w)
      rw [prod_insert hw, ← mul_assoc, show (∏ v ∈ S, boolLit v (f v)) * boolLit w (g w) =
            ∏ v ∈ insert w S, boolLit v (f' v) by
          rw [prod_insert hwS, mul_comm]
          exact congrArg₂ (· * ·) (by simp [f'])
            (prod_congr rfl fun v hv => by simp [f', ne_of_mem_of_not_mem hv hwS]),
        ih (insert w S) f' (by rw [card_insert_of_notMem hwS]; omega),
        show insert w S ∪ T = S ∪ insert w T by ext v; simp]
      refine if_congr ⟨fun h v hvS hvT => ?_, fun h v hvS hvT => ?_⟩
        (congrArg E.toLinearMap <| prod_congr rfl fun v _ => ?_) rfl
      · have hne : v ≠ w := ne_of_mem_of_not_mem hvS hwS
        simpa [f', hne] using h v (mem_insert_of_mem hvS) ((mem_insert.mp hvT).resolve_left hne)
      · have hne : v ≠ w := ne_of_mem_of_not_mem hvT hw
        simpa [f', hne] using h v ((mem_insert.mp hvS).resolve_left hne) (mem_insert_of_mem hvT)
      · by_cases hv : v = w
        · subst hv; simp [f', hwS]
        · by_cases hvS : v ∈ S <;> simp [f', hv, hvS]
variable {V : Type*} [DecidableEq V]
/-- Sherali–Adams conical junta indicator polynomial for `α : S → Bool`. -/
noncomputable def assignJunta (S : Finset V) (α : ↥S → Bool) : MvPolynomial V ℝ :=
  SheraliAdams.juntaPoly
    (S.filter fun v => if h : v ∈ S then α ⟨v, h⟩ = true else false)
    (S.filter fun v => if h : v ∈ S then α ⟨v, h⟩ = false else false)
theorem assignJunta_def (S : Finset V) (α : ↥S → Bool) :
    assignJunta S α = SheraliAdams.juntaPoly
      (S.filter fun v => if h : v ∈ S then α ⟨v, h⟩ = true else false)
      (S.filter fun v => if h : v ∈ S then α ⟨v, h⟩ = false else false) := by rfl
private theorem assignJunta_eq_prod_finset (S : Finset V) (α : ↥S → Bool) :
    assignJunta S α = ∏ v ∈ S, boolLit v (if h : v ∈ S then α ⟨v, h⟩ else false) := by
  rw [assignJunta_def, SheraliAdams.juntaPoly_def, ← prod_filter_mul_prod_filter_not S
    (fun v => if h : v ∈ S then α ⟨v, h⟩ = true else false)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun v hv => by
      simp [(mem_filter.mp hv).1, boolLit, show α ⟨v, (mem_filter.mp hv).1⟩ = true by
        simpa [(mem_filter.mp hv).1] using (mem_filter.mp hv).2])
    (prod_congr (ext fun v => by by_cases hv : v ∈ S <;> simp [hv]) fun v hv => by
      simp [(mem_filter.mp hv).1, boolLit, show α ⟨v, (mem_filter.mp hv).1⟩ = false by
        simpa [(mem_filter.mp hv).1] using (mem_filter.mp hv).2])
theorem totalDegree_assignJunta_le (S : Finset V) (α : ↥S → Bool) :
    (assignJunta S α).totalDegree ≤ S.card := by
  rw [assignJunta_eq_prod_finset]; exact totalDegree_prod_boolLit_le S _
theorem sum_assignJunta_eq_one (S : Finset V) : ∑ α : ↥S → Bool, assignJunta S α = 1 := by
  simp_rw [show ∀ α : ↥S → Bool, assignJunta S α = ∏ v : ↥S, boolLit v.val (α v) from fun α => by
    rw [assignJunta_eq_prod_finset, ← prod_attach S]
    exact prod_congr rfl fun v _ => by simp [v.property]]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun _ _ => by simp [boolLit]
theorem sum_assignJunta_restrict {S T : Finset V} (hST : S ⊆ T) (α : ↥S → Bool) :
    ∑ β ∈ univ.filter (fun β : ↥T → Bool => restrictAssign hST β = α), assignJunta T β =
      assignJunta S α := by
  let e : (↥(T \ S) → Bool) ≃ ↥(univ.filter fun β : ↥T → Bool => restrictAssign hST β = α) :=
    ⟨fun γ => ⟨fun v => if h : v.val ∈ S then α ⟨v.val, h⟩
        else γ ⟨v.val, mem_sdiff.mpr ⟨v.property, h⟩⟩,
      mem_filter.mpr ⟨mem_univ _, funext fun ⟨_, hv⟩ => by simp [hv]⟩⟩,
      fun β v => β.val ⟨v.val, (mem_sdiff.mp v.property).1⟩,
      fun _ => funext fun ⟨_, hv⟩ => by simp [(mem_sdiff.mp hv).2],
      fun ⟨_, hβ⟩ => Subtype.ext <| funext fun ⟨v, _⟩ => by
        by_cases hvS : v ∈ S <;> simp [hvS, ← (mem_filter.mp hβ).2]⟩
  rw [← sum_coe_sort, ← Fintype.sum_equiv e _ _ fun _ => rfl]
  simp_rw [show ∀ γ, assignJunta T (e γ).val =
      assignJunta S α * assignJunta (T \ S) γ from fun γ => by
    rw [assignJunta_eq_prod_finset, assignJunta_eq_prod_finset, assignJunta_eq_prod_finset,
      ← prod_sdiff hST, mul_comm]
    exact congrArg₂ (· * ·) (prod_congr rfl fun v hv => by simp [e, hv, hST hv])
      (prod_congr rfl fun v hv => by obtain ⟨h1, h2⟩ := mem_sdiff.mp hv; simp [e, h1, h2, hv]),
    ← mul_sum, sum_assignJunta_eq_one, mul_one]
variable {F : List (MvPolynomial V ℝ)}
/-- Product law for `assignJunta` under a degree-`d` Boolean `SOS.PseudoExpectation`. -/
theorem pseudoExpectation_mul_assignJunta {d : ℕ} (E : SOS.PseudoExpectation F d)
    (hbool : ∀ v : V, X v ^ 2 - X v ∈ F) {S T : Finset V} (hcard : S.card + T.card ≤ d)
    (α : ↥S → Bool) (β : ↥T → Bool) :
    E.toLinearMap (assignJunta S α * assignJunta T β) =
      open Classical in if AssignAgree α β then
        E.toLinearMap (assignJunta (S ∪ T) (glueAssign α β)) else 0 := by
  classical
  rw [assignJunta_eq_prod_finset, assignJunta_eq_prod_finset,
    pseudoExpectation_prod_boolLit_mul E hbool _ T S _ hcard]
  refine if_congr ⟨fun h v hS hT => by simpa [hS, hT] using h v hS hT,
      fun h v hS hT => by simpa [hS, hT] using h v hS hT⟩ ?_ rfl
  rw [assignJunta_eq_prod_finset]
  exact congrArg E.toLinearMap (prod_congr rfl fun v hv => by
    by_cases hS : v ∈ S
    · simp [hv, hS, glueAssign]
    · simp [hv, hS, (mem_union.mp hv).resolve_left hS, glueAssign])
theorem pseudoExpectation_assignJunta_nonneg {r : ℕ} (E : SOS.PseudoExpectation F (2 * r))
    (hbool : ∀ v : V, X v ^ 2 - X v ∈ F) {S : Finset V} (hS : S.card ≤ r) (α : ↥S → Bool) :
    0 ≤ E.toLinearMap (assignJunta S α) := by
  have hsq : E.toLinearMap (assignJunta S α ^ 2) = E.toLinearMap (assignJunta S α) := by
    rw [sq, pseudoExpectation_mul_assignJunta E hbool (by omega) α α]
    simp only [show AssignAgree α α from fun _ _ _ => rfl, ↓reduceIte, assignJunta_eq_prod_finset]
    exact congrArg E.toLinearMap (prod_congr (union_self S) fun v hv => by simp [glueAssign, hv])
  exact hsq ▸ E.map_sq_nonneg _
    ((Nat.mul_le_mul_left 2 (totalDegree_assignJunta_le S α)).trans (by omega))
private theorem exists_boolSOS_gram [Fintype V] {r : ℕ} (E : SOS.PseudoExpectation F (2 * r)) :
    ∃ w : (Σ S : {S : Finset V // S.card ≤ r}, ↥S.val → Bool) →
        EuclideanSpace ℝ (Σ S : {S : Finset V // S.card ≤ r}, ↥S.val → Bool),
      ∀ p q, E.toLinearMap (assignJunta p.1.val p.2 * assignJunta q.1.val q.2) = ⟪w p, w q⟫ :=
  Cslib.exists_gram_vectors _ (fun _ _ => by simp [mul_comm]) fun x => by
    let s : MvPolynomial V ℝ := ∑ p, x p • assignJunta p.1.val p.2
    have hdeg : 2 * s.totalDegree ≤ 2 * r := Nat.mul_le_mul_left 2 <| by
      have ha (p : Σ S : {S : Finset V // S.card ≤ r}, ↥S.val → Bool) :
          (assignJunta p.1.val p.2).totalDegree ≤ r :=
        (totalDegree_assignJunta_le p.1.val p.2).trans p.1.property
      total_degree
    have hq := E.map_sq_nonneg s hdeg
    simp_rw [s, sq, sum_mul, mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
      map_smul, smul_eq_mul] at hq
    exact hq
/-- Construct an `r`-round Boolean `LasserreSolution` from a degree-`2 * r` Boolean
`SOS.PseudoExpectation` via `SheraliAdams.juntaPoly` and `Cslib.exists_gram_vectors`. -/
noncomputable def LasserreSolution.ofBoolSOS [Fintype V] {r : ℕ}
    (E : SOS.PseudoExpectation F (2 * r)) (hbool : ∀ v : V, X v ^ 2 - X v ∈ F) :
    LasserreSolution V Bool r
      (EuclideanSpace ℝ (Σ S : {S : Finset V // S.card ≤ r}, ↥S.val → Bool)) :=
  let w := Classical.choose (exists_boolSOS_gram E)
  let dist (S : Finset V) (hS : S.card ≤ r) : PMF (↥S → Bool) :=
    PMF.ofFintype (fun α => ENNReal.ofReal (E.toLinearMap (assignJunta S α))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg
          (fun α _ => pseudoExpectation_assignJunta_nonneg E hbool hS α),
        ← map_sum, sum_assignJunta_eq_one, E.map_one, ENNReal.ofReal_one])
  { unitVec := w ⟨⟨∅, by simp⟩, isEmptyElim⟩
    localDist := dist
    vec := fun S hS α => w ⟨⟨S, hS⟩, α⟩
    localDist_consistent := fun {S T} hS hT hST => by
      ext α
      rw [PMF.map_apply, tsum_fintype, show dist S hS α = ∑ β : ↥T → Bool,
          if restrictAssign hST β = α then ENNReal.ofReal (E.toLinearMap (assignJunta T β))
          else 0 by
        dsimp only [dist]
        rw [PMF.ofFintype_apply, ← sum_assignJunta_restrict hST α, map_sum,
          ENNReal.ofReal_sum_of_nonneg
            (fun β _ => pseudoExpectation_assignJunta_nonneg E hbool hT β),
          sum_filter]]
      exact sum_congr rfl fun β _ => by
        by_cases h : α = restrictAssign hST β <;> simp [h, eq_comm, dist]
    unitVec_eq := rfl
    inner_vec_eq := fun {S T} hST α β => by
      have hS := (card_le_card subset_union_left).trans hST
      have hT := (card_le_card subset_union_right).trans hST
      rw [← Classical.choose_spec (exists_boolSOS_gram E) ⟨⟨S, hS⟩, α⟩ ⟨⟨T, hT⟩, β⟩,
        pseudoExpectation_mul_assignJunta E hbool (by omega) α β, jointAssignProb_def]
      by_cases hag : AssignAgree α β
      · simp [hag, dist, ENNReal.toReal_ofReal (pseudoExpectation_assignJunta_nonneg E hbool hST _)]
      · simp [hag] }
@[simp, scoped grind =] theorem LasserreSolution.ofBoolSOS_assignProb [Fintype V] {r : ℕ}
    (E : SOS.PseudoExpectation F (2 * r)) (hbool : ∀ v : V, X v ^ 2 - X v ∈ F)
    (S : Finset V) (hS : S.card ≤ r) (α : ↥S → Bool) :
    (LasserreSolution.ofBoolSOS E hbool).assignProb S hS α = E.toLinearMap (assignJunta S α) := by
  simp only [LasserreSolution.assignProb, LasserreSolution.ofBoolSOS, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (pseudoExpectation_assignJunta_nonneg E hbool hS α)]
end BoolSOSBridge

/-! ### Subset and single-variable conditioning with martingale preservation -/
namespace LasserreSolution
variable {V D : Type*} [DecidableEq V] {r : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section Conditioning
variable (sol : LasserreSolution V D r E)
private theorem mem_support_of_assignProb_pos {S : Finset V} {hS : S.card ≤ r} {α : ↥S → D}
    (h : 0 < sol.assignProb S hS α) : α ∈ (sol.localDist S hS).support :=
  (PMF.mem_support_iff _ _).mpr fun h0 => by
    linarith [show sol.assignProb S hS α = 0 from by simp [assignProb, h0]]
private theorem map_fst_restrictPair {S T : Finset V} (hS : S.card ≤ r) (hST : (S ∪ T).card ≤ r) :
    ((sol.localDist (S ∪ T) hST).map fun γ =>
      (restrictAssign subset_union_left γ, restrictAssign subset_union_right γ)).map Prod.fst =
        sol.localDist S hS := by
  rw [PMF.map_comp]; exact sol.localDist_consistent hS hST subset_union_left
/-- Associativity of `jointAssignProb` across three subsets `S`, `T₁`, `T₂`. -/
theorem jointAssignProb_glue_assoc {S T₁ T₂ : Finset V}
    (h1 : ((S ∪ T₁) ∪ T₂).card ≤ r) (h2 : (S ∪ (T₁ ∪ T₂)).card ≤ r)
    (α : ↥S → D) (α₁ : ↥T₁ → D) (α₂ : ↥T₂ → D) :
    (open Classical in if AssignAgree α α₁ then
      jointAssignProb (sol.localDist ((S ∪ T₁) ∪ T₂) h1) (glueAssign α α₁) α₂ else 0) =
    (open Classical in if AssignAgree α₁ α₂ then
      jointAssignProb (sol.localDist (S ∪ (T₁ ∪ T₂)) h2) α (glueAssign α₁ α₂) else 0) := by
  classical
  simp_rw [jointAssignProb_def]
  by_cases ha : AssignAgree α α₁ <;> by_cases h12 : AssignAgree α₁ α₂
  · rw [ite_eq_left ha, ite_eq_left h12, assignAgree_glueAssign_left ha,
      assignAgree_glueAssign_right h12]
    by_cases h02 : AssignAgree α α₂
    · simp only [ha, h12, h02, and_self, ↓reduceIte]
      exact congrArg ENNReal.toReal (sol.localDist_eq_of_eq (union_assoc S T₁ T₂) h1 h2 _ _
        fun v _ => by
          by_cases hvS : v ∈ S
          · simp [glueAssign, hvS, mem_union_left T₁ hvS]
          · by_cases hv1 : v ∈ T₁ <;> simp [glueAssign, hvS, hv1])
    · simp [h02]
  · simp [ha, h12, assignAgree_glueAssign_left ha]
  · simp [ha, h12, assignAgree_glueAssign_right h12]
  · simp [ha, h12]
private theorem jointAssignProb_glue_triple {S T₁ T₂ : Finset V}
    (h1 : ((S ∪ T₁) ∪ (S ∪ T₂)).card ≤ r) (h2 : (S ∪ (T₁ ∪ T₂)).card ≤ r)
    (α : ↥S → D) (α₁ : ↥T₁ → D) (α₂ : ↥T₂ → D) :
    (open Classical in if AssignAgree α α₁ ∧ AssignAgree α α₂ then
      jointAssignProb (sol.localDist ((S ∪ T₁) ∪ (S ∪ T₂)) h1)
        (glueAssign α α₁) (glueAssign α α₂) else 0) =
    (open Classical in if AssignAgree α₁ α₂ then
      jointAssignProb (sol.localDist (S ∪ (T₁ ∪ T₂)) h2) α (glueAssign α₁ α₂) else 0) := by
  classical
  have heq : (S ∪ T₁) ∪ (S ∪ T₂) = (S ∪ T₁) ∪ T₂ := by ext v; simp [or_left_comm]
  rw [← sol.jointAssignProb_glue_assoc (heq ▸ h1) h2 α α₁ α₂]
  simp_rw [jointAssignProb_def]
  by_cases ha1 : AssignAgree α α₁
  · by_cases ha2 : AssignAgree α α₂
    · rw [ite_eq_left ⟨ha1, ha2⟩, ite_eq_left ha1, assignAgree_glueAssign_left ha1,
        assignAgree_glueAssign_right ha2, assignAgree_glueAssign_right ha2,
        assignAgree_glueAssign_left ha1]
      have hself : AssignAgree α α := fun _ _ _ => rfl
      by_cases h12 : AssignAgree α₁ α₂
      · simp only [ha1.symm, ha2, h12, hself, and_self, ↓reduceIte]
        exact congrArg ENNReal.toReal (sol.localDist_eq_of_eq heq h1 (heq ▸ h1) _ _ fun v _ => by
          by_cases hv1 : v ∈ S ∪ T₁
          · simp [glueAssign, hv1]
          · simp [glueAssign, hv1, show v ∉ S from fun hS => hv1 (mem_union_left T₁ hS)])
      · simp [h12]
    · simp [ha1, ha2, assignAgree_glueAssign_left ha1]
  · simp [ha1]
/-- Conditioning an `r`-round Lasserre solution on `X_S = α` (`|S| + r' ≤ r`, `Pr[X_S = α] > 0`)
produces an `r'`-round Lasserre solution [RaghavendraTan2012, Section 3, pp. 8--9]. -/
noncomputable def conditionSet (S : Finset V) {r' : ℕ} (hSr : S.card + r' ≤ r) (α : ↥S → D)
    (hpos : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α) :
    LasserreSolution V D r' E :=
  let hS : S.card ≤ r := (Nat.le_add_right S.card r').trans hSr
  let hST {T : Finset V} (hT : T.card ≤ r') : (S ∪ T).card ≤ r :=
    (card_union_le S T).trans ((Nat.add_le_add_left hT S.card).trans hSr)
  let condDist (T : Finset V) (hT : T.card ≤ r') : PMF (↥T → D) :=
    conditionalSnd ((sol.localDist (S ∪ T) (hST hT)).map fun γ =>
      (restrictAssign subset_union_left γ, restrictAssign subset_union_right γ)) α
  { unitVec := (1 / Real.sqrt (sol.assignProb S hS α)) • sol.vec S hS α
    localDist := condDist
    vec := fun T hT β => open Classical in (1 / Real.sqrt (sol.assignProb S hS α)) •
      if AssignAgree α β then sol.vec (S ∪ T) (hST hT) (glueAssign α β) else 0
    localDist_consistent := fun hT₁ hT₂ hsub => by
      dsimp only [condDist]
      rw [← map_conditionalSnd_eq, PMF.map_comp, map_conditionalSnd_eq,
        ← sol.localDist_consistent (hST hT₁) (hST hT₂) (union_subset_union_right hsub),
        PMF.map_comp]; rfl
    unitVec_eq := by
      classical
      congr 1
      simp only [show AssignAgree α (isEmptyElim : ↥(∅ : Finset V) → D) from
        fun _ _ hE => absurd hE (notMem_empty _), ↓reduceIte]
      exact sol.vec_eq_of_eq (union_empty S).symm hS _ α _ fun _ hv => by simp [glueAssign, hv]
    inner_vec_eq := fun {T₁ T₂} hT α₁ α₂ => by
      classical
      have hU : ((S ∪ T₁) ∪ (S ∪ T₂)).card ≤ r := by
        rw [show (S ∪ T₁) ∪ (S ∪ T₂) = S ∪ (T₁ ∪ T₂) by ext v; simp [or_left_comm]]; exact hST hT
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, ← mul_assoc,
        one_div_mul_one_div, Real.mul_self_sqrt hpos.le,
        show ⟪if AssignAgree α α₁ then sol.vec (S ∪ T₁) _ (glueAssign α α₁) else 0,
            if AssignAgree α α₂ then sol.vec (S ∪ T₂) _ (glueAssign α α₂) else 0⟫ =
          if AssignAgree α α₁ ∧ AssignAgree α α₂ then
            jointAssignProb (sol.localDist ((S ∪ T₁) ∪ (S ∪ T₂)) hU)
              (glueAssign α α₁) (glueAssign α α₂) else 0 by
          by_cases h1 : AssignAgree α α₁ <;> by_cases h2 : AssignAgree α α₂ <;>
            simp [h1, h2, sol.inner_vec_eq hU],
        sol.jointAssignProb_glue_triple hU (hST hT) α α₁ α₂]
      by_cases h12 : AssignAgree α₁ α₂
      · have hfst := sol.map_fst_restrictPair hS (hST hT)
        simp only [h12, ↓reduceIte, jointAssignProb_of_agree _ h12, condDist,
          conditionalSnd_apply _ α (hfst ▸ sol.mem_support_of_assignProb_pos hpos), hfst,
          ENNReal.toReal_div, jointAssignProb_eq_map_apply, assignProb, one_div_mul_eq_div]
      · simp only [h12, ↓reduceIte, mul_zero, jointAssignProb_of_not_agree _ h12] }
theorem conditionSet_unitVec (S : Finset V) {r' : ℕ} (hSr : S.card + r' ≤ r) (α : ↥S → D)
    (hpos : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α) :
    (sol.conditionSet S hSr α hpos).unitVec =
      (1 / Real.sqrt (sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α)) •
        sol.vec S ((Nat.le_add_right S.card r').trans hSr) α := by rfl
theorem conditionSet_vec (S : Finset V) {r' : ℕ} (hSr : S.card + r' ≤ r) (α : ↥S → D)
    (hpos : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α) (T : Finset V)
    (hT : T.card ≤ r') (β : ↥T → D) :
    (sol.conditionSet S hSr α hpos).vec T hT β = open Classical in
      (1 / Real.sqrt (sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α)) •
        if AssignAgree α β then sol.vec (S ∪ T)
          ((card_union_le S T).trans ((Nat.add_le_add_left hT S.card).trans hSr)) (glueAssign α β)
        else 0 := by rfl
theorem conditionSet_assignProb (S : Finset V) {r' : ℕ} (hSr : S.card + r' ≤ r) (α : ↥S → D)
    (hpos : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α)
    (T : Finset V) (hT : T.card ≤ r') (β : ↥T → D) :
    (sol.conditionSet S hSr α hpos).assignProb T hT β =
      jointAssignProb (sol.localDist (S ∪ T)
        ((card_union_le S T).trans ((Nat.add_le_add_left hT S.card).trans hSr))) α β /
        sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α := by
  have hfst := sol.map_fst_restrictPair ((Nat.le_add_right S.card r').trans hSr)
    ((card_union_le S T).trans ((Nat.add_le_add_left hT S.card).trans hSr))
  rw [assignProb, conditionSet]; dsimp only
  rw [conditionalSnd_apply _ α (hfst ▸ sol.mem_support_of_assignProb_pos hpos), hfst,
    ENNReal.toReal_div, jointAssignProb_eq_map_apply, assignProb]
theorem conditionSet_jointAssignProb (S : Finset V) {r' : ℕ} (hSr : S.card + r' ≤ r) (α : ↥S → D)
    (hpos : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α)
    {T₁ T₂ : Finset V} (hT : (T₁ ∪ T₂).card ≤ r') (α₁ : ↥T₁ → D) (α₂ : ↥T₂ → D) :
    jointAssignProb ((sol.conditionSet S hSr α hpos).localDist (T₁ ∪ T₂) hT) α₁ α₂ =
      (open Classical in if AssignAgree α α₁ then
        jointAssignProb (sol.localDist ((S ∪ T₁) ∪ T₂) (by
          rw [union_assoc]
          exact (card_union_le S (T₁ ∪ T₂)).trans ((Nat.add_le_add_left hT S.card).trans hSr)))
          (glueAssign α α₁) α₂ else 0) /
        sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α := by
  classical
  have h2 := (card_union_le S (T₁ ∪ T₂)).trans ((Nat.add_le_add_left hT S.card).trans hSr)
  rw [sol.jointAssignProb_glue_assoc (by rw [union_assoc]; exact h2) h2 α α₁ α₂]
  by_cases h12 : AssignAgree α₁ α₂
  · simp only [h12, ↓reduceIte, jointAssignProb_of_agree _ h12, ← assignProb_def,
      sol.conditionSet_assignProb S hSr α hpos (T₁ ∪ T₂) hT (glueAssign α₁ α₂)]
  · simp only [h12, ↓reduceIte, zero_div, jointAssignProb_of_not_agree _ h12]
/-- Conditioning preserves `SatisfiesCardinality` [RaghavendraTan2012, Section 3, pp. 8--9]. -/
theorem conditionSet_satisfiesCardinality [Fintype V] [Fintype D] {sol : LasserreSolution V D r E}
    {spec : CardinalitySpec V D} (hcard : sol.SatisfiesCardinality spec) (S : Finset V) {r' : ℕ}
    (hSr : S.card + r' ≤ r) (α : ↥S → D)
    (hpos : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α) :
    (sol.conditionSet S hSr α hpos).SatisfiesCardinality spec := by
  classical
  intro T hT β a
  rw [sol.conditionSet_assignProb S hSr α hpos T (Nat.le_of_succ_le hT) β]
  simp_rw [sol.conditionSet_jointAssignProb S hSr α hpos, ← mul_div_assoc, ← sum_div]
  by_cases hag : AssignAgree α β
  · simp only [hag, ↓reduceIte]
    rw [hcard (S ∪ T) ((Nat.add_le_add_right (card_union_le S T) 1).trans (by omega))
      (glueAssign α β) a, jointAssignProb_of_agree _ hag, assignProb, mul_div_assoc]
  · simp only [hag, ↓reduceIte, mul_zero, sum_const_zero, zero_div,
      jointAssignProb_of_not_agree _ hag]
/-- Martingale law for local assignment probabilities under `conditionSet`. -/
theorem sum_assignProb_mul_conditionSet_assignProb [Fintype D] (S : Finset V) {r' : ℕ}
    (hSr : S.card + r' ≤ r) (T : Finset V) (hT : T.card ≤ r') (β : ↥T → D) :
    (∑ α : ↥S → D,
        if h : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α then
          sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α *
            (sol.conditionSet S hSr α h).assignProb T hT β
        else 0) =
      sol.assignProb T (hT.trans ((Nat.le_add_left r' S.card).trans hSr)) β := by
  classical
  have hS : S.card ≤ r := (Nat.le_add_right S.card r').trans hSr
  have hST : (S ∪ T).card ≤ r :=
    (card_union_le S T).trans ((Nat.add_le_add_left hT S.card).trans hSr)
  let J := (sol.localDist (S ∪ T) hST).map fun γ =>
    (restrictAssign subset_union_left γ, restrictAssign subset_union_right γ)
  rw [show ∑ α, _ = ∑ α : ↥S → D, (J (α, β)).toReal from sum_congr rfl fun α _ => by
    by_cases h : 0 < sol.assignProb S hS α
    · rw [dite_eq_left h, sol.conditionSet_assignProb, mul_div_cancel₀ _ h.ne',
        jointAssignProb_eq_map_apply]
    · rw [dite_eq_right h, show J (α, β) = 0 by
        rw [← marginal_mul_conditionalSnd J α β, sol.map_fst_restrictPair hS hST,
          ((ENNReal.toReal_eq_zero_iff _).mp
            (le_antisymm (not_lt.mp h) (sol.assignProb_nonneg ..))).resolve_right
            (PMF.apply_ne_top _ _), zero_mul], ENNReal.toReal_zero],
    assignProb, ← show J.map Prod.snd = sol.localDist T _ from by
      rw [PMF.map_comp]
      exact sol.localDist_consistent _ hST subset_union_right,
    map_apply_toReal, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => by
    rw [sum_eq_single β (fun _ _ hβ' => by simp [Ne.symm hβ']) (by simp)]
    simp
/-- Martingale preservation of the GCSP objective under `conditionSet`
[RaghavendraTan2012, proof of Theorem 4.6, p. 10]. -/
theorem sum_assignProb_mul_conditionSet_obj [Fintype D] {k r' : ℕ} (I : WeightedGCSP V D k)
    (S : Finset V) (hSr : S.card + r' ≤ r) (hk : k ≤ r') :
    (∑ α : ↥S → D,
        if h : 0 < sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α then
          sol.assignProb S ((Nat.le_add_right S.card r').trans hSr) α *
            (sol.conditionSet S hSr α h).obj I hk
        else 0) = sol.obj I (hk.trans ((Nat.le_add_left r' S.card).trans hSr)) := by
  classical
  have hS : S.card ≤ r := (Nat.le_add_right S.card r').trans hSr
  trans ∑ c : Fin I.constraints.length, (I.constraints.get c).weight *
      ∑ α : ↥S → D, if h : 0 < sol.assignProb S hS α then
        sol.assignProb S hS α * ∑ x, ((sol.conditionSet S hSr α h).constraintDist I hk c x).toReal *
          (I.constraints.get c).payoff x else 0
  · simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    split_ifs <;> [rw [obj, mul_sum]; simp]
    exact sum_congr rfl fun _ _ => by rw [← mul_sum]; ring
  · rw [obj]
    refine sum_congr rfl fun c _ => congrArg ((I.constraints.get c).weight * ·) ?_
    let T := univ.image (I.constraints.get c).scope
    have hT : T.card ≤ r' := (card_image_le.trans (by simp)).trans hk
    let P (γ : ↥T → D) : ℝ := (I.constraints.get c).payoff
      (fun t => γ ⟨(I.constraints.get c).scope t, mem_image_of_mem _ (mem_univ t)⟩)
    rw [show ∑ x, (sol.constraintDist I _ c x).toReal * (I.constraints.get c).payoff x =
        ∑ γ, sol.assignProb T _ γ * P γ from sum_map_mul _ _ _]
    simp_rw [← sol.sum_assignProb_mul_conditionSet_assignProb S hSr T hT, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    split_ifs with h
    · rw [show ∑ x, ((sol.conditionSet S hSr α h).constraintDist I hk c x).toReal *
          (I.constraints.get c).payoff x =
          ∑ γ, (sol.conditionSet S hSr α h).assignProb T hT γ * P γ from sum_map_mul _ _ _, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp
@[simp, scoped grind =] theorem restrict_conditionSet {r₁ r₂ : ℕ} (h2r : r₂ ≤ r)
    (S : Finset V) (hSr : S.card + r₁ ≤ r₂) (α : ↥S → D)
    (hpos : 0 < sol.assignProb S (((Nat.le_add_right S.card r₁).trans hSr).trans h2r) α) :
    (sol.restrict h2r).conditionSet S hSr α (by rwa [restrict_assignProb]) =
      sol.conditionSet S (hSr.trans h2r) α hpos := by rfl
@[simp, scoped grind =] theorem conditionSet_restrict {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂)
    (S : Finset V) (hSr : S.card + r₂ ≤ r) (α : ↥S → D)
    (hpos : 0 < sol.assignProb S ((Nat.le_add_right S.card r₂).trans hSr) α) :
    (sol.conditionSet S hSr α hpos).restrict h12 =
      sol.conditionSet S ((Nat.add_le_add_left h12 S.card).trans hSr) α hpos := by rfl
end Conditioning
section SingleVarConditioning
/-- Single-variable conditioning from `r + 1` rounds to `r` rounds (avoids `Nat.sub` casts). -/
noncomputable def conditionSucc (sol : LasserreSolution V D (r + 1) E) (i : V) (b : D)
    (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    LasserreSolution V D r E :=
  sol.conditionSet {i} (by simp; omega) (fun _ => b) (by simpa [varProb_eq_assignProb] using hpos)
/-- Defining equation for `conditionSucc`. -/
theorem conditionSucc_def (sol : LasserreSolution V D (r + 1) E) (i : V) (b : D)
    (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    sol.conditionSucc i b hpos =
      sol.conditionSet {i} (by simp; omega) (fun _ => b)
        (by simpa [varProb_eq_assignProb] using hpos) := by rfl
/-- Single-variable conditioning preserves `SatisfiesCardinality`. -/
theorem conditionSucc_satisfiesCardinality [Fintype V] [Fintype D]
    {sol : LasserreSolution V D (r + 1) E} {spec : CardinalitySpec V D}
    (hcard : sol.SatisfiesCardinality spec) (i : V) (b : D)
    (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    (sol.conditionSucc i b hpos).SatisfiesCardinality spec :=
  conditionSet_satisfiesCardinality hcard {i} (by simp; omega) (fun _ => b)
    (by simpa [varProb_eq_assignProb] using hpos)
/-- Restriction commutes with `conditionSucc`. -/
theorem restrict_conditionSucc {r' : ℕ} (sol : LasserreSolution V D (r + 1) E) (hrr' : r' ≤ r)
    (i : V) (b : D) (hpos : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b) :
    (sol.restrict (Nat.succ_le_succ hrr')).conditionSucc i b (by rwa [restrict_varProb]) =
      (sol.conditionSucc i b hpos).restrict hrr' := by
  rw [conditionSucc_def, conditionSucc_def, sol.conditionSet_restrict hrr']
  exact sol.restrict_conditionSet (Nat.succ_le_succ hrr') {i} (by simp; omega) (fun _ => b)
    (by simpa [varProb_eq_assignProb] using hpos)
/-- Martingale preservation of the GCSP objective under `conditionSucc`. -/
theorem sum_varProb_mul_conditionSucc_obj [Fintype D] {k : ℕ}
    (sol : LasserreSolution V D (r + 1) E) (I : WeightedGCSP V D k) (hk : k ≤ r) (i : V) :
    (∑ b : D, if h : 0 < sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b then
        sol.varProb (Nat.succ_le_succ (Nat.zero_le r)) i b * (sol.conditionSucc i b h).obj I hk
      else 0) = sol.obj I (hk.trans (Nat.le_succ r)) := by
  rw [← sol.sum_assignProb_mul_conditionSet_obj I {i} (by simp; omega) hk]
  exact Fintype.sum_equiv (singletonEquiv i) _ _ fun _ => by
    simp only [singletonEquiv, Equiv.coe_fn_mk, varProb_eq_assignProb, conditionSucc_def]
    rfl
end SingleVarConditioning

/-! ### Boolean `{±1}` vector extraction (Raghavendra–Tan Proposition 5.1) -/
section Boolean
variable (sol : LasserreSolution V Bool r E)
/-- Boolean `{±1}` vector `v_i = v_{i, true} - v_{i, false}`
[RaghavendraTan2012, Proposition 5.1, p. 11]. -/
noncomputable def boolVec (h1 : 1 ≤ r) (i : V) : E :=
  sol.varVec h1 i true - sol.varVec h1 i false
theorem boolVec_def (h1 : 1 ≤ r) (i : V) :
    sol.boolVec h1 i = sol.varVec h1 i true - sol.varVec h1 i false := by rfl
/-- Boolean bias `μ_i = 2 Pr[X_i = true] - 1` [RaghavendraTan2012, Proposition 5.1, p. 11]. -/
noncomputable def boolBias (h1 : 1 ≤ r) (i : V) : ℝ := 2 * sol.varProb h1 i true - 1
theorem boolBias_def (h1 : 1 ≤ r) (i : V) :
    sol.boolBias h1 i = 2 * sol.varProb h1 i true - 1 := by rfl
/-- Component `w_i = v_i - μ_i • I` of `boolVec i` orthogonal to `unitVec`
[RaghavendraTan2012, Section 5, p. 11]. -/
noncomputable def boolOrthVec (h1 : 1 ≤ r) (i : V) : E :=
  sol.boolVec h1 i - sol.boolBias h1 i • sol.unitVec
theorem boolOrthVec_def (h1 : 1 ≤ r) (i : V) :
    sol.boolOrthVec h1 i = sol.boolVec h1 i - sol.boolBias h1 i • sol.unitVec := by rfl
/-- Cut probability `Pr[X_i ≠ X_j]` for a Boolean Lasserre solution (`2 ≤ r`). -/
noncomputable def pairCutProb (h2 : 2 ≤ r) (i j : V) : ℝ :=
  sol.pairProb h2 i j true false + sol.pairProb h2 i j false true
theorem pairCutProb_def (h2 : 2 ≤ r) (i j : V) :
    sol.pairCutProb h2 i j = sol.pairProb h2 i j true false + sol.pairProb h2 i j false true := by
  rfl
private theorem varProb_true_add_false (h1 : 1 ≤ r) (i : V) :
    sol.varProb h1 i true + sol.varProb h1 i false = 1 := by
  simpa [Fintype.sum_bool] using sol.sum_varProb_eq_one h1 i
@[simp, scoped grind =] theorem norm_boolVec (h1 : 1 ≤ r) (i : V) : ‖sol.boolVec h1 i‖ = 1 := by
  have hsq : ‖sol.boolVec h1 i‖ ^ 2 = 1 := by
    rw [boolVec, norm_sub_sq_real, sol.varVec_orth h1 i (by decide : true ≠ false),
      varVec, varVec, sol.norm_vec_sq, sol.norm_vec_sq,
      ← sol.varProb_eq_assignProb h1 i true, ← sol.varProb_eq_assignProb h1 i false]
    linarith [sol.varProb_true_add_false h1 i]
  nlinarith [norm_nonneg (sol.boolVec h1 i)]
@[simp, scoped grind =] theorem inner_boolVec_unitVec (h1 : 1 ≤ r) (i : V) :
    ⟪sol.boolVec h1 i, sol.unitVec⟫ = sol.boolBias h1 i := by
  rw [boolVec, inner_sub_left, sol.inner_varVec_unitVec, sol.inner_varVec_unitVec, boolBias]
  linarith [sol.varProb_true_add_false h1 i]
@[simp, scoped grind =] theorem inner_boolOrthVec_unitVec (h1 : 1 ≤ r) (i : V) :
    ⟪sol.boolOrthVec h1 i, sol.unitVec⟫ = 0 := by
  rw [boolOrthVec, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    sol.inner_boolVec_unitVec, sol.inner_unitVec_self, mul_one, sub_self]
theorem varVec_true_eq (h1 : 1 ≤ r) (i : V) :
    sol.varVec h1 i true =
      sol.varProb h1 i true • sol.unitVec + (1 / 2 : ℝ) • sol.boolOrthVec h1 i := by
  have hsum : sol.varVec h1 i true + sol.varVec h1 i false = sol.unitVec := by
    simpa [Fintype.sum_bool] using sol.sum_varVec_eq_unitVec h1 i
  refine smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) ?_
  dsimp only
  rw [boolOrthVec, boolVec, boolBias, smul_add, smul_smul, smul_smul,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, sub_smul, one_smul, ← hsum]
  module
@[simp, scoped grind =] theorem norm_sq_boolOrthVec (h1 : 1 ≤ r) (i : V) :
    ‖sol.boolOrthVec h1 i‖ ^ 2 = 1 - sol.boolBias h1 i ^ 2 := by
  rw [boolOrthVec, norm_sub_sq_real, sol.norm_boolVec, one_pow, inner_smul_right,
    sol.inner_boolVec_unitVec, norm_smul, Real.norm_eq_abs, sol.norm_unitVec, mul_one, sq_abs]
  ring
/-- **Raghavendra–Tan Proposition 5.1** [RaghavendraTan2012, p. 11]:
`Pr[X_i ≠ X_j] = ‖v_i - v_j‖ ^ 2 / 4`. -/
theorem pairCutProb_eq_norm_sub_sq_div_four (h2 : 2 ≤ r) (i j : V) :
    sol.pairCutProb h2 i j = ‖sol.boolVec (by omega) i - sol.boolVec (by omega) j‖ ^ 2 / 4 := by
  have h1 := sol.sum_pairProb_right h2 i j true
  have h2' := sol.sum_pairProb_right h2 i j false
  simp only [Fintype.sum_bool] at h1 h2'
  rw [norm_sub_sq_real, sol.norm_boolVec, sol.norm_boolVec, boolVec, boolVec, inner_sub_left,
    inner_sub_right, inner_sub_right, sol.inner_varVec_eq_pairProb h2,
    sol.inner_varVec_eq_pairProb h2, sol.inner_varVec_eq_pairProb h2,
    sol.inner_varVec_eq_pairProb h2, pairCutProb]
  linarith [sol.varProb_true_add_false (by omega) i]
/-- Orthogonal inner product identity [RaghavendraTan2012, proof of Lemma 5.2, p. 11]:
`⟪w_i, w_j⟫ = 4 * (Pr[X_i = true, X_j = true] - Pr[X_i = true] Pr[X_j = true])`. -/
theorem inner_boolOrthVec_eq (h2 : 2 ≤ r) (i j : V) :
    ⟪sol.boolOrthVec (by omega) i, sol.boolOrthVec (by omega) j⟫ =
      4 * (sol.pairProb h2 i j true true -
        sol.varProb (by omega) i true * sol.varProb (by omega) j true) := by
  have h := congrArg₂ (inner ℝ) (sol.varVec_true_eq (by omega) i) (sol.varVec_true_eq (by omega) j)
  simp only [sol.inner_varVec_eq_pairProb h2, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, sol.inner_unitVec_self,
    sol.inner_boolOrthVec_unitVec, real_inner_comm (sol.boolOrthVec _ j) sol.unitVec] at h
  linarith
end Boolean

/-! ### Positive semidefinite pairwise covariance matrix (BRS11 Section 3.3) -/
section Covariance
variable (sol : LasserreSolution V D r E)
/-- Centered indicator vector `u_{i, a} = v_{i, a} - Pr[X_i = a] • I`. -/
noncomputable def centeredVarVec (h1 : 1 ≤ r) (i : V) (a : D) : E :=
  sol.varVec h1 i a - sol.varProb h1 i a • sol.unitVec
theorem centeredVarVec_def (h1 : 1 ≤ r) (i : V) (a : D) :
    sol.centeredVarVec h1 i a = sol.varVec h1 i a - sol.varProb h1 i a • sol.unitVec := by rfl
/-- Pairwise indicator covariance `Cov(X_{ia}, X_{jb})`. -/
noncomputable def pairCov (h2 : 2 ≤ r) (i : V) (a : D) (j : V) (b : D) : ℝ :=
  sol.pairProb h2 i j a b - sol.varProb (by omega) i a * sol.varProb (by omega) j b
theorem pairCov_def (h2 : 2 ≤ r) (i : V) (a : D) (j : V) (b : D) :
    sol.pairCov h2 i a j b =
      sol.pairProb h2 i j a b - sol.varProb (by omega) i a * sol.varProb (by omega) j b := by rfl
@[simp, scoped grind =] theorem inner_centeredVarVec_eq_pairCov (h2 : 2 ≤ r)
    (i : V) (a : D) (j : V) (b : D) :
    ⟪sol.centeredVarVec (by omega) i a, sol.centeredVarVec (by omega) j b⟫ =
      sol.pairCov h2 i a j b := by
  simp only [centeredVarVec, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, sol.inner_varVec_eq_pairProb h2, sol.inner_varVec_unitVec,
    real_inner_comm (sol.varVec _ j b) sol.unitVec, sol.inner_unitVec_self, pairCov]
  ring
/-- Pairwise indicator covariance matrix indexed by `V × D`
[BarakRaghavendraSteurer2011, Section 3.3, p. 8]. -/
noncomputable def covMatrix (h2 : 2 ≤ r) : Matrix (V × D) (V × D) ℝ :=
  Matrix.of fun p q => sol.pairCov h2 p.1 p.2 q.1 q.2
@[simp, scoped grind =] theorem covMatrix_apply (h2 : 2 ≤ r) (p q : V × D) :
    sol.covMatrix h2 p q = sol.pairCov h2 p.1 p.2 q.1 q.2 := by rfl
/-- **BRS11 Section 3.3** [BarakRaghavendraSteurer2011, p. 8]: the pairwise indicator covariance
matrix `Cov(X_{ia}, X_{jb})` is positive semidefinite. -/
theorem covMatrix_posSemidef (h2 : 2 ≤ r) : (sol.covMatrix h2).PosSemidef := by
  rw [show sol.covMatrix h2 =
      Matrix.gram ℝ (fun p : V × D => sol.centeredVarVec (by omega) p.1 p.2) from
    Matrix.ext fun _ _ => by
      rw [covMatrix_apply, Matrix.gram_apply, inner_centeredVarVec_eq_pairCov]]
  exact Matrix.posSemidef_gram (𝕜 := ℝ) _
end Covariance
end LasserreSolution

/-! ### Inline boundary and non-vacuity witness -/
private example :
    let spec := CardinalitySpec.bisection (V := Fin 2)
    let σ : Fin 2 → Bool := fun i => i.val = 0
    let sol := LasserreSolution.ofIntegral (E := ℝ) 2 (u := (1 : ℝ)) (by simp) σ
    spec.IsBalanced σ ∧ sol.SatisfiesCardinality spec ∧ (sol.covMatrix (by omega)).PosSemidef := by
  dsimp only
  have hbal : (CardinalitySpec.bisection (V := Fin 2)).IsBalanced (fun i => i.val = 0) := by
    intro b; rw [CardinalitySpec.labelWeight_def]; cases b <;> simp [Fin.sum_univ_two]
  exact ⟨hbal, LasserreSolution.ofIntegral_satisfiesCardinality 2 (by simp) hbal,
    (LasserreSolution.ofIntegral 2 (by simp) _).covMatrix_posSemidef (by omega)⟩
end Cslib.Algorithms.Optimization.SDP.Cardinality
