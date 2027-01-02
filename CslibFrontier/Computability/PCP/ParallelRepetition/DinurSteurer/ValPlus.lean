/-
Copyright (c) 2026-2027 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators

import CslibFrontier.Probability.CorrelatedSampling
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinur-Steurer Nonnegative Relaxed Value `valPlus` and Cheeger Threshold Rounding

Formalizes the Dinur-Steurer nonnegative relaxed value `valPlus` of a general finite two-query
partial-projection game, the collision-value bounds `val(G)² ≤ ‖G‖² ≤ val(G)` and
`val(G) ≤ val+(G) ≤ 1`, sub-projection monotonicity, derandomization, and Cheeger threshold
rounding to `0/1` partial assignments, following [Dinur and Steurer][DinurSteurer2014]. Correlated
sampling, relaxed-value upper bounds in terms of `val(G)`, exact tensor multiplicativity, and
general parallel repetition bounds appear in
`CslibFrontier.Computability.PCP.ParallelRepetition.DinurSteurer.GeneralRepetition`.

## Main definitions

* `Cslib.PCP.ParallelRepetition.DinurSteurer.FinProbSpace`: finite positive-weighted probability
  space (`unit`, `prod`, `prodEquiv`).
* `Cslib.PCP.ParallelRepetition.DinurSteurer.PartialProjGame`: finite 2-query partial-projection
  game (`val`, `op`, `collisionNormSq`, `collisionValSq`, `vecCollisionSq`, `vecVertexNormSq`,
  `valPlusSq`, `valPlus`, `IsSubProj`, `symWeight`, `Collides`).
* `Cslib.PCP.ParallelRepetition.DinurSteurer.cheegerPsi`: Cheeger function `ψ(x) = 1 - √(1 - x²)`.

## Main results

* `Cslib.PCP.ParallelRepetition.DinurSteurer.PartialProjGame.satFrac_sq_le_collisionValSq`,
  `.collisionValSq_le_val`, `.val_le_valPlus`, `.valPlus_le_one`, `.valPlus_mono_of_isSubProj`,
  `.weighted_sum_collisionNormSq_le`.
* `Cslib.PCP.ParallelRepetition.DinurSteurer.PartialProjGame.exists_det_ge_collisionNormSq`,
  `.cheeger_threshold_round`, `.exists_zeroOne_ge_cheegerPsi`: derandomization and Cheeger
  threshold rounding to `0/1` partial assignments.

## References

* [I. Dinur, D. Steurer, *Analytical Approach to Parallel Repetition*][DinurSteurer2014]
* Adapted from `CslibFrontier/Computability/PCP/ParallelRepetition/AnalyticalNorm/Basic.lean` in
  `https://github.com/cslib-community/cslib-frontier` (`b69bc687172540f25853e89d562cc22db51b0af2`,
  Phillipp Schoppmann and Samuel Schlesinger, Apache-2.0), generalized to arbitrary finite
  partial-projection games without regularity or spectral assumptions.
-/

public section

namespace Cslib.PCP.ParallelRepetition.DinurSteurer

open Finset
open scoped BigOperators

/-! ### Finite Positive-Weighted Probability Spaces -/

/-- A finite positive-weighted probability space on `Fin size`. -/
structure FinProbSpace where
  /-- Number of atoms in the probability space. -/
  size : ℕ
  /-- The space has at least one atom. -/
  size_pos : 0 < size
  /-- Probability mass of each atom. -/
  weight : Fin size → ℝ
  /-- Every atom carries strictly positive mass. -/
  weight_pos : ∀ ω, 0 < weight ω
  /-- Total probability mass equals `1`. -/
  sum_weight : ∑ ω, weight ω = 1

namespace FinProbSpace

/-- Every atom weight is nonnegative. -/
theorem weight_nonneg (Ω : FinProbSpace) (ω : Fin Ω.size) : 0 ≤ Ω.weight ω := (Ω.weight_pos ω).le

scoped grind_pattern weight_nonneg => Ω.weight ω

/-- The one-point probability space on `Fin 1`. -/
def unit : FinProbSpace where
  size := 1
  size_pos := Nat.one_pos
  weight _ := 1
  weight_pos _ := zero_lt_one
  sum_weight := by simp

/-- The one-point space has size `1`. -/
@[simp, scoped grind =]
theorem unit_size : unit.size = 1 := by rfl

/-- The one-point space assigns mass `1` to its unique atom. -/
@[simp, scoped grind =]
theorem unit_weight (ω : Fin unit.size) : unit.weight ω = 1 := by rfl

/-- Product of two finite positive-weighted probability spaces. -/
def prod (Ω₁ Ω₂ : FinProbSpace) : FinProbSpace where
  size := Ω₁.size * Ω₂.size
  size_pos := Nat.mul_pos Ω₁.size_pos Ω₂.size_pos
  weight ω := Ω₁.weight (finProdFinEquiv.symm ω).fst * Ω₂.weight (finProdFinEquiv.symm ω).snd
  weight_pos ω := mul_pos (Ω₁.weight_pos _) (Ω₂.weight_pos _)
  sum_weight := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    simp_rw [← mul_sum, Ω₂.sum_weight, mul_one, Ω₁.sum_weight]

/-- Product size is the product of sizes. -/
@[simp, scoped grind =]
theorem prod_size (Ω₁ Ω₂ : FinProbSpace) : (Ω₁.prod Ω₂).size = Ω₁.size * Ω₂.size := by rfl

/-- Canonical equivalence indexing `Fin (Ω₁.prod Ω₂).size` by pairs `(ω₁, ω₂)`. -/
@[expose] def prodEquiv (Ω₁ Ω₂ : FinProbSpace) :
    Fin Ω₁.size × Fin Ω₂.size ≃ Fin (Ω₁.prod Ω₂).size :=
  finProdFinEquiv.trans (Fin.castOrderIso (prod_size Ω₁ Ω₂).symm).toEquiv

/-- Weight of a product atom indexed through `prodEquiv`. -/
@[simp, scoped grind =]
theorem prod_weight (Ω₁ Ω₂ : FinProbSpace) (ω₁ : Fin Ω₁.size) (ω₂ : Fin Ω₂.size) :
    (Ω₁.prod Ω₂).weight (prodEquiv Ω₁ Ω₂ (ω₁, ω₂)) = Ω₁.weight ω₁ * Ω₂.weight ω₂ := by
  change Ω₁.weight (finProdFinEquiv.symm (finProdFinEquiv (ω₁, ω₂))).fst *
    Ω₂.weight (finProdFinEquiv.symm (finProdFinEquiv (ω₁, ω₂))).snd = _
  simp

/-- Expectation over `Ω₁.prod Ω₂` equals the iterated expectation over `Ω₁` and `Ω₂`. -/
theorem sum_prod_weight_mul (Ω₁ Ω₂ : FinProbSpace) (F : Fin (Ω₁.prod Ω₂).size → ℝ) :
    ∑ ω, (Ω₁.prod Ω₂).weight ω * F ω =
      ∑ ω₁, Ω₁.weight ω₁ * ∑ ω₂, Ω₂.weight ω₂ * F (prodEquiv Ω₁ Ω₂ (ω₁, ω₂)) := by
  rw [← Equiv.sum_comp (prodEquiv Ω₁ Ω₂), Fintype.sum_prod_type]
  simp_rw [prod_weight, mul_assoc, ← mul_sum]

/-- Any finite nonnegative weight function of positive total mass induces a `FinProbSpace`. -/
theorem exists_of_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < ∑ i, w i) :
    ∃ (Ω : FinProbSpace) (emb : Fin Ω.size → ι),
      ∀ F : ι → ℝ, ∑ ω, Ω.weight ω * F (emb ω) = (∑ i, w i * F i) / ∑ i, w i := by
  classical
  let S : Finset ι := univ.filter (0 < w ·)
  have hsumS : ∀ g : ι → ℝ, ∑ i ∈ S, w i * g i = ∑ i, w i * g i := fun g =>
    sum_subset (subset_univ _) fun i _ hi => by
      rw [le_antisymm (not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩)) (hw i), zero_mul]
  have hSpos : 0 < #S := Finset.card_pos.mpr <| Finset.nonempty_of_ne_empty fun he =>
    hpos.ne' (by simpa [he] using (hsumS fun _ => 1).symm)
  let e : {i // i ∈ S} ≃ Fin #S := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨⟨#S, hSpos, fun ω => w (e.symm ω).val / ∑ i, w i,
    fun ω => div_pos (mem_filter.mp (e.symm ω).property).right hpos, by
      rw [← sum_div, Fintype.sum_equiv e.symm _ (fun x : {i // i ∈ S} => w x.val) (fun _ => rfl),
        Finset.sum_coe_sort S w, show ∑ i ∈ S, w i = ∑ i, w i by simpa using hsumS (fun _ => 1),
        div_self hpos.ne']⟩, fun ω => (e.symm ω).val, fun F => ?_⟩
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [Fintype.sum_equiv e.symm _ (fun x : {i // i ∈ S} => w x.val * F x.val) (fun _ => rfl),
    Finset.sum_coe_sort S (fun i => w i * F i), hsumS F]

end FinProbSpace

/-! ### Shared Finite-Sum Helpers -/

private lemma sq_sum_weighted_le {ι : Type*} (s : Finset ι) {p f : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) : (∑ i ∈ s, p i * f i) ^ 2 ≤ ∑ i ∈ s, p i * f i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (p i) * f i)
  rw [sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hp i hi)],
    (sum_congr rfl fun i hi => Real.sq_sqrt (hp i hi)).trans hsum, one_mul,
    show ∑ i ∈ s, (Real.sqrt (p i) * f i) ^ 2 = ∑ i ∈ s, p i * f i ^ 2 from
      sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hp i hi)]] at hcs
  exact hcs

private lemma sum_edge_mul_le_det {E ι α : Type*} [Fintype E] [Fintype α] [Nonempty α]
    (map : E → ι) {p : ι → α → ℝ} {φ : E → α → ℝ} (hp0 : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a : α, p i a ≤ 1) (hφ : ∀ e a, 0 ≤ φ e a) :
    ∃ x₀ : ι → α, ∑ e : E, ∑ a : α, p (map e) a * φ e a ≤ ∑ e : E, φ e (x₀ (map e)) := by
  let _ : DecidableEq ι := Classical.decEq ι
  let c : ι → α → ℝ := fun i a => ∑ e ∈ univ.filter (map · = i), φ e a
  have hmax : ∀ i : ι, ∃ a₀ : α, ∑ a : α, p i a * c i a ≤ c i a₀ := fun i => by
    obtain ⟨a₀, _, ha₀⟩ := exists_mem_eq_sup' univ_nonempty (c i)
    refine ⟨a₀, le_trans ?_ (mul_le_of_le_one_left (sum_nonneg fun _ _ => hφ _ _) (hp1 i))⟩
    rw [sum_mul]
    exact sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ha₀ ▸ le_sup' (c i) (mem_univ a)) (hp0 i a)
  choose x₀ hx₀ using hmax
  refine ⟨x₀, ?_⟩
  simp_rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image map) (g := map)
    (fun e _ => mem_image_of_mem map (mem_univ e))]
  refine sum_le_sum fun i _ => ?_
  refine ((sum_comm.trans <| sum_congr rfl fun a _ =>
    (mul_sum (univ.filter (map · = i)) (fun e => φ e a) (p i a)).symm ▸
      sum_congr rfl fun e he => by rw [(mem_filter.mp he).right]).trans_le (hx₀ i)).trans_eq <|
    sum_congr rfl fun e he => by rw [(mem_filter.mp he).right]

/-! ### Partial-Projection Games, Value, and Collision Norm -/

/-- A finite two-query partial-projection game (allowing parallel edges, arbitrary vertex degrees,
and rejected left labels `none`). -/
structure PartialProjGame (U V E A B : Type*) where
  /-- Left endpoint of each edge. -/
  src : E → U
  /-- Right endpoint of each edge. -/
  dst : E → V
  /-- Partial projection constraint mapping a left label to at most one accepted right label. -/
  π : E → A → Option B

namespace PartialProjGame

noncomputable section

section CoreDefs

variable {U V E A B : Type*}

/-- Right degree of vertex `v` in `G`. -/
def degR [Fintype E] (G : PartialProjGame U V E A B) (v : V) : ℕ :=
  letI := Classical.decEq V
  #(univ.filter (G.dst · = v))

/-- Defining equation for `degR`. -/
@[scoped grind =]
theorem degR_eq [Fintype E] [DecidableEq V] (G : PartialProjGame U V E A B) (v : V) :
    G.degR v = #(univ.filter (G.dst · = v)) := by unfold degR; congr!

/-- Fraction of edges satisfied by deterministic assignments `f : U → A` and `g : V → B`. -/
def satFrac [Fintype E] (G : PartialProjGame U V E A B) (f : U → A) (g : V → B) : ℝ :=
  letI := Classical.decEq B
  (#(univ.filter fun e : E => G.π e (f (G.src e)) = some (g (G.dst e))) : ℝ) / Fintype.card E

/-- Defining equation for `satFrac`. -/
@[scoped grind =]
theorem satFrac_eq [Fintype E] [DecidableEq B] (G : PartialProjGame U V E A B) (f : U → A)
    (g : V → B) :
    G.satFrac f g =
      (#(univ.filter fun e : E => G.π e (f (G.src e)) = some (g (G.dst e))) : ℝ) /
        Fintype.card E := by unfold satFrac; congr!

/-- Deterministic value `val(G)` of a partial-projection game. -/
def val [Fintype E] (G : PartialProjGame U V E A B) : ℝ :=
  sSup { r | ∃ (f : U → A) (g : V → B), r = G.satFrac f g }

/-- Defining equation for `val`. -/
theorem val_eq [Fintype E] (G : PartialProjGame U V E A B) :
    G.val = sSup { r | ∃ (f : U → A) (g : V → B), r = G.satFrac f g } := by rfl

/-- Linear game operator `(G f)(v, b)` mapping left functions to right functions. -/
def op [Fintype E] [Fintype A] (G : PartialProjGame U V E A B) (f : U → A → ℝ) (v : V) (b : B) :
    ℝ :=
  letI := Classical.decEq V
  letI := Classical.decEq B
  (∑ e ∈ univ.filter (G.dst · = v), ∑ a : A, if G.π e a = some b then f (G.src e) a else 0) /
    G.degR v

/-- Defining equation for `op`. -/
theorem op_eq [Fintype E] [DecidableEq V] [Fintype A] [DecidableEq B]
    (G : PartialProjGame U V E A B) (f : U → A → ℝ) (v : V) (b : B) :
    G.op f v b =
      (∑ e ∈ univ.filter (G.dst · = v), ∑ a : A, if G.π e a = some b then f (G.src e) a else 0) /
        G.degR v := by unfold op; congr!

/-- Squared collision norm `‖G f‖² = E_{v ∼ μ_V} ∑_b (G f)(v, b)²` of `f : U → A → ℝ`. -/
def collisionNormSq [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B)
    (f : U → A → ℝ) : ℝ :=
  letI := Classical.decEq V
  (∑ v ∈ univ.image G.dst, (G.degR v : ℝ) * ∑ b : B, G.op f v b ^ 2) / Fintype.card E

/-- Defining equation for `collisionNormSq`. -/
theorem collisionNormSq_eq [Fintype E] [DecidableEq V] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) (f : U → A → ℝ) :
    G.collisionNormSq f =
      (∑ v ∈ univ.image G.dst, (G.degR v : ℝ) * ∑ b : B, G.op f v b ^ 2) / Fintype.card E := by
  unfold collisionNormSq; congr!

/-- Predicate for a nonnegative sub-randomized assignment `f : U → A → ℝ`. -/
@[expose] def IsSubAssign [Fintype A] (f : U → A → ℝ) : Prop :=
  (∀ u a, 0 ≤ f u a) ∧ ∀ u, ∑ a : A, f u a ≤ 1

/-- Squared collision value `‖G‖² = sup_{f ∈ SubAssign} ‖G f‖²`. -/
def collisionValSq [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) : ℝ :=
  sSup { r | ∃ f : U → A → ℝ, IsSubAssign f ∧ r = G.collisionNormSq f }

/-- Defining equation for `collisionValSq`. -/
theorem collisionValSq_eq [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    G.collisionValSq = sSup { r | ∃ f : U → A → ℝ, IsSubAssign f ∧ r = G.collisionNormSq f } := by
  rfl

/-- Squared vector collision norm `‖(G ⊗ Id_Ω) f‖²`. -/
def vecCollisionSq [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B)
    (Ω : FinProbSpace) (f : Fin Ω.size → U → A → ℝ) : ℝ :=
  ∑ ω : Fin Ω.size, Ω.weight ω * G.collisionNormSq (f ω)

/-- Defining equation for `vecCollisionSq`. -/
theorem vecCollisionSq_eq [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B)
    (Ω : FinProbSpace) (f : Fin Ω.size → U → A → ℝ) :
    G.vecCollisionSq Ω f = ∑ ω : Fin Ω.size, Ω.weight ω * G.collisionNormSq (f ω) := by rfl

/-- Squared vertex normalization `‖(T_u ⊗ Id_Ω) f‖² = E_ω (∑_a f(ω, u, a))²`. -/
def vecVertexNormSq [Fintype A] (Ω : FinProbSpace) (f : Fin Ω.size → U → A → ℝ) (u : U) : ℝ :=
  ∑ ω : Fin Ω.size, Ω.weight ω * (∑ a : A, f ω u a) ^ 2

/-- Defining equation for `vecVertexNormSq`. -/
theorem vecVertexNormSq_eq [Fintype A] (Ω : FinProbSpace) (f : Fin Ω.size → U → A → ℝ) (u : U) :
    vecVertexNormSq Ω f u = ∑ ω : Fin Ω.size, Ω.weight ω * (∑ a : A, f ω u a) ^ 2 := by rfl

/-- Normalized nonnegative vector assignment `f ∈ Assign(Ω)`. -/
@[expose] def IsVecAssign [Fintype A] (Ω : FinProbSpace) (f : Fin Ω.size → U → A → ℝ) : Prop :=
  (∀ ω u a, 0 ≤ f ω u a) ∧ ∀ u, vecVertexNormSq Ω f u ≤ 1

/-- Set of achieved squared vector collision norms over all finite probability spaces. -/
@[expose] def valPlusSet [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    Set ℝ :=
  { r | ∃ (Ω : FinProbSpace) (f : Fin Ω.size → U → A → ℝ),
      IsVecAssign Ω f ∧ r = G.vecCollisionSq Ω f }

/-- Squared Dinur-Steurer nonnegative relaxed value `val+(G)²`. -/
def valPlusSq [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) : ℝ :=
  sSup G.valPlusSet

/-- Defining equation for `valPlusSq`. -/
theorem valPlusSq_eq [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    G.valPlusSq = sSup G.valPlusSet := by rfl

/-- Dinur-Steurer nonnegative relaxed value `val+(G) = √(val+(G)²)`. -/
def valPlus [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) : ℝ :=
  Real.sqrt G.valPlusSq

/-- Defining equation for `valPlus`. -/
@[scoped grind =]
theorem valPlus_eq [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    G.valPlus = Real.sqrt G.valPlusSq := by rfl

/-- Sub-projection relation: `G₁` and `G₂` share endpoints, and every accepted projection of `G₁`
is accepted by `G₂`. -/
@[expose] def IsSubProj (G₁ G₂ : PartialProjGame U V E A B) : Prop :=
  G₁.src = G₂.src ∧ G₁.dst = G₂.dst ∧ ∀ e a b, G₁.π e a = some b → G₂.π e a = some b

/-- Symmetrized edge-pair weight `μ_sym(e₁, e₂)` on `E × E`. -/
def symWeight [Fintype E] (G : PartialProjGame U V E A B) (e₁ e₂ : E) : ℝ :=
  letI := Classical.decEq V
  if G.dst e₁ = G.dst e₂ then 1 / ((Fintype.card E : ℝ) * G.degR (G.dst e₁)) else 0

/-- Defining equation for `symWeight`. -/
theorem symWeight_eq [Fintype E] [DecidableEq V] (G : PartialProjGame U V E A B) (e₁ e₂ : E) :
    G.symWeight e₁ e₂ =
      if G.dst e₁ = G.dst e₂ then 1 / ((Fintype.card E : ℝ) * G.degR (G.dst e₁)) else 0 := by
  unfold symWeight; congr!

/-- Predicate that two edges `e₁, e₂` collide under left labels `a₁, a₂`. -/
@[expose] def Collides (G : PartialProjGame U V E A B) (e₁ : E) (a₁ : A) (e₂ : E) (a₂ : A) :
    Prop :=
  ∃ b : B, G.π e₁ a₁ = some b ∧ G.π e₂ a₂ = some b

end CoreDefs

/-! ### Degree Sums, Value Bounds, and Collision Norm -/

section ValueAndCollision

variable {U V E A B : Type*}

/-- Sum of right degrees over `univ.image G.dst` equals `Fintype.card E`. -/
theorem sum_degR_image [Fintype E] [DecidableEq V] (G : PartialProjGame U V E A B) :
    ∑ v ∈ univ.image G.dst, G.degR v = Fintype.card E := by
  simp only [degR_eq]
  rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := G.dst) (t := univ.image G.dst)
    (fun e _ => mem_image_of_mem G.dst (mem_univ e))]

/-- Every vertex in `univ.image G.dst` has strictly positive right degree. -/
theorem degR_pos_of_mem_image [Fintype E] [DecidableEq V] (G : PartialProjGame U V E A B) {v : V}
    (hv : v ∈ univ.image G.dst) : 0 < G.degR v := by
  obtain ⟨e, _, rfl⟩ := mem_image.mp hv
  rw [degR_eq]
  exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ e, rfl⟩⟩

/-- `satFrac` is nonnegative. -/
theorem satFrac_nonneg [Fintype E] (G : PartialProjGame U V E A B) (f : U → A) (g : V → B) :
    0 ≤ G.satFrac f g := by
  let _ : DecidableEq B := Classical.decEq B
  rw [satFrac_eq]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `satFrac` is at most `1`. -/
theorem satFrac_le_one [Fintype E] (G : PartialProjGame U V E A B) (f : U → A) (g : V → B) :
    G.satFrac f g ≤ 1 := by
  let _ : DecidableEq B := Classical.decEq B
  rw [satFrac_eq]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)

/-- Every deterministic assignment pair achieves at most `G.val`. -/
theorem satFrac_le_val [Fintype E] (G : PartialProjGame U V E A B) (f : U → A) (g : V → B) :
    G.satFrac f g ≤ G.val :=
  le_csSup ⟨1, fun _ ⟨f', g', hr⟩ => hr ▸ G.satFrac_le_one f' g'⟩ ⟨f, g, rfl⟩

/-- `0 ≤ G.val`. -/
theorem val_nonneg [Fintype E] (G : PartialProjGame U V E A B) : 0 ≤ G.val :=
  Real.sSup_nonneg fun _ ⟨f, g, hr⟩ => hr ▸ G.satFrac_nonneg f g

scoped grind_pattern val_nonneg => G.val

/-- `G.val ≤ 1`. -/
theorem val_le_one [Fintype E] (G : PartialProjGame U V E A B) : G.val ≤ 1 :=
  Real.sSup_le (fun _ ⟨f, g, hr⟩ => hr ▸ G.satFrac_le_one f g) zero_le_one

scoped grind_pattern val_le_one => G.val

/-- `G.op` preserves nonnegativity. -/
theorem op_nonneg [Fintype E] [Fintype A] (G : PartialProjGame U V E A B) {f : U → A → ℝ}
    (hf : ∀ u a, 0 ≤ f u a) (v : V) (b : B) : 0 ≤ G.op f v b := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq B := Classical.decEq B
  rw [op_eq]
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs <;> [exact hf _ _; rfl]) (Nat.cast_nonneg _)

/-- `G.op` is homogeneous under scalar multiplication. -/
theorem op_smul [Fintype E] [Fintype A] (G : PartialProjGame U V E A B) (c : ℝ) (f : U → A → ℝ)
    (v : V) (b : B) : G.op (fun u a => c * f u a) v b = c * G.op f v b := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq B := Classical.decEq B
  simp only [op_eq, ← mul_div_assoc, mul_sum]
  exact congrArg (· / _) <| sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring

/-- `G.op` commutes with finite sums. -/
theorem op_sum [Fintype E] [Fintype A] {ι : Type*} (s : Finset ι) (G : PartialProjGame U V E A B)
    (f : ι → U → A → ℝ) (v : V) (b : B) :
    G.op (fun u a => ∑ i ∈ s, f i u a) v b = ∑ i ∈ s, G.op (f i) v b := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq B := Classical.decEq B
  simp_rw [op_eq, ← sum_div]
  refine congrArg (· / _) <| (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => by
    split_ifs <;> simp).trans sum_comm).trans sum_comm

/-- Summing `G.op f v b` over right labels `b` is bounded by the average over incident edges. -/
theorem sum_op_le [Fintype E] [DecidableEq V] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) {f : U → A → ℝ} (hf : ∀ u a, 0 ≤ f u a) (v : V) :
    ∑ b : B, G.op f v b ≤
      (∑ e ∈ univ.filter (G.dst · = v), ∑ a : A, f (G.src e) a) / G.degR v := by
  let _ : DecidableEq B := Classical.decEq B
  simp only [op_eq, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [sum_comm]
  exact sum_le_sum fun e _ => by
    rw [sum_comm]
    exact sum_le_sum fun a _ => by cases G.π e a <;> [simpa using hf (G.src e) a; simp]

/-- If `f` is a sub-assignment, then `G.op f` is also a sub-assignment. -/
theorem isSubAssign_op [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B)
    {f : U → A → ℝ} (hf : IsSubAssign f) : IsSubAssign (G.op f) := by
  let _ : DecidableEq V := Classical.decEq V
  refine ⟨G.op_nonneg hf.left, fun v => (G.sum_op_le hf.left v).trans ?_⟩
  rcases Nat.eq_zero_or_pos (G.degR v) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact (sum_le_sum fun e _ => hf.right (G.src e)).trans_eq
      (by rw [sum_const, nsmul_eq_mul, mul_one, ← degR_eq])

/-- `G.collisionNormSq f` is nonnegative. -/
theorem collisionNormSq_nonneg [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) (f : U → A → ℝ) : 0 ≤ G.collisionNormSq f := by
  let _ : DecidableEq V := Classical.decEq V
  rw [collisionNormSq_eq]
  exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

/-- `G.collisionNormSq` scales quadratically. -/
theorem collisionNormSq_smul [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B)
    (c : ℝ) (f : U → A → ℝ) :
    G.collisionNormSq (fun u a => c * f u a) = c ^ 2 * G.collisionNormSq f := by
  let _ : DecidableEq V := Classical.decEq V
  simp only [collisionNormSq_eq, op_smul, mul_pow, ← mul_sum, ← mul_div_assoc]
  rw [mul_sum]
  exact congrArg (· / _) <| sum_congr rfl fun _ _ => by ring

/-- Edge-average vertex-mass upper bound on `G.collisionNormSq f` for nonnegative `f`. -/
theorem collisionNormSq_le_edgeAvg [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) {f : U → A → ℝ} (hf : ∀ u a, 0 ≤ f u a) :
    G.collisionNormSq f ≤ (∑ e : E, (∑ a : A, f (G.src e) a) ^ 2) / Fintype.card E := by
  let _ : DecidableEq V := Classical.decEq V
  rw [collisionNormSq_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image G.dst) (g := G.dst)
    (fun e _ => mem_image_of_mem G.dst (mem_univ e))]
  refine sum_le_sum fun v hv => ?_
  have hdR : (0 : ℝ) < G.degR v := Nat.cast_pos.mpr (G.degR_pos_of_mem_image hv)
  have hsq : ∑ b : B, G.op f v b ^ 2 ≤ (∑ b : B, G.op f v b) ^ 2 := by
    rw [sq, sum_mul]
    exact sum_le_sum fun b _ => sq (G.op f v b) ▸ mul_le_mul_of_nonneg_left
      (single_le_sum (fun b' _ => G.op_nonneg hf v b') (mem_univ b)) (G.op_nonneg hf v b)
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ.filter (G.dst · = v))
    (f := fun e => ∑ a : A, f (G.src e) a)
  rw [← degR_eq] at hcs
  calc (G.degR v : ℝ) * ∑ b : B, G.op f v b ^ 2
      ≤ (G.degR v : ℝ) * ((∑ e ∈ univ.filter (G.dst · = v), ∑ a : A, f (G.src e) a) /
          G.degR v) ^ 2 := mul_le_mul_of_nonneg_left
        (hsq.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => G.op_nonneg hf v _)
          (G.sum_op_le hf v) 2)) hdR.le
    _ = (∑ e ∈ univ.filter (G.dst · = v), ∑ a : A, f (G.src e) a) ^ 2 / G.degR v := by
        field_simp [hdR.ne']
    _ ≤ ∑ e ∈ univ.filter (G.dst · = v), (∑ a : A, f (G.src e) a) ^ 2 :=
        (div_le_iff₀ hdR).mpr (mul_comm _ (G.degR v : ℝ) ▸ hcs)

/-- Every sub-assignment achieves collision norm squared at most `G.val`. -/
theorem collisionNormSq_le_val [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B)
    {f : U → A → ℝ} (hf : IsSubAssign f) : G.collisionNormSq f ≤ G.val := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq B := Classical.decEq B
  rcases isEmpty_or_nonempty A with _ | _
  · simp [collisionNormSq_eq, op_eq, G.val_nonneg]
  rcases isEmpty_or_nonempty B with _ | _
  · simp [collisionNormSq_eq, G.val_nonneg]
  have hg := G.isSubAssign_op hf
  let φR : E → B → ℝ := fun e b => ∑ a : A, if G.π e a = some b then f (G.src e) a else 0
  obtain ⟨g₀, hg₀⟩ := sum_edge_mul_le_det G.dst hg.left hg.right (φ := φR)
    fun e b => sum_nonneg fun a _ => by split_ifs <;> [exact hf.left _ _; rfl]
  let φL : E → A → ℝ := fun e a => if G.π e a = some (g₀ (G.dst e)) then (1 : ℝ) else 0
  obtain ⟨f₀, hf₀⟩ := sum_edge_mul_le_det G.src hf.left hf.right (φ := φL)
    fun e a => by dsimp [φL]; split_ifs <;> norm_num
  refine le_trans ?_ (G.satFrac_le_val f₀ g₀)
  rw [collisionNormSq_eq, satFrac_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc (∑ v ∈ univ.image G.dst, (G.degR v : ℝ) * ∑ b : B, G.op f v b ^ 2)
      = ∑ e : E, ∑ b : B, G.op f (G.dst e) b * φR e b := by
        rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image G.dst) (g := G.dst)
          (fun e _ => mem_image_of_mem G.dst (mem_univ e))]
        refine sum_congr rfl fun v hv => ?_
        simp_rw [show ∀ b : B, G.op f v b ^ 2 = G.op f v b *
          (∑ e ∈ univ.filter (G.dst · = v), φR e b) / G.degR v from fun b => by
            rw [sq, op_eq, mul_div_assoc], ← sum_div]
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (G.degR_pos_of_mem_image hv).ne')]
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun e he => sum_congr rfl fun _ _ => by rw [(mem_filter.mp he).right]
    _ ≤ ∑ e : E, ∑ a : A, f (G.src e) a * φL e a :=
        hg₀.trans_eq <| sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
          dsimp [φL]
          split_ifs <;> ring
    _ ≤ (#(univ.filter fun e : E => G.π e (f₀ (G.src e)) = some (g₀ (G.dst e))) : ℝ) :=
        hf₀.trans_eq (by simp [φL, sum_boole])

private lemma collisionValSet_nonempty [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) :
    { r | ∃ f : U → A → ℝ, IsSubAssign f ∧ r = G.collisionNormSq f }.Nonempty :=
  ⟨G.collisionNormSq (fun _ _ => 0), fun _ _ => 0, ⟨fun _ _ => le_rfl, fun _ => by simp⟩, rfl⟩

/-- `0 ≤ G.collisionValSq`. -/
theorem collisionValSq_nonneg [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) : 0 ≤ G.collisionValSq :=
  Real.sSup_nonneg fun _ ⟨f, _, hr⟩ => hr ▸ G.collisionNormSq_nonneg f

scoped grind_pattern collisionValSq_nonneg => G.collisionValSq

/-- Every sub-assignment achieves collision norm squared at most `G.collisionValSq`. -/
theorem collisionNormSq_le_collisionValSq [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) {f : U → A → ℝ} (hf : IsSubAssign f) :
    G.collisionNormSq f ≤ G.collisionValSq :=
  le_csSup ⟨G.val, fun _ ⟨_, hf', hr⟩ => hr ▸ G.collisionNormSq_le_val hf'⟩ ⟨f, hf, rfl⟩

/-- Collision value upper bound: `‖G‖² ≤ val(G)`. -/
theorem collisionValSq_le_val [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) : G.collisionValSq ≤ G.val :=
  csSup_le G.collisionValSet_nonempty fun _ ⟨_, hf, hr⟩ => hr ▸ G.collisionNormSq_le_val hf

/-- Every deterministic strategy satisfies `satFrac(f₀, g₀)² ≤ ‖G‖²`. -/
theorem satFrac_sq_le_collisionValSq [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) (f₀ : U → A) (g₀ : V → B) :
    G.satFrac f₀ g₀ ^ 2 ≤ G.collisionValSq := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq A := Classical.decEq A
  let _ : DecidableEq B := Classical.decEq B
  rcases isEmpty_or_nonempty E with _ | _
  · simp [satFrac_eq, G.collisionValSq_nonneg]
  let f : U → A → ℝ := fun u a => if a = f₀ u then 1 else 0
  let p : V → ℝ := fun v => (G.degR v : ℝ) / Fintype.card E
  have hp0 : ∀ v ∈ univ.image G.dst, 0 ≤ p v := fun _ _ => by positivity
  have hp1 : ∑ v ∈ univ.image G.dst, p v = 1 := by
    rw [← sum_div, show (∑ v ∈ univ.image G.dst, (G.degR v : ℝ)) = Fintype.card E by
      exact_mod_cast G.sum_degR_image, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hsat : G.satFrac f₀ g₀ = ∑ v ∈ univ.image G.dst, p v * G.op f v (g₀ v) := by
    rw [satFrac_eq, ← sum_boole, ← sum_fiberwise_of_maps_to (s := univ) (t := univ.image G.dst)
      (g := G.dst) (fun e _ => mem_image_of_mem G.dst (mem_univ e))]
    simp only [p, div_mul_eq_mul_div, ← sum_div]
    refine congrArg (· / _) <| sum_congr rfl fun v hv => ?_
    rw [op_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (G.degR_pos_of_mem_image hv).ne')]
    exact sum_congr rfl fun e he => by
      rw [sum_eq_single (f₀ (G.src e)) (fun a _ ha => by simp [f, ha])
        (fun h => absurd (mem_univ _) h)]
      simp [f, (mem_filter.mp he).right]
  calc G.satFrac f₀ g₀ ^ 2
      ≤ ∑ v ∈ univ.image G.dst, p v * G.op f v (g₀ v) ^ 2 :=
        hsat ▸ sq_sum_weighted_le _ hp0 hp1
    _ ≤ G.collisionNormSq f := by
        simpa [collisionNormSq_eq, p, div_mul_eq_mul_div, ← sum_div] using sum_le_sum fun v hv =>
          mul_le_mul_of_nonneg_left (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (g₀ v)))
            (hp0 v hv)
    _ ≤ G.collisionValSq := G.collisionNormSq_le_collisionValSq
        ⟨fun _ _ => by dsimp [f]; split_ifs <;> norm_num, fun u => by simp [f]⟩

end ValueAndCollision

/-! ### Nonnegative Relaxed Value `valPlus`, Scale Invariance, and Sub-Projections -/

section ValPlusBasics

variable {U V E A B : Type*}

/-- Every normalized vector assignment achieves `G.vecCollisionSq Ω f ≤ 1`. -/
theorem vecCollisionSq_le_one [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B)
    {Ω : FinProbSpace} {f : Fin Ω.size → U → A → ℝ} (hf : IsVecAssign Ω f) :
    G.vecCollisionSq Ω f ≤ 1 := by
  calc G.vecCollisionSq Ω f
      ≤ (∑ e : E, vecVertexNormSq Ω f (G.src e)) / Fintype.card E :=
        (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (G.collisionNormSq_le_edgeAvg (hf.left ω))
          (Ω.weight_nonneg ω)).trans_eq <| by
            simp only [vecVertexNormSq_eq, ← mul_div_assoc, ← sum_div]
            exact congrArg (· / _) (by simp_rw [mul_sum]; rw [sum_comm])
    _ ≤ (∑ _e : E, (1 : ℝ)) / Fintype.card E :=
        div_le_div_of_nonneg_right (sum_le_sum fun e _ => hf.right (G.src e)) (Nat.cast_nonneg _)
    _ ≤ 1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]; exact div_self_le_one _

/-- `G.valPlusSet` is nonempty (witnessed by the zero assignment on `FinProbSpace.unit`). -/
theorem valPlusSet_nonempty [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    G.valPlusSet.Nonempty :=
  ⟨G.vecCollisionSq FinProbSpace.unit (fun _ _ _ => 0), FinProbSpace.unit, fun _ _ _ => 0,
    ⟨fun _ _ _ => le_rfl, fun _ => by simp [vecVertexNormSq_eq]⟩, rfl⟩

/-- `G.valPlusSet` is bounded above by `1`. -/
theorem bddAbove_valPlusSet [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    BddAbove G.valPlusSet :=
  ⟨1, fun _ ⟨_, _, hf, hr⟩ => hr ▸ G.vecCollisionSq_le_one hf⟩

/-- `0 ≤ G.valPlusSq`. -/
theorem valPlusSq_nonneg [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    0 ≤ G.valPlusSq :=
  Real.sSup_nonneg fun _ ⟨Ω, f, _, hr⟩ =>
    hr ▸ sum_nonneg fun ω _ => mul_nonneg (Ω.weight_nonneg ω) (G.collisionNormSq_nonneg (f ω))

scoped grind_pattern valPlusSq_nonneg => G.valPlusSq

/-- `G.valPlusSq ≤ 1`. -/
theorem valPlusSq_le_one [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    G.valPlusSq ≤ 1 :=
  csSup_le G.valPlusSet_nonempty fun _ ⟨_, _, hf, hr⟩ => hr ▸ G.vecCollisionSq_le_one hf

scoped grind_pattern valPlusSq_le_one => G.valPlusSq

/-- `0 ≤ G.valPlus`. -/
theorem valPlus_nonneg [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    0 ≤ G.valPlus := Real.sqrt_nonneg _

scoped grind_pattern valPlus_nonneg => G.valPlus

/-- `G.valPlus ≤ 1`. -/
theorem valPlus_le_one [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    G.valPlus ≤ 1 := Real.sqrt_le_one.mpr G.valPlusSq_le_one

scoped grind_pattern valPlus_le_one => G.valPlus

/-- `G.valPlus ^ 2 = G.valPlusSq`. -/
@[simp, scoped grind =]
theorem valPlus_sq [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    G.valPlus ^ 2 = G.valPlusSq := Real.sq_sqrt G.valPlusSq_nonneg

/-- Every normalized vector assignment achieves at most `G.valPlusSq`. -/
theorem vecCollisionSq_le_valPlusSq [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) {Ω : FinProbSpace} {f : Fin Ω.size → U → A → ℝ}
    (hf : IsVecAssign Ω f) : G.vecCollisionSq Ω f ≤ G.valPlusSq :=
  le_csSup G.bddAbove_valPlusSet ⟨Ω, f, hf, rfl⟩

/-- `‖G‖² ≤ val+(G)²`. -/
theorem collisionValSq_le_valPlusSq [Fintype E] [Fintype A] [Fintype B]
    (G : PartialProjGame U V E A B) : G.collisionValSq ≤ G.valPlusSq :=
  csSup_le G.collisionValSet_nonempty fun _ ⟨f, hf, hr⟩ => hr ▸ by
    simpa [vecCollisionSq_eq] using G.vecCollisionSq_le_valPlusSq (Ω := FinProbSpace.unit)
      (f := fun _ => f) ⟨fun _ => hf.left, fun u => by
        simpa [vecVertexNormSq_eq] using
          pow_le_pow_left₀ (sum_nonneg fun a _ => hf.left u a) (hf.right u) 2⟩

/-- `val(G) ≤ val+(G)`. -/
theorem val_le_valPlus [Fintype E] [Fintype A] [Fintype B] (G : PartialProjGame U V E A B) :
    G.val ≤ G.valPlus :=
  Real.sSup_le (fun _ ⟨f₀, g₀, hr⟩ =>
    hr ▸ Real.le_sqrt_of_sq_le
      ((G.satFrac_sq_le_collisionValSq f₀ g₀).trans G.collisionValSq_le_valPlusSq))
    G.valPlus_nonneg

scoped grind_pattern val_le_valPlus => G.val

/-- Scale-invariant finite-weight characterization of `valPlusSq`. -/
theorem weighted_sum_collisionNormSq_le [Fintype E] [Fintype A] [Fintype B] {ι : Type*}
    [Fintype ι] (G : PartialProjGame U V E A B) {w : ι → ℝ} {h : ι → U → A → ℝ} {M : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hh : ∀ i u a, 0 ≤ h i u a)
    (hbound : ∀ u : U, ∑ i : ι, w i * (∑ a : A, h i u a) ^ 2 ≤ M) :
    ∑ i : ι, w i * G.collisionNormSq (h i) ≤ G.valPlusSq * M := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq B := Classical.decEq B
  rcases isEmpty_or_nonempty U with _ | _
  · have : IsEmpty E := ⟨fun e => IsEmpty.false (G.src e)⟩
    have hvp0 : G.valPlusSq = 0 := le_antisymm
      (csSup_le G.valPlusSet_nonempty fun _ ⟨_, _, _, hr⟩ =>
        hr ▸ by simp [vecCollisionSq_eq, collisionNormSq_eq]) G.valPlusSq_nonneg
    simp [collisionNormSq_eq, hvp0]
  have hM : 0 ≤ M :=
    (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)).trans (hbound (Classical.arbitrary U))
  rcases eq_or_lt_of_le (sum_nonneg fun i _ => hw i) with hW0 | hWpos
  · have hwi0 := (sum_eq_zero_iff_of_nonneg fun j _ => hw j).mp hW0.symm
    simp [fun i => hwi0 i (mem_univ i), mul_nonneg G.valPlusSq_nonneg hM]
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · suffices ∀ i, w i * G.collisionNormSq (h i) = 0 by simp [this]
    intro i
    rcases eq_or_lt_of_le (hw i) with hwi | hwipos
    · rw [← hwi, zero_mul]
    · have hhi0 : ∀ u a, h i u a = 0 := fun u a => by
        have h0 := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)).mp
          (le_antisymm (hbound u) (sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)))
          i (mem_univ i)
        exact (sum_eq_zero_iff_of_nonneg fun a' _ => hh i u a').mp
          (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hwipos.ne')) a (mem_univ a)
      rw [show G.collisionNormSq (h i) = 0 by simp [collisionNormSq_eq, op_eq, hhi0], mul_zero]
  · obtain ⟨Ω, emb, hemb⟩ := FinProbSpace.exists_of_nonneg hw hWpos
    let W : ℝ := ∑ i : ι, w i
    have hssq : Real.sqrt (W / M) ^ 2 = W / M := Real.sq_sqrt (div_nonneg hWpos.le hMpos.le)
    let f : Fin Ω.size → U → A → ℝ := fun ω u a => Real.sqrt (W / M) * h (emb ω) u a
    have hscale : ∀ F : ι → ℝ, ∑ ω, Ω.weight ω * (W / M * F (emb ω)) = (∑ i, w i * F i) / M :=
      fun F => by
        simp_rw [mul_left_comm (Ω.weight _) (W / M), ← mul_sum, hemb F]
        dsimp only [W]
        field_simp [hWpos.ne']
    have hf : IsVecAssign Ω f :=
      ⟨fun _ _ _ => mul_nonneg (Real.sqrt_nonneg _) (hh _ _ _), fun u => by
        simp only [vecVertexNormSq_eq, f, ← mul_sum, mul_pow, hssq]
        exact (hscale (fun i => (∑ a : A, h i u a) ^ 2)).trans_le
          ((div_le_one hMpos).mpr (hbound u))⟩
    have hlhs : G.vecCollisionSq Ω f = (∑ i, w i * G.collisionNormSq (h i)) / M := by
      simp only [vecCollisionSq_eq, f, G.collisionNormSq_smul, hssq]
      exact hscale (fun i => G.collisionNormSq (h i))
    exact (div_le_iff₀ hMpos).mp (hlhs ▸ G.vecCollisionSq_le_valPlusSq hf)

/-- Monotonicity of `G.op` under sub-projections for nonnegative `f`. -/
theorem op_mono_of_isSubProj [Fintype E] [Fintype A] {G₁ G₂ : PartialProjGame U V E A B}
    (hsub : IsSubProj G₁ G₂) {f : U → A → ℝ} (hf : ∀ u a, 0 ≤ f u a) (v : V) (b : B) :
    G₁.op f v b ≤ G₂.op f v b := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq B := Classical.decEq B
  obtain ⟨hsrc, hdst, hπ⟩ := hsub
  simp only [op_eq, degR_eq, hsrc, hdst]
  refine div_le_div_of_nonneg_right (sum_le_sum fun e _ => sum_le_sum fun a _ => ?_)
    (Nat.cast_nonneg _)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hπ e a b h1) h2
  · exact hf _ _
  · exact le_rfl

/-- Monotonicity of `val` under sub-projections. -/
theorem val_mono_of_isSubProj [Fintype E] {G₁ G₂ : PartialProjGame U V E A B}
    (hsub : IsSubProj G₁ G₂) : G₁.val ≤ G₂.val := by
  let _ : DecidableEq B := Classical.decEq B
  obtain ⟨hsrc, hdst, hπ⟩ := hsub
  refine Real.sSup_le ?_ G₂.val_nonneg
  rintro _ ⟨f, g, rfl⟩
  refine le_trans ?_ (G₂.satFrac_le_val f g)
  simp only [satFrac_eq, hsrc, hdst]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun e he => by
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact hπ e _ _ he)) (Nat.cast_nonneg _)

/-- Monotonicity of `valPlusSq` under sub-projections. -/
theorem valPlusSq_mono_of_isSubProj [Fintype E] [Fintype A] [Fintype B]
    {G₁ G₂ : PartialProjGame U V E A B} (hsub : IsSubProj G₁ G₂) :
    G₁.valPlusSq ≤ G₂.valPlusSq := by
  let _ : DecidableEq V := Classical.decEq V
  refine csSup_le G₁.valPlusSet_nonempty fun _ ⟨Ω, f, hf, hr⟩ => hr ▸ ?_
  refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (Ω.weight_nonneg ω)).trans
    (G₂.vecCollisionSq_le_valPlusSq hf)
  simp only [collisionNormSq_eq, degR_eq, hsub.right.left]
  exact div_le_div_of_nonneg_right (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun b _ => pow_le_pow_left₀ (G₁.op_nonneg (hf.left ω) v b)
      (op_mono_of_isSubProj hsub (hf.left ω) v b) 2) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Monotonicity of `valPlus` under sub-projections. -/
theorem valPlus_mono_of_isSubProj [Fintype E] [Fintype A] [Fintype B]
    {G₁ G₂ : PartialProjGame U V E A B} (hsub : IsSubProj G₁ G₂) :
    G₁.valPlus ≤ G₂.valPlus := Real.sqrt_le_sqrt (valPlusSq_mono_of_isSubProj hsub)

end ValPlusBasics

end

end PartialProjGame

/-! ### Cheeger Function `ψ(x) = 1 - √(1 - x²)` and Elementary Inequalities -/

section CheegerInequalities

/-- The Dinur-Steurer Cheeger threshold function `ψ(x) = 1 - √(1 - x²)` on `[0, 1]`. -/
noncomputable def cheegerPsi (x : ℝ) : ℝ := 1 - Real.sqrt (1 - x ^ 2)

/-- Defining equation for `cheegerPsi`. -/
@[scoped grind =]
theorem cheegerPsi_eq (x : ℝ) : cheegerPsi x = 1 - Real.sqrt (1 - x ^ 2) := by rfl

/-- `cheegerPsi 0 = 0`. -/
@[simp, scoped grind =]
theorem cheegerPsi_zero : cheegerPsi 0 = 0 := by simp [cheegerPsi]

/-- `cheegerPsi 1 = 1`. -/
@[simp, scoped grind =]
theorem cheegerPsi_one : cheegerPsi 1 = 1 := by simp [cheegerPsi]

/-- `0 ≤ cheegerPsi x` for all `x`. -/
theorem cheegerPsi_nonneg (x : ℝ) : 0 ≤ cheegerPsi x := by
  rw [cheegerPsi, sub_nonneg, Real.sqrt_le_one]
  linarith [sq_nonneg x]

scoped grind_pattern cheegerPsi_nonneg => cheegerPsi x

/-- `cheegerPsi x ≤ 1` for all `x`. -/
theorem cheegerPsi_le_one (x : ℝ) : cheegerPsi x ≤ 1 := by
  rw [cheegerPsi]
  linarith [Real.sqrt_nonneg (1 - x ^ 2)]

scoped grind_pattern cheegerPsi_le_one => cheegerPsi x

/-- Sub-homogeneity `cheegerPsi (t * x) ≤ t * cheegerPsi x` for `t, x ∈ [0, 1]`. -/
theorem cheegerPsi_mul_le {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cheegerPsi (t * x) ≤ t * cheegerPsi x := by
  rw [cheegerPsi, cheegerPsi]
  have hs1 : Real.sqrt (1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg x])
  suffices h : 1 - t + t * Real.sqrt (1 - x ^ 2) ≤ Real.sqrt (1 - (t * x) ^ 2) by linarith
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith)
  nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1), Real.sqrt_nonneg (1 - x ^ 2)]

private lemma abs_sub_sq_sum_le_diff_sq {ι : Type*} [Fintype ι] {w A B : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    (∑ i, w i * (|A i - B i| / 2)) ^ 2 ≤
      (∑ i, w i * ((A i + B i) / 2)) ^ 2 - (∑ i, w i * Real.sqrt (A i * B i)) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun i => Real.sqrt (w i / 2) * |Real.sqrt (A i) - Real.sqrt (B i)|)
    (fun i => Real.sqrt (w i / 2) * (Real.sqrt (A i) + Real.sqrt (B i)))
  have hsq : ∀ s : ℝ, ∑ i, (Real.sqrt (w i / 2) * (Real.sqrt (A i) + s * Real.sqrt (B i))) ^ 2 =
      (∑ i, w i * ((A i + s ^ 2 * B i) / 2)) + s * ∑ i, w i * Real.sqrt (A i * B i) := fun s => by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      rw [mul_pow, Real.sq_sqrt (by linarith [hw i]), add_sq, mul_pow, Real.sq_sqrt (hA i),
        Real.sq_sqrt (hB i), mul_assoc 2, mul_left_comm (Real.sqrt (A i)) s, ← Real.sqrt_mul (hA i)]
      ring
  have h1 : ∑ i, (Real.sqrt (w i / 2) * |Real.sqrt (A i) - Real.sqrt (B i)|) ^ 2 =
      (∑ i, w i * ((A i + B i) / 2)) - ∑ i, w i * Real.sqrt (A i * B i) := by
    have := hsq (-1)
    simp only [neg_one_mul, neg_one_sq, one_mul, ← sub_eq_add_neg] at this
    exact (sum_congr rfl fun _ _ => by rw [mul_pow, sq_abs, ← mul_pow]).trans this
  have h2 := hsq 1
  simp only [one_mul, one_pow] at h2
  rw [show ∑ i, (Real.sqrt (w i / 2) * |Real.sqrt (A i) - Real.sqrt (B i)|) *
        (Real.sqrt (w i / 2) * (Real.sqrt (A i) + Real.sqrt (B i))) =
        ∑ i, w i * (|A i - B i| / 2) from sum_congr rfl fun i _ => by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (by linarith [hw i]),
        show |Real.sqrt (A i) - Real.sqrt (B i)| * (Real.sqrt (A i) + Real.sqrt (B i)) =
          |A i - B i| by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul,
          show (Real.sqrt (A i) - Real.sqrt (B i)) * (Real.sqrt (A i) + Real.sqrt (B i)) =
            Real.sqrt (A i) ^ 2 - Real.sqrt (B i) ^ 2 by ring, Real.sq_sqrt (hA i),
          Real.sq_sqrt (hB i)]]
      ring, h1, h2] at hcs
  nlinarith

/-- Weighted geometric-mean lower bound implies weighted minimum lower bound via `cheegerPsi`. -/
theorem sum_min_ge_cheegerPsi {ι : Type*} [Fintype ι] {w A B : ι → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hρ0 : 0 ≤ ρ)
    (hgeom : ρ * (∑ i, w i * ((A i + B i) / 2)) ≤ ∑ i, w i * Real.sqrt (A i * B i)) :
    cheegerPsi ρ * (∑ i, w i * ((A i + B i) / 2)) ≤ ∑ i, w i * min (A i) (B i) := by
  let M : ℝ := ∑ i, w i * ((A i + B i) / 2)
  have hM0 : 0 ≤ M := sum_nonneg fun i _ => mul_nonneg (hw i) (by linarith [hA i, hB i])
  change cheegerPsi ρ * M ≤ _
  rcases eq_or_lt_of_le hM0 with hMz | hMpos
  · rw [← hMz, mul_zero]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (le_min (hA i) (hB i))
  · have hbound : (∑ i, w i * (|A i - B i| / 2)) ^ 2 ≤ (1 - ρ ^ 2) * M ^ 2 := by
      nlinarith [abs_sub_sq_sum_le_diff_sq hw hA hB,
        pow_le_pow_left₀ (mul_nonneg hρ0 hM0) hgeom 2]
    have h1r : 0 ≤ 1 - ρ ^ 2 := by
      nlinarith [sq_nonneg (∑ i, w i * (|A i - B i| / 2)), pow_pos hMpos 2]
    have hdiff_le : ∑ i, w i * (|A i - B i| / 2) ≤ Real.sqrt (1 - ρ ^ 2) * M :=
      le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hM0)
        (by rw [mul_pow, Real.sq_sqrt h1r]; exact hbound)
    have hmin : ∑ i, w i * min (A i) (B i) = M - ∑ i, w i * (|A i - B i| / 2) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (A i) (B i) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [hmin, cheegerPsi]
    linarith

/-- Indicator-filtered form of `sum_min_ge_cheegerPsi`. -/
theorem sum_ite_min_ge_cheegerPsi {ι : Type*} [Fintype ι] {w A B : ι → ℝ} (P : ι → Prop)
    [DecidablePred P] {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hρ0 : 0 ≤ ρ)
    (hgeom : ρ * (∑ i, w i * ((A i + B i) / 2)) ≤
      ∑ i, w i * (if P i then Real.sqrt (A i * B i) else 0)) :
    cheegerPsi ρ * (∑ i, w i * ((A i + B i) / 2)) ≤
      ∑ i, w i * (if P i then min (A i) (B i) else 0) := by
  let M : ℝ := ∑ i, w i * ((A i + B i) / 2)
  let w' : ι → ℝ := fun i => if P i then w i else 0
  let M₁ : ℝ := ∑ i, w' i * ((A i + B i) / 2)
  have hw' : ∀ i, 0 ≤ w' i := fun i => by dsimp [w']; split_ifs <;> [exact hw i; exact le_rfl]
  have hM0 : 0 ≤ M := sum_nonneg fun i _ => mul_nonneg (hw i) (by linarith [hA i, hB i])
  have hM₁0 : 0 ≤ M₁ := sum_nonneg fun i _ => mul_nonneg (hw' i) (by linarith [hA i, hB i])
  have hM₁le : M₁ ≤ M := sum_le_sum fun i _ => by
    dsimp [w']
    split_ifs <;> [exact le_rfl; exact by simpa using mul_nonneg (hw i) (by linarith [hA i, hB i])]
  have hAM : ∑ i, w' i * Real.sqrt (A i * B i) ≤ M₁ := sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by
      nlinarith [Real.sq_sqrt (hA i), Real.sq_sqrt (hB i), Real.sqrt_mul (hA i) (B i),
        sq_nonneg (Real.sqrt (A i) - Real.sqrt (B i))]) (hw' i)
  have hG_eq : ∑ i, w i * (if P i then Real.sqrt (A i * B i) else 0) =
      ∑ i, w' i * Real.sqrt (A i * B i) :=
    sum_congr rfl fun _ _ => by dsimp [w']; split_ifs <;> ring
  rw [show ∑ i, w i * (if P i then min (A i) (B i) else 0) = ∑ i, w' i * min (A i) (B i) from
    sum_congr rfl fun _ _ => by dsimp [w']; split_ifs <;> ring]
  rcases eq_or_lt_of_le hM₁0 with hM₁z | hM₁pos
  · have hnn : 0 ≤ ∑ i, w' i * min (A i) (B i) :=
      sum_nonneg fun i _ => mul_nonneg (hw' i) (le_min (hA i) (hB i))
    have hGz := le_antisymm (hAM.trans_eq hM₁z.symm)
      (sum_nonneg fun i _ => mul_nonneg (hw' i) (Real.sqrt_nonneg _))
    rcases mul_eq_zero.mp (le_antisymm (by rw [hG_eq, hGz] at hgeom; exact hgeom)
      (mul_nonneg hρ0 hM0)) with rfl | hMz
    · simpa using hnn
    · simpa [M, hMz] using hnn
  · have hMpos : 0 < M := hM₁pos.trans_le hM₁le
    let lam : ℝ := M₁ / M
    have hlam0 : 0 < lam := div_pos hM₁pos hMpos
    have hρ'M₁ : (ρ / lam) * M₁ = ρ * M := by dsimp [lam]; field_simp [hM₁pos.ne', hMpos.ne']
    have hsub := sum_min_ge_cheegerPsi hw' hA hB (div_nonneg hρ0 hlam0.le) (by rwa [hρ'M₁, ← hG_eq])
    have hconv : cheegerPsi ρ ≤ lam * cheegerPsi (ρ / lam) := by
      simpa [mul_div_cancel₀ ρ hlam0.ne'] using
        cheegerPsi_mul_le hlam0.le ((div_le_one hMpos).mpr hM₁le) (div_nonneg hρ0 hlam0.le)
          (by nlinarith [hG_eq])
    exact ((mul_le_mul_of_nonneg_right hconv hM0).trans_eq
      (by rw [mul_right_comm, div_mul_cancel₀ M₁ hMpos.ne', mul_comm])).trans hsub

end CheegerInequalities

/-! ### Derandomization and Cheeger Threshold Rounding -/

namespace PartialProjGame

noncomputable section

section CheegerRounding

variable {U V E A B : Type*}

/-- `G.symWeight` is nonnegative. -/
theorem symWeight_nonneg [Fintype E] (G : PartialProjGame U V E A B) (e₁ e₂ : E) :
    0 ≤ G.symWeight e₁ e₂ := by
  let _ : DecidableEq V := Classical.decEq V
  rw [symWeight_eq]
  split_ifs <;> positivity

/-- `G.symWeight` is symmetric. -/
theorem symWeight_comm [Fintype E] (G : PartialProjGame U V E A B) (e₁ e₂ : E) :
    G.symWeight e₁ e₂ = G.symWeight e₂ e₁ := by
  let _ : DecidableEq V := Classical.decEq V
  by_cases h : G.dst e₁ = G.dst e₂ <;> simp [symWeight_eq, h, eq_comm]

/-- First-coordinate marginal of `G.symWeight`: summing over `e₂` yields `1 / |E|`. -/
theorem sum_symWeight_right [Fintype E] (G : PartialProjGame U V E A B) (e₁ : E) :
    ∑ e₂ : E, G.symWeight e₁ e₂ = 1 / Fintype.card E := by
  let _ : DecidableEq V := Classical.decEq V
  simp only [symWeight_eq, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [show univ.filter (fun e₂ : E => G.dst e₁ = G.dst e₂) =
      univ.filter (G.dst · = G.dst e₁) from by ext; simp [eq_comm], ← degR_eq]
  field_simp [Nat.cast_ne_zero.mpr
    (G.degR_pos_of_mem_image (mem_image_of_mem G.dst (mem_univ e₁))).ne']

/-- Average marginal identity for `G.symWeight` on `E × E`. -/
theorem symWeight_sum_avg [Fintype E] (G : PartialProjGame U V E A B) (φ : U → ℝ) :
    ∑ p : E × E, G.symWeight p.fst p.snd * ((φ (G.src p.fst) + φ (G.src p.snd)) / 2) =
      (∑ e : E, φ (G.src e)) / Fintype.card E := by
  have h1 : ∑ p : E × E, G.symWeight p.fst p.snd * φ (G.src p.fst) =
      (∑ e : E, φ (G.src e)) / Fintype.card E := by
    rw [Fintype.sum_prod_type]
    simp_rw [← sum_mul, G.sum_symWeight_right, one_div_mul_eq_div, ← sum_div]
  have h2 : ∑ p : E × E, G.symWeight p.fst p.snd * φ (G.src p.snd) =
      ∑ p : E × E, G.symWeight p.fst p.snd * φ (G.src p.fst) :=
    (Equiv.sum_comp (Equiv.prodComm E E) _).symm.trans <|
      sum_congr rfl fun _ _ => by simp [G.symWeight_comm]
  linarith [show ∑ p : E × E, G.symWeight p.fst p.snd * ((φ (G.src p.fst) + φ (G.src p.snd)) / 2) =
      ((∑ p : E × E, G.symWeight p.fst p.snd * φ (G.src p.fst)) +
        ∑ p : E × E, G.symWeight p.fst p.snd * φ (G.src p.snd)) / 2 by
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun _ _ => by ring]

/-- Total weight of `G.symWeight` on `E × E` is `1` when `E` is nonempty. -/
theorem sum_symWeight [Fintype E] [Nonempty E] (G : PartialProjGame U V E A B) :
    ∑ p : E × E, G.symWeight p.fst p.snd = 1 := by
  simpa [div_self (Nat.cast_ne_zero (R := ℝ).mpr (Fintype.card_ne_zero (α := E)))] using
    G.symWeight_sum_avg (fun _ => (1 : ℝ))

/-- Symmetrized `E × E` representation of `G.collisionNormSq` for deterministic assignments. -/
theorem collisionNormSq_det_eq_sym [Fintype E] [Fintype A] [DecidableEq A] [Fintype B]
    (G : PartialProjGame U V E A B) (x : U → A) (z : U → ℝ)
    [instC : DecidablePred fun p : E × E =>
      G.Collides p.fst (x (G.src p.fst)) p.snd (x (G.src p.snd))] :
    G.collisionNormSq (fun u a => if a = x u then z u else 0) =
      ∑ p : E × E, G.symWeight p.fst p.snd *
        (if G.Collides p.fst (x (G.src p.fst)) p.snd (x (G.src p.snd)) then
          z (G.src p.fst) * z (G.src p.snd) else 0) := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq B := Classical.decEq B
  let _ : ∀ e₁ e₂ : E, Decidable (G.Collides e₁ (x (G.src e₁)) e₂ (x (G.src e₂))) :=
    fun e₁ e₂ => instC (e₁, e₂)
  rw [collisionNormSq_eq, sum_div, show ∑ p : E × E, G.symWeight p.fst p.snd *
        (if G.Collides p.fst (x (G.src p.fst)) p.snd (x (G.src p.snd)) then
          z (G.src p.fst) * z (G.src p.snd) else 0) =
      ∑ v ∈ univ.image G.dst, ∑ e₁ ∈ univ.filter (G.dst · = v), ∑ e₂ ∈ univ.filter (G.dst · = v),
        (1 / ((Fintype.card E : ℝ) * G.degR v)) *
          (if G.Collides e₁ (x (G.src e₁)) e₂ (x (G.src e₂)) then
            z (G.src e₁) * z (G.src e₂) else 0) from by
    rw [Fintype.sum_prod_type, ← sum_fiberwise_of_maps_to (s := univ) (t := univ.image G.dst)
      (g := G.dst) (fun e _ => mem_image_of_mem G.dst (mem_univ e))]
    refine sum_congr rfl fun v _ => sum_congr rfl fun e₁ he₁ => ?_
    rw [sum_filter]
    exact sum_congr rfl fun _ _ => by
      simp only [symWeight_eq, (mem_filter.mp he₁).right, eq_comm]; split_ifs <;> ring]
  refine sum_congr rfl fun v hv => ?_
  simp_rw [show ∀ b : B, G.op (fun u a => if a = x u then z u else 0) v b =
      (∑ e ∈ univ.filter (G.dst · = v),
        if G.π e (x (G.src e)) = some b then z (G.src e) else 0) / G.degR v from fun b => by
    simp only [op_eq]
    refine congrArg (· / _) <| sum_congr rfl fun e _ => by
      rw [sum_eq_single (x (G.src e)) (fun _ _ hne => by simp [hne])
        (fun h => absurd (mem_univ _) h)]
      simp, div_pow, ← sum_div]
  rw [show (G.degR v : ℝ) * (_ / (G.degR v : ℝ) ^ 2) / Fintype.card E =
      (∑ b : B, (∑ e ∈ univ.filter (G.dst · = v),
        if G.π e (x (G.src e)) = some b then z (G.src e) else 0) ^ 2) /
        ((Fintype.card E : ℝ) * G.degR v) by
      field_simp [Nat.cast_ne_zero.mpr (G.degR_pos_of_mem_image hv).ne']]
  simp_rw [sq, sum_mul, mul_sum, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e₁ _ => sum_comm.trans <| sum_congr rfl fun e₂ _ => ?_
  rw [← sum_mul, show ∑ b : B, (if G.π e₁ (x (G.src e₁)) = some b then z (G.src e₁) else 0) *
        (if G.π e₂ (x (G.src e₂)) = some b then z (G.src e₂) else 0) =
      if G.Collides e₁ (x (G.src e₁)) e₂ (x (G.src e₂)) then
        z (G.src e₁) * z (G.src e₂) else 0 by
    cases h1 : G.π e₁ (x (G.src e₁)) <;> cases h2 : G.π e₂ (x (G.src e₂)) <;>
      simp [Collides, h1, h2, Option.some.injEq, eq_comm]]
  split_ifs <;> ring

/-- Symmetrized `E × E` representation of `G.collisionNormSq` for a `0/1` partial assignment. -/
theorem collisionNormSq_zeroOne_eq_sym [Fintype E] [Fintype A] [DecidableEq A] [Fintype B]
    (G : PartialProjGame U V E A B) (x : U → A) (act : U → Bool)
    [instC : DecidablePred fun p : E × E =>
      G.Collides p.fst (x (G.src p.fst)) p.snd (x (G.src p.snd))] :
    G.collisionNormSq (fun u a => if act u ∧ a = x u then 1 else 0) =
      ∑ p : E × E, G.symWeight p.fst p.snd *
        (if G.Collides p.fst (x (G.src p.fst)) p.snd (x (G.src p.snd)) then
          (if act (G.src p.fst) then 1 else 0) * (if act (G.src p.snd) then 1 else 0) else 0) := by
  rw [show (fun u a => if act u ∧ a = x u then (1 : ℝ) else 0) =
      (fun u a => if a = x u then (if act u then (1 : ℝ) else 0) else 0) from
    funext fun u => funext fun a => by split_ifs <;> simp_all]
  exact G.collisionNormSq_det_eq_sym x (fun u => if act u then 1 else 0)

private lemma prod_prob_marginal {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {q : ι → α → ℝ} (hq1 : ∀ i, ∑ a : α, q i a = 1) (i₀ : ι) (φ : α → ℝ) :
    ∑ x : ι → α, (∏ i, q i (x i)) * φ (x i₀) = ∑ a : α, q i₀ a * φ a := by
  let g : ι → α → ℝ := fun i a => if i = i₀ then q i a * φ a else q i a
  have hprod : ∀ x : ι → α, (∏ i, q i (x i)) * φ (x i₀) = ∏ i, g i (x i) := fun x => by
    rw [← mul_prod_erase univ (fun i => g i (x i)) (mem_univ i₀),
      ← mul_prod_erase univ (fun i => q i (x i)) (mem_univ i₀),
      prod_congr rfl fun i hi => show g i (x i) = q i (x i) by simp [g, (mem_erase.mp hi).left]]
    simp only [g, ↓reduceIte]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ i₀),
    prod_eq_one fun i hi => by simpa [g, (mem_erase.mp hi).left] using hq1 i, mul_one]
  simp only [g, ↓reduceIte]

/-- Any nonnegative fractional assignment `h` derandomizes to a deterministic fractional assignment
with the same vertex masses and at least as large collision norm squared. -/
theorem exists_det_ge_collisionNormSq [Fintype E] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] (G : PartialProjGame U V E A B) {h : U → A → ℝ} (hh : ∀ u a, 0 ≤ h u a) :
    ∃ x : U → A,
      G.collisionNormSq h ≤ G.collisionNormSq (fun u a => if a = x u then ∑ a', h u a' else 0) := by
  let _ : DecidableEq U := Classical.decEq U
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq B := Classical.decEq B
  let S : Finset U := univ.image G.src
  let z : U → ℝ := fun u => ∑ a : A, h u a
  let q : U → A → ℝ := fun u a =>
    if z u = 0 then (if a = Classical.arbitrary A then 1 else 0) else h u a / z u
  have hq0 : ∀ u a, 0 ≤ q u a := fun u a => by
    dsimp only [q]
    split_ifs <;> [norm_num; norm_num; exact div_nonneg (hh u a) (sum_nonneg fun _ _ => hh u _)]
  have hq1 : ∀ u, ∑ a : A, q u a = 1 := fun u => by
    by_cases hz : z u = 0
    · simp [q, hz]
    · rw [show ∑ a : A, q u a = z u / z u by simp [q, hz, z, ← sum_div], div_self hz]
  let P : ({u // u ∈ S} → A) → ℝ := fun x => ∏ u : {u // u ∈ S}, q u.val (x u)
  have hP0 : ∀ x, 0 ≤ P x := fun x => prod_nonneg fun u _ => hq0 u.val (x u)
  have hP1 : ∑ x : {u // u ∈ S} → A, P x = 1 :=
    (Fintype.prod_sum _).symm.trans (prod_eq_one fun u _ => hq1 u.val)
  let ext : ({u // u ∈ S} → A) → U → A := fun x u =>
    if hu : u ∈ S then x ⟨u, hu⟩ else Classical.arbitrary A
  let det : ({u // u ∈ S} → A) → U → A → ℝ := fun x u a => if a = ext x u then z u else 0
  have hexp : ∀ v b, ∑ x, P x * G.op (det x) v b = G.op h v b := fun v b => by
    rw [show ∑ x, P x * G.op (det x) v b = G.op (fun u a => ∑ x, P x * det x u a) v b by
      rw [G.op_sum]
      exact sum_congr rfl fun x _ => (G.op_smul (P x) (det x) v b).symm, op_eq, op_eq]
    refine congrArg (· / _) <| sum_congr rfl fun e _ => sum_congr rfl fun a _ => ?_
    let u₀ : {u // u ∈ S} := ⟨G.src e, mem_image_of_mem G.src (mem_univ e)⟩
    have hm : ∑ x, P x * det x u₀.val a = h u₀.val a := by
      simp only [det, ext, dite_eq_left u₀.property]
      rw [prod_prob_marginal (fun u : {u // u ∈ S} => hq1 u.val) u₀
        (fun a' => if a = a' then z u₀.val else 0)]
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      by_cases hz : z u₀.val = 0
      · simp [hz, (sum_eq_zero_iff_of_nonneg fun a' _ => hh u₀.val a').mp hz a (mem_univ a)]
      · simp [q, hz, div_mul_cancel₀ _ hz]
    rw [hm]
  have havg : G.collisionNormSq h ≤ ∑ x, P x * G.collisionNormSq (det x) := by
    simp only [collisionNormSq_eq, ← mul_div_assoc, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [show ∑ x, P x * ∑ v ∈ univ.image G.dst, (G.degR v : ℝ) * ∑ b : B, G.op (det x) v b ^ 2 =
        ∑ v ∈ univ.image G.dst, (G.degR v : ℝ) * ∑ b : B, ∑ x, P x * G.op (det x) v b ^ 2 by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm.trans <|
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
      hexp v b ▸ sq_sum_weighted_le univ (fun x _ => hP0 x) hP1) (Nat.cast_nonneg _)
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' univ_nonempty (fun x => G.collisionNormSq (det x))
  exact ⟨ext x₀, havg.trans <| (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (hx₀ ▸ le_sup' (fun x => G.collisionNormSq (det x)) (mem_univ x)) (hP0 x)).trans_eq
    (by rw [← sum_mul, hP1, one_mul])⟩

/-- Cheeger threshold rounding over any finite probability space `Ω`. -/
theorem cheeger_threshold_round [Fintype E] [Fintype A] [DecidableEq A] [Fintype B]
    (G : PartialProjGame U V E A B) (Ω : FinProbSpace) (x : Fin Ω.size → U → A)
    {z : Fin Ω.size → U → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hcol : ρ * ((∑ e : E, ∑ ω, Ω.weight ω * z ω (G.src e) ^ 2) / Fintype.card E) ≤
      ∑ ω, Ω.weight ω * G.collisionNormSq (fun u a => if a = x ω u then z ω u else 0)) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (x' : Fin N → U → A) (act : Fin N → U → Bool),
      (∀ i, 0 < w i) ∧
      (∀ e : E, ∑ i, w i * (if act i (G.src e) then 1 else 0) =
        ∑ ω, Ω.weight ω * z ω (G.src e) ^ 2) ∧
      cheegerPsi ρ * ((∑ e : E, ∑ ω, Ω.weight ω * z ω (G.src e) ^ 2) / Fintype.card E) ≤
        ∑ i, w i * G.collisionNormSq (fun u a => if act i u ∧ a = x' i u then 1 else 0) := by
  let _ : ∀ ω, DecidablePred fun p : E × E =>
    G.Collides p.fst (x ω (G.src p.fst)) p.snd (x ω (G.src p.snd)) := fun _ => Classical.decPred _
  obtain ⟨m, Δ, t, hΔpos, ht1, ht2⟩ :=
    Cslib.Probability.CorrelatedSampling.exists_threshold_decomp (univ : Finset (Fin Ω.size × E))
      (s := fun p : Fin Ω.size × E => z p.fst (G.src p.snd) ^ 2) fun _ _ => sq_nonneg _
  let act : Fin Ω.size × Fin m → U → Bool := fun p u => decide (t p.snd ≤ z p.fst u ^ 2)
  refine ⟨Ω.size * m,
    fun i => Ω.weight (finProdFinEquiv.symm i).fst * Δ (finProdFinEquiv.symm i).snd,
    fun i => x (finProdFinEquiv.symm i).fst, fun i => act (finProdFinEquiv.symm i),
    fun i => mul_pos (Ω.weight_pos _) (hΔpos _), fun e => ?_, ?_⟩
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    rw [← ht1 (ω, e) (mem_univ _), mul_sum]
    exact sum_congr rfl fun _ _ => by
      simp only [Equiv.symm_apply_apply, act, decide_eq_true_eq]
      ring
  · let W : Fin Ω.size × (E × E) → ℝ := fun q => Ω.weight q.fst * G.symWeight q.snd.fst q.snd.snd
    let P : Fin Ω.size × (E × E) → Prop := fun q =>
      G.Collides q.snd.fst (x q.fst (G.src q.snd.fst)) q.snd.snd (x q.fst (G.src q.snd.snd))
    have hM : ∑ q, W q * ((z q.fst (G.src q.snd.fst) ^ 2 + z q.fst (G.src q.snd.snd) ^ 2) / 2) =
        (∑ e : E, ∑ ω, Ω.weight ω * z ω (G.src e) ^ 2) / Fintype.card E := by
      rw [Fintype.sum_prod_type]
      simp_rw [W, mul_assoc, ← mul_sum]
      rw [sum_congr rfl fun ω _ => congrArg (Ω.weight ω * ·) (G.symWeight_sum_avg (z ω · ^ 2))]
      simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]
    have hG : ∑ ω, Ω.weight ω * G.collisionNormSq (fun u a => if a = x ω u then z ω u else 0) ≤
        ∑ q, W q * (if P q then Real.sqrt (z q.fst (G.src q.snd.fst) ^ 2 *
          z q.fst (G.src q.snd.snd) ^ 2) else 0) := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun ω _ => ?_
      rw [G.collisionNormSq_det_eq_sym (x ω) (z ω), mul_sum]
      refine sum_le_sum fun _ _ => ?_
      dsimp only [W, P]
      split_ifs
      · rw [← mul_pow, Real.sqrt_sq_eq_abs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_abs_self _)
          (mul_nonneg (Ω.weight_nonneg _) (G.symWeight_nonneg _ _))
      · simp
    have hcheeg := sum_ite_min_ge_cheegerPsi P (fun q => mul_nonneg (Ω.weight_nonneg _)
      (G.symWeight_nonneg _ _)) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hρ0
      (by rw [hM]; exact hcol.trans hG)
    refine (hM ▸ hcheeg).trans_eq ?_
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Equiv.symm_apply_apply, G.collisionNormSq_zeroOne_eq_sym, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [W, P]
    by_cases hc : G.Collides p.fst (x ω (G.src p.fst)) p.snd (x ω (G.src p.snd))
    · simp only [hc, ↓reduceIte]
      rw [← ht2 (ω, p.fst) (mem_univ _) (ω, p.snd) (mem_univ _), mul_sum]
      exact sum_congr rfl fun _ _ => by
        simp only [act, decide_eq_true_eq]
        ring
    · simp [hc]

/-- Any normalized vector assignment `(Ω, f)` yields a finite positive-weighted `0/1`
partial-assignment family with active vertex masses `≤ 1` and weighted collision norm squared
`≥ cheegerPsi (G.vecCollisionSq Ω f)`. -/
theorem exists_zeroOne_ge_cheegerPsi [Fintype E] [Fintype A] [DecidableEq A] [Fintype B]
    (G : PartialProjGame U V E A B) {Ω : FinProbSpace}
    {f : Fin Ω.size → U → A → ℝ} (hf : IsVecAssign Ω f) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (x : Fin N → U → A) (act : Fin N → U → Bool),
      (∀ i, 0 < w i) ∧
      (∀ e : E, ∑ i, w i * (if act i (G.src e) then 1 else 0) ≤ 1) ∧
      cheegerPsi (G.vecCollisionSq Ω f) ≤
        ∑ i, w i * G.collisionNormSq (fun u a => if act i u ∧ a = x i u then 1 else 0) := by
  rcases isEmpty_or_nonempty A with _ | _
  · classical
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp, ?_⟩
    simp [vecCollisionSq_eq, collisionNormSq_eq, op_eq]
  let z : Fin Ω.size → U → ℝ := fun ω u => ∑ a : A, f ω u a
  have hz : ∀ ω u, 0 ≤ z ω u := fun ω u => sum_nonneg fun a _ => hf.left ω u a
  choose x hx using fun ω => G.exists_det_ge_collisionNormSq (hf.left ω)
  let M : ℝ := (∑ e : E, ∑ ω, Ω.weight ω * z ω (G.src e) ^ 2) / Fintype.card E
  let C : ℝ := ∑ ω, Ω.weight ω * G.collisionNormSq (fun u a => if a = x ω u then z ω u else 0)
  have hM0 : 0 ≤ M := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (Ω.weight_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
  have hM1 : M ≤ 1 :=
    (div_le_div_of_nonneg_right
      (sum_le_sum fun e _ => by simpa only [vecVertexNormSq_eq] using hf.right (G.src e))
      (Nat.cast_nonneg _)).trans (by simp [div_self_le_one])
  have hrC : G.vecCollisionSq Ω f ≤ C :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hx ω) (Ω.weight_nonneg ω)
  have hCM : C ≤ M := by
    have h1 : C ≤ ∑ ω, Ω.weight ω * ((∑ e : E, z ω (G.src e) ^ 2) / Fintype.card E) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((G.collisionNormSq_le_edgeAvg fun u a => by
        split_ifs <;> [exact hz ω u; exact le_rfl]).trans_eq (by
          congr 1
          exact sum_congr rfl fun _ _ => by simp)) (Ω.weight_nonneg ω)
    refine h1.trans_eq ?_
    simp only [M, ← mul_div_assoc, ← sum_div]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
  have hr0 : 0 ≤ G.vecCollisionSq Ω f :=
    sum_nonneg fun ω _ => mul_nonneg (Ω.weight_nonneg ω) (G.collisionNormSq_nonneg _)
  rcases eq_or_lt_of_le hM0 with hMz | hMpos
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp, ?_⟩
    rw [le_antisymm (hrC.trans (hCM.trans_eq hMz.symm)) hr0, cheegerPsi_zero]
    simp
  · obtain ⟨N, w, x', act, hw, hvtx, hch⟩ := G.cheeger_threshold_round Ω x
      (div_nonneg hr0 hMpos.le) (by rwa [div_mul_cancel₀ _ hMpos.ne'])
    refine ⟨N, w, x', act, hw, fun e => (hvtx e).trans_le
      (by simpa only [vecVertexNormSq_eq] using hf.right (G.src e)), ?_⟩
    exact (show cheegerPsi (G.vecCollisionSq Ω f) ≤ M * cheegerPsi (G.vecCollisionSq Ω f / M) by
      simpa [mul_div_cancel₀ _ hMpos.ne'] using
        cheegerPsi_mul_le hMpos.le hM1 (div_nonneg hr0 hMpos.le)
          ((div_le_one hMpos).mpr (hrC.trans hCM))).trans (by rwa [mul_comm M])

end CheegerRounding

end

end PartialProjGame

end Cslib.PCP.ParallelRepetition.DinurSteurer
