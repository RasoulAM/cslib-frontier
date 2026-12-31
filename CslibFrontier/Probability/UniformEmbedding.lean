/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.Mixing
public import Mathlib.Data.Fintype.CardEmbedding
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.DescFactorial
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform random embeddings, collision distance, and random-permutation kernels

General finite-domain probability bounds for uniform random injections `T ↪ α`, uniform product
functions, and coordinatewise random-permutation Markov kernels:

1. **Stationarity and `t`-round contraction of random-permutation tuple kernels**: Applying a
   random permutation `π ← ρ` coordinatewise via `(Equiv.refl T).embeddingCongr π` defines a Markov
   kernel `permTupleKernel ρ` on `T ↪ α` whose stationary law is `PMF.uniformOfFintype (T ↪ α)`
   (`isStationary_permTupleKernel`). Composing `t ≥ 1` independent random permutations within `δ`
   of uniform on `T ↪ α` contracts statistical distance to at most `(1 / 2) * (2 * δ) ^ t`
   (`dist_permTupleKernel_composePermDist_le`, [ArbitmanNaorSegev2010], Section 5.3, Theorem 5.6).
2. **Negative correlation and collision distance of uniform embeddings**: Under
   `e ← PMF.uniformOfFintype (T ↪ α)`, hitting a shared target set `Q : Finset α` on every
   coordinate has probability at most `(#Q / |α|) ^ |T|`
   (`prob_uniformOfFintype_embedding_forall_mem_le`,
   [BenderFarachColtonKuszmaulKuszmaulLiu2022], Section 5.3), hitting per-coordinate target sets
   `Q i` when `2 * |T| ^ 2 ≤ |α|` has probability at most `2 * ∏ i, (#(Q i) / |α|)`
   (`prob_uniformOfFintype_embedding_forall_mem_perKey_le`), and forgetting injectivity into
   `T → α` is within `|T| * (|T| - 1) / (2 * |α|)` of `PMF.uniformOfFintype (T → α)`
   (`dist_uniform_embedding_to_fun`).

## Main definitions

* `Cslib.Probability.permTupleKernel`: Markov kernel on `T ↪ α` induced by `ρ : PMF (Equiv.Perm α)`.
* `Cslib.Probability.composePermDist`: left-to-right composition of `t` independent random
  permutations.

## Main results

* `Cslib.Probability.uniformPerm_map_embedding_eq_uniform`: a uniform permutation sends a
  fixed injection to a uniform injection.
* `Cslib.Probability.isStationary_permTupleKernel`,
  `Cslib.Probability.dist_permTupleKernel_composePermDist_le`: stationarity of uniform embeddings
  and `(1 / 2) * (2 * δ) ^ t` contraction.
* `Cslib.Probability.prob_uniformOfFintype_embedding_forall_mem_le`,
  `Cslib.Probability.prob_uniformOfFintype_embedding_forall_mem_perKey_le`,
  `Cslib.Probability.prob_not_injective_uniform_le`,
  `Cslib.Probability.dist_uniform_embedding_to_fun`,
  `Cslib.Probability.prob_uniformOfFintype_pi_prod_forall_mem`,
  `Cslib.Probability.uniform_embedding_sameBin_le`,
  `Cslib.Probability.uniform_embedding_two_sameBin_prob`,
  `Cslib.Probability.uniform_embedding_two_sameBin_bounds`: without-replacement tail bounds,
  collision probability, embedding-vs-function statistical distance, uniform product-set
  probability, and dyadic-bin collision probabilities.

## References

* [Y. Arbitman, M. Naor and G. Segev, *Backyard Cuckoo Hashing: Constant Worst-Case Operations
  with a Succinct Representation*][ArbitmanNaorSegev2010]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul and M. Liu, *On the Optimal
  Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022]
-/

public section

namespace Cslib.Probability

open Cslib.Probability.PMF Finset Fintype
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ## Section 1: Random-permutation kernels on `T ↪ α` and `t`-round contraction -/

/-- Markov kernel on `T ↪ α` induced by applying `π ← ρ` coordinatewise via
`(Equiv.refl T).embeddingCongr π`. -/
noncomputable def permTupleKernel {T α : Type*} (ρ : PMF (Equiv.Perm α)) (x : T ↪ α) :
    PMF (T ↪ α) :=
  ρ.map fun π => (Equiv.refl T).embeddingCongr π x

theorem permTupleKernel_eq {T α : Type*} (ρ : PMF (Equiv.Perm α)) (x : T ↪ α) :
    permTupleKernel ρ x = ρ.map fun π => (Equiv.refl T).embeddingCongr π x := by rfl

/-- The uniform distribution on `T ↪ α` is stationary under `permTupleKernel ρ` for every
`ρ : PMF (Equiv.Perm α)`. -/
theorem isStationary_permTupleKernel {T α : Type*} [Fintype T] [Fintype α]
    [Nonempty (T ↪ α)] (ρ : PMF (Equiv.Perm α)) :
    (MarkovChain.mk (permTupleKernel (T := T) ρ)).IsStationary
      (PMF.uniformOfFintype (T ↪ α)) := by
  change (PMF.uniformOfFintype (T ↪ α)).bind
    (fun x => ρ.map fun π => (Equiv.refl T).embeddingCongr π x) = _
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  refine (congrArg ρ.bind (funext fun π => ?_)).trans (PMF.bind_const ρ _)
  exact (PMF.bind_pure_comp (⇑((Equiv.refl T).embeddingCongr π)) _).trans
    (PMF.uniformOfFintype_map_equiv _)

/-- Applying a uniform permutation to a fixed injection gives a uniform injection.
All rows of this kernel coincide by transitivity, so stationarity identifies their law. -/
theorem uniformPerm_map_embedding_eq_uniform {T α : Type*} [Fintype T] [Fintype α]
    [DecidableEq α] (x : T ↪ α) :
    let _ : Nonempty (T ↪ α) := ⟨x⟩
    (PMF.uniformOfFintype (Equiv.Perm α)).map (fun π => x.trans π.toEmbedding) =
      PMF.uniformOfFintype (T ↪ α) := by
  intro inst
  let ρ := PMF.uniformOfFintype (Equiv.Perm α)
  have heq (y : T ↪ α) : permTupleKernel ρ y = permTupleKernel ρ x := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair x y x.injective y.injective
    simp only [permTupleKernel_eq, ρ]
    relabel_uniform (Equiv.mulRight σ) with π
    ext i
    simp [hσ]
  have hs := isStationary_permTupleKernel (T := T) ρ
  change (PMF.uniformOfFintype (T ↪ α)).bind (permTupleKernel ρ) = _ at hs
  rw [show permTupleKernel (T := T) ρ = fun _ => permTupleKernel ρ x from funext heq,
    PMF.bind_const] at hs
  exact hs

/-- Left-to-right composition `π₀.trans (π₁.trans ⋯)` of `t` independent random permutations. -/
noncomputable def composePermDist {α : Type*} :
    (t : ℕ) → (Fin t → PMF (Equiv.Perm α)) → PMF (Equiv.Perm α)
  | 0, _ => PMF.pure (Equiv.refl α)
  | t + 1, ρs =>
    (composePermDist t (fun i => ρs i.castSucc)).bind fun π₁ =>
      (ρs (Fin.last t)).map fun π₂ => π₁.trans π₂

@[simp] theorem composePermDist_zero {α : Type*} (ρs : Fin 0 → PMF (Equiv.Perm α)) :
    composePermDist 0 ρs = PMF.pure (Equiv.refl α) := by rfl

@[simp] theorem composePermDist_succ {α : Type*} (t : ℕ)
    (ρs : Fin (t + 1) → PMF (Equiv.Perm α)) :
    composePermDist (t + 1) ρs =
      (composePermDist t (fun i => ρs i.castSucc)).bind fun π₁ =>
        (ρs (Fin.last t)).map fun π₂ => π₁.trans π₂ := by rw [composePermDist]

theorem permTupleKernel_composePermDist_succ {T α : Type*} (t : ℕ)
    (ρs : Fin (t + 1) → PMF (Equiv.Perm α)) (x : T ↪ α) :
    permTupleKernel (composePermDist (t + 1) ρs) x =
      (permTupleKernel (composePermDist t (fun i => ρs i.castSucc)) x).bind
        (permTupleKernel (ρs (Fin.last t))) := by
  unfold permTupleKernel
  simp only [composePermDist, PMF.map_bind, PMF.bind_map]
  refine congrArg ((composePermDist t (fun i => ρs i.castSucc)).bind ·) (funext fun π₁ => ?_)
  simp only [PMF.map_comp, Function.comp_def]
  exact congrArg (ρs (Fin.last t)).map (funext fun π₂ => by ext i; simp)

private theorem permTupleKernel_composePermDist_eq_prod_ofFn {T α : Type*} :
    ∀ (t : ℕ) (ρs : Fin t → PMF (Equiv.Perm α)),
      MarkovChain.mk (permTupleKernel (T := T) (composePermDist t ρs)) =
        (List.ofFn fun i => MarkovChain.mk (permTupleKernel (T := T) (ρs i))).prod
  | 0, ρs => by
    ext1 x
    simp only [permTupleKernel_eq, composePermDist_zero, PMF.pure_map, List.ofFn_zero,
      List.prod_nil, MarkovChain.one_apply, Equiv.embeddingCongr_refl, Equiv.refl_apply]
  | t + 1, ρs => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      ← permTupleKernel_composePermDist_eq_prod_ofFn t (fun i => ρs i.castSucc)]
    exact MarkovChain.ext (permTupleKernel_composePermDist_succ t ρs)

/-- **`t`-round stationary statistical-distance contraction** ([ArbitmanNaorSegev2010],
`arXiv:0912.5424v3`, Section 5.3, Theorem 5.6, PDF p. 25 / printed p. 24): composing `t ≥ 1`
independent random permutations, each within statistical distance `δ` of uniform on `T ↪ α`,
yields a random permutation within `(1 / 2) * (2 * δ) ^ t` of uniform on `T ↪ α`. -/
theorem dist_permTupleKernel_composePermDist_le {T α : Type*}
    [Fintype T] [Fintype α] [Nonempty (T ↪ α)]
    {t : ℕ} (ht : 1 ≤ t) (ρs : Fin t → PMF (Equiv.Perm α)) {δ : ℝ}
    (hδ : ∀ (i : Fin t) (x : T ↪ α),
      dist (permTupleKernel (ρs i) x) (PMF.uniformOfFintype (T ↪ α)) ≤ δ)
    (x : T ↪ α) :
    dist (permTupleKernel (composePermDist t ρs) x) (PMF.uniformOfFintype (T ↪ α)) ≤
      (1 / 2 : ℝ) * (2 * δ) ^ t := by
  exact (congrArg (fun M : MarkovChain (T ↪ α) => dist (M x) (PMF.uniformOfFintype (T ↪ α)))
    (permTupleKernel_composePermDist_eq_prod_ofFn t ρs)).trans_le <|
    MarkovChain.dist_prod_ofFn_le ht (fun i => MarkovChain.mk (permTupleKernel (ρs i)))
      (fun i => isStationary_permTupleKernel (ρs i)) hδ x

/-! ## Section 2: Without-replacement negative correlation, collisions, and product sets -/

/-- The range of a uniform injection of a finite type contains each fixed target with
probability equal to the domain size divided by the codomain size. -/
theorem prob_uniformOfFintype_embedding_mem_range {ι α : Type*} [Fintype ι] [Fintype α]
    [Nonempty (ι ↪ α)] (x : α) : ((PMF.uniformOfFintype (ι ↪ α)).toOuterMeasure
      {e | x ∈ Set.range e}).toReal = Fintype.card ι / (Fintype.card α : ℝ) := by
  classical
  let r (e : ι ↪ α) (y : α) := y ∈ Set.range e
  have above (e : ι ↪ α) : univ.bipartiteAbove r e = univ.map e := by
    ext y; simp [r, Set.mem_range]
  have below (y : α) : (univ.bipartiteBelow r y).card = (univ.bipartiteBelow r x).card := by
    refine card_equiv ((Equiv.refl ι).embeddingCongr (Equiv.swap y x)) fun e => ?_
    simp only [mem_bipartiteBelow, mem_univ, true_and, r, Set.mem_range]
    change (∃ i, e i = y) ↔ ∃ i, (Equiv.swap y x) (e i) = x
    simp only [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
  have count := card_mul_eq_card_mul r (s := univ) (t := univ) (m := Fintype.card ι)
    (fun e _ => by rw [above, card_map, card_univ]) (fun y _ => below y)
  let _ : Nonempty α := ⟨x⟩
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal,
    div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  change ((univ.bipartiteBelow r x).card : ℝ) * _ = _
  exact_mod_cast (show (univ.bipartiteBelow r x).card * Fintype.card α =
    Fintype.card ι * Fintype.card (ι ↪ α) by simpa only [card_univ, mul_comm] using count.symm)

/-- **Without-replacement multiplicative upper bound**
([BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Section 5.3, PDF p. 36 /
printed p. 35): for a uniform random injection `e ← PMF.uniformOfFintype (T ↪ α)`
(`Fintype.card T ≤ Fintype.card α`, `Nonempty α`) and any target set `Q : Finset α`, the
probability that `e i ∈ Q` for all `i : T` is at most `(#Q / |α|) ^ |T|`. -/
theorem prob_uniformOfFintype_embedding_forall_mem_le {T α : Type*}
    [Fintype T] [Fintype α] [Nonempty α]
    (hT : Fintype.card T ≤ Fintype.card α) (Q : Finset α) :
    haveI : Nonempty (T ↪ α) := Function.Embedding.nonempty_of_card_le hT
    ((PMF.uniformOfFintype (T ↪ α)).toOuterMeasure {e : T ↪ α | ∀ i : T, e i ∈ Q}).toReal ≤
      ((#Q : ℝ) / (Fintype.card α : ℝ)) ^ Fintype.card T := by
  classical
  have : Nonempty (T ↪ α) := Function.Embedding.nonempty_of_card_le hT
  let E : Set (T ↪ α) := {e : T ↪ α | ∀ i : T, e i ∈ Q}
  let toSub : {e : T ↪ α // e ∈ E} ↪ (T ↪ Q) :=
    { toFun := fun ⟨e, he⟩ =>
        ⟨fun i => ⟨e i, he i⟩, fun i j h => e.injective (congrArg Subtype.val h)⟩
      inj' := fun ⟨_, _⟩ ⟨_, _⟩ h =>
        Subtype.ext (DFunLike.ext _ _ fun i => congrArg Subtype.val (DFunLike.congr_fun h i)) }
  have hcard_good : #(univ.filter (· ∈ E)) ≤ (#Q).descFactorial (Fintype.card T) := by
    calc #(univ.filter (· ∈ E))
        = Fintype.card {e : T ↪ α // e ∈ E} := (Fintype.card_subtype _).symm
      _ ≤ Fintype.card (T ↪ Q) := Fintype.card_le_of_injective toSub toSub.injective
      _ = (#Q).descFactorial (Fintype.card T) := by rw [Fintype.card_embedding_eq, Fintype.card_coe]
  change ((PMF.uniformOfFintype (T ↪ α)).toOuterMeasure E).toReal ≤ _
  rw [toOuterMeasure_uniformOfFintype_toReal, Fintype.card_embedding_eq, div_pow,
    div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.descFactorial_pos.2 hT)) (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ hcard_good).trans
    (Nat.descFactorial_mul_pow_le (card_le_univ Q) (Fintype.card T))

/-- **Per-coordinate without-replacement upper bound**: for any per-coordinate target sets
`Q : T → Finset α` and `2 * |T| ^ 2 ≤ |α|`, a uniform injection `e ← PMF.uniformOfFintype (T ↪ α)`
lands in `∏ᵢ Q i` with probability at most `2 * ∏ᵢ (#(Q i) / |α|)`. -/
theorem prob_uniformOfFintype_embedding_forall_mem_perKey_le {T α : Type*}
    [Fintype T] [Fintype α] [Nonempty α]
    (hcard2 : 2 * (Fintype.card T) ^ 2 ≤ Fintype.card α) (Q : T → Finset α) :
    haveI : Nonempty (T ↪ α) := Function.Embedding.nonempty_of_card_le (by nlinarith)
    ((PMF.uniformOfFintype (T ↪ α)).toOuterMeasure {e : T ↪ α | ∀ i : T, e i ∈ Q i}).toReal ≤
      2 * ∏ i : T, ((#(Q i) : ℝ) / (Fintype.card α : ℝ)) := by
  classical
  have hT : Fintype.card T ≤ Fintype.card α := by nlinarith
  have : Nonempty (T ↪ α) := Function.Embedding.nonempty_of_card_le hT
  let E : Set (T ↪ α) := {e : T ↪ α | ∀ i : T, e i ∈ Q i}
  let toPi : {e : T ↪ α // e ∈ E} ↪ ((i : T) → Q i) :=
    { toFun := fun ⟨e, he⟩ i => ⟨e i, he i⟩
      inj' := fun ⟨_, _⟩ ⟨_, _⟩ h =>
        Subtype.ext (DFunLike.ext _ _ fun i => congrArg Subtype.val (congrFun h i)) }
  have hcard_good : #(univ.filter (· ∈ E)) ≤ ∏ i : T, #(Q i) := by
    calc #(univ.filter (· ∈ E))
        = Fintype.card {e : T ↪ α // e ∈ E} := (Fintype.card_subtype _).symm
      _ ≤ Fintype.card ((i : T) → Q i) := Fintype.card_le_of_injective toPi toPi.injective
      _ = ∏ i : T, #(Q i) := by simp [Fintype.card_pi]
  change ((PMF.uniformOfFintype (T ↪ α)).toOuterMeasure E).toReal ≤ _
  rw [toOuterMeasure_uniformOfFintype_toReal, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, ← mul_div_assoc, Fintype.card_embedding_eq,
    div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.descFactorial_pos.2 hT)) (by positivity)]
  exact_mod_cast (Nat.mul_le_mul hcard_good (Nat.pow_le_two_mul_descFactorial hcard2)).trans_eq
    (by ring)

private theorem ratio_not_injective_fun_le (T α : Type*) [Fintype T] [DecidableEq T]
    [Fintype α] [Nonempty α]
    [DecidablePred fun f : T → α => ¬ Function.Injective f] :
    (#(univ.filter fun f : T → α => ¬ Function.Injective f) : ℝ) /
        (Fintype.card (T → α) : ℝ) ≤
      ((Fintype.card T * (Fintype.card T - 1) : ℕ) : ℝ) / (2 * (Fintype.card α : ℝ)) := by
  classical
  let j : (T ↪ α) → (T → α) := fun e i => e i
  have hj : Function.Injective j := fun _ _ h => DFunLike.ext' h
  have hpart : #(univ.filter fun f : T → α => ¬ Function.Injective f) +
      Fintype.card (T ↪ α) = Fintype.card (T → α) := by
    have heq : (univ.filter fun f : T → α => ¬ Function.Injective f) = univ \ univ.image j := by
      ext f
      rw [mem_filter, mem_sdiff, mem_image]
      refine ⟨fun ⟨_, h⟩ => ⟨mem_univ f, fun ⟨e, _, he⟩ => h (he ▸ e.injective)⟩,
        fun ⟨_, h⟩ => ⟨mem_univ f, fun hfinj => h ⟨⟨f, hfinj⟩, mem_univ _, rfl⟩⟩⟩
    rw [heq, ← (card_image_of_injective univ hj).trans card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  rw [Fintype.card_embedding_eq, Fintype.card_fun] at hpart
  rw [Fintype.card_fun]
  set A := Fintype.card α
  set r := Fintype.card T
  set bad := #(univ.filter fun f : T → α => ¬ Function.Injective f)
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · rw [hr0, pow_zero, Nat.descFactorial_zero] at hpart
    have hbad : bad = 0 := by omega
    simp [hbad, hr0]
  · rw [Nat.cast_pow, div_le_div_iff₀ (pow_pos hA_pos r) (by positivity)]
    have htop := Nat.two_mul_pow_le_two_mul_descFactorial_add A r
    have hnat : bad * (2 * A) ≤ r * (r - 1) * A ^ r := by
      calc bad * (2 * A) = (2 * bad) * A := by ring
        _ ≤ r * (r - 1) * A ^ (r - 1) * A := Nat.mul_le_mul_right A (by omega)
        _ = r * (r - 1) * A ^ r := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
    exact_mod_cast hnat

/-- Birthday collision bound for a uniform random function `f ← PMF.uniformOfFintype (T → α)`. -/
theorem prob_not_injective_uniform_le (T α : Type*) [Fintype T] [DecidableEq T]
    [Fintype α] [Nonempty α] :
    ((PMF.uniformOfFintype (T → α)).toOuterMeasure
      {f : T → α | ¬ Function.Injective f}).toReal ≤
      ((Fintype.card T * (Fintype.card T - 1) : ℕ) : ℝ) / (2 * (Fintype.card α : ℝ)) := by
  classical
  simpa only [toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq] using
    ratio_not_injective_fun_le T α

/-- Statistical distance between a uniform random injection `T ↪ α` (coerced to `T → α`) and a
uniform random function `T → α` is at most `|T| * (|T| - 1) / (2 * |α|)`. -/
theorem dist_uniform_embedding_to_fun {T α : Type*} [Fintype T] [DecidableEq T]
    [Fintype α] [Nonempty α] (hcard : Fintype.card T ≤ Fintype.card α) :
    haveI : Nonempty (T ↪ α) := Function.Embedding.nonempty_of_card_le hcard
    dist ((PMF.uniformOfFintype (T ↪ α)).map (fun e : T ↪ α => (e : T → α)))
      (PMF.uniformOfFintype (T → α)) ≤
      ((Fintype.card T * (Fintype.card T - 1) : ℕ) : ℝ) / (2 * (Fintype.card α : ℝ)) := by
  classical
  have : Nonempty (T ↪ α) := Function.Embedding.nonempty_of_card_le hcard
  let j : (T ↪ α) → (T → α) := fun e i => e i
  have hj : Function.Injective j := fun _ _ h => DFunLike.ext' h
  let InjSet : Finset (T → α) := univ.image j
  have hInj_ne : InjSet.Nonempty := univ_nonempty.image j
  have hmap_eq : (PMF.uniformOfFintype (T ↪ α)).map j = PMF.uniformOfFinset InjSet hInj_ne :=
    map_uniformOfFinset_of_injOn univ univ_nonempty hj.injOn
  have hunif_eq : PMF.uniformOfFintype (T → α) =
      PMF.uniformOfFinset (univ : Finset (T → α)) univ_nonempty := rfl
  rw [hmap_eq, hunif_eq, dist_uniformOfFinset_of_card_le hInj_ne univ_nonempty (card_le_univ _),
    card_univ]
  have hsub : #(univ \ InjSet) ≤ #(univ.filter fun f : T → α => ¬ Function.Injective f) :=
    card_le_card fun f hf => mem_filter.2
      ⟨mem_univ f, fun hfinj => (mem_sdiff.1 hf).2 (mem_image.mpr ⟨⟨f, hfinj⟩, mem_univ _, rfl⟩)⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) (Nat.cast_nonneg _)).trans
    (ratio_not_injective_fun_le T α)

/-- Exact product-event probability under `PMF.uniformOfFintype (T → α × β)`. -/
theorem prob_uniformOfFintype_pi_prod_forall_mem {T α β : Type*}
    [Fintype T] [DecidableEq T] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (B : T → Finset α) (A : T → Finset β) :
    ((PMF.uniformOfFintype (T → α × β)).toOuterMeasure
      {f : T → α × β | ∀ i : T, (f i).1 ∈ B i ∧ (f i).2 ∈ A i}).toReal =
      ∏ i : T, (((#(B i) : ℝ) / (Fintype.card α : ℝ)) *
        ((#(A i) : ℝ) / (Fintype.card β : ℝ))) := by
  classical
  have hfilt : (univ.filter fun f : T → α × β => ∀ i, (f i).1 ∈ B i ∧ (f i).2 ∈ A i) =
      Fintype.piFinset fun i => B i ×ˢ A i :=
    Finset.ext fun _ => by simp [Fintype.mem_piFinset]
  simp only [toOuterMeasure_uniformOfFintype_toReal, Set.mem_ofPred_eq, hfilt,
    Fintype.card_piFinset, Fintype.card_pi, Finset.card_product, Fintype.card_prod,
    Nat.cast_prod, Nat.cast_mul, div_mul_div_comm, Finset.prod_div_distrib]

private def dyadicBinFinset {m e : ℕ} (he : e ≤ m) (q : Fin (2 ^ (m - e))) :
    Finset (Fin (2 ^ m)) :=
  (Finset.univ : Finset (Fin (2 ^ e))).map
    ⟨fun j => ⟨j.val + 2 ^ e * q.val, by
      have h1 : j.val + 2 ^ e * q.val < 2 ^ e * (q.val + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2 ^ e * q.val)]
        omega
      have h2 : 2 ^ e * (q.val + 1) ≤ 2 ^ e * 2 ^ (m - e) :=
        Nat.mul_le_mul_left _ q.isLt
      rw [← Nat.pow_add, Nat.add_sub_of_le he] at h2
      exact h1.trans_le h2⟩,
     fun j₁ j₂ h => Fin.ext (Nat.add_right_cancel (Fin.mk.inj h))⟩

private theorem card_dyadicBinFinset {m e : ℕ} (he : e ≤ m) (q : Fin (2 ^ (m - e))) :
    #(dyadicBinFinset he q) = 2 ^ e := by
  simp [dyadicBinFinset]

private theorem mem_dyadicBinFinset_iff {m e : ℕ} (he : e ≤ m) (q : Fin (2 ^ (m - e)))
    (r : Fin (2 ^ m)) :
    r ∈ dyadicBinFinset he q ↔ r.val / 2 ^ e = q.val := by
  unfold dyadicBinFinset
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff]
  constructor
  · rintro ⟨j, hj⟩
    change j.val + 2 ^ e * q.val = r.val at hj
    rw [← hj, Nat.add_mul_div_left _ _ (Nat.two_pow_pos e), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · intro hdiv
    refine ⟨⟨r.val % 2 ^ e, Nat.mod_lt _ (Nat.two_pow_pos e)⟩, ?_⟩
    change r.val % 2 ^ e + 2 ^ e * q.val = r.val
    rw [← hdiv, Nat.mod_add_div r.val (2 ^ e)]

private theorem div_two_pow_lt_sub {m e : ℕ} (he : e ≤ m) (r : Fin (2 ^ m)) :
    r.val / 2 ^ e < 2 ^ (m - e) := by
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add, Nat.add_sub_cancel' he]
  exact r.isLt

/-- For `1 ≤ t ≤ 2 ^ m` and `e ≤ m`, the probability that all `t` coordinates of a uniform random
injection `Fin t ↪ Fin (2 ^ m)` fall into the same `2 ^ e`-slot dyadic bin is at most
`((2 ^ e : ℝ) / (2 ^ m : ℝ)) ^ (t - 1)`. -/
theorem uniform_embedding_sameBin_le {t m e : ℕ} (ht : 1 ≤ t) (htm : t ≤ 2 ^ m) (he : e ≤ m) :
    have : Nonempty (Fin t ↪ Fin (2 ^ m)) :=
      Function.Embedding.nonempty_of_card_le (by simpa)
    ((PMF.uniformOfFintype (Fin t ↪ Fin (2 ^ m))).toOuterMeasure
      {emb : Fin t ↪ Fin (2 ^ m) |
        ∀ i : Fin t, (emb i).val / 2 ^ e = (emb ⟨0, ht⟩).val / 2 ^ e}).toReal ≤
      ((2 ^ e : ℝ) / (2 ^ m : ℝ)) ^ (t - 1) := by
  have : Nonempty (Fin t ↪ Fin (2 ^ m)) := Function.Embedding.nonempty_of_card_le (by simpa)
  classical
  let i0 : Fin t := ⟨0, ht⟩
  let EvQ (q : Fin (2 ^ (m - e))) : Set (Fin t ↪ Fin (2 ^ m)) :=
    {emb | ∀ i : Fin t, emb i ∈ dyadicBinFinset he q}
  let p := PMF.uniformOfFintype (Fin t ↪ Fin (2 ^ m))
  have hq_le (q : Fin (2 ^ (m - e))) :
      (p.toOuterMeasure (EvQ q)).toReal ≤ ((2 ^ e : ℝ) / (2 ^ m : ℝ)) ^ t := by
    have hp := prob_uniformOfFintype_embedding_forall_mem_le (T := Fin t) (α := Fin (2 ^ m))
      (by simpa) (dyadicBinFinset he q)
    simpa only [p, EvQ, card_dyadicBinFinset, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] using hp
  refine (PMF.toOuterMeasure_toReal_le_card_mul p Finset.univ EvQ ?_ fun q _ => hq_le q).trans_eq ?_
  · intro emb hemb
    exact ⟨⟨(emb i0).val / 2 ^ e, div_two_pow_lt_sub he (emb i0)⟩, Finset.mem_univ _,
      fun i => (mem_dyadicBinFinset_iff he _ (emb i)).mpr (hemb i)⟩
  rw [Finset.card_univ, Fintype.card_fin]
  push_cast
  have hBK : (2 ^ (m - e) : ℝ) * (2 ^ e : ℝ) = (2 ^ m : ℝ) := by
    norm_cast
    rw [← Nat.pow_add, Nat.sub_add_cancel he]
  rw [show t = (t - 1) + 1 by omega, pow_succ, mul_left_comm, mul_div_assoc',
    hBK, div_self (by positivity), mul_one, Nat.sub_add_cancel ht]

private def twoSameBinEquiv {m e : ℕ} (he : e ≤ m) :
    (Fin (2 ^ (m - e)) × (Fin 2 ↪ Fin (2 ^ e))) ≃
      {emb : Fin 2 ↪ Fin (2 ^ m) // (emb 0).val / 2 ^ e = (emb 1).val / 2 ^ e} where
  toFun p :=
    ⟨{ toFun := fun i => ⟨(p.2 i).val + 2 ^ e * p.1.val, by
        have hQB : 2 ^ (m - e) * 2 ^ e = 2 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel he]
        have h1 : (p.2 i).val + 2 ^ e * p.1.val < 2 ^ e * (p.1.val + 1) := by
          have := (p.2 i).isLt
          rw [Nat.mul_add, Nat.mul_one]
          omega
        exact h1.trans_le ((Nat.mul_le_mul_left _ p.1.isLt).trans_eq (Nat.mul_comm _ _ ▸ hQB))⟩
       inj' := fun i₁ i₂ h => p.2.injective (Fin.ext (Nat.add_right_cancel (Fin.mk.inj h))) },
     by
       change ((p.2 0).val + 2 ^ e * p.1.val) / 2 ^ e = ((p.2 1).val + 2 ^ e * p.1.val) / 2 ^ e
       rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos e),
         Nat.add_mul_div_left _ _ (Nat.two_pow_pos e),
         Nat.div_eq_of_lt (p.2 0).isLt, Nat.div_eq_of_lt (p.2 1).isLt]⟩
  invFun emb :=
    (⟨(emb.val 0).val / 2 ^ e, div_two_pow_lt_sub he (emb.val 0)⟩,
     { toFun := fun i => ⟨(emb.val i).val % 2 ^ e, Nat.mod_lt _ (Nat.two_pow_pos e)⟩
       inj' := fun i₁ i₂ h => emb.val.injective (Fin.ext (by
         have hdiv : (emb.val i₁).val / 2 ^ e = (emb.val i₂).val / 2 ^ e := by
           fin_cases i₁ <;> fin_cases i₂ <;>
             first | rfl | exact emb.property | exact emb.property.symm
         rw [← Nat.div_add_mod' (emb.val i₁).val (2 ^ e),
           ← Nat.div_add_mod' (emb.val i₂).val (2 ^ e), hdiv, Fin.mk.inj h])) })
  left_inv p := by
    rcases p with ⟨q, f⟩
    refine Prod.ext (Fin.ext ?_) (DFunLike.ext _ _ fun i => Fin.ext ?_)
    · change ((f 0).val + 2 ^ e * q.val) / 2 ^ e = q.val
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos e), Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
    · change ((f i).val + 2 ^ e * q.val) % 2 ^ e = (f i).val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f i).isLt]
  right_inv emb := Subtype.ext (DFunLike.ext _ _ fun i => Fin.ext (by
    change (emb.val i).val % 2 ^ e + 2 ^ e * ((emb.val 0).val / 2 ^ e) = (emb.val i).val
    have hdiv : (emb.val 0).val / 2 ^ e = (emb.val i).val / 2 ^ e := by
      fin_cases i
      · rfl
      · exact emb.property
    rw [hdiv, Nat.add_comm, Nat.div_add_mod]))

/-- Exact two-coordinate same-bin probability under `PMF.uniformOfFintype (Fin 2 ↪ Fin (2 ^ m))`
for `1 ≤ m` and `e ≤ m`: `((2 ^ e : ℝ) - 1) / ((2 ^ m : ℝ) - 1)`. -/
theorem uniform_embedding_two_sameBin_prob {m e : ℕ} (hm : 1 ≤ m) (he : e ≤ m) :
    have : Nonempty (Fin 2 ↪ Fin (2 ^ m)) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_fin]
      exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos hm))
    ((PMF.uniformOfFintype (Fin 2 ↪ Fin (2 ^ m))).toOuterMeasure
      {emb : Fin 2 ↪ Fin (2 ^ m) | (emb 0).val / 2 ^ e = (emb 1).val / 2 ^ e}).toReal =
      ((2 ^ e : ℝ) - 1) / ((2 ^ m : ℝ) - 1) := by
  classical
  intro _
  let K := 2 ^ m
  let B := 2 ^ e
  let Q := 2 ^ (m - e)
  have h2K : 2 ≤ K := (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos hm)
  have hQB : Q * B = K := by
    dsimp only [Q, B, K]
    rw [← Nat.pow_add, Nat.sub_add_cancel he]
  let E : Set (Fin 2 ↪ Fin K) := {emb | (emb 0).val / B = (emb 1).val / B}
  have hcard_ev : #(Finset.univ.filter (· ∈ E)) = Q * (B * (B - 1)) := by
    rw [← Fintype.card_subtype]
    dsimp only [E, Set.mem_ofPred_eq, K, B]
    rw [Fintype.card_congr (twoSameBinEquiv he).symm, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero,
      Nat.mul_comm (2 ^ e - 1) (2 ^ e)]
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, hcard_ev, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, mul_one, Nat.sub_zero, Nat.mul_comm (K - 1) K]
  have h1B : 1 ≤ B := Nat.one_le_two_pow
  have h1K : 1 ≤ K := by omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1B, Nat.cast_sub h1K, Nat.cast_one]
  have hQB_r : (Q : ℝ) * (B : ℝ) = (K : ℝ) := by exact_mod_cast hQB
  have hK_ne : (K : ℝ) ≠ 0 := by positivity
  calc ((Q : ℝ) * ((B : ℝ) * ((B : ℝ) - 1))) / ((K : ℝ) * ((K : ℝ) - 1))
      = ((K : ℝ) * ((B : ℝ) - 1)) / ((K : ℝ) * ((K : ℝ) - 1)) := by rw [← mul_assoc, hQB_r]
    _ = ((B : ℝ) - 1) / ((K : ℝ) - 1) := mul_div_mul_left _ _ hK_ne
    _ = ((2 ^ e : ℝ) - 1) / ((2 ^ m : ℝ) - 1) := by
        dsimp only [B, K]
        push_cast
        rfl

/-- Upper and lower bounds on the two-coordinate same-bin probability under
`PMF.uniformOfFintype (Fin 2 ↪ Fin (2 ^ m))` for `1 ≤ m` and `e ≤ m`. -/
theorem uniform_embedding_two_sameBin_bounds {m e : ℕ} (hm : 1 ≤ m) (he : e ≤ m) :
    have : Nonempty (Fin 2 ↪ Fin (2 ^ m)) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_fin]
      exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos hm))
    (2 ^ e : ℝ) / (2 ^ m : ℝ) - 1 / (2 ^ m : ℝ) ≤
      ((PMF.uniformOfFintype (Fin 2 ↪ Fin (2 ^ m))).toOuterMeasure
        {emb : Fin 2 ↪ Fin (2 ^ m) | (emb 0).val / 2 ^ e = (emb 1).val / 2 ^ e}).toReal ∧
    ((PMF.uniformOfFintype (Fin 2 ↪ Fin (2 ^ m))).toOuterMeasure
      {emb : Fin 2 ↪ Fin (2 ^ m) | (emb 0).val / 2 ^ e = (emb 1).val / 2 ^ e}).toReal ≤
      (2 ^ e : ℝ) / (2 ^ m : ℝ) := by
  intro _
  rw [uniform_embedding_two_sameBin_prob hm he]
  have hBm : 2 ^ e ≤ 2 ^ m := Nat.pow_le_pow_right two_pos he
  have hB1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hK2 : 2 ≤ 2 ^ m := (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos hm)
  have hK1_pos : 0 < (2 : ℝ) ^ m - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < 2 ^ m))
  have hK_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_sub_div_same, div_le_div_iff₀ hK_pos hK1_pos]
    cast_linarith
  · rw [div_le_div_iff₀ hK1_pos hK_pos]
    cast_linarith

end Cslib.Probability
