/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.DSDimension
public import CslibFrontier.Probability.IID
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Probability.IID.Fintype
import CslibFrontier.Probability.PMF.ToMeasure

/-!
# List-DS Dimension, Vandermonde Duality, and Multiclass Compression Definitions

Core definitions and foundational bridges for `L`-list Daniely–Shalev-Shwartz (DS) dimension
([DanielyShalevShwartz2014]; [BrukhimCarmonDinurMoranYehudayoff2022]; Charikar and Pabst 2023),
one-inclusion hypergraph excess, discrete expected `L`-list error, generalized Hamming balls,
unordered and unlabeled list sample compression schemes, and the 5-concept `DS = 1` tree-embedding
obstruction.

## Main definitions

- `IsListPseudoCube L P`: `(L + 1)`-pseudo-cubes (coinciding with `IsPseudoCube` at `L = 1`).
- `ListDSShatters L C W`, `HasListDSDimLe L d C`: `L`-list DS shattering and dimension bound.
- `activeLabels`, `coordLabels`, `dropCoord`: label alphabets and coordinate projections.
- `listOneInclusionExcess L C`: total `L`-list one-inclusion hypergraph excess.
- `discreteExpectedListError p A c`: expected `L`-list error under an arbitrary discrete
  distribution `p : PMF α`.
- `listHammingBall m q d L`: generalized Hamming ball `B_{d, L}(m, q)`.
- `UnorderedListCompressionScheme`, `UnlabeledListCompressionScheme`: list compression schemes.
- `dsOneObstruction`, `IsSubtreeSet`: 5-concept `DS = 1` obstruction and induced subtree sets.

## Main results

- `isListPseudoCube_one_iff_isPseudoCube`, `listDSShatters_one_iff_dsShatters`,
  `hasListDSDimLe_one_iff_dsDim_le`, `discreteExpectedListError_singleton_eq_lintegral_error`:
  exact bridges between `L = 1` list-DS notions and canonical `IsPseudoCube`, `DSShatters`,
  `dsDim`, and measure-theoretic `error`.
- `discreteExpectedListError_eq_toReal_tsum`, `discreteExpectedListError_eq_sum_of_support_subset`:
  `ENNReal`-sum and finite-support reduction lemmas for `discreteExpectedListError`.
- `listDSShatters_map_of_embedding`: transfer of `L`-DS shattering along coordinate embeddings.
- `IsListPseudoCube.image_dropCoord`, `IsListPseudoCube.pow_card_le_card`: coordinate projection
  and `(L + 1) ^ |ι|` lower bound on `(L + 1)`-pseudo-cube cardinality.
- `sum_filter_card_le_eq_sum_range`, `sum_range_choose_lt_two_pow`: shared combinatorial helpers.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
-/

public section

open Finset BigOperators
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

/-! ### Core definitions -/

/-- A finite family `P` of labelings `ι → β` is an `(L + 1)`-pseudo-cube (or `L`-list
pseudo-cube) if it is nonempty and every `f ∈ P` and coordinate `i : ι` belongs to an
`i`-fiber of `P` of cardinality at least `L + 1`. For `L = 1` this coincides with
`IsPseudoCube` [DanielyShalevShwartz2014]. -/
@[expose] def IsListPseudoCube {ι β : Type*} (L : ℕ) (P : Finset (ι → β)) : Prop :=
  P.Nonempty ∧ ∀ f ∈ P, ∀ i : ι,
    ∃ S : Finset (ι → β), S ⊆ P ∧ L + 1 ≤ S.card ∧ ∀ g ∈ S, ∀ j, j ≠ i → g j = f j

/-- A concept class `C : ConceptClass α β` `L`-DS-shatters a finite set `W : Finset α` if its
restriction to `W` contains an `(L + 1)`-pseudo-cube. -/
@[expose] def ListDSShatters {α β : Type*} (L : ℕ) (C : ConceptClass α β) (W : Finset α) : Prop :=
  ∃ P : Finset (W → β), IsListPseudoCube L P ∧ ∀ f ∈ P, ∃ c ∈ C, ∀ x : W, c x.val = f x

/-- `C` has `L`-list DS dimension at most `d` if every `L`-DS-shattered finite set has
cardinality at most `d`. -/
@[expose] def HasListDSDimLe {α β : Type*} (L d : ℕ) (C : ConceptClass α β) : Prop :=
  ∀ W : Finset α, ListDSShatters L C W → W.card ≤ d

/-- The finite set of all labels appearing in a finite class `C : Finset (ι → β)`. -/
@[expose] def activeLabels {ι β : Type*} [Fintype ι] [DecidableEq β]
    (C : Finset (ι → β)) : Finset β :=
  C.biUnion fun f => Finset.univ.image f

/-- Coordinate-`i` active labels of `C`. -/
@[expose] def coordLabels {ι β : Type*} [DecidableEq β]
    (C : Finset (ι → β)) (i : ι) : Finset β :=
  C.image fun f => f i

/-- Restriction of `f : ι → β` to the complement of coordinate `i`. -/
@[expose] def dropCoord {ι β : Type*} (i : ι) (f : ι → β) : {j : ι // j ≠ i} → β :=
  fun j => f j.val

/-- Total `L`-list one-inclusion hypergraph excess of a finite class `C : Finset (ι → β)`:
the sum over all coordinates `i` and all `(iᶜ)`-prefixes `u` of `max(0, |fiber(i, u)| - L)`. -/
@[expose] noncomputable def listOneInclusionExcess {ι β : Type*} [Fintype ι] (L : ℕ)
    (C : Finset (ι → β)) : ℕ :=
  open Classical in
  ∑ i : ι, ∑ u ∈ C.image (dropCoord i),
    ((C.filter fun c => dropCoord i c = u).card - L)

/-- Unfolding lemma for `listOneInclusionExcess` under any `DecidableEq` instances on
`(iᶜ → β)`. -/
theorem listOneInclusionExcess_eq {ι β : Type*} [Fintype ι] (L : ℕ) (C : Finset (ι → β))
    [∀ i : ι, DecidableEq ({j : ι // j ≠ i} → β)] :
    listOneInclusionExcess L C =
      ∑ i : ι, ∑ u ∈ C.image (dropCoord i),
        ((C.filter fun c => dropCoord i c = u).card - L) := by
  unfold listOneInclusionExcess
  refine Finset.sum_congr rfl fun i _ => ?_
  convert rfl

/-- Two functions agreeing at coordinate `i` and at every coordinate `j ≠ i` are equal. -/
theorem eq_of_eval_eq_of_ne {ι β : Type*} {i : ι} {f g : ι → β}
    (hi : f i = g i) (hne : ∀ j, j ≠ i → f j = g j) : f = g := by
  funext j
  by_cases hji : j = i
  · subst hji
    exact hi
  · exact hne j hji

/-- Two functions agreeing at coordinate `i` and on all other coordinates (`dropCoord i`) are
equal. -/
theorem eq_of_eval_eq_of_dropCoord_eq {ι β : Type*} {i : ι} {f g : ι → β}
    (hi : f i = g i) (hdrop : dropCoord i f = dropCoord i g) : f = g :=
  eq_of_eval_eq_of_ne hi fun j hji => congrFun hdrop ⟨j, hji⟩

/-- On any subset of a `dropCoord i`-fiber, the number of functions whose `i`-th label lies in `S`
is at most `S.card`. -/
theorem card_filter_eval_mem_le_of_dropCoord_eq {ι β : Type*} [DecidableEq β]
    {i : ι} {u : {j : ι // j ≠ i} → β} {fib : Finset (ι → β)}
    (hfib : ∀ f ∈ fib, dropCoord i f = u) (S : Finset β) :
    (fib.filter fun f => f i ∈ S).card ≤ S.card := by
  have hinj : Set.InjOn (fun f : ι → β => f i) ((fib.filter fun f => f i ∈ S) : Set _) :=
    fun f₁ hf₁ f₂ hf₂ hEq => eq_of_eval_eq_of_dropCoord_eq hEq
      ((hfib f₁ (Finset.mem_filter.mp hf₁).1).trans (hfib f₂ (Finset.mem_filter.mp hf₂).1).symm)
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩
    exact (Finset.mem_filter.mp hf).2

/-- Filtering `s.attach` by a predicate depending only on `.val` preserves cardinality. -/
theorem card_attach_filter {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.attach.filter fun x => P x.val).card = (s.filter P).card := by
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.property, hy⟩, fun ⟨hx, hP⟩ => ⟨⟨x, hx⟩, hP, rfl⟩⟩

/-- Expected `L`-list error of a deterministic learner `A` on target `c` under an arbitrary
discrete probability distribution `p : PMF α`, drawing `m` i.i.d. training points from
`Cslib.Probability.PMF.iid p m` and an independent test point from `p`. -/
@[expose] noncomputable def discreteExpectedListError {α β : Type*} {m : ℕ}
    (p : PMF α) (A : LabeledSample α β m → α → Finset β) (c : α → β) : ℝ :=
  open Classical in
  ∑' x : Fin m → α, (Cslib.Probability.PMF.iid p m x).toReal *
    ∑' z : α, (p z).toReal * if c z ∈ A (fun j => (x j, c (x j))) z then 0 else 1

/-- `ENNReal`-sum representation of `discreteExpectedListError`. -/
theorem discreteExpectedListError_eq_toReal_tsum {α β : Type*} {m : ℕ}
    (p : PMF α) (A : LabeledSample α β m → α → Finset β) (c : α → β) :
    discreteExpectedListError p A c =
      (open Classical in
        ∑' x : Fin m → α, Cslib.Probability.PMF.iid p m x *
          ∑' z : α,
            p z * if c z ∈ A (fun j => (x j, c (x j))) z then (0 : ℝ≥0∞) else 1).toReal := by
  classical
  have hinner_le (x : Fin m → α) :
      (∑' z : α, p z * if c z ∈ A (fun j => (x j, c (x j))) z then (0 : ℝ≥0∞) else 1) ≤ 1 := by
    calc _ ≤ ∑' z : α, p z := tsum_le_tsum fun z => by split_ifs <;> simp
      _ = 1 := p.tsum_coe
  have hinner_eq (x : Fin m → α) :
      (∑' z : α, p z * if c z ∈ A (fun j => (x j, c (x j))) z then (0 : ℝ≥0∞) else 1).toReal =
        ∑' z : α, (p z).toReal * if c z ∈ A (fun j => (x j, c (x j))) z then (0 : ℝ) else 1 := by
    rw [ENNReal.tsum_toReal_eq fun z =>
      ENNReal.mul_ne_top (p.apply_ne_top z) (by split_ifs <;> simp)]
    refine tsum_congr fun z => ?_
    rw [ENNReal.toReal_mul]
    split_ifs <;> simp
  unfold discreteExpectedListError
  rw [ENNReal.tsum_toReal_eq fun x => ENNReal.mul_ne_top
    ((Cslib.Probability.PMF.iid p m).apply_ne_top x)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hinner_le x))]
  refine tsum_congr fun x => ?_
  rw [ENNReal.toReal_mul, hinner_eq x]

/-- When `p : PMF α` is supported inside a finite set `W : Finset α`,
`discreteExpectedListError p A c` reduces to a finite sum over `Fin m → W` and `W`. -/
theorem discreteExpectedListError_eq_sum_of_support_subset {α β : Type*} {m : ℕ}
    {p : PMF α} {W : Finset α} (hsupp : p.support ⊆ (W : Set α))
    (A : LabeledSample α β m → α → Finset β) (c : α → β) :
    discreteExpectedListError p A c =
      open Classical in
      ∑ x : Fin m → W, (∏ j : Fin m, (p (x j).val).toReal) *
        ∑ z ∈ W, (p z).toReal *
          if c z ∈ A (fun j => ((x j).val, c (x j).val)) z then 0 else 1 := by
  classical
  have hzero (z : α) (hz : z ∉ W) : p z = 0 :=
    (p.apply_eq_zero_iff z).mpr fun h => hz (hsupp h)
  let emb : (Fin m → W) ↪ (Fin m → α) :=
    ⟨fun x j => (x j).val, fun _ _ h => funext fun j => Subtype.ext (congrFun h j)⟩
  unfold discreteExpectedListError
  rw [tsum_eq_sum (s := Finset.univ.map emb) fun x hx => ?_]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    congr 1
    exact tsum_eq_sum fun z hz => by rw [hzero z hz, ENNReal.toReal_zero, zero_mul]
  · have hnot : ¬ ∀ j : Fin m, x j ∈ W := fun hall =>
      hx (Finset.mem_map.mpr ⟨fun j => ⟨x j, hall j⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨j, hj⟩ := not_forall.mp hnot
    have hiid0 : Cslib.Probability.PMF.iid p m x = 0 := by
      rw [Cslib.Probability.PMF.iid_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hzero (x j) hj)
    rw [hiid0, ENNReal.toReal_zero, zero_mul]

/-- Generalized Hamming ball `B_{d, L}(m, q) = {f : Fin m → Fin q | |{i | L ≤ f i}| ≤ d}`. -/
@[expose] def listHammingBall (m q d L : ℕ) : Finset (Fin m → Fin q) :=
  Finset.univ.filter fun f => (Finset.univ.filter fun i : Fin m => L ≤ (f i : ℕ)).card ≤ d

/-- An unordered `(L', k, B)`-list sample compression scheme for `C : ConceptClass α β`. -/
structure UnorderedListCompressionScheme {α β : Type*} [DecidableEq α] [DecidableEq β]
    (C : ConceptClass α β) (L' k B : ℕ) where
  /-- Reconstruction map sending a compressed labeled set and side-information tag to a list
  hypothesis. -/
  reconstruct : Finset (α × β) → Fin B → α → Finset β
  /-- Every reconstructed list has cardinality at most `L'`. -/
  list_card_le : ∀ (T : Finset (α × β)) (t : Fin B) (x : α), (reconstruct T t x).card ≤ L'
  /-- Every finite sample labeled by `c ∈ C` admits a size-`≤ k` subset and tag covering `c`. -/
  compress_exists : ∀ (U : Finset α) (c : α → β), c ∈ C →
    ∃ (S : Finset α) (t : Fin B), S ⊆ U ∧ S.card ≤ k ∧
      ∀ x ∈ U, c x ∈ reconstruct (S.image fun z => (z, c z)) t x

/-- An unlabeled `(L', k, B)`-list sample compression scheme for `C : ConceptClass α β`. -/
structure UnlabeledListCompressionScheme {α β : Type*} (C : ConceptClass α β) (L' k B : ℕ) where
  /-- Reconstruction map sending an unlabeled subset and side-information tag to a list
  hypothesis. -/
  reconstruct : Finset α → Fin B → α → Finset β
  /-- Every reconstructed list has cardinality at most `L'`. -/
  list_card_le : ∀ (S : Finset α) (t : Fin B) (x : α), (reconstruct S t x).card ≤ L'
  /-- Every finite sample labeled by `c ∈ C` admits an unlabeled size-`≤ k` subset and tag
  covering `c`. -/
  compress_exists : ∀ (U : Finset α) (c : α → β), c ∈ C →
    ∃ (S : Finset α) (t : Fin B), S ⊆ U ∧ S.card ≤ k ∧
      ∀ x ∈ U, c x ∈ reconstruct S t x

/-- Explicit 5-concept multiclass `DS = 1` obstruction against Buneman tree-embedding. -/
@[expose] def dsOneObstruction : Finset (Fin 3 → Fin 3) :=
  { ![0, 0, 1], ![0, 1, 0], ![2, 1, 2], ![2, 2, 1], ![2, 2, 2] }

/-- A subset `S : Set V` is induced-connected in a simple graph `T` if every two vertices in `S`
are joined by a walk in `T` whose support stays inside `S`. -/
@[expose] def IsSubtreeSet {V : Type*} (T : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : T.Walk u v, ∀ w ∈ p.support, w ∈ S

/-! ### Bridges to canonical `DSDimension` definitions (`L = 1`) -/

/-- A `1`-list pseudo-cube is precisely a Daniely–Shalev-Shwartz pseudo-cube (`IsPseudoCube`). -/
theorem isListPseudoCube_one_iff_isPseudoCube {ι β : Type*} {P : Finset (ι → β)} :
    IsListPseudoCube 1 P ↔ IsPseudoCube P := by
  classical
  constructor
  · rintro ⟨hPne, hPfib⟩
    refine ⟨hPne, fun f hfP i => ?_⟩
    obtain ⟨S, hSP, hScard, hSeq⟩ := hPfib f hfP i
    obtain ⟨g₁, hg₁S, g₂, hg₂S, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hne_i : g₁ i ≠ g₂ i := fun hEq =>
      hne (eq_of_eval_eq_of_ne hEq fun j hji =>
        (hSeq g₁ hg₁S j hji).trans (hSeq g₂ hg₂S j hji).symm)
    by_cases h1 : g₁ i ≠ f i
    · exact ⟨g₁, hSP hg₁S, h1, hSeq g₁ hg₁S⟩
    · exact ⟨g₂, hSP hg₂S, fun heq => hne_i ((not_ne_iff.mp h1).trans heq.symm), hSeq g₂ hg₂S⟩
  · rintro ⟨hPne, hPnbr⟩
    refine ⟨hPne, fun f hfP i => ?_⟩
    obtain ⟨g, hgP, hgi, hgj⟩ := hPnbr f hfP i
    refine ⟨{f, g}, Finset.insert_subset hfP (Finset.singleton_subset_iff.mpr hgP),
      by rw [Finset.card_pair fun h => hgi (congrFun h.symm i)], fun h hh j hji => ?_⟩
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · rfl
    · exact (Finset.mem_singleton.mp hh') ▸ hgj j hji

/-- `1`-list DS shattering coincides with canonical `DSShatters` on finite sets. -/
theorem listDSShatters_one_iff_dsShatters {α β : Type*} {C : ConceptClass α β} {W : Finset α} :
    ListDSShatters 1 C W ↔ DSShatters C ↑W :=
  ⟨fun ⟨P, hPcube, hPmem⟩ => ⟨P, fun f hf =>
      let ⟨c, hcC, hcf⟩ := hPmem f (Finset.mem_coe.mp hf)
      ⟨c, hcC, funext hcf⟩, isListPseudoCube_one_iff_isPseudoCube.mp hPcube⟩,
   fun ⟨P, hPsub, hPcube⟩ => ⟨P, isListPseudoCube_one_iff_isPseudoCube.mpr hPcube, fun _ hf =>
      let ⟨c, hcC, hcf⟩ := hPsub (Finset.mem_coe.mpr hf)
      ⟨c, hcC, congrFun hcf⟩⟩⟩

/-- `HasListDSDimLe 1 d C` is equivalent to `dsDim C ≤ d`. -/
theorem hasListDSDimLe_one_iff_dsDim_le {α β : Type*} {d : ℕ} {C : ConceptClass α β} :
    HasListDSDimLe 1 d C ↔ dsDim C ≤ d := by
  simp only [HasListDSDimLe, dsDim_le_iff, listDSShatters_one_iff_dsShatters, Nat.cast_le]

/-- `L = 1` bridge to measure-theoretic `error`: on any measurable spaces with measurable
singletons, `discreteExpectedListError p (fun S x => {h S x}) c` coincides with the expected
0-1 `error` of `h` under the realizable joint distribution
`D = (p.map fun x => (x, c x)).toMeasure`. -/
theorem discreteExpectedListError_singleton_eq_lintegral_error {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {m : ℕ} (p : PMF α) (h : Learner α β m) (c : α → β) :
    discreteExpectedListError p (fun S x => {h S x}) c =
      (∫⁻ S, error (p.map fun x => (x, c x)).toMeasure (h S)
        ∂MeasureTheory.Measure.pi (fun _ : Fin m =>
          (p.map fun x => (x, c x)).toMeasure)).toReal := by
  classical
  let q : PMF (α × β) := p.map fun x => (x, c x)
  have herr (S : LabeledSample α β m) :
      error q.toMeasure (h S) =
        ∑' z : α, p z * if c z ∈ ({h S z} : Finset β) then (0 : ℝ≥0∞) else 1 := by
    rw [error, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply]
    refine tsum_congr fun z => ?_
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_singleton]
    by_cases hcz : c z = h S z
    · simp only [hcz, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
    · simp only [hcz, ne_eq, Ne.symm hcz, not_false_eq_true, ↓reduceIte, mul_one]
  let φ : (Fin m → α) → LabeledSample α β m := fun x j => (x j, c (x j))
  rw [discreteExpectedListError_eq_toReal_tsum,
    ← Cslib.Probability.PMF.toMeasure_piFintype (fun _ : Fin m => q),
    ← Cslib.Probability.PMF.iid_eq_piFintype,
    (Cslib.Probability.PMF.iid q m).toMeasure_eq_sum, MeasureTheory.lintegral_sum_measure]
  congr 1
  simp_rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac, smul_eq_mul,
    show Cslib.Probability.PMF.iid q m = (Cslib.Probability.PMF.iid p m).map φ from
      Cslib.Probability.PMF.iid_map p (fun x => (x, c x)) m,
    PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (φ x) fun S hS => by simp only [hS, ↓reduceIte, zero_mul],
    ite_eq_left rfl, herr (φ x)]

/-! ### Shared combinatorial and pseudo-cube helpers -/

/-- Grouping a sum over subsets of cardinality at most `k` by subset size `r ≤ k`. -/
theorem sum_filter_card_le_eq_sum_range {ι : Type*} [Fintype ι]
    (k : ℕ) (g : ℕ → ℕ) :
    ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card ≤ k), g A.card =
      ∑ r ∈ Finset.range (k + 1), (Fintype.card ι).choose r * g r := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
    fun _ hA => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hA).2)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hEq : ((Finset.univ : Finset (Finset ι)).filter fun A => A.card ≤ k).filter
      (fun A => A.card = r) = Finset.powersetCard r Finset.univ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, and_iff_right_iff_imp]
    intro h
    exact h ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2],
    Finset.sum_const, smul_eq_mul, hEq, Finset.card_powersetCard, Finset.card_univ]

/-- For `k < n`, the truncated binomial sum `∑_{r ≤ k} C(n, r)` is strictly less than `2 ^ n`. -/
theorem sum_range_choose_lt_two_pow {n k : ℕ} (hk : k < n) :
    ∑ r ∈ Finset.range (k + 1), n.choose r < 2 ^ n :=
  (Nat.sum_range_choose n) ▸ Finset.sum_lt_sum_of_subset (Finset.range_mono (by omega))
    (Finset.mem_range.mpr (Nat.lt_succ_self n)) (Finset.mem_range.not.mpr (by omega))
    (by simp only [Nat.choose_self, Nat.zero_lt_one]) fun _ _ _ => Nat.zero_le _

/-- On any finite coordinate set `ι` and label type `β` with `L + 1 ≤ |β|`, the full cube
`Finset.univ : Finset (ι → β)` is an `(L + 1)`-pseudo-cube. -/
theorem isListPseudoCube_univ {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    {L : ℕ} (hβ : L + 1 ≤ Fintype.card β) :
    IsListPseudoCube L (Finset.univ : Finset (ι → β)) := by
  classical
  have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  refine ⟨Finset.univ_nonempty, fun f _ i =>
    ⟨Finset.univ.image (Function.update f i), Finset.subset_univ _, ?_, fun g hg j hji => ?_⟩⟩
  · rw [Finset.card_image_of_injective _ fun _ _ h => by
      simpa only [Function.update_self] using congrFun h i, Finset.card_univ]
    exact hβ
  · rcases Finset.mem_image.mp hg with ⟨y, _, rfl⟩
    exact Function.update_of_ne hji y f

private theorem isListPseudoCube_image_precomp {ι κ β : Type*} [DecidableEq (κ → β)] {L : ℕ}
    {P : Finset (ι → β)} (hP : IsListPseudoCube L P) {e : κ → ι} (he : Function.Injective e) :
    IsListPseudoCube L (P.image (· ∘ e)) := by
  classical
  refine ⟨hP.1.image _, fun u hu k => ?_⟩
  rcases Finset.mem_image.mp hu with ⟨f, hfP, rfl⟩
  obtain ⟨S, hSP, hScard, hSeq⟩ := hP.2 f hfP (e k)
  have hinjS : Set.InjOn (· ∘ e) (S : Set (ι → β)) := fun g₁ hg₁ g₂ hg₂ hEq =>
    eq_of_eval_eq_of_ne (congrFun hEq k) fun j hje =>
      (hSeq g₁ hg₁ j hje).trans (hSeq g₂ hg₂ j hje).symm
  refine ⟨S.image (· ∘ e), Finset.image_subset_image hSP,
    by rwa [Finset.card_image_of_injOn hinjS], fun v hv k' hk' => ?_⟩
  rcases Finset.mem_image.mp hv with ⟨g, hgS, rfl⟩
  exact hSeq g hgS (e k') (he.ne hk')

/-- Transfer of `L`-DS shattering forward along any coordinate embedding `e : κ ↪ α`. -/
theorem listDSShatters_map_of_embedding {κ α β : Type*} {L : ℕ}
    {U : ConceptClass κ β} {C : ConceptClass α β} (e : κ ↪ α)
    (hUC : ∀ u ∈ U, ∃ c ∈ C, ∀ x : κ, c (e x) = u x) {W : Finset κ}
    (hW : ListDSShatters L U W) :
    ListDSShatters L C (W.map e) := by
  classical
  rcases hW with ⟨P, hPcube, hPmem⟩
  let eqv : W ≃ W.map e :=
    { toFun := fun x => ⟨e x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y =>
        ⟨(Finset.mem_map.mp y.property).choose, (Finset.mem_map.mp y.property).choose_spec.1⟩
      left_inv := fun x => Subtype.ext <|
        e.injective (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩)).choose_spec.2
      right_inv := fun y => Subtype.ext (Finset.mem_map.mp y.property).choose_spec.2 }
  refine ⟨P.image (· ∘ eqv.symm), isListPseudoCube_image_precomp hPcube eqv.symm.injective,
    fun f' hf' => ?_⟩
  rcases Finset.mem_image.mp hf' with ⟨f, hfP, rfl⟩
  obtain ⟨u, huU, huf⟩ := hPmem f hfP
  obtain ⟨c, hcC, hcu⟩ := hUC u huU
  exact ⟨c, hcC, fun y =>
    (congrArg c (Finset.mem_map.mp y.property).choose_spec.2).symm.trans
      ((hcu _).trans (huf (eqv.symm y)))⟩

/-- Dropping coordinate `i` does not increase `L`-list DS dimension. -/
theorem hasListDSDimLe_image_dropCoord {ι β : Type*}
    {L d : ℕ} {C : Finset (ι → β)} (hC : HasListDSDimLe L d (↑C : ConceptClass ι β)) (i : ι)
    [DecidableEq ({j : ι // j ≠ i} → β)] :
    HasListDSDimLe L d (↑(C.image (dropCoord i)) : ConceptClass {j : ι // j ≠ i} β) :=
  fun _ hW => by
  simpa only [Finset.card_map] using hC _ <|
    listDSShatters_map_of_embedding ⟨Subtype.val, Subtype.val_injective⟩
      (fun u hu => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨c, hcC, rfl⟩
        exact ⟨c, Finset.mem_coe.mpr hcC, fun _ => rfl⟩) hW

/-- Active labels of a coordinate projection lie inside the active labels of `C`. -/
theorem activeLabels_image_dropCoord_subset {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (C : Finset (ι → β)) (i : ι) [DecidableEq ({j : ι // j ≠ i} → β)] :
    activeLabels (C.image (dropCoord i)) ⊆ activeLabels C := fun _ hy => by
  rcases Finset.mem_biUnion.mp hy with ⟨_, hu, hyu⟩
  rcases Finset.mem_image.mp hu with ⟨c, hcC, rfl⟩
  rcases Finset.mem_image.mp hyu with ⟨j, _, rfl⟩
  exact Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_image.mpr ⟨j.val, Finset.mem_univ _, rfl⟩⟩

/-- Every `(L + 1)`-pseudo-cube `P ⊆ C` witnesses that `C` `L`-DS-shatters `Finset.univ`. -/
theorem listDSShatters_univ_of_isListPseudoCube {ι β : Type*} [Fintype ι]
    {L : ℕ} {C P : Finset (ι → β)} (hPC : P ⊆ C) (hP : IsListPseudoCube L P) :
    ListDSShatters L (↑C : ConceptClass ι β) Finset.univ := by
  classical
  refine ⟨P.image (· ∘ Subtype.val), isListPseudoCube_image_precomp hP Subtype.val_injective,
    fun f' hf' => ?_⟩
  rcases Finset.mem_image.mp hf' with ⟨f, hfP, rfl⟩
  exact ⟨f, Finset.mem_coe.mpr (hPC hfP), fun _ => rfl⟩

/-- Dropping any coordinate of an `(L + 1)`-pseudo-cube preserves `IsListPseudoCube`. -/
theorem IsListPseudoCube.image_dropCoord {ι β : Type*} {L : ℕ} {P : Finset (ι → β)}
    (hP : IsListPseudoCube L P) (i : ι) [DecidableEq ({j : ι // j ≠ i} → β)] :
    IsListPseudoCube L (P.image (dropCoord i)) :=
  isListPseudoCube_image_precomp hP Subtype.val_injective

private theorem isListPseudoCube_card_ge_aux {β : Type*} {L : ℕ} :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ (P : Finset (ι → β)), IsListPseudoCube L P → (L + 1) ^ n ≤ P.card
  | 0, _, _, _, _, hP => by
    simpa only [pow_zero, Nat.one_le_iff_ne_zero, Finset.card_ne_zero] using hP.1
  | m + 1, ι, _, hcard, P, hP => by
    classical
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let P' := P.image (dropCoord i₀)
    have hfib_ge : ∀ u ∈ P', L + 1 ≤ (P.filter fun f => dropCoord i₀ f = u).card := fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨f, hfP, rfl⟩
      obtain ⟨S, hSP, hScard, hSeq⟩ := hP.2 f hfP i₀
      exact hScard.trans <| Finset.card_le_card fun g hgS =>
        Finset.mem_filter.mpr ⟨hSP hgS, funext fun j => hSeq g hgS j.val j.property⟩
    calc (L + 1) ^ (m + 1) = (L + 1) ^ m * (L + 1) := by ring
      _ ≤ P'.card * (L + 1) := Nat.mul_le_mul_right _ <|
          isListPseudoCube_card_ge_aux m (by
            simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_unique, hcard]
            omega) P' (hP.image_dropCoord i₀)
      _ = ∑ _u ∈ P', (L + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ P', (P.filter fun f => dropCoord i₀ f = u).card := Finset.sum_le_sum hfib_ge
      _ = P.card := (Finset.card_eq_sum_card_fiberwise
          fun f hf => Finset.mem_image_of_mem _ hf).symm

/-- Every `(L + 1)`-pseudo-cube on a finite coordinate set `ι` has at least `(L + 1) ^ |ι|`
elements (generalizing `IsPseudoCube.two_pow_card_le_card`). -/
theorem IsListPseudoCube.pow_card_le_card {ι β : Type*} [Fintype ι] {L : ℕ}
    {P : Finset (ι → β)} (hP : IsListPseudoCube L P) :
    (L + 1) ^ Fintype.card ι ≤ P.card :=
  isListPseudoCube_card_ge_aux (Fintype.card ι) rfl P hP

end Cslib.MachineLearning.PACLearning
