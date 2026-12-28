/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RankShortlist
import CslibFrontier.Computability.Complexity.Parameterized.OCT.EssentialMatching
import CslibFrontier.Computability.Complexity.Parameterized.OCT.FoldSampling
import CslibFrontier.Computability.Complexity.Parameterized.OCT.RankBlocks
import CslibFrontier.Tactic.FinsetCard

/-!
# Cubic cut covers from the rank-loss shortlist

For each orientation, remove the columns corresponding to used targets and
inactive ports. A matching gives a lower bound on the surviving rank. A smaller
blocker covers the remaining support by too few rows and columns. Comparing
these estimates in three tensor factors singles out a forced nonterminal.

## Main results

* `Cslib.Complexity.OCT.Preprocess.RankLoss.shortlist_card_le` bounds the number
  of selected vertices by twice the cube of the terminal count.
* `Cslib.Complexity.OCT.Preprocess.RankLoss.mem_shortlist` retains every nonterminal
  required by some pair of active terminal subsets.
* `Cslib.Complexity.OCT.Preprocess.RankLoss.cover_spec` and
  `Cslib.Complexity.OCT.Preprocess.RankLoss.cover_card_le` give correctness and
  the cubic size bound for the iterated bypass procedure.

## References

Adapted from SiliconRaven's [coordinate spaces][coords], [row quotients][space],
[matching bounds][match] and [cubic cover][cubic].

[coords]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Coordinate.lean
[space]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/FoldSpace.lean
[match]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/FoldMatching.lean
[cubic]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Cubic.lean
-/

noncomputable section

namespace Cslib.Complexity.OCT.Preprocess.RankLoss

open Module RankTensor Finset

section Coordinates

variable {I J : Type*} [Finite J]

private theorem span_eq [DecidableEq J] (s : Finset J) :
    Submodule.span ℚ ((fun j => Pi.single j 1) '' (↑s : Set J)) = Pi.spanSubset ℚ (s : Set J) := by
  unfold Pi.spanSubset
  rw [show (⇑(Pi.basisFun ℚ J)) = fun j => Pi.single j 1 from
    funext fun j => Pi.basisFun_apply _ _ _]

-- Agreement off the excluded coordinates gives the same row space modulo them.
private theorem rows_le {F G : Matrix I J ℤ} {s : Finset J}
    (h : ∀ i j, j ∉ s → F i j = G i j) :
    rows F ≤ rows G ⊔ Pi.spanSubset ℚ (s : Set J) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let f := (F.map (Int.cast : ℤ → ℚ)).row i
  let g := (G.map (Int.cast : ℤ → ℚ)).row i
  have hg : g ∈ rows G := Submodule.subset_span ⟨i, rfl⟩
  have hs : f - g ∈ Pi.spanSubset ℚ (s : Set J) := Pi.mem_spanSubset_iff.mpr fun j hj => by
    simp [f, g, Matrix.row, h i j hj]
  exact Submodule.mem_sup.mpr ⟨g, hg, f - g, hs, add_sub_cancel _ _⟩

end Coordinates

namespace Test

variable {U P : Type} [Fintype U] [Fintype P] [DecidableEq U] [DecidableEq P] {N : ℕ}

private def exclude (X : Finset U) (A : Finset P) := X.disjSum (univ \ A)

private def cleared (E : U → U ⊕ P → Prop) (X : Finset U) (A : Finset P) (i : U) (j : U ⊕ P) :=
  E i j ∧ j ∉ exclude X A

local instance (E : U → U ⊕ P → Prop) [DecidableRel E] (X : Finset U) (A : Finset P) :
    DecidableRel (cleared E X A) :=
  fun i j => inferInstanceAs (Decidable (E i j ∧ j ∉ exclude X A))

variable (P) in
private def point (t : ℕ) (v : U) :=
  Pi.spanSubset ℚ (↑({Sum.inl v} ×ˢ univ : Finset ((U ⊕ P) × Fin t)) : Set ((U ⊕ P) × Fin t))

omit [DecidableEq U] [DecidableEq P] in
private theorem units_point {n t : ℕ} (f : Fin n → U) (v : Fin n) :
    units (fun i (j : Fin t) => (Sum.inl (f i), j)) v = point P t (f v) := by
  rw [units, point]
  congr 1
  ext ⟨i, a⟩
  simp [Set.mem_range, eq_comm]

variable (t : ℕ) (u : U ↪ Fin N) (z : U ⊕ P ↪ Fin N)
  (E : U → U ⊕ P → Prop) [DecidableRel E]

private def rank (X : Finset U) (A : Finset P) :=
  ((Fold.matrix t u z (cleared E X A)).map (Int.cast : ℤ → ℚ)).rank

private def space (X : Finset U) (A : Finset P) :=
  rows (Fold.matrix t u z E) ⊔
    Pi.spanSubset ℚ (↑(exclude X A ×ˢ (univ : Finset (Fin t))) : Set _)

-- Modulo the excluded coordinates, the rows contribute exactly their cleared rank.
private theorem dim_space (X : Finset U) (A : Finset P) :
    finrank ℚ (space t u z E X A) = rank t u z E X A + (exclude X A).card * t := by
  let F := Fold.matrix t u z E
  let M := Fold.matrix t u z (cleared E X A)
  let s := exclude X A ×ˢ (univ : Finset (Fin t))
  let D := Pi.spanSubset ℚ (s : Set ((U ⊕ P) × Fin t))
  have eq (i j) (hj : j ∉ s) : F i j = M i j := by
    have he : j.1 ∉ exclude X A := by simpa [s] using hj
    simp [F, M, Fold.matrix, cleared, he]
  have same : space t u z E X A = rows M ⊔ D :=
    le_antisymm (sup_le (rows_le eq) le_sup_right)
      (sup_le (rows_le fun i j hj => (eq i j hj).symm) le_sup_right)
  have hzero : rows M ≤ Pi.spanSubset ℚ (s : Set _)ᶜ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Pi.mem_spanSubset_iff.mpr
    intro j hj
    have he : j.1 ∈ exclude X A := by simpa [s] using hj
    simp [Matrix.row, M, Fold.matrix, cleared, he]
  have hd : Disjoint (rows M) D := by
    apply Submodule.disjoint_def.mpr
    intro f hf hg
    funext j
    by_cases h : j ∈ s
    · exact Pi.mem_spanSubset_iff.mp (hzero hf) j (by simpa using h)
    · exact Pi.mem_spanSubset_iff.mp hg j h
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (rows M) D
  rw [hd.eq_bot, finrank_bot, add_zero] at dim
  rw [same, dim, rows, Matrix.finrank_span_range_row]
  simp only [D, Pi.dim_spanSubset, Set.ncard_coe_finset, s, card_product, card_univ,
    Fintype.card_fin]
  rfl

variable {X Y : Finset U} {A B : Finset P} {v : U}

omit [DecidableEq U] in
private theorem space_mono (hx : X ⊆ Y) (ha : B ⊆ A) :
    space t u z E X A ≤ space t u z E Y B := by
  apply sup_le_sup_left
  apply Submodule.span_mono
  apply Set.image_mono
  apply Finset.coe_subset.mpr
  exact Finset.product_subset_product
    (Finset.disjSum_mono hx (Finset.sdiff_subset_sdiff_right _ ha)) le_rfl

private theorem space_insert (X : Finset U) (A : Finset P) (v : U) :
    space t u z E (insert v X) A = space t u z E X A ⊔ point P t v := by
  unfold space point
  unfold Pi.spanSubset
  rw [sup_assoc, ← Submodule.span_union, ← Set.image_union, ← coe_union]
  congr 3
  ext ⟨i | p, a⟩ <;> simp [exclude, or_comm, eq_comm]

omit [DecidableEq U] in
private theorem gain_zero (A : Finset P) (hv : v ∈ X) :
    gain (space t u z E X A) (point P t v) = 0 := by
  classical
  rw [gain, ← space_insert, Finset.insert_eq_of_mem hv, Nat.sub_self]

private theorem gain_eq (A : Finset P) (hv : v ∉ X) :
    gain (space t u z E X A) (point P t v) + rank t u z E X A =
      rank t u z E (insert v X) A + t := by
  have hm := Submodule.finrank_mono (space_mono t u z E (Finset.subset_insert v X)
    (show A ⊆ A from le_rfl))
  have hc : (exclude (insert v X) A).card = (exclude X A).card + 1 := by
    simp [exclude, hv, add_right_comm]
  rw [gain, ← space_insert]
  rw [dim_space, dim_space, hc, add_mul, one_mul] at hm ⊢
  omega

private theorem gain_large (hv : v ∉ X)
    (h : Fintype.card U * t ≤ rank t u z E (insert v X) A) :
    t - Fintype.card U * (2 * N) ≤ gain (space t u z E X A) (point P t v) := by
  have hb : rank t u z E X A ≤ Fintype.card U * Fold.height N t := by
    simpa only [rank, Fintype.card_prod, Fintype.card_fin] using
      ((Fold.matrix t u z (cleared E X A)).map (Int.cast : ℤ → ℚ)).rank_le_card_height
  rw [Fold.height, mul_add] at hb
  have := gain_eq t u z E A hv
  omega

private theorem gain_small (hv : v ∉ X) (h : Fintype.card U * t ≤ rank t u z E X A)
    (h' : rank t u z E (insert v X) A ≤ (Fintype.card U - 1) * Fold.height N t) :
    gain (space t u z E X A) (point P t v) ≤ Fintype.card U * (2 * N) := by
  have pos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨v⟩
  have hsum : (Fintype.card U - 1) * Fold.height N t + Fold.height N t =
      Fintype.card U * t + Fintype.card U * (2 * N) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos, Fold.height, mul_add]
  have := gain_eq t u z E A hv
  have ht : t ≤ Fold.height N t := Nat.le_add_right _ _
  omega

private theorem gain_top {S : Finset P} (h : Fintype.card U * t ≤ rank t u z E ∅ S) :
    gain (space t u z E ∅ S) ⊤ ≤ S.card * t := by
  have he : (exclude (∅ : Finset U) S).card + S.card = Fintype.card P := by
    simp only [exclude, Finset.card_disjSum, Finset.card_empty, zero_add]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  rw [gain, sup_top_eq, finrank_top, finrank_pi, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, dim_space, add_mul, ← he, add_mul]
  omega

/- The matching assigns every row a distinct column which survives clearing. -/
private theorem lower (h : Paths.Matchable E X A) :
    Fintype.card U * t ≤ rank t u z E X A := by
  obtain ⟨f, σ, hσ⟩ := h
  apply Fold.rank_lower t u z (cleared E X A) (σ.symm.toEmbedding.trans (Paths.replacement X A f))
  intro i
  change E i (Paths.replacement X A f (σ.symm i)) ∧
    Paths.replacement X A f (σ.symm i) ∉ exclude X A
  refine ⟨by simpa using hσ (σ.symm i), ?_⟩
  by_cases hx : σ.symm i ∈ X
  · simp [exclude, hx, (f ⟨_, hx⟩).prop]
  · simp [exclude, hx]

omit [DecidableRel E] [DecidableEq U] in
/- Nonreachable surviving rows use only nonreachable nontarget columns
or deleted ports. All other rows are put into the support cover. -/
private theorem support_cover {Y : Finset (U ⊕ P)}
    (hb : Blocked E X A Y) (hy : Y.card < X.card) :
    ∃ r : Finset U, ∃ s : Finset (U ⊕ P),
      r.card + s.card < Fintype.card U ∧ ∀ i ∉ r, ∀ j ∉ s, ¬ cleared E X A i j := by
  classical
  obtain ⟨R, hp, he, hx⟩ := blocked_iff.mp hb
  let B := univ.filter fun i : U => ¬ R (.inl i)
  have hX : X ⊆ B := by simpa [B, Finset.subset_iff] using hx
  refine ⟨univ \ (B \ Y.toLeft), (B \ X).disjSum Y.toRight, ?_, ?_⟩
  · rw [card_disjSum]
    have := Y.card_toLeft_add_card_toRight
    finset_card
  intro i hi j hj ⟨hij, hj'⟩
  have hh : ¬ R (.inl i) ∧ Sum.inl i ∉ Y := by simpa [B] using hi
  have hn : ¬ R j := fun h => hh.1 (he j i hij h hh.2)
  cases j with
  | inl v =>
    have hv : v ∉ X := by simpa [exclude] using hj'
    simp [B, hv, hn] at hj
  | inr p =>
    exact hn (hp p (by simpa [exclude] using hj') (by simpa using hj))

/- A blocker smaller than the target set loses at least one row block. -/
private theorem upper {Y : Finset (U ⊕ P)} (hb : Blocked E X A Y) (hy : Y.card < X.card) :
    rank t u z E X A ≤ (Fintype.card U - 1) * Fold.height N t := by
  obtain ⟨r, s, hsize, hzero⟩ := support_cover E hb hy
  let F := Fold.matrix t u z (cleared E X A)
  let C := s ×ˢ (univ : Finset (Fin t))
  let M := Matrix.of fun i j => if j.1 ∈ s then 0 else F i j
  have hM : (M.map (Int.cast : ℤ → ℚ)).rank ≤
      (r ×ˢ (univ : Finset (Fin (Fold.height N t)))).card := by
    apply Matrix.rank_le_card_of_support_subset
    apply Function.support_subset_iff'.mpr
    intro i hi
    funext j
    by_cases hj : j.1 ∈ s
    · simp [M, Matrix.row, hj]
    · have h := hzero i.1 (by simpa using hi) j.1 hj
      simp [M, Matrix.row, F, Fold.matrix, hj, h]
  have h : rows F ≤ rows M ⊔ Pi.spanSubset ℚ (C : Set _) := by
    apply rows_le
    intro i j hj
    have hs : j.1 ∉ s := by simpa [C] using hj
    simp [M, hs]
  have dim := (Submodule.finrank_mono h).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [rows, rows, Matrix.finrank_span_range_row, Matrix.finrank_span_range_row,
    Pi.dim_spanSubset, Set.ncard_coe_finset] at dim
  refine dim.trans ((Nat.add_le_add_right hM _).trans ?_)
  simp only [C, card_product, card_univ, Fintype.card_fin]
  calc
    _ ≤ (r.card + s.card) * Fold.height N t := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Test

open Essential Cslib.ForMathlib.Digraph

private abbrev U (n : ℕ) := Fin n ⊕ Fin n

private def cols (n : ℕ) : U n ⊕ Fin n ↪ Fin (n + n + n) :=
  (Weights.sumEnum finSumFinEquiv.symm (Equiv.refl (Fin n))).symm.toEmbedding

private def row (n : ℕ) : U n ↪ Fin (n + n + n) := Function.Embedding.inl.trans (cols n)

variable {n : ℕ} {E : Fin n → Fin n → Bool} {A B X : Finset (Fin n)} {v : Fin n}

-- The additional rows in the implemented matrix span precisely the inactive ports.
private theorem rows_relations (S : Finset (Fin n)) :
    rows (relations (scale n) E S) =
      Test.space (scale n) (row n) (cols n) (pattern E) ∅ S := by
  let F := ((relations (scale n) E S).map (Int.cast : ℤ → ℚ)).row
  let G := ((Fold.matrix (scale n) (row n) (cols n) (pattern E)).map (Int.cast : ℤ → ℚ)).row
  have left (i) : F (.inl i) = G i := by
    rcases i with ⟨i, h⟩
    funext j
    change ((relations (scale n) E S (.inl (i, h)) j : ℤ) : ℚ) =
      ((Fold.matrix (scale n) (row n) (cols n) (pattern E) (i, h) j : ℤ) : ℚ)
    rcases j with ⟨(v | w) | p, a⟩ <;>
      simp [relations, Fold.matrix, pattern, row, cols, Weights.sumEnum]
  have right (p : Fin n) (a : Fin (scale n)) :
      F (.inr (p, a)) = if p ∈ S then 0 else Pi.single (Sum.inr p, a) 1 := by
    ext ⟨v, b⟩
    by_cases h : p ∈ S <;> simp [F, Matrix.row, relations, h, Pi.single_apply, eq_comm]
  rw [Test.space, ← span_eq]
  unfold rows
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i | ⟨p, a⟩, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, (left i).symm⟩)
    · change F _ ∈ _
      rw [right]
      split_ifs with h
      · exact Submodule.zero_mem _
      · apply Submodule.mem_sup_right
        exact Submodule.subset_span ⟨(.inr p, a), by simp [Test.exclude, h], rfl⟩
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨.inl i, left i⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i | p, a⟩, h, rfl⟩
      · simp [Test.exclude] at h
      · have hp : p ∉ S := by simpa [Test.exclude] using h
        exact Submodule.subset_span ⟨.inr (p, a), (right p a).trans (ite_eq_right hp)⟩

private def test (E : Fin n → Fin n → Bool) (X A : Finset (Fin n)) :=
  Test.space (scale n) (row n) (cols n) (pattern E) (X.disjSum ∅) A

private theorem within_test (X : Finset (Fin n)) {S : Finset (Fin n)} (h : A ⊆ S) :
    rows (relations (scale n) E S) ≤ test E X A := by
  rw [rows_relations]
  exact Test.space_mono _ _ _ _ (empty_subset _) h

private theorem top_bound (S : Finset (Fin n)) :
    gain (rows (relations (scale n) E S)) ⊤ ≤ S.card * scale n := by
  rw [rows_relations]
  apply Test.gain_top
  apply Test.lower
  exact (Paths.matchable_iff_le_blocker (fun _ => Or.inl rfl)).mpr (by simp)

private theorem clone_point (v : Fin n) :
    units clone v = Test.point (Fin n) (scale n) (.inr v : U n) :=
  Test.units_point (P := Fin n) (fun w => (.inr w : U n)) v

private theorem orig_point (v : Fin n) :
    units orig v = Test.point (Fin n) (scale n) (.inl v : U n) :=
  Test.units_point (P := Fin n) (fun w => (.inl w : U n)) v

private theorem extra (X : Finset (Fin n)) (v : Fin n) :
    insert (.inr v) (X.disjSum ∅) = X.disjSum {v} := by
  ext (i | j) <;> simp

private def slack (n : ℕ) := Fintype.card (U n) * (2 * (n + n + n))

private theorem forced_gain
    (h : MinimalFor (fun Y : Finset (Fin n) => (Digraph.mk' E).IsSeparator A B Y) card X)
    (hf : ∀ Y, MinimalFor (fun Y : Finset (Fin n) => (Digraph.mk' E).IsSeparator A B Y) card Y →
      v ∈ Y) (hv : v ∉ A) :
    scale n - slack n ≤ gain (test E X A) (units clone v) := by
  rw [test, clone_point]
  apply Test.gain_large _ _ _ _ (by simp)
  rw [extra]
  exact Test.lower _ _ _ _ (matchable_extra h hf hv)

private theorem orig_gain
    (h : MinimalFor (fun Y : Finset (Fin n) => (Digraph.mk' E).IsSeparator A B Y) card X)
    (hv : v ∈ X) :
    scale n - slack n ≤ gain (test E (X.erase v) A) (units orig v) := by
  rw [test, orig_point]
  apply Test.gain_large _ _ _ _ (by simp)
  have eq : insert (.inl v) ((X.erase v).disjSum ∅) = X.disjSum (∅ : Finset (Fin n)) := by
    ext (i | j) <;> simp
    grind
  rw [eq]
  exact Test.lower _ _ _ _ (matchable h)

private theorem blocked_gain
    (h : MinimalFor (fun Y : Finset (Fin n) => (Digraph.mk' E).IsSeparator A B Y) card X)
    (block : Blocked (pattern E) (X.disjSum {v}) A ((X.disjSum ∅).disjSum ∅)) :
    gain (test E X A) (units clone v) ≤ slack n := by
  rw [test, clone_point]
  apply Test.gain_small _ _ _ _ (by simp)
  · exact Test.lower _ _ _ _ (matchable h)
  rw [extra]
  exact Test.upper _ _ _ _ block (by simp)

/-- The rank test selects at most twice the cube of the total terminal count,
even for overlapping terminal sets or a table with loops. -/
public theorem shortlist_card_le (F : Vector (Vector Bool n) n) (S T : Finset (Fin n)) :
    (shortlist n F S T).card ≤ 2 * (S.card + T.card) ^ 3 := by
  rw [shortlist_eq]
  refine keep_card ((top_bound S).trans ?_) ((top_bound T).trans ?_)
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-- If every minimum separator of a pair of active subsets contains a vertex
outside those subsets, then this vertex passes the rank-loss test. -/
public theorem mem_shortlist {F : Vector (Vector Bool n) n} {S T : Finset (Fin n)}
    (hA : A ⊆ S) (hB : B ⊆ T) (ha : v ∉ A) (hb : v ∉ B)
    (hf : ∀ Y, MinimalFor (fun Y : Finset (Fin n) =>
      (Digraph.mk' fun i j => (F.get i).get j).IsSeparator A B Y) card Y → v ∈ Y) :
    v ∈ shortlist n F S T := by
  let E := fun i j => (F.get i).get j
  obtain ⟨X, h⟩ := exists_minimalFor_of_wellFoundedLT
    (fun Y : Finset (Fin n) => (Digraph.mk' E).IsSeparator A B Y) card
    ⟨A, Digraph.isSeparator_of_subset_left le_rfl⟩
  have flip_eq : (fun Y : Finset (Fin n) => (Digraph.mk' (flip E)).IsSeparator B A Y) =
      (fun Y : Finset (Fin n) => (Digraph.mk' E).IsSeparator A B Y) :=
    funext fun _ => propext (isSeparator_flip_iff (G := Digraph.mk' E))
  have hr : MinimalFor (fun Y : Finset (Fin n) =>
      (Digraph.mk' (flip E)).IsSeparator B A Y) card X := by rwa [flip_eq]
  rw [shortlist_eq]
  refine mem_keep (e := slack n) (by simp [scale, slack, U]) (within_test X hA) (within_test X hB)
    (within_test (X.erase v) hA) (units_bound clone) (units_bound orig)
    (forced_gain h hf ha) (forced_gain hr (by rwa [flip_eq]) hb) (orig_gain h (hf X h)) ?_
  intro w hw
  by_cases hx : w ∈ X
  · right
    right
    rw [test, orig_point, Test.gain_zero _ _ _ _ _ (by simp [hx, hw])]
    exact Nat.zero_le _
  rcases blocked (A := A) (B := B) (X := X) (E := E) h.1 hx with fwd | rev
  · exact .inl (blocked_gain h fwd)
  · exact .inr (.inl (blocked_gain hr rev))

/-- The iterated rank-loss procedure covers a minimum separator for every
choice of the active terminals simultaneously. -/
public theorem cover_spec : Spec (bypassCover shortlist) := by
  apply bypassCover_spec
  intro n F S T _ _ G A hA B hB v hv hf
  lift A to Finset (Fin n) using A.toFinite
  lift B to Finset (Fin n) using B.toFinite
  exact mem_shortlist (coe_subset.mp hA) (coe_subset.mp hB)
    (fun h => hv (mem_union_left T (hA h))) (fun h => hv (mem_union_right S (hB h))) hf

/-- The cover includes the retained terminals, costing at most one more cube. -/
public theorem cover_card_le (F : Vector (Vector Bool n) n) (S T : Finset (Fin n)) :
    (bypassCover shortlist n F S T).card ≤ 3 * (S.card + T.card) ^ 3 :=
  bypassCover_card_le (c := 2) (fun G _ => shortlist_card_le G S T) F

end Cslib.Complexity.OCT.Preprocess.RankLoss

end
