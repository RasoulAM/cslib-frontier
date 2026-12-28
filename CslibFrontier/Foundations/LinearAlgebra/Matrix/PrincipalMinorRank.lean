/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, principal-minor rank characterization and diagonal determinant)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Principal-minor rank characterization for symmetric matrices

For any symmetric `m × m` matrix `A` over an arbitrary field `K`, the lexicographically first row
basis `J` of `A` (the rows not spanned by earlier rows) has cardinality `A.rank`, gives a
nonsingular principal submatrix `A_{J, J}` because `A` factors symmetrically through `A_{J, J}`,
and strictly minimizes `∑ i ∈ S, i.val` among all subsets `S` of size `A.rank` with nonzero
principal minor. Assigning row weights `w i = (m² + 1) + i` therefore isolates the unique minimum-
weight nonsingular `A.rank × A.rank` principal minor, characterizing `t ≤ A.rank` by the existence
of a weight `j ≥ t * (m² + 1)` whose principal-minor sum is nonzero in `K`
(`Cslib.ForMathlib.Matrix.le_rank_iff_exists_principalMinorSum_ne_zero`).

Alongside this characterization, `Cslib.ForMathlib.Matrix.det_one_add_diag_pow_mul` expands
`(1 + diagonal (fun i => x ^ w i) * A).det` over any commutative ring `R` and finite index type `ι`
as the weighted generating sum of principal minors of `A`.

## Main results

* `Cslib.ForMathlib.Matrix.le_rank_iff_exists_principalMinorSum_ne_zero`: Mulmuley's
  symmetric-matrix rank characterization via weighted principal-minor sums over any field `K`.
* `Cslib.ForMathlib.Matrix.det_one_add_diag_pow_mul`: principal-minor generating expansion of
  `(1 + diagonal (fun i => x ^ w i) * A).det` over any commutative ring `R`.

## References

* K. Mulmuley, *A fast parallel algorithm to compute the rank of a matrix over an arbitrary
  field*, Combinatorica 7(1):101-104, 1987
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix _root_.Finset

/-! ### Mulmuley's symmetric-matrix rank characterization over an arbitrary field -/

/-- Prefix row span of the first `k` rows of `A`. -/
private def prefSpan {K : Type*} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    Submodule K (Fin m → K) :=
  Submodule.span K {v | ∃ j : Fin m, j.val < k ∧ A.row j = v}

open Classical in
/-- Lexicographically first row basis of `A`: rows not spanned by earlier rows. -/
private noncomputable def jumpSet {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) : Finset (Fin m) :=
  univ.filter fun i : Fin m => A.row i ∉ prefSpan A i.val

private theorem card_jumpSet_filter {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) :
    ∀ k ≤ m, #{i ∈ jumpSet A | i.val < k} = Module.finrank K (prefSpan A k) := by
  classical
  intro k hk
  induction k with
  | zero =>
    have h0 : prefSpan A 0 = ⊥ := by simp [prefSpan]
    rw [h0, finrank_bot]
    simp
  | succ k ih =>
    let i : Fin m := ⟨k, by omega⟩
    have hps : prefSpan A (k + 1) = prefSpan A k ⊔ Submodule.span K {A.row i} := by
      rw [prefSpan, prefSpan, ← Submodule.span_union]
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h2
        · exact Or.inl ⟨j, h1, rfl⟩
        · exact Or.inr (congrArg A.row (Fin.ext h2))
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · exact ⟨i, Nat.lt_succ_self k, rfl⟩
    rw [show k + 1 = i.val + 1 from rfl, Cslib.ForMathlib.Finset.card_filter_lt_succ, hps]
    by_cases hmem : A.row i ∈ prefSpan A k
    · have hi : i ∉ jumpSet A := by simp [jumpSet, i, hmem]
      rw [ite_eq_right hi, add_zero, ih (by omega),
        sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))]
    · have hi : i ∈ jumpSet A := by simp [jumpSet, i, hmem]
      have hne : A.row i ≠ 0 := fun hz => hmem (hz ▸ Submodule.zero_mem _)
      have hinf : prefSpan A k ⊓ Submodule.span K {A.row i} = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hv1, hv2⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv2
        by_cases hc : c = 0
        · simp [hc]
        · exact False.elim (hmem (by simpa [hc] using (prefSpan A k).smul_mem c⁻¹ hv1))
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (prefSpan A k)
        (Submodule.span K {A.row i})
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne] at hsum
      rw [ite_eq_left hi, ih (by omega), ← hsum]

private theorem card_jumpSet {K : Type*} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    #(jumpSet A) = A.rank := by
  have hprefm : prefSpan A m = Submodule.span K (Set.range A.row) := by
    dsimp only [prefSpan]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, j.isLt, hj⟩⟩
  have hfilt : jumpSet A = {i ∈ jumpSet A | i.val < m} := by ext i; simp
  rw [hfilt, card_jumpSet_filter A m le_rfl, hprefm, A.finrank_span_range_row]

private theorem det_submatrix_jumpSet_ne_zero {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : Aᵀ = A) :
    (A.submatrix (Subtype.val : jumpSet A → Fin m) Subtype.val).det ≠ 0 := by
  classical
  have hspan (i : Fin m) :
      A.row i ∈ Submodule.span K (Set.range fun s : jumpSet A => A.row s.val) := by
    induction h : i.val using Nat.strong_induction_on generalizing i with
    | _ k ih =>
      by_cases hi : i ∈ jumpSet A
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · exact Submodule.span_le.mpr (fun _ hv => by
          obtain ⟨j, hj, rfl⟩ := hv
          exact ih j.val (h ▸ hj) j rfl)
          (by simpa [jumpSet] using hi : A.row i ∈ prefSpan A i.val)
  choose c hc using fun i => (Finsupp.mem_span_range_iff_exists_finsupp (R := K)).mp (hspan i)
  let P : Matrix (Fin m) (jumpSet A) K := of fun i s => c i s
  have hP (i j : Fin m) : A i j = ∑ s : jumpSet A, P i s * A s.val j := by
    simpa [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, of_apply, Matrix.row_apply] using
      (congrFun ((Finsupp.sum_fintype (c i) (fun s a => a • A.row s.val)
        fun _ => zero_smul _ _).symm.trans (hc i)) j).symm
  have hPAP : A = P * A.submatrix (Subtype.val : jumpSet A → Fin m) Subtype.val * Pᵀ :=
    Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, submatrix_apply, transpose_apply, sum_mul]
      rw [hP i j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show A s.val j = A j s.val from congrFun (congrFun hA j) s.val, hP j s.val, mul_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [show A t.val s.val = A s.val t.val from congrFun (congrFun hA s.val) t.val,
          mul_comm (P j t), mul_assoc]
  obtain ⟨B, hB⟩ := exists_mul_eq_one_of_rank_eq_card
    (A := A.submatrix (Subtype.val : jumpSet A → Fin m) Subtype.val) <|
    le_antisymm (rank_le_card_width _) <| (Fintype.card_coe _ ▸ card_jumpSet A ▸
      (congrArg rank hPAP).trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))
  exact fun h0 => zero_ne_one (α := K) (by simpa [det_mul, h0] using congrArg det hB)

private theorem sum_jumpSet_lt_of_ne {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} {S : Finset (Fin m)} (hcard : #S = #(jumpSet A))
    (hdet : (A.submatrix (Subtype.val : S → Fin m) Subtype.val).det ≠ 0) (hne : S ≠ jumpSet A) :
    ∑ i ∈ jumpSet A, i.val < ∑ i ∈ S, i.val := by
  classical
  have hli : LinearIndependent K (fun s : S => A.row s.val) :=
    LinearIndependent.of_comp (LinearMap.funLeft K K (Subtype.val : S → Fin m)) <|
      Matrix.linearIndependent_row_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hle (k : ℕ) (hk : k ≤ m) : #{j ∈ S | j.val < k} ≤ #{i ∈ jumpSet A | i.val < k} := by
    rw [card_jumpSet_filter A k hk, ← Fintype.card_coe {j ∈ S | j.val < k},
      ← finrank_span_eq_card (hli.comp
        (fun u : {j ∈ S | j.val < k} => ⟨u.val, (mem_filter.mp u.property).1⟩)
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → Fin m) h))]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨u, hu⟩ =>
      Submodule.subset_span ⟨u.val, (mem_filter.mp u.property).2, hu⟩)
  have hcomp (U : Finset (Fin m)) :
      (∑ k ∈ Icc 1 m, #{j ∈ U | j.val < k}) + (∑ j ∈ U, j.val) = #U * m := by
    simp_rw [card_filter]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (g := fun _ => m) fun j _ => ?_).trans (by simp)
    rw [Finset.sum_boole, Nat.cast_id,
      show {k ∈ Icc 1 m | j.val < k} = Icc (j.val + 1) m from
        Finset.ext fun k => by simp only [mem_filter, mem_Icc]; omega,
      Nat.card_Icc]
    omega
  have hstrict : ∑ k ∈ Icc 1 m, #{j ∈ S | j.val < k} <
      ∑ k ∈ Icc 1 m, #{i ∈ jumpSet A | i.val < k} := by
    refine lt_of_le_of_ne (Finset.sum_le_sum fun k hk => hle k (mem_Icc.mp hk).2) fun heq => hne ?_
    have hall := (Finset.sum_eq_sum_iff_of_le fun k hk => hle k (mem_Icc.mp hk).2).mp heq
    have hall0 (k : ℕ) (hk : k ≤ m) : #{j ∈ S | j.val < k} = #{i ∈ jumpSet A | i.val < k} :=
      (Nat.eq_zero_or_pos k).elim (fun h0 => by simp [h0]) fun hp => hall k (mem_Icc.mpr ⟨hp, hk⟩)
    ext x
    have h1 := hall0 (x.val + 1) x.isLt
    rw [Cslib.ForMathlib.Finset.card_filter_lt_succ S x,
      Cslib.ForMathlib.Finset.card_filter_lt_succ (jumpSet A) x, hall0 x.val x.isLt.le] at h1
    split_ifs at h1 <;> simp_all
  linarith [hcomp S, hcomp (jumpSet A), congrArg (· * m) hcard]

/-- **Mulmuley's symmetric-matrix rank characterization over any field `K`**, following Mulmuley
(1987): with row weights `w i = (m² + 1) + i`, a symmetric `m × m` matrix `A` over `K` satisfies
`t ≤ A.rank` if and only if there exists a total weight `j ≥ t * (m² + 1)` below
`(m + 1) * (m² + 1)` for which the sum of all principal minors of weight `j` is nonzero in `K`. -/
theorem le_rank_iff_exists_principalMinorSum_ne_zero {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : Aᵀ = A) (t : ℕ) :
    t ≤ A.rank ↔ ∃ j : Fin ((m + 1) * (m * m + 1)), t * (m * m + 1) ≤ j.val ∧
      (∑ S : Finset (Fin m) with ∑ i ∈ S, (m * m + 1 + i.val) = j.val,
        (A.submatrix (Subtype.val : S → Fin m) Subtype.val).det) ≠ 0 := by
  classical
  set D := m * m + 1
  have hsum_lt (S : Finset (Fin m)) : ∑ i ∈ S, i.val < D :=
    Nat.lt_succ_of_le <| ((Finset.sum_le_card_nsmul _ _ m fun i _ => i.isLt.le).trans_eq
      (smul_eq_mul #S m)).trans (Nat.mul_le_mul_right m (by simpa using card_le_univ S))
  have hw (S : Finset (Fin m)) : ∑ i ∈ S, (D + i.val) = #S * D + ∑ i ∈ S, i.val := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  constructor
  · intro ht
    have hT : ∑ i ∈ jumpSet A, (D + i.val) = A.rank * D + ∑ i ∈ jumpSet A, i.val :=
      card_jumpSet A ▸ hw _
    refine ⟨⟨∑ i ∈ jumpSet A, (D + i.val), by
        nlinarith [hT, hsum_lt (jumpSet A), (rank_le_card_width A).trans_eq (Fintype.card_fin m)]⟩,
      hT ▸ (Nat.mul_le_mul_right D ht).trans (Nat.le_add_right _ _), ?_⟩
    rw [Finset.sum_eq_single (jumpSet A)]
    · exact det_submatrix_jumpSet_ne_zero hA
    · intro S hS hne
      by_contra hdet
      have heq : ∑ i ∈ S, i.val + #S * D = ∑ i ∈ jumpSet A, i.val + #(jumpSet A) * D := by
        linarith [hw S, hw (jumpSet A), (mem_filter.mp hS).2]
      have hq := congrArg (· / D) heq
      simp only [Nat.add_mul_div_right _ _ (by dsimp [D]; omega : 0 < D),
        Nat.div_eq_of_lt (hsum_lt S), Nat.div_eq_of_lt (hsum_lt (jumpSet A)), zero_add] at hq
      exact (sum_jumpSet_lt_of_ne hq hdet hne).ne (by rw [hq] at heq; omega)
    · exact fun h => False.elim (h (mem_filter.mpr ⟨mem_univ _, rfl⟩))
  · rintro ⟨j, htj, hne⟩
    by_contra hlt
    refine hne (Finset.sum_eq_zero fun S hS => by_contra fun hdet => ?_)
    have heq : #S * D + ∑ i ∈ S, i.val = j.val := by simpa only [hw] using (mem_filter.mp hS).2
    have hle : #S ≤ A.rank := (Fintype.card_coe S ▸ rank_of_det_ne_zero hdet) ▸
      rank_submatrix_le_of_finite_width A (Subtype.val : S → Fin m) _
    nlinarith [hsum_lt S, Nat.mul_le_mul_right D (show #S + 1 ≤ t by omega)]

/-! ### Principal-minor generating expansion of `det (1 + diag (x ^ w i) * A)` -/

/-- **Weighted principal-minor determinant expansion** over any commutative ring `R`:
for weights `w : ι → ℕ` with total sum `< L` and any scalar `x : R`, the determinant of
`1 + diagonal (fun i => x ^ w i) * A` collects principal minors of `A` grouped by total weight
`∑ i ∈ S, w i`. -/
theorem det_one_add_diag_pow_mul {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {L : ℕ} (x : R) (w : ι → ℕ) (hw : ∑ i : ι, w i < L) (A : Matrix ι ι R) :
    (1 + diagonal (fun i => x ^ w i) * A).det =
    ∑ j : Fin L,
      (∑ S : Finset ι with ∑ i ∈ S, w i = j.val,
        (A.submatrix (Subtype.val : S → ι) Subtype.val).det) * x ^ j.val := by
  let E : Matrix ι ι R := diagonal (fun i => x ^ w i) * A
  rw [add_comm, show (E + 1).det = detRowAlternating (E.row + (1 : Matrix ι ι R).row) from rfl,
    detRowAlternating.map_add_univ,
    Finset.sum_congr rfl fun (S : Finset ι) _ =>
      show detRowAlternating (S.piecewise E.row _) = _ from det_piecewise_one_eq_submatrix_det E S,
    ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset ι =>
      (⟨∑ i ∈ S, w i, (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_lt hw⟩ : Fin L))
      (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ (x ^ j.val)).symm ▸
    Finset.sum_congr (Finset.ext fun _ => by simp [Fin.ext_iff]) fun S hS => ?_
  have hsub : E.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) =
      of fun i l : S => x ^ w i.val * A.submatrix (Subtype.val : S → ι) Subtype.val i l := by
    ext i l
    simp [E, diagonal_mul]
  rw [hsub, det_mul_column, Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort S w,
    (mem_filter.mp hS).2, mul_comm]

/-! ### Concrete regression witnesses -/

-- Symmetric matrix witness over `ℚ` for `le_rank_iff_exists_principalMinorSum_ne_zero`.
private example :
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 1], ![1, 1]]
    1 ≤ A.rank ↔ ∃ j : Fin 15, 5 ≤ j.val ∧
      (∑ S : Finset (Fin 2) with ∑ i ∈ S, (5 + i.val) = j.val,
        (A.submatrix (Subtype.val : S → Fin 2) Subtype.val).det) ≠ 0 :=
  le_rank_iff_exists_principalMinorSum_ne_zero
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) 1

-- Symmetry-necessity witness: `![![0, 1], ![0, 0]]` over `ℚ` has rank 1, yet every nonempty
-- principal minor is zero.
private example :
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![0, 0]]
    A.rank = 1 ∧ ∀ S : Finset (Fin 2), S.Nonempty →
      (A.submatrix (Subtype.val : S → Fin 2) Subtype.val).det = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![0, 0]]
  have hdet : A.det = 0 := by rw [Matrix.det_fin_two]; simp [A]
  refine ⟨?_, fun S hS => ?_⟩
  · have hge : 1 ≤ A.rank := by
      by_contra h0
      have hz := Matrix.rank_eq_zero_iff.mp (show A.rank = 0 by omega)
      have := congrFun (congrFun hz 0) 1
      simp [A] at this
    have hle : A.rank ≤ 1 := by
      by_contra hgt
      have h2 : A.rank = Fintype.card (Fin 2) :=
        le_antisymm (rank_le_card_width A) (by rw [Fintype.card_fin]; omega)
      obtain ⟨B, hB⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card h2
      have := congrArg Matrix.det hB
      simp [Matrix.det_mul, hdet] at this
    exact le_antisymm hle hge
  · rcases (by revert S hS; decide : S = {0} ∨ S = {1} ∨ S = univ) with rfl | rfl | rfl
    · rw [Matrix.det_unique]
      rfl
    · rw [Matrix.det_unique]
      rfl
    · exact (det_reindex_self
        (Equiv.subtypeUnivEquiv (α := Fin 2) (p := (· ∈ (univ : Finset (Fin 2))))
          mem_univ).symm A).trans hdet

-- Concrete integer witness for `det_one_add_diag_pow_mul`.
private example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 2], ![3, 4]]
    ((1 : Matrix (Fin 2) (Fin 2) ℤ) +
      diagonal (fun i : Fin 2 => (10 : ℤ) ^ (![1, 2] i)) * A).det =
    ∑ j : Fin 4,
      (∑ S : Finset (Fin 2) with ∑ i ∈ S, (![1, 2] i) = j.val,
        (A.submatrix (Subtype.val : S → Fin 2) Subtype.val).det) * (10 : ℤ) ^ j.val :=
  det_one_add_diag_pow_mul (L := 4) (10 : ℤ) ![1, 2] (by decide) ![![1, 2], ![3, 4]]

end Cslib.ForMathlib.Matrix
