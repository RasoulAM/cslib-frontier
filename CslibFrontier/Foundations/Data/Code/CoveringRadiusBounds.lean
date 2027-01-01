/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.CoveringRadius
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.ProjectiveHamming
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Matrix.Block
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.SyndromeDecoding
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.HammingAndRepetition
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.NormNum

/-!
# Bounds for the covering radius of a code

Covering the ambient space requires enough Hamming balls to meet the sphere-covering
bound. Maximality at a prescribed minimum distance provides an upper bound on the
covering radius. In the length-thirteen ternary
case, a Hamming code attains the sphere-covering bound at radius one. A code whose size attains the
Hamming bound for its minimum distance is perfect.
-/

public section

namespace Cslib.Code

open Matrix
open scoped Nat

/-- The sphere-covering bound in [Roth2006], Problem 4.13(2), p. 123. A finite code
of covering radius at most `r` has size times the volume of a radius-`r` ball
at least the size of the ambient space. -/
theorem pow_le_card_mul_sum_choose_of_hammingCoveringRadius_le
    {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]
    {C : Finset (ι → A)} {r : ℕ} (h : hammingCoveringRadius (C : Set (ι → A)) ≤ r) :
    Fintype.card A ^ Fintype.card ι ≤
      C.card * ∑ j ∈ Finset.range (r + 1),
        (Fintype.card ι).choose j * (Fintype.card A - 1) ^ j :=
  pow_le_card_mul_sum_choose_of_cover (fun _ => rfl) fun y => by
    obtain ⟨x, hx, hxy⟩ := hammingCoveringRadius_le_iff.mp h y
    exact ⟨x, hx, hammingDist_comm y x ▸ hxy⟩

/-- Roth's ternary betting problem [Roth2006], Chapter 4, Problem 4.14, p. 123.
The least number of guesses needed to match at least twelve of thirteen
three-way outcomes is `3^10`, attained by the ternary Hamming code. -/
theorem isLeast_card_coveringRadius_one_ternary_length_thirteen :
    IsLeast {m : ℕ | ∃ C : Finset (Fin 13 → Fin 3), C.card = m ∧
      hammingCoveringRadius (C : Set (Fin 13 → Fin 3)) ≤ 1} (3 ^ 10) := by
  classical
  constructor
  · obtain ⟨C, hcard, hperfect⟩ := TietavainenGolay.exists_hamming_perfect (α := Fin 3)
      (p := 3) (f := 1) (r := 3) (by decide) (by decide) (Fintype.card_fin 3)
    exact ⟨C, hcard, hammingCoveringRadius_le_iff.mpr fun y => (hperfect y).exists⟩
  · rintro m ⟨C, rfl, hcover⟩
    classical
    have h := pow_le_card_mul_sum_choose_of_hammingCoveringRadius_le hcover
    norm_num [Finset.sum_range_succ, Fintype.card_fin] at h
    omega

/-- Any covering radius bound `r` for a code with at least two words satisfies
`d ≤ 2 * r + 1`, where `d` is the minimum distance. -/
theorem minDist_le_two_mul_add_one_of_hammingCoveringRadius_le {ι A : Type*}
    [Fintype ι] [DecidableEq A] {C : Set (ι → A)} {r : ℕ}
    (hC : C.Nontrivial) (hcover : hammingCoveringRadius C ≤ r) :
    minDist C ≤ (↑(2 * r + 1 : ℕ) : ℕ∞) := by
  by_contra! hfar
  obtain ⟨x, hx, y, hy, hxy, hd⟩ := exists_hammingDist_eq_minDist hC
  have hfar' : 2 * r + 1 < hammingDist x y := by
    rw [← hd] at hfar
    exact Nat.cast_lt.mp hfar
  obtain ⟨z, hxz, hzy⟩ := exists_hammingDist_le_and_hammingDist_le
    (x := x) (y := y) (r := r + 1) (s := hammingDist x y - (r + 1)) (by omega)
  obtain ⟨w, hw, hzw⟩ := hammingCoveringRadius_le_iff.mp hcover z
  have hxw : x ≠ w := by
    intro h
    subst w
    have htriangle := hammingDist_triangle x z y
    rw [hammingDist_comm x z] at htriangle
    omega
  have hlow : 2 * r + 1 < hammingDist x w :=
    Nat.cast_lt.mp (hfar.trans_le (minDist_le_hammingDist hx hw hxw))
  have htriangle := hammingDist_triangle x z w
  omega

/-- Equality in the covering-radius lower bound characterizes perfect codes,
[Roth2006], Chapter 4, Problem 4.13(3), p. 123. -/
theorem minDist_eq_two_mul_add_one_iff_isPerfectCode {A : Type*} [DecidableEq A]
    {n r : ℕ} {C : Finset (Fin n → A)} (hC : 1 < C.card)
    (hcover : hammingCoveringRadius (C : Set (Fin n → A)) ≤ r) :
    minDist (C : Set (Fin n → A)) = (↑(2 * r + 1 : ℕ) : ℕ∞) ↔
      TietavainenGolay.IsPerfectCode r C := by
  constructor
  · intro hd y
    obtain ⟨x, hx, hyx⟩ := hammingCoveringRadius_le_iff.mp hcover y
    refine ⟨x, ⟨hx, hyx⟩, fun w ⟨hw, hyw⟩ => ?_⟩
    exact eq_of_hammingDist_le_of_two_mul_lt_minDist (w := y)
      (by rw [hd]; exact_mod_cast (by omega : 2 * r < 2 * r + 1)) hw hx
      (hammingDist_comm y w ▸ hyw) (hammingDist_comm y x ▸ hyx)
  · intro hperfect
    have hnontrivial : (C : Set (Fin n → A)).Nontrivial := Finset.one_lt_card.mp hC
    exact le_antisymm (minDist_le_two_mul_add_one_of_hammingCoveringRadius_le hnontrivial hcover)
      (le_minDist_iff.mpr fun x hx y hy hxy => Nat.cast_le.mpr
        (TietavainenGolay.minDist_of_isPerfectCode hperfect hx hy hxy))

/-- A code with at least two words and minimum distance at least `2 * t + 1`, whose size is at
least the Hamming bound, is perfect and has minimum distance exactly `2 * t + 1`. -/
theorem minDist_eq_and_isPerfectCode_of_le_card_mul {A : Type*} [Fintype A] [DecidableEq A]
    {n t : ℕ} {C : Finset (Fin n → A)} (hC : 1 < C.card)
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist (C : Set (Fin n → A)))
    (hv : Fintype.card A ^ n ≤
      C.card * ∑ j ∈ Finset.range (t + 1), n.choose j * (Fintype.card A - 1) ^ j) :
    minDist (C : Set (Fin n → A)) = (2 * t + 1 : ℕ) ∧ TietavainenGolay.IsPerfectCode t C := by
  have hlt : 2 * (t : ℕ∞) < minDist (C : Set (Fin n → A)) :=
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (2 * t)) hd
  have hp : TietavainenGolay.IsPerfectCode t C := by
    refine TietavainenGolay.isPerfectCode_of_minDist_of_card (fun x hx y hy hxy => by
      exact_mod_cast le_minDist_iff.mp hd x hx y hy hxy) (le_antisymm ?_ hv)
    simpa using card_mul_sum_choose_le_of_two_mul_lt_minDist (fun _ => rfl) hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := TietavainenGolay.exists_codeWordDist_eq_of_isPerfectCode hp hC
  have hne : x ≠ y := by
    rintro rfl
    simp [TietavainenGolay.codeWordDist] at hxy
  refine ⟨le_antisymm ((minDist_le_hammingDist hx hy hne).trans ?_) hd, hp⟩
  exact_mod_cast hxy.le

/-- The covering radius bounds the number of columns needed for each attainable syndrome. -/
theorem hammingCoveringRadius_le_iff_exists_attainable_column_sum
    {ι κ F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (H : Matrix κ ι F) {r : ℕ} :
    hammingCoveringRadius (parityCheckCode H : Set (ι → F)) ≤ r ↔
      ∀ s ∈ Set.range H.mulVecLin, ∃ J : Finset ι, J.card ≤ r ∧
        ∃ a : ι → F, ∑ i ∈ J, a i • H.transpose i = s := by
  classical
  have hσ (x y : ι → F) : H.mulVecLin x = H.mulVecLin y ↔ x - y ∈ parityCheckCode H := by
    exact (LinearMap.sub_mem_ker_iff (f := H.mulVecLin) (x := x) (y := y)).symm
  rw [hammingCoveringRadius_le_iff_exists_error hσ]
  refine forall_congr' fun s => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨e, he, hw⟩
    refine ⟨Finset.univ.filter (fun i => e i ≠ 0), hw, e, ?_⟩
    rw [← he]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : e i = 0 <;> simp [h, mul_comm]
  · rintro ⟨J, hJ, a, ha⟩
    let e : ι → F := fun i => if i ∈ J then a i else 0
    refine ⟨e, ?_, ?_⟩
    · rw [← ha]
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, e, mul_ite, mul_zero]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · refine (Finset.card_le_card ?_).trans hJ
      intro i hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (ite_eq_right hn)

/-- For a surjective parity-check matrix, the covering radius is the least
bound on the number of columns required to express every syndrome, as in
[Roth2006], Chapter 4, Problem 4.13(6), p. 123. -/
theorem hammingCoveringRadius_le_iff_exists_column_sum
    {ι κ F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (H : Matrix κ ι F) (hH : Function.Surjective H.mulVecLin) {r : ℕ} :
    hammingCoveringRadius (parityCheckCode H : Set (ι → F)) ≤ r ↔
      ∀ s : κ → F, ∃ J : Finset ι, J.card ≤ r ∧
        ∃ a : ι → F, ∑ i ∈ J, a i • H.transpose i = s := by
  rw [hammingCoveringRadius_le_iff_exists_attainable_column_sum, hH.range_eq, Set.forall_mem_univ]

/-- The covering radius of a code presented by a parity check
is at most the rank of that matrix, [Roth2006], Chapter 4, Problem 4.13(4), p. 123. -/
theorem hammingCoveringRadius_le_rank_parityCheck {ι κ F : Type*}
    [Fintype ι] [Field F] [DecidableEq F]
    (H : Matrix κ ι F) :
    hammingCoveringRadius (parityCheckCode H : Set (ι → F)) ≤ H.rank := by
  classical
  have : Module.Finite F (Submodule.span F (Set.range H.col)) :=
    Module.Finite.span_of_finite F (Set.finite_range H.col)
  obtain ⟨t, ht, hcard, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn F (Set.range H.col)
  have hpick (v : t) : ∃ i, H.col i = v.val := ht v.property
  choose i hi using hpick
  let emb : t ↪ ι := ⟨i, fun u v h => Subtype.ext ((hi u).symm.trans ((congrArg H.col h).trans
    (hi v)))⟩
  refine (hammingCoveringRadius_le_iff_exists_attainable_column_sum H).mpr fun s hs => ?_
  have hs' : s ∈ Submodule.span F (t : Set (κ → F)) := by
    rw [hspan, ← Matrix.range_mulVecLin]
    exact hs
  obtain ⟨a, ha⟩ := Submodule.mem_span_finset'.mp hs'
  refine ⟨Finset.univ.map emb, ?_, Function.extend emb a 0, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, hcard, Matrix.finrank_span_range_col]
  · rw [Finset.sum_map, ← ha]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [emb.injective.extend_apply]
    change a v • H.col (i v) = a v • v.val
    rw [hi v]

/-- The covering radius of a linear code is at most its redundancy. -/
theorem hammingCoveringRadius_le_card_sub_finrank {ι F : Type*}
    [Fintype ι] [Field F] [DecidableEq F] (C : Submodule F (ι → F)) :
    hammingCoveringRadius (C : Set (ι → F)) ≤ Fintype.card ι - Module.finrank F C := by
  classical
  let e := (Module.finBasis F ((ι → F) ⧸ C)).equivFun
  let f := e.toLinearMap.comp C.mkQ
  let H := f.toMatrix'
  have hmap : H.mulVecLin = f := LinearMap.mulVecLin_toMatrix' f
  have hC : parityCheckCode H = C := by
    ext x
    change H.mulVecLin x = 0 ↔ x ∈ C
    rw [hmap]
    change e (C.mkQ x) = 0 ↔ x ∈ C
    rw [← e.map_zero, e.injective.eq_iff, ← LinearMap.mem_ker, C.ker_mkQ]
  have hdim := finrank_parityCheckCode_add_rank H
  rw [hC] at hdim
  have hbound := hammingCoveringRadius_le_rank_parityCheck H
  rw [hC, show H.rank = Fintype.card ι - Module.finrank F C by omega] at hbound
  exact hbound

/-- The q-ary repetition code of length n has covering radius n minus the ceiling
of n/q, [Roth2006], Chapter 4, Problem 4.13(1), p. 123. -/
theorem hammingCoveringRadius_repetition {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (n : ℕ) :
    hammingCoveringRadius (Set.range (fun a : A => fun _ : Fin n => a)) =
      (↑(n - n ⌈/⌉ Fintype.card A : ℕ) : ℕ∞) := by
  classical
  let q := Fintype.card A
  let m := n ⌈/⌉ q
  have hq : 0 < q := Fintype.card_pos
  have hn : n ≤ q * m := (ceilDiv_le_iff_le_mul hq).mp le_rfl
  have hdist (y : Fin n → A) (a : A) :
      hammingDist y (fun _ => a) = n - (Finset.univ.filter (fun i => y i = a)).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => y i = a)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq ((Nat.add_comm _ _).trans h)
  apply le_antisymm
  · apply hammingCoveringRadius_le_iff.mpr
    intro y
    have hcount : ∃ a, m ≤ (Finset.univ.filter (fun i => y i = a)).card := by
      by_cases hm : 0 < m
      · have hlt : q * (m - 1) < n := lt_of_not_ge fun h =>
          (by omega : ¬ m ≤ m - 1) ((ceilDiv_le_iff_le_mul hq).mpr h)
        obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := y)
          (n := m - 1) (by simpa only [Fintype.card_fin] using hlt)
        exact ⟨a, by omega⟩
      · exact ⟨Classical.choice inferInstance, by omega⟩
    obtain ⟨a, ha⟩ := hcount
    exact ⟨fun _ => a, ⟨a, rfl⟩, (hdist y a).trans_le (Nat.sub_le_sub_left ha _)⟩
  · by_cases hm : 0 < m
    · let e := Fintype.equivFin A
      let y (i : Fin n) := e.symm ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr
        (i.isLt.trans_le (by simpa only [q, mul_comm] using hn))⟩
      apply le_hammingCoveringRadius_of_forall_le (y := y)
      rintro _ ⟨a, rfl⟩
      rw [hdist]
      apply Nat.sub_le_sub_left
      let rem (i : Fin n) : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩
      have hf (i : Fin n) (hi : i ∈ Finset.univ.filter (fun j => y j = a)) :
          i.val / m = (e a).val := by
        have h := congrArg e (Finset.mem_filter.mp hi).2
        simpa only [y, Equiv.apply_symm_apply] using congrArg Fin.val h
      have hcard := Finset.card_le_card_of_injOn rem
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun i hi j hj h => by
          apply Fin.ext
          have hd := (hf i hi).trans (hf j hj).symm
          have hrem := congrArg Fin.val h
          change i.val % m = j.val % m at hrem
          calc
            i.val = i.val % m + m * (i.val / m) := (Nat.mod_add_div _ _).symm
            _ = j.val % m + m * (j.val / m) := by rw [hd, hrem]
            _ = j.val := Nat.mod_add_div _ _)
      simpa only [Finset.card_univ, Fintype.card_fin] using hcard
    · have : n = 0 := by
        have hm0 : m = 0 := by omega
        simpa only [hm0, mul_zero, Nat.le_zero] using hn
      simp [this]

/-- A q-ary Hamming code with a positive number of check rows has covering
radius one, [Roth2006], Chapter 4, Problem 4.13(1), p. 123. -/
theorem hammingCoveringRadius_projectiveHamming {F : Type*}
    [Field F] [DecidableEq F] {n k : ℕ} (hk : 0 < k)
    (e : Fin n ≃ SimplexPoint F k) :
    hammingCoveringRadius (parityCheckCode (projectiveCheckMatrix e) : Set (Fin n → F)) = 1 := by
  classical
  let H := projectiveCheckMatrix e
  have hrepr (s : Fin k → F) (hs : s ≠ 0) :
      ∃ (j : Fin n) (c : F), c • (e j).val = s := by
    let b := simplexPointProdUnitsEquivNeZero F k
    obtain ⟨⟨v, c⟩, h⟩ := b.surjective (⟨s, hs⟩ : {v : Fin k → F // v ≠ 0})
    have hv : (c : F) • v.val = s := congrArg Subtype.val h
    exact ⟨e.symm v, c, by simpa only [Equiv.apply_symm_apply] using hv⟩
  have hH : Function.Surjective H.mulVecLin := mulVec_projectiveCheckMatrix_surjective e
  change hammingCoveringRadius (parityCheckCode H : Set (Fin n → F)) = 1
  apply le_antisymm
  · change hammingCoveringRadius (parityCheckCode H : Set (Fin n → F)) ≤ ((1 : ℕ) : ℕ∞)
    refine (hammingCoveringRadius_le_iff_exists_column_sum H hH).mpr fun s => ?_
    by_cases hs : s = 0
    · exact ⟨∅, by simp, 0, by simp [hs]⟩
    · obtain ⟨j, c, hc⟩ := hrepr s hs
      refine ⟨{j}, by simp, fun _ => c, ?_⟩
      rw [Finset.sum_singleton]
      exact hc
  · by_contra! hlt
    have hzero : hammingCoveringRadius (parityCheckCode H : Set (Fin n → F)) ≤ ((0 : ℕ) : ℕ∞) :=
      le_of_not_gt fun h => (not_le_of_gt hlt) (ENat.natCast_add_one_le_iff.mpr h)
    let s : Fin k → F := fun _ => 1
    obtain ⟨J, hJ, a, ha⟩ := (hammingCoveringRadius_le_iff_exists_column_sum H hH).mp hzero s
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
    simp only [hJ0, Finset.sum_empty] at ha
    exact zero_ne_one (congrFun ha ⟨0, hk⟩)

/-- A code with minimum distance greater than `r` that is maximal for this
distance constraint has covering radius at most `r`. -/
theorem hammingCoveringRadius_le_of_maximal {ι A : Type*} [Fintype ι] [DecidableEq A]
    {C : Set (ι → A)} {r : ℕ} (hC : (r : ℕ∞) < minDist C)
    (hmax : ∀ y ∉ C, minDist (insert y C) ≤ r) :
    hammingCoveringRadius C ≤ r := by
  refine hammingCoveringRadius_le_iff.mpr fun y => ?_
  by_cases hy : y ∈ C
  · exact ⟨y, hy, (hammingDist_self y).symm ▸ Nat.zero_le r⟩
  by_contra! hfar
  have hsep : (C.Pairwise fun x z => r < hammingDist x z) := natCast_lt_minDist_iff.mp hC
  have hins := hsep.insert (a := y) fun x hx _ => ⟨hfar x hx, hammingDist_comm y x ▸ hfar x hx⟩
  exact (not_lt_of_ge (hmax y hy)) (natCast_lt_minDist_iff.mpr hins)

/-- If appending every possible parity-check column drops the minimum distance
from at least `r + 2` to at most `r + 1`, then radius `r` covers the code.
This is the column-extension criterion of [Roth2006], Problem 4.13(8), p. 123. -/
theorem hammingCoveringRadius_le_of_append_column
    {ι κ F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (H : Matrix κ ι F) {r : ℕ}
    (hd : ((r + 1 : ℕ) : ℕ∞) < minDist (parityCheckCode H : Set (ι → F)))
    (happend : ∀ s : κ → F,
      minDist (parityCheckCode (H.fromCols (Matrix.of fun j (_ : Unit) => s j)) :
        Set (ι ⊕ Unit → F)) ≤ ((r + 1 : ℕ) : ℕ∞)) :
    hammingCoveringRadius (parityCheckCode H : Set (ι → F)) ≤ r := by
  have hσ (x y : ι → F) : H.mulVecLin x = H.mulVecLin y ↔ x - y ∈ parityCheckCode H := by
    exact (LinearMap.sub_mem_ker_iff (f := H.mulVecLin) (x := x) (y := y)).symm
  refine (hammingCoveringRadius_le_iff_exists_error hσ).mpr fun s _ => ?_
  let K := H.fromCols (Matrix.of fun j (_ : Unit) => s j)
  have hfail := not_lt_of_ge (happend s)
  rw [lt_minDist_parityCheckCode_iff K] at hfail
  push Not at hfail
  obtain ⟨w, hw, hKw, hwt⟩ := hfail
  let x : ι → F := w ∘ Sum.inl
  let a : F := w (Sum.inr ())
  have hker : H.mulVecLin x + a • s = 0 := by
    have hcolumn :
        (Matrix.of fun j (_ : Unit) => s j) *ᵥ (w ∘ Sum.inr) = a • s := by
      ext j
      simp [a, Matrix.mulVec, dotProduct, mul_comm]
    dsimp only [K] at hKw
    rw [Matrix.fromCols_mulVec, hcolumn] at hKw
    exact hKw
  have ha : a ≠ 0 := by
    intro ha0
    have hx : x ≠ 0 := by
      intro hx0
      apply hw
      funext j
      rcases j with j | ⟨⟩
      · exact congrFun hx0 j
      · exact ha0
    have hn : hammingNorm x ≤ r + 1 := by
      have h := hammingNorm_sum_type w
      change hammingNorm w = hammingNorm x + _ at h
      omega
    have hHx : H *ᵥ x = 0 := by
      simpa only [ha0, zero_smul, add_zero, Matrix.mulVecLin_apply] using hker
    exact (not_lt_of_ge hn) ((lt_minDist_parityCheckCode_iff H).mp hd x hx hHx)
  have hnorm : hammingNorm x ≤ r := by
    rw [hammingNorm_sum_type] at hwt
    have hlast : hammingNorm (w ∘ (Sum.inr : Unit → ι ⊕ Unit)) = 1 := by
      unfold hammingNorm
      rw [Finset.filter_eq_self.mpr (fun j _ => by cases j; exact ha), Finset.card_univ]
      rfl
    change hammingNorm x + hammingNorm (w ∘ (Sum.inr : Unit → ι ⊕ Unit)) ≤ r + 1 at hwt
    rw [hlast] at hwt
    omega
  refine ⟨(-a⁻¹) • x, ?_, hammingNorm_smul_le_hammingNorm.trans hnorm⟩
  rw [map_smul, eq_neg_iff_add_eq_zero.mpr hker, smul_neg, neg_smul, neg_neg, smul_smul,
    inv_mul_cancel₀ ha, one_smul]

end Cslib.Code
