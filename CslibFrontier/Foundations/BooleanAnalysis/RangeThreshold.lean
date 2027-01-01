/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Data.Fintype.UpdateInduction

/-!
# Thresholds recognized by bounded-range polynomials

For a nonconstant increasing threshold, discard irrelevant coordinates.
A pivotal pair at the least weight yields a minimal winning set and a
minimal blocking set. Their sizes add to the number of coordinates plus one.
One application is to the switched index gadget in mixed proof systems.
When restricting to one free bit per block, a polynomial supported on
few blocks per monomial becomes low degree. This result bounds the
remaining pivotal bits if its nonzero set is an increasing threshold.

## Main results

* `card_le_of_threshold_nonzero` bounds this sum by `(k+1)d` when the nonzero
  test of a degree-`d` polynomial realizes the threshold and takes its
  nonzero values from a list of size `k`. The field is arbitrary.

## References

This argument uses Boolean Möbius inversion as formalized in
`CslibFrontier.Foundations.BooleanAnalysis.Mobius`.
-/

namespace Cslib.BitString

open Finset
variable {ι K : Type} [DecidableEq ι] [Field K] {d : ℕ}

private theorem first_nonzero {p : (ι → Bool) → K} (hp : p ∈ lowDegree K ι d)
    (U : Finset ι) (nz : p (fun i => decide (i ∈ U)) ≠ 0)
    (hz : ∀ S ⊂ U, p (fun i => decide (i ∈ S)) = 0) : #U ≤ d := by
  by_contra! h
  have eq := subsetMobius_eq_zero_of_mem_lowDegree hp h
  unfold subsetMobius at eq
  rw [sum_eq_single U] at eq
  · exact nz (by simpa using eq)
  · intro S hs ne
    simp only [hz S (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, ne⟩), smul_zero]
  · simp

omit [DecidableEq ι] in
private theorem lost_weight (w : ι → ℤ) (pos : ∀ i, 0 ≤ w i) (i : ι)
    (least : ∀ j, w i ≤ w j) {S T : Finset ι} (sub : S ⊂ T) :
    (∑ j ∈ S, w j) + w i ≤ ∑ j ∈ T, w j := by
  classical
  obtain ⟨j, hj, hj'⟩ := exists_of_ssubset sub
  calc
    _ ≤ (∑ k ∈ S, w k) + w j := add_le_add_right (least _) _
    _ = ∑ k ∈ insert j S, w k := by rw [sum_insert hj', add_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (insert_subset hj sub.1) (fun k _ _ => pos k)

variable [Fintype ι]

private theorem opposite {p : (ι → Bool) → K} (hp : p ∈ lowDegree K ι d)
    (A : Finset K) (values : ∀ x, p x ≠ 0 → p x ∈ A) :
    ∃ q ∈ lowDegree K ι (#A * d), ∀ S : Finset ι,
      q (fun i => decide (i ∈ S)) ≠ 0 ↔ p (fun i => decide (i ∈ Sᶜ)) = 0 := by
  let f (c : K) := (1 : (ι → Bool) → K) - c⁻¹ • p
  refine ⟨_, comp_not_mem_lowDegree (prod_mem_lowDegree A (f := f) (a := d)
    (fun c _ => one_sub_mem_lowDegree (Submodule.smul_mem _ _ hp))), fun S => ?_⟩
  let x (i : ι) := decide (i ∈ Sᶜ)
  have he : (fun i => !decide (i ∈ S)) = x := by ext i; simp [x]
  rw [he]
  change (∏ i ∈ A, f i) x ≠ 0 ↔ p x = 0
  simp only [Finset.prod_apply]
  by_cases h : p x = 0
  · simp [f, h]
  · have eq := prod_eq_zero (s := A) (f := fun c => f c x) (values x h) (by simp [f, h])
    exact iff_of_false (fun ne => ne eq) h

/-- All coordinates must be pivotal in the increasing orientation. If the
threshold predicate is exactly the nonzero set of a low-degree function with
few nonzero values, the number of such coordinates is bounded. -/
public theorem card_le_of_threshold_nonzero [Nonempty ι]
    {p : (ι → Bool) → K} (hp : p ∈ lowDegree K ι d)
    (A : Finset K) (values : ∀ x, p x ≠ 0 → p x ∈ A)
    (w : ι → ℤ) (b : ℤ)
    (rep : ∀ S : Finset ι, p (fun j => decide (j ∈ S)) ≠ 0 ↔ b ≤ ∑ j ∈ S, w j)
    (piv : ∀ i, ∃ S : Finset ι, i ∉ S ∧ (∑ j ∈ S, w j) < b ∧
      b ≤ (∑ j ∈ S, w j) + w i) :
    Fintype.card ι + 1 ≤ (#A + 1) * d := by
  have pos (i : ι) : 0 ≤ w i := by
    obtain ⟨_, _, h, e⟩ := piv i
    omega
  obtain ⟨i, _, hi⟩ := exists_min_image univ w univ_nonempty
  have drop {S T : Finset ι} (h : S ⊂ T) := lost_weight w pos i (fun j => hi j (mem_univ _)) h
  obtain ⟨U, hu, lo, up⟩ := piv i
  have a : #(insert i U) ≤ d := by
    refine first_nonzero hp _ ((rep _).mpr (by rw [sum_insert hu, add_comm]; exact up))
      (fun S sub => not_ne_iff.mp fun h => ?_)
    have le := drop sub
    rw [sum_insert hu] at le
    have := (rep S).mp h
    omega
  obtain ⟨q, hq, dual⟩ := opposite hp A values
  have c : #Uᶜ ≤ #A * d := by
    refine first_nonzero hq _ ((dual _).mpr ?_) (fun S sub => not_ne_iff.mp fun h => ?_)
    · rw [compl_compl]
      exact not_ne_iff.mp fun h => lo.not_ge ((rep U).mp h)
    · apply (rep Sᶜ).mpr _ ((dual S).mp h)
      have le := drop sub
      have := sum_add_sum_compl U w
      have := sum_add_sum_compl S w
      omega
  rw [card_insert_of_notMem hu] at a
  rw [Nat.add_mul, one_mul]
  have := card_add_card_compl U
  omega

/-! ## Thresholds on products of finite alphabets -/

variable {B : Type}

private def score (w : ι → B → ℤ) (x : ι → B) := ∑ i, w i (x i)

omit [DecidableEq ι] in
private theorem few_drops (w : ι → B → ℤ) (b : ℤ)
    (p : (ι → B) → K)
    (low : ∀ v : ι → Bool → B, (fun x => p (fun i => v i (x i))) ∈ lowDegree K ι d)
    (rep : ∀ x, p x ≠ 0 ↔ b ≤ score w x)
    (x : ι → B) (win : b ≤ score w x)
    (U : Finset ι) (drop : ∀ i ∈ U, ∃ y, score w x - w i (x i) + w i y < b) :
    #U ≤ d := by
  classical
  have ex (i : ι) : ∃ y, i ∈ U → score w x - w i (x i) + w i y < b := by
    by_cases h : i ∈ U
    · exact (drop i h).imp (fun _ e _ => e)
    · exact ⟨x i, fun hi => (h hi).elim⟩
  choose y hy using ex
  let v (i : ι) (a : Bool) := if i ∈ U ∧ a = false then y i else x i
  refine first_nonzero (low v) U ?_ ?_
  · apply (rep _).mpr
    simpa [v] using win
  intro S hs
  obtain ⟨j, hj, hj'⟩ := exists_of_ssubset hs
  let z (i : ι) := v i (decide (i ∈ S))
  have le : ∑ i ∈ univ.erase j, w i (z i) ≤ ∑ i ∈ univ.erase j, w i (x i) := by
    apply sum_le_sum
    intro i _
    unfold z v
    split
    · rename_i h
      have := hy i h.1
      omega
    · exact le_rfl
  change p z = 0
  apply not_ne_iff.mp
  intro nz
  have e : z j = y j := by simp [z, v, hj, hj']
  have h := (rep z).mp nz
  have bad := hy j hj
  unfold score at bad h
  rw [← add_sum_erase _ _ (mem_univ j), e] at h
  rw [← add_sum_erase _ _ (mem_univ j)] at bad
  omega

omit [DecidableEq ι] in
private theorem score_change (w : ι → B → ℤ) (x y : ι → B) (i : ι)
    (h : ∀ j, j ≠ i → x j = y j) :
    score w x - score w y = w i (x i) - w i (y i) := by
  unfold score
  rw [← sum_sub_distrib, sum_eq_single i]
  · intro j _ hj
    rw [h _ hj, sub_self]
  · simp

omit [DecidableEq ι] [Fintype ι] in
private theorem depends [Finite ι] {P : (ι → B) → Prop} {U : Finset ι}
    (one : ∀ i, ∀ x y, (∀ j, j ≠ i → x j = y j) → P x → ¬ P y → i ∈ U)
    (x y : ι → B) (eq : ∀ i ∈ U, x i = y i) : P x ↔ P y := by
  classical
  refine Cslib.ForMathlib.Function.update_induction (P := fun z => P x ↔ P z) Iff.rfl ?_
  intro z _ hz i hx hy
  have out : i ∉ U := fun hi => hy (hx.trans (eq i hi))
  have off (j) (hj : j ≠ i) : z j = Function.update z i (y i) j := by simp [hj]
  exact hz.trans ⟨fun a => Classical.byContradiction fun b => out (one i _ _ off a b),
    fun a => Classical.byContradiction fun b => out (one i _ _ (fun j hj => (off j hj).symm) a b)⟩

omit [DecidableEq ι] in
private theorem few_coordinates [Finite B] (w : ι → B → ℤ) (b : ℤ)
    (lo hi : ℕ)
    (drops : ∀ x, b ≤ score w x →
      ∀ U : Finset ι, (∀ i ∈ U, ∃ y, score w x - w i (x i) + w i y < b) → #U ≤ lo)
    (rises : ∀ x, score w x < b →
      ∀ U : Finset ι, (∀ i ∈ U, ∃ y, b ≤ score w x - w i (x i) + w i y) → #U ≤ hi) :
    ∃ U : Finset ι, #U ≤ lo + hi ∧ ∀ x y, (∀ i ∈ U, x i = y i) →
      (b ≤ score w x ↔ b ≤ score w y) := by
  classical
  let _ := Fintype.ofFinite B
  let E := univ.filter (fun z : (ι → B) × (ι → B) =>
    b ≤ score w z.1 ∧ score w z.2 < b ∧ ∃ i, ∀ j, j ≠ i → z.1 j = z.2 j)
  by_cases hn : E.Nonempty
  case neg =>
    refine ⟨∅, by simp, depends ?_⟩
    exact fun i x y h hx hy => (hn ⟨(x, y), mem_filter.mpr
      ⟨mem_univ _, hx, lt_of_not_ge hy, i, h⟩⟩).elim
  obtain ⟨⟨x, y⟩, hxy, best⟩ := exists_min_image E
    (fun z => score w z.1 - score w z.2) hn
  obtain ⟨hx, hy, i, agree⟩ := (mem_filter.mp hxy).2
  let U := univ.filter fun j => ∃ a, score w x - w j (x j) + w j a < b
  let V := univ.filter fun j => ∃ a, b ≤ score w y - w j (y j) + w j a
  refine ⟨U ∪ V, (card_union_le _ _).trans (Nat.add_le_add
    (drops _ hx _ (fun j h => (mem_filter.mp h).2))
    (rises _ hy _ (fun j h => (mem_filter.mp h).2))), depends ?_⟩
  intro j u v same hu hv
  have ge : score w x - score w y ≤ score w u - score w v :=
    best (u, v) (mem_filter.mpr ⟨mem_univ _, hu, lt_of_not_ge hv, j, same⟩)
  rw [score_change w u v j same] at ge
  change b ≤ score w x at hx
  change score w y < b at hy
  by_cases h : j = i
  · subst j
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, y i, ?_⟩)
    have := score_change w x y i agree
    omega
  by_cases l : score w x - w j (x j) + w j (v j) < b
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, _, l⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, u j, ?_⟩)
  rw [show x j = y j from agree _ h] at l
  omega
omit [DecidableEq ι] in
/-- On a product of finite alphabets an additive integer threshold depends on
at most `(k+1)d` blocks if its violation is the nonzero test of a function
with at most `k` nonzero values and degree `d` on every two-point restriction.
Weights may have either sign. No pivotality assumption is needed. -/
public theorem threshold_blocks [Finite B] (w : ι → B → ℤ) (b : ℤ)
    (p : (ι → B) → K)
    (low : ∀ v : ι → Bool → B, (fun x => p (fun i => v i (x i))) ∈ lowDegree K ι d)
    (A : Finset K) (values : ∀ x, p x ≠ 0 → p x ∈ A)
    (rep : ∀ x, p x ≠ 0 ↔ b ≤ ∑ i, w i (x i)) :
    ∃ U : Finset ι, #U ≤ (#A + 1) * d ∧ ∀ x y, (∀ i ∈ U, x i = y i) →
      (p x ≠ 0 ↔ p y ≠ 0) := by
  let q (x : ι → B) := ∏ a ∈ A, (1 - a⁻¹ * p x)
  have lowq (v : ι → Bool → B) :
      (fun x => q (fun i => v i (x i))) ∈ lowDegree K ι (#A * d) := by
    have e := prod_mem_lowDegree A (a := d)
      (f := fun a => 1 - a⁻¹ • (fun x => p (fun i => v i (x i))))
      (fun a _ => one_sub_mem_lowDegree (Submodule.smul_mem _ _ (low v)))
    convert e using 1
    ext x
    simp [q, Finset.prod_apply]
  let r (i : ι) (x : B) := -w i x
  have neg (x) : score r x = -score w x := by simp [score, r]
  have qr (x) : q x ≠ 0 ↔ 1 - b ≤ score r x := by
    rw [neg]
    have h : p x ≠ 0 ↔ b ≤ score w x := rep x
    by_cases hz : p x = 0
    · simp [q, hz] at h ⊢
      omega
    · have eq : q x = 0 := prod_eq_zero (values x hz) (by simp [hz])
      have := h.mp hz
      simp only [eq, ne_eq, not_true_eq_false, false_iff]
      omega
  have rise (x) (hx : score w x < b) (U : Finset ι)
      (hu : ∀ i ∈ U, ∃ y, b ≤ score w x - w i (x i) + w i y) : #U ≤ #A * d := by
    apply few_drops r (1-b) q lowq qr x (by rw [neg]; omega)
    intro i hi
    obtain ⟨y, hy⟩ := hu i hi
    refine ⟨y, ?_⟩
    rw [neg]
    unfold r
    omega
  obtain ⟨U, hu, eq⟩ := few_coordinates w b d (#A*d) (few_drops w b p low rep) rise
  refine ⟨U, by rw [Nat.add_mul, one_mul, Nat.add_comm]; exact hu, ?_⟩
  exact fun x y h => (rep x).trans ((eq x y h).trans (rep y).symm)

end Cslib.BitString
