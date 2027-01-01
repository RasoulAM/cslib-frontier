/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ZMod.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Support counting for majority-w blocks
-/

@[expose] public section

open Finset

/-! Count degree-t supports with at most w coordinates per block.
For each newly forbidden set of w + 1 coordinates, swap it for positions in w + 1
fresh blocks, then double count the resulting relation. -/
namespace Cslib.Logic.PL.CoupledFlow.Majority
noncomputable section
open Classical in
/-- Number of copies of each original variable in the majority-`w` lift: `2 * w + 1`. -/
abbrev bits (w : ℕ) := 2 * w + 1

open Classical in
/-- Cost of forbidding every internal set of size w+1. -/
def loss (w : ℕ) := (bits w).choose (w + 1) * 2^(w + 1)
open Classical in
/-- The ratio `t ^ (w + 1) / N ^ w` that controls the counting loss for `t`-element
supports over `N` blocks. -/
def mass (w N t : ℕ) : ℝ := (t:ℝ)^(w + 1) / (N:ℝ)^w
open Classical in
/-- Lifted variables: `(i, j)` is copy `j` of original variable `i`. -/
abbrev Raw (w : ℕ) (I : Type) := I × Fin (bits w)
open Classical in
/-- An assignment to the lifted variables. -/
abbrev Word (w : ℕ) (I : Type) := Raw w I → Bool
open Classical in
/-- The two-element field of the depth-four results. -/
abbrev K₂ := ZMod 2
variable {w : ℕ} {I : Type} [Fintype I] {t : ℕ}
open Classical in
/-- The copies of block `i` that lie in `S`. -/
def fiber (S : Finset (Raw w I)) (i : I) := univ.filter fun j => (i,j) ∈ S
open Classical in
/-- `S` contains at most `w` of the `2 * w + 1` copies of each block, so the copies
outside `S` fix every majority. -/
def Good (S : Finset (Raw w I)) := ∀ i, #(fiber S i) ≤ w
open Classical in
/-- The `t`-element sets of lifted variables that are `Good`. -/
def supports (w : ℕ) (I : Type) [Fintype I] (t : ℕ) :=
  (univ.powersetCard t).filter fun S : Finset (Raw w I) => Good S
open Classical in
private def obstructions (w : ℕ) (I : Type) [Fintype I] :=
  (univ : Finset I) ×ˢ ((univ : Finset (Fin (bits w))).powersetCard (w + 1))
open Classical in
private def family (t : ℕ) (B : Finset (I × Finset (Fin (bits w)))) :=
  (univ.powersetCard t).filter fun S : Finset (Raw w I) =>
    ∀ q ∈ B, ¬ q.2 ⊆ fiber S q.1
open Classical in
private theorem all_obstructions (I : Type) [Fintype I] (t : ℕ) :
    family t (obstructions w I) = supports w I t := by
  ext S
  simp only [family,supports,mem_filter]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h i
    by_contra! big
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show (w + 1) ≤ #(fiber S i) from big)
    exact h (i, T) (mem_product.mpr
      ⟨mem_univ _, mem_powersetCard.mpr ⟨subset_univ _, sz⟩⟩) sub
  · intro h q hq sub
    have le := (card_le_card sub).trans (h q.1)
    have sz := (mem_powersetCard.mp (mem_product.mp hq).2).2
    omega
open Classical in
private def blockSet (q : I × Finset (Fin (bits w))) : Finset (Raw w I) := q.2.image (Prod.mk q.1)
open Classical in
private theorem block_size {q : I × Finset (Fin (bits w))} (hq : q ∈ obstructions w I) :
    #(blockSet q) = (w + 1) := by
  rw [blockSet,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  exact (mem_powersetCard.mp (mem_product.mp hq).2).2

omit [Fintype I] in
open Classical in
private theorem forbidden (q : I × Finset (Fin (bits w))) (S : Finset (Raw w I)) :
    q.2 ⊆ fiber S q.1 ↔ blockSet q ⊆ S := by
  simp [fiber,blockSet,Finset.subset_iff]
open Classical in
private theorem member_size {B : Finset (I × Finset (Fin (bits w)))} {S : Finset (Raw w I)}
    (h : S ∈ family t B) : #S = t := (mem_powersetCard.mp (mem_filter.mp h).1).2
open Classical in
private def fill (S : Finset (Raw w I)) (U : Finset I) :=
  S ∪ U.image (fun i => (i, (0 : Fin (bits w))))
open Classical in
private theorem fill_disjoint {S X : Finset (Raw w I)} {U : Finset I} (sub : S ⊆ X)
    (free : U ⊆ univ \ X.image Prod.fst) :
    Disjoint S (U.image fun i => (i, (0 : Fin (bits w)))) := by
  refine disjoint_left.mpr fun a ha hu => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  exact (mem_sdiff.mp (free hi)).2 (mem_image.mpr ⟨_, sub ha, rfl⟩)
open Classical in
private theorem replacement (hw : 0 < w)
    {B : Finset (I × Finset (Fin (bits w)))} {q : I × Finset (Fin (bits w))}
    (hb : B ⊆ obstructions w I) (hq : q ∈ obstructions w I)
    {X : Finset (Raw w I)} (hx : X ∈ family t B) (bad : blockSet q ⊆ X)
    {U : Finset I} (hu : U ∈ (univ \ X.image Prod.fst).powersetCard (w + 1)) :
    fill (X \ blockSet q) U ∈ family t (insert q B) := by
  obtain ⟨free,sz⟩ := mem_powersetCard.mp hu
  have unused (i) (hi : i ∈ U) (j) (h : (i,j) ∈ X) : False :=
    (mem_sdiff.mp (free hi)).2 (mem_image.mpr ⟨_,h,rfl⟩)
  apply mem_filter.mpr
  constructor
  · refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    have dis := fill_disjoint (S := X \ blockSet q) sdiff_subset free
    have t3 := card_le_card bad
    rw [fill,card_union_of_disjoint dis,card_sdiff_of_subset bad,
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),sz]
    have := block_size hq
    have := member_size hx
    omega
  · intro p hp has
    have pc := block_size ((insert_subset hq hb) hp)
    rw [forbidden] at has
    by_cases h : p.1 ∈ U
    · have sub : blockSet p ⊆ {(p.1, (0 : Fin (bits w)))} := by
        intro a ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        rcases mem_union.mp (has ha) with old | new
        · exact (unused _ h j (mem_sdiff.mp old).1).elim
        obtain ⟨i,_,e⟩ := mem_image.mp new
        exact mem_singleton.mpr (Prod.ext rfl (Prod.mk.inj e).2.symm)
      have := card_le_card sub
      rw [card_singleton] at this
      omega
    have sub : blockSet p ⊆ X \ blockSet q := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      rcases mem_union.mp (has ha) with old | new
      · exact old
      obtain ⟨i,hi,e⟩ := mem_image.mp new
      exact (h ((Prod.mk.inj e).1 ▸ hi)).elim
    rcases mem_insert.mp hp with rfl | old
    · obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < #(blockSet p))
      exact (mem_sdiff.mp (sub ha)).2 ha
    exact (mem_filter.mp hx).2 p old ((forbidden p X).mpr (sub.trans sdiff_subset))
open Classical in
private theorem one_obstruction (hw : 0 < w)
    {B : Finset (I × Finset (Fin (bits w)))} {q : I × Finset (Fin (bits w))}
    (hb : B ⊆ obstructions w I) (hq : q ∈ obstructions w I) (t : ℕ) :
    #(family t B \ family t (insert q B)) * (Fintype.card I - t).choose (w + 1) ≤
      #(family t (insert q B)) * t.choose (w + 1) := by
  let R (X Y : Finset (Raw w I)) := X \ blockSet q ⊆ Y
  have bad (X) (hx : X ∈ family t B \ family t (insert q B)) : blockSet q ⊆ X := by
    rcases mem_sdiff.mp hx with ⟨h,ne⟩
    by_contra miss
    apply ne
    refine mem_filter.mpr ⟨(mem_filter.mp h).1,?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl | old
    · exact mt (forbidden _ _).mp miss
    exact (mem_filter.mp h).2 p old
  apply card_mul_le_card_mul R
  · intro X hx
    let W := (univ : Finset I) \ X.image Prod.fst
    have le : Fintype.card I - t ≤ #W := by
      rw [show W = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
      exact Nat.sub_le_sub_left (card_image_le.trans (member_size (mem_sdiff.mp hx).1).le) _
    refine (Nat.choose_le_choose (w + 1) le).trans ?_
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fill (X \ blockSet q))
    · intro U hu
      exact mem_filter.mpr
        ⟨replacement hw hb hq (mem_sdiff.mp hx).1 (bad X hx) hu, subset_union_left⟩
    · intro A ha C hc h
      have e := congrArg (· \ (X \ blockSet q)) h
      have dis (U) (hu : U ∈ W.powersetCard (w + 1)) :=
        fill_disjoint (S := X \ blockSet q) sdiff_subset (mem_powersetCard.mp hu).1
      simp only [fill, union_sdiff_cancel_left (dis A ha), union_sdiff_cancel_left (dis C hc)] at e
      exact image_injective (fun _ _ k => (Prod.mk.inj k).1) e
  · intro Y hy
    by_cases large : (w + 1) ≤ t
    · have eq : #(Y.powersetCard (t-(w + 1))) = t.choose (w + 1) := by
        rw [card_powersetCard,member_size hy,Nat.choose_symm large]
      rw [← eq]
      apply card_le_card_of_injOn (fun X => X \ blockSet q)
      · intro X hx
        obtain ⟨h,r⟩ := mem_filter.mp hx
        exact mem_powersetCard.mpr ⟨r,by
          rw [card_sdiff_of_subset (bad _ h),block_size hq,member_size (mem_sdiff.mp h).1]⟩
      · intro X hx Z hz h
        have eq := congrArg (· ∪ blockSet q) h
        simpa only [sdiff_union_of_subset (bad X (mem_filter.mp hx).1),
          sdiff_union_of_subset (bad Z (mem_filter.mp hz).1)] using eq
    · apply (card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)).le.trans (Nat.zero_le _)
      intro X hx
      have h := (mem_filter.mp hx).1
      have := card_le_card (bad X h)
      rw [block_size hq,member_size (mem_sdiff.mp h).1] at this
      omega
open Classical in
private theorem ratio (N t : ℕ) (large : w + 1 ≤ t) (hn : 4 * t ≤ N) :
    (N : ℝ) ^ (w + 1) * (t.choose (w + 1) : ℝ) ≤
      2 ^ (w + 1) * (t : ℝ) ^ (w + 1) * ((N - t).choose (w + 1) : ℝ) := by
  have e : N^(w + 1) * t.choose (w + 1) ≤ 2^(w + 1) * t^(w + 1) * (N-t).choose (w + 1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (w + 1))
    have power : N^(w + 1) ≤ 2^(w + 1) * (N-t).descFactorial (w + 1) := by
      calc
        _ ≤ (2 * (N-t+1-(w + 1)))^(w + 1) := Nat.pow_le_pow_left (by omega) _
        _ = 2^(w + 1) * (N-t+1-(w + 1))^(w + 1) := by rw [mul_pow]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial (N-t) (w + 1))
    calc
      _ = N ^ (w + 1) * t.descFactorial (w + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (2^(w + 1) * (N-t).descFactorial (w + 1)) * t^(w + 1) :=
        Nat.mul_le_mul power (Nat.descFactorial_le_pow _ _)
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  exact_mod_cast e
open Classical in
private theorem step (hw : 0 < w)
    {B : Finset (I × Finset (Fin (bits w)))} {q : I × Finset (Fin (bits w))}
    (hb : B ⊆ obstructions w I) (hq : q ∈ obstructions w I)
    (ht : 0 < t) (hn : 4 * t ≤ Fintype.card I) :
    (#(family t B) : ℝ) ≤ #(family t (insert q B)) *
      Real.exp (2^(w + 1) * (t:ℝ)^(w + 1) / (Fintype.card I : ℝ)^(w + 1)) := by
  by_cases large : w + 1 ≤ t
  swap
  · have sub : family t B ⊆ family t (insert q B) := by
      intro S h
      refine mem_filter.mpr ⟨(mem_filter.mp h).1,fun p hp bad => ?_⟩
      have le := card_le_card ((forbidden p S).mp bad)
      rw [block_size ((insert_subset hq hb) hp),member_size h] at le
      exact large le
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  let N := Fintype.card I
  let Y := family t (insert q B)
  let X := family t B \ Y
  have sub : Y ⊆ family t B := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,fun p hp => (mem_filter.mp h).2 p (mem_insert_of_mem hp)⟩
  have split : #X + #Y = #(family t B) :=
    by rw [show X = _ from rfl,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
  have np : 0 < N := by unfold N; omega
  have pos : 0 < (N-t).choose (w + 1) := Nat.choose_pos (by unfold N; omega)
  have sw : (#X:ℝ) * ((N-t).choose (w + 1) : ℝ) ≤ #Y * (t.choose (w + 1) : ℝ) := by
    exact_mod_cast one_obstruction hw hb hq t
  have bound : (#X:ℝ) ≤ #Y * (2^(w + 1) * (t:ℝ)^(w + 1) / (N:ℝ)^(w + 1)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by exact_mod_cast pos : (0:ℝ) < (N-t).choose (w + 1))
    calc
      _ = (N:ℝ)^(w + 1) * (#X * ((N-t).choose (w + 1) : ℝ)) := by ring
      _ ≤ (N:ℝ)^(w + 1) * (#Y * (t.choose (w + 1) : ℝ)) := by gcongr
      _ = (#Y : ℝ) * ((N:ℝ)^(w + 1) * t.choose (w + 1)) := by ring
      _ ≤ _ := by
        rw [mul_assoc (#Y : ℝ)]
        exact mul_le_mul_of_nonneg_left (ratio N t large hn) (by positivity)
  rw [← split, Nat.cast_add]
  refine le_trans (add_le_add_left bound (#Y : ℝ)) ?_
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (2 ^ (w + 1) * (t : ℝ) ^ (w + 1) / (N : ℝ) ^ (w + 1)))
    (Nat.cast_nonneg (α := ℝ) #Y)
  rwa [mul_add,mul_one] at h

open Classical in
/-- The good supports comprise at least exp(−loss(w) t^(w+1)/N^w)
of the entire degree-t layer. The statement also covers t ≤ w. -/
theorem count_supports (hw : 0 < w) (I : Type) [Fintype I]
    (hn : 4 * t ≤ Fintype.card I) :
    (((bits w * Fintype.card I).choose t : ℕ) : ℝ) ≤
      #(supports w I t) * Real.exp (loss w * mass w (Fintype.card I) t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have mem : (∅ : Finset (Raw w I)) ∈ supports w I 0 := by simp [supports, Good, fiber]
    have one : (1 : ℝ) ≤ #(supports w I 0) := by exact_mod_cast card_pos.mpr ⟨_, mem⟩
    simpa [mass] using one
  let a := 2^(w + 1) * (t:ℝ)^(w + 1) / (Fintype.card I : ℝ)^(w + 1)
  have all (B : Finset (I × Finset (Fin (bits w)))) (hb : B ⊆ obstructions w I) :
      (#(family (I := I) (w := w) t ∅) : ℝ) ≤ #(family t B) * Real.exp ((#B : ℝ) * a) := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert q B h ih =>
      have s := insert_subset_iff.mp hb
      refine (ih s.2).trans ?_
      rw [card_insert_of_notMem h, Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,Real.exp_add,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (step hw s.2 s.1 ht hn) (Real.exp_pos _).le
  have res := all (obstructions w I) Subset.rfl
  have eq : #(family (I := I) (w := w) t ∅) = (bits w * Fintype.card I).choose t := by
    simp [family,Raw,Nat.mul_comm]
  have tr : #(obstructions w I) = Fintype.card I * (bits w).choose (w + 1) := by
    rw [obstructions,card_product,card_univ,card_powersetCard,card_univ,Fintype.card_fin]
  have np : 0 < Fintype.card I := by omega
  have e : ((#(obstructions w I):ℝ) * a) = loss w * mass w (Fintype.card I) t := by
    unfold a loss mass
    rw [tr]
    push_cast
    rw [pow_succ (Fintype.card I : ℝ)]
    field_simp
  rwa [eq,all_obstructions,e] at res

end
end Cslib.Logic.PL.CoupledFlow.Majority
