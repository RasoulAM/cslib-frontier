/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaPiSize
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Count
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Quotient rank lower bounds for majority-w lifts
-/

@[expose] public section

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC Cslib.Logic.PL.SemanticPC
open Finset Module

/-! Squarefree monomials that use at most w coordinates per block
remain linearly independent modulo bounded-degree consequence. -/

namespace Cslib.Logic.PL.CoupledFlow.Majority
noncomputable section

variable {w : ℕ} {I : Type} {t D : ℕ}
open Classical in
/-- Majority decoding: block `i` takes the majority value of its `2 * w + 1` copies. -/
def decode (x : Word w I) (i : I) := majority (bits w) (fun j => x (i,j))

open Classical in
/-- The majority output is fixed even when `w` coordinates are arbitrary. -/
theorem maj_robust (E : Finset (Fin (bits w))) (he : #E ≤ w)
    (x : Fin (bits w) → Bool) (b : Bool) (agree : ∀ j ∉ E, x j = b) :
    majority (bits w) x = b := by
  by_contra h
  unfold bits at h
  rw [majority_eq_strictMajority] at h
  have hbad := le_card_ne_of_strictMajority_ne h
  have hsub : #{i : Fin (2 * w + 1) | x i ≠ b} ≤ #E := card_le_card fun j hj => by
    by_contra miss
    exact (mem_filter.mp hj).2 (agree j miss)
  omega
open Classical in
theorem maj_free (hw : 0 < w) (u : Fin (bits w)) (a b : Bool) :
    majority (bits w) (fun j => if j = u then a else b) = b :=
  maj_robust {u} (by rw [card_singleton]; exact hw) _ _ (by simp)
open Classical in
theorem maj_const (b : Bool) : majority (bits w) (fun _ => b) = b :=
  maj_robust ∅ (by simp) _ _ (by simp)

open Classical in
/-- The selected coordinates read a constant; the rest of each free
block copy the base bit. -/
def pick (S T : Finset (Raw w I)) (x : I → Bool) (v : Raw w I) :=
  if v ∈ S then decide (v ∈ T) else x v.1
open Classical in
theorem decode_pick {S : Finset (Raw w I)} (h : Good S) (T : Finset (Raw w I))
    (x : I → Bool) : decode (pick S T x) = x := by
  funext i
  apply maj_robust (fiber S i) (h i)
  intro j hj
  have m : (i,j) ∉ S := fun g => hj (mem_filter.mpr ⟨mem_univ _,g⟩)
  simp [pick,m]
open Classical in
private theorem pick_coord {K : Type} [Field K] (S T : Finset (Raw w I)) (v : Raw w I) :
    (fun x => bitVal K (pick S T x v)) = 0 ∨
    (fun x => bitVal K (pick S T x v)) = 1 ∨
    ∃ i, ∀ x, bitVal K (pick S T x v) = bitVal K (x i) := by
  by_cases h : v ∈ S
  · by_cases g : v ∈ T
    · exact .inr (.inl (by funext x; simp [pick,h,g]))
    · exact .inl (by funext x; simp [pick,h,g])
  · exact .inr (.inr ⟨v.1,fun x => by simp [pick,h]⟩)

open Classical in
/-- Summing over the assignments to S extracts precisely the monomial S
among the monomials of its degree. -/
private theorem extract (S U : Finset (Raw w I)) (same : #S = #U) (x : I → Bool) :
    (∑ T ∈ S.powerset, monomial K₂ U (pick S T x)) = if S = U then 1 else 0 := by
  by_cases h : S = U
  · subst U
    rw [sum_eq_single S, ite_eq_left rfl, monomial_apply]
    · exact ite_eq_left (fun j hj => by simp [pick,hj])
    · intro T ht ne
      obtain ⟨v,hs,miss⟩ := not_subset.mp (show ¬ S ⊆ T from
        fun g => ne (Subset.antisymm (mem_powerset.mp ht) g))
      rw [monomial_apply, ite_eq_right]
      exact fun yes => by simpa [pick,hs,miss] using yes v hs
    · simp
  rw [ite_eq_right h]
  obtain ⟨v,hv,miss⟩ := not_subset.mp (show ¬ S ⊆ U from
    fun g => h (eq_of_subset_of_card_le g same.ge))
  let V := S.erase v
  have split : ∑ T ∈ (insert v V).powerset, monomial K₂ U (pick S T x) =
      ∑ T ∈ V.powerset, monomial K₂ U (pick S T x) +
      ∑ T ∈ V.powerset, monomial K₂ U (pick S (insert v T) x) := by
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      intro a ha b hb hab
      have hna : v ∉ a := fun hv' => (by simp [V] : v ∉ V) (mem_powerset.mp ha hv')
      have hnb : v ∉ b := fun hv' => (by simp [V] : v ∉ V) (mem_powerset.mp hb hv')
      simpa only [Finset.erase_insert hna, Finset.erase_insert hnb] using congrArg (·.erase v) hab
    · exact Finset.disjoint_left.mpr fun t ht h' => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h'
        exact (by simp [V] : v ∉ V) (mem_powerset.mp ht (mem_insert_self v a))
  rw [show insert v V = S from insert_erase hv] at split
  rw [split, ← sum_add_distrib]
  refine sum_eq_zero fun T _ => ?_
  have eq : monomial K₂ U (pick S T x) = monomial K₂ U (pick S (insert v T) x) := by
    refine prod_congr rfl fun j hj => ?_
    have ne : j ≠ v := by rintro rfl; contradiction
    simp [pick,ne]
  rw [← eq]
  exact CharTwo.add_self_eq_zero _

variable [Fintype I]
open Classical in
/-- Index type for the `Good` supports of size `t`. -/
private abbrev Tags (w : ℕ) (I : Type) [Fintype I] (t : ℕ) := ↥(supports w I t)
open Classical in
/-- The support named by a tag. -/
private def positions (j : Tags w I t) := j.val
open Classical in
private theorem positions_card (j : Tags w I t) : #(positions j) = t :=
  (mem_powersetCard.mp (mem_filter.mp j.property).1).2
open Classical in
private theorem positions_good (j : Tags w I t) : Good (positions j) :=
  (mem_filter.mp j.property).2
open Classical in
/-- Only legal sections must pull back into the base theory. -/
def Projects (G : Set (Word w I → K₂)) (F : Set ((I → Bool) → K₂)) :=
  ∀ S : Finset (Raw w I), Good S → ∀ T, ∀ g ∈ G, (fun x => g (pick S T x)) ∈ F

open Classical in
/-- Every top-degree coefficient on a good support vanishes in a bounded-degree
consequence formed solely of such monomials. -/
private theorem annihilate {G : Set (Word w I → K₂)} {F : Set ((I → Bool) → K₂)}
    (proj : Projects G F) (hard : (1 : (I → Bool) → K₂) ∉ cubeDerivable F D)
    (c : Tags w I t → K₂)
    (rel : (∑ j, c j • monomial K₂ (positions j)) ∈ cubeDerivable G D) :
    ∀ i, c i = 0 := by
  intro i
  let S := positions i
  have zero (T) : (fun x => (∑ j, c j • monomial K₂ (positions j)) (pick S T x))
      ∈ cubeDerivable F D :=
    cubeDerivable_comp _ (pick_coord S T) (fun f hf =>
      Or.inr (proj _ (positions_good i) _ f hf)) rel
  have forced : (fun _ : I → Bool => c i) ∈ cubeDerivable F D := by
    have mem := Submodule.sum_mem (cubeDerivable F D) (t := S.powerset) (fun T _ => zero T)
    convert mem using 1
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    have eq (j : Tags w I t) : (∑ T ∈ S.powerset, c j * monomial K₂ (positions j)
        (pick S T x)) = if i = j then c j else 0 := by
      rw [← mul_sum, extract S _ ((positions_card i).trans (positions_card j).symm)]
      simp [S, positions]
    simp [eq]
  by_contra ne
  have one : c i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ne
  rw [one] at forced
  exact hard forced

open Classical in
/-- Rank of the canonical quotient pseudo-reduction on the degree-t
subspace. This version works for any axioms satisfying Projects. -/
theorem rank_lower {G : Set (Word w I → K₂)} {F : Set ((I → Bool) → K₂)}
    (proj : Projects G F) (hard : (1 : (I → Bool) → K₂) ∉ cubeDerivable F D)
    (ht : t ≤ D) :
    let R := ((cubeDerivableModulo ⊥ G D).comap (lowDegree K₂ (Raw w I) D).subtype).mkQ
    (supports w I t).card ≤ finrank K₂ (LinearMap.range
      (R ∘ₗ Submodule.inclusion (lowDegree_mono ht))) := by
  intro R
  let L := R ∘ₗ Submodule.inclusion (lowDegree_mono ht)
  let v (i : Tags w I t) : lowDegree K₂ (Raw w I) t :=
    ⟨_, monomial_mem_lowDegree (positions_card i).le⟩
  let b (i : Tags w I t) := L.rangeRestrict (v i)
  have ind : LinearIndependent K₂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply annihilate proj hard c
    have eq : L.rangeRestrict (∑ i, c i • v i) = 0 := by simpa [map_sum, b] using hc
    have q := congrArg Subtype.val eq
    change R (Submodule.inclusion (lowDegree_mono ht) (∑ i, c i • v i)) = 0 at q
    rw [show R = _ from rfl, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, cubeDerivableModulo_bot] at q
    change (↑(∑ i, c i • v i) : Word w I → K₂) ∈ cubeDerivable G D at q
    simpa [Submodule.coe_sum, v] using q
  simpa only [Tags,Fintype.card_coe] using LinearIndependent.fintype_card_le_finrank ind
open Classical in
theorem plain_rank (F : Set ((I → Bool) → K₂))
    (hard : (1 : (I → Bool) → K₂) ∉ cubeDerivable F D) (ht : t ≤ D) :
    let G := (fun f => f ∘ decode (w := w)) '' F
    let R := ((cubeDerivableModulo ⊥ G D).comap (lowDegree K₂ (Raw w I) D).subtype).mkQ
    (supports w I t).card ≤ finrank K₂ (LinearMap.range
      (R ∘ₗ Submodule.inclusion (lowDegree_mono ht))) := by
  intro G R
  refine rank_lower ?_ hard ht
  rintro S h T _ ⟨f,hf,rfl⟩
  simpa only [Function.comp_apply, decode_pick h] using hf


open Classical in
/-- Cutoff in the depth-four rank theorem and sufficient base exclusion width per unit of t. -/
def cutoff (w : ℕ) := 8 * loss w * (2 * bits w)^w
open Classical in
/-- Width budget per unit of `r`: the hybrid lower bounds assume `scale w * r ≤ d`. -/
def scale (w : ℕ) := 12 + 3 * (1 + 3 * bits w + cutoff w * w)
open Classical in
theorem scale_min (w t : ℕ) : 12 * t ≤ scale w * t :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
open Classical in
/-- Exponent of the size lower bound: the hybrid lower bounds rule out size `s` with
`2 * s < exp (rate w N r)`. -/
def rate (w N t : ℕ) : ℝ := mass w N t / (2 * (bits w:ℝ))
open Classical in
theorem rate_le_loss (w N t : ℕ) : rate w N t ≤ loss w * mass w N t := by
  have pos : 0 < loss w :=
    Nat.mul_pos (Nat.choose_pos (by unfold bits; omega)) (by positivity)
  have lo : (1:ℝ) ≤ loss w := by exact_mod_cast pos
  have hi : (1:ℝ) ≤ 2 * (bits w:ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * bits w by unfold bits; omega)
  have nonneg : 0 ≤ mass w N t := by unfold mass; positivity
  exact (div_le_self nonneg hi).trans (le_mul_of_one_le_left nonneg lo)
open Classical in
private theorem balance {c z s a : ℝ} (pos : 0 < c)
    (lo : c ≤ z * Real.exp a)
    (hi : z ≤ 2 * c * Real.exp (-(2 * a)) * s) :
    Real.exp a ≤ 2 * s := by
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 2 * c * Real.exp (-(2 * a)) * s * Real.exp a * Real.exp a :=
      mul_le_mul_of_nonneg_right
        (lo.trans (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = c*(2 * s)*(Real.exp (-(2*a))*Real.exp a*Real.exp a) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, show -(2*a)+a+a = 0 by ring,
        Real.exp_zero,mul_one]
open Classical in
/-- Every factor of every product term of the depth-four lines `π` has degree at most `w`
on the lifted cube. -/
def Bottom {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Raw w I)) : Prop :=
  ∀ j, ∀ T ∈ π j, ∀ p ∈ T, p ∈ lowDegree K₂ (Raw w I) w

open Classical in
/-- Apply Frontier's semantic depth-four size bound with bottom degree w. -/
theorem term_bound {G : Set (Word w I → K₂)} {F : Set ((I → Bool) → K₂)}
    (hw : 0 < w) (proj : Projects G F)
    (hard : (1 : (I → Bool) → K₂) ∉ cubeDerivable F D)
    {l : ℕ} (width : ∀ g ∈ G, g ∈ lowDegree K₂ (Raw w I) (3 * t * bits w))
    (size : scale w * t ≤ D) (hn : 4 * t ≤ Fintype.card I)
    (π : Fin l → SigmaPiSigmaPi (Raw w I)) (bottom : Bottom π)
    (pr : IsSemanticRefutation ((fun g => {x | g x = 0}) '' G)
      (fun j => {x | (π j).eval x = 0})) :
    Real.exp (loss w * mass w (Fintype.card I) t) ≤ 2 * (topProductTerms π).ncard := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have one : (1 : ℝ) ≤ (topProductTerms π).ncard := by
      exact_mod_cast one_le_ncard_topProductTerms pr
    simp only [mass, Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div, mul_zero, Real.exp_zero]
    linarith
  have budget : 3 * (t + max (3 * t * bits w) (cutoff w*t*w)) ≤ D := by
    refine le_trans ?_ size
    unfold scale
    rw [show (12 + 3 * (1 + 3 * bits w + cutoff w * w)) * t =
      12 * t + 3 * (t + (3 * t * bits w + cutoff w*t*w)) by ring]
    omega
  have bound := finrank_range_le_exp_mul_ncard_topProductTerms (k := t) (r := cutoff w*t)
    (w := w) width budget (isPseudoReduction_mkQ ⊥ G D) bottom pr
  have hi := (Nat.cast_le (α := ℝ) |>.mpr (rank_lower proj hard (show t ≤ D by omega))).trans bound
  rw [show Fintype.card (Raw w I) = bits w * Fintype.card I by simp [Raw,Nat.mul_comm]] at hi
  have np : 0 < Fintype.card I := by omega
  have bp : 0 < bits w := by unfold bits; omega
  have eq : (((cutoff w*t:ℕ):ℝ) / 4 * ((t:ℝ) / (2 * ((bits w * Fintype.card I : ℕ):ℝ))) ^ w)
      = 2 * (loss w * mass w (Fintype.card I) t) := by
    unfold cutoff mass
    push_cast
    rw [pow_succ,div_pow,mul_pow, mul_pow, mul_pow]
    field_simp
    ring
  rw [eq] at hi
  have tl := (show t ≤ Fintype.card I by omega).trans (Nat.le_mul_of_pos_left _ bp)
  exact balance (by exact_mod_cast Nat.choose_pos tl) (count_supports hw I hn) hi

end
end Cslib.Logic.PL.CoupledFlow.Majority
