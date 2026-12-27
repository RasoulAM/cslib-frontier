/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import CslibFrontier.Logics.Propositional.DNF
import CslibFrontier.Computability.DecisionTree.Certificate
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Extensions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Håstad's switching lemma for independent restrictions

Induct on the terms, allowing any conditioning event closed under fixing
additional coordinates. A falsified first term just changes the conditioning.
Otherwise query its free variables. Of the assignments to these variables
all but one can continue to the remaining terms. This saves one branch
at each stage, including the important case of a single free variable.

Let `U` be the variables in the first term and `z` an assignment satisfying it.
A branch fixes the surviving variables `S ⊆ U` with a nonempty set `T ⊆ S`
of deviations from `z`. Two injections bound its mass. The first fixes `S`,
leaving a new conditioning event for the inductive bound. The second restores
`z` on `S`, mapping that event into the original compatible event without
changing the weight.

For `5 p w < 1`, the ratio per coordinate divided by the target tail factor
is bounded by `d = 2 / (5w - 1)` when `p > 0`. The proof uses multiplication
to cover `p = 0` as well. The sum of `d ^ #S` over all such pairs `(S,T)`
is `(1+2d)^|U| - (1+d)^|U|`, at most one.

## Main results

* `DNF.rpProb_complexity_ge_le` proves the product switching bound for DNFs.
* `CNF.rpProb_complexity_ge_le` gives the dual bound for CNFs.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.4, p. 100.
-/

public section

namespace Cslib.Logic.PL

open BitString DecisionTree Finset
open BitString.PartialAssignment (IsFilter isFilter_univ)

variable {n w k : ℕ} {p : ℝ}

namespace DNF

/-! ### Summing over possible branches -/

private theorem switching_cost_le {m : ℕ} (hm : m ≤ w) (hw : 1 ≤ w) :
    let d := 2 / (5 * (w : ℝ) - 1)
    (1 + 2 * d) ^ m - (1 + d) ^ m ≤ 1 := by
  intro d
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hd : 0 ≤ d := div_nonneg (by norm_num) (by linarith)
  by_cases hw1 : w = 1
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [d, hw1]
  have hx : (m : ℝ) * d ≤ 4 / 9 := by
    have hm' : (m : ℝ) ≤ w := by exact_mod_cast hm
    have hw2 : (2 : ℝ) ≤ w := by exact_mod_cast (by omega : 2 ≤ w)
    rw [show d = 2 / (5 * w - 1 : ℝ) from rfl, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  have he := Real.one_add_pow_le_exp (x := 2 * d) (by positivity) m
  rw [mul_left_comm (m : ℝ)] at he
  linarith [ForMathlib.Real.exp_two_mul_le_two_add (by positivity) hx,
    one_add_mul_le_pow (a := d) (by linarith) m]

private theorem sum_branch_cost_le (U : Finset (Fin n)) (hw : 1 ≤ w) (hU : #U ≤ w) :
    let d := 2 / (5 * (w : ℝ) - 1)
    ∑ S ∈ U.powerset, ∑ _T ∈ S.powerset.erase ∅, d ^ #S ≤ 1 := by
  intro d
  have h (z : ℝ) : (1 + z) ^ #U = ∑ S ∈ U.powerset, z ^ #S := by
    simpa only [prod_const] using prod_one_add (f := fun _ => z) U
  have hb := switching_cost_le hU hw
  change (1 + 2 * d) ^ #U - (1 + d) ^ #U ≤ 1 at hb
  rw [h, h, ← sum_sub_distrib] at hb
  refine le_trans (sum_le_sum fun S _ => le_of_eq ?_) hb
  have hc := card_erase_add_one (show (∅ : Finset (Fin n)) ∈ S.powerset by simp)
  rw [card_powerset] at hc
  rw [sum_const, nsmul_eq_mul, mul_pow]
  have hcast : (#(S.powerset.erase ∅) : ℝ) + 1 = 2 ^ #S := by exact_mod_cast hc
  rw [← hcast]
  ring

/-! ### Querying a surviving term -/

private def Compatible (U : Finset (Fin n)) (z : BitString n)
    (ρ : PartialAssignment (Fin n)) : Prop :=
  ∀ i ∈ U, ρ i = none ∨ ρ i = some (z i)

private def Deep (F : DNF (Fin n)) (k : ℕ) (ρ : PartialAssignment (Fin n)) : Prop :=
  k ≤ complexity (fun x => F.eval (ρ.fill x))

variable {U S T : Finset (Fin n)} {z : BitString n} {ρ θ : PartialAssignment (Fin n)}
  {t : Term (Fin n)} {F : DNF (Fin n)}

private theorem eval_iff_of_solution (hz : t.eval z = true) (x : BitString n) :
    t.eval x = true ↔ ∀ i ∈ (t.map Prod.fst).toFinset, x i = z i := by
  simp only [Term.eval_eq_true_iff, List.mem_toFinset, List.forall_mem_map] at hz ⊢
  exact forall₂_congr fun l hl => by rw [hz l hl]

private theorem eval_iff_of_compatible
    (ht : ∀ x, t.eval x = true ↔ ∀ i ∈ U, x i = z i) (hc : Compatible U z ρ)
    (x : BitString n) :
    t.eval (ρ.fill x) = true ↔ ∀ i ∈ U ∩ ρ.free, x i = z i := by
  rw [ht]
  constructor
  · intro h i hi
    obtain ⟨hu, hf⟩ := mem_inter.mp hi
    simpa [PartialAssignment.fill, PartialAssignment.mem_free.mp hf] using h i hu
  · intro h i hi
    rcases hc i hi with he | he
    · simpa [PartialAssignment.fill, he] using h i
        (mem_inter.mpr ⟨hi, PartialAssignment.mem_free.mpr he⟩)
    · simp [PartialAssignment.fill, he]

/-- If the first term is still possible and the function is deep, some
falsifying choice of its remaining bits leaves the tail sufficiently deep.
If the queries alone reach the threshold, any falsifying choice suffices. -/
private theorem exists_deep_branch (hk : 0 < k)
    (ht : ∀ x : BitString n, t.eval (ρ.fill x) = true ↔ ∀ i ∈ S, x i = z i)
    (hs : S ⊆ ρ.free) (hb : Deep (t :: F) k ρ) :
    ∃ T ∈ S.powerset.erase ∅, Deep F (k - #S) (ρ.assign S (flipOn T z)) := by
  classical
  by_cases hsmall : k ≤ #S
  · obtain ⟨i, hi⟩ := card_pos.mp (hk.trans_le hsmall)
    exact ⟨{i}, by simp [hi], by simp [Deep, Nat.sub_eq_zero_of_le hsmall]⟩
  by_contra! hn
  let g := fun (a x : BitString n) => DNF.eval ((ρ.assign S a).fill x) (t :: F)
  have hc (a : BitString n) : complexity (g a) ≤ k - #S - 1 := by
    let T := S.filter fun i => a i ≠ z i
    have ha (x : BitString n) : t.eval ((ρ.assign S a).fill x) = true ↔ T = ∅ := by
      rw [PartialAssignment.fill_assign_piecewise hs, ht, filter_eq_empty_iff]
      simp +contextual [Finset.piecewise]
    by_cases hT : T = ∅
    · have hconst : complexity (g a) = 0 := complexity_eq_zero_iff.mpr fun x y => by
        simp [g, (ha x).mpr hT, (ha y).mpr hT]
      exact hconst.le.trans (Nat.zero_le _)
    have hf : ρ.assign S a = ρ.assign S (flipOn T z) := by
      funext i
      by_cases hi : i ∈ S
      · simp only [PartialAssignment.assign_of_mem hi, flipOn_apply, T, mem_filter, hi, true_and]
        cases a i <;> cases z i <;> simp
      · simp [hi]
    have he : g a = fun x => F.eval ((ρ.assign S (flipOn T z)).fill x) := by
      funext x
      have h := Bool.eq_false_iff.mpr (mt (ha x).mp hT)
      simp only [g, DNF.eval_cons, h, Bool.false_or, ← hf]
    rw [he]
    exact Nat.le_sub_one_of_lt (lt_of_not_ge (hn T
      (mem_erase.mpr ⟨hT, mem_powerset.mpr (filter_subset _ _)⟩)))
  unfold Deep at hb
  have h := hb.trans (complexity_le_card_add S (d := k - #S - 1) fun a => by
    simpa only [g, PartialAssignment.fill_assign_piecewise hs] using hc a)
  omega

private instance (U : Finset (Fin n)) (z : BitString n) : DecidablePred (Compatible U z) :=
  fun ρ => inferInstanceAs (Decidable (∀ i ∈ U, ρ i = none ∨ ρ i = some (z i)))

private noncomputable instance (F : DNF (Fin n)) (k : ℕ) : DecidablePred (Deep F k) :=
  fun ρ => inferInstanceAs (Decidable (k ≤ complexity (fun x => F.eval (ρ.fill x))))

/-! ### Comparing the masses of the two conditioning events -/

variable {A : Finset (PartialAssignment (Fin n))}

/-- Test the old event after restoring the satisfying values on `S`. This keeps
the new event closed under extension even when changing those values would
take the assignment outside the old event. -/
private def branch (A : Finset (PartialAssignment (Fin n))) (U S T : Finset (Fin n))
    (z : BitString n) : Finset (PartialAssignment (Fin n)) :=
  {θ | θ.assign S z ∈ A ∧ ∀ i ∈ U, θ i = some (flipOn T z i)}

private theorem mem_branch :
    θ ∈ branch A U S T z ↔ θ.assign S z ∈ A ∧ ∀ i ∈ U, θ i = some (flipOn T z i) := by
  simp only [branch, mem_filter, mem_univ, true_and]

private theorem isFilter_branch (ha : IsFilter A) : IsFilter (branch A U S T z) := by
  intro ρ θ hr he
  obtain ⟨hr, hu⟩ := mem_branch.mp hr
  exact mem_branch.mpr ⟨ha hr (he.assign S z), fun i hi => he i _ (hu i hi)⟩

private theorem assign_mem_branch (ha : IsFilter A) (hr : ρ ∈ A)
    (hc : Compatible U z ρ) (hs : S = U ∩ ρ.free) (ht : T ⊆ S) :
    ρ.assign S (flipOn T z) ∈ branch A U S T z := by
  have hsub : S ⊆ ρ.free := hs ▸ inter_subset_right
  refine mem_branch.mpr ⟨?_, ?_⟩
  · rw [PartialAssignment.assign_assign]
    exact ha hr (PartialAssignment.extends_assign hsub z)
  intro i hi
  by_cases h : i ∈ S
  · simp [h]
  have hf : ρ i ≠ none := fun he => h (hs.symm ▸
    mem_inter.mpr ⟨hi, PartialAssignment.mem_free.mpr he⟩)
  simpa [h, flipOn_apply, mt (@ht i) h] using (hc i hi).resolve_left hf

private theorem rpProb_branch_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : S ⊆ U) (ht : T ⊆ S) :
    rpProb p (branch A U S T z) ≤ rpProb p (A.filter (Compatible U z)) := by
  have hfix {θ} (h : θ ∈ branch A U S T z) :
      θ.assign S (flipOn T z) = θ :=
    PartialAssignment.assign_eq_self fun i hi => (mem_branch.mp h).2 i (hs hi)
  refine sum_le_sum_of_injOn (fun θ => θ.assign S z) ?_ ?_ ?_ ?_
  · intro a ha b hb he
    have h := congrArg (fun θ : PartialAssignment (Fin n) => θ.assign S (flipOn T z)) he
    simpa only [PartialAssignment.assign_assign, hfix ha, hfix hb] using h
  · intro _ hm
    obtain ⟨θ, hθ, rfl⟩ := mem_image.mp hm
    obtain ⟨ha, hu⟩ := mem_branch.mp hθ
    refine mem_filter.mpr ⟨ha, fun i hi => Or.inr ?_⟩
    by_cases h : i ∈ S
    · simp [h]
    · simp [h, hu i hi, flipOn_apply, mt (@ht i) h]
  · intro θ hθ
    have h := congrArg PartialAssignment.free (hfix hθ)
    rw [PartialAssignment.free_assign] at h
    rw [rpWeight_eq_pow, rpWeight_eq_pow, PartialAssignment.free_assign, h]
  · exact fun θ _ _ => rpWeight_nonneg hp hp' θ

private noncomputable def enters (A : Finset (PartialAssignment (Fin n))) (U : Finset (Fin n))
    (z : BitString n) (F : DNF (Fin n)) (k : ℕ) (S T : Finset (Fin n)) :=
  (A.filter (Compatible U z)).filter fun ρ =>
    S = U ∩ ρ.free ∧ Deep F (k - #S) (ρ.assign S (flipOn T z))

private theorem rpProb_enters_le (ha : IsFilter A) (hp : 0 ≤ p) (hp' : p < 1) (ht : T ⊆ S) :
    rpProb p (enters A U z F k S T) ≤ (2 * p / (1 - p)) ^ #S *
      rpProb p ((branch A U S T z).filter (Deep F (k - #S))) := by
  refine rpProb_le_mul_of_assign hp hp' S (flipOn T z) ?_ ?_
  · exact fun _ hρ => (mem_filter.mp hρ).2.1 ▸ inter_subset_right
  intro ρ hρ
  obtain ⟨hr, hs, hd⟩ := mem_filter.mp hρ
  obtain ⟨hr, hc⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨assign_mem_branch ha hr hc hs ht, hd⟩

private theorem rpProb_deep_compatible_le_sum (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 0 < k)
    (ht : ∀ x, t.eval x = true ↔ ∀ i ∈ U, x i = z i) :
    rpProb p ((A.filter (Compatible U z)).filter (Deep (t :: F) k)) ≤
      ∑ S ∈ U.powerset, ∑ T ∈ S.powerset.erase ∅, rpProb p (enters A U z F k S T) := by
  let f (ρ : PartialAssignment (Fin n)) (S T : Finset (Fin n)) :=
    if S = U ∩ ρ.free ∧ Deep F (k - #S) (ρ.assign S (flipOn T z)) then rpWeight p ρ else 0
  have hn (ρ : PartialAssignment (Fin n)) (S T) : 0 ≤ f ρ S T := by
    unfold f
    exact ite_nonneg (rpWeight_nonneg hp hp' _) le_rfl
  have he (S T) : rpProb p (enters A U z F k S T) =
      ∑ ρ ∈ A.filter (Compatible U z), f ρ S T := by rw [rpProb, enters, sum_filter]
  simp_rw [he]
  rw [rpProb, sum_filter]
  simp_rw [sum_comm (t := A.filter (Compatible U z))]
  refine sum_le_sum fun ρ hρ => ?_
  split_ifs with hb
  · let S := U ∩ ρ.free
    obtain ⟨T, hT, hd⟩ := exists_deep_branch hk
      (eval_iff_of_compatible ht (mem_filter.mp hρ).2) inter_subset_right hb
    refine le_trans ?_ (single_le_sum (fun s _ => sum_nonneg fun u _ => hn ρ s u)
      (mem_powerset.mpr (show S ⊆ U from inter_subset_left)))
    refine le_trans ?_ (single_le_sum (fun u _ => hn ρ S u) hT)
    exact (ite_eq_left (And.intro rfl hd)).ge
  · exact sum_nonneg fun s _ => sum_nonneg fun u _ => hn ρ s u

private theorem branch_factor_le (hp : 0 ≤ p) (hw : 1 ≤ w) (hb : 5 * p * w ≤ 1)
    (r k : ℕ) :
    (2 * p / (1 - p)) ^ r * (5 * p * w) ^ (k - r) ≤
      (2 / (5 * (w : ℝ) - 1)) ^ r * (5 * p * w) ^ k := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hp' : p < 1 := by nlinarith
  have hd : 0 < 5 * (w : ℝ) - 1 := by linarith
  have hr : 2 * p / (1 - p) ≤ 2 / (5 * (w : ℝ) - 1) * (5 * p * w) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hd]
    nlinarith [mul_le_mul_of_nonneg_left hb hp]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) hr r)
    (by positivity : 0 ≤ (5 * p * w) ^ (k - r))).trans ?_
  rw [mul_pow, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) hb (by omega)) (pow_nonneg (by positivity) _)

/-! ### Induction on terms -/

/-- The tail bound inside any event closed under extending restrictions.
Using masses avoids division by the probability of the event. -/
private def TailBound (F : DNF (Fin n)) (p b : ℝ) : Prop :=
  ∀ k (A : Finset (PartialAssignment (Fin n))), IsFilter A →
    rpProb p (A.filter (Deep F k)) ≤ b ^ k * rpProb p A

private theorem rpProb_deep_compatible_le (ha : IsFilter A) (hp : 0 ≤ p) (hp' : p < 1)
    (hw : 1 ≤ w) (hb : 5 * p * w ≤ 1) (hk : 0 < k) (hU : #U ≤ w)
    (ht : ∀ x, t.eval x = true ↔ ∀ i ∈ U, x i = z i)
    (ih : TailBound F p (5 * p * w)) :
    rpProb p ((A.filter (Compatible U z)).filter (Deep (t :: F) k)) ≤
      (5 * p * w) ^ k * rpProb p (A.filter (Compatible U z)) := by
  let b := 5 * p * w
  let d := 2 / (5 * (w : ℝ) - 1)
  let M := rpProb p (A.filter (Compatible U z))
  have hm : 0 ≤ M := rpProb_nonneg hp hp'.le _
  have hb0 : 0 ≤ b := mul_nonneg (by positivity) (Nat.cast_nonneg _)
  refine (rpProb_deep_compatible_le_sum hp hp'.le hk ht).trans ?_
  calc
    _ ≤ ∑ S ∈ U.powerset, ∑ _T ∈ S.powerset.erase ∅, d ^ #S * (b ^ k * M) := by
      refine sum_le_sum fun S hs => sum_le_sum fun T ht' => ?_
      have hT := mem_powerset.mp (mem_erase.mp ht').2
      have h₁ := ih (k - #S) (branch A U S T z) (isFilter_branch ha)
      have h₂ : rpProb p (branch A U S T z) ≤ M :=
        rpProb_branch_le hp hp'.le (mem_powerset.mp hs) hT
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hb0 _))
      refine (rpProb_enters_le ha hp hp' hT).trans
        ((mul_le_mul_of_nonneg_left h₃ (pow_nonneg (div_nonneg (by positivity)
          (sub_nonneg.mpr hp'.le)) _)).trans ?_)
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (branch_factor_le hp hw hb #S k) hm
    _ ≤ b ^ k * M := by
      simp_rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) (sum_branch_cost_le U hw hU)

private theorem compatible_of_eval
    (ht : ∀ x, t.eval x = true ↔ ∀ i ∈ U, x i = z i)
    (x : BitString n) (hx : t.eval (ρ.fill x) = true) : Compatible U z ρ := by
  intro i hi
  have he := (ht _).mp hx i hi
  cases h : ρ i with
  | none => exact Or.inl rfl
  | some b => exact Or.inr (congrArg some (by simpa [PartialAssignment.fill, h] using he))

private theorem isFilter_incompatible (ha : IsFilter A) :
    IsFilter (A.filter fun ρ => ¬ Compatible U z ρ) := by
  intro ρ θ hr he
  obtain ⟨hr, hn⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨ha hr he, fun hc => hn fun i hi => ?_⟩
  cases h : ρ i with
  | none => exact Or.inl rfl
  | some b => simpa only [he i b h] using hc i hi

private theorem tailBound_cons (hp : 0 ≤ p) (hp' : p < 1) (hw : 1 ≤ w)
    (hb : 5 * p * w ≤ 1) (hU : #U ≤ w)
    (ht : ∀ x, t.eval x = true ↔ ∀ i ∈ U, x i = z i)
    (ih : TailBound F p (5 * p * w)) : TailBound (t :: F) p (5 * p * w) := by
  intro k A ha
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, one_mul]
    exact rpProb_mono hp hp'.le (filter_subset _ _)
  let B := A.filter fun ρ => ¬ Compatible U z ρ
  have hsub : B.filter (Deep (t :: F) k) ⊆ B.filter (Deep F k) := by
    intro ρ hρ
    obtain ⟨hr, hd⟩ := mem_filter.mp hρ
    have he (x : BitString n) : t.eval (ρ.fill x) = false :=
      Bool.eq_false_iff.mpr (mt (compatible_of_eval ht x) (mem_filter.mp hr).2)
    exact mem_filter.mpr ⟨hr, by simpa only [Deep, eval_cons, he, Bool.false_or] using hd⟩
  have hbad := (rpProb_mono hp hp'.le hsub).trans (ih k B (isFilter_incompatible ha))
  have hgood := rpProb_deep_compatible_le ha hp hp' hw hb hk hU ht ih
  simp only [rpProb, B, sum_filter] at hgood hbad ⊢
  have h := add_le_add hgood hbad
  rw [← mul_add] at h
  simpa only [← sum_add_distrib, ite_not, ite_add_ite, add_zero, zero_add, ite_self] using h

private theorem tailBound_of_width (hp : 0 ≤ p) (hp' : p < 1) (hw : 1 ≤ w)
    (hb : 5 * p * w ≤ 1) (hF : ∀ t ∈ F, t.length ≤ w) :
    TailBound F p (5 * p * w) := by
  induction F with
  | nil =>
    intro k A _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, one_mul]
      exact rpProb_mono hp hp'.le (filter_subset _ _)
    · have he : A.filter (Deep [] k) = ∅ := by
        refine filter_eq_empty_iff.mpr fun ρ _ hd => hk.not_ge ?_
        exact hd.trans (complexity_eq_zero_iff.mpr fun x y => rfl).le
      rw [he, show rpProb p (∅ : Finset (PartialAssignment (Fin n))) = 0 from sum_empty]
      exact mul_nonneg (by positivity) (rpProb_nonneg hp hp'.le _)
  | cons t F ih =>
    have hi := ih (fun a ha => hF a (List.mem_cons_of_mem t ha))
    by_cases ht : ∃ z, Term.eval z t = true
    · obtain ⟨z, hz⟩ := ht
      exact tailBound_cons hp hp' hw hb
        ((List.toFinset_card_le _).trans ((List.length_map _).trans_le (hF t (by simp))))
        (eval_iff_of_solution hz) hi
    · have he (x) : Term.eval x t = false := Bool.eq_false_iff.mpr fun h => ht ⟨x, h⟩
      intro k A ha
      have h : A.filter (Deep (t :: F) k) = A.filter (Deep F k) := by
        refine filter_congr fun ρ _ => ?_
        simp only [Deep, eval_cons, he, Bool.false_or]
      rw [h]
      exact hi k A ha

/-- **Håstad's switching lemma** [O'Donnell][ODonnell2014] for independent
restrictions. The bound has no dependence on the number of terms or variables. -/
theorem rpProb_complexity_ge_le (hF : ∀ t ∈ F, t.length ≤ w)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    rpProb p {ρ | k ≤ complexity (fun x => F.eval (ρ.fill x))} ≤ (5 * p * w) ^ k := by
  have hunit : rpProb p (univ : Finset (PartialAssignment (Fin n))) = 1 := sum_rpWeight p
  by_cases hb : 1 ≤ 5 * p * w
  · exact (rpProb_mono hp hp' (subset_univ _)).trans (hunit.trans_le (one_le_pow₀ hb))
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have hc : Function.IsConst (fun x => F.eval x) := by
      intro x y
      rw [Bool.eq_iff_iff, eval_eq_true_iff, eval_eq_true_iff]
      refine exists_congr fun a => and_congr_right fun ha => ?_
      have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hF a ha))
      simp [he]
    have he (ρ : PartialAssignment (Fin n)) :
        complexity (fun x => F.eval (ρ.fill x)) = 0 :=
      complexity_eq_zero_iff.mpr fun x y => hc _ _
    cases k <;> simp [he, rpProb, sum_rpWeight]
  have hp1 : p < 1 := by
    have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
    nlinarith
  change rpProb p (univ.filter (Deep F k)) ≤ _
  simpa only [hunit, mul_one] using
    tailBound_of_width hp hp1 hw (not_le.mp hb).le hF k univ isFilter_univ

end DNF

/-- **Håstad's switching lemma** [O'Donnell][ODonnell2014] for width-bounded
CNFs, by complementing the output. -/
theorem CNF.rpProb_complexity_ge_le {F : CNF (Fin n)} (hF : ∀ c ∈ F, c.length ≤ w)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    rpProb p {ρ | k ≤ complexity (fun x => F.eval (ρ.fill x))} ≤ (5 * p * w) ^ k := by
  have hw : ∀ t ∈ F.negate, t.length ≤ w := by
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    simpa only [Clause.length_negate] using hF c hc
  simpa only [CNF.eval_negate, complexity_not] using DNF.rpProb_complexity_ge_le hw hp hp' k

end Cslib.Logic.PL
