/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Sort
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.Hadamard

/-!
# Ailon's normalized Fourier lower bound and equality in the two-level model

In-place circuits on complex registers, with no ancillas, copy operations or free permutations.
A gate fixes every row outside its pair; unitarity then fixes the corresponding columns too.
This differs from the bounded-coefficient linear circuits of `Linear.Morgenstern`: the normalized
Fourier matrix has determinant of modulus one.

For uniform input index j, read register i with conditional probability |Uᵢⱼ|². The potential
is the sum of the column entropies (in nats). Merging the two active registers gives the same
observation before and after the gate, by `conserve`. Splitting them apart costs at most log 2
per unit of mass. Equality forces disjoint input supports and balanced output probabilities.
Running this implication backwards from a flat matrix gives a round assignment.

## Main definitions

* `Cslib.Circuits.Linear.TwoLevel`: a two-register gate embedded in a full unitary.
* `Cslib.Circuits.Linear.TwoLevel.eval`: ordered matrix product of the gates.

## Main results

* `Cslib.Circuits.Linear.TwoLevel.mul_logb_le_two_mul_length`: lower bound for all flat unitaries.
* `Cslib.Circuits.Linear.TwoLevel.mul_logb_le_two_mul_length_dft`: normalized DFT bound.
* `Cslib.Circuits.Linear.TwoLevel.exists_layers_of_eq`: for a power of two, equality forces a
  schedule of perfect matchings with the same product. This is a further deduction here, not
  attributed to the cited theorem.

## References

* [Nir Ailon, *A Lower Bound for Fourier Transform Computation in a Linear Model Over
  2x2 Unitary Gates Using Matrix Entropy*][Ailon2013], arXiv:1305.4745v1, §2, Theorem 2.1.
-/

public section

namespace Cslib.Circuits.Linear

open Matrix Finset Real
open Complex (normSq)
open scoped Matrix

/-- One in-place gate: a unitary acting on two distinct registers, fixing all other rows. -/
structure TwoLevel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- First register. -/
  a : ι
  /-- Second register. -/
  b : ι
  /-- The two ports are distinct. -/
  ne : a ≠ b
  /-- Full matrix of the gate. -/
  mat : Matrix.unitaryGroup ι ℂ
  /-- Rows outside the two ports are identity rows. -/
  fixed : ∀ i, i ≠ a → i ≠ b → ∀ j, mat.val i j = (1 : Matrix ι ι ℂ) i j

namespace TwoLevel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix of a circuit in product order: the last gate applied comes first in the list. -/
def eval (gs : List (TwoLevel ι)) : Matrix.unitaryGroup ι ℂ :=
  (gs.map TwoLevel.mat).prod

@[simp] theorem eval_nil : eval ([] : List (TwoLevel ι)) = 1 := by simp [eval]

@[simp] theorem eval_cons (g : TwoLevel ι) (gs : List (TwoLevel ι)) :
    eval (g :: gs) = g.mat * eval gs := by simp [eval]

private theorem fixed_mul (g : TwoLevel ι) (U : Matrix.unitaryGroup ι ℂ)
    {i : ι} (ha : i ≠ g.a) (hb : i ≠ g.b) (j : ι) :
    (g.mat * U).val i j = U.val i j := by
  change (g.mat.val * U.val) i j = _
  rw [Matrix.mul_apply]
  simp only [g.fixed i ha hb, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true]

private theorem row_sum (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, normSq (U.val i j) = 1 := by
  have h := ((Matrix.mem_unitaryGroup_iff_orthonormal_rows _).mp U.property).1 i
  have e := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (U.val i) : EuclideanSpace ℂ ι)
  rw [h, one_pow] at e
  simp only [Complex.normSq_eq_norm_sq]
  exact e.symm

private theorem col_sum (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i, normSq (U.val i j) = 1 := by
  simpa [Unitary.coe_star, star_eq_conjTranspose, Complex.star_def] using row_sum (star U) j

private theorem sum_change (g : TwoLevel ι) (f k : ι → ℝ)
    (h : ∀ i, i ≠ g.a → i ≠ g.b → f i = k i) :
    (∑ i, f i) - ∑ i, k i = f g.a + f g.b - (k g.a + k g.b) := by
  rw [← sum_sub_distrib, ← sum_subset (subset_univ {g.a, g.b}) (by
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    exact sub_eq_zero.mpr (h i hi.1 hi.2)), sum_pair g.ne]
  ring

private theorem conserve (g : TwoLevel ι) (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    normSq ((g.mat * U).val g.a j) + normSq ((g.mat * U).val g.b j) =
      normSq (U.val g.a j) + normSq (U.val g.b j) := by
  apply sub_eq_zero.mp
  rw [← g.sum_change (fun i => normSq ((g.mat * U).val i j)) (fun i => normSq (U.val i j))
    (fun _ ha hb => by rw [g.fixed_mul U ha hb]), col_sum, col_sum, sub_self]

private noncomputable def entropy (U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  ∑ i, ∑ j, negMulLog (normSq (U.val i j))

-- For fixed total mass the split ranges from concentrated to perfectly balanced.
private theorem pair_bound {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : c + d = a + b) :
    (negMulLog c + negMulLog d ≤ negMulLog a + negMulLog b + (a + b) * log 2) ∧
      (negMulLog c + negMulLog d = negMulLog a + negMulLog b + (a + b) * log 2 →
        (a = 0 ∨ b = 0) ∧ c = d) := by
  have lo : negMulLog (a + b) < negMulLog a + negMulLog b ∨
      (negMulLog (a + b) = negMulLog a + negMulLog b ∧ (a = 0 ∨ b = 0)) := by
    rcases ha.eq_or_lt with ha | ha
    · simp [← ha]
    rcases hb.eq_or_lt with hb | hb
    · simp [← hb]
    left
    simp only [negMulLog_def, neg_add, add_mul]
    exact add_lt_add
      (mul_lt_mul_of_neg_left (log_lt_log ha (lt_add_of_pos_right _ hb)) (neg_neg_of_pos ha))
      (mul_lt_mul_of_neg_left (log_lt_log hb (lt_add_of_pos_left _ ha)) (neg_neg_of_pos hb))
  have hi : negMulLog c + negMulLog d < 2 * negMulLog ((2 : ℝ)⁻¹ * (c + d)) ∨
      (negMulLog c + negMulLog d = 2 * negMulLog ((2 : ℝ)⁻¹ * (c + d)) ∧ c = d) := by
    by_cases he : c = d
    · right
      exact ⟨by rw [he, ← two_mul, ← two_mul, inv_mul_cancel_left₀ two_ne_zero], he⟩
    have hp : 0 < (2 : ℝ)⁻¹ := by norm_num
    have hs := strictConcaveOn_negMulLog.2 hc hd he hp hp (by norm_num)
    simp only [smul_eq_mul, ← mul_add] at hs
    left
    linarith only [hs]
  have hh : negMulLog (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * log 2 := by simp [negMulLog_def]
  rw [h, negMulLog_mul, hh] at hi
  grind

private theorem step (g : TwoLevel ι) (U : Matrix.unitaryGroup ι ℂ) :
    entropy (g.mat * U) ≤ entropy U + 2 * log 2 ∧
    (entropy (g.mat * U) = entropy U + 2 * log 2 → ∀ j,
      (normSq (U.val g.a j) = 0 ∨ normSq (U.val g.b j) = 0) ∧
      normSq ((g.mat * U).val g.a j) = normSq ((g.mat * U).val g.b j)) := by
  let mass (V : Matrix.unitaryGroup ι ℂ) i j := normSq (V.val i j)
  let e (V : Matrix.unitaryGroup ι ℂ) i j := negMulLog (mass V i j)
  let f j := e (g.mat * U) g.a j + e (g.mat * U) g.b j
  let k j := e U g.a j + e U g.b j + (mass U g.a j + mass U g.b j) * log 2
  have h j := pair_bound (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (g.conserve U j)
  have hle : ∀ j ∈ univ, f j ≤ k j := fun j _ => (h j).1
  have change : (∑ j, f j) - ∑ j, k j = entropy (g.mat * U) - entropy U - 2 * log 2 := by
    have he := g.sum_change (fun i => ∑ j, e (g.mat * U) i j) (fun i => ∑ j, e U i j)
      (by intro i ha hb; simp only [e, mass, g.fixed_mul U ha hb])
    simp only [f, k, sum_add_distrib, ← sum_mul, mass, row_sum]
    unfold entropy
    unfold e mass at he ⊢
    linarith only [he]
  constructor
  · linarith only [change, sum_le_sum hle]
  intro he j
  exact (h j).2 ((sum_eq_sum_iff_of_le hle).mp (by linarith only [change, he]) j (mem_univ j))

private theorem entropy_le (gs : List (TwoLevel ι)) :
    entropy (eval gs) ≤ 2 * gs.length * log 2 := by
  induction gs with
  | nil => simp [entropy, Matrix.one_apply, apply_ite normSq, apply_ite negMulLog]
  | cons g gs ih =>
    rw [eval_cons, List.length_cons, Nat.cast_succ]
    linarith only [ih, (g.step (eval gs)).1]

private theorem entropy_flat (gs : List (TwoLevel ι))
    (flat : ∀ i j, normSq ((eval gs).val i j) = (Fintype.card ι : ℝ)⁻¹) :
    entropy (eval gs) = Fintype.card ι * log (Fintype.card ι) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [entropy]
  | inr h =>
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    simp only [entropy, flat, negMulLog_def, log_inv, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- Any flat unitary costs at least half the number of registers times its base-two logarithm
in two-level gates. The list is unrestricted: different gates may use any pair of registers. -/
theorem mul_logb_le_two_mul_length (gs : List (TwoLevel ι))
    (flat : ∀ i j, normSq ((eval gs).val i j) = (Fintype.card ι : ℝ)⁻¹) :
    Fintype.card ι * logb 2 (Fintype.card ι) ≤ 2 * (gs.length : ℝ) := by
  rw [logb, ← mul_div_assoc, div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2)),
    ← entropy_flat gs flat]
  exact entropy_le gs

/-- Ailon, Theorem 2.1: gate lower bound for the normalized discrete Fourier transform.
The Vandermonde convention allows either sign of the exponent. -/
theorem mul_logb_le_two_mul_length_dft {n : ℕ} (hn : n ≠ 0)
    (gs : List (TwoLevel (Fin n))) {ω : ℂ} (hω : IsPrimitiveRoot ω n)
    (h : (eval gs).val =
      ((Real.sqrt n)⁻¹ : ℂ) • Matrix.vandermonde (fun j : Fin n => ω ^ (j : ℕ))) :
    (n : ℝ) * logb 2 n ≤ 2 * (gs.length : ℝ) := by
  have ho := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one hn
  suffices ∀ i j, normSq ((eval gs).val i j) = (Fintype.card (Fin n) : ℝ)⁻¹ by
    simpa using mul_logb_le_two_mul_length gs this
  intro i j
  rw [h, Matrix.smul_apply, smul_eq_mul, Matrix.vandermonde_apply, Complex.normSq_eq_norm_sq,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    norm_pow, norm_pow, ho, one_pow, one_pow, mul_one, inv_pow, Real.sq_sqrt (by positivity),
    Fintype.card_fin]

private theorem fixed_col (g : TwoLevel ι) {j : ι} (ha : j ≠ g.a) (hb : j ≠ g.b) (i : ι) :
    g.mat.val i j = (1 : Matrix ι ι ℂ) i j := by
  have h := g.fixed_mul (star g.mat) ha hb i
  rw [Unitary.mul_star_self] at h
  change (1 : Matrix ι ι ℂ) j i = star (g.mat.val i j) at h
  apply star_injective
  rw [← h, Matrix.one_apply, Matrix.one_apply, star_ite, star_one, star_zero]
  split <;> split <;> grind

private theorem commute_of_disjoint (f g : TwoLevel ι)
    (h : ∀ i, (i = f.a ∨ i = f.b) → i ≠ g.a ∧ i ≠ g.b) : Commute f.mat g.mat := by
  have hz (p q : TwoLevel ι) (hpq : ∀ i, (i = p.a ∨ i = p.b) → i ≠ q.a ∧ i ≠ q.b) :
      (p.mat.val - 1) * (q.mat.val - 1) = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k = p.a ∨ k = p.b
    · rw [Matrix.sub_apply, Matrix.sub_apply, q.fixed k (hpq k hk).1 (hpq k hk).2,
        sub_self, mul_zero]
    · rw [Matrix.sub_apply, p.fixed_col (not_or.mp hk).1 (not_or.mp hk).2, sub_self, zero_mul]
  have hfg := hz f g h
  have hgf := hz g f (by grind)
  simp only [sub_mul, mul_sub, one_mul, mul_one] at hfg hgf
  apply Subtype.ext
  change f.mat.val * g.mat.val = g.mat.val * f.mat.val
  linear_combination (norm := abel) hfg - hgf

private theorem prod_orderedInsert {α M : Type*} [Monoid M] (f : α → M)
    (r : α → α → Prop) [DecidableRel r] (x : α) (l : List α)
    (h : ∀ y ∈ l, ¬r x y → Commute (f x) (f y)) :
    ((l.orderedInsert r x).map f).prod = f x * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.orderedInsert_cons]
    split
    · simp
    · next hxy =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), ← mul_assoc,
        (h y List.mem_cons_self hxy).symm.eq, mul_assoc]

/-- A gate annotated with its round number, counted in matrix product order. -/
structure Scheduled (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The original gate. -/
  gate : TwoLevel ι
  /-- Round shared by the two registers. -/
  round : ℕ

private theorem prod_insertionSort (l : List (Scheduled ι))
    (h : ∀ i, ((l.filter fun p => decide (i = p.gate.a ∨ i = p.gate.b)).map
        Scheduled.round).Pairwise (· < ·)) :
    ((l.insertionSort fun p q => p.round ≤ q.round).map fun p => p.gate.mat).prod =
      (l.map fun p => p.gate.mat).prod := by
  simp only [List.pairwise_map, List.pairwise_filter, decide_eq_true_eq] at h
  induction l with
  | nil => rw [List.insertionSort_nil]
  | cons p l ih =>
    rw [List.insertionSort_cons, List.map_cons, List.prod_cons, prod_orderedInsert,
      ih (fun i => (h i).of_cons)]
    intro q hq hpq
    apply commute_of_disjoint
    intro i hi
    have hx := (List.pairwise_cons.mp (h i)).1 q ((List.mem_insertionSort _).mp hq) hi
    exact ⟨fun hq' => hpq (hx (.inl hq')).le, fun hq' => hpq (hx (.inr hq')).le⟩

private def UniformRows (U : Matrix.unitaryGroup ι ℂ) (k : ι → ℕ) : Prop :=
  ∀ i j, normSq (U.val i j) = 0 ∨ normSq (U.val i j) = ((2 : ℝ) ^ k i)⁻¹

private theorem exists_mass (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∃ j, normSq (U.val i j) ≠ 0 := by
  by_contra! h
  have he := row_sum U i
  simp [h] at he

private theorem mass_le_one (U : Matrix.unitaryGroup ι ℂ) (i j : ι) :
    normSq (U.val i j) ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_one₀ (norm_nonneg _) (entry_norm_bound_of_unitary U.property i j)

-- Reversing a saturated gate decreases both active exponents by exactly one.
private theorem undo (g : TwoLevel ι) (U : Matrix.unitaryGroup ι ℂ) (k : ι → ℕ)
    (hu : UniformRows (g.mat * U) k)
    (hs : entropy (g.mat * U) = entropy U + 2 * log 2) :
    k g.a = k g.b ∧ 0 < k g.a ∧
      UniformRows U (fun i => if i = g.a ∨ i = g.b then k i - 1 else k i) := by
  have hr := (g.step U).2 hs
  obtain ⟨j, hj⟩ := exists_mass (g.mat * U) g.a
  have ha := (hu g.a j).resolve_left hj
  have hb := (hu g.b j).resolve_left (by rw [← (hr j).2]; exact hj)
  have he : k g.a = k g.b := by
    apply pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
    exact inv_injective (ha.symm.trans ((hr j).2.trans hb))
  have hd t := g.conserve U t
  have hp : 0 < k g.a := by
    by_contra! hz
    have h1 := hd j
    rw [← (hr j).2, ha, Nat.eq_zero_of_le_zero hz, pow_zero, inv_one] at h1
    rcases (hr j).1 with hz | hz <;> linarith [mass_le_one U g.a j, mass_le_one U g.b j]
  refine ⟨he, hp, ?_⟩
  intro i t
  dsimp only
  split
  · next hi =>
    have hs' : k i = k g.a := by rcases hi with rfl | rfl <;> simp [he]
    rw [hs']
    have hh : ((2 : ℝ) ^ (k g.a - 1))⁻¹ = 2 * ((2 : ℝ) ^ k g.a)⁻¹ := by
      conv => rhs; rw [← Nat.sub_add_cancel hp, pow_succ]
      field_simp
    rw [hh]
    have h1 := hd t
    rw [← (hr t).2] at h1
    have h2 := hu g.a t
    have h3 := (hr t).1
    have ha' := Complex.normSq_nonneg (U.val g.a t)
    have hb' := Complex.normSq_nonneg (U.val g.b t)
    rcases hi with rfl | rfl <;> grind
  · next hi =>
    have h := hu i t
    rw [g.fixed_mul U (not_or.mp hi).1 (not_or.mp hi).2] at h
    exact h

-- A wire of exponent k still has to traverse the last k rounds in product order.
private theorem assign (gs : List (TwoLevel ι)) (d : ℕ) (k : ι → ℕ)
    (hk : ∀ i, k i ≤ d) (hu : UniformRows (eval gs) k)
    (he : entropy (eval gs) = 2 * gs.length * log 2) :
    ∃ l : List (Scheduled ι), l.map Scheduled.gate = gs ∧
      ∀ i, (l.filter fun p => decide (i = p.gate.a ∨ i = p.gate.b)).map
        Scheduled.round = List.range' (d - k i) (k i) := by
  induction gs generalizing k with
  | nil =>
    refine ⟨[], rfl, fun i => ?_⟩
    have hi := hu i i
    simp only [eval_nil, Submonoid.coe_one, Matrix.one_apply_eq, map_one, one_ne_zero,
      false_or] at hi
    have hz : k i = 0 := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
      (by simpa using hi)
    simp [hz]
  | cons g gs ih =>
    rw [eval_cons, List.length_cons, Nat.cast_succ] at he
    rw [eval_cons] at hu
    have hle := entropy_le gs
    have hstep := (g.step (eval gs)).1
    obtain ⟨hab, hpos, hu'⟩ := g.undo (eval gs) k hu (by linarith only [he, hle, hstep])
    obtain ⟨l, hl, hw⟩ := ih (fun i => if i = g.a ∨ i = g.b then k i - 1 else k i)
      (by intro i; split <;> grind) hu'
      (by linarith only [he, hle, hstep])
    refine ⟨⟨g, d - k g.a⟩ :: l, by simp [hl], fun i => ?_⟩
    rw [List.filter_cons]
    simp only [decide_eq_true_eq]
    split
    · next hi =>
      have hi' : k i = k g.a := by rcases hi with rfl | rfl <;> simp [hab]
      rw [List.map_cons, hw, ite_eq_left hi, hi']
      obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hv, List.range'_succ, Nat.succ_sub_one]
      have h : d - v = d - (v + 1) + 1 := by have := hk g.a; omega
      rw [h]
    · next hi => rw [hw, ite_eq_right hi]

/-- Rigidity at the lower bound for `2 ^ d` registers. One can tag the gates, in their given
product order, so that each wire sees exactly the rounds `0, …, d - 1` in order. Sorting by
these tags preserves the product. Thus each round is a perfect matching, and only independent
gates need to change order. Round zero acts last. -/
theorem exists_layers_of_eq (gs : List (TwoLevel ι)) (d : ℕ)
    (hn : Fintype.card ι = 2 ^ d)
    (flat : ∀ i j, normSq ((eval gs).val i j) = (Fintype.card ι : ℝ)⁻¹)
    (hsize : Fintype.card ι * d = 2 * gs.length) :
    ∃ l : List (Scheduled ι), l.map Scheduled.gate = gs ∧
      (∀ i, (l.filter fun p => decide (i = p.gate.a ∨ i = p.gate.b)).map
        Scheduled.round = List.range d) ∧
      eval ((l.insertionSort fun p q => p.round ≤ q.round).map Scheduled.gate) = eval gs := by
  have hu : UniformRows (eval gs) (fun _ => d) := by
    intro i j
    right
    rw [flat, hn, Nat.cast_pow, Nat.cast_ofNat]
  have he : entropy (eval gs) = 2 * gs.length * log 2 := by
    have hc : (Fintype.card ι : ℝ) * d = 2 * gs.length := by exact_mod_cast hsize
    rw [entropy_flat gs flat, ← hc, hn, Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_assoc]
  obtain ⟨l, hl, hw⟩ := assign gs d (fun _ => d) (fun _ => le_rfl) hu he
  simp only [Nat.sub_self, ← List.range_eq_range'] at hw
  refine ⟨l, hl, hw, ?_⟩
  rw [← hl]
  simp only [eval, List.map_map, Function.comp_def]
  exact prod_insertionSort l (by intro i; rw [hw]; exact List.pairwise_lt_range)

-- At n = 2 the single-qubit Hadamard is exactly the normalized DFT and is tight.
open Cslib.Quantum.Gate in
private example : ∃ gs : List (TwoLevel (Fin 2)), gs.length = 1 ∧
    IsPrimitiveRoot (-1 : ℂ) 2 ∧
    (eval gs).val = ((Real.sqrt 2)⁻¹ : ℂ) •
      Matrix.vandermonde (fun j : Fin 2 => (-1 : ℂ) ^ (j : ℕ)) ∧
    (∀ i j, normSq ((eval gs).val i j) = (Fintype.card (Fin 2) : ℝ)⁻¹) ∧
    Fintype.card (Fin 2) * 1 = 2 * gs.length := by
  let g : TwoLevel (Fin 2) :=
    ⟨0, 1, by decide, ⟨hadamardMatrix.submatrix finTwoEquiv finTwoEquiv,
      Matrix.submatrix_equiv_mem_unitary.mpr hadamardMatrix_mem_unitaryGroup⟩,
      by intro i; fin_cases i <;> simp⟩
  refine ⟨[g], rfl, IsPrimitiveRoot.neg_one 0 (by decide), ?_, ?_, by simp⟩
  · rw [eval_cons, eval_nil, mul_one]
    ext i j
    change hadamardMatrix (finTwoEquiv i) (finTwoEquiv j) = _
    fin_cases i <;> fin_cases j <;>
      norm_num [hadamardMatrix, finTwoEquiv, Matrix.vandermonde_apply]
  · intro i j
    rw [eval_cons, eval_nil, mul_one]
    change normSq (hadamardMatrix (finTwoEquiv i) (finTwoEquiv j)) = _
    simp only [hadamardMatrix, map_mul, apply_ite normSq, map_one, ite_self,
      Complex.normSq_neg, one_mul, Complex.normSq_ofReal, Fintype.card_fin, Nat.cast_ofNat,
      ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end TwoLevel
end Cslib.Circuits.Linear
