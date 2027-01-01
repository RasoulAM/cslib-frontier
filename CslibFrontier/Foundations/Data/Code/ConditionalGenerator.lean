/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.List.MinMax
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.RandomLinear

/-!
# Choosing generator columns by conditional expectation

[GuruswamiRudraSudan2025, Algorithm 4.5.1 and Exercise 4.8]. The state records
the residual weight needed by each message. With n columns still free, a message
needing d more nonzero symbols fails on exactly the words of weight below d.
Multiplying the conditional expectation by q^n therefore gives an integer score.
We store the generator transposed so each choice prepends a row.
-/

public section

namespace Cslib.Code

open Finset Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ}

/-- Conditional expected number of failing messages, scaled by the number of
possible suffix words. This formula uses only binomial coefficients and field size. -/
@[expose] def completionScore (n : ℕ) (d : (Fin k → F) → ℕ) : ℕ :=
  ∑ x ∈ univ.erase 0, ∑ i ∈ range (d x), n.choose i * (Fintype.card F - 1) ^ i

/-- Subtract the weight contributed by the next generator column. -/
@[expose] def residualWeight (d : (Fin k → F) → ℕ) (v x : Fin k → F) : ℕ :=
  d x - if v ⬝ᵥ x = 0 then 0 else 1

/-- The number of nonzero messages whose image under the remaining rows fails
to attain its residual weight. At constant d this is the book's D. -/
@[expose] def lightCount (d : (Fin k → F) → ℕ) (G : Matrix (Fin n) (Fin k) F) : ℕ :=
  #((univ.erase 0).filter fun x => hammingNorm (G *ᵥ x) < d x)

/-- The threshold D < 1 means every nonzero message attains its required
weight [GuruswamiRudraSudan2025, Exercise 4.8(i)]. -/
theorem lightCount_lt_one_iff (d : (Fin k → F) → ℕ) (G : Matrix (Fin n) (Fin k) F) :
    lightCount d G < 1 ↔ ∀ x, x ≠ 0 → d x ≤ hammingNorm (G *ᵥ x) := by
  simp [lightCount, filter_eq_empty_iff]

private theorem card_light (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) :
    #{y : Fin n → F | hammingNorm y < d} =
      ∑ i ∈ range d, n.choose i * (Fintype.card F - 1) ^ i := by
  cases d with
  | zero => simp
  | succ r =>
    simpa only [Fintype.card_fin, hammingDist_zero_left, Nat.lt_succ_iff] using
      card_filter_hammingDist_le_eq_sum_choose_mul_pow (fun _ => rfl) (0 : Fin n → F) r

private theorem card_failed (x : Fin k → F) (hx : x ≠ 0) (d n : ℕ) :
    #{G : Matrix (Fin n) (Fin k) F | hammingNorm (G *ᵥ x) < d} * Fintype.card F ^ n =
      (∑ i ∈ range d, n.choose i * (Fintype.card F - 1) ^ i) * Fintype.card F ^ (k*n) := by
  let B : Finset (Fin n → F) := {y | hammingNorm y < d}
  rw [← card_light F, card_eq_sum_card_fiberwise (f := fun G => G *ᵥ x) (t := B)
    (fun G hG => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2⟩), sum_mul]
  refine (sum_congr rfl fun y hy => ?_).trans (by rw [sum_const, smul_eq_mul])
  rw [← card_filter_mulVec_eq_mul_card_pow hx y]
  congr 2
  ext G
  simp only [mem_filter, mem_univ, true_and]
  exact and_iff_right_of_imp fun he => he.symm ▸ (mem_filter.mp hy).2

/-- Exact conditional expectation over the uniform matrix of suffix columns,
with the two finite denominators cleared. -/
theorem sum_lightCount_mul_pow (n : ℕ) (d : (Fin k → F) → ℕ) :
    (∑ G : Matrix (Fin n) (Fin k) F, lightCount d G) * Fintype.card F ^ n =
      completionScore n d * Fintype.card F ^ (k*n) := by
  simp only [lightCount, card_filter]
  rw [sum_comm, sum_mul, completionScore, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← card_filter]
  exact card_failed x (mem_erase.mp hx).1 _ _

omit [Fintype F] in
private theorem norm_cons (v x : Fin k → F) (G : Matrix (Fin n) (Fin k) F) :
    hammingNorm ((of (Fin.cons v G)) *ᵥ x) =
      (if v ⬝ᵥ x = 0 then 0 else 1) + hammingNorm (G *ᵥ x) := by
  rw [hammingNorm, card_filter, Fin.sum_univ_succ, hammingNorm, card_filter]
  congr 1
  · change (if v ⬝ᵥ x ≠ 0 then 1 else 0) = _
    split <;> simp_all

private theorem lightCount_cons (d : (Fin k → F) → ℕ) (v : Fin k → F)
    (G : Matrix (Fin n) (Fin k) F) :
    lightCount d (of (Fin.cons v G)) = lightCount (residualWeight d v) G := by
  unfold lightCount
  congr 1
  ext x
  rw [mem_filter, mem_filter, norm_cons, residualWeight]
  exact and_congr_right fun _ => by omega

/-- The first minimizer in an enumeration of all possible columns. -/
@[expose] def minimizingColumn (vs : List (Fin k → F)) (n : ℕ)
    (d : (Fin k → F) → ℕ) : Fin k → F :=
  (vs.argmin fun v => completionScore n (residualWeight d v)).getD 0

/-- Fixing a minimizing column cannot increase conditional expectation. -/
theorem completionScore_minimizingColumn_le {vs : List (Fin k → F)} (hvs : ∀ v, v ∈ vs)
    (n : ℕ) (d : (Fin k → F) → ℕ) :
    completionScore n (residualWeight d (minimizingColumn vs n d)) * Fintype.card F ≤
      completionScore (n + 1) d := by
  let q := Fintype.card F
  let f := fun v => completionScore n (residualWeight d v)
  let w := minimizingColumn vs n d
  have hw : w ∈ vs.argmin f := by
    change (vs.argmin f).getD 0 ∈ vs.argmin f
    cases he : vs.argmin f with
    | none => simpa [List.argmin_eq_none.mp he] using hvs 0
    | some v => rfl
  have hmin : ∀ v, f w ≤ f v := fun v => List.le_of_mem_argmin (hvs v) hw
  let e : ((Fin k → F) × Matrix (Fin n) (Fin k) F) ≃ Matrix (Fin (n+1)) (Fin k) F :=
    ((Equiv.prodCongr (Equiv.refl _) of.symm).trans
      (Fin.consEquiv (fun _ : Fin (n+1) => Fin k → F))).trans of
  have he : ∑ G : Matrix (Fin (n+1)) (Fin k) F, lightCount d G =
      ∑ v, ∑ G : Matrix (Fin n) (Fin k) F, lightCount (residualWeight d v) G := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    exact sum_congr rfl fun v _ => sum_congr rfl fun G _ => lightCount_cons d v G
  have hs := sum_lightCount_mul_pow (n+1) d
  rw [he, pow_succ, ← mul_assoc, sum_mul, sum_congr rfl
    (fun v _ => sum_lightCount_mul_pow n (residualWeight d v)), ← sum_mul] at hs
  have hsum : q ^ k * f w ≤ ∑ v, f v := by
    simpa [q, Fintype.card_fun] using sum_le_sum (s := univ) (fun v _ => hmin v)
  apply le_of_mul_le_mul_right _ (show 0 < Fintype.card F ^ (k*(n+1)) by positivity)
  rw [← hs]
  change f w * q * q ^ (k*(n+1)) ≤ (∑ v, f v) * q ^ (k*n) * q
  rw [Nat.mul_succ, pow_add]
  exact le_trans (le_of_eq (by ring :
    f w * q * (q ^ (k*n) * q ^ k) = q ^ k * f w * q ^ (k*n) * q))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsum))

/-- Algorithm 4.5.1. Choose one column for each of the n positions, starting
from a requirement d for each message. The returned matrix acts on the left. -/
@[expose] def conditionalGenerator (vs : List (Fin k → F)) :
    (n : ℕ) → ((Fin k → F) → ℕ) → Matrix (Fin n) (Fin k) F
  | 0, _ => 0
  | n+1, d =>
    -- Evaluate the argmin before building the residual function. A partially
    -- applied function-valued definition would repeat the search on every access.
    let v := (vs.argmin fun w => completionScore n (residualWeight d w)).getD 0
    let G := conditionalGenerator vs n (residualWeight d v)
    of fun i : Fin (n + 1) => if h : i.val = 0 then v else G ⟨i.val - 1, by omega⟩

/-- The direct row lookup agrees with adjoining a row to the recursive matrix. -/
theorem conditionalGenerator_succ (vs : List (Fin k → F)) (n : ℕ)
    (d : (Fin k → F) → ℕ) :
    conditionalGenerator vs (n + 1) d =
      let v := minimizingColumn vs n d
      of (Fin.cons v (conditionalGenerator vs n (residualWeight d v))) := by
  rw [conditionalGenerator]
  ext i j
  cases i using Fin.cases <;> simp [minimizingColumn] <;> rfl

/-- A budget strictly below one expected failure guarantees success for all
messages. The terminal score counts exactly the unsatisfied requirements. -/
theorem le_hammingNorm_conditionalGenerator {vs : List (Fin k → F)} (hvs : ∀ v, v ∈ vs)
    (n : ℕ) (d : (Fin k → F) → ℕ) (h : completionScore n d < Fintype.card F ^ n)
    (x : Fin k → F) (hx : x ≠ 0) :
    d x ≤ hammingNorm (conditionalGenerator vs n d *ᵥ x) := by
  induction n generalizing d with
  | zero =>
    by_contra! hbad
    have hx' : x ∈ univ.erase (0 : Fin k → F) := by simp [hx]
    have hd : 0 ∈ range (d x) := mem_range.mpr (by omega)
    rw [pow_zero] at h
    apply h.not_ge
    unfold completionScore
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hx')
    exact le_trans (by simp) (single_le_sum (fun _ _ => Nat.zero_le _) hd)
  | succ n ih =>
    let v := minimizingColumn vs n d
    have h' : completionScore n (residualWeight d v) < Fintype.card F ^ n := by
      rw [pow_succ] at h
      exact Nat.lt_of_mul_lt_mul_right ((completionScore_minimizingColumn_le hvs n d).trans_lt h)
    have hi := ih _ h'
    rw [conditionalGenerator_succ]
    rw [norm_cons]
    rw [residualWeight] at hi
    exact Nat.sub_le_iff_le_add'.mp hi

private theorem score_lt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} (h : Fintype.card F ^ k *
      (∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i) ≤ Fintype.card F ^ n) :
    completionScore n (fun _ : Fin k → F => r + 1) < Fintype.card F ^ n := by
  rw [completionScore, sum_const, smul_eq_mul]
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ?_ ?_) h
  · simpa [Fintype.card_fun] using card_erase_lt_of_mem (mem_univ (0 : Fin k → F))
  · exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

/-- The expected number of light messages is strictly below one, after
clearing the uniform denominator [GuruswamiRudraSudan2025, Exercise 4.8(ii)]. -/
theorem sum_lightCount_lt_card (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} (h : Fintype.card F ^ k *
      (∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i) ≤ Fintype.card F ^ n) :
    (∑ G : Matrix (Fin n) (Fin k) F, lightCount (fun _ => r+1) G) <
      Fintype.card (Matrix (Fin n) (Fin k) F) := by
  apply Nat.lt_of_mul_lt_mul_right (a := Fintype.card F ^ n)
  rw [sum_lightCount_mul_pow, mul_comm (Fintype.card (Matrix _ _ _))]
  have he : Fintype.card (Matrix (Fin n) (Fin k) F) = Fintype.card F ^ (k*n) := by
    change Fintype.card (Fin n → Fin k → F) = _
    simp [pow_mul]
  rw [he]
  exact Nat.mul_lt_mul_of_pos_right (score_lt F h) (by positivity)

/-- The deterministic generator attains distance r + 1 under the finite
Gilbert–Varshamov budget. Use `pow_mul_ball_le_pow` for the entropy form. -/
theorem conditionalGenerator_gilbertVarshamov {vs : List (Fin k → F)} (hvs : ∀ v, v ∈ vs)
    {r : ℕ} (h : Fintype.card F ^ k *
      (∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i) ≤ Fintype.card F ^ n)
    (x : Fin k → F) (hx : x ≠ 0) :
    r + 1 ≤ hammingNorm (conditionalGenerator vs n (fun _ => r + 1) *ᵥ x) := by
  exact le_hammingNorm_conditionalGenerator hvs n (fun _ => r + 1) (score_lt F h) x hx

end Cslib.Code
