/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.FieldDivision
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial approximations from the extended Euclidean algorithm

For polynomials `a` and `b` over a field with `deg b < deg a`, the successive remainders
and Bézout coefficients recover reduced solutions to `t * b ≡ r (mod a)` of small degree.
The trace includes the first zero remainder. Mathlib's `EuclideanDomain.xgcdAux` uses
the same updates but returns only the last row with nonzero remainder.

## Main definitions

* `Cslib.PolynomialEuclid.row` records a remainder and both coefficients. Index `0`
  represents Roth's index `-1`, and index `i + 1` represents his `i`.
* `Cslib.PolynomialEuclid.stopIndex` selects the first remainder below a given degree
  cutoff, using Roth's index. These are mathematical definitions without a runtime claim.

## Main results

* `bezout` and `degree_identity` give the Bézout and degree identities.
* `exists_mul_approximation` writes every solution of small degree as a multiple of a row, and
  `exists_approximation` recovers reduced solutions up to a common nonzero scalar.
* `exists_mul_approximation_at_cutoff` and `approximation_at_cutoff` do so at any admissible
  cutoff. `approximation_at_half`
  is the cutoff at half the degree of the modulus, including odd degrees and a zero numerator.

## References

* [Roth2006], §6.4, Figure 6.1, Lemma 6.2 and Propositions 6.3–6.4, pp. 191–194, and
  Problem 6.10, p. 207.
-/

public section

open Polynomial

namespace Cslib.PolynomialEuclid

variable {F : Type*} [Field F]

/-- One row of the extended Euclidean algorithm. -/
structure Row (F : Type*) [Field F] where
  /-- Remainder. -/
  r : F[X]
  /-- Coefficient of the first input. -/
  s : F[X]
  /-- Coefficient of the second input. -/
  t : F[X]

open Classical in
/-- [Roth2006], Figure 6.1, p. 191. The two initial rows have indices `0` and `1`.
Repeat the terminal row once the remainder vanishes. -/
@[expose] noncomputable def row (a b : F[X]) : ℕ → Row F
  | 0 => ⟨a, 1, 0⟩
  | 1 => ⟨b, 0, 1⟩
  | i + 2 =>
    let prev := row a b i
    let cur := row a b (i + 1)
    let q := prev.r / cur.r
    if cur.r = 0 then cur else ⟨prev.r % cur.r, prev.s - q * cur.s, prev.t - q * cur.t⟩

variable {a b t r : F[X]} {i k : ℕ}

/-- [Roth2006], Lemma 6.2(i), p. 192, including the initial and terminal rows. -/
theorem bezout (a b : F[X]) (i : ℕ) :
    (row a b i).s * a + (row a b i).t * b = (row a b i).r := by
  induction i using Nat.twoStepInduction with
  | zero | one => simp [row]
  | more i hp hc =>
    rw [row]
    dsimp only
    split
    · exact hc
    · dsimp only
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      linear_combination hp - ((row a b i).r / (row a b (i + 1)).r) * hc

private theorem degree_step (hab : b.degree < a.degree) (i : ℕ) :
    (row a b (i + 1)).r.degree ≤ (row a b i).r.degree ∧
      ((row a b i).r ≠ 0 → (row a b (i + 1)).r.degree < (row a b i).r.degree) := by
  cases i with
  | zero => exact ⟨hab.le, fun _ => hab⟩
  | succ i =>
    rw [row]
    dsimp only
    split <;> rename_i h
    · exact ⟨le_rfl, fun hn => (hn h).elim⟩
    · exact ⟨(degree_mod_lt _ h).le, fun _ => degree_mod_lt _ h⟩

/-- After the first zero remainder the extended trace stays at degree `⊥`. -/
theorem antitone_degree (hab : b.degree < a.degree) :
    Antitone fun i => (row a b i).r.degree :=
  antitone_nat_of_succ_le fun i => (degree_step hab i).1

private theorem prev_ne_zero (hab : b.degree < a.degree) (hi : (row a b (i + 1)).r ≠ 0) :
    (row a b i).r ≠ 0 :=
  ne_zero_of_degree_gt <|
    (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hi)).trans_le (degree_step hab i).1

/-- [Roth2006], Lemma 6.2(ii), p. 192. A nonzero previous remainder places the
current row in the range `0,…,ν+1` of source indices. -/
theorem degree_identity (hab : b.degree < a.degree) (hi : (row a b i).r ≠ 0) :
    (row a b (i + 1)).t.degree + (row a b i).r.degree = a.degree ∧
      (row a b i).t.degree < (row a b (i + 1)).t.degree := by
  induction i with
  | zero => simp [row]
  | succ i ih =>
    have hp := prev_ne_zero hab hi
    obtain ⟨hsum, hlt⟩ := ih hp
    have hr := (degree_step hab i).2 hp
    have hq := degree_add_div hi hr.le
    have hpos : 0 < ((row a b i).r / (row a b (i + 1)).r).degree := by
      by_contra! h
      exact hr.not_ge (hq ▸ add_le_of_nonpos_right h)
    have hmul : (row a b (i + 1)).t.degree <
        ((row a b i).r / (row a b (i + 1)).r * (row a b (i + 1)).t).degree := by
      rw [degree_mul]
      simpa only [zero_add] using WithBot.add_lt_add_right (ne_bot_of_gt hlt) hpos
    simp only [row, ite_eq_right hi]
    rw [degree_sub_eq_right_of_degree_lt (hlt.trans hmul)]
    refine ⟨?_, hmul⟩
    rw [degree_mul, add_comm _ (row a b (i + 1)).r.degree, ← add_assoc, hq, add_comm, hsum]

private theorem natDegree_identity (hab : b.degree < a.degree) (hi : (row a b i).r ≠ 0) :
    (row a b (i + 1)).t.natDegree + (row a b i).r.natDegree = a.natDegree := by
  obtain ⟨he, ht⟩ := degree_identity hab hi
  rwa [degree_eq_natDegree (ne_zero_of_degree_gt ht), degree_eq_natDegree hi,
    degree_eq_natDegree (ne_zero_of_degree_gt hab), ← Nat.cast_add, Nat.cast_inj] at he

/-- A nonzero remainder at index `i` has lost at least `i` degrees. -/
theorem degree_drop (hab : b.degree < a.degree) (hi : (row a b i).r ≠ 0) :
    (row a b i).r.natDegree + i ≤ a.natDegree := by
  induction i with
  | zero => simp [row]
  | succ i ih =>
    have hp := prev_ne_zero hab hi
    have := ih hp
    have := natDegree_lt_natDegree hi ((degree_step hab i).2 hp)
    omega

/-- First source index `i ≥ 0` with `deg rᵢ < k`, searching through `deg a` divisions.
For inputs satisfying `deg b < deg a`, the last test succeeds even when `k = 0`. -/
noncomputable def stopIndex (a b : F[X]) (k : ℕ) : ℕ :=
  Nat.find (show ∃ i, (row a b (i + 1)).r.degree < ↑k ∨ i = a.natDegree from
    ⟨a.natDegree, Or.inr rfl⟩)

/-- The stopping rule uses at most `deg a` Euclidean divisions. -/
theorem stopIndex_le (a b : F[X]) (k : ℕ) : stopIndex a b k ≤ a.natDegree :=
  Nat.find_min' _ (Or.inr rfl)

/-- The stopping row and its predecessor straddle the degree cutoff. -/
theorem stopIndex_spec (hab : b.degree < a.degree) (hk : k ≤ a.natDegree) :
    (row a b (stopIndex a b k + 1)).r.degree < ↑k ∧
      ↑k ≤ (row a b (stopIndex a b k)).r.degree := by
  constructor
  · unfold stopIndex
    generalize_proofs h
    refine (Nat.find_spec h).elim id fun he => ?_
    rw [he]
    by_contra! hle
    have hz := ne_zero_of_degree_gt (WithBot.bot_lt_coe k |>.trans_le hle)
    have := degree_drop hab hz
    omega
  · cases he : stopIndex a b k with
    | zero =>
      change ↑k ≤ a.degree
      rw [degree_eq_natDegree (ne_zero_of_degree_gt hab)]
      exact WithBot.coe_le_coe.mpr hk
    | succ j =>
      have hj : j < stopIndex a b k := he.symm ▸ Nat.lt_succ_self j
      exact le_of_not_gt fun h => Nat.find_min _ hj (Or.inl h)

/-- The cutoff determines a unique source index, including cutoff zero. -/
theorem existsUnique_crossing (hab : b.degree < a.degree) (hk : k ≤ a.natDegree) :
    ∃! i, (row a b (i + 1)).r.degree < ↑k ∧ ↑k ≤ (row a b i).r.degree := by
  have hs := stopIndex_spec hab hk
  have hm := antitone_degree hab
  refine ⟨stopIndex a b k, hs, fun i hi => le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun h => hs.1.not_ge (hi.2.trans (hm h))
  · exact le_of_not_gt fun h => hi.1.not_ge (hs.2.trans (hm h))

/-- Up to any division with nonzero divisor, the sum of quotient coefficient counts
is at most twice the degree of the resulting coefficient of `b`. -/
theorem sum_degree_drop_le (hab : b.degree < a.degree) (hi : (row a b i).r ≠ 0) :
    ∑ j ∈ Finset.range i, ((row a b j).r.natDegree - (row a b (j + 1)).r.natDegree + 1) ≤
      2 * (row a b (i + 1)).t.natDegree := by
  have hsum : (∑ j ∈ Finset.range i,
      ((row a b j).r.natDegree - (row a b (j + 1)).r.natDegree + 1)) +
      (row a b i).r.natDegree = a.natDegree + i := by
    clear hi
    induction i with
    | zero => simp [row]
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have := natDegree_le_natDegree (degree_step hab i).1
      omega
  have := natDegree_identity hab hi
  have := degree_drop hab hi
  omega

/-- The two coefficients of every row are coprime, also after the remainder vanishes. -/
private theorem isCoprime_coefficients (a b : F[X]) (i : ℕ) :
    IsCoprime (row a b i).s (row a b i).t := by
  have bez {x y z w : F[X]} (h : IsUnit (x * w - z * y)) : IsCoprime x y := by
    obtain ⟨u, hu⟩ := h
    refine ⟨↑u⁻¹ * w, -(↑u⁻¹ * z), ?_⟩
    linear_combination u.inv_mul - (↑u⁻¹ : F[X]) * hu
  suffices h : IsUnit ((row a b i).s * (row a b (i + 1)).t -
      (row a b (i + 1)).s * (row a b i).t) ∨ IsCoprime (row a b i).s (row a b i).t ∧
        (row a b (i + 1)).r = 0 ∧ row a b i = row a b (i + 1) by
    exact h.elim bez And.left
  induction i with
  | zero => left; simp [row]
  | succ i ih =>
    by_cases h0 : (row a b (i + 1)).r = 0
    · right
      have he : row a b (i + 1 + 1) = row a b (i + 1) := by rw [row]; simp [h0]
      rw [he]
      refine ⟨?_, h0, rfl⟩
      rcases ih with h | h
      · exact bez (w := -(row a b i).t) (z := -(row a b i).s) (by convert h using 1; ring)
      · exact h.2.2 ▸ h.1
    · left
      rcases ih with h | h
      · have hs : (row a b (i + 1 + 1)) = ⟨(row a b i).r % (row a b (i + 1)).r,
            (row a b i).s - (row a b i).r / (row a b (i + 1)).r * (row a b (i + 1)).s,
            (row a b i).t - (row a b i).r / (row a b (i + 1)).r * (row a b (i + 1)).t⟩ := by
          rw [row]; simp [h0]
        rw [hs]
        convert h.neg using 1
        ring
      · exact (h0 h.2.1).elim

/-- [Roth2006], Problem 6.10, p. 207. Without coprimality, every solution of small degree is a
common polynomial multiple of one row. The hypothesis `hab` is the convention of Figure 6.1.
The hypothesis `hra` follows from `hs` when `t ≠ 0`. It is
needed, since `t = 0` and `r = a` satisfy the other conditions. -/
theorem exists_mul_approximation (hab : b.degree < a.degree) (hra : r.degree < a.degree)
    (hs : t.degree + r.degree < a.degree) (hd : a ∣ t * b - r) :
    ∃ i, (row a b (i + 1)).r.degree ≤ r.degree ∧ r.degree < (row a b i).r.degree ∧
      ∃ c : F[X], t = c * (row a b (i + 1)).t ∧ r = c * (row a b (i + 1)).r := by
  obtain ⟨i, hle, hlt⟩ : ∃ i, (row a b (i + 1)).r.degree ≤ r.degree ∧
      r.degree < (row a b i).r.degree := by
    by_cases hr : r = 0
    · obtain ⟨i, hi, hi'⟩ := (existsUnique_crossing hab (Nat.zero_le _)).exists
      refine ⟨i, ?_, ?_⟩
      · have h0 : (row a b (i + 1)).r = 0 := by
          by_contra h0
          exact (zero_le_degree_iff.mpr h0).not_gt (by simpa using hi)
        rw [h0, degree_zero]; exact bot_le
      · rw [hr, degree_zero]; exact (WithBot.bot_lt_coe 0).trans_le hi'
    · obtain ⟨i, hlo, hhi⟩ :=
        (existsUnique_crossing hab (Nat.succ_le_of_lt (natDegree_lt_natDegree hr hra))).exists
      refine ⟨i, ?_, (degree_eq_natDegree hr).trans_lt
        ((WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)).trans_le hhi)⟩
      rw [degree_eq_natDegree hr]
      exact degree_le_of_natDegree_le (natDegree_le_pred_of_degree_lt hlo)
  refine ⟨i, hle, hlt, ?_⟩
  obtain ⟨he, ht'⟩ := degree_identity hab (ne_zero_of_degree_gt hlt)
  obtain ⟨s, hs'⟩ := hd
  have hcross : t * (row a b (i + 1)).r = (row a b (i + 1)).t * r := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_degree_lt (p := a)
    · refine ⟨t * (row a b (i + 1)).s + (row a b (i + 1)).t * s, ?_⟩
      linear_combination -t * bezout a b (i + 1) + (row a b (i + 1)).t * hs'
    · apply (degree_sub_le _ _).trans_lt
      rw [degree_mul, degree_mul]
      exact max_lt ((add_le_add_right hle _).trans_lt hs)
        ((WithBot.add_lt_add_left (ne_bot_of_gt ht') hlt).trans_eq he)
  have hcoef : t * (row a b (i + 1)).s = (row a b (i + 1)).t * -s := by
    apply mul_right_cancel₀ (ne_zero_of_degree_gt hab)
    linear_combination t * bezout a b (i + 1) + hcross - (row a b (i + 1)).t * hs'
  obtain ⟨c, hc⟩ := (isCoprime_coefficients a b (i + 1)).symm.dvd_of_dvd_mul_right
    (Dvd.intro _ hcoef.symm)
  refine ⟨c, by rw [hc, mul_comm], mul_left_cancel₀ (ne_zero_of_degree_gt ht') ?_⟩
  rw [← hcross, hc]; ring

/-- [Roth2006], Proposition 6.3, pp. 192–193, including the zero numerator case on
p. 193. Coprimality, the strict sum of degrees and divisibility are (C1)–(C3).
The index also satisfies the two inequalities of (6.14). -/
theorem exists_approximation (hab : b.degree < a.degree) (ht : t ≠ 0) (hc : IsCoprime t r)
    (hs : t.degree + r.degree < a.degree) (hd : a ∣ t * b - r) :
    ∃ i, (row a b (i + 1)).r.degree ≤ r.degree ∧ r.degree < (row a b i).r.degree ∧
      ∃ c : F, c ≠ 0 ∧ t = C c * (row a b (i + 1)).t ∧ r = C c * (row a b (i + 1)).r := by
  have hra : r.degree < a.degree := by
    have h := hs
    rw [← degree_mul, mul_comm] at h
    exact (degree_le_mul_left r ht).trans_lt h
  obtain ⟨i, hle, hlt, c, hct, hcr⟩ := exists_mul_approximation hab hra hs hd
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.mp
    (hc.isUnit_of_dvd' (hct ▸ dvd_mul_right _ _) (hcr ▸ dvd_mul_right _ _))
  exact ⟨i, hle, hlt, u, hu.ne_zero, hct, hcr⟩

/-- Stop at any cutoff `k` with `deg t + k ≤ deg a` and `deg r < k`. A solution that need not be
reduced is a multiple of the row selected by `stopIndex_spec`. -/
theorem exists_mul_approximation_at_cutoff (hab : b.degree < a.degree)
    (hd : a ∣ t * b - r) (htd : t.natDegree + k ≤ a.natDegree) (hrd : r.degree < ↑k) :
    ∃ c : F[X], t = c * (row a b (stopIndex a b k + 1)).t ∧
      r = c * (row a b (stopIndex a b k + 1)).r := by
  have hk : k ≤ a.natDegree := by omega
  have ha := ne_zero_of_degree_gt hab
  have hra : r.degree < a.degree :=
    hrd.trans_le ((Nat.cast_le.mpr hk).trans_eq (degree_eq_natDegree ha).symm)
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_mul, zero_sub, dvd_neg] at hd
    exact ⟨0, by simp, by simp [eq_zero_of_dvd_of_degree_lt hd hra]⟩
  have hs : t.degree + r.degree < a.degree := by
    apply (WithBot.add_lt_add_left (degree_ne_bot.mpr ht) hrd).trans_le
    rw [degree_eq_natDegree ht, degree_eq_natDegree ha, ← Nat.cast_add, Nat.cast_le]
    exact htd
  obtain ⟨i, hle, hprev, c, hct, hcr⟩ := exists_mul_approximation hab hra hs hd
  have hi := ne_zero_of_degree_gt hprev
  have htd' := natDegree_le_of_dvd (hct ▸ dvd_mul_left _ c) ht
  have hge : ↑k ≤ (row a b i).r.degree := by
    have := natDegree_identity hab hi
    rw [degree_eq_natDegree hi, Nat.cast_le]
    omega
  rw [(existsUnique_crossing hab hk).unique (stopIndex_spec hab hk) ⟨hle.trans_lt hrd, hge⟩]
  exact ⟨c, hct, hcr⟩

/-- Stop at any cutoff `k` with `deg t + k ≤ deg a` and `deg r < k`. The row selected by
`stopIndex_spec` recovers both polynomials, including a zero numerator. -/
theorem approximation_at_cutoff (hab : b.degree < a.degree) (hc : IsCoprime t r)
    (hd : a ∣ t * b - r) (htd : t.natDegree + k ≤ a.natDegree) (hrd : r.degree < ↑k) :
    ∃ c : F, c ≠ 0 ∧ t = C c * (row a b (stopIndex a b k + 1)).t ∧
      r = C c * (row a b (stopIndex a b k + 1)).r := by
  obtain ⟨c, hct, hcr⟩ := exists_mul_approximation_at_cutoff hab hd htd hrd
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.mp
    (hc.isUnit_of_dvd' (hct ▸ dvd_mul_right _ _) (hcr ▸ dvd_mul_right _ _))
  exact ⟨u, hu.ne_zero, hct, hcr⟩

/-- [Roth2006], Proposition 6.4, pp. 193–194. The half-degree inequalities mean
`deg t ≤ ⌊deg a / 2⌋` and `deg r < ⌈deg a / 2⌉`. The unique crossing given by
`existsUnique_crossing` and selected by `stopIndex_spec` recovers both polynomials.
The result includes the zero numerator. -/
theorem approximation_at_half (hab : b.degree < a.degree) (hc : IsCoprime t r)
    (hd : a ∣ t * b - r) (htd : t.natDegree ≤ a.natDegree / 2)
    (hrd : r.degree < ↑((a.natDegree + 1) / 2)) :
    ∃ c : F, c ≠ 0 ∧
      t = C c * (row a b (stopIndex a b ((a.natDegree + 1) / 2) + 1)).t ∧
      r = C c * (row a b (stopIndex a b ((a.natDegree + 1) / 2) + 1)).r :=
  approximation_at_cutoff hab hc hd (by omega) hrd

-- Equality at the cutoff continues the loop. A zero remainder stops it even at cutoff zero.
private example {k : ℕ} (hk : k ≤ 2) : stopIndex (X ^ 3 : F[X]) (X ^ 2) k = 1 := by
  have hab : (X ^ 2 : F[X]).degree < (X ^ 3 : F[X]).degree := by
    apply degree_lt_degree
    rw [natDegree_X_pow, natDegree_X_pow]
    decide
  have hk' : k ≤ (X ^ 3 : F[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  apply (existsUnique_crossing hab hk').unique (stopIndex_spec hab hk')
  have hd : (X ^ 3 : F[X]) % (X ^ 2) = 0 :=
    EuclideanDomain.mod_eq_zero.mpr (pow_dvd_pow _ (by decide))
  simp [row, hd, hk]

end Cslib.PolynomialEuclid
