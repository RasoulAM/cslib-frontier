/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.Code.GuruswamiSudan
import Mathlib.Tactic.Positivity

/-!
# Reed–Solomon list recovery

Combines combinatorial list recoverability (`Cslib.Code.IsListRecoverable` in
`CslibFrontier.Foundations.Data.Code.ListDecoding`) with multi-symbol weighted Guruswami–Sudan
interpolation (`Cslib.Code.guruswamiSudanWeighted` in
`CslibFrontier.Foundations.Data.Code.GuruswamiSudan`) to establish exact integer, asymptotic, and
dimension-one list recovery for Reed–Solomon codes ([GuruswamiRudraSudan2019, §12.3, Theorem 12.3.4
& Exercise 12.6]).

## Main results

* `Cslib.Code.isListRecoverable_reedSolomon_of_lt`: exact integer Reed–Solomon list recovery under
  `n * (k - 1) * ℓ < (n - e) ^ 2`.
* `Cslib.Code.isListRecoverable_reedSolomon`: asymptotic Reed–Solomon list recovery up to
  `1 - √((k - 1) * ℓ / n) - ε` ([GuruswamiRudraSudan2019, Theorem 12.3.4]).
* `Cslib.Code.isListRecoverable_reedSolomon_one`: dimension-one Reed–Solomon list recovery up to
  `1 - ε` with list size `⌊ℓ / ε⌋₊`.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*, §12.3, Theorem 12.3.4 &
  Exercise 12.6][GuruswamiRudraSudan2019]
* Built on `CslibFrontier.Foundations.Data.Code.GuruswamiSudan` (Mayank Rathee, Samuel Schlesinger)
  and `CslibFrontier.Foundations.Data.Code.ListDecoding`.
-/

public section

namespace Cslib.Code

open Finset

variable {ι : Type*} [Fintype ι]

private theorem card_filter_eval_mem_eq_card_sigma {F : Type*} [Field F] [DecidableEq F]
    {α : ι → F} (S : ι → Finset F) (P : Polynomial F) :
    #{p : Σ i : ι, S i | P.eval (α p.1) = p.2.val} = #{i : ι | P.eval (α i) ∈ S i} := by
  refine Finset.card_bij (fun p _ => p.1)
    (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2 ▸ p.2.property⟩)
    (fun p hp q hq h => by
      rcases p with ⟨i, ⟨y, hy⟩⟩
      rcases q with ⟨j, ⟨z, hz⟩⟩
      dsimp only at h
      subst h
      have hp' : P.eval (α i) = y := (mem_filter.1 hp).2
      have hq' : P.eval (α i) = z := (mem_filter.1 hq).2
      have hyz : y = z := hp'.symm.trans hq'
      subst hyz
      rfl)
    (fun i hi => ⟨⟨i, ⟨P.eval (α i), (mem_filter.1 hi).2⟩⟩,
      mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩)

private theorem encard_reedSolomon_listRecovery_le_of_lt {F : Type*} [Field F] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) {k ℓ e m D : ℕ} (hk : 2 ≤ k)
    (he_le : e ≤ Fintype.card ι) (hD1 : D + 1 = m * (Fintype.card ι - e))
    (hineq : Fintype.card ι * (k - 1) * ℓ * m * (m + 1) < (D + 1) * (D + 2))
    (S : ι → Finset F) (hS : ∀ i, #(S i) ≤ ℓ) :
    {c ∈ (reedSolomon α k : Set (ι → F)) | #{i : ι | c i ∉ S i} ≤ e}.encard ≤
      (D / (k - 1) : ℕ) := by
  let κ := Σ i : ι, S i
  let α' : κ → F := fun p => α p.1
  let w' : κ → F := fun p => p.2.val
  have hpair : Function.Injective fun p : κ => (α' p, w' p) := by
    rintro ⟨i, ⟨y, hy⟩⟩ ⟨j, ⟨z, hz⟩⟩ h
    have hij : i = j := hα (Prod.mk.inj h).1
    subst hij
    have hyz : y = z := (Prod.mk.inj h).2
    subst hyz
    rfl
  have hκ_le : Fintype.card κ ≤ Fintype.card ι * ℓ := by
    rw [Fintype.card_sigma]
    calc ∑ i : ι, Fintype.card (S i) = ∑ i : ι, #(S i) :=
          Finset.sum_congr rfl fun i _ => Fintype.card_coe (S i)
      _ ≤ ∑ _i : ι, ℓ := Finset.sum_le_sum fun i _ => hS i
      _ = Fintype.card ι * ℓ := by simp
  have hsum_lt : (k - 1) * (∑ _p : κ, m ^ 2 + ∑ _p : κ, m) < (D + 1) * (D + 2) := by
    have hmul : (k - 1) * (∑ _p : κ, m ^ 2 + ∑ _p : κ, m) =
        Fintype.card κ * (k - 1) * m * (m + 1) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring
    rw [hmul]
    have hle : Fintype.card κ * (k - 1) * m * (m + 1) ≤
        Fintype.card ι * (k - 1) * ℓ * m * (m + 1) := by
      have : Fintype.card κ * ((k - 1) * m * (m + 1)) ≤
          (Fintype.card ι * ℓ) * ((k - 1) * m * (m + 1)) :=
        Nat.mul_le_mul_right _ hκ_le
      nlinarith
    exact hle.trans_lt hineq
  let L := guruswamiSudanWeighted α' w' (fun _ => m) k D
  have hsub : {c ∈ (reedSolomon α k : Set (ι → F)) | #{i : ι | c i ∉ S i} ≤ e} ⊆
      ((L.image fun P i => P.eval (α i) : Finset (ι → F)) : Set (ι → F)) := by
    rintro c ⟨hc, hce⟩
    obtain ⟨P, hP, rfl⟩ := mem_reedSolomon.1 hc
    dsimp only at hce
    have hpart : #{i : ι | P.eval (α i) ∈ S i} + #{i : ι | P.eval (α i) ∉ S i} = Fintype.card ι :=
      (Finset.card_filter_add_card_filter_not (s := univ) (fun i => P.eval (α i) ∈ S i)).trans
        card_univ
    have hagree : D < ∑ p ∈ {p : κ | P.eval (α' p) = w' p}, m := by
      rw [Finset.sum_const, smul_eq_mul, card_filter_eval_mem_eq_card_sigma, mul_comm]
      have hge : Fintype.card ι - e ≤ #{i : ι | P.eval (α i) ∈ S i} := by omega
      have hmul := Nat.mul_le_mul_left m hge
      rw [← hD1] at hmul
      omega
    exact mem_coe.2 (mem_image.2 ⟨P,
      (mem_guruswamiSudanWeighted_iff_of_lt hpair hk hsum_lt).2 ⟨hP, hagree⟩, rfl⟩)
  exact (Set.encard_le_encard hsub).trans <| by
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact card_image_le.trans ((Nat.le_div_iff_mul_le (by omega)).2
      card_guruswamiSudanWeighted_mul_le)

/-- **Exact integer Reed–Solomon list recovery** (algebraic step of
[GuruswamiRudraSudan2019, Theorem 12.3.4 & Exercise 12.6]). With distinct evaluation points `α`,
dimension `k ≥ 2`, input list size `ℓ`, and integer error budget `e` satisfying
`n * (k - 1) * ℓ < (n - e) ^ 2`, choosing
`m = n * (k - 1) * ℓ / ((n - e) ^ 2 - n * (k - 1) * ℓ) + 1` and `D = m * (n - e) - 1`,
`reedSolomon α k` is `(e / n, ℓ, D / (k - 1))`-list-recoverable. -/
theorem isListRecoverable_reedSolomon_of_lt {F : Type*} [Field F] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) {k ℓ e : ℕ} (hk : 2 ≤ k)
    (he : Fintype.card ι * (k - 1) * ℓ < (Fintype.card ι - e) ^ 2) :
    let n := Fintype.card ι
    let m := n * (k - 1) * ℓ / ((n - e) ^ 2 - n * (k - 1) * ℓ) + 1
    let D := m * (n - e) - 1
    IsListRecoverable (reedSolomon α k : Set (ι → F)) ((e : ℝ) / n) ℓ (D / (k - 1)) := by
  intro n m D S hS
  have he_lt : e < n := by
    by_contra h
    have hsub0 : Fintype.card ι - e = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt h)
    rw [hsub0] at he
    simp at he
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hm_eq : n * ℓ * (k - 1) = n * (k - 1) * ℓ := by ring
  obtain ⟨_, hD1, hineq⟩ := guruswamiSudan_johnson_ineq (n := n * ℓ) (d := k - 1) (t := n - e)
    (by rwa [hm_eq])
  have hineq' : n * (k - 1) * ℓ * m * (m + 1) < (D + 1) * (D + 2) := by
    simpa only [hm_eq] using hineq
  have hD1' : D + 1 = m * (n - e) := by simpa only [hm_eq] using hD1
  have hset : {c ∈ (reedSolomon α k : Set (ι → F)) |
      (#{i : ι | c i ∉ S i} : ℝ) ≤ (e : ℝ) / n * n} =
      {c ∈ (reedSolomon α k : Set (ι → F)) | #{i : ι | c i ∉ S i} ≤ e} := by
    ext c
    simp only [Set.mem_ofPred_eq, div_mul_cancel₀ _ hn0.ne', Nat.cast_le]
  rw [hset]
  exact encard_reedSolomon_listRecovery_le_of_lt hα hk he_lt.le hD1' hineq' S hS

private theorem listRecovery_mul_lt {n k ℓ e : ℕ} {ε s : ℝ} (hk : 2 ≤ k) (hℓ : 0 < ℓ)
    (hε : 0 < ε) (hn0 : 0 < n)
    (hs : s = Real.sqrt (((k - 1 : ℕ) : ℝ) * ℓ / n))
    (ht_ge : (s + ε) * n ≤ ((n - e : ℕ) : ℝ)) :
    let m := ⌊s / (2 * ε)⌋₊ + 1
    n * (k - 1) * ℓ * (m + 1) < m * (n - e) ^ 2 := by
  intro m
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hs_pos : 0 < s :=
    hs ▸ Real.sqrt_pos.2 (div_pos (mul_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 hℓ)) hnR)
  have hs2 : ((k - 1 : ℕ) : ℝ) * ℓ = s ^ 2 * n := by
    rw [hs, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hnR.ne']
  have hm_gt : s < 2 * ε * (m : ℝ) := by
    have hmc : ((m : ℕ) : ℝ) = (⌊s / (2 * ε)⌋₊ : ℝ) + 1 := by push_cast [m]; rfl
    exact hmc ▸ ((div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)).trans_eq (mul_comm _ _)
  exact_mod_cast (show (n : ℝ) * ((k - 1 : ℕ) : ℝ) * ℓ * ((m : ℝ) + 1) <
      (m : ℝ) * ((n - e : ℕ) : ℝ) ^ 2 by
    rw [mul_assoc (n : ℝ), hs2]
    nlinarith [pow_le_pow_left₀ (by positivity) ht_ge 2, mul_pos hs_pos (sq_pos_of_pos hnR),
      sq_nonneg (ε * n)])

/-- **Reed–Solomon list recovery up to `1 - √((k - 1) * ℓ / n) - ε`**
([GuruswamiRudraSudan2019, Theorem 12.3.4]). For nonempty distinct evaluation points `α`,
dimension `k ≥ 2`, input list size `ℓ`, and any `ε > 0`, `reedSolomon α k` is
`(ρ, ℓ, (⌊1 / (2 * ε)⌋₊ + 1) * n / (k - 1))`-list-recoverable for every
`ρ ≤ 1 - √((k - 1) * ℓ / n) - ε`. -/
theorem isListRecoverable_reedSolomon [Nonempty ι] {F : Type*} [Field F] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) {k ℓ : ℕ} (hk : 2 ≤ k) {ε ρ : ℝ} (hε : 0 < ε)
    (hρ : ρ ≤ 1 - Real.sqrt (((k - 1 : ℕ) : ℝ) * ℓ / Fintype.card ι) - ε) :
    IsListRecoverable (reedSolomon α k : Set (ι → F)) ρ ℓ
      ((⌊1 / (2 * ε)⌋₊ + 1) * Fintype.card ι / (k - 1)) := by
  set n : ℕ := Fintype.card ι
  have hn0 : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  intro S hS
  by_cases hρ0 : ρ < 0
  · have hemp : {c ∈ (reedSolomon α k : Set (ι → F)) |
        (#{i : ι | c i ∉ S i} : ℝ) ≤ ρ * n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun c hc => by
        linarith [hc.2, mul_neg_of_neg_of_pos hρ0 hnR,
          Nat.cast_nonneg (α := ℝ) #{i : ι | c i ∉ S i}]
    rw [hemp, Set.encard_empty]
    exact zero_le
  push Not at hρ0
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hρ1 : ρ < 1 := by
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.sqrt_zero, sub_zero] at hρ
      linarith
    have hemp : {c ∈ (reedSolomon α k : Set (ι → F)) |
        (#{i : ι | c i ∉ S i} : ℝ) ≤ ρ * n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun c hc => by
        have hS0 : ∀ i, S i = ∅ := fun i => Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hS i))
        have hall : #{i : ι | c i ∉ S i} = n := by simp [hS0, n]
        have hce := hc.2
        rw [hall] at hce
        nlinarith
    rw [hemp, Set.encard_empty]
    exact zero_le
  set s : ℝ := Real.sqrt (((k - 1 : ℕ) : ℝ) * ℓ / n)
  have hs_le : s ≤ 1 := by linarith
  set e : ℕ := ⌊ρ * n⌋₊
  have he_le_R : (e : ℝ) ≤ ρ * n := Nat.floor_le (mul_nonneg hρ0 hnR.le)
  have he_lt : e < n :=
    Nat.cast_lt.1 (he_le_R.trans_lt (by
      nlinarith [Real.sqrt_nonneg (((k - 1 : ℕ) : ℝ) * ℓ / n)]))
  set m : ℕ := ⌊s / (2 * ε)⌋₊ + 1
  set D : ℕ := m * (n - e) - 1
  have hD1 : D + 1 = m * (n - e) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (by omega))
  have ht_ge : (s + ε) * n ≤ ((n - e : ℕ) : ℝ) := by
    rw [Nat.cast_sub he_lt.le]
    nlinarith
  have hlt : n * (k - 1) * ℓ * (m + 1) < m * (n - e) ^ 2 :=
    listRecovery_mul_lt hk hℓ hε hn0 rfl ht_ge
  have hineq : n * (k - 1) * ℓ * m * (m + 1) < (D + 1) * (D + 2) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos _ : 0 < m)
    have hD2 : D + 2 = m * (n - e) + 1 := by omega
    rw [hD1, hD2]
    nlinarith
  have hsub : {c ∈ (reedSolomon α k : Set (ι → F)) |
      (#{i : ι | c i ∉ S i} : ℝ) ≤ ρ * n} ⊆
      {c ∈ (reedSolomon α k : Set (ι → F)) | #{i : ι | c i ∉ S i} ≤ e} :=
    fun c ⟨hc, hce⟩ => ⟨hc, Nat.le_floor hce⟩
  have hm_le : m ≤ ⌊1 / (2 * ε)⌋₊ + 1 :=
    Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right hs_le (by positivity))) 1
  have hD_le : D ≤ (⌊1 / (2 * ε)⌋₊ + 1) * n :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul hm_le (Nat.sub_le n e))
  exact (Set.encard_le_encard hsub).trans
    ((encard_reedSolomon_listRecovery_le_of_lt hα hk he_lt.le hD1 hineq S hS).trans
      (Nat.cast_le.2 (Nat.div_le_div_right hD_le)))

/-- **Dimension-one Reed–Solomon list recovery.** Constant polynomials (`reedSolomon α 1`) are
`(ρ, ℓ, ⌊ℓ / ε⌋₊)`-list-recoverable for every `ε > 0` and `ρ ≤ 1 - ε`. -/
theorem isListRecoverable_reedSolomon_one [Nonempty ι] {F : Type*} [Field F] [DecidableEq F]
    {α : ι → F} {ℓ : ℕ} {ε ρ : ℝ} (hε : 0 < ε) (hρ : ρ ≤ 1 - ε) :
    IsListRecoverable (reedSolomon α 1 : Set (ι → F)) ρ ℓ ⌊(ℓ : ℝ) / ε⌋₊ := by
  set n : ℕ := Fintype.card ι
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  refine isListRecoverable_iff_forall_finset.2 fun S hS B hB => ?_
  have hconst : ∀ c ∈ B, ∃ a : F, c = fun _ => a := fun c hc => by
    obtain ⟨P, hP, rfl⟩ := mem_reedSolomon.1 (hB hc).1
    have hdeg0 : P.natDegree = 0 := by
      rcases eq_or_ne P 0 with rfl | hne
      · simp
      · have := (Polynomial.natDegree_lt_iff_degree_lt hne).2 hP
        omega
    refine ⟨P.coeff 0, funext fun i => ?_⟩
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    rw [Polynomial.eval_C]
  have hlow : (#B : ℝ) * (ε * n) ≤ ∑ c ∈ B, (#{i : ι | c i ∈ S i} : ℝ) := by
    calc (#B : ℝ) * (ε * n) = ∑ _c ∈ B, (ε * n) := by simp
      _ ≤ ∑ c ∈ B, (#{i : ι | c i ∈ S i} : ℝ) := Finset.sum_le_sum fun c hc => by
          have hcast : (#{i : ι | c i ∈ S i} : ℝ) + (#{i : ι | c i ∉ S i} : ℝ) = n := by
            exact_mod_cast
              (Finset.card_filter_add_card_filter_not (s := univ) (fun i : ι => c i ∈ S i)).trans
                card_univ
          nlinarith [(hB hc).2]
  have hswap : ∑ c ∈ B, #{i : ι | c i ∈ S i} = ∑ i : ι, #{c ∈ B | c i ∈ S i} := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hup : ∑ i : ι, #{c ∈ B | c i ∈ S i} ≤ n * ℓ := by
    calc ∑ i : ι, #{c ∈ B | c i ∈ S i}
        ≤ ∑ i : ι, #(S i) := Finset.sum_le_sum fun i _ => by
          refine Finset.card_le_card_of_injOn (fun c => c i)
            (fun c hc => (mem_filter.1 hc).2) (fun c₁ hc₁ c₂ hc₂ heq => ?_)
          obtain ⟨a₁, rfl⟩ := hconst c₁ (mem_filter.1 hc₁).1
          obtain ⟨a₂, rfl⟩ := hconst c₂ (mem_filter.1 hc₂).1
          exact congrArg (fun a _ => a) heq
      _ ≤ ∑ _i : ι, ℓ := Finset.sum_le_sum fun i _ => hS i
      _ = n * ℓ := by simp [n]
  have hsum_le : (#B : ℝ) * (ε * n) ≤ (n : ℝ) * (ℓ : ℝ) := by
    have hupR : (∑ c ∈ B, (#{i : ι | c i ∈ S i} : ℝ)) ≤ (n : ℝ) * (ℓ : ℝ) := by
      exact_mod_cast hswap ▸ hup
    exact hlow.trans hupR
  exact Nat.le_floor ((le_div_iff₀ hε).2 (le_of_mul_le_mul_right (by linarith) hnR))

end Cslib.Code
