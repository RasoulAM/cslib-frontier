/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import CslibFrontier.Foundations.Data.Code.HammingBound

/-!
# Weight counts in perfect codes

In a perfect code containing zero, the weight-`e+1` words are partitioned
among balls centered at weight-`2e+1` codewords. The words in each
intersection are the restrictions of its center to `e+1` support positions.
-/

public section

namespace Cslib.Code.TietavainenGolay

open Finset

private theorem support_subset_agree_of_weight_eq_add {α : Type*} [Zero α] [DecidableEq α]
    {n s e : ℕ} {y c : Fin n → α} (hc : codeWordWeight c = s + e)
    (hy : codeWordWeight y = s) (hd : codeWordDist y c ≤ e) :
    ∀ i, y i ≠ 0 → y i = c i := by
  let S := univ.filter fun i => c i ≠ 0
  let T := univ.filter fun i => y i ≠ 0
  let D := univ.filter fun i => y i ≠ c i
  have hsub : S ⊆ T ∪ D := by
    intro i hi
    have hn := (mem_filter.mp hi).2
    by_cases h : y i = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun heq => hn (heq.symm.trans h)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hle := card_le_card hsub
  have hcards := card_union_add_card_inter T D
  change S.card = s + e at hc
  change T.card = s at hy
  change D.card ≤ e at hd
  have hin : T ∩ D = ∅ := card_eq_zero.mp (by omega)
  intro i hi
  by_contra hne
  have hmem : i ∈ T ∩ D :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  exact notMem_empty i (hin ▸ hmem)

/-- A word of weight `s+e` has exactly `(s+e).choose s` words of weight `s` within distance
`e`. Each is obtained by retaining exactly `s` nonzero symbols. This is the fiber count
in Roth's Chapter 4, Problems 4.9 and 4.10. -/
theorem card_filter_weight_eq_dist_le_of_weight_eq_add {α : Type*}
    [Zero α] [Fintype α] [DecidableEq α] {n s e : ℕ} (c : Fin n → α)
    (hc : codeWordWeight c = s + e) :
    (univ.filter fun y => codeWordWeight y = s ∧ codeWordDist y c ≤ e).card =
      (s + e).choose s := by
  classical
  let S := univ.filter fun i => c i ≠ 0
  change S.card = s + e at hc
  rw [← hc, ← card_powersetCard]
  refine card_bij (fun y _ => univ.filter fun i => y i ≠ 0) ?_ ?_ ?_
  · intro y hy
    have hs := (mem_filter.mp hy).2
    have hag := support_subset_agree_of_weight_eq_add hc hs.1 hs.2
    refine mem_powersetCard.mpr ⟨fun i hi => ?_, hs.1⟩
    have hne := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, fun h => hne ((hag i hne).trans h)⟩
  · intro y hy z hz heq
    have hs := (mem_filter.mp hy).2
    have ht := (mem_filter.mp hz).2
    have hyag := support_subset_agree_of_weight_eq_add hc hs.1 hs.2
    have hzag := support_subset_agree_of_weight_eq_add hc ht.1 ht.2
    funext i
    have hm : y i ≠ 0 ↔ z i ≠ 0 := by
      have hmem := congrArg (fun T : Finset (Fin n) => i ∈ T) heq
      simpa only [mem_filter, mem_univ, true_and] using iff_of_eq hmem
    by_cases hi : y i = 0
    · exact hi.trans ((not_not.mp fun hz => hm.mpr hz hi)).symm
    · exact (hyag i hi).trans (hzag i (hm.mp hi)).symm
  · intro T hT
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
    let y (i : Fin n) := if i ∈ T then c i else 0
    have hsup : (univ.filter fun i => y i ≠ 0) = T := by
      ext i
      by_cases hi : i ∈ T
      · simp [y, hi, (mem_filter.mp (hsub hi)).2]
      · simp [y, hi]
    have hdist : (univ.filter fun i => y i ≠ c i) = S \ T := by
      ext i
      by_cases hi : i ∈ T <;> simp [y, S, hi, ne_comm]
    have hdy : codeWordDist y c ≤ e := by
      change (univ.filter fun i => y i ≠ c i).card ≤ e
      rw [hdist, card_sdiff_of_subset hsub, hc, hcard]
      omega
    exact ⟨y, mem_filter.mpr
      ⟨mem_univ _, ⟨by rw [codeWordWeight, hsup, hcard], hdy⟩⟩, hsup⟩

private theorem card_biUnion_weight_eq_inter_ball
    {α : Type*} [Zero α] [Fintype α] [DecidableEq α] {n s e : ℕ}
    (C : Finset (Fin n → α)) (hw : ∀ c ∈ C, codeWordWeight c = s + e)
    (hd : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 * e < codeWordDist c d) :
    (C.biUnion fun c => univ.filter fun y =>
      codeWordWeight y = s ∧ codeWordDist y c ≤ e).card =
        C.card * (s + e).choose s := by
  classical
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α)) (fun c =>
      univ.filter fun y => codeWordWeight y = s ∧ codeWordDist y c ≤ e) := by
    intro c hc d hd' hne
    refine Finset.disjoint_left.mpr fun y hy hz => ?_
    have htri := codeWordDist_triangle c y d
    rw [codeWordDist_comm c y] at htri
    have hcy := (mem_filter.mp hy).2.2
    have hdy := (mem_filter.mp hz).2.2
    have hsep := hd c hc d hd' hne
    omega
  rw [card_biUnion hdisj, sum_congr rfl fun c hc => card_filter_weight_eq_dist_le_of_weight_eq_add
    c (hw c hc), sum_const, smul_eq_mul]

/-- A constant-weight code of weight `s+e` and minimum distance exceeding `2e`
has at most one radius-`e` ball through each word of weight `s`. With `s=e+1`,
this is Roth's Chapter 4, Problem 4.10(1), with the denominator cleared. -/
theorem card_mul_choose_le_of_constant_weight_of_pairwise_dist
    {α : Type*} [Zero α] [Fintype α] [DecidableEq α] {n s e : ℕ}
    (C : Finset (Fin n → α)) (hw : ∀ c ∈ C, codeWordWeight c = s + e)
    (hd : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 * e < codeWordDist c d) :
    C.card * (s + e).choose s ≤ n.choose s * (Fintype.card α - 1) ^ s := by
  classical
  have hweight := card_filter_hammingNorm_eq_choose_mul_pow (ι := Fin n) (α := α) s
  rw [Fintype.card_fin] at hweight
  change (univ.filter fun y : Fin n → α => codeWordWeight y = s).card = _ at hweight
  rw [← hweight, ← card_biUnion_weight_eq_inter_ball C hw hd]
  apply card_le_card
  intro y hy
  obtain ⟨_, _, hy⟩ := mem_biUnion.mp hy
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.1⟩

/-- The number of weight-`2e+1` words in an `e`-perfect code containing zero
is `C(n,e+1)(q-1)^(e+1) / C(2e+1,e)`. This is Roth's Chapter 4, Problem 4.9,
with the denominator cleared. -/
theorem card_filter_weight_eq_minDist_of_isPerfectCode
    {α : Type*} [Zero α] [Fintype α] [DecidableEq α] {n e : ℕ}
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) (hzero : 0 ∈ C) :
    (C.filter fun c => codeWordWeight c = 2 * e + 1).card * (2 * e + 1).choose e =
      n.choose (e + 1) * (Fintype.card α - 1) ^ (e + 1) := by
  classical
  let W := C.filter fun c => codeWordWeight c = 2 * e + 1
  have hw : ∀ c ∈ W, codeWordWeight c = (e + 1) + e := by
    intro c hc
    have hm := (mem_filter.mp hc).2
    omega
  have hd : ∀ c ∈ W, ∀ d ∈ W, c ≠ d → 2 * e < codeWordDist c d := by
    intro c hc d hd hne
    have h := minDist_of_isPerfectCode hC (mem_filter.mp hc).1 (mem_filter.mp hd).1 hne
    omega
  have hpartition : W.biUnion (fun c => univ.filter fun y =>
      codeWordWeight y = (e + 1) ∧ codeWordDist y c ≤ e) =
      univ.filter fun y => codeWordWeight y = e + 1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨_, _, hy⟩ := mem_biUnion.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.1⟩
    · intro hy
      obtain ⟨c, ⟨hc, hdy⟩, _⟩ := hC y
      have hwy := (mem_filter.mp hy).2
      have hc0 : c ≠ 0 := by
        intro heq
        rw [heq, codeWordDist_zero, hwy] at hdy
        omega
      have hlow := minDist_of_isPerfectCode hC hc hzero hc0
      have htri := codeWordDist_triangle c y 0
      rw [codeWordDist_comm c y, codeWordDist_zero, codeWordDist_zero, hwy] at htri
      rw [codeWordDist_zero] at hlow
      have hcw : codeWordWeight c = 2 * e + 1 := by omega
      exact mem_biUnion.mpr
        ⟨c, mem_filter.mpr ⟨hc, hcw⟩, mem_filter.mpr ⟨mem_univ _, hwy, hdy⟩⟩
  have hsym : ((e + 1) + e).choose (e + 1) = (2 * e + 1).choose e := by
    calc
      ((e + 1) + e).choose (e + 1) = ((e + 1) + e).choose e := Nat.choose_symm_of_eq_add rfl
      _ = (2 * e + 1).choose e := by congr 1; omega
  have hweight := card_filter_hammingNorm_eq_choose_mul_pow (ι := Fin n) (α := α) (e + 1)
  rw [Fintype.card_fin] at hweight
  change (univ.filter fun y : Fin n → α => codeWordWeight y = e + 1).card = _ at hweight
  rw [← hweight, ← hpartition,
    card_biUnion_weight_eq_inter_ball W hw hd, hsym]

end Cslib.Code.TietavainenGolay
