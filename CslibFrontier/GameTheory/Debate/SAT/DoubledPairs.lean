/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Foundations.Data.Fintype.EmbeddingPairs
import CslibFrontier.Foundations.Data.Nat.DescFactorial
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Prod

/-!
# Binomial moments of the number of doubled pairs

A matching pairs the three labelled stubs at each of N vertices on the left with the
stubs on the right. A vertex pair joined at least twice counts once, even for a triple
edge. The k-th binomial moment counts k-element subsets of these pairs in expectation.

There are three ways to mark two left stubs of a triple edge. The paper corrects the overcount
by expanding an alternating sum. We bound the product by subtracting weighted individual errors.
To bound ρₖ below, we estimate falling factorials directly. The paper bounds successive ratios
[HeckettCostaWaldchen2026, Appendix A.5, Lemma A.2, p. 35].

## Main definitions

* `doubledPairs`
* `doubledMoment`

## Main results

* `doubledMoment_bounds`

## References

* [HeckettCostaWaldchen2026, A.5, Lemma A.2, p. 35]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

/-- Number of vertex pairs linked at least twice under a matching of the two sets of stubs. -/
@[expose] def doubledPairs (σ : Equiv.Perm (Fin N × Fin 3)) : ℕ :=
  #{p : Fin N × Fin N | 2 ≤ #{a : Fin 3 | (σ (p.1, a)).1 = p.2}}

/-- Mean number of k-element subsets of doubled pairs under a uniform stub matching. -/
@[expose] def doubledMoment (N k : ℕ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin N × Fin 3), ((doubledPairs σ).choose k : ℚ)) /
    Nat.factorial (3 * N)

variable {k : ℕ}
private abbrev Deal (N : ℕ) := Equiv.Perm (Fin N × Fin 3)
private abbrev Mark := Fin 3 × Equiv.Perm (Fin 3)
private abbrev Index (k N : ℕ) := Fin k ↪ Fin N

private def pick (b : Bool) (a : Fin 3) : Finset (Fin 3) :=
  if b then univ else univ.erase a

private def fits (σ : Deal N) (x y : Fin N) (b : Bool) (m : Mark) : Prop :=
  ∀ a ∈ pick b m.1, σ (x, a) = (y, m.2 a)

private def hits (σ : Deal N) (x y : Fin N) : Finset (Fin 3) :=
  {a | (σ (x, a)).1 = y}

private def mult (σ : Deal N) (x y : Fin N) (b : Bool) : ℚ :=
  (#{d : Fin 3 | pick b d ⊆ hits σ x y} : ℚ)

private def twiceHit (σ : Deal N) (x y : Fin N) : ℚ :=
  if 2 ≤ #(hits σ x y) then 1 else 0

private theorem local_count (σ : Deal N) (x y : Fin N) :
    0 ≤ twiceHit σ x y ∧ 0 ≤ mult σ x y true ∧
      mult σ x y false = twiceHit σ x y + 2 / 3 * mult σ x y true := by
  unfold twiceHit mult
  generalize hits σ x y = A
  revert A
  decide +kernel

open Classical in
private theorem marks (σ : Deal N) (x y : Fin N) (b : Bool) :
    mult σ x y b = ∑ m : Mark, if fits σ x y b m then 1 else 0 := by
  unfold mult
  rw [Fintype.sum_prod_type, ← sum_boole]
  refine sum_congr rfl fun d _ => ?_
  let A := pick b d
  let f := fun a => (σ (x, a)).2
  by_cases h : A ⊆ hits σ x y
  · rw [ite_eq_left h]
    have hy (a) (ha : a ∈ A) : (σ (x, a)).1 = y := (mem_filter.mp (h ha)).2
    have hi : Set.InjOn f A := by
      intro a ha c hc he
      have he' : σ (x, a) = σ (x, c) := Prod.ext ((hy a ha).trans (hy c hc).symm) he
      exact (Prod.mk.inj (σ.injective he')).2
    have he : (univ.filter fun π : Equiv.Perm (Fin 3) => fits σ x y b (d, π)) =
        univ.filter (fun π : Equiv.Perm (Fin 3) => ∀ a ∈ A, π a = f a) := by
      ext π
      rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
      unfold fits
      exact ⟨fun h a ha => (congrArg Prod.snd (h a ha)).symm,
        fun h a ha => Prod.ext (hy a ha) (h a ha).symm⟩
    rw [sum_boole, he]
    have ht : #(univ.filter (fun π : Equiv.Perm (Fin 3) => ∀ a ∈ A, π a = f a)) =
        (Fintype.card (Fin 3) - #A).factorial := by
      refine Eq.trans ?_ (Equiv.Perm.card_filter_forall_eq_of_injOn A f hi)
      congr 2
    rw [ht]
    cases b <;> norm_num [A, pick, card_erase_of_mem, Nat.factorial]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro π _
    refine ite_eq_right fun he => h ?_
    exact fun a ha => mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst (he a ha)⟩

private def mass (σ : Deal N) (r c : Index k N) (B : Finset (Fin k)) : ℚ :=
  ∏ i, mult σ (r i) (c i) (decide (i ∈ B))

private def sites (B : Finset (Fin k)) (m : Fin k → Mark) : Finset (Fin k × Fin 3) :=
  {p | p.2 ∈ pick (decide (p.1 ∈ B)) (m p.1).1}

private theorem sites_card (B : Finset (Fin k)) (m : Fin k → Mark) :
    #(sites B m) = 2 * k + #B := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  have he (i : Fin k) : #{p ∈ sites B m | p.1 = i} = 2 + if i ∈ B then 1 else 0 := by
    have h : {p ∈ sites B m | p.1 = i} = {i} ×ˢ pick (decide (i ∈ B)) (m i).1 := by
      ext ⟨j, a⟩
      by_cases hij : j = i
      · simp [sites, hij]
      · simp [sites, hij, Ne.symm hij]
    rw [h, card_product]
    by_cases hi : i ∈ B <;> simp [pick, hi, card_erase_of_mem]
  simp_rw [he]
  rw [sum_add_distrib, sum_boole]
  simp [mul_comm]

open Classical in
private theorem marked_count (r c : Index k N) (B : Finset (Fin k)) (m : Fin k → Mark) :
    (∑ σ : Deal N, ∏ i, (if fits σ (r i) (c i) (decide (i ∈ B)) (m i) then (1 : ℚ) else 0)) =
      Nat.factorial (3 * N - (2 * k + #B)) := by
  let L : ↥(sites B m) ↪ Fin N × Fin 3 := ⟨fun p => (r p.val.1, p.val.2), by
    rintro ⟨⟨i, a⟩,_⟩ ⟨⟨j, b⟩,_⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain rfl := r.injective h₁
    cases h₂
    rfl⟩
  let R : ↥(sites B m) ↪ Fin N × Fin 3 := ⟨fun p => (c p.val.1, (m p.val.1).2 p.val.2), by
    rintro ⟨⟨i, a⟩,_⟩ ⟨⟨j, b⟩,_⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain rfl := c.injective h₁
    obtain rfl := (m i).2.injective h₂
    rfl⟩
  simp_rw [prod_boole]
  let P := fun σ : Deal N => ∀ i ∈ univ, fits σ (r i) (c i) (decide (i ∈ B)) (m i)
  have he : (∑ σ : Deal N, if P σ then (1 : ℚ) else 0) = (#{σ | P σ} : ℚ) := sum_boole _ _
  refine Eq.trans (sum_congr rfl ?_) (he.trans ?_)
  · intro σ _
    unfold P
    congr 1
  have hc := Equiv.Perm.card_filter_forall_embedding_eq L R
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
    sites_card, mul_comm N] at hc
  rw [← hc]
  congr 2
  ext σ
  rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
  constructor
  · rintro h ⟨⟨i, a⟩,ha⟩
    exact h i (mem_univ _) a (mem_filter.mp ha).2
  · intro h i _ a ha
    exact h ⟨(i, a), mem_filter.mpr ⟨mem_univ _, ha⟩⟩

private theorem sum_mass (r c : Index k N) (B : Finset (Fin k)) :
    (∑ σ : Deal N, mass σ r c B) =
      (18 : ℚ)^k * Nat.factorial (3 * N - (2 * k + #B)) := by
  classical
  simp only [mass, marks, Fintype.prod_sum]
  rw [sum_comm]
  simp_rw [marked_count]
  norm_num [Fintype.card_fun, Mark, Fintype.card_prod, Fintype.card_perm, Nat.factorial]

private def event (σ : Deal N) (r c : Index k N) : ℚ :=
  ∏ i, twiceHit σ (r i) (c i)

private theorem pointwise (σ : Deal N) (r c : Index k N) :
    event σ r c ≤ mass σ r c ∅ ∧
      mass σ r c ∅ - 2 / 3 * (∑ i, mass σ r c {i}) ≤ event σ r c := by
  let x := fun i => twiceHit σ (r i) (c i)
  let y := fun i => mult σ (r i) (c i) false
  have hx : ∀ i ∈ univ, 0 ≤ x i := fun i _ => (local_count σ _ _).1
  have hxy : ∀ i ∈ univ, x i ≤ y i := by
    intro i _
    obtain ⟨_, h, e⟩ := local_count σ (r i) (c i)
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) h)).trans_eq e.symm
  have he : mass σ r c ∅ = ∏ i, y i := by simp [mass, y]
  rw [he]
  refine ⟨prod_le_prod₀ hx hxy, ?_⟩
  refine le_of_eq_of_le ?_ (Cslib.ForMathlib.Finset.prod_sub_sum_le_prod univ hx hxy)
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hm : mass σ r c {i} = mult σ (r i) (c i) true * ∏ j ∈ univ.erase i, y j := by
    unfold mass
    rw [← mul_prod_erase _ _ hi]
    simp only [mem_singleton, decide_true]
    congr 1
    exact prod_congr rfl fun j hj => by simp [y, (mem_erase.mp hj).1]
  rw [hm, ← mul_assoc]
  congr 1
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (local_count σ _ _).2.2.symm))

private def ways (N k t : ℕ) : ℚ :=
  (18 : ℚ)^k * Nat.factorial (3 * N - (2 * k + t))

private theorem event_bounds (r c : Index k N) :
    (∑ σ : Deal N, event σ r c) ≤ ways N k 0 ∧
      ways N k 0 - 2 / 3 * (k * ways N k 1) ≤ ∑ σ : Deal N, event σ r c := by
  have h := sum_le_sum (s := univ) fun σ _ => (pointwise σ r c).1
  have h' := sum_le_sum (s := univ) fun σ _ => (pointwise σ r c).2
  rw [sum_sub_distrib, ← mul_sum, sum_comm (f := fun σ i => mass σ r c {i})] at h'
  simp only [sum_mass, card_empty, card_singleton, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h h'
  exact ⟨h, h'⟩

private theorem row_unique {σ : Deal N} {i a b : Fin N}
    (h : 2 ≤ #(hits σ i a)) (h' : 2 ≤ #(hits σ i b)) : a = b := by
  by_contra hne
  have hd : Disjoint (hits σ i a) (hits σ i b) := by
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  have hu := card_le_univ (hits σ i a ∪ hits σ i b)
  rw [card_union_of_disjoint hd, Fintype.card_fin] at hu
  omega

private theorem reverse_hits (σ : Deal N) (i a : Fin N) :
    #(hits σ i a) ≤ #(hits σ.symm a i) := by
  have h (t) (ht : t ∈ hits σ i a) : σ.symm (a, (σ (i, t)).2) = (i, t) := by
    rw [← (mem_filter.mp ht).2, Prod.mk.eta, Equiv.symm_apply_apply]
  refine card_le_card_of_injOn (fun t => (σ (i, t)).2) (fun t ht =>
    mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst (h t ht)⟩) ?_
  intro t ht u hu he
  change (σ (i, t)).2 = (σ (i, u)).2 at he
  exact (Prod.mk.inj ((h t ht).symm.trans (by rw [he, h u hu]))).2

/-- Reversing the matching transposes the edge multiplicities. -/
theorem card_stubs_symm (σ : Equiv.Perm (Fin N × Fin 3)) (i a : Fin N) :
    #{t : Fin 3 | (σ.symm (a, t)).1 = i} = #{t : Fin 3 | (σ (i, t)).1 = a} :=
  le_antisymm (reverse_hits σ.symm a i) (reverse_hits σ i a)

/-- Reversing a matching preserves the number of doubled pairs. -/
theorem doubledPairs_symm (σ : Equiv.Perm (Fin N × Fin 3)) :
    doubledPairs σ.symm = doubledPairs σ := by
  refine Finset.card_equiv (Equiv.prodComm _ _) fun ⟨i, a⟩ => ?_
  simp [card_stubs_symm]

private theorem event_count (σ : Deal N) (k : ℕ) :
    (∑ p : Index k N × Index k N, event σ p.1 p.2) =
      (Nat.factorial k : ℚ) * (doubledPairs σ).choose k := by
  let D : Finset (Fin N × Fin N) := {p | 2 ≤ #(hits σ p.1 p.2)}
  have h₁ : Set.InjOn Prod.fst (D : Set (Fin N × Fin N)) := by
    rintro ⟨i, a⟩ hi ⟨j, b⟩ hj (e : i = j)
    subst j
    exact Prod.ext rfl (row_unique (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h₂ : Set.InjOn Prod.snd (D : Set (Fin N × Fin N)) := by
    rintro ⟨i, a⟩ hi ⟨j, b⟩ hj (e : a = b)
    subst b
    exact Prod.ext (row_unique ((mem_filter.mp hi).2.trans (reverse_hits σ i a))
      ((mem_filter.mp hj).2.trans (reverse_hits σ j a))) rfl
  have hc := Cslib.ForMathlib.Finset.card_embedding_pairs_of_injOn (Fin k) D h₁ h₂
  rw [Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose] at hc
  change _ = (k.factorial : ℚ) * D.card.choose k
  rw [← Nat.cast_mul, ← hc, ← sum_boole]
  refine sum_congr rfl fun p _ => ?_
  simp [event, twiceHit, prod_boole, D]

private def rho (N k : ℕ) : ℚ :=
  (N.descFactorial k : ℚ)^2 * ways N k 0 / (3 * N).factorial

private theorem total_bounds (N k : ℕ) :
    (k.factorial : ℚ) * ∑ σ : Deal N, ((doubledPairs σ).choose k : ℚ) ≤
        (N.descFactorial k : ℚ)^2 * ways N k 0 ∧
      (N.descFactorial k : ℚ)^2 * (ways N k 0 - 2 / 3 * (k * ways N k 1)) ≤
        (k.factorial : ℚ) * ∑ σ : Deal N, ((doubledPairs σ).choose k : ℚ) := by
  let I := Index k N × Index k N
  have he : (k.factorial : ℚ) * ∑ σ : Deal N, ((doubledPairs σ).choose k : ℚ) =
      ∑ p : I, ∑ σ, event σ p.1 p.2 := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun σ _ => (event_count σ k).symm
  rw [he]
  have h (x : ℚ) : (N.descFactorial k : ℚ)^2 * x = ∑ _ : I, x := by
    simp [I, Index, Fintype.card_embedding_eq, sq]
  rw [h, h]
  exact ⟨sum_le_sum fun p _ => (event_bounds p.1 p.2).1,
    sum_le_sum fun p _ => (event_bounds p.1 p.2).2⟩

private theorem ways_step {t : ℕ} (h : 2 * k + t < 3 * N) :
    ways N k t = (3 * N - (2 * k + (t : ℚ))) * ways N k (t+1) := by
  have he := Nat.mul_factorial_pred (Nat.sub_ne_zero_of_lt h)
  rw [Nat.sub_sub, Nat.add_assoc] at he
  unfold ways
  rw [← he, Nat.cast_mul, Nat.cast_sub h.le, mul_left_comm]
  push_cast
  rfl

private theorem rho_step (h : 10 * (k + 1) ≤ N) :
    rho N (k+1) * ((3 * N - 2 * (k : ℚ)) * (3 * N - 2 * k - 1)) =
      rho N k * (18 * (N - (k : ℚ))^2) := by
  have he : ways N (k+1) 0 = 18 * ways N k 2 := by
    simp [ways, mul_add, pow_succ', mul_assoc]
  unfold rho
  rw [he, ways_step (t := 0) (k := k) (by omega), ways_step (t := 1) (by omega),
    Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show k ≤ N by omega)]
  push_cast
  ring

private theorem rho_zero (N : ℕ) : rho N 0 = 1 := by
  have hf : ((3*N).factorial : ℚ) ≠ 0 := by positivity
  simp [rho, ways, hf]

private theorem rho_nonneg (N k : ℕ) : 0 ≤ rho N k := by
  unfold rho ways
  positivity

private theorem ratio_upper (h : 10 * (k + 1) ≤ N) (hp : 1 ≤ k) :
    rho N (k+1) ≤ 2 * rho N k := by
  have hk : 10 * ((k : ℚ) + 1) ≤ N := by exact_mod_cast h
  have hpk : 1 ≤ (k : ℚ) := by exact_mod_cast hp
  have h₁ : 0 < 3 * (N : ℚ) - 2 * k := by linarith
  have h₂ : 0 < 3 * (N : ℚ) - 2 * k - 1 := by linarith
  apply (mul_le_mul_iff_left₀ (mul_pos h₁ h₂)).mp
  rw [rho_step h, mul_comm 2 (rho N k), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rho_nonneg _ _)
  nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℚ) k),
    mul_le_mul_of_nonneg_left hpk (Nat.cast_nonneg (α := ℚ) N)]

private theorem rho_lower (h : 10 * k ≤ N) (hp : 1 ≤ k) :
    (2 : ℚ)^k * (1 - k * ((k : ℚ) - 1) / N) ≤ rho N k := by
  have hN : 0 < N := by omega
  have hcast := (Nat.cast_le (α := ℚ)).mpr (Nat.two_mul_pow_le_two_mul_descFactorial_add N k)
  push_cast [Nat.cast_sub hp] at hcast
  have he : (N : ℚ)^(k-1) * N = (N : ℚ)^k := by rw [← pow_succ, Nat.sub_add_cancel hp]
  calc
    _ ≤ 2^k * ((N.descFactorial k : ℚ) / (N : ℚ)^k)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linear_combination (N : ℚ)^k * N * hcast +
        (N : ℚ) * sq_nonneg ((N.descFactorial k : ℚ) - (N : ℚ)^k) +
        (N : ℚ)^k * k * ((k : ℚ) - 1) * he
    _ = (N.descFactorial k : ℚ)^2 * (18 : ℚ)^k / ((3*N : ℕ)^(2*k) : ℕ) := by
      push_cast
      rw [show (18 : ℚ) = 2 * 3^2 by norm_num, mul_pow, mul_pow, pow_mul]
      field_simp
      ring
    _ ≤ rho N k := by
      unfold rho ways
      rw [div_le_div_iff₀ (by positivity) (by positivity), ← Nat.factorial_mul_descFactorial
        (show 2*k ≤ 3*N by omega), Nat.cast_mul, Nat.add_zero, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _))
        (by positivity)

private theorem rho_upper (h : 10 * k ≤ N) (hp : 1 ≤ k) :
    rho N k ≤ (2 : ℚ)^k * (1 + 1 / (3 * (N : ℚ) - 1)) := by
  induction k, hp using Nat.le_induction with
  | base =>
    have hN : 10 ≤ (N : ℚ) := by exact_mod_cast (show 10 ≤ N by omega)
    have hs := rho_step (k := 0) h
    rw [rho_zero] at hs
    norm_num at hs ⊢
    have hn : 0 < 3 * (N : ℚ) := by linarith
    have hd : 0 < 3 * (N : ℚ) - 1 := by linarith
    apply (mul_le_mul_iff_left₀ (mul_pos hn hd)).mp
    rw [hs]
    apply le_of_eq
    linear_combination -6 * (N : ℚ) * inv_mul_cancel₀ hd.ne'
  | succ k hk ih =>
    rw [pow_succ', mul_assoc]
    exact (ratio_upper h hk).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))

private theorem moment_bounds (h : 10 * k ≤ N) (hp : 1 ≤ k) :
    (k.factorial : ℚ) * doubledMoment N k ≤ rho N k ∧
      rho N k * (1 - 2 * (k : ℚ) / (9 * N - 6 * k)) ≤ k.factorial * doubledMoment N k := by
  have hk : 10 * (k : ℚ) ≤ N := by exact_mod_cast h
  have hp' : 1 ≤ (k : ℚ) := by exact_mod_cast hp
  have hw : ways N k 0 - 2 / 3 * (k * ways N k 1) =
      ways N k 0 * (1 - 2 * (k : ℚ) / (9 * N - 6 * k)) := by
    rw [ways_step (t := 0) (by omega)]
    have hh : (9 : ℚ) * N - 6 * k ≠ 0 := by linarith
    linear_combination ways N k 1 * 2 * (k : ℚ) / 3 * inv_mul_cancel₀ hh
  have ht := total_bounds N k
  rw [hw, ← mul_assoc _ (ways N k 0)] at ht
  have hn : (0 : ℚ) < (3 * N).factorial := by positivity
  unfold doubledMoment rho
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact ⟨div_le_div_of_nonneg_right ht.1 hn.le, div_le_div_of_nonneg_right ht.2 hn.le⟩

/-- When `10 * k ≤ N`, the k-th binomial moment lies between two corrections to `2^k / k!`.
The paper states the upper estimate for positive k. At k = 0 it also holds since the moment
is one and `3 * N - 1` is positive
[HeckettCostaWaldchen2026, Appendix A.5, Lemma A.2, p. 35]. -/
theorem doubledMoment_bounds {k : ℕ} (hpos : 0 < N) (hk : 10 * k ≤ N) :
    let c := (2 : ℚ) ^ k / Nat.factorial k
    let E := doubledMoment N k
    c * (1 - k * ((k : ℚ) - 1) / N) * (1 - 2 * (k : ℚ) / (9 * N - 6 * k)) ≤ E ∧
      E ≤ c * (1 + 1 / (3 * (N : ℚ) - 1)) := by
  intro c E
  have hf : (0 : ℚ) < k.factorial := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · have hN : ((3*N).factorial : ℚ) ≠ 0 := by positivity
    suffices (1 : ℚ) ≤ 3 * N by
      simpa [E, doubledMoment, c, Fintype.card_perm, Fintype.card_prod, mul_comm N 3, hN] using this
    exact_mod_cast (show 1 ≤ 3 * N by omega)
  obtain ⟨hu,hl⟩ := moment_bounds hk hp
  have h : 10 * (k : ℚ) ≤ N := by exact_mod_cast hk
  have hn : 0 ≤ 1 - 2 * (k : ℚ) / (9 * N - 6 * k) := by
    have hN : (0 : ℚ) < N := by positivity
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℚ) < 9 * N - 6 * k)).mpr (by linarith))
  constructor
  · unfold c E
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hf, mul_comm (doubledMoment N k)]
    exact (mul_le_mul_of_nonneg_right (rho_lower hk hp) hn).trans hl
  · unfold c E
    rw [div_mul_eq_mul_div, le_div_iff₀ hf, mul_comm (doubledMoment N k)]
    exact hu.trans (rho_upper hk hp)

end

end Cslib.GameTheory.Debate.SAT
