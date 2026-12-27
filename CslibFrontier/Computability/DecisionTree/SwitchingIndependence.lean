/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.CanonicalTree
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Boolean.Braverman.Fooling
import CslibFrontier.Computability.Circuit.Boolean.FanInTwo
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.DecisionTree.Switching
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.NNRat.BigOperators

/-!
# The switching lemma for restrictions of bounded independence

A random restriction of the variables `ι` of a formula `F` in disjunctive normal form can be drawn
by giving every variable a word `w` and decoding it, as `g w : Option Bool`: the variable is left
free if `g w = none` and fixed otherwise. This module bounds the probability that the canonical
decision tree of `F` (`DNF.pathLength`) is deep under such a restriction, in two steps.

* **Independent uniform words** (`DNF.dens_filter_exists_le_pathLength_comp_le`). If `g` fixes a
  variable to `0` and to `1` equally often and leaves it free with probability `p`, where
  `2 (16 k + 1) p ≤ 1` and `2 s ≤ p |ι|` for terms of length at most `k`, then a query path of
  length at least `s` has probability at most `2 / 2 ^ s`. This is the switching lemma
  [Hastad1986] in its counting form (`DNF.card_filter_pathLength_le`), averaged over the binomially
  distributed number of free variables.
* **Words of bounded independence** (`DNF.dens_filter_exists_le_pathLength_comp_hash_le`). If the
  words are drawn by a `K`-wise independent hash family with `K ≥ (64 q) ^ 286`, where `2 ^ q`
  exceeds roughly the number `(2 |ι| + 1) ^ (k s)` of ways to follow a path, then the probability
  grows by at most `2 ^ (-q)`. The event that some query path has length at least `s` is computed
  from the bits of the words by an alternating formula of depth seven: a disjunction over the
  possible sequences of queried variables and answers, of a conjunction over its stages of the
  statement that exactly these variables are queried. Braverman's theorem [Braverman2010]
  (`Circuits.Boolean.Braverman.fools_of_isKWiseIndependent`) says that polylogarithmic
  independence fools its circuit.

The constants are those of these proofs. The second statement does the work of a pseudorandom
switching lemma using only Braverman's theorem, at the price of a large polynomial bound on the
independence.

## Main results

* `Cslib.Logic.PL.DNF.dens_filter_exists_le_pathLength_comp_le`: the switching lemma for
  independent uniform words.
* `Cslib.Logic.PL.DNF.dens_filter_exists_le_pathLength_comp_hash_le`: hash words of bounded
  independence make query paths long hardly more often than uniform words.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [M. Braverman, *Polylogarithmic independence fools AC⁰ circuits*][Braverman2010]
-/

public section

namespace Cslib.Logic.PL.DNF

open Cslib.BitString Cslib.BitString.PartialAssignment Cslib.Circuits.Boolean Cslib.Probability
  Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Independent uniform words -/

/-- Decoding independent uniform words coordinate by coordinate: the density of an event is the sum,
over the decoded values satisfying it, of the product of their densities. -/
private theorem dens_filter_comp_eq_sum {Y V : Type*} [Fintype Y] [Fintype V] [DecidableEq V]
    (g : Y → V) (P : (ι → V) → Prop) [DecidablePred P] :
    (dens {W : ι → Y | P fun i => g (W i)} : ℝ) =
      ∑ ρ with P ρ, ∏ i, (dens {w | g w = ρ i} : ℝ) := by
  have hcard : #{W : ι → Y | P fun i => g (W i)} =
      ∑ ρ with P ρ, #(Fintype.piFinset fun i => {w | g w = ρ i}) := by
    rw [card_eq_sum_card_fiberwise (f := fun W i => g (W i)) (t := {ρ | P ρ})
      fun W hW => by simpa using hW]
    refine sum_congr rfl fun ρ hρ => ?_
    congr 1
    ext W
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h i => congrFun h.2 i, fun h => ?_⟩
    have : (fun i => g (W i)) = ρ := funext h
    exact ⟨this ▸ (mem_filter.1 hρ).2, this⟩
  rw [nnratCast_dens, hcard, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← nnratCast_dens, Fintype.dens_piFinset, NNRat.cast_prod]

/-- The restrictions drawn from independent words that leave a variable free with probability `p`
and fix it to either value with probability `r`, grouped by their number of free variables. -/
private theorem dens_filter_comp_eq_sum_withFree {Y : Type*} [Fintype Y] (g : Y → Option Bool)
    (hsym : #{w | g w = some false} = #{w | g w = some true})
    (P : PartialAssignment ι → Prop) [DecidablePred P] :
    (dens {W : ι → Y | P fun i => g (W i)} : ℝ) =
      ∑ ℓ ∈ range (Fintype.card ι + 1), #{ρ ∈ withFree ι ℓ | P ρ} *
        ((dens {w | g w = none} : ℝ) ^ ℓ *
          (dens {w | g w = some false} : ℝ) ^ (Fintype.card ι - ℓ)) := by
  have htrue : dens {w | g w = some true} = dens {w | g w = some false} := by
    simp only [dens, hsym]
  have hprod (ρ : PartialAssignment ι) : ∏ i, (dens {w | g w = ρ i} : ℝ) =
      (dens {w | g w = none} : ℝ) ^ #ρ.free *
        (dens {w | g w = some false} : ℝ) ^ (Fintype.card ι - #ρ.free) := by
    have hμ (i : ι) : (dens {w | g w = ρ i} : ℝ) =
        if ρ i = none then (dens {w | g w = none} : ℝ) else dens {w | g w = some false} := by
      rcases h : ρ i with _ | (_ | _) <;> simp [htrue]
    have hfree : univ.filter (fun i => ρ i = none) = ρ.free := by ext; simp
    have hfixed : univ.filter (fun i => ¬ρ i = none) = ρ.freeᶜ := by ext; simp
    rw [prod_congr rfl fun i _ => hμ i, prod_ite, prod_const, prod_const, hfree, hfixed,
      card_compl]
  rw [dens_filter_comp_eq_sum, sum_congr rfl fun ρ _ => hprod ρ,
    ← sum_fiberwise_of_maps_to' (g := fun ρ : PartialAssignment ι => #ρ.free)
      (t := range (Fintype.card ι + 1))
      (fun ρ _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ _)))
      fun ℓ => (dens {w | g w = none} : ℝ) ^ ℓ *
        (dens {w | g w = some false} : ℝ) ^ (Fintype.card ι - ℓ)]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [sum_const, nsmul_eq_mul]
  congr 3
  ext ρ
  simp [and_comm]

/-- The probabilities of the number of free variables, weighted by `x ^ ℓ`: the binomial theorem. -/
private theorem sum_pow_mul_card_withFree (x p r : ℝ) :
    ∑ ℓ ∈ range (Fintype.card ι + 1),
        x ^ ℓ * (#(withFree ι ℓ) * (p ^ ℓ * r ^ (Fintype.card ι - ℓ))) =
      (x * p + 2 * r) ^ Fintype.card ι := by
  rw [add_pow]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [card_withFree, mul_pow, mul_pow]
  push_cast
  ring

/-- Few of the restrictions leaving `ℓ` variables free make a query path long, unless `ℓ` is large;
for large `ℓ` the weight `2 ^ (ℓ - 2 p |ι|)` is at least one. -/
private theorem card_filter_withFree_le_mul {F : DNF ι} {k s ℓ : ℕ} (hk : ∀ t ∈ F, t.length ≤ k)
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) {p : ℝ} (hfree : 2 * (16 * k + 1) * p ≤ 1) :
    (#{ρ ∈ withFree ι ℓ | ∃ x, s ≤ F.pathLength ρ x} : ℝ) ≤
      ((2 ^ s)⁻¹ + Real.exp (-(2 * p * Fintype.card ι) * Real.log 2) * 2 ^ ℓ) *
        #(withFree ι ℓ) := by
  set M := Real.exp (-(2 * p * Fintype.card ι) * Real.log 2)
  have hM : 0 ≤ M * 2 ^ ℓ := mul_nonneg (Real.exp_nonneg _) (by positivity)
  rcases le_or_gt (ℓ : ℝ) (2 * p * Fintype.card ι) with hℓ | hℓ
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) (Nat.cast_nonneg _))
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    rcases lt_or_ge ℓ s with hs | hs
    · rw [filter_false_of_mem fun ρ hρ => ?_]
      · simp
      rintro ⟨x, hx⟩
      exact absurd (hx.trans (pathLength_le_card_free hnd ρ x))
        (by rw [mem_withFree.1 hρ]; omega)
    have hℓn : (16 * k + 1) * ℓ ≤ Fintype.card ι := by
      have : ((16 * k + 1 : ℕ) : ℝ) * ℓ ≤ Fintype.card ι := by
        push_cast
        calc (16 * k + 1 : ℝ) * ℓ ≤ (16 * k + 1) * (2 * p * Fintype.card ι) :=
              mul_le_mul_of_nonneg_left hℓ (by positivity)
          _ = (2 * (16 * k + 1) * p) * Fintype.card ι := by ring
          _ ≤ 1 * Fintype.card ι := mul_le_mul_of_nonneg_right hfree (Nat.cast_nonneg _)
          _ = Fintype.card ι := one_mul _
      exact_mod_cast this
    exact_mod_cast two_pow_mul_le_card_extensions (ρ := empty)
      (card_filter_pathLength_le hk hnd empty ℓ s) hs (by simpa using hℓn)
  · refine (Nat.cast_le.2 (card_filter_le _ _)).trans ?_
    refine le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_of_le (by positivity) ?_)
    have := mul_le_mul_of_nonneg_right hℓ.le (Real.log_nonneg one_le_two)
    real_log [M]

/-- **The switching lemma for independent uniform words**: give every variable of `F` a uniform
word `w` and restrict it by `g w`, where `g` fixes a variable to either value equally often and
leaves it free with probability `p`. If the terms of `F` have at most `k` literals and read each
variable once, `2 (16 k + 1) p ≤ 1` and `2 s ≤ p |ι|`, then some query path of the canonical
decision tree has length at least `s` with probability at most `2 / 2 ^ s`. -/
theorem dens_filter_exists_le_pathLength_comp_le {Y : Type*} [Fintype Y] [Nonempty Y]
    (g : Y → Option Bool) (hsym : #{w | g w = some false} = #{w | g w = some true}) (F : DNF ι)
    {k s : ℕ} (hk : ∀ t ∈ F, t.length ≤ k) (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (hfree : 2 * (16 * k + 1) * (dens {w | g w = none} : ℝ) ≤ 1)
    (hs : 2 * s ≤ (dens {w | g w = none} : ℝ) * Fintype.card ι) :
    (dens {W : ι → Y | ∃ x, s ≤ F.pathLength (fun i => g (W i)) x} : ℝ) ≤ 2 / 2 ^ s := by
  set p : ℝ := (dens {w | g w = none} : ℝ) with hp
  set r : ℝ := (dens {w | g w = some false} : ℝ) with hr
  have hp0 : 0 ≤ p := by positivity
  have hpr : p + 2 * r = 1 := by
    have htrue : dens {w | g w = some true} = dens {w | g w = some false} := by
      simp only [dens, hsym]
    have : ∑ v, (dens {w | g w = v} : ℝ) = 1 := by
      simp only [nnratCast_dens, ← sum_div, ← Nat.cast_sum]
      rw [← card_eq_sum_card_fiberwise (f := g) (t := univ) fun _ _ => mem_univ _, card_univ,
        div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    rw [Fintype.sum_option, Fintype.sum_bool, htrue] at this
    rw [hp, hr, two_mul]
    exact this
  rw [dens_filter_comp_eq_sum_withFree g hsym fun ρ => ∃ x, s ≤ F.pathLength ρ x]
  set M := Real.exp (-(2 * p * Fintype.card ι) * Real.log 2) with hM
  have hbound (ℓ : ℕ) : (#{ρ ∈ withFree ι ℓ | ∃ x, s ≤ F.pathLength ρ x} : ℝ) *
        (p ^ ℓ * r ^ (Fintype.card ι - ℓ)) ≤
      (2 ^ s)⁻¹ * ((1 : ℝ) ^ ℓ * (#(withFree ι ℓ) * (p ^ ℓ * r ^ (Fintype.card ι - ℓ)))) +
        M * ((2 : ℝ) ^ ℓ * (#(withFree ι ℓ) * (p ^ ℓ * r ^ (Fintype.card ι - ℓ)))) := by
    refine (mul_le_mul_of_nonneg_right (card_filter_withFree_le_mul hk hnd hfree)
      (by positivity)).trans_eq ?_
    rw [← hM, one_pow]
    ring
  refine (sum_le_sum fun ℓ _ => hbound ℓ).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_pow_mul_card_withFree,
    sum_pow_mul_card_withFree, one_mul, hpr, one_pow, mul_one,
    show 2 * p + 2 * r = 1 + p by linarith]
  have htail : M * (1 + p) ^ Fintype.card ι ≤ (2 ^ s)⁻¹ := by
    have h1 := Real.one_add_pow_le_exp (by positivity : (0 : ℝ) ≤ 1 + p) (Fintype.card ι)
    have hlog := Real.log_two_gt_d9
    have hlog' := Real.log_two_lt_d9
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have : 0 ≤ (2 * Real.log 2 - 1) * (s : ℝ) := by nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans (by real_log [M])
  rw [div_eq_mul_inv, two_mul]
  exact add_le_add_right htail _

/-! ### Query paths as a formula -/

/-- The restriction `ρ` is followed by the stages `L`: each stage either fixes nothing or fixes
exactly the variables queried at that point, and the next stage starts from the restriction so
extended. -/
private def Follows (F : DNF ι) : PartialAssignment ι → List (PartialAssignment ι) → Prop
  | _, [] => True
  | ρ, σ :: L => (σ.support = ∅ ∨ (F.queried ρ).toFinset = σ.support) ∧
      Follows F (fun v => (σ v).or (ρ v)) L

omit [DecidableEq ι] in
private theorem or_eq_of_support_eq_empty {σ ρ : PartialAssignment ι} (h : σ.support = ∅) :
    (fun v => (σ v).or (ρ v)) = ρ := by
  funext v
  have : σ v = none := by
    have hv : v ∉ σ.support := by simp [h]
    simpa using hv
  simp [this]

/-- A query path of length at least `r` is followed by `d ≥ r` stages fixing at least `r`
variables. -/
private theorem exists_follows {F : DNF ι} {k : ℕ} (hk : ∀ t ∈ F, t.length ≤ k)
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) (x : ι → Bool) (d r : ℕ) (ρ : PartialAssignment ι)
    (hr : r ≤ d) (hp : r ≤ F.pathLength ρ x) :
    ∃ L : List (PartialAssignment ι), L.length = d ∧ (∀ σ ∈ L, #σ.support ≤ k) ∧
      r ≤ (L.map fun σ => #σ.support).sum ∧ Follows F ρ L := by
  induction d generalizing r ρ with
  | zero => exact ⟨[], rfl, by simp, by simpa using hr, trivial⟩
  | succ d ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · obtain ⟨L, h1, h2, -, h4⟩ := ih 0 ρ (Nat.zero_le _) (Nat.zero_le _)
      refine ⟨empty :: L, by simp [h1], by simpa using h2, Nat.zero_le _, Or.inl support_empty, ?_⟩
      rwa [or_eq_of_support_eq_empty support_empty]
    have hq : F.queried ρ ≠ [] := fun h => by
      rw [pathLength_of_queried_eq_nil h] at hp
      omega
    set σ : PartialAssignment ι := fun v => if v ∈ F.queried ρ then some (x v) else none with hσ
    have hsupp : σ.support = (F.queried ρ).toFinset := by
      ext v
      by_cases hv : v ∈ F.queried ρ <;> simp [hσ, hv]
    have hcard : #σ.support = (F.queried ρ).length := by
      rw [hsupp, List.toFinset_card_of_nodup (nodup_queried hnd)]
    have hnext : (fun v => (σ v).or (ρ v)) = ρ.assign (F.queried ρ).toFinset x := by
      funext v
      by_cases hv : v ∈ F.queried ρ <;> simp [hσ, hv]
    rw [pathLength_of_queried_ne_nil hq] at hp
    have hpos := List.length_pos_iff.2 hq
    obtain ⟨L, h1, h2, h3, h4⟩ := ih (r - (F.queried ρ).length)
      (ρ.assign (F.queried ρ).toFinset x) (by omega) (by omega)
    refine ⟨σ :: L, by simp [h1], ?_, ?_, Or.inr hsupp.symm, hnext ▸ h4⟩
    · exact List.forall_mem_cons.2 ⟨hcard ▸ length_queried_le hk ρ, h2⟩
    · rw [List.map_cons, List.sum_cons, hcard]
      omega

/-- Stages that follow `ρ` are answered along some query path. -/
private theorem exists_sum_le_pathLength {F : DNF ι} (L : List (PartialAssignment ι))
    (ρ : PartialAssignment ι) (h : Follows F ρ L) :
    ∃ x, (L.map fun σ => #σ.support).sum ≤ F.pathLength ρ x := by
  induction L generalizing ρ with
  | nil => exact ⟨fun _ => false, Nat.zero_le _⟩
  | cons σ L ih =>
    obtain ⟨y, hy⟩ := ih _ h.2
    rcases eq_or_ne σ.support ∅ with hσ | hσ
    · rw [or_eq_of_support_eq_empty hσ] at hy
      exact ⟨y, by simpa [hσ] using hy⟩
    have hV := h.1.resolve_left hσ
    have hq : F.queried ρ ≠ [] := fun h => hσ (by rw [← hV, h, List.toFinset_nil])
    set x : ι → Bool := fun v => if v ∈ F.queried ρ then (σ v).getD false else y v with hx
    have hnext : (fun v => (σ v).or (ρ v)) = ρ.assign (F.queried ρ).toFinset x := by
      funext v
      by_cases hv : v ∈ F.queried ρ
      · have : v ∈ σ.support := hV ▸ List.mem_toFinset.2 hv
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_support.1 this)
        simp [hx, hv, hb]
      · have : v ∉ σ.support := hV ▸ mt List.mem_toFinset.1 hv
        simp [hv, show σ v = none by simpa using this]
    have hpath : F.pathLength (fun v => (σ v).or (ρ v)) x =
        F.pathLength (fun v => (σ v).or (ρ v)) y := by
      refine pathLength_congr fun v hv => ?_
      have : v ∉ F.queried ρ := fun hq => by
        rw [hnext, free_assign] at hv
        exact (mem_sdiff.1 hv).2 (List.mem_toFinset.2 hq)
      simp [hx, this]
    have hcard : #σ.support ≤ (F.queried ρ).length := hV ▸ List.toFinset_card_le _
    refine ⟨x, ?_⟩
    rw [pathLength_of_queried_ne_nil hq, ← hnext, hpath, List.map_cons, List.sum_cons]
    omega

/-- Some query path has length at least `s` exactly when `s` stages fixing at least `s` variables,
each at most `k`, follow the restriction. -/
private theorem exists_le_pathLength_iff {F : DNF ι} {k s : ℕ} (hk : ∀ t ∈ F, t.length ≤ k)
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) (ρ : PartialAssignment ι) :
    (∃ x, s ≤ F.pathLength ρ x) ↔
      ∃ C : Fin s → PartialAssignment ι, (∀ i, #(C i).support ≤ k) ∧
        s ≤ ∑ i, #(C i).support ∧ Follows F ρ (List.ofFn C) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨L, rfl, h2, h3, h4⟩ := exists_follows hk hnd x s s ρ le_rfl hx
    refine ⟨L.get, fun i => h2 _ (List.get_mem L i), ?_, by rwa [List.ofFn_get]⟩
    rwa [← List.sum_ofFn, List.ofFn_comp' L.get (fun σ => #σ.support), List.ofFn_get]
  · rintro ⟨C, -, h2, h3⟩
    obtain ⟨x, hx⟩ := exists_sum_le_pathLength _ _ h3
    rw [List.map_ofFn, List.sum_ofFn] at hx
    exact ⟨x, h2.trans hx⟩

omit [Fintype ι] in
/-- The variables queried at `ρ` are the nonempty set `V` exactly when some term containing `V`
is the first not falsified and leaves free exactly its variables in `V`. -/
private theorem toFinset_queried_eq_iff {F : DNF ι} {ρ : PartialAssignment ι} {V : Finset ι}
    (hV : V ≠ ∅) :
    (F.queried ρ).toFinset = V ↔
      ∃ j : Fin F.length, V ⊆ ((F.get j).map Prod.fst).toFinset ∧
        (∀ t ∈ F.take j, t.FalsifiedBy ρ) ∧
          ∀ l ∈ F.get j, ρ l.1 ≠ some (!l.2) ∧ (ρ l.1 = none ↔ l.1 ∈ V) := by
  have hmem (t : Term ι) (v : ι) : v ∈ (t.freeVars ρ).toFinset ↔ ∃ b, (v, b) ∈ t ∧ ρ v = none := by
    rw [List.mem_toFinset, Term.mem_freeVars]
  constructor
  · intro h
    cases ht : F.firstTerm ρ with
    | none => exact absurd (by simpa [queried, ht] using h.symm) hV
    | some t =>
      replace h : (t.freeVars ρ).toFinset = V := by simpa [queried, ht] using h
      obtain ⟨hnf, j, hj, rfl, hlt⟩ := List.find?_eq_some_iff_getElem.1 ht
      refine ⟨⟨j, hj⟩, fun v hv => ?_, fun u hu => ?_, fun l hl => ⟨fun hc => ?_, fun hc => ?_, ?_⟩⟩
      · obtain ⟨b, hb, -⟩ := (hmem _ v).1 (h ▸ hv)
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, hb, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hu
        simpa using hlt i (lt_of_lt_of_le hi (min_le_left _ _))
      · exact (by simpa using hnf : ¬ F[j].FalsifiedBy ρ) ⟨l, hl, hc⟩
      · exact h ▸ (hmem _ _).2 ⟨l.2, hl, hc⟩
      · intro hv
        obtain ⟨-, -, hc⟩ := (hmem _ _).1 (h ▸ hv)
        exact hc
  · rintro ⟨j, hsub, hbefore, hj⟩
    have ht : F.firstTerm ρ = some (F.get j) := by
      refine List.find?_eq_some_iff_getElem.2 ⟨?_, j, j.isLt, rfl, fun i hi => ?_⟩
      · simpa using fun ⟨l, hl, hc⟩ => (hj l hl).1 hc
      · simpa using hbefore _ (List.mem_take_iff_getElem.2 ⟨i, lt_min hi (hi.trans j.isLt), rfl⟩)
    rw [show F.queried ρ = (F.get j).freeVars ρ by simp [queried, ht]]
    ext v
    rw [hmem]
    refine ⟨fun ⟨b, hb, hc⟩ => (hj _ hb).2.1 hc, fun hv => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (hsub hv))
    exact ⟨l.2, hl, (hj l hl).2.2 hv⟩

section Formula

variable {m n : ℕ} (e : ι × Fin m → Fin n) (g : BitString m → Option Bool)

/-- A predicate of the word of one variable, as a formula of depth two in the bits `e (i, j)`. -/
private noncomputable def atom (p : ι × (BitString m → Bool)) : AltFormula n 2 :=
  (AltFormula.exists_depth_two p.2 .and).choose.mapInputs fun j => (e (p.1, j), true)

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_atom (p : ι × (BitString m → Bool)) (z : BitString n) :
    (atom e p).eval .and z = p.2 fun j => z (e (p.1, j)) := by
  rw [atom, AltFormula.eval_mapInputs, (AltFormula.exists_depth_two p.2 .and).choose_spec.2]
  simp [Literal.eval]

omit [Fintype ι] [DecidableEq ι] in
private theorem size_atom_le (p : ι × (BitString m → Bool)) : (atom e p).size ≤ 2 ^ m + 1 := by
  rw [atom, AltFormula.size_mapInputs]
  exact (AltFormula.exists_depth_two p.2 .and).choose_spec.1

/-- The restriction at a stage: the stages before it, `acc`, over the decoded words. -/
private def restrictionAt (acc : PartialAssignment ι) (z : BitString n) : PartialAssignment ι :=
  fun v => (acc v).or (g fun j => z (e (v, j)))

/-- The `j`-th term of `F` is the first not falsified, and leaves free exactly its variables in
`V`. -/
private noncomputable def termFormula (F : DNF ι) (acc : PartialAssignment ι) (V : Finset ι)
    (j : Fin F.length) : AltFormula n 4 :=
  (F.take j).map (fun t => t.map fun l =>
      atom e (l.1, fun w => decide ((acc l.1).or (g w) = some (!l.2)))) ++
    (F.get j).map fun l => [atom e (l.1, fun w =>
      decide ((acc l.1).or (g w) ≠ some (!l.2) ∧ ((acc l.1).or (g w) = none ↔ l.1 ∈ V)))]

omit [Fintype ι] in
private theorem eval_termFormula (F : DNF ι) (acc : PartialAssignment ι) (V : Finset ι)
    (j : Fin F.length) (z : BitString n) :
    (termFormula e g F acc V j).eval .and z = true ↔
      (∀ t ∈ F.take j, t.FalsifiedBy (restrictionAt e g acc z)) ∧
        ∀ l ∈ F.get j, restrictionAt e g acc z l.1 ≠ some (!l.2) ∧
          (restrictionAt e g acc z l.1 = none ↔ l.1 ∈ V) := by
  have hand (fs : List (AltFormula n 3)) :
      AltFormula.eval (d := 4) .and fs z = true ↔ ∀ f ∈ fs, f.eval .or z = true := List.all_eq_true
  have hor (fs : List (AltFormula n 2)) :
      AltFormula.eval (d := 3) .or fs z = true ↔ ∃ f ∈ fs, f.eval .and z = true := List.any_eq_true
  rw [termFormula, hand, List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
  refine and_congr (forall₂_congr fun t _ => ?_) (forall₂_congr fun l _ => ?_)
  · simp only [hor, List.mem_map, exists_exists_and_eq_and, eval_atom, decide_eq_true_eq]
    rfl
  · simp only [hor, List.mem_singleton, exists_eq_left, eval_atom, decide_eq_true_eq]
    rfl

/-- The variables queried at the stage after `acc` are exactly `V`. -/
private noncomputable def stageFormula (F : DNF ι) (acc : PartialAssignment ι) (V : Finset ι) :
    AltFormula n 5 :=
  ((List.finRange F.length).filter fun j => decide (V ⊆ ((F.get j).map Prod.fst).toFinset)).map
    (termFormula e g F acc V)

omit [Fintype ι] in
private theorem eval_stageFormula {F : DNF ι} {acc : PartialAssignment ι} {V : Finset ι}
    (hV : V ≠ ∅) (z : BitString n) :
    (stageFormula e g F acc V).eval .or z = true ↔
      (F.queried (restrictionAt e g acc z)).toFinset = V := by
  have hor (fs : List (AltFormula n 4)) :
      AltFormula.eval (d := 5) .or fs z = true ↔ ∃ f ∈ fs, f.eval .and z = true := List.any_eq_true
  rw [toFinset_queried_eq_iff hV, stageFormula, hor]
  simp only [List.mem_map, exists_exists_and_eq_and, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact exists_congr fun j => and_congr_right fun _ => eval_termFormula e g F acc V j z

/-- The conjuncts saying that the stages `L` follow, after the stages `acc`. -/
private noncomputable def stageFormulas (F : DNF ι) :
    PartialAssignment ι → List (PartialAssignment ι) → List (AltFormula n 5)
  | _, [] => []
  | acc, σ :: L => (if σ.support = ∅ then [] else [stageFormula e g F acc σ.support]) ++
      stageFormulas F (fun v => (σ v).or (acc v)) L

private theorem all_stageFormulas (F : DNF ι) (L : List (PartialAssignment ι))
    (acc : PartialAssignment ι) (z : BitString n) :
    (stageFormulas e g F acc L).all (fun f => f.eval .or z) = true ↔
      Follows F (restrictionAt e g acc z) L := by
  induction L generalizing acc with
  | nil => simp [stageFormulas, Follows]
  | cons σ L ih =>
    have hnext : restrictionAt e g (fun v => (σ v).or (acc v)) z =
        fun v => (σ v).or (restrictionAt e g acc z v) :=
      funext fun v => Option.or_assoc
    rw [stageFormulas, List.all_append, Bool.and_eq_true, ih, hnext, Follows]
    refine and_congr_left' ?_
    split_ifs with h
    · simp [h]
    · simp [h, eval_stageFormula e g h]

/-- A gate over at most `a` formulas of size at most `c` has size at most `1 + a c`. -/
private theorem size_le_of_forall_size_le {d a c : ℕ} (fs : List (AltFormula n d))
    (hlen : fs.length ≤ a) (h : ∀ f ∈ fs, f.size ≤ c) :
    AltFormula.size (d := d + 1) fs ≤ 1 + a * c := by
  have := List.sum_le_length_nsmul (fs.map AltFormula.size) c (List.forall_mem_map.2 h)
  rw [List.length_map, smul_eq_mul] at this
  exact Nat.add_le_add_left (this.trans (Nat.mul_le_mul_right c hlen)) 1

private theorem size_append_add_one {d : ℕ} (fs gs : List (AltFormula n d)) :
    AltFormula.size (d := d + 1) (fs ++ gs) + 1 =
      AltFormula.size (d := d + 1) fs + AltFormula.size (d := d + 1) gs := by
  change 1 + ((fs ++ gs).map AltFormula.size).sum + 1 =
    1 + (fs.map AltFormula.size).sum + (1 + (gs.map AltFormula.size).sum)
  rw [List.map_append, List.sum_append]
  omega

omit [Fintype ι] in
private theorem size_termFormula_le {F : DNF ι} {k : ℕ} (hk : ∀ t ∈ F, t.length ≤ k)
    (acc : PartialAssignment ι) (V : Finset ι) (j : Fin F.length) :
    (termFormula e g F acc V j).size ≤ 1 + (F.length + 1) * (k + 1) * (2 ^ m + 2) := by
  have hatom (p : ι × (BitString m → Bool)) : (atom e p).size ≤ 2 ^ m + 1 := size_atom_le e p
  have hbefore := size_le_of_forall_size_le (d := 3) (a := F.length)
    (c := 1 + k * (2 ^ m + 1))
    ((F.take j).map fun t => (t.map fun l =>
      atom e (l.1, fun w => decide ((acc l.1).or (g w) = some (!l.2))) : AltFormula n 3))
    (by simp) (List.forall_mem_map.2 fun t ht =>
      size_le_of_forall_size_le (a := k) (c := 2 ^ m + 1) _
        (by simpa using hk t (List.mem_of_mem_take ht))
        (List.forall_mem_map.2 fun _ _ => hatom _))
  have hown := size_le_of_forall_size_le (d := 3) (a := k) (c := 1 + 1 * (2 ^ m + 1))
    ((F.get j).map fun l => ([atom e (l.1, fun w =>
      decide ((acc l.1).or (g w) ≠ some (!l.2) ∧ ((acc l.1).or (g w) = none ↔ l.1 ∈ V)))] :
      AltFormula n 3))
    (by simpa using hk _ (List.get_mem F j)) (List.forall_mem_map.2 fun _ _ =>
      size_le_of_forall_size_le (a := 1) (c := 2 ^ m + 1) _ le_rfl
        (List.forall_mem_singleton.2 (hatom _)))
  have := size_append_add_one (d := 3)
    ((F.take j).map fun t => (t.map fun l =>
      atom e (l.1, fun w => decide ((acc l.1).or (g w) = some (!l.2))) : AltFormula n 3))
    ((F.get j).map fun l => ([atom e (l.1, fun w =>
      decide ((acc l.1).or (g w) ≠ some (!l.2) ∧ ((acc l.1).or (g w) = none ↔ l.1 ∈ V)))] :
      AltFormula n 3))
  have hclause : 1 + k * (2 ^ m + 1) ≤ (k + 1) * (2 ^ m + 2) :=
    Nat.le.intro (k := k + 2 ^ m + 1) (by ring)
  change AltFormula.size (d := 4) (_ ++ _) ≤ _
  nlinarith [Nat.mul_le_mul_left F.length hclause]

omit [Fintype ι] in
private theorem size_stageFormula_le {F : DNF ι} {k : ℕ} (hk : ∀ t ∈ F, t.length ≤ k)
    (acc : PartialAssignment ι) (V : Finset ι) :
    (stageFormula e g F acc V).size + 1 ≤ (F.length + 1) ^ 2 * (k + 1) * (2 ^ m + 3) := by
  have h := size_le_of_forall_size_le (d := 4) (a := F.length)
    (c := 1 + (F.length + 1) * (k + 1) * (2 ^ m + 2)) (stageFormula e g F acc V)
    (by
      rw [stageFormula, List.length_map]
      exact (List.length_filter_le _ _).trans_eq List.length_finRange)
    (by
      rw [stageFormula]
      exact List.forall_mem_map.2 fun j _ => size_termFormula_le e g hk acc V j)
  have h1 : 1 ≤ (F.length + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h2 : 2 ≤ (F.length + 1) * (k + 1) * (2 ^ m + 3) := by
    nlinarith [Nat.mul_le_mul h1 (show 2 ≤ 2 ^ m + 3 from Nat.le_add_left_of_le (Nat.le_succ 2))]
  nlinarith [Nat.mul_le_mul_left F.length h1]

private theorem sum_size_stageFormulas_le {F : DNF ι} {k : ℕ} (hk : ∀ t ∈ F, t.length ≤ k)
    (L : List (PartialAssignment ι)) (acc : PartialAssignment ι) :
    ((stageFormulas e g F acc L).map AltFormula.size).sum ≤
      L.length * ((F.length + 1) ^ 2 * (k + 1) * (2 ^ m + 3)) := by
  induction L generalizing acc with
  | nil => simp [stageFormulas]
  | cons σ L ih =>
    rw [stageFormulas, List.map_append, List.sum_append, List.length_cons, Nat.add_mul, one_mul,
      add_comm (L.length * _)]
    refine add_le_add ?_ (ih _)
    split_ifs
    · simp
    · simpa using (Nat.le_succ _).trans (size_stageFormula_le e g hk acc σ.support)

/-- **Long query paths are computed by a shallow formula** in the bits of the words: an alternating
formula of depth seven, with a disjunction at the root, over all ways to follow `s` stages. -/
private theorem exists_altFormula {F : DNF ι} {k s : ℕ} (hk : ∀ t ∈ F, t.length ≤ k)
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) :
    ∃ f : AltFormula n 7,
      f.size ≤ 1 + (2 * Fintype.card ι + 1) ^ (k * s) *
          ((s + 1) * (F.length + 1) ^ 2 * (k + 1) * (2 ^ m + 3)) ∧
        ∀ z, f.eval .or z = true ↔ ∃ x, s ≤ F.pathLength (restrictionAt e g empty z) x := by
  classical
  let Chain := {C : Fin s → PartialAssignment ι //
    (∀ i, #(C i).support ≤ k) ∧ s ≤ ∑ i, #(C i).support}
  let f (C : Chain) : AltFormula n 6 := stageFormulas e g F empty (List.ofFn C.val)
  refine ⟨AltFormula.gate f, ?_, fun z => ?_⟩
  · have hChain : Fintype.card Chain ≤ (2 * Fintype.card ι + 1) ^ (k * s) := by
      have h := card_filter_card_support_le (ι := ι) k
      let stages (C : Chain) (i : Fin s) : {σ : PartialAssignment ι // #σ.support ≤ k} :=
        ⟨C.val i, C.property.1 i⟩
      have hinj : Function.Injective stages := fun C D hCD =>
        Subtype.ext <| funext fun i => congrArg Subtype.val (congrFun hCD i)
      refine (Fintype.card_le_of_injective stages hinj).trans ?_
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype, pow_mul]
      exact Nat.pow_le_pow_left h s
    have hsize (C : Chain) :
        (f C).size ≤ (s + 1) * (F.length + 1) ^ 2 * (k + 1) * (2 ^ m + 3) := by
      have := sum_size_stageFormulas_le e g hk (List.ofFn C.val) empty
      rw [List.length_ofFn] at this
      have h1 : 1 ≤ (F.length + 1) ^ 2 * (k + 1) * (2 ^ m + 3) :=
        Nat.succ_le_of_lt (by positivity)
      change 1 + _ ≤ _
      nlinarith
    rw [AltFormula.size_gate]
    refine Nat.add_le_add_left ((sum_le_card_nsmul _ _ _ fun C _ => hsize C).trans ?_) 1
    exact Nat.mul_le_mul_right _ hChain
  · rw [AltFormula.eval_gate_or, exists_le_pathLength_iff hk hnd]
    have h (C : Chain) : (f C).eval .and z = true ↔
        Follows F (restrictionAt e g empty z) (List.ofFn C.val) :=
      all_stageFormulas e g F _ empty z
    simp only [h]
    exact ⟨fun ⟨C, hC⟩ => ⟨C.val, C.property.1, C.property.2, hC⟩,
      fun ⟨C, h1, h2, h3⟩ => ⟨⟨C, h1, h2⟩, h3⟩⟩

end Formula

/-! ### Words of bounded independence -/

/-- **Words of bounded independence rarely do worse than uniform ones**: let the terms of `F` have
at most `k` literals and read each variable once, let `h` be a `K`-wise independent family giving
each variable a word of `m` bits, where `K ≥ (64 q) ^ 286` and `2 ^ q` exceeds the bound below on
the size of a circuit for long query paths. Then, for every decoding `g` of the words into
restrictions, the probability over a uniform seed that some query path of the canonical decision
tree has length at least `s` exceeds the probability for independent uniform words by at most
`2 ^ (-q)`, by Braverman's theorem [Braverman2010]. -/
theorem dens_filter_exists_le_pathLength_comp_hash_le {Seed : Type*} [Fintype Seed]
    [Nonempty Seed] {m K : ℕ} {h : Seed → ι → BitString m} (hh : IsKWiseIndependentHash K h)
    (g : BitString m → Option Bool) (F : DNF ι) {k s q : ℕ} (hk : ∀ t ∈ F, t.length ≤ k)
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) (hq : 1 ≤ q) (hK : (64 * q) ^ 286 ≤ K)
    (hsize : (2 * Fintype.card ι + 1) ^ (k * s) *
        ((s + 1) * (F.length + 1) ^ 2 * (k + 1) * (2 ^ m + 3)) +
      2 * (Fintype.card ι * m) + 1 < 2 ^ q) :
    (dens {c | ∃ x, s ≤ F.pathLength (fun i => g (h c i)) x} : ℝ) ≤
      (dens {W : ι → BitString m | ∃ x, s ≤ F.pathLength (fun i => g (W i)) x} : ℝ) +
        (2 ^ q)⁻¹ := by
  classical
  set e : ι × Fin m ≃ Fin (Fintype.card ι * m) :=
    ((Fintype.equivFin ι).prodCongr (Equiv.refl _)).trans finProdFinEquiv
  obtain ⟨f, hfsize, hf⟩ := exists_altFormula e g (s := s) hk hnd
  obtain ⟨C, hC, -, hdepth, hCsize⟩ := f.exists_circuit .or
  have heval (z : BitString (Fintype.card ι * m)) :
      (Circuits.Boolean.Unbounded.dedup C).eval Circuits.Boolean.Unbounded.interpretation z 0 =
        f.eval .or z := by
    rw [Circuits.Boolean.Unbounded.eval_dedup, hC z]
    rfl
  have hfool := Circuits.Boolean.Braverman.fools_of_isKWiseIndependent
    (X := (PMF.uniformOfFintype Seed).map fun c b => h c (e.symm b).1 (e.symm b).2)
    (d := 8) (q := q) (k := K) hq (Circuits.Boolean.Unbounded.dedup C)
    ((Circuits.Boolean.Unbounded.fanInAtMost_dedup C).mono (by omega))
    (by rw [Circuits.Boolean.Unbounded.size_dedup]; omega)
    (Circuits.Boolean.Unbounded.depth_dedup_le C |>.trans hdepth) (by simpa using hK)
    (hh.uncurry.comp e.symm.injective).isKWiseIndependent_map
  simp only [Fools, heval] at hfool
  rw [Probability.PMF.sum_uniformOfFintype_map_mul] at hfool
  have hword (z : BitString (Fintype.card ι * m)) :
      restrictionAt e g empty z = fun i => g (Equiv.curry _ _ _ (fun p => z (e p)) i) :=
    rfl
  have hhash (c : Seed) :
      (restrictionAt e g empty fun b => h c (e.symm b).1 (e.symm b).2) = fun i => g (h c i) := by
    funext i
    simp [restrictionAt]
  have hleft : 𝔼 c, bitVal ℝ (f.eval .or fun b => h c (e.symm b).1 (e.symm b).2) =
      (dens {c | ∃ x, s ≤ F.pathLength (fun i => g (h c i)) x} : ℝ) := by
    rw [← Fintype.expect_boole]
    exact expect_congr rfl fun c _ => if_congr (by rw [hf, hhash]) rfl rfl
  have hright : 𝔼 z, bitVal ℝ (f.eval .or z) =
      (dens {W : ι → BitString m | ∃ x, s ≤ F.pathLength (fun i => g (W i)) x} : ℝ) := by
    rw [← Fintype.dens_filter_comp_equiv
        ((e.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _))
        fun W : ι → BitString m => ∃ x, s ≤ F.pathLength (fun i => g (W i)) x,
      ← Fintype.expect_boole]
    exact expect_congr rfl fun z _ => if_congr (by rw [hf, hword]; rfl) rfl rfl
  rw [hleft, hright, one_div] at hfool
  linarith [le_of_abs_le hfool]

end Cslib.Logic.PL.DNF
