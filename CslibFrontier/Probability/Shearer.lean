/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Finset.Submodular
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.Entropy.Submodularity
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformPowerset

/-!
# Shearer's lemma and Han's inequality

For arbitrary discrete alphabets, `extendedEntropy_mul_iInf_le_tsum_restrict` proves the
independent random-subset bound [PolyanskiyWu2025], Theorem 1.8, including infinite entropy.

Let `P` be the law of a tuple `X = (X_i)_{i ∈ ι}` of random variables with finite alphabets, and
for a finite set `s` of coordinates write `X_s` for the restriction to `s`, whose law is
`P.map s.restrict`. For a family `S j`, `j ∈ J`, of coordinate sets covering every coordinate at
least `k` times, **Shearer's lemma** states `k H(X) ≤ ∑ j, H(X_{S j})`. Taking the sets
`univ.erase i` gives **Han's inequality** `(n - 1) H(X) ≤ ∑ i, H(X_{-i})`, and averaging over
subsets of fixed size gives the full monotone chain of averages (`han_chain_powersetCard`,
[CoverThomas2006], Theorem 17.6.1); taking singletons gives subadditivity `H(X) ≤ ∑ i, H(X_i)`.

For Han’s full chain we average submodularity over pairs of distinct deletions. This gives
concavity without subtracting infinite entropies.

The finite cover proof orders the coordinates and uses the chain rule
`H(X_s) = ∑ i ∈ s, H(X_i | X_{j ∈ s, j < i})` together with the fact that conditioning on more
coordinates cannot increase entropy (`conditionalEntropy_map_fst_ge`).

Applied to the uniform distribution on a finite set of tuples, Shearer's lemma bounds its size
by the sizes of its projections: `|A| ^ k ≤ ∏ j, |A restricted to S j|`. For `α i = Bool` this
is the original statement of Chung, Graham, Frankl and Shearer about families of sets.

## Main results

* `Cslib.Probability.PMF.extendedEntropy_map_restrict_eq_sum` gives the discrete chain rule.
* `Cslib.Probability.PMF.extendedEntropy_map_restrict_le_sum` bounds it by the marginal sum.
* `Cslib.Probability.PMF.extendedEntropy_eq_sum_eval_iff` characterizes equality, including
  the case of infinite joint entropy.
* `Cslib.Probability.PMF.mul_iInf_le_tsum_of_isSubmodular` covers nonnegative submodular functions.
* `Cslib.Probability.PMF.expect_powersetCard_concave` and
  `Cslib.Probability.PMF.mul_expect_powersetCard_succ_le` give Han's inequalities for real
  submodular functions.
* `Cslib.Probability.PMF.extendedEntropy_mul_iInf_le_tsum_restrict` gives the random coverage bound.
* `Cslib.Probability.PMF.entropy_map_restrict_eq_sum`: the chain rule over ordered coordinates.
* `Cslib.Probability.PMF.mul_entropy_le_sum_entropy_map_restrict`: Shearer's lemma.
* `Cslib.Probability.PMF.sub_one_mul_entropy_le_sum_entropy_map_restrict_erase`: Han's
  inequality (top step comparing sizes `n - 1` and `n`).
* `Cslib.Probability.PMF.meanRestrictionEntropy_le_succ` and
  `Cslib.Probability.PMF.meanRestrictionEntropy_concave` give increasing, concave averages.
* `Cslib.Probability.PMF.mul_meanRestrictionEntropy_succ_le` gives Han's chain.
* `Cslib.Probability.PMF.extendedEntropy_mul_div_le_meanRestrictionEntropy` compares the
  average to the entropy of the full vector.
* `Cslib.Probability.PMF.han_chain_powersetCard`: Han's full monotone chain over `powersetCard k`.
* `Cslib.Probability.PMF.entropy_le_sum_entropy_map_eval`: subadditivity of entropy.
* `Cslib.Finset.card_pow_le_prod_card_image_restrict`: Shearer's lemma for counting.

## References

* [F. R. K. Chung, R. L. Graham, P. Frankl, J. B. Shearer, *Some intersection theorems for
  ordered sets and graphs*][ChungGrahamFranklShearer1986]
* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006],
  Theorems 2.5.1 (chain rule), 2.6.6 (independence bound on entropy) and 17.6.1 (Han's
  inequality chain).
* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 12, 17–19,
  Theorems 1.4(g), 1.7–1.8 and Remarks 1.2–1.3.
-/

public section

open Finset

namespace Cslib.Probability.PMF

variable {ι : Type*} {α : ι → Type*}

open scoped ENNReal
open Cslib.Algorithms.Lean.Submodular

/-- A random subset covers a monotone submodular function in expectation in proportion to
the smallest inclusion probability. The function may take infinite values. -/
private theorem mul_iInf_le_tsum_of_monotone [Nonempty ι] [Fintype ι] [DecidableEq ι]
    (Q : PMF (Finset ι)) {f : Finset ι → ℝ≥0∞}
    (hf : IsSubmodular f) (hm : Monotone f) :
    f univ * (⨅ i, Q.toOuterMeasure {s | i ∈ s}) ≤ ∑' s, Q s * f s := by
  let r := ⨅ i, Q.toOuterMeasure {s | i ∈ s}
  suffices h : ∀ t : Finset ι, f t * r ≤ ∑' s, Q s * f (t ∩ s) by
    simpa only [univ_inter] using h univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [empty_inter, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact mul_le_of_le_one_right zero_le ((iInf_le _ i).trans (toOuterMeasure_le_one Q _))
  | @insert i t hi ih =>
    let d := f (insert i t) - f t
    have hd : d + f t = f (insert i t) := tsub_add_cancel_of_le (hm (subset_insert i t))
    calc
      _ = d * r + f t * r := by rw [← add_mul, hd]
      _ ≤ d * Q.toOuterMeasure {s | i ∈ s} + ∑' s, Q s * f (t ∩ s) :=
        add_le_add (mul_le_mul_right (iInf_le _ i) d) ih
      _ ≤ _ := by
        rw [mul_comm d, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right, ← tsum_add]
        refine tsum_le_tsum fun s => ?_
        by_cases his : i ∈ s
        · rw [Set.indicator_of_mem (show s ∈ {s : Finset ι | i ∈ s} from his),
            insert_inter_of_mem his, ← mul_add]
          refine mul_le_mul_right ?_ _
          by_cases ht : f t = ⊤
          · simp only [d, ht, ENNReal.sub_top, zero_add]
            exact hm (subset_insert _ _)
          apply ENNReal.le_of_add_le_add_left ht
          rw [← add_assoc, add_comm (f t), hd]
          exact hf.insert_add_le i inter_subset_left hi
        · rw [Set.indicator_of_notMem (show s ∉ {s : Finset ι | i ∈ s} from his),
            zero_mul, zero_add, insert_inter_of_notMem his]

/-- Shearer's inequality for every nonnegative submodular function
([PolyanskiyWu2025], Remark 1.3, p. 19). Monotonicity and normalization are unnecessary. -/
theorem mul_iInf_le_tsum_of_isSubmodular [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : PMF (Finset ι)) {f : Finset ι → ℝ≥0∞} (hf : IsSubmodular f) :
    f univ * (⨅ i, Q.toOuterMeasure {s | i ∈ s}) ≤ ∑' s, Q s * f s := by
  -- Minimize over supersets. The minimum agrees with f at the full set.
  let upper (s : Finset ι) := univ.filter fun t : Finset ι => s ⊆ t
  let g (s : Finset ι) := (upper s).inf f
  have mem (s : Finset ι) : s ∈ upper s := mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩
  have hm : Monotone g := fun _ _ h => inf_mono fun _ ht =>
    mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp ht).2⟩
  have hg : IsSubmodular g := by
    intro s t
    obtain ⟨a, ha, ea⟩ := exists_mem_eq_inf (upper s) ⟨s, mem s⟩ f
    obtain ⟨b, hb, eb⟩ := exists_mem_eq_inf (upper t) ⟨t, mem t⟩ f
    have hsa := (mem_filter.mp ha).2
    have htb := (mem_filter.mp hb).2
    change _ ≤ (upper s).inf f + (upper t).inf f
    rw [ea, eb]
    refine le_trans ?_ (hf a b)
    exact add_le_add (inf_le (mem_filter.mpr ⟨mem_univ _, union_subset_union hsa htb⟩))
      (inf_le (mem_filter.mpr ⟨mem_univ _, inter_subset_inter hsa htb⟩))
  have hu : f univ ≤ g univ := Finset.le_inf fun t ht =>
    le_of_eq (congrArg f (eq_univ_of_forall fun i => (mem_filter.mp ht).2 (mem_univ i)).symm)
  exact (mul_le_mul_left hu _).trans ((mul_iInf_le_tsum_of_monotone Q hg hm).trans
    (tsum_le_tsum fun s => mul_le_mul_right (inf_le (mem s)) _))

/-- Polyanskiy and Wu [PolyanskiyWu2025], Theorem 1.8, (1.17). For a subset drawn independently
from `Q`, the sum on the right is the conditional entropy of the selected tuple given the subset.
The tuple has the same law `P` for every selection. -/
theorem extendedEntropy_mul_iInf_le_tsum_restrict [Finite ι]
    (P : PMF (∀ i, α i)) (Q : PMF (Finset ι)) :
    extendedEntropy P * (⨅ i, Q.toOuterMeasure {s | i ∈ s}) ≤
      ∑' s, Q s * extendedEntropy (P.map s.restrict) := by
  classical
  let := Fintype.ofFinite ι
  have hu : extendedEntropy (P.map (univ : Finset ι).restrict) = extendedEntropy P :=
    extendedEntropy_map_of_injOn _ fun _ _ _ _ h => funext fun i => congrFun h ⟨i, mem_univ i⟩
  rw [← hu]
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [(extendedEntropy_eq_zero_iff _).mpr fun _ _ _ _ => Subsingleton.elim _ _, zero_mul]
    exact zero_le
  | inr h => exact mul_iInf_le_tsum_of_isSubmodular Q (isSubmodular_extendedEntropy_map_restrict P)

private lemma restrict_insert_fiber [DecidableEq ι] (a : ι) (s : Finset ι) (x y : ∀ i, α i) :
    (s.restrict x, x a) = (s.restrict y, y a) ↔
      (insert a s).restrict x = (insert a s).restrict y := by
  simp only [Prod.mk.injEq, funext_iff, Finset.restrict, Subtype.forall, mem_insert]
  exact ⟨fun ⟨hs, ha⟩ i hi => hi.elim (· ▸ ha) (hs i),
    fun h => ⟨fun i hi => h i (.inr hi), h a (.inl rfl)⟩⟩

private lemma extendedEntropy_restrict_insert [DecidableEq ι] (P : PMF (∀ i, α i))
    (a : ι) (s : Finset ι) :
    extendedEntropy (P.map (insert a s).restrict) =
      extendedEntropy (P.map s.restrict) +
        extendedConditionalEntropy (P.map fun x => (s.restrict x, x a)) := by
  rw [← extendedEntropy_map_eq_of_eq_iff P _ _ (restrict_insert_fiber a s),
    extendedEntropy_chain_rule]
  simp only [PMF.map_comp, Function.comp_def]

/-- The full chain rule for discrete tuples ([PolyanskiyWu2025], Theorem 1.4(g), (1.3)).
Each coordinate is conditioned on all earlier selected coordinates. -/
theorem extendedEntropy_map_restrict_eq_sum [LinearOrder ι] (P : PMF (∀ i, α i)) (s : Finset ι) :
    extendedEntropy (P.map s.restrict) =
      ∑ i ∈ s, extendedConditionalEntropy
        (P.map fun x => ((s.filter (· < i)).restrict x, x i)) := by
  induction s using Finset.induction_on_max with
  | empty =>
    exact ((extendedEntropy_eq_zero_iff _).2 fun _ _ _ _ =>
      funext fun i => (notMem_empty _ i.property).elim).trans sum_empty.symm
  | insert a s hlt ih =>
    rw [extendedEntropy_restrict_insert, sum_insert fun h => lt_irrefl a (hlt a h), ih,
      add_comm, filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem hlt]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => by
      rw [filter_insert, ite_eq_right (not_lt.mpr (hlt i hi).le)])

/-- The entropy of selected coordinates is bounded by the sum of their marginal entropies. -/
theorem extendedEntropy_map_restrict_le_sum (P : PMF (∀ i, α i))
    (s : Finset ι) :
    extendedEntropy (P.map s.restrict) ≤ ∑ i ∈ s, extendedEntropy (P.map (· i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, (extendedEntropy_eq_zero_iff _).mpr fun _ _ _ _ => Subsingleton.elim _ _]
  | @insert a s ha ih =>
    rw [extendedEntropy_restrict_insert, sum_insert ha, add_comm]
    refine add_le_add ?_ ih
    simpa only [PMF.map_comp, Function.comp_def] using
      extendedConditionalEntropy_le_extendedEntropy_map_snd (P.map fun x => (s.restrict x, x a))

private theorem restrict_factorization (P : PMF (∀ i, α i))
    (s : Finset ι) (hf : extendedEntropy (P.map s.restrict) ≠ ⊤)
    (he : extendedEntropy (P.map s.restrict) = ∑ i ∈ s, extendedEntropy (P.map (· i)))
    (x : ∀ i, α i) :
    P.map s.restrict (s.restrict x) = ∏ i ∈ s, P.map (· i) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, PMF.map_apply]
    refine (tsum_congr fun y => ?_).trans P.tsum_coe
    exact ite_eq_left (Subsingleton.elim _ _)
  | @insert a s ha ih =>
    let q := P.map fun x => (s.restrict x, x a)
    rw [extendedEntropy_restrict_insert] at hf he
    rw [sum_insert ha, add_comm (extendedEntropy (P.map (· a)))] at he
    have h₁ := extendedEntropy_map_restrict_le_sum P s
    have h₂ := extendedConditionalEntropy_le_extendedEntropy_map_snd q
    have hm : q.map Prod.snd = P.map (· a) := by simp only [q, PMF.map_comp, Function.comp_def]
    rw [hm] at h₂
    obtain ⟨hs, hc⟩ := ENNReal.add_ne_top.mp hf
    have es := h₁.antisymm (ENNReal.le_of_add_le_add_right hc
      ((add_le_add_right h₂ _).trans_eq he.symm))
    have ec := h₂.antisymm (ENNReal.le_of_add_le_add_left hs
      ((add_le_add_left h₁ _).trans_eq he.symm))
    rw [← hm] at ec
    have hi := ((extendedConditionalEntropy_eq_iff q).mp ec).resolve_left hc
    have hv : P.map (insert a s).restrict ((insert a s).restrict x) = q (s.restrict x, x a) := by
      unfold q
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun y => ?_
      have := restrict_insert_fiber a s x y
      split_ifs <;> tauto
    rw [hv, hi, bind_map_prodMk_apply, hm, prod_insert ha, mul_comm]
    have hfst : q.map Prod.fst = P.map s.restrict := by
      simp only [q, PMF.map_comp, Function.comp_def]
    rw [hfst]
    exact congrArg (P.map (· a) (x a) * ·) (ih hs es)

/-- In the discrete full chain rule ([PolyanskiyWu2025], Theorem 1.4(g), p. 12), equality
with the sum of the marginal entropies holds exactly when the joint entropy is infinite or
the joint mass factors into the product of its marginals. -/
theorem extendedEntropy_eq_sum_eval_iff [Fintype ι] (P : PMF (∀ i, α i)) :
    extendedEntropy P = ∑ i, extendedEntropy (P.map (· i)) ↔
      extendedEntropy P = ⊤ ∨ ∀ x, P x = ∏ i, P.map (· i) (x i) := by
  classical
  have hu : Function.Injective ((univ : Finset ι).restrict (π := α)) :=
    fun _ _ h => funext fun i => congrFun h ⟨i, mem_univ i⟩
  have he := extendedEntropy_map_of_injOn P hu.injOn
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hf x => ?_
    rw [← map_apply_of_injective P hu x]
    exact restrict_factorization P univ (he ▸ hf) (he.trans h) x
  · rintro (ht | hp)
    · exact (he.symm.le.trans (extendedEntropy_map_restrict_le_sum P univ)).antisymm
        (ht ▸ le_top)
    exact extendedEntropy_of_factorization P hp

variable [∀ i, Finite (α i)]

/-- Conditioning a coordinate on a larger set of coordinates cannot increase its entropy. -/
theorem conditionalEntropy_map_restrict_le (P : PMF (∀ i, α i)) {s t : Finset ι}
    (hst : s ⊆ t) (i : ι) :
    conditionalEntropy (P.map fun x => (t.restrict x, x i)) ≤
      conditionalEntropy (P.map fun x => (s.restrict x, x i)) := by
  have h := conditionalEntropy_map_fst_ge (P.map fun x => (t.restrict x, x i))
    (Finset.restrict₂ hst)
  rwa [PMF.map_comp] at h

/-- **The chain rule** over linearly ordered coordinates ([CoverThomas2006], Theorem 2.5.1): the
entropy of the restriction to `s` is the sum, over `i ∈ s`, of the entropy of `X_i` given the
earlier coordinates of `s`. -/
theorem entropy_map_restrict_eq_sum [LinearOrder ι] (P : PMF (∀ i, α i)) (s : Finset ι) :
    entropy (P.map s.restrict) =
      ∑ i ∈ s, conditionalEntropy (P.map fun x => ((s.filter (· < i)).restrict x, x i)) := by
  have h := congrArg ENNReal.toReal (extendedEntropy_map_restrict_eq_sum P s)
  simp only [extendedEntropy_eq_ofReal, extendedConditionalEntropy_eq_ofReal] at h
  rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top] at h
  simpa only [ENNReal.toReal_ofReal (entropy_nonneg _),
    ENNReal.toReal_ofReal (conditionalEntropy_nonneg _)] using h

/-- The restriction of a tuple to all coordinates carries the tuple's entropy. -/
theorem entropy_map_restrict_univ [Fintype ι] (P : PMF (∀ i, α i)) :
    entropy (P.map (univ : Finset ι).restrict) = entropy P :=
  entropy_map_of_injective _ fun _ _ hxy => funext fun i => congrFun hxy ⟨i, mem_univ i⟩

/-- **Shearer's lemma**: if every coordinate lies in at least `k` of the sets `S j`, then `k`
times the entropy of the tuple is at most the sum of the entropies of its restrictions to the
sets `S j`. -/
theorem mul_entropy_le_sum_entropy_map_restrict [Finite ι] [DecidableEq ι] {J : Type*}
    [Fintype J] (P : PMF (∀ i, α i)) (S : J → Finset ι) {k : ℕ}
    (hk : ∀ i, k ≤ #{j | i ∈ S j}) :
    k * entropy P ≤ ∑ j, entropy (P.map (S j).restrict) := by
  let := Fintype.ofFinite ι
  let _ : LinearOrder ι :=
    LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let h (i : ι) := conditionalEntropy (P.map fun x => ((univ.filter (· < i)).restrict x, x i))
  calc (k : ℝ) * entropy P
      = ∑ i, (k : ℝ) * h i := by
        rw [← entropy_map_restrict_univ, entropy_map_restrict_eq_sum, mul_sum]
    _ ≤ ∑ i, (#{j | i ∈ S j} : ℝ) * h i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hk i)
          (conditionalEntropy_nonneg _)
    _ = ∑ j, ∑ i ∈ S j, h i := by
        simp only [← nsmul_eq_mul, ← sum_const]
        exact sum_comm' (by simp)
    _ ≤ ∑ j, entropy (P.map (S j).restrict) := sum_le_sum fun j _ => by
        rw [entropy_map_restrict_eq_sum]
        exact sum_le_sum fun i _ =>
          conditionalEntropy_map_restrict_le P (filter_subset_filter _ (subset_univ _)) i

/-- **Han's inequality**: for `n` coordinates, `n - 1` times the entropy of the tuple is at most
the sum of the entropies of the tuples with one coordinate deleted (the top step of
[CoverThomas2006], Theorem 17.6.1; see `han_chain_powersetCard` for the full chain). -/
theorem sub_one_mul_entropy_le_sum_entropy_map_restrict_erase [Fintype ι] [DecidableEq ι]
    (P : PMF (∀ i, α i)) :
    ((Fintype.card ι : ℝ) - 1) * entropy P ≤
      ∑ i, entropy (P.map (univ.erase i).restrict) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
  · rw [hcard, Nat.cast_zero, zero_sub, neg_one_mul]
    exact (neg_nonpos.mpr (entropy_nonneg P)).trans (sum_nonneg fun _ _ => entropy_nonneg _)
  simpa only [Nat.cast_sub hcard, Nat.cast_one] using
    mul_entropy_le_sum_entropy_map_restrict P (fun i => univ.erase i) (k := Fintype.card ι - 1)
      fun i => by
        rw [show (univ.filter fun j => i ∈ univ.erase j) = univ.erase i from
          Finset.ext fun j => by simp [eq_comm], card_erase_of_mem (mem_univ i), card_univ]

section Han

variable [Fintype ι] [DecidableEq ι]

private lemma sum_powersetCard_erase (f : Finset ι → ℝ≥0∞) (k : ℕ) :
    ∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), ∑ j ∈ T, f (T.erase j) =
      ((Fintype.card ι - k : ℕ) : ℝ≥0∞) *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, f S := by
  calc ∑ T ∈ (univ : Finset ι).powersetCard (k + 1), ∑ j ∈ T, f (T.erase j)
      = ∑ p ∈ ((univ : Finset ι).powersetCard (k + 1)).sigma id, f (p.1.erase p.2) :=
        sum_sigma' _ _ _
    _ = ∑ q ∈ ((univ : Finset ι).powersetCard k).sigma (univ \ ·), f q.1 :=
        sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun q => ⟨insert q.2 q.1, q.2⟩)
          (fun ⟨T, j⟩ hp => by simp_all [card_erase_of_mem])
          (fun ⟨S, j⟩ hq => by simp_all [card_insert_of_notMem])
          (fun ⟨T, j⟩ hp => Sigma.ext (insert_erase (mem_sigma.1 hp).2) HEq.rfl)
          (fun ⟨S, j⟩ hq => Sigma.ext (erase_insert (mem_sdiff.1 (mem_sigma.1 hq).2).2) HEq.rfl)
          (fun _ _ => rfl)
    _ = ∑ S ∈ (univ : Finset ι).powersetCard k, ∑ _j ∈ univ \ S, f S :=
        (sum_sigma' ((univ : Finset ι).powersetCard k) (univ \ ·) fun S _ => f S).symm
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun S hS => by
          simp [card_sdiff_of_subset, (mem_powersetCard.1 hS).2]

private noncomputable def avg (f : Finset ι → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  (∑ s ∈ (univ : Finset ι).powersetCard k, f s) / (Fintype.card ι).choose k

-- Each k-subset arises once per coordinate outside it.
private lemma avg_erase (f : Finset ι → ℝ≥0∞) {k : ℕ} (hk : k < Fintype.card ι) :
    avg (fun s => ∑ i ∈ s, f (s.erase i)) (k + 1) = (k + 1 : ℝ≥0∞) * avg f k := by
  let n := Fintype.card ι
  have h₁ : (n.choose k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk.le).ne'
  have h₂ : (n.choose (k + 1) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have he : (k + 1 : ℝ≥0∞) * (n.choose (k + 1) : ℝ≥0∞) = (↑(n - k) : ℝ≥0∞) * n.choose k := by
    rw [mul_comm, mul_comm (↑(n - k) : ℝ≥0∞)]
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold avg
  apply le_antisymm <;> apply (ENNReal.mul_le_mul_iff_left h₂ (by finiteness)).mp <;>
    rw [sum_powersetCard_erase, ENNReal.div_mul_cancel h₂ (by finiteness),
      mul_right_comm, he, mul_assoc, mul_comm (n.choose k : ℝ≥0∞),
      ENNReal.div_mul_cancel h₁ (by finiteness)]

-- Sum submodularity over ordered pairs of distinct deletions.
omit [Fintype ι] in
private lemma erase_twice (f : Finset ι → ℝ≥0∞) (hf : IsSubmodular f)
    {s : Finset ι} {k : ℕ} (hs : s.card = k + 2) :
    (↑(k + 1 : ℕ) : ℝ≥0∞) * (↑(k + 2 : ℕ) * f s) +
        (∑ i ∈ s, ∑ j ∈ s.erase i, f ((s.erase i).erase j)) ≤
      (↑(k + 1 : ℕ) : ℝ≥0∞) * (∑ i ∈ s, f (s.erase i)) +
        (↑(k + 1 : ℕ) : ℝ≥0∞) * (∑ i ∈ s, f (s.erase i)) := by
  have hc (g : ι → ℝ≥0∞) :
      ∑ i ∈ s, ∑ _j ∈ s.erase i, g i = ↑(k + 1 : ℕ) * ∑ i ∈ s, g i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [sum_const, card_erase_of_mem hi, hs, nsmul_eq_mul]; rfl
  have hx : ∑ i ∈ s, ∑ j ∈ s.erase i, f (s.erase j) =
      ∑ j ∈ s, ∑ _i ∈ s.erase j, f (s.erase j) :=
    sum_comm' (by simp only [mem_erase]; grind)
  have h := show (∑ i ∈ s, ∑ j ∈ s.erase i, (f s + f ((s.erase i).erase j))) ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, (f (s.erase i) + f (s.erase j)) from by
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    have hu : s.erase i ∪ s.erase j = s := by
      ext a
      simp only [mem_union, mem_erase]
      have := (mem_erase.mp hj).1
      grind
    have hi : s.erase i ∩ s.erase j = (s.erase i).erase j := by
      ext a
      simp only [mem_inter, mem_erase]
      tauto
    simpa only [hu, hi] using hf (s.erase i) (s.erase j)
  simp only [sum_add_distrib, hx, hc] at h
  rw [sum_const, hs, nsmul_eq_mul] at h
  exact h

private lemma avg_concave (f : Finset ι → ℝ≥0∞) (hf : IsSubmodular f)
    {k : ℕ} (hk : k + 2 ≤ Fintype.card ι) :
    avg f (k + 2) + avg f k ≤ avg f (k + 1) + avg f (k + 1) := by
  let g := fun s : Finset ι => ∑ i ∈ s, f (s.erase i)
  let a : ℝ≥0∞ := ↑(k + 1 : ℕ)
  let b : ℝ≥0∞ := ↑(k + 2 : ℕ)
  have h : avg (fun s => a * (b * f s) + ∑ i ∈ s, g (s.erase i)) (k + 2) ≤
      avg (fun s => a * g s + a * g s) (k + 2) :=
    ENNReal.div_le_div_right (sum_le_sum fun s hs =>
      erase_twice f hf (mem_powersetCard.mp hs).2) _
  have he (u v : Finset ι → ℝ≥0∞) (m : ℕ) :
      avg (fun s => u s + v s) m = avg u m + avg v m := by
    simp only [avg, sum_add_distrib, div_eq_mul_inv, add_mul]
  have hm (c : ℝ≥0∞) (u : Finset ι → ℝ≥0∞) (m : ℕ) :
      avg (fun s => c * u s) m = c * avg u m := by
    simp only [avg, ← mul_sum, div_eq_mul_inv, mul_assoc]
  have hg : avg g (k + 2) = b * avg f (k + 1) := by
    simpa only [b, ← Nat.cast_succ] using avg_erase f hk
  have hga : avg g (k + 1) = a * avg f k := by
    simpa only [a, Nat.cast_add, Nat.cast_one] using avg_erase f (show k < Fintype.card ι by omega)
  rw [he, he, hm, hm, hm, avg_erase g hk, hg, hga] at h
  have hb : (↑(k + 1 : ℕ) + 1 : ℝ≥0∞) = b := by rw [← Nat.cast_succ]
  rw [hb, mul_left_comm b a, ← mul_add, ← mul_add, ← mul_add, ← mul_add] at h
  exact (ENNReal.mul_le_mul_iff_right (by simp [b]) (by simp [b])).mp
    ((ENNReal.mul_le_mul_iff_right (by simp [a]) (by simp [a])).mp h)

omit [DecidableEq ι] in
private lemma avg_mono (f : Finset ι → ℝ≥0∞) (hf : Monotone f)
    {k : ℕ} (hk : k < Fintype.card ι) : avg f k ≤ avg f (k + 1) := by
  classical
  apply (ENNReal.mul_le_mul_iff_right (show (k + 1 : ℝ≥0∞) ≠ 0 by simp)
    (by finiteness)).mp
  rw [← avg_erase f hk]
  unfold avg
  rw [← mul_div_assoc, mul_sum]
  refine ENNReal.div_le_div_right (sum_le_sum fun s hs => ?_) _
  have h := sum_le_sum (s := s) fun i _ => hf (erase_subset i s)
  simpa only [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hs).2, Nat.cast_succ] using h

/-- Han's per-coordinate inequality for a nonnegative extended-valued submodular
function. This includes infinite subset averages. -/
theorem mul_sum_div_choose_succ_le (f : Finset ι → ℝ≥0∞) (hf : IsSubmodular f)
    {k : ℕ} (hk : k < Fintype.card ι) :
    (k : ℝ≥0∞) * ((∑ s ∈ univ.powersetCard (k + 1), f s) / (Fintype.card ι).choose (k + 1)) ≤
      (↑k + 1) * ((∑ s ∈ univ.powersetCard k, f s) / (Fintype.card ι).choose k) := by
  change (k : ℝ≥0∞) * avg f (k + 1) ≤ (↑k + 1) * avg f k
  induction k with
  | zero => simp
  | succ k ih =>
    -- Only cancel a finite average. An infinite right side settles the other case.
    by_cases ht : avg f (k + 1) = ⊤
    · simp [ht, ENNReal.mul_top]
    have h := add_le_add (mul_le_mul_right (avg_concave f hf hk) (↑k + 1)) (ih (by omega))
    rw [Nat.cast_succ]
    apply ENNReal.le_of_add_le_add_right (show
      (↑k + 1 : ℝ≥0∞) * avg f k + ↑k * avg f (k + 1) ≠ ⊤ from ?_)
    · convert h using 1 <;> ring
    · have := (ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ht, ht⟩)
        (avg_concave f hf hk))).2
      finiteness

/-- For every real submodular set function the uniform averages on successive levels are
concave ([PolyanskiyWu2025], Remark 1.3, p. 19). -/
theorem expect_powersetCard_concave {f : Finset ι → ℝ} (hf : IsSubmodular f)
    {k : ℕ} (hk : k + 2 ≤ Fintype.card ι) :
    ((univ : Finset ι).powersetCard (k + 2)).expect f + (univ.powersetCard k).expect f ≤
      (univ.powersetCard (k + 1)).expect f + (univ.powersetCard (k + 1)).expect f := by
  -- Shift by the minimum before passing to extended nonnegative values.
  obtain ⟨m, _, hmin⟩ := exists_min_image univ f univ_nonempty
  let g (s : Finset ι) := f s + -f m
  have hn (s) : 0 ≤ g s := sub_nonneg.mpr (hmin s (mem_univ _))
  have hg : IsSubmodular (fun s => ENNReal.ofReal (g s)) := by
    intro s t
    rw [← ENNReal.ofReal_add (hn _) (hn _), ← ENNReal.ofReal_add (hn _) (hn _)]
    exact ENNReal.ofReal_le_ofReal (by unfold g; linarith [hf s t])
  have he (j : ℕ) (hj : j ≤ Fintype.card ι) :
      avg (fun s => ENNReal.ofReal (g s)) j =
        ENNReal.ofReal ((univ.powersetCard j).expect g) := by
    rw [expect_eq_sum_div_card, card_powersetCard, card_univ, ENNReal.ofReal_div_of_pos
      (Nat.cast_pos.mpr (Nat.choose_pos hj)), ENNReal.ofReal_sum_of_nonneg fun i _ => hn i,
      ENNReal.ofReal_natCast]
    rfl
  have hp (j : ℕ) : 0 ≤ (univ.powersetCard j).expect g := expect_nonneg fun i _ => hn i
  have ha := avg_concave _ hg hk
  rw [he _ hk, he k (by omega), he (k + 1) (by omega),
    ← ENNReal.ofReal_add (hp _) (hp _), ← ENNReal.ofReal_add (hp _) (hp _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (hp _) (hp _))] at ha
  have hs (j : ℕ) (hj : j ≤ Fintype.card ι) :
      (univ.powersetCard j).expect g = (univ.powersetCard j).expect f + -f m := by
    unfold g
    rw [expect_add_distrib, expect_const (powersetCard_nonempty.mpr (by simpa using hj))]
  rw [hs _ hk, hs k (by omega), hs (k + 1) (by omega)] at ha
  linarith

/-- Han's per-coordinate comparison for submodular functions nonnegative at the empty set
([PolyanskiyWu2025], Remark 1.3, p. 19). -/
theorem mul_expect_powersetCard_succ_le {f : Finset ι → ℝ} (hf : IsSubmodular f)
    (h0 : 0 ≤ f ∅) {k : ℕ} (hk : k < Fintype.card ι) :
    (k : ℝ) * (univ.powersetCard (k + 1)).expect f ≤
      (k + 1 : ℝ) * (univ.powersetCard k).expect f := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith [ih (by omega), mul_le_mul_of_nonneg_left (expect_powersetCard_concave hf hk)
      (show (0 : ℝ) ≤ k + 1 by positivity)]

end Han

section ExtendedHan

variable [Fintype ι] {κ : ι → Type*}

/-- Average entropy in bits of a uniformly selected size-`k` subtuple, for `k ≤ |ι|`.
The sum is empty for larger sizes. -/
noncomputable def meanRestrictionEntropy (P : PMF (∀ i, κ i)) (k : ℕ) : ℝ≥0∞ :=
  (∑ s ∈ (univ : Finset ι).powersetCard k, extendedEntropy (P.map s.restrict)) /
    (Fintype.card ι).choose k

/-- The average entropy increases with subset size ([PolyanskiyWu2025], Theorem 1.7). -/
theorem meanRestrictionEntropy_le_succ (P : PMF (∀ i, κ i)) {k : ℕ}
    (hk : k < Fintype.card ι) :
    meanRestrictionEntropy P k ≤ meanRestrictionEntropy P (k + 1) := by
  classical
  exact avg_mono _ (monotone_extendedEntropy_map_restrict P) hk

/-- Discrete concavity of average entropy ([PolyanskiyWu2025], Theorem 1.7, (1.16)).
The additive form also makes sense for infinite entropy. -/
theorem meanRestrictionEntropy_concave (P : PMF (∀ i, κ i)) {k : ℕ}
    (hk : k + 2 ≤ Fintype.card ι) :
    meanRestrictionEntropy P (k + 2) + meanRestrictionEntropy P k ≤
      meanRestrictionEntropy P (k + 1) + meanRestrictionEntropy P (k + 1) := by
  classical
  exact avg_concave _ (isSubmodular_extendedEntropy_map_restrict P) hk

/-- Han's inequality ([PolyanskiyWu2025], Theorem 1.7, (1.15)). After clearing the
denominators, the average entropy per coordinate decreases with subset size. -/
theorem mul_meanRestrictionEntropy_succ_le (P : PMF (∀ i, κ i)) {k : ℕ}
    (hk : k < Fintype.card ι) :
    k * meanRestrictionEntropy P (k + 1) ≤ (↑k + 1) * meanRestrictionEntropy P k := by
  classical
  exact mul_sum_div_choose_succ_le _ (isSubmodular_extendedEntropy_map_restrict P)
    hk

/-- Shearer's random-subset bound for a uniform size-`k` selection
([PolyanskiyWu2025], Remark 1.2, p. 18). Every coordinate has inclusion probability `k/n`. -/
theorem extendedEntropy_mul_div_le_meanRestrictionEntropy (P : PMF (∀ i, κ i))
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    extendedEntropy P * (k / (Fintype.card ι : ℝ≥0∞)) ≤ meanRestrictionEntropy P k := by
  classical
  let s : Finset ι := univ
  have hks : k ≤ s.card := by simpa only [s, card_univ] using hk
  let Q := uniformOfFinset (s.powersetCard k) (powersetCard_nonempty.mpr hks)
  refine le_trans (mul_le_mul_right (le_iInf fun i => ?_) _)
    ((extendedEntropy_mul_iInf_le_tsum_restrict P Q).trans_eq ?_)
  · have hi : i ∈ s := mem_univ _
    have hp := toOuterMeasure_add_compl_ennreal Q {t | i ∈ t}
    have hc := toOuterMeasure_uniformOfFinset_powersetCard_notMem hi hks
    change Q.toOuterMeasure {t | i ∈ t}ᶜ = _ at hc
    rw [hc, show s.card = Fintype.card ι from card_univ] at hp
    have hn : (Fintype.card ι : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    apply ENNReal.le_of_add_le_add_right (a := (↑(Fintype.card ι - k) : ℝ≥0∞) *
      (Fintype.card ι : ℝ≥0∞)⁻¹) (ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr hn))
    rw [hp, div_eq_mul_inv, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hk,
      ENNReal.mul_inv_cancel hn (by finiteness)]
  · rw [tsum_eq_sum (s := s.powersetCard k) fun t ht => by
      simp [Q, uniformOfFinset_apply, ht]]
    unfold meanRestrictionEntropy
    rw [div_eq_mul_inv, mul_comm, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    simp only [Q, uniformOfFinset_apply, ite_eq_left ht, card_powersetCard, s, card_univ]

end ExtendedHan

/-- **Full Han's inequality chain ([CoverThomas2006], Theorem 17.6.1):** for `1 ≤ k` and
`k + 1 ≤ |ι|`, the average per-coordinate entropy over size-`(k + 1)` subsets is at most that
over size-`k` subsets. -/
theorem han_chain_powersetCard [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    (P : PMF (∀ i, κ i)) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ Fintype.card ι) :
    (∑ T ∈ (Finset.univ : Finset ι).powersetCard (k + 1), entropy (P.map T.restrict)) /
        ((k + 1 : ℝ) * (Nat.choose (Fintype.card ι) (k + 1) : ℝ)) ≤
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard k, entropy (P.map S.restrict)) /
        ((k : ℝ) * (Nat.choose (Fintype.card ι) k : ℝ)) := by
  have h := mul_meanRestrictionEntropy_succ_le P hkn
  unfold meanRestrictionEntropy at h
  simp only [extendedEntropy_eq_ofReal] at h
  have hp : (↑((Fintype.card ι).choose k) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ Fintype.card ι by omega)).ne'
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness)
    (ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top) hp)) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (entropy_nonneg _)] at hh
  rw [mul_comm (↑k + 1 : ℝ), mul_comm (↑k : ℝ), ← div_div,
    ← div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_comm] using hh

/-- **Subadditivity of entropy**: the entropy of a tuple is at most the sum of the entropies of
its coordinates ([CoverThomas2006], Theorem 2.6.6). -/
theorem entropy_le_sum_entropy_map_eval [Fintype ι] (P : PMF (∀ i, α i)) :
    entropy P ≤ ∑ i, entropy (P.map fun x => x i) := by
  classical
  have h := mul_entropy_le_sum_entropy_map_restrict P (fun i => {i}) (k := 1) fun i =>
    one_le_card.2 ⟨i, by simp⟩
  have heval (i : ι) :
      entropy (P.map ({i} : Finset ι).restrict) = entropy (P.map fun x => x i) :=
    entropy_map_eq_of_eq_iff P _ _ fun x y => by simp [funext_iff, Finset.restrict]
  simpa only [Nat.cast_one, one_mul, heval] using h

end Cslib.Probability.PMF

namespace Cslib.Finset

open Cslib.Probability.PMF

variable {ι : Type*} {α : ι → Type*}

/-- **Shearer's lemma for counting**: if every coordinate lies in at least `k ≥ 1` of the sets
`S j`, the `k`-th power of the size of a finite set of tuples is at most the product of the sizes
of its restrictions to the sets `S j`. For Boolean coordinates this bounds a family of sets by
its traces. -/
theorem card_pow_le_prod_card_image_restrict [Finite ι] [DecidableEq ι]
    [∀ i, DecidableEq (α i)] {J : Type*} [Fintype J] (A : Finset (∀ i, α i))
    (S : J → Finset ι) {k : ℕ} (hk0 : 0 < k) (hk : ∀ i, k ≤ #{j | i ∈ S j}) :
    #A ^ k ≤ ∏ j, #(A.image (S j).restrict) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [zero_pow hk0.ne']
  -- Only values attained on A need a finite alphabet.
  let β (i : ι) := ↥(A.image fun x => x i)
  let pack (x : A) : ∀ i, β i := fun i => ⟨x.val i, mem_image_of_mem _ x.property⟩
  have hinj : Function.Injective pack := fun x y h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  let p := uniformOfFinset A.attach (by simpa using hA)
  have he : entropy (p.map pack) = Real.logb 2 A.card := by
    rw [entropy_map_of_injective p hinj, entropy_uniformOfFinset, card_attach]
  have h : (k : ℝ) * Real.logb 2 A.card ≤ ∑ j, Real.logb 2 #(A.image (S j).restrict) :=
    (he ▸ mul_entropy_le_sum_entropy_map_restrict (p.map pack) S hk).trans
      (sum_le_sum fun j _ => by
        rw [PMF.map_comp]
        refine (entropy_map_le_logb_card_image p _).trans_eq ?_
        let unpack (x : ∀ i : S j, β i) : ∀ i : S j, α i := fun i => (x i).val
        have hu : Function.Injective unpack :=
          fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
        rw [← card_image_of_injective _ hu, image_image]
        have hi : univ.image (unpack ∘ (S j).restrict ∘ pack) = A.image (S j).restrict := by
          ext y
          simp only [mem_image, mem_univ, true_and, Subtype.exists]
          exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩
        rw [hi])
  have himage (j : J) : 0 < #(A.image (S j).restrict) := (hA.image _).card_pos
  rw [← Real.logb_pow, ← Real.logb_prod _ _ (fun j _ => by exact_mod_cast (himage j).ne')] at h
  exact_mod_cast (Real.logb_le_logb (b := 2) (by norm_num)
    (by exact_mod_cast pow_pos hA.card_pos k)
    (prod_pos fun j _ => by exact_mod_cast himage j)).mp h

end Cslib.Finset
