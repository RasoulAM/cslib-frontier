/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TriangleCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy

/-!
# Counting triangles in Hamming graphs

[GuruswamiRudraSudan2025, Exercises 4.9–4.10, pp. 90–91]. A triangle rooted at a binary
word is encoded by one word over a four-letter alphabet. This yields an exponential saving
over the degree-squared bound. We take lengths `5 * k` so the target distance is exactly
`k`. The final step takes the general independent-set estimate as an explicit hypothesis,
as allowed in Exercise 4.10(iv).
-/

public section

open Finset SimpleGraph

namespace Cslib.Code

open Cslib.ForMathlib.SimpleGraph

/-- The graph for target distance `r + 1` in Exercise 4.9. -/
def hammingGraph (ι α : Type*) [Fintype ι] [DecidableEq α] (r : ℕ) : SimpleGraph (ι → α) where
  Adj x y := x ≠ y ∧ hammingDist x y ≤ r
  symm := ⟨fun x y h => ⟨Ne.symm h.1, (hammingDist_comm y x).trans_le h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

instance (r : ℕ) : DecidableRel (hammingGraph ι α r).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ hammingDist x y ≤ r))

/-- Exercise 4.9(i). Independent sets are codes of the promised distance. -/
theorem le_minDist_of_isIndepSet_hammingGraph {r : ℕ} {S : Set (ι → α)}
    (hind : (hammingGraph ι α r).IsIndepSet S) : ↑(r + 1 : ℕ) ≤ minDist S := by
  refine le_minDist_iff.mpr ?_
  intro x hx y hy hne
  exact ENat.natCast_le_natCast.mpr (Nat.lt_of_not_ge fun h =>
    (hammingGraph ι α r).isIndepSet_iff.mp hind hx hy hne ⟨hne, h⟩)

/-- The closed neighborhood has exactly the volume of a ball. -/
theorem degree_hammingGraph_add_one [DecidableEq ι] [Fintype α] (r : ℕ) (x : ι → α) :
    (hammingGraph ι α r).degree x + 1 =
      ∑ j ∈ range (r + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j := by
  have hb : insert x ((hammingGraph ι α r).neighborFinset x) =
      univ.filter (fun y => hammingDist x y ≤ r) := by
    ext y
    by_cases h : x = y
    · subst y
      simp
    · rw [mem_insert, SimpleGraph.mem_neighborFinset, mem_filter]
      simp [hammingGraph, h, Ne.symm h]
  simpa only [card_insert_of_notMem ((hammingGraph ι α r).notMem_neighborFinset_self _),
    card_neighborFinset_eq_degree, card_filter_hammingDist_le_eq_sum_choose_mul_pow
      (fun _ => rfl)] using congrArg Finset.card hb

-- At length two and radius one, the two neighbors exclude both the center and its complement.
private example (x : Fin 2 → Bool) : (hammingGraph (Fin 2) Bool 1).degree x = 2 := by
  have h := degree_hammingGraph_add_one 1 x
  norm_num [sum_range_succ] at h
  omega

private theorem paired_distance (x y z : ι → Bool) :
    2 * hammingDist (fun i => (x i, x i)) (fun i => (y i, z i)) =
      hammingDist x y + hammingDist x z + hammingDist y z := by
  simp only [hammingDist, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> cases z i <;> decide

/-- Exercise 4.10(ii). Every coordinate of disagreement contributes two to the perimeter. -/
theorem card_triangles_hammingGraph_le (n d : ℕ) :
    #((hammingGraph (Fin n) Bool (d - 1)).cliqueFinset 3) ≤
      2 ^ n * ∑ j ∈ range (3 * d / 2 + 1), n.choose j * 3 ^ j := by
  rw [show 2 ^ n = Fintype.card (Fin n → Bool) by simp]
  refine card_triangles_le_of_cover _
    (fun x => univ.filter fun u : Fin n → Bool × Bool =>
      hammingDist (fun i => (x i, x i)) u ≤ 3 * d / 2)
    (fun x u => {x, fun i => (u i).1, fun i => (u i).2}) _ (fun x => ?_) ?_
  · rw [card_filter_hammingDist_le_eq_sum_choose_mul_pow (q := 4) (fun _ => by simp)]
    simp
  · intro x y z hxy hxz hyz
    refine ⟨fun i => (y i, z i), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have h := paired_distance x y z
    have := hxy.2
    have := hxz.2
    have := hyz.2
    omega

open Real Filter Topology

private theorem entropy_gap :
    qaryEntropy 4 (3 / 10) < 2 * binEntropy (1 / 5) := by
  have h := log_lt_log (by positivity : (0 : ℝ) < 10 ^ 3 * (10 / 7) ^ 7)
    (by norm_num : (10 : ℝ) ^ 3 * (10 / 7) ^ 7 < 5 ^ 4 * (5 / 4) ^ 16)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  rw [Cslib.qaryEntropy_eq _ (by norm_num) (by norm_num)]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def,
    show (1 : ℝ) - 3 / 10 = 7 / 10 by norm_num,
    show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num,
    show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num]
  simp (disch := norm_num) only [log_div, log_one, Nat.cast_ofNat] at h ⊢
  linarith

private theorem degree_bounds {k : ℕ} (hk : 2 ≤ k) :
    let Δ := (hammingGraph (Fin (5 * k)) Bool (k - 1)).maxDegree
    (5 * k).choose k ≤ 5 * Δ ∧ Δ ≤ 2 * (5 * k).choose k := by
  dsimp only
  obtain ⟨x, hx⟩ := (hammingGraph (Fin (5 * k)) Bool (k - 1)).exists_maximal_degree_vertex
  rw [hx]
  have hdeg := degree_hammingGraph_add_one (k - 1) x
  simp only [Fintype.card_fin, Fintype.card_bool, Nat.reduceSub, one_pow, mul_one,
    Nat.sub_add_cancel (show 1 ≤ k by omega)] at hdeg
  constructor
  · have hterm : (5 * k).choose (k - 1) + 1 ≤ ∑ i ∈ range k, (5 * k).choose i := by
      have hsub : {k - 1, 0} ⊆ range k := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_range]
        omega
      simpa [show k - 1 ≠ 0 by omega] using
        sum_le_sum_of_subset (f := (5 * k).choose) hsub
    have hstep := Nat.choose_succ_right_eq (5 * k) (k - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at hstep
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    rw [hstep, mul_comm 5 (_root_.SimpleGraph.degree _ _), mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  · have hu := sum_range_choose_le_two_mul_choose (n := 5 * k) (d := k) (by omega)
    rw [sum_range_succ] at hu
    omega

private theorem eventually_log_degree {a : ℝ} (ha : a < binEntropy (1 / 5)) :
    ∀ᶠ k : ℕ in atTop,
      let Δ := (hammingGraph (Fin (5 * k)) Bool (k - 1)).maxDegree
      0 < Δ ∧ (5 * k : ℝ) * a ≤ log Δ := by
  have hlim : Tendsto (fun k : ℕ => log (30 * k) / (30 * k)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => (30 * k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
  filter_upwards [eventually_ge_atTop 2,
    hlim.eventually (gt_mem_nhds (show 0 < (binEntropy (1 / 5) - a) / 6 by linarith))]
    with k hk hlog
  let Δ := (hammingGraph (Fin (5 * k)) Bool (k - 1)).maxDegree
  have hc : (5 * k).choose k ≤ 5 * Δ := (degree_bounds hk).1
  have hpos : 0 < Δ := by
    have := Nat.choose_pos (n := 5 * k) (k := k) (by omega)
    omega
  refine ⟨hpos, ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h := exp_mul_binEntropy_le_succ_mul_choose (n := 5 * k) (w := k) (by omega)
  push_cast at h
  rw [show (k : ℝ) / (5 * k) = 1 / 5 by field_simp] at h
  have hbound : exp (5 * k * binEntropy (1 / 5)) ≤ (30 * k) * (Δ : ℝ) := by
    refine h.trans ?_
    calc
      _ ≤ (5 * k + 1 : ℝ) * (5 * Δ) := by
        gcongr
        exact_mod_cast hc
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  rw [← le_log_iff_exp_le (by positivity), log_mul (by positivity) (by positivity)] at hbound
  replace hlog := (div_lt_iff₀ (by positivity : 0 < (30 * k : ℝ))).mp hlog
  change 5 * (k : ℝ) * a ≤ log Δ
  linarith

/-- Exercise 4.10(iii). For `n = 5k` the number of triangles is eventually at most
`N Δ^(2-η)`, with a fixed positive saving in the exponent. -/
theorem eventually_card_triangles_hammingGraph_le :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ k : ℕ in atTop,
      let G := hammingGraph (Fin (5 * k)) Bool (k - 1)
      (#(G.cliqueFinset 3) : ℝ) ≤ 2 ^ (5 * k) * (G.maxDegree : ℝ) ^ (2 - η) := by
  let b := qaryEntropy 4 (3 / 10)
  have hb : 0 ≤ b := qaryEntropy_nonneg (by norm_num) (by norm_num)
  obtain ⟨a, ha, ha'⟩ := exists_between
    (show b / 2 < binEntropy (1 / 5) by linarith [entropy_gap])
  have ha₀ : 0 < a := by linarith
  refine ⟨2 - b / a, sub_pos.mpr ((div_lt_iff₀ ha₀).mpr (by linarith)), ?_⟩
  filter_upwards [eventually_log_degree ha'] with k hk
  let G := hammingGraph (Fin (5 * k)) Bool (k - 1)
  have hΔ : 0 < (G.maxDegree : ℝ) := by exact_mod_cast hk.1
  have ht := Nat.cast_le (α := ℝ) |>.mpr (card_triangles_hammingGraph_le (5 * k) k)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hv := sum_choose_mul_pow_le_exp_mul_qaryEntropy (n := 5 * k) (q := 4)
    (r := 3 * k / 2) (α := 3 / 10) (by decide) (by norm_num) (by norm_num) (by
      push_cast
      linarith [show (2 : ℝ) * ↑(3 * k / 2 : ℕ) ≤ 3 * k by exact_mod_cast Nat.mul_div_le _ _])
  refine hv.trans ?_
  rw [sub_sub_cancel, rpow_def_of_pos hΔ, exp_le_exp]
  push_cast
  calc
    _ = (5 * k * a) * (b / a) := by
      unfold b
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hk.2 (div_nonneg hb ha₀.le)

/-- Exercise 4.10(iv), conditional on the graph theorem supplied there. The hypothesis
`hind` uses the triangle bound with constant one and only demands the independent set for
sufficiently large maximum degree. The conclusion is the claimed lower bound with the
binomial denominator cleared. -/
theorem exists_binary_code_of_sparse_triangles
    (hind : ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        D ≤ G.maxDegree →
        (#(G.cliqueFinset 3) : ℝ) ≤ Fintype.card V * (G.maxDegree : ℝ) ^ (2 - η) →
        ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧
          c * Fintype.card V * log G.maxDegree ≤ (#s : ℝ) * G.maxDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ∃ s : Finset (Fin (5 * k) → Bool), (k : ℕ∞) ≤ minDist (s : Set (Fin (5 * k) → Bool)) ∧
        C * (5 * k) * 2 ^ (5 * k) ≤ (#s : ℝ) * (5 * k).choose k := by
  obtain ⟨η, hη, ht⟩ := eventually_card_triangles_hammingGraph_le
  obtain ⟨c, hc, D, hind⟩ := hind η hη
  obtain ⟨a, ha, ha'⟩ := exists_between (binEntropy_pos (p := 1 / 5) (by norm_num) (by norm_num))
  refine ⟨c * a / 2, by positivity, ?_⟩
  have hg : Tendsto (fun k : ℕ => (5 * k : ℝ) * a) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_mul_const ha
  filter_upwards [ht, eventually_log_degree ha', hg.eventually (eventually_ge_atTop (D : ℝ)),
    eventually_ge_atTop 2] with k ht hk hD hk₂
  let G := hammingGraph (Fin (5 * k)) Bool (k - 1)
  have hlarge : D ≤ G.maxDegree := by
    have hpos : 0 < (G.maxDegree : ℝ) := by exact_mod_cast hk.1
    exact_mod_cast (hD.trans hk.2).trans (log_le_self hpos.le)
  have hcard : (Fintype.card (Fin (5 * k) → Bool) : ℝ) = 2 ^ (5 * k) := by simp
  obtain ⟨s, hs, hsize⟩ := hind _ G hlarge (by rw [hcard]; exact ht)
  rw [hcard] at hsize
  refine ⟨s, ?_, ?_⟩
  · simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using
      le_minDist_of_isIndepSet_hammingGraph hs
  · have hu : (G.maxDegree : ℝ) ≤ 2 * (5 * k).choose k := by exact_mod_cast (degree_bounds hk₂).2
    have hsize' := (mul_le_mul_of_nonneg_left hk.2
      (show 0 ≤ c * 2 ^ (5 * k) by positivity)).trans hsize
    linarith [hsize'.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg s.card))]

end Cslib.Code
