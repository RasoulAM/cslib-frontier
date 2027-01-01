/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (chapter examples)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndependentCover
import CslibFrontier.Foundations.Data.Code.AsymptoticBounds
import CslibFrontier.Foundations.Data.Code.ConditionalGenerator
import CslibFrontier.Foundations.Data.Code.Griesmer
import CslibFrontier.Foundations.Data.Code.GriesmerReedMuller
import CslibFrontier.Foundations.Data.Code.HammingTriangles
import CslibFrontier.Foundations.Data.Code.Puncturing
import CslibFrontier.Foundations.Data.Code.RandomKernels
import CslibFrontier.Foundations.Geometry.Euclidean.Angle.Cap

/-!
# Greedy packing and sharp cases of the geometric bounds in Chapter 4
-/

open Cslib.Code Cslib.ForMathlib.InnerProductGeometry
open scoped RealInnerProductSpace

-- The last word is accepted first. Reject its neighbor and ignore a duplicate.
example : gilbertGreedy (ι := Fin 2) (β := fun _ => Bool) 1
    [![false, false], ![true, true], ![false, true], ![true, true]] =
    {![false, false], ![true, true]} := by decide

-- Lemma 4.4.3(ii) is the zero-center case of the spherical cap estimate.
example {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : ι → V) (hv : ∀ i, ‖v i‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ -ε) :
    (Fintype.card ι : ℝ) ≤ 1 + 1 / ε := by
  have hb := card_mul_sq_sub_le_of_le_inner (x := (0 : V)) (by simp)
    (s := Finset.univ) (y := v) (fun i _ => hv i) (κ := 0) (γ := -ε)
    le_rfl (by linarith) (by simp) (fun i _ j _ => h i j)
  rw [← sub_le_iff_le_add', le_div_iff₀ hε]
  simp only [Finset.card_univ] at hb
  linarith

-- Exercise 4.14. First-order Reed–Muller codes attain 2n at distance n/2.
example (m : ℕ) :
    Nat.card (reedMuller (ZMod 2) (m + 1) 1) = 2 * 2 ^ (m + 1) ∧
    minDist (reedMuller (ZMod 2) (m + 1) 1 : Set ((Fin (m + 1) → ZMod 2) → ZMod 2)) =
      ↑(2 ^ m : ℕ) := by
  rw [card_linearCode_eq_pow_finrank, finrank_reedMuller_firstOrder,
    minDist_reedMuller_firstOrder _ (Nat.succ_pos m), ZMod.card]
  simp [pow_succ']

open Finset Cslib.ForMathlib.SimpleGraph

-- Exercise 4.9(ii). Bound every closed neighborhood by Δ + 1.
example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ Fintype.card V ≤ #s * (G.maxDegree + 1) := by
  obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
  have hm := hs.isMaximalIndepSet s
  refine ⟨s, hm.1, (card_le_sum_degree_add_one hm).trans ?_⟩
  simpa using sum_le_sum (s := s) fun x _ => Nat.add_le_add_right (G.degree_le_maxDegree x) 1

-- Exercise 4.9(i, iii). Radius r corresponds to target distance r + 1.
example {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (r : ℕ) :
    ∃ s : Finset (ι → α), ↑(r + 1 : ℕ) ≤ minDist (s : Set (ι → α)) ∧
      Fintype.card α ^ Fintype.card ι ≤
        #s * ∑ j ∈ range (r + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j := by
  classical
  let G := hammingGraph ι α r
  obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
  have hm := hs.isMaximalIndepSet s
  refine ⟨s, le_minDist_of_isIndepSet_hammingGraph hm.1, ?_⟩
  rw [← Fintype.card_fun]
  refine (card_le_sum_degree_add_one hm).trans ?_
  simp only [G, degree_hammingGraph_add_one, sum_const, smul_eq_mul, le_refl]

-- Exercise 4.11. For length n + r and distance r + 1, puncture r times by Exercise 1.7.
example {α : Type*} [Fintype α] [DecidableEq α] (n r : ℕ)
    (C : Set (Fin (n + r) → α)) (h : minDist C = ↑(r + 1 : ℕ)) :
    Nat.card C ≤ Fintype.card α ^ n := by
  induction r with
  | zero =>
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using
      Nat.card_le_card_of_injective (Subtype.val : C → Fin (n + 0) → α) Subtype.val_injective
  | succ r ih =>
    obtain ⟨i, he, hd⟩ := exists_card_eq_minDist_puncture (n := n + r) (by omega) h
    rw [← he]
    exact ih _ hd

-- With one binary input and target weight two, every column must be nonzero.
example : conditionalGenerator [![0], ![1]] 2 (fun _ => 2) =
    (!![1; 1] : Matrix (Fin 2) (Fin 1) (ZMod 2)) := by decide

-- Exercise the last row well beyond the two-row example. With one candidate,
-- every step chooses it independently of the residual score.
example : conditionalGenerator [![(1 : ZMod 2)]] 32 (fun _ => 0) 31 0 = 1 := by decide

-- The entropy budget at zero radius allows full rate.
example (n : ℕ) :
    Fintype.card (ZMod 2) ^ n *
      (∑ i ∈ range (0+1), n.choose i * (Fintype.card (ZMod 2) - 1) ^ i) ≤
      Fintype.card (ZMod 2) ^ n := by
  apply pow_mul_ball_le_pow (δ := 0)
  · simp
  · simp
    norm_num
  · simp
  · simp [Real.qaryEntropy_zero]

-- Exercises 4.19 and 4.20. Both bounds follow from the same Griesmer sum.
example {ι F : Type*} [Fintype ι] [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (ι → F)) {d : ℕ} (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hd' : 1 ≤ d) (hk : 1 ≤ Module.finrank F C) :
    let q := Fintype.card F
    let k := Module.finrank F C
    q ^ k * (q * d) ≤ q ^ k * (q - 1) * Fintype.card ι + q * d ∧
      d + (k - 1) ≤ Fintype.card ι := by
  have hg := sum_ceilDiv_pow_le_card C hd
  exact ⟨(plotkin_le_sum_ceilDiv_pow _ _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _),
    (add_sub_one_le_sum_ceilDiv_pow hd' hk Fintype.card_pos).trans hg⟩
