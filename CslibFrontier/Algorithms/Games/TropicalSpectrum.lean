/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Games.MeanPayoffPotentialUB
public import CslibFrontier.Algorithms.ShortestPaths.TropicalSpectrum
import Mathlib.Tactic.Linarith

/-!
# Karp's algorithm computes the tropical eigenvalue

Use the underlying one-player graph, ignoring ownership. The existing threshold Bellman–Ford
certificate supplies a feasible label at Karp's value. A minimizing game cycle bounds every
feasible label from above, so potential duality identifies the eigenvalue without a second
implementation of Karp's algorithm.
-/

public section

namespace Cslib.Algorithms.Games.MeanPayoff

variable {n : ℕ} (G : MeanPayoffGame n)

/-- The underlying graph, with rational weights and one arc per outgoing list position.
Parallel edges retain their individual weights. -/
@[expose] def MeanPayoffGame.tropicalGraph :
    ShortestPaths.ArcGraph (Fin n) (Σ i, Fin (G.edges i).length) ℚ where
  src a := a.1
  dst a := ((G.edges a.1).get a.2).target
  weight a := ((G.edges a.1).get a.2).weight

private theorem potential_le_cycleMean {r : ℚ} {x : Fin n → ℚ}
    (hx : ∀ e, r + x (G.tropicalGraph.src e) ≤
      G.tropicalGraph.weight e + x (G.tropicalGraph.dst e))
    {u : Fin n} {l : List (Edge n)} (hl : IsSimpleCycle G u l) : r ≤ cycleMean l := by
  have bound {v : Fin n} {a : List (Edge n)} (ha : IsWalkFrom G v a) :
      r * a.length + x v ≤ (walkWeight a : ℚ) + x (walkEnd v a) := by
    induction a generalizing v with
    | nil => simp [walkWeight, walkEnd]
    | cons e a ih =>
      obtain ⟨k, rfl⟩ := List.get_of_mem ha.1
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, walkWeight,
        Int.cast_add, walkEnd]
      have h := hx ⟨v, k⟩
      simp only [MeanPayoffGame.tropicalGraph] at h
      linarith [ih ha.2]
  have h := bound hl.1
  rw [hl.2.2.1] at h
  have hp : (0 : ℚ) < l.length := by exact_mod_cast List.length_pos_iff.mpr hl.2.1
  exact (le_div_iff₀ hp).mpr (le_of_add_le_add_right h)

private theorem karp_isGreatest (hn : 0 < n) :
    IsGreatest {r | ∃ x : Fin n → ℚ, ∀ e, r + x (G.tropicalGraph.src e) ≤
      G.tropicalGraph.weight e + x (G.tropicalGraph.dst e)} (karpMinCycleMean G hn) := by
  let m := karpMinCycleMean G hn
  let H := thresholdGame G m.num m.den
  let φ := bellmanFordPotential H
  have hf : IsValidPotential H φ :=
    (threshold_le_karpMinCycleMean_iff_bellmanFordPotential G hn m.num m.den m.den_pos).mp
      m.num_div_den.le
  constructor
  · refine ⟨fun i => -(φ i : ℚ) / m.den, ?_⟩
    rintro ⟨i, k⟩
    let e := (G.edges i).get k
    have h : φ e.target ≤ φ i + ((m.den : ℤ) * e.weight - m.num) :=
      hf i ⟨e.target, (m.den : ℤ) * e.weight - m.num⟩
        (List.mem_map.mpr ⟨e, List.get_mem _ k, rfl⟩)
    have hq : (φ e.target : ℚ) ≤ φ i + ((m.den : ℚ) * e.weight - m.num) := by
      exact_mod_cast h
    change m + -(φ i : ℚ) / m.den ≤ (e.weight : ℚ) + -(φ e.target : ℚ) / m.den
    have hd : (0 : ℚ) < m.den := by exact_mod_cast m.den_pos
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne',
      ← (div_eq_iff hd.ne').mp m.num_div_den]
    linarith
  · rintro r ⟨x, hx⟩
    obtain ⟨u, l, hl, he⟩ := exists_simpleCycle_cycleMean_eq_karpMinCycleMean G hn
    exact (potential_le_cycleMean G hx hl).trans_eq he

/-- On a strongly connected one-player graph, Karp's computed minimum cycle mean
is the unique tropical eigenvalue. -/
theorem exists_isTropicalEigenvector_iff_eq_karpMinCycleMean (hn : 0 < n)
    (hc : G.tropicalGraph.HasPositiveWalks) (r : ℚ) :
    (∃ x, G.tropicalGraph.IsTropicalEigenvector r x) ↔ r = karpMinCycleMean G hn := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hm, he⟩ := ShortestPaths.ArcGraph.exists_unique_tropicalEigenvalue hc
  exact (he r).trans (eq_iff_eq_cancel_left.mpr
    (hm.isGreatest_potential.unique (karp_isGreatest G hn)))

end Cslib.Algorithms.Games.MeanPayoff
