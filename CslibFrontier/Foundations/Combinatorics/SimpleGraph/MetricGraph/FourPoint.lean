/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/MetricGraph/FourPoint.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Tree
import Mathlib.Tactic.Linarith

/-!
# Recovering attachment points in a metric tree

The converse (constructing a tree from a finite metric) remains open here. We prove
the necessary direction of [MaclaganSturmfels2014], Lemma 4.3.6, p. 173, for points
anywhere in a finite tree with strictly positive edge lengths.
For every ordering, one pairing is bounded by
the larger of the other two. Thus no pairing can be the unique maximum.

The attachment of `c` to the path from `a` to `b` is their median. The difference
of the two cross sums recovers twice the separation of the attachments of `c` and
`d`, including when they coincide.
-/

public section

open SimpleGraph SimpleGraph.MetricGraph

namespace Cslib.ForMathlib.SimpleGraph.MetricGraph

variable {V : Type*} [Finite V] {W : WeightedGraph V}

/-- A point on the path from `a` to `b` lies on at least one of the paths from
the endpoints to `c`. Hence one reverse triangle bound is exact. -/
theorem dist_eq_max_sub_of_mem_interval (hT : W.graph.IsTree) {a b p : MetricGraph W}
    (hp : p ∈ interval a b) (c : MetricGraph W) :
    dist c p = max (dist a c - dist a p) (dist c b - dist p b) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rcases interval_subset_union hT a c b hp with h | h
    · apply le_max_of_le_left
      linarith [mem_interval_iff.mp h, dist_comm c p]
    · apply le_max_of_le_right
      linarith [mem_interval_iff.mp h]
  · linarith [dist_triangle a p c, dist_comm c p]
  · linarith [dist_triangle c p b]

/-- The four-point inequality for tree distances, including repeated labels.
Positive-edge case of necessity in [MaclaganSturmfels2014], Lemma 4.3.6. -/
theorem fourPoint_of_isTree (hT : W.graph.IsTree) (a b c d : MetricGraph W) :
    dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c) := by
  let p := treeMedian hT a b d
  have hp : p ∈ interval a b := treeMedian_mem_xy hT a b d
  have hab := mem_interval_iff.mp hp
  have hbd : dist b p + dist p d = dist b d := mem_interval_iff.mp (treeMedian_mem_yz hT a b d)
  have hda : dist d p + dist p a = dist d a := mem_interval_iff.mp (treeMedian_mem_zx hT a b d)
  have h := dist_triangle c p d
  rw [dist_eq_max_sub_of_mem_interval hT hp c] at h
  rcases max_choice (dist a c - dist a p) (dist c b - dist p b) with e | e
  · apply le_max_of_le_left
    linarith [dist_comm p b]
  · apply le_max_of_le_right
    linarith [dist_comm p a, dist_comm p d, dist_comm d a, dist_comm c b]

/-- Recover the separation of the two attachments on the path from `a` to `b`
using only the four cross distances. -/
theorem dist_treeMedian_eq_half_abs (hT : W.graph.IsTree) (a b c d : MetricGraph W) :
    dist (treeMedian hT a b c) (treeMedian hT a b d) =
      |dist a c + dist b d - (dist a d + dist b c)| / 2 := by
  have coord (x : MetricGraph W) :
      dist a (treeMedian hT a b x) = (dist a b + dist a x - dist b x) / 2 := by
    let p := treeMedian hT a b x
    linarith [mem_interval_iff.mp (treeMedian_mem_xy hT a b x),
      mem_interval_iff.mp (treeMedian_mem_yz hT a b x),
      mem_interval_iff.mp (treeMedian_mem_zx hT a b x),
      dist_comm p b, dist_comm p a, dist_comm p x, dist_comm x a]
  rw [interval_dist_eq_abs hT (treeMedian_mem_xy hT a b c) (treeMedian_mem_xy hT a b d),
    coord, coord, div_sub_div_same, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2
  linarith

end Cslib.ForMathlib.SimpleGraph.MetricGraph
