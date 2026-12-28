/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Cluster-point sets of asymptotically regular sequences (Ostrowski's lemma)

Compact-tail pseudometric generalization of Ostrowski's lemma (see Bauschke, Dao, and Moursi,
[Lemma 2.6, p. 4](https://cmps-people.ok.ubc.ca/bauschke/Research/95.pdf#page=4), crediting
Ostrowski's Theorem 26.1, with the classical finite-dimensional bounded case as Corollary 2.7).

For a sequence `x : ℕ → X` in a pseudometric space that eventually lies in a compact set `K` and has
vanishing step sizes `dist (x (t + 1)) (x t) → 0`, its set of cluster points
`{y | MapClusterPt y atTop x}` (equivalently the singleton `omegaLimit` via
`mem_omegaLimit_singleton_iff_mapClusterPt`) is compact and connected (in particular nonempty). In
a metric space, `K` is closed and the cluster set lies in `K`; in a general pseudometric space, the
proof yields containment in `closure K` (for instance, a constant sequence in a singleton can have
more than one cluster point at distance zero).

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.ForMathlib.isCompact_setOfPred_mapClusterPt`: if `x` eventually lies in a compact set `K`
  of an `R₁` space, then `{y | MapClusterPt y f x}` is compact.
* `Cslib.ForMathlib.isConnected_setOfPred_mapClusterPt_of_tendsto_dist`: compact-tail pseudometric
  generalization of Ostrowski's lemma — if `x : ℕ → X` eventually lies in a compact set `K` of a
  pseudometric space and `dist (x (t + 1)) (x t) → 0`, then `{y | MapClusterPt y atTop x}` is
  connected (hence nonempty).
-/

public section

namespace Cslib.ForMathlib

open Filter Metric Set
open scoped Topology

/-- If `x` eventually lies in a compact subset `K` of an `R₁` space, then its set of cluster
points along `f` is compact. -/
theorem isCompact_setOfPred_mapClusterPt {α X : Type*} [TopologicalSpace X] [R1Space X]
    {f : Filter α} {K : Set X} (hK : IsCompact K) {x : α → X} (hmem : ∀ᶠ t in f, x t ∈ K) :
    IsCompact {y | MapClusterPt y f x} :=
  hK.closure.of_isClosed_subset isClosed_setOfPred_clusterPt fun _ hy =>
    mem_closure_iff_clusterPt.mpr (ClusterPt.mono hy (le_principal_iff.mpr hmem))

/-- **Ostrowski's lemma (compact-tail pseudometric generalization):** in a pseudometric space, if
`x : ℕ → X` eventually stays in a compact set `K` and `dist (x (t + 1)) (x t) → 0`, then
`{y | MapClusterPt y atTop x}` is connected (and therefore nonempty). See Bauschke, Dao, and Moursi,
[Lemma 2.6, p. 4](https://cmps-people.ok.ubc.ca/bauschke/Research/95.pdf#page=4) (crediting
Ostrowski's Theorem 26.1; Corollary 2.7 for the classical finite-dimensional bounded case). In a
metric space the cluster set lies in `K`; in a general pseudometric space it lies in `closure K`. -/
theorem isConnected_setOfPred_mapClusterPt_of_tendsto_dist {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {x : ℕ → X} (hmem : ∀ᶠ t in atTop, x t ∈ K)
    (hstep : Tendsto (fun t => dist (x (t + 1)) (x t)) atTop (𝓝 0)) :
    IsConnected {y | MapClusterPt y atTop x} := by
  set Ω : Set X := {y | MapClusterPt y atTop x}
  obtain ⟨y₀, _, hy₀⟩ := hK.exists_clusterPt (f := Filter.map x atTop) (le_principal_iff.mpr hmem)
  refine ⟨⟨y₀, hy₀⟩, fun U V hU hV hUV ⟨a, haΩ, haU⟩ ⟨b, hbΩ, hbV⟩ => ?_⟩
  by_contra hdisj
  have hempty : ∀ z ∈ Ω, z ∈ U → z ∉ V := fun z hz h1 h2 => hdisj ⟨z, hz, h1, h2⟩
  have hcomp : IsCompact Ω := isCompact_setOfPred_mapClusterPt hK hmem
  set A : Set X := Ω \ V
  set B : Set X := Ω \ U
  have hAB : Disjoint A B := disjoint_left.mpr fun z hzA hzB =>
    (hUV hzA.1).elim hzB.2 hzA.2
  obtain ⟨r, hr, hsep⟩ :=
    Metric.exists_pos_forall_lt_edist (hcomp.diff hV) (isClosed_setOfPred_clusterPt.sdiff hU) hAB
  set δ : ℝ := (r : ℝ) / 3 with hδ_def
  have hδ : 0 < δ := by linarith [show (0 : ℝ) < r from hr]
  have hgap : ∀ y ∈ thickening δ A, ∀ z ∈ thickening δ B, δ < dist y z := by
    intro y hy z hz
    obtain ⟨u, hu, hyu⟩ := mem_thickening_iff.mp hy
    obtain ⟨v, hv, hzv⟩ := mem_thickening_iff.mp hz
    have huv : (r : ℝ) < dist u v := by
      have h := hsep u hu v hv
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r)).mp h
    linarith [dist_triangle u y v, dist_triangle y z v, dist_comm u y]
  have hev_in : ∀ᶠ t in atTop, x t ∈ thickening δ A ∪ thickening δ B := by
    by_contra hnot
    rw [not_eventually] at hnot
    have hfreq : ∃ᶠ t in atTop, x t ∈ K \ (thickening δ A ∪ thickening δ B) :=
      (hnot.and_eventually hmem).mono fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩
    have : NeBot (Filter.map x atTop ⊓ 𝓟 (K \ (thickening δ A ∪ thickening δ B))) :=
      Filter.frequently_iff_neBot.mp hfreq
    obtain ⟨z, hz, hzΩ⟩ := (hK.diff (isOpen_thickening.union isOpen_thickening)).exists_clusterPt
      (f := Filter.map x atTop ⊓ 𝓟 (K \ (thickening δ A ∪ thickening δ B))) inf_le_right
    have hz' : z ∈ Ω := hzΩ.mono inf_le_left
    by_cases hzV : z ∈ V
    · exact hz.2 (Or.inr (self_subset_thickening hδ B ⟨hz', fun hzU => hempty z hz' hzU hzV⟩))
    · exact hz.2 (Or.inl (self_subset_thickening hδ A ⟨hz', hzV⟩))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev_in.and (hstep.eventually (gt_mem_nhds hδ)))
  have ha' : a ∈ thickening δ A := self_subset_thickening hδ A ⟨haΩ, hempty a haΩ haU⟩
  have hb' : b ∈ thickening δ B :=
    self_subset_thickening hδ B ⟨hbΩ, fun hbU => hempty b hbΩ hbU hbV⟩
  obtain ⟨t₁, ht₁, ht₁A⟩ := frequently_atTop.mp (haΩ.frequently (isOpen_thickening.mem_nhds ha')) T₀
  have hall : ∀ t ≥ t₁, x t ∈ thickening δ A := fun t ht => by
    induction ht with
    | refl => exact ht₁A
    | @step m hm ih =>
      exact (hT₀ (m + 1) (Nat.le_succ_of_le (ht₁.trans hm))).1.resolve_right fun hB => by
        linarith [hgap _ ih _ hB, dist_comm (x m) (x (m + 1)), (hT₀ m (ht₁.trans hm)).2]
  obtain ⟨t₂, ht₂, ht₂B⟩ := frequently_atTop.mp (hbΩ.frequently (isOpen_thickening.mem_nhds hb')) t₁
  linarith [hgap _ (hall t₂ ht₂) _ ht₂B, dist_self (x t₂)]

end Cslib.ForMathlib
