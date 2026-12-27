/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.CosystolicExpansion

/-!
# Local-to-global non-abelian 1-cosystolic and 1-coboundary expansion

Umbrella module re-exporting the local-to-global non-abelian `1`-cosystolic and `1`-coboundary
expansion formalization on finite pure `d`-uniform weighted simplicial complexes (`d ≥ 4`):

* `CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.GreedyBianchi`:
  explicit constants (`cosysAlpha`, `cosysDistFactor`, `cosysThreshold`, `cosysSpectralBound`),
  local edge votes (`edgeVoteWeight`), slack local minimality (`IsLocallyMinimal`), Step 1
  slack greedy descent (`exists_locallyMinimal`), and Step 2 non-abelian Bianchi edge-link
  bounds (`bianchi_vote_eq`, `bad_triangle_of_unique_bad_edge`, `bianchi_edge_link_bound`).
* `CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.CosystolicExpansion`:
  Step 3 light-vertex amplification (`light_vertex_amplification`), Step 4 heavy-vertex mass
  suppression, `HasCosystolicExpansion`, and both small-defect and unconditional full-range
  local-to-global `1`-cosystolic and `1`-coboundary expansion theorems
  (`exists_cocycle_close_of_local_coboundary_expansion`,
  `hasCosystolicExpansion_of_local_coboundary_expansion`, `coboundaryDist_le_of_h1_trivial`,
  `hasCoboundaryExpansion_of_h1_trivial`).

## Main definitions

* `Cslib.HighDimExpander.cosysAlpha`, `cosysDistFactor`, `cosysThreshold`, `cosysSpectralBound`:
  explicit numerical constants `α = 1 / (4 × 10⁷)`, `C₀ = 4 / (3 α)`, `δ₀ = β₀ α / 80`, and
  `λ_cosys = min(10⁻¹¹, β₀ √α / (80 √3))`.
* `Cslib.HighDimExpander.WeightedPureComplex.edgeVoteWeight`: probability weight of the local
  edge vote `φ(u, z) * φ(z, w) = γ`.
* `Cslib.HighDimExpander.WeightedPureComplex.IsLocallyMinimal`: slack local-optimality structure
  combining single-edge flip optimality (`edgeVoteWeight_le`) and heavy-vertex star decoding
  optimality (`star_decoding_gt`).
* `Cslib.HighDimExpander.WeightedPureComplex.HasCosystolicExpansion`: unconditional global
  `1`-cocycle expansion predicate (`∀ φ, ∃ ψ, ψ.IsCocycle ∧ β * dist(φ, ψ) ≤ wt(δφ)`).

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.exists_locallyMinimal`: slack greedy descent produces
  a locally minimal `φ*` within distance `C₀ * (wt(δφ) - wt(δφ*))`.
* `Cslib.HighDimExpander.WeightedPureComplex.bianchi_edge_link_bound`: non-abelian Bianchi
  identity and edge-link expansion lower bound `p_bad + p_{B_v} ≥ (4/5)(1 - λ) ρ({v, u})`.
* `Cslib.HighDimExpander.WeightedPureComplex.light_vertex_amplification`: `ν_v ≥ (11/10) μ_v` for
  every light vertex (`μ_v < α`).
* `Cslib.HighDimExpander.WeightedPureComplex.exists_cocycle_close_of_local_coboundary_expansion`:
  small-defect non-abelian local-to-global `1`-cosystolic expansion theorem.
* `Cslib.HighDimExpander.WeightedPureComplex.hasCosystolicExpansion_of_local_coboundary_expansion`:
  unconditional full-range `1`-cosystolic expansion for arbitrary group `Γ`.
* `Cslib.HighDimExpander.WeightedPureComplex.coboundaryDist_le_of_h1_trivial`: small-defect
  specialization to `1`-coboundary expansion when `Z¹(X; Γ) = B¹(X; Γ)`.
* `Cslib.HighDimExpander.WeightedPureComplex.hasCoboundaryExpansion_of_h1_trivial`: unconditional
  full-range `1`-coboundary expansion for arbitrary group `Γ` when `Z¹(X; Γ) = B¹(X; Γ)`.

## Scope

This stack proves a self-contained two-sided `k = 1` cocycle-expansion theorem (matching the
cocycle-expansion definition in [DiksteinDinur2024], Section 2.1, without the large-cosystole
lower bound of [EvraKaufman2016] and [KaufmanMass2022]).

## Implementation notes

Internal vertex-link counting and `T₀` double-counting infrastructure lives in
`CslibFrontier.Foundations.Combinatorics.HighDimExpander.LocalToGlobal.LinkCounting`, which is
imported privately by `CosystolicExpansion` so downstream clients see only the public
local-to-global API.

## References

* [DiksteinDinur2024]: Y. Dikstein and I. Dinur, *Coboundary and cosystolic expansion without
  dependence on dimension or degree* (arXiv:2304.01608v3), Section 2.1, Thm. 1.2, Thm. 3.1,
  and Rem. 3.12.
* [EvraKaufman2016]: S. Evra and T. Kaufman, *Bounded Degree Cosystolic Expanders of Every
  Dimension* (arXiv:1510.00839v3).
* [KaufmanMass2022]: T. Kaufman and D. Mass, *Unique-Neighbor-Like Expansion and
  Group-Independent Cosystolic Expansion* (arXiv:2211.09482v1).
-/
