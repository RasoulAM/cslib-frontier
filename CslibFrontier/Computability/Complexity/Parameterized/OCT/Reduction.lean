/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.CNF
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Transfer
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Regions
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Shadow
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith

/-!
# Reducing OCT compression to a family of deletion regions

Assume a cut cover of the port graph and labels for the two transfer matrices of its torso.
The resulting family contains a region admitting a solution whenever one exists.
Its construction does not use the retained boundary vertices or their colors.
Column selection may use a noncomputable order. Neither the cover nor the labels
are constructed here.

## Main results

* `Cslib.Complexity.OCT.Reduction.of_tests` builds a bounded family using any column
  selector satisfying the span and size guarantees, given separating tests.
* `Cslib.Complexity.OCT.Reduction.from_labels` uses the two transfer matrices and the
  valued-field column selection theorem to obtain the family.
* `Cslib.Complexity.OCT.Reduction.Valid.padded` bounds the number of variables for every
  region at one common scale.

## References

Adapted from SiliconRaven's
[OCT/Reduction.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Reduction.lean)
and [OCT/Rates.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Rates.lean).
-/

public section

namespace Cslib.Complexity.OCT.Reduction

open Finset Network Regions Cslib.ForMathlib.Digraph

variable {W H : Type*}

/-- A family of candidate regions for a boundary of size at most `k + 1` and block size `b`. -/
structure Valid (G : Instance W H) (k b : ℕ) (C : Family H) : Prop where
  /-- At least one region suffices whenever the compression is feasible. -/
  correct : Solves G k ↔ ∃ J ∈ C, CNF.Restricted G J k
  /-- Increasing the block size decreases the allowed region size. -/
  size : ∀ J ∈ C, J.card * b ≤ 101 * (k + 1) ^ 2
  /-- The number of distinct regions is bounded independently of the interior. -/
  count : C.card ≤ maxRegions (k + 1) b

/-- For a valid family at positive scale, uniform padding uses 23 variables per vertex for the
boundary and promoted region, whose combined size is at most `102 * (k + 1) * r`. -/
abbrev paddingFactor : ℕ := 23 * 102

/-- At block size `⌈(k + 1) / r⌉`, every query fits the same variable budget.
A boundary of size at most `k + 1` and the promoted vertices each use 23 variables per vertex. -/
theorem Valid.padded {G : Instance W H} {r k : ℕ} {C : Family H}
    (h : Valid G k ((k + 1) ⌈/⌉ r) C) (hr : 0 < r) {J : Finset H} (hj : J ∈ C) :
    23 * (k + 1 + J.card) ≤ paddingFactor * (k + 1) * r := by
  unfold paddingFactor
  have hl : k + 1 ≤ r * ((k + 1) ⌈/⌉ r) := (ceilDiv_le_iff_le_mul hr).mp le_rfl
  have hh := (Nat.mul_le_mul_left J.card hl).trans_eq (mul_left_comm _ _ _)
  have hs := hh.trans (Nat.mul_le_mul_left r (h.size J hj))
  have hz : J.card ≤ 101 * (k + 1) * r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k + 1 by omega)
    exact hs.trans_eq (by ring)
  have := Nat.le_mul_of_pos_right (k + 1) hr
  nlinarith

variable [DecidableEq H]

/-- Return from the cut cover to the original vertex type, removing duplicate regions. -/
@[expose] def lift (Z : Finset H) (m b : ℕ) (L : ℕ → Family ↥Z) : Family H :=
  (build m b L).image (fun J => J.map (Function.Embedding.subtype _))

variable [Fintype W] [Fintype H] [DecidableEq W] {Z : Finset H} [LinearOrder ↥Z]

/-- The selected layers cover all closest separators. Each lifted region is small, and
testing the family for restricted feasibility is equivalent to solving the compression. -/
theorem of_tests (G : Instance W H) (hg : Enumerates G) {k b : ℕ}
    (hm : Fintype.card W ≤ k + 1) (hb : 0 < b) (hbm : b ≤ k + 1)
    (hc : CutCover (portGraph G.outside G.cross G.base) Z)
    (sel : Shadow.Selector ↥Z (W × Bool) (W × Bool) atZero)
    (a t : ↥Z → W × Bool → RatFunc ℚ)
    (tests : ∀ K c D, Canonical (torso (portGraph G.outside G.cross G.base)
      (portEmbedding Z)) K c D → Shadow.Separates atZero a t D) :
    Valid G k b (lift Z (k + 1) b (Shadow.layer sel a t)) := by
  have spec := Shadow.layer_spec sel a t
  have cnt (j : ℕ) : (Shadow.layer sel a t j).card ≤ Dimension.d (k + 1) j := by
    apply (spec j).1.trans
    rw [show Fintype.card (Shadow.Row (W × Bool) (W × Bool) j) =
        Dimension.d (Fintype.card W) j by
      simp [Shadow.Row, Sym.card_sym_eq_choose, Dimension.d, pow_two, mul_comm]]
    exact Nat.pow_le_pow_left (Nat.choose_le_choose j (by omega)) _
  obtain ⟨covers, sizes, count⟩ := build_spec _ _ (Shadow.layer sel a t) hb hbm
    (fun j _ Y hy => ((spec j).2.1 Y hy).le) (fun j _ => cnt j)
  refine ⟨⟨?_, ?_⟩, ?_, card_image_le.trans count⟩
  · intro yes
    rcases hm.eq_or_lt with hm | small
    case inr =>
      have empty : (∅ : Finset ↥Z) ∈ build (k + 1) b (Shadow.layer sel a t) :=
        mem_union_left _ (mem_biUnion.mpr ⟨0, mem_range.mpr hb, by simp [Shadow.layer]⟩)
      have len : G.w.length ≤ k := by
        rw [← List.toFinset_card_of_nodup hg.wnodup, hg.wtotal, card_univ]
        omega
      refine ⟨_, mem_image_of_mem _ empty,
        ⟨fun _ => true, fun _ => false, fun _ => false, G.base⟩, ?_, fun _ _ => rfl⟩
      simp only [Iterative.Good, ProperOff]
      exact ⟨by simpa using len, by simp, fun u v e _ _ => G.bipartite u v e, by simp⟩
    obtain ⟨K, c, D, m, can, hd, t', ho, hx⟩ :=
      hc.exists_coloring G.bipartite ((solves_iff_successful G hg hm).mp yes)
    obtain ⟨J, hJ, sub⟩ := covers D fun j _ => (spec j).2.2 D (tests K c D can)
    refine ⟨J.map (Function.Embedding.subtype _), mem_image.mpr ⟨J, hJ, rfl⟩, ?_⟩
    have budget : Fintype.card W - K.card + (D.map (Function.Embedding.subtype _)).card ≤ k := by
      rw [card_map]
      have := card_le_univ K
      omega
    exact restricted G hg.wnodup hg.hnodup m.success.1 ho hx budget (map_subset_map.mpr sub)
  · rintro ⟨_, _, a, good, _⟩
    exact ⟨a, good⟩
  · intro J hJ
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hJ
    simpa only [card_map] using sizes D hd

/-- Forward and reverse labels on the torso suffice, with no choice of an active port
set or separator in the family construction. -/
theorem from_labels (G : Instance W H) (hg : Enumerates G) {k b : ℕ}
    (hm : Fintype.card W ≤ k + 1) (hb : 0 < b) (hbm : b ≤ k + 1)
    (hc : CutCover (portGraph G.outside G.cross G.base) Z)
    {F : Transfer.ForwardMatrix W ↥Z} {B : Transfer.ReverseMatrix W ↥Z}
    (hF : Transfer.Label (forward (torso (portGraph G.outside G.cross G.base)
      (portEmbedding Z))) F)
    (hB : Transfer.Label (reverse (torso (portGraph G.outside G.cross G.base)
      (portEmbedding Z))) B) :
    Valid G k b (lift Z (k + 1) b (Shadow.layer (Shadow.ordered ↥Z (W × Bool)
      (W × Bool) atZero) (Transfer.copies F) (Transfer.originals B))) :=
  of_tests G hg hm hb hbm hc _ _ _ fun _ _ _ can =>
    Transfer.tests hF hB ((portShape_portGraph ..).torso Z) can

end Cslib.Complexity.OCT.Reduction
