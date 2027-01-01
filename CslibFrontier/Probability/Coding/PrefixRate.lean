/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.SixCycleSource
public import Mathlib.InformationTheory.Coding.PrefixFree
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Algorithms.Lean.Huffman.Entropy
import CslibFrontier.Probability.PMF.RestrictSupport
import CslibFrontier.Probability.PMF.RealExpect

/-!
# Optimal prefix coding rate

Restrict Huffman coding to the positive-mass symbols before applying the expected length
bound. This handles sources with forbidden strings, including Exercise 6.12 of
[GuruswamiRudraSudan2025].
-/

public section

namespace Cslib.Probability.Coding

open Algorithms.Lean.Huffman Cslib.Probability.PMF InformationTheory Filter
open scoped Topology

variable {A : Type} [Fintype A]

/-- Infimum of expected binary code lengths, requiring prefix-free lossless coding on
the support. Impossible inputs contribute zero. -/
noncomputable def optimalPrefixLength (p : PMF A) : ℝ :=
  sInf {r | ∃ E : A → List Bool, Set.InjOn E p.support ∧ IsPrefixFree (E '' p.support) ∧
    r = ∑ x, (p x).toReal * ((E x).length : ℝ)}

/-- The optimal expected length lies within one bit of entropy even for sparse laws. -/
theorem optimalPrefixLength_bounds (p : PMF A) :
    entropy p ≤ optimalPrefixLength p ∧ optimalPrefixLength p < entropy p + 1 := by
  classical
  have hs (a : p.support) : a ∈ (restrictSupport p).support := by
    rw [PMF.mem_support_iff, restrictSupport_apply]
    exact (PMF.mem_support_iff _ _).mp a.property
  obtain ⟨T, c, _, hc, _, hw, _, hlen⟩ := huffman_expected_length_bounds _ hs
  let E := fun x => if h : x ∈ p.support then c ⟨x, h⟩ else []
  have he (x : p.support) : E x.val = c x := by simp only [E, dite_eq_left x.property]
  have hm (x : p.support) : (x, E x.val) ∈ T.codewords :=
    he x ▸ CodeTree.mem_codewords_of_encodeSym (hc x)
  have hi : Set.InjOn E p.support := fun x hx y hy h =>
    congrArg (fun a : p.support × List Bool => a.1.val)
      (List.inj_on_of_nodup_map T.nodup_map_snd_codewords (hm ⟨x, hx⟩) (hm ⟨y, hy⟩) h)
  have hf : IsPrefixFree (E '' p.support) := T.isPrefixFree_codewordSet.anti (by
    rintro _ ⟨x, hx, rfl⟩
    exact CodeTree.mem_codewordSet.mpr ⟨⟨x, hx⟩, hm ⟨x, hx⟩⟩)
  have hsum := tsum_map_toReal_mul (restrictSupport p) (Set.toFinite _) Subtype.val
    (fun x => ((E x).length : ℝ))
  rw [restrictSupport_map_val, tsum_fintype, tsum_fintype] at hsum
  simp only [he] at hsum
  have hent := entropy_map_of_injective (restrictSupport p) Subtype.val_injective
  rw [restrictSupport_map_val] at hent
  rw [hw, ← hent] at hlen
  unfold optimalPrefixLength
  constructor
  · refine le_csInf ⟨_, E, hi, hf, rfl⟩ ?_
    rintro _ ⟨f, h, hp, rfl⟩
    exact entropy_le_expected_length_of_isPrefixFree p f h hp
  · refine lt_of_le_of_lt (csInf_le ⟨entropy p, ?_⟩ ⟨E, hi, hf, rfl⟩) (hsum.trans_lt hlen)
    rintro _ ⟨f, h, hp, rfl⟩
    exact entropy_le_expected_length_of_isPrefixFree p f h hp

/-- Exercise 6.12 for binary prefix-free block codes, for any fixed starting vertex. -/
theorem tendsto_optimalPrefixLength_sixCycle (u : Fin 6) :
    Tendsto (fun n : ℕ => optimalPrefixLength (SixCycle.walk n u) / n) atTop (𝓝 (2 / 3)) := by
  have h := SixCycle.tendsto_entropy_walk u
  have hz := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h (by simpa only [add_zero] using h.add hz)
    (fun n => div_le_div_of_nonneg_right (optimalPrefixLength_bounds _).1 n.cast_nonneg) ?_
  intro n
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (optimalPrefixLength_bounds _).2.le n.cast_nonneg

end Cslib.Probability.Coding
