/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Brouwer.Basic
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equiangle averaging geometry and generalized-circuit simulation

Formalizes the geometric and circuit-simulation analysis of Chen, Deng, and Teng [ChenDengTeng2009]
(Section 8: Definition 8.1, Figure 10, Lemmas 8.2 through 8.10) for the reduction
`BrouwerF1 ≤ Poly3GCircuit` (Lemma 5.6), parameterized by any sample count `H` with
`2 * d ^ 2 + 5 * d < H` and `100 * H ≤ K` (handling all `1 ≤ d` uniformly without `d < 8` padding).

## Main definitions

* `Cslib.Complexity.GCircuit.truncCoord`, `IsPoorlyPositioned`, `IsWellPositioned`,
  `wellPosSet`, `poorlyPosSet`, `samplePt`: truncation `π` and Definition 8.1 of [ChenDengTeng2009].
* `Cslib.Complexity.GCircuit.colorVec`, `colorCount`, `goodColorSum`, `Part1Approx`.
* `Cslib.Complexity.GCircuit.extractBitsGates`: 7-gate `ExtractBits` gadget (Figure 10).
* `Cslib.Complexity.GCircuit.simBoolArg`, `simBoolGate`: De Morgan to generalized-circuit gate
  translator (`G_∧(u, oneNode)` for identical inputs, `zeroNode` fallback).
* `Cslib.Complexity.GCircuit.EquiangleLoopHyp`: bundled hypotheses for Section 8.3 loop closing.

## Main results

* `Cslib.Complexity.GCircuit.part1Approx_of_add_const`: Part 1 offset-addition realization.
* `Cslib.Complexity.GCircuit.equiangleAveraging_panchromatic`: Lemma 8.2 of [ChenDengTeng2009].
* `Cslib.Complexity.GCircuit.extractBitsGates_correct`: `ExtractBits` correctness (Lemma 8.3).
* `Cslib.Complexity.GCircuit.evalCode_boolValEps`, `evalCircuitOutputs_boolValEps`: Lemma 8.4.
* `Cslib.Complexity.GCircuit.card_poorlyPositioned_le`, `card_wellPositioned_ge`: Lemma 8.5.
* `Cslib.Complexity.GCircuit.wellPositioned_coords_mono`, `wellPositioned_coords_step_le_one`,
  `wellPositioned_image_accommodated`: Lemma 8.6.
* `Cslib.Complexity.GCircuit.colorOutput_diff_approx`: color-vector decoding bound (Lemma 8.7).
* `Cslib.Complexity.GCircuit.part4_loop_lower`, `part4_loop_upper`: Lemma 8.8.
* `Cslib.Complexity.GCircuit.goodColorSum_large_of_missing_color`: Lemma 8.9.
* `Cslib.Complexity.GCircuit.equiangle_wellConditioned`, `equiangle_all_colors_present`,
  `equiangle_isPanchromaticSimplexWitness`: Lemma 8.10 and panchromatic witness extraction.

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 8 (Definition 8.1, Figure 10, Lemmas 8.2 through 8.10).
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009] (historical background).
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009CACM] (expository background).
* Reuses in-repo `Brouwer` and `GCircuit` foundations authored by Samuel Schlesinger.
-/

public section

namespace Cslib.Complexity.GCircuit

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity.Brouwer Cslib.Sperner

/-! ### Truncation `π`, well-positioned points, and color vectors (CDT Section 8.1) -/

section GeometryDefs

/-- Discretize a coordinate `a` into `[0, 7]`: `π(a) = max {i ∈ [0, 7] | i < a}`, defaulting to `0`
when `a ≤ 1` (Section 8.1 of [ChenDengTeng2009]). -/
@[expose] def truncCoord {F : Type*} [Semiring F] [LinearOrder F] (a : F) : ℕ :=
  if 7 < a then 7 else if 6 < a then 6 else if 5 < a then 5 else if 4 < a then 4
  else if 3 < a then 3 else if 2 < a then 2 else if 1 < a then 1 else 0

/-- `truncCoord a` always lies strictly below `8`. -/
theorem truncCoord_lt {F : Type*} [Semiring F] [LinearOrder F] (a : F) : truncCoord a < 8 := by
  unfold truncCoord
  split_ifs <;> omega

scoped grind_pattern truncCoord_lt => truncCoord a

/-- `truncCoord` is monotone in its argument. -/
theorem truncCoord_mono {F : Type*} [Semiring F] [LinearOrder F] :
    Monotone (truncCoord (F := F)) := by
  intro a b hab
  unfold truncCoord
  split_ifs <;> first | omega | exact absurd (lt_of_lt_of_le ‹_› hab) ‹_›

/-- For `0 < t < 8`, `t ≤ truncCoord a` iff `(t : F) < a`. -/
theorem le_truncCoord_iff {F : Type*} [Semiring F] [LinearOrder F] [IsStrictOrderedRing F]
    {a : F} {t : ℕ} (ht0 : 0 < t) (ht8 : t < 8) :
    t ≤ truncCoord a ↔ (t : F) < a := by
  have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold truncCoord
     push_cast
     split_ifs <;> constructor <;> intro h <;>
       first | omega | exact absurd h ‹_› | exact flip lt_trans ‹_› (by norm_num))

/-- For `t < 7`, `truncCoord a ≤ t` iff `a ≤ ((t + 1 : ℕ) : F)`. -/
theorem truncCoord_le_iff {F : Type*} [Semiring F] [LinearOrder F] [IsStrictOrderedRing F]
    {a : F} {t : ℕ} (ht : t < 7) :
    truncCoord a ≤ t ↔ a ≤ ((t + 1 : ℕ) : F) := by
  have h := le_truncCoord_iff (a := a) (t := t + 1) (by omega) (by omega)
  exact ⟨fun h' => le_of_not_gt (mt h.mpr (by omega)),
    fun h' => Nat.le_of_lt_succ (lt_of_not_ge (mt h.mp (not_lt.mpr h')))⟩

/-- Whenever `0 < a`, `truncCoord a` is strictly below `a` and either equals `7` or has
`a ≤ truncCoord a + 1`. -/
theorem truncCoord_bounds {F : Type*} [Semiring F] [LinearOrder F] [IsStrictOrderedRing F]
    {a : F} (ha : 0 < a) :
    ((truncCoord a : ℕ) : F) < a ∧ (truncCoord a = 7 ∨ a ≤ ((truncCoord a + 1 : ℕ) : F)) := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : truncCoord a = 0
    · simpa [h0] using ha
    · exact (le_truncCoord_iff (by omega) (truncCoord_lt a)).mp le_rfl
  · by_cases h7 : truncCoord a = 7
    · exact Or.inl h7
    · exact Or.inr ((truncCoord_le_iff
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (truncCoord_lt a)) h7)).mp le_rfl)

/-- A coordinate `a` is *poorly positioned* at node count `K` (Definition 8.1 of
[ChenDengTeng2009]) when `|a - t| ≤ 80 / K ^ 2` for some integer `t ∈ [0, 7]`. -/
@[expose] def IsPoorlyPositioned {F : Type*} [Field F] [LinearOrder F] (K : ℕ) (a : F) : Prop :=
  ∃ t : Fin 8, |a - (t.val : F)| ≤ (80 : F) / (K : F) ^ 2

instance instDecidableIsPoorlyPositioned {F : Type*} [Field F] [LinearOrder F]
    (K : ℕ) (a : F) : Decidable (IsPoorlyPositioned K a) :=
  inferInstanceAs (Decidable (∃ t : Fin 8, |a - (t.val : F)| ≤ (80 : F) / (K : F) ^ 2))

/-- A point `p : Fin d → F` is *well-positioned* (Definition 8.1 of [ChenDengTeng2009]) when none
of its coordinates is poorly positioned. -/
@[expose] def IsWellPositioned {F : Type*} [Field F] [LinearOrder F] (K : ℕ) {d : ℕ}
    (p : Fin d → F) : Prop :=
  ∀ i : Fin d, ¬ IsPoorlyPositioned K (p i)

instance instDecidableIsWellPositioned {F : Type*} [Field F] [LinearOrder F]
    (K : ℕ) {d : ℕ} (p : Fin d → F) : Decidable (IsWellPositioned K p) :=
  inferInstanceAs (Decidable (∀ i : Fin d, ¬ IsPoorlyPositioned K (p i)))

/-- Set `I_G` of well-positioned sample indices along `v`. -/
@[expose] def wellPosSet {F : Type*} [Field F] [LinearOrder F] {d : ℕ}
    (H K : ℕ) (v : Fin d → ℕ → ℕ) (x : ℕ → F) : Finset (Fin H) :=
  Finset.univ.filter fun k => IsWellPositioned K (fun j => 8 * (K : F) * x (v j k.val))

/-- Set `I_B` of poorly positioned sample indices along `v`. -/
@[expose] def poorlyPosSet {F : Type*} [Field F] [LinearOrder F] {d : ℕ}
    (H K : ℕ) (v : Fin d → ℕ → ℕ) (x : ℕ → F) : Finset (Fin H) :=
  Finset.univ.filter fun k => ¬ IsWellPositioned K (fun j => 8 * (K : F) * x (v j k.val))

/-- Discretized grid point `q_k = π(8 * K * x[v · k])` in `[0, 7]^d`. -/
@[expose] def samplePt {F : Type*} [Semiring F] [LinearOrder F] {H d : ℕ}
    (K : ℕ) (v : Fin d → ℕ → ℕ) (x : ℕ → F) (k : Fin H) (j : Fin d) : ℕ :=
  truncCoord (8 * (K : F) * x (v j k.val))

/-- A nonnegative well-positioned coordinate stays strictly more than `80 / K ^ 2` above
`truncCoord a`, and when `truncCoord a < 7` stays strictly more than `80 / K ^ 2` below
`truncCoord a + 1`. -/
theorem not_isPoorlyPositioned_bounds {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {K : ℕ} {a : F} (ha : 0 ≤ a) (hgood : ¬ IsPoorlyPositioned K a) :
    ((truncCoord a : ℕ) : F) + (80 : F) / (K : F) ^ 2 < a ∧
      (truncCoord a < 7 → a < ((truncCoord a + 1 : ℕ) : F) - (80 : F) / (K : F) ^ 2) := by
  have h0 : (80 : F) / (K : F) ^ 2 < a := by
    simpa [abs_of_nonneg ha] using (fun h => hgood ⟨0, h⟩ : ¬ |a - ((0 : Fin 8).val : F)| ≤ _)
  obtain ⟨hlo, hhi⟩ := truncCoord_bounds (lt_of_le_of_lt (by positivity) h0)
  have hgt : ((truncCoord a : ℕ) : F) + (80 : F) / (K : F) ^ 2 < a := by
    have hne : ¬ |a - ((truncCoord a : ℕ) : F)| ≤ (80 : F) / (K : F) ^ 2 :=
      fun h => hgood ⟨⟨truncCoord a, truncCoord_lt a⟩, h⟩
    rw [abs_of_pos (sub_pos.mpr hlo), not_le] at hne
    linarith
  refine ⟨hgt, fun hlt7 => ?_⟩
  have hne : ¬ |a - ((truncCoord a + 1 : ℕ) : F)| ≤ (80 : F) / (K : F) ^ 2 :=
    fun h => hgood ⟨⟨truncCoord a + 1, by omega⟩, h⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hhi.resolve_left (by omega))), not_le] at hne
  linarith

/-- Color vector `z_c` in `F ^ d` encoding color `c : Fin (d + 1)` at scale `1 / K ^ 2`
(Section 8.1 of [ChenDengTeng2009]): color `0` maps to `-∑ e_i / K ^ 2`, and color `i.succ` maps
to `e_i / K ^ 2`. -/
@[expose] def colorVec {F : Type*} [Field F] {d : ℕ} (K : ℕ) (c : Fin (d + 1)) (i : Fin d) : F :=
  if c = 0 then -(1 : F) / (K : F) ^ 2
  else if c = i.succ then (1 : F) / (K : F) ^ 2
  else 0

@[simp, scoped grind =]
theorem colorVec_zero {F : Type*} [Field F] {d : ℕ} (K : ℕ) (i : Fin d) :
    colorVec (F := F) K 0 i = -(1 : F) / (K : F) ^ 2 := by simp [colorVec]

@[simp, scoped grind =]
theorem colorVec_succ {F : Type*} [Field F] {d : ℕ} (K : ℕ) (j i : Fin d) :
    colorVec (F := F) K j.succ i = if j = i then (1 : F) / (K : F) ^ 2 else 0 := by
  simp [colorVec, Fin.succ_ne_zero]

/-- Number of well-positioned sample indices in `IG` carrying color `c`. -/
@[expose] def colorCount {H d : ℕ} (IG : Finset (Fin H)) (col : Fin H → Fin (d + 1))
    (c : Fin (d + 1)) : ℕ :=
  (IG.filter fun k => col k = c).card

/-- Sum of `colorVec` over all well-positioned samples in `IG`, coordinate `i`. -/
@[expose] def goodColorSum {F : Type*} [Field F] {H d : ℕ} (K : ℕ) (IG : Finset (Fin H))
    (col : Fin H → Fin (d + 1)) (i : Fin d) : F :=
  ∑ k ∈ IG, colorVec K (col k) i

/-- The color counts across all `d + 1` colors partition `IG`. -/
theorem sum_colorCount {H d : ℕ} (IG : Finset (Fin H)) (col : Fin H → Fin (d + 1)) :
    ∑ c : Fin (d + 1), colorCount IG col c = IG.card := by
  simpa only [colorCount, Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _] using
    Finset.sum_card_fiberwise_eq_card_filter IG Finset.univ col

/-- Closed form of `goodColorSum` in terms of `colorCount`. -/
theorem goodColorSum_eq {F : Type*} [Field F] {H d : ℕ} (K : ℕ) (IG : Finset (Fin H))
    (col : Fin H → Fin (d + 1)) (i : Fin d) :
    goodColorSum (F := F) K IG col i =
      ((colorCount IG col i.succ : F) - (colorCount IG col 0 : F)) / (K : F) ^ 2 := by
  unfold goodColorSum colorCount
  have hterm (k : Fin H) :
      colorVec (F := F) K (col k) i =
        (if col k = i.succ then (1 : F) / (K : F) ^ 2 else 0) -
          (if col k = 0 then (1 : F) / (K : F) ^ 2 else 0) := by
    unfold colorVec
    by_cases h0 : col k = 0
    · simp [h0, (Fin.succ_ne_zero i).symm, neg_div]
    · by_cases hi : col k = i.succ <;> simp [h0, hi]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    mul_zero, add_zero, mul_one_div, sub_div]

end GeometryDefs

/-! ### Equiangle averaging and missing-color dominance (CDT Lemmas 8.2 & 8.9) -/

section Dominance

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- If color `0` is absent from `IG`, some coordinate `l` has `colorCount l.succ > d + 2`. -/
theorem exists_colorCount_succ_gt_of_zero {H d : ℕ} {IG : Finset (Fin H)}
    {col : Fin H → Fin (d + 1)} (hH : d ^ 2 + 3 * d < H)
    (hIG : H - d ≤ IG.card) (h0 : colorCount IG col 0 = 0) :
    ∃ l : Fin d, d + 2 < colorCount IG col l.succ := by
  have hsum : ∑ i : Fin d, colorCount IG col i.succ = IG.card := by
    simpa only [Fin.sum_univ_succ, h0, zero_add] using sum_colorCount IG col
  by_contra hall
  push Not at hall
  have hle : ∑ i : Fin d, colorCount IG col i.succ ≤ d * (d + 2) :=
    (Finset.sum_le_sum fun i _ => hall i).trans (by simp)
  nlinarith [show H ≤ IG.card + d by omega]

/-- If color `k.succ` is absent from `IG`, either `colorCount 0 > d + 2` or some `l ≠ k` satisfies
`colorCount l.succ > colorCount 0 + (d + 2)`. -/
theorem colorCount_gap_of_succ_zero {H d : ℕ} {IG : Finset (Fin H)}
    {col : Fin H → Fin (d + 1)} (hH : 2 * d ^ 2 + 5 * d < H)
    (hIG : H - d ≤ IG.card) {k : Fin d} (hk : colorCount IG col k.succ = 0) :
    d + 2 < colorCount IG col 0 ∨
      ∃ l : Fin d, l ≠ k ∧ colorCount IG col 0 + (d + 2) < colorCount IG col l.succ := by
  by_cases hred : d + 2 < colorCount IG col 0
  · exact Or.inl hred
  · right
    have hd : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos k)
    have hsum : colorCount IG col 0 +
        ∑ i ∈ Finset.univ.erase k, colorCount IG col i.succ = IG.card := by
      simpa only [Fin.sum_univ_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk,
        zero_add] using sum_colorCount IG col
    have hIG' : H ≤ IG.card + d := by omega
    by_contra hall
    push Not at hall
    have hle : ∑ i ∈ Finset.univ.erase k, colorCount IG col i.succ ≤
        (d - 1) * (colorCount IG col 0 + (d + 2)) :=
      (Finset.sum_le_sum fun i hi => hall i (Finset.ne_of_mem_erase hi)).trans
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ k)])
    have h1 : (d - 1) * (colorCount IG col 0 + (d + 2)) + colorCount IG col 0 ≤
        d * (2 * d + 4) := by
      zify [hd]
      nlinarith [Nat.le_of_not_lt hred]
    nlinarith

/-- **Missing-color dominance** (Lemma 8.9 of [ChenDengTeng2009]): whenever some color is absent
from `IG` (with `2 * d ^ 2 + 5 * d < H` and `|IG| ≥ H - d`), some coordinate of `goodColorSum`
has magnitude strictly larger than `(d + 2) / K ^ 2`. -/
theorem goodColorSum_large_of_missing_color {H d K : ℕ} {IG : Finset (Fin H)}
    {col : Fin H → Fin (d + 1)} (hK : 1 ≤ K) (hH : 2 * d ^ 2 + 5 * d < H)
    (hIG : H - d ≤ IG.card) {c₀ : Fin (d + 1)} (hc₀ : colorCount IG col c₀ = 0) :
    ∃ l : Fin d, ((d + 2 : ℕ) : F) / (K : F) ^ 2 < |goodColorSum K IG col l| := by
  have hKpos : (0 : F) < (K : F) ^ 2 := by positivity
  refine Fin.cases (fun h0 => ?_) (fun k hk => ?_) c₀ hc₀
  · obtain ⟨l, hl⟩ := exists_colorCount_succ_gt_of_zero (by nlinarith) hIG h0
    refine ⟨l, ?_⟩
    rw [goodColorSum_eq, h0, Nat.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    exact div_lt_div_of_pos_right (by exact_mod_cast hl) hKpos
  · rcases colorCount_gap_of_succ_zero hH hIG hk with hred | ⟨l, -, hl⟩
    · refine ⟨k, ?_⟩
      rw [goodColorSum_eq, hk, Nat.cast_zero, zero_sub, neg_div, abs_neg,
        abs_of_nonneg (by positivity)]
      exact div_lt_div_of_pos_right (by exact_mod_cast hred) hKpos
    · have hsub : ((d + 2 : ℕ) : F) <
          (colorCount IG col l.succ : F) - (colorCount IG col 0 : F) := by
        linarith [show (colorCount IG col 0 : F) + ((d + 2 : ℕ) : F) <
          (colorCount IG col l.succ : F) by exact_mod_cast hl]
      refine ⟨l, ?_⟩
      rw [goodColorSum_eq, abs_of_pos (div_pos (lt_of_le_of_lt (by positivity) hsub) hKpos)]
      exact div_lt_div_of_pos_right hsub hKpos

/-- When every coordinate `l : Fin d` of `q : Fin H → Fin d → ℕ` satisfies
`q t₁ l ≤ q t₂ l ≤ q t₁ l + 1` for all `t₁ < t₂` in `IG`, the image `IG.image q` is accommodated in
`[0, 7]^d` and has cardinality at most `d + 1` (Lemma 8.6 of [ChenDengTeng2009]). -/
theorem accommodated_and_card_le_of_step_le_one {H d : ℕ} {IG : Finset (Fin H)}
    {q : Fin H → Fin d → ℕ}
    (hlt : ∀ k ∈ IG, ∀ i : Fin d, q k i < 8)
    (hstep : ∀ t₁ ∈ IG, ∀ t₂ ∈ IG, t₁ < t₂ →
      ∀ i : Fin d, q t₁ i ≤ q t₂ i ∧ q t₂ i ≤ q t₁ i + 1) :
    Accommodated (fun _ => 8) (IG.image q) ∧ (IG.image q).card ≤ d + 1 := by
  rcases IG.eq_empty_or_nonempty with rfl | hIG
  · exact ⟨(accommodated_iff _ _).mpr ⟨by simp, fun _ => 0, fun _ => Nat.zero_lt_succ 7, by simp⟩,
      by simp⟩
  have hpair (t₁ : Fin H) (h₁ : t₁ ∈ IG) (t₂ : Fin H) (h₂ : t₂ ∈ IG) (i : Fin d) :
      q t₁ i ≤ q t₂ i + 1 := by
    rcases lt_trichotomy t₁ t₂ with h | rfl | h
    · exact (hstep t₁ h₁ t₂ h₂ h i).1.trans (Nat.le_succ _)
    · exact Nat.le_succ _
    · exact (hstep t₂ h₂ t₁ h₁ h i).2
  refine ⟨(accommodated_iff_pairwise_le_add_one (hIG.image q)).mpr ⟨fun p hp i => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      exact hlt k hk i, fun p₁ h₁ p₂ h₂ i => by
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp h₂
      exact hpair t₁ ht₁ t₂ ht₂ i⟩, ?_⟩
  let qmin : Fin d → ℕ := fun i => q (IG.min' hIG) i
  let sumDiff (p : Fin d → ℕ) : ℕ := ∑ i : Fin d, (p i - qmin i)
  have hge (t : Fin H) (ht : t ∈ IG) (i : Fin d) : qmin i ≤ q t i :=
    (Finset.min'_le IG t ht).eq_or_lt.elim (fun h => (congrArg (fun k => q k i) h).le)
      fun h => (hstep _ (Finset.min'_mem IG hIG) t ht h i).1
  have hinj : Set.InjOn sumDiff (IG.image q) := fun p₁ h₁ p₂ h₂ heq => by
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    have hcmp {a b : Fin H} (ha : a ∈ IG) (hb : b ∈ IG) (hab : a < b)
        (hs : sumDiff (q a) = sumDiff (q b)) : q a = q b := funext fun i => by
      have := (Finset.sum_eq_sum_iff_of_le fun j _ =>
        Nat.sub_le_sub_right (hstep a ha b hb hab j).1 (qmin j)).mp hs i (Finset.mem_univ i)
      have := hge a ha i
      have := hge b hb i
      omega
    rcases lt_trichotomy t₁ t₂ with h | rfl | h
    · exact hcmp ht₁ ht₂ h heq
    · rfl
    · exact (hcmp ht₂ ht₁ h heq.symm).symm
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card fun m hm => Finset.mem_range.mpr ?_).trans_eq (Finset.card_range _)
  obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
  have hsum : sumDiff (q t) ≤ d :=
    (Finset.sum_le_sum (g := fun _ => 1) fun i _ => by
      have := hpair t ht (IG.min' hIG) (Finset.min'_mem IG hIG) i
      dsimp only [qmin]
      omega).trans (by simp)
  omega

end Dominance

/-! ### Part 1 equiangle segment bounds (CDT Lemmas 8.5 & 8.6) -/

section Part1Geometry

/-- Part 1 approximate sampling-segment invariant: every sample coordinate `v i k` (`k < H`) equals
`min(x (v i 0) + k / (8 * K ^ 2), 1 / K)` up to `2 / K ^ 3`. -/
@[expose] def Part1Approx {F : Type*} [Field F] [LinearOrder F] {d : ℕ} (H K : ℕ)
    (v : Fin d → ℕ → ℕ) (x : ℕ → F) : Prop :=
  ∀ i : Fin d, ∀ k < H,
    |x (v i k) - min (x (v i 0) + (k : F) / (8 * (K : F) ^ 2)) ((1 : F) / (K : F))| ≤
      2 * ((1 : F) / (K : F) ^ 3)

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Part 1 gate realization: if `x (v i 0) ≤ 1 / K + ε` and each `k > 0` satisfies the offset
constant gate `k / (8 * K ^ 2)` and addition gate `v i 0 + off k`, then `Part1Approx H K v x`. -/
theorem part1Approx_of_add_const {H d K : ℕ} {v : Fin d → ℕ → ℕ} {off : ℕ → ℕ} {x : ℕ → F}
    (h0 : ∀ i : Fin d, x (v i 0) ≤ (1 : F) / (K : F) + (1 : F) / (K : F) ^ 3)
    (hoff : ∀ k, 0 < k → k < H → SatGate K ((1 : F) / (K : F) ^ 3)
      ⟨.const, 0, 0, off k, (k : ℚ) / (8 * (K : ℚ) * (K : ℚ))⟩ x)
    (hadd : ∀ i : Fin d, ∀ k, 0 < k → k < H → SatGate K ((1 : F) / (K : F) ^ 3)
      ⟨.add, v i 0, off k, v i k, 0⟩ x) :
    Part1Approx H K v x := by
  intro i k hk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_div, add_zero]
    by_cases hle : x (v i 0) ≤ (1 : F) / (K : F)
    · rw [min_eq_left hle, sub_self, abs_zero]
      positivity
    · rw [min_eq_right (le_of_not_ge hle), abs_of_pos (sub_pos.mpr (lt_of_not_ge hle))]
      linarith [h0 i, show (0 : F) ≤ (1 : F) / (K : F) ^ 3 by positivity]
  · have hok := hoff k (Nat.pos_of_ne_zero hk0) hk
    have hv := hadd i k (Nat.pos_of_ne_zero hk0) hk
    simp only [satGate_iff, satGateWith_iff, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_ofNat] at hok hv
    set q : F := (k : F) / (8 * (K : F) ^ 2)
    rw [show (k : F) / (8 * (K : F) * (K : F)) = q by ring] at hok
    have hmin := abs_min_sub_min_le_max (x (v i 0) + x (off k)) ((1 : F) / (K : F))
      (x (v i 0) + q) ((1 : F) / (K : F))
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), add_sub_add_left_eq_sub] at hmin
    have h1 : |x (off k) - q| ≤ (1 : F) / (K : F) ^ 3 :=
      abs_sub_le_iff.mpr ⟨by linarith [hok.2], by linarith [hok.1]⟩
    have h2 : |x (v i k) - min (x (v i 0) + x (off k)) ((1 : F) / (K : F))| ≤
        (1 : F) / (K : F) ^ 3 := abs_sub_le_iff.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩
    linarith [abs_sub_le (x (v i k)) (min (x (v i 0) + x (off k)) ((1 : F) / (K : F)))
      (min (x (v i 0) + q) ((1 : F) / (K : F)))]

private lemma part1_unclamped_of_lt {H d K : ℕ} {v : Fin d → ℕ → ℕ} {x : ℕ → F}
    (hp1 : Part1Approx H K v x) {i : Fin d} {t : ℕ} (ht : t < H)
    (hlt : x (v i t) < (1 : F) / (K : F) - 2 * ((1 : F) / (K : F) ^ 3)) :
    x (v i 0) + (t : F) / (8 * (K : F) ^ 2) < (1 : F) / (K : F) ∧
      |x (v i t) - (x (v i 0) + (t : F) / (8 * (K : F) ^ 2))| ≤ 2 * ((1 : F) / (K : F) ^ 3) := by
  have hbound := hp1 i t ht
  have hltMin : x (v i 0) + (t : F) / (8 * (K : F) ^ 2) < (1 : F) / (K : F) := by
    by_contra hge
    push Not at hge
    rw [min_eq_right hge, abs_sub_le_iff] at hbound
    linarith
  rw [min_eq_left hltMin.le] at hbound
  exact ⟨hltMin, hbound⟩

private lemma poorlyPositioned_unclamped {H d K : ℕ} {v : Fin d → ℕ → ℕ} {x : ℕ → F}
    (hp1 : Part1Approx H K v x) (hK : 200 ≤ K) {i : Fin d} {t : ℕ} (ht : t < H)
    (h : IsPoorlyPositioned K (8 * (K : F) * x (v i t))) :
    ∃ k : Fin 8,
      |x (v i t) - (k.val : F) / (8 * (K : F))| ≤ 10 * ((1 : F) / (K : F) ^ 3) ∧
      |x (v i t) - (x (v i 0) + (t : F) / (8 * (K : F) ^ 2))| ≤ 2 * ((1 : F) / (K : F) ^ 3) := by
  obtain ⟨k, hk⟩ := h
  have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK200 : (200 : F) ≤ (K : F) := by exact_mod_cast hK
  have h8K : (0 : F) < 8 * (K : F) := by exact_mod_cast (by omega : 0 < 8 * K)
  have hsc : |x (v i t) - (k.val : F) / (8 * (K : F))| ≤ 10 * ((1 : F) / (K : F) ^ 3) := by
    refine (mul_le_mul_iff_right₀ h8K).mp ?_
    have hmul : 8 * (K : F) * |x (v i t) - (k.val : F) / (8 * (K : F))| =
        |8 * (K : F) * x (v i t) - (k.val : F)| := by
      rw [show 8 * (K : F) * x (v i t) - (k.val : F) =
          8 * (K : F) * (x (v i t) - (k.val : F) / (8 * (K : F))) by
        rw [mul_sub, mul_div_cancel₀ _ h8K.ne'], abs_mul, abs_of_pos h8K]
    rw [hmul, show 8 * (K : F) * (10 * ((1 : F) / (K : F) ^ 3)) = (80 : F) / (K : F) ^ 2 by
      field_simp [hKne]
      ring]
    exact hk
  have hk7 : (k.val : F) / (8 * (K : F)) ≤ (7 : F) / (8 * (K : F)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show k.val ≤ 7 by omega)) h8K.le
  have hgap : (7 : F) / (8 * (K : F)) + 12 * ((1 : F) / (K : F) ^ 3) < (1 : F) / (K : F) := by
    rw [← sub_pos]
    field_simp [hKne]
    nlinarith
  exact ⟨k, hsc, (part1_unclamped_of_lt hp1 ht (by linarith [(abs_sub_le_iff.mp hsc).1])).2⟩

/-- In each coordinate `i`, at most one sample `t : Fin H` can be poorly positioned. -/
theorem poorlyPositioned_unique_coord {H d K : ℕ} {v : Fin d → ℕ → ℕ} {x : ℕ → F}
    (hp1 : Part1Approx H K v x) (hKH : 100 * H ≤ K)
    {i : Fin d} {t₁ t₂ : Fin H}
    (h1 : IsPoorlyPositioned K (8 * (K : F) * x (v i t₁.val)))
    (h2 : IsPoorlyPositioned K (8 * (K : F) * x (v i t₂.val))) : t₁ = t₂ := by
  by_cases hH2 : H < 2
  · exact Fin.ext (by omega)
  have hK : 200 ≤ K := by omega
  have hnot_lt {a b : Fin H} (hab : a < b)
      (ha : IsPoorlyPositioned K (8 * (K : F) * x (v i a.val)))
      (hb : IsPoorlyPositioned K (8 * (K : F) * x (v i b.val))) : False := by
    obtain ⟨ka, ha_near, hua⟩ := poorlyPositioned_unclamped hp1 hK a.isLt ha
    obtain ⟨kb, hb_near, hub⟩ := poorlyPositioned_unclamped hp1 hK b.isLt hb
    have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK200 : (200 : F) ≤ (K : F) := by exact_mod_cast hK
    have hKH' : (100 : F) * (H : F) ≤ (K : F) := by exact_mod_cast hKH
    have hsub := sub_div (b.val : F) (a.val : F) (8 * (K : F) ^ 2)
    by_cases hkab : kb.val ≤ ka.val
    · have hle := div_le_div_of_nonneg_right (c := 8 * (K : F))
        (by exact_mod_cast hkab : (kb.val : F) ≤ (ka.val : F)) (by positivity)
      have hba1 := div_le_div_of_nonneg_right (c := 8 * (K : F) ^ 2)
        (by linarith [show (a.val : F) + 1 ≤ (b.val : F) by exact_mod_cast hab] :
          (1 : F) ≤ (b.val : F) - (a.val : F)) (by positivity)
      have hgap : 24 * ((1 : F) / (K : F) ^ 3) < (1 : F) / (8 * (K : F) ^ 2) := by
        rw [← sub_pos]
        field_simp [hKne]
        nlinarith
      linarith [(abs_sub_le_iff.mp hua).1, (abs_sub_le_iff.mp hub).2,
        (abs_sub_le_iff.mp ha_near).2, (abs_sub_le_iff.mp hb_near).1]
    · have hge := (sub_div (kb.val : F) (ka.val : F) (8 * (K : F))).symm ▸
        div_le_div_of_nonneg_right (c := 8 * (K : F))
          (by linarith [show (ka.val : F) + 1 ≤ (kb.val : F) by exact_mod_cast (by omega :
            ka.val + 1 ≤ kb.val)] : (1 : F) ≤ (kb.val : F) - (ka.val : F)) (by positivity)
      have hbaH := div_le_div_of_nonneg_right (c := 8 * (K : F) ^ 2)
        (by linarith [show (b.val : F) ≤ (H : F) by exact_mod_cast b.isLt.le,
          Nat.cast_nonneg (α := F) a.val] : (b.val : F) - (a.val : F) ≤ (H : F)) (by positivity)
      have hgap : (H : F) / (8 * (K : F) ^ 2) + 24 * ((1 : F) / (K : F) ^ 3) <
          (1 : F) / (8 * (K : F)) := by
        rw [← sub_pos]
        field_simp [hKne]
        nlinarith
      linarith [(abs_sub_le_iff.mp hua).2, (abs_sub_le_iff.mp hub).1,
        (abs_sub_le_iff.mp ha_near).1, (abs_sub_le_iff.mp hb_near).2]
  exact lt_trichotomy t₁ t₂ |>.elim (fun h => (hnot_lt h h1 h2).elim)
    (fun h => h.elim id fun h => (hnot_lt h h2 h1).elim)

/-- **At most `d` poorly positioned samples** (Lemma 8.5 of [ChenDengTeng2009]). -/
theorem card_poorlyPositioned_le {H d K : ℕ} {v : Fin d → ℕ → ℕ} {x : ℕ → F}
    (hp1 : Part1Approx H K v x) (hKH : 100 * H ≤ K) :
    (poorlyPosSet H K v x).card ≤ d := by
  let badI (i : Fin d) := Finset.univ.filter fun k : Fin H =>
    IsPoorlyPositioned K (8 * (K : F) * x (v i k.val))
  have hsub : poorlyPosSet H K v x ⊆ Finset.univ.biUnion badI := fun k hk => by
    have hnot := (Finset.mem_filter.mp hk).2
    unfold IsWellPositioned at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi⟩⟩
  calc (poorlyPosSet H K v x).card
      ≤ (Finset.univ.biUnion badI).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin d, (badI i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin d, 1 := Finset.sum_le_sum fun i _ => Finset.card_le_one.mpr fun a ha b hb =>
        poorlyPositioned_unique_coord hp1 hKH (Finset.mem_filter.mp ha).2
          (Finset.mem_filter.mp hb).2
    _ = d := by simp

/-- **At least `H - d` well-positioned samples** (Lemma 8.5 of [ChenDengTeng2009]). -/
theorem card_wellPositioned_ge {H d K : ℕ} {v : Fin d → ℕ → ℕ} {x : ℕ → F}
    (hp1 : Part1Approx H K v x) (hKH : 100 * H ≤ K) :
    H - d ≤ (wellPosSet H K v x).card := by
  have hbad := card_poorlyPositioned_le hp1 hKH
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin H)))
    (p := fun k : Fin H => IsWellPositioned K (fun i : Fin d => 8 * (K : F) * x (v i k.val)))
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  simp only [poorlyPosSet, wellPosSet] at hbad ⊢
  omega

/-- Discretized coordinate `i` is non-decreasing along `t₁ < t₂` when sample `t₂` is not poorly
positioned in coordinate `i` (first inequality of Equation (12) in Lemma 8.6 of
[ChenDengTeng2009]). -/
theorem wellPositioned_coords_mono {H d K : ℕ} {v : Fin d → ℕ → ℕ} {x : ℕ → F}
    (hp1 : Part1Approx H K v x) (hK : 1 ≤ K)
    {t₁ t₂ : Fin H} (hlt : t₁ < t₂) (i : Fin d)
    (hg₂ : ¬ IsPoorlyPositioned K (8 * (K : F) * x (v i t₂.val))) :
    samplePt K v x t₁ i ≤ samplePt K v x t₂ i := by
  unfold samplePt
  have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h8K : (0 : F) < 8 * (K : F) := by exact_mod_cast (by omega : 0 < 8 * K)
  by_contra hgt
  push Not at hgt
  set q2 := truncCoord (8 * (K : F) * x (v i t₂.val))
  have hq2lt7 : q2 < 7 := Nat.lt_of_lt_of_le hgt (Nat.le_of_lt_succ (truncCoord_lt _))
  have hle2 : 8 * (K : F) * x (v i t₂.val) ≤ ((q2 + 1 : ℕ) : F) :=
    (truncCoord_le_iff hq2lt7).mp le_rfl
  have hne : ¬ |8 * (K : F) * x (v i t₂.val) - ((q2 + 1 : ℕ) : F)| ≤ (80 : F) / (K : F) ^ 2 :=
    fun h => hg₂ ⟨⟨q2 + 1, by omega⟩, h⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle2), not_le] at hne
  have hmin : min (x (v i 0) + (t₁.val : F) / (8 * (K : F) ^ 2)) ((1 : F) / (K : F)) ≤
      min (x (v i 0) + (t₂.val : F) / (8 * (K : F) ^ 2)) ((1 : F) / (K : F)) :=
    min_le_min_right _ (by
      linarith [div_le_div_of_nonneg_right (c := 8 * (K : F) ^ 2)
        (by exact_mod_cast Fin.le_def.mp hlt.le : (t₁.val : F) ≤ (t₂.val : F)) (by positivity)])
  have hx1_le : x (v i t₁.val) ≤ x (v i t₂.val) + 4 * ((1 : F) / (K : F) ^ 3) := by
    linarith [(abs_sub_le_iff.mp (hp1 i t₁.val t₁.isLt)).1,
      (abs_sub_le_iff.mp (hp1 i t₂.val t₂.isLt)).2]
  have h32 : 8 * (K : F) * (4 * ((1 : F) / (K : F) ^ 3)) = (32 : F) / (K : F) ^ 2 := by
    field_simp [hKne]
    ring
  have hm := mul_le_mul_of_nonneg_left hx1_le h8K.le
  rw [mul_add, h32] at hm
  have h8x1 : 8 * (K : F) * x (v i t₁.val) < ((q2 + 1 : ℕ) : F) := by
    have hlt80 : (32 : F) / (K : F) ^ 2 < (80 : F) / (K : F) ^ 2 :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  exact absurd ((le_truncCoord_iff (a := 8 * (K : F) * x (v i t₁.val))
    (t := q2 + 1) (by omega) (by omega)).mp hgt) (not_lt.mpr h8x1.le)

/-- Discretized coordinates differ by at most `1` between any two samples `t₁, t₂ : Fin H`
(strengthening the second inequality of Equation (12) in Lemma 8.6 of [ChenDengTeng2009]). -/
theorem wellPositioned_coords_step_le_one {H d K : ℕ} {v : Fin d → ℕ → ℕ} {x : ℕ → F}
    (hp1 : Part1Approx H K v x) (hKH : 100 * H ≤ K)
    {t₁ t₂ : Fin H} (i : Fin d) :
    samplePt K v x t₂ i ≤ samplePt K v x t₁ i + 1 := by
  unfold samplePt
  have hH1 : 1 ≤ H := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) t₁.isLt)
  have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h8K : (0 : F) < 8 * (K : F) := by exact_mod_cast (by omega : 0 < 8 * K)
  by_contra hgt
  push Not at hgt
  have hq1lt7 : truncCoord (8 * (K : F) * x (v i t₁.val)) < 7 :=
    Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hgt) (Nat.le_of_lt_succ (truncCoord_lt _))
  have hp1_le := (truncCoord_le_iff hq1lt7).mp le_rfl
  have hp2_gt := (le_truncCoord_iff (by omega)
    (Nat.lt_of_le_of_lt hgt (truncCoord_lt _))).mp hgt
  have hxgap : (1 : F) / (8 * (K : F)) < x (v i t₂.val) - x (v i t₁.val) := by
    rw [div_lt_iff₀ h8K]
    rw [Nat.cast_succ] at hp2_gt
    linarith
  have hmin_diff :
      min (x (v i 0) + (t₂.val : F) / (8 * (K : F) ^ 2)) ((1 : F) / (K : F)) -
        min (x (v i 0) + (t₁.val : F) / (8 * (K : F) ^ 2)) ((1 : F) / (K : F)) ≤
          (H : F) / (8 * (K : F) ^ 2) := by
    have hsub := abs_min_sub_min_le_max
      (x (v i 0) + (t₂.val : F) / (8 * (K : F) ^ 2)) ((1 : F) / (K : F))
      (x (v i 0) + (t₁.val : F) / (8 * (K : F) ^ 2)) ((1 : F) / (K : F))
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), add_sub_add_left_eq_sub, ← sub_div,
      abs_div, abs_of_pos (show (0 : F) < 8 * (K : F) ^ 2 by positivity)] at hsub
    have htdiff : |(t₂.val : F) - (t₁.val : F)| ≤ (H : F) := abs_le.mpr
      ⟨by linarith [show (t₁.val : F) ≤ (H : F) by exact_mod_cast t₁.isLt.le,
          Nat.cast_nonneg (α := F) t₂.val],
       by linarith [show (t₂.val : F) ≤ (H : F) by exact_mod_cast t₂.isLt.le,
          Nat.cast_nonneg (α := F) t₁.val]⟩
    exact (le_abs_self _).trans (hsub.trans (div_le_div_of_nonneg_right htdiff (by positivity)))
  have hcontra : (H : F) / (8 * (K : F) ^ 2) + 4 * ((1 : F) / (K : F) ^ 3) <
      (1 : F) / (8 * (K : F)) := by
    rw [← sub_pos]
    field_simp [hKne]
    nlinarith [show (1 : F) ≤ (H : F) by exact_mod_cast hH1,
      show (100 : F) * (H : F) ≤ (K : F) by exact_mod_cast hKH]
  linarith [(abs_sub_le_iff.mp (hp1 i t₁.val t₁.isLt)).2,
    (abs_sub_le_iff.mp (hp1 i t₂.val t₂.isLt)).1]

/-- **Accommodated sample image** (Lemma 8.6 of [ChenDengTeng2009]): the discretized image of the
well-positioned samples is accommodated in `[0, 7]^d` and has cardinality at most `d + 1`. -/
theorem wellPositioned_image_accommodated {H d K : ℕ} {v : Fin d → ℕ → ℕ} {x : ℕ → F}
    (hp1 : Part1Approx H K v x) (hKH : 100 * H ≤ K) :
    Accommodated (fun _ => 8) ((wellPosSet H K v x).image (samplePt K v x)) ∧
      ((wellPosSet H K v x).image (samplePt K v x)).card ≤ d + 1 :=
  accommodated_and_card_le_of_step_le_one
    (fun _ _ _ => truncCoord_lt _) fun _ _ t₂ ht₂ hlt i => by
      have hK1 : 1 ≤ K := by
        have := t₂.isLt
        omega
      exact ⟨wellPositioned_coords_mono hp1 hK1 hlt i ((Finset.mem_filter.mp ht₂).2 i),
        wellPositioned_coords_step_le_one hp1 hKH i⟩

/-- **Abstract equiangle averaging** (Lemma 8.2 of [ChenDengTeng2009]): if an equiangle segment
`v` satisfies `Part1Approx` and the sum of color vectors over `I_G` plus bounded error vectors `r`
over `I_B` has `ℓ_∞` norm at most `2 / K ^ 2`, then the discretized image `Q` is a panchromatic
simplex. -/
theorem equiangleAveraging_panchromatic {H d K : ℕ} {v : Fin d → ℕ → ℕ} {x : ℕ → F}
    {col : (Fin d → ℕ) → Fin (d + 1)} {r : Fin H → Fin d → F}
    (hH : 2 * d ^ 2 + 5 * d < H) (hKH : 100 * H ≤ K)
    (hp1 : Part1Approx H K v x)
    (hr : ∀ k ∈ poorlyPosSet H K v x, ∀ i : Fin d, |r k i| ≤ (1 : F) / (K : F) ^ 2)
    (hsum : ∀ i : Fin d,
      |goodColorSum K (wellPosSet H K v x) (fun k => col (samplePt K v x k)) i +
        ∑ k ∈ poorlyPosSet H K v x, r k i| ≤ (2 : F) / (K : F) ^ 2) :
    (⟨d, fun _ => 8, col⟩ : ColoringTriple).IsPanchromaticSimplex
      ((wellPosSet H K v x).image (samplePt K v x)) := by
  set IG := wellPosSet H K v x
  set IB := poorlyPosSet H K v x
  set q := samplePt K v x
  have hK1 : 1 ≤ K := by omega
  have hpos : (0 : F) < (K : F) ^ 2 := by positivity
  have hIG := card_wellPositioned_ge hp1 hKH
  have hIB := card_poorlyPositioned_le hp1 hKH
  obtain ⟨hacc, hcard_le⟩ := wellPositioned_image_accommodated hp1 hKH
  have hall : ∀ c : Fin (d + 1), 0 < colorCount IG (fun k => col (q k)) c := fun c => by
    by_contra hc
    obtain ⟨l, hl⟩ := goodColorSum_large_of_missing_color (F := F) (K := K) hK1 hH hIG
      (Nat.eq_zero_of_le_zero (not_lt.mp hc))
    have hbad_le : |∑ k ∈ IB, r k l| ≤ (d : F) / (K : F) ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun k hk => hr k hk l).trans <| by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hIB) hpos.le
    have htri := abs_sub_abs_le_abs_add (goodColorSum (F := F) K IG (fun k => col (q k)) l)
      (∑ k ∈ IB, r k l)
    have hstep : (d : F) / (K : F) ^ 2 + (2 : F) / (K : F) ^ 2 =
        ((d + 2 : ℕ) : F) / (K : F) ^ 2 := by
      rw [← add_div, Nat.cast_add, Nat.cast_ofNat]
    linarith [hsum l]
  have hsurj : (IG.image q).image col = Finset.univ := Finset.eq_univ_of_forall fun c => by
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (hall c)
    obtain ⟨hkIG, hkc⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_image.mpr ⟨q k, Finset.mem_image_of_mem q hkIG, hkc⟩
  have hcard_eq : (IG.image q).card = d + 1 :=
    le_antisymm hcard_le (by
      rw [← Fintype.card_fin (d + 1), ← Finset.card_univ, ← hsurj]
      exact Finset.card_image_le)
  exact (ColoringTriple.isPanchromaticSimplex_iff _ _).mpr ⟨hacc, hcard_eq,
    Finset.injOn_of_card_image_eq (by rw [hsurj, Finset.card_univ, Fintype.card_fin, hcard_eq])⟩

end Part1Geometry

/-! ### `ExtractBits` gadget and De Morgan `ColoringSimulation` (CDT Lemmas 8.3, 8.4 & 8.7) -/

section Gadgets

/-- 7-gate `ExtractBits` gadget (Figure 10 of [ChenDengTeng2009]) extracting the 3 binary bits of
`truncCoord (8 * K * x v)` into `base + 0` (MSB `testBit 2`), `base + 3` (`testBit 1`), and
`base + 6` (LSB `testBit 0`), using shared constant nodes `halfK`, `quarterK`, `eighthK`. -/
@[expose] def extractBitsGates (halfK quarterK eighthK v base : ℕ) : List GCircuitGate :=
  [ ⟨.lt, halfK, v, base, 0⟩,
    ⟨.mulConst, base, 0, base + 1, 1 / 2⟩,
    ⟨.sub, v, base + 1, base + 2, 0⟩,
    ⟨.lt, quarterK, base + 2, base + 3, 0⟩,
    ⟨.mulConst, base + 3, 0, base + 4, 1 / 4⟩,
    ⟨.sub, base + 2, base + 4, base + 5, 0⟩,
    ⟨.lt, eighthK, base + 5, base + 6, 0⟩ ]

@[simp, scoped grind =]
theorem length_extractBitsGates (halfK quarterK eighthK v base : ℕ) :
    (extractBitsGates halfK quarterK eighthK v base).length = 7 := rfl

/-- The output node indices of `extractBitsGates` are `[base, ..., base + 6]`. -/
@[simp, scoped grind =]
theorem map_out_extractBitsGates (halfK quarterK eighthK v base : ℕ) :
    (extractBitsGates halfK quarterK eighthK v base).map GCircuitGate.out =
      (List.range 7).map (base + ·) := by
  simp [extractBitsGates, List.range_succ]

/-- Well-formedness of every gate in `extractBitsGates`. -/
theorem extractBitsGates_wellFormed {K halfK quarterK eighthK v base : ℕ}
    (hh : halfK < K) (hq : quarterK < K) (he : eighthK < K) (hv : v < K)
    (hbase : base + 7 ≤ K) (hhv : halfK ≠ v) (hvb : v ≠ base + 1)
    (hqb : quarterK ≠ base + 2) (heb : eighthK ≠ base + 5) :
    ∀ g ∈ extractBitsGates halfK quarterK eighthK v base, g.WellFormed K := by
  intro g hg
  simp only [extractBitsGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [GCircuitGate.wellFormed_iff]
  · exact ⟨by omega, hh, hv, hhv⟩
  · exact ⟨by omega, by omega, by norm_num, by norm_num⟩
  · exact ⟨by omega, hv, by omega, hvb, by omega⟩
  · exact ⟨by omega, hq, by omega, hqb⟩
  · exact ⟨by omega, by omega, by norm_num, by norm_num⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨by omega, he, by omega, heb⟩

/-- Resolve argument `a` of an encoded De Morgan gate into a generalized-circuit node index,
routing missing arguments and out-of-range wires (`≥ bound`) to `zeroNode`. -/
@[expose] def simBoolArg (zeroNode bound : ℕ) (wireNode : ℕ → ℕ)
    (args : List ℕ) (a : ℕ) : ℕ :=
  match args[a]? with
  | none => zeroNode
  | some w => if w < bound then wireNode w else zeroNode

/-- Translate one De Morgan gate `(op, args)` at program index `j` into a single generalized
circuit gate outputting to `out`, routing identical binary inputs through `G_∧(u, oneNode)`. -/
@[expose] def simBoolGate (K zeroNode oneNode numInputs j out : ℕ) (wireNode : ℕ → ℕ)
    (gate : Boolean.Op × List ℕ) : GCircuitGate :=
  let u := simBoolArg zeroNode (numInputs + j) wireNode gate.2 0
  let w := simBoolArg zeroNode (numInputs + j) wireNode gate.2 1
  match gate.1 with
  | .const false => ⟨.const, 0, 0, out, 0⟩
  | .const true => ⟨.const, 0, 0, out, (1 : ℚ) / (K : ℚ)⟩
  | .not => ⟨.not, u, 0, out, 0⟩
  | .and => if u = w then ⟨.and, u, oneNode, out, 0⟩ else ⟨.and, u, w, out, 0⟩
  | .or => if u = w then ⟨.and, u, oneNode, out, 0⟩ else ⟨.or, u, w, out, 0⟩

@[simp, scoped grind =]
theorem simBoolGate_out (K zeroNode oneNode numInputs j out : ℕ) (wireNode : ℕ → ℕ)
    (gate : Boolean.Op × List ℕ) :
    (simBoolGate K zeroNode oneNode numInputs j out wireNode gate).out = out := by
  rcases gate with ⟨op, args⟩
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and | or =>
    dsimp only [simBoolGate]
    split_ifs <;> rfl

/-- Well-formedness of a translated De Morgan gate. -/
theorem simBoolGate_wellFormed {K zeroNode oneNode numInputs j out : ℕ} {wireNode : ℕ → ℕ}
    {gate : Boolean.Op × List ℕ} (hout : out < K) (hz : zeroNode < K)
    (ho : oneNode < K) (hzo : zeroNode ≠ oneNode)
    (hw : ∀ w < numInputs + j, wireNode w < K ∧ wireNode w ≠ oneNode) :
    (simBoolGate K zeroNode oneNode numInputs j out wireNode gate).WellFormed K := by
  have harg (a : ℕ) :
      simBoolArg zeroNode (numInputs + j) wireNode gate.2 a < K ∧
        simBoolArg zeroNode (numInputs + j) wireNode gate.2 a ≠ oneNode := by
    unfold simBoolArg
    cases h : gate.2[a]? with
    | none => exact ⟨hz, hzo⟩
    | some w =>
      dsimp only
      split_ifs with hlt <;> [exact hw w hlt; exact ⟨hz, hzo⟩]
  rcases gate with ⟨op, args⟩
  cases op with
  | const b =>
    cases b <;> simp only [simBoolGate, GCircuitGate.wellFormed_iff]
    · exact ⟨hout, le_rfl, by positivity⟩
    · exact ⟨hout, by positivity, le_rfl⟩
  | not => exact (GCircuitGate.wellFormed_iff _ _).mpr ⟨hout, (harg 0).1⟩
  | and | or =>
    dsimp only [simBoolGate]
    split_ifs with heq <;> simp only [GCircuitGate.wellFormed_iff]
    · exact ⟨hout, (harg 0).1, ho, (harg 0).2⟩
    · exact ⟨hout, (harg 0).1, (harg 1).1, heq⟩

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private lemma extractBits_bit_mul {K cNode inNode bitNode mulNode w r : ℕ} {x : ℕ → F} {margin : F}
    (hK : 1 ≤ K) (hw : w ≤ 4) (hmargin : 2 * ((1 : F) / (K : F) ^ 3) ≤ margin)
    (hxc : (w : F) / (8 * (K : F)) - (1 : F) / (K : F) ^ 3 ≤ x cNode ∧
      x cNode ≤ (w : F) / (8 * (K : F)) + (1 : F) / (K : F) ^ 3)
    (hlo : (r : F) / (8 * (K : F)) + margin < x inNode)
    (hhi_lt : r < w → x inNode < (w : F) / (8 * (K : F)) - margin)
    (hlt : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.lt, cNode, inNode, bitNode, 0⟩ x)
    (hmul : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.mulConst, bitNode, 0, mulNode, (w : ℚ) / 8⟩ x) :
    let ε : F := (1 : F) / (K : F) ^ 3
    let scale : F := (w : F) / (8 * (K : F))
    BoolValEps K ε (decide (w ≤ r)) (x bitNode) ∧
      (if w ≤ r then scale else 0) - ((w : F) / 8 + 1) * ε ≤ x mulNode ∧
      x mulNode ≤ (if w ≤ r then scale else 0) + ((w : F) / 8 + 1) * ε := by
  set ε : F := (1 : F) / (K : F) ^ 3
  set scale : F := (w : F) / (8 * (K : F))
  have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1 : (1 : F) ≤ (K : F) := by exact_mod_cast hK
  have hw4 : (w : F) ≤ 4 := by exact_mod_cast hw
  have hα0 : (0 : F) ≤ (w : F) / 8 := by positivity
  have hεle : ε ≤ (1 : F) / (K : F) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by
      nlinarith [show (K : F) ^ 3 = (K : F) * ((K : F) * (K : F)) by ring,
        show (1 : F) ≤ (K : F) * (K : F) by nlinarith])
  simp only [satGate_iff, satGateWith_iff] at hlt
  simp only [satGate_iff, satGateWith_iff, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hmul
  have hbit : BoolValEps K ε (decide (w ≤ r)) (x bitNode) := by
    by_cases hwr : w ≤ r
    · rw [decide_eq_true hwr]
      have hwr' := div_le_div_of_nonneg_right (c := 8 * (K : F))
        (by exact_mod_cast hwr : (w : F) ≤ (r : F)) (by positivity)
      exact hlt.1 (by linarith)
    · rw [decide_eq_false hwr]
      exact hlt.2 (by linarith [hhi_lt (by omega)])
  refine ⟨hbit, ?_⟩
  by_cases hwr : w ≤ r
  · simp only [decide_eq_true hwr, boolValEps_true_iff] at hbit
    simp only [hwr, ↓reduceIte]
    rw [min_eq_left (by nlinarith [hbit.2])] at hmul
    have hsc : ((w : F) / 8) * ((1 : F) / (K : F)) = scale := by
      simp only [scale]
      field_simp [hKne]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hbit.1 hα0],
      by nlinarith [mul_le_mul_of_nonneg_left hbit.2 hα0]⟩
  · simp only [decide_eq_false hwr, boolValEps_false_iff] at hbit
    simp only [hwr, ↓reduceIte]
    rw [min_eq_left (by nlinarith [hbit.2])] at hmul
    exact ⟨by nlinarith [mul_nonneg hα0 hbit.1, show (0 : F) ≤ ε by positivity],
      by nlinarith [hbit.2]⟩

private lemma extractBits_step {K cNode inNode bitNode mulNode remNode w r : ℕ} {x : ℕ → F}
    {margin : F}
    (hK : 5 ≤ K) (hw : 1 ≤ w ∧ w ≤ 4) (hr : r < 2 * w)
    (hmargin : 2 * ((1 : F) / (K : F) ^ 3) ≤ margin)
    (hxc : (w : F) / (8 * (K : F)) - (1 : F) / (K : F) ^ 3 ≤ x cNode ∧
      x cNode ≤ (w : F) / (8 * (K : F)) + (1 : F) / (K : F) ^ 3)
    (hlo : (r : F) / (8 * (K : F)) + margin < x inNode)
    (hhi : r + 1 < 2 * w → x inNode < ((r + 1 : ℕ) : F) / (8 * (K : F)) - margin)
    (hhi_top : x inNode ≤ (1 : F) / (K : F) + (1 : F) / (K : F) ^ 3)
    (hlt : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.lt, cNode, inNode, bitNode, 0⟩ x)
    (hmul : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.mulConst, bitNode, 0, mulNode, (w : ℚ) / 8⟩ x)
    (hsub : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.sub, inNode, mulNode, remNode, 0⟩ x) :
    let ε : F := (1 : F) / (K : F) ^ 3
    let δ : F := ((w : F) / 8 + 2) * ε
    BoolValEps K ε (decide (w ≤ r)) (x bitNode) ∧
      ((r % w : ℕ) : F) / (8 * (K : F)) + (margin - δ) < x remNode ∧
      (r + 1 < 2 * w → x remNode < ((r % w + 1 : ℕ) : F) / (8 * (K : F)) - (margin - δ)) ∧
      x remNode ≤ (1 : F) / (K : F) + ε := by
  set ε : F := (1 : F) / (K : F) ^ 3
  set scale : F := (w : F) / (8 * (K : F))
  have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK5 : (5 : F) ≤ (K : F) := by exact_mod_cast hK
  have hw4 : (w : F) ≤ 4 := by exact_mod_cast hw.2
  have hεnn : (0 : F) ≤ ε := by positivity
  have hhi_lt : r < w → x inNode < scale - margin := fun hltw => by
    linarith [hhi (by omega), div_le_div_of_nonneg_right (c := 8 * (K : F))
      (by exact_mod_cast (show r + 1 ≤ w by omega) : ((r + 1 : ℕ) : F) ≤ (w : F)) (by positivity)]
  obtain ⟨hbit, hm_lo, hm_hi⟩ :=
    extractBits_bit_mul (by omega) hw.2 hmargin hxc hlo hhi_lt hlt hmul
  have hmod_gen (a : ℕ) (ha : w ≤ r → w ≤ a) :
      (a : F) / (8 * (K : F)) - (if w ≤ r then scale else 0) =
        ((if w ≤ r then a - w else a : ℕ) : F) / (8 * (K : F)) := by
    by_cases hwr : w ≤ r
    · simp only [hwr, ↓reduceIte, scale, ← sub_div, Nat.cast_sub (ha hwr)]
    · simp only [hwr, ↓reduceIte, sub_zero]
  have hrem_eq : (if w ≤ r then r - w else r) = r % w := by
    by_cases hwr : w ≤ r
    · simp [hwr, Nat.mod_eq_sub_mod hwr, Nat.mod_eq_of_lt (by omega : r - w < w)]
    · simp [hwr, Nat.mod_eq_of_lt (by omega : r < w)]
  have hsub_le_inv : x inNode - x mulNode ≤ (1 : F) / (K : F) := by
    by_cases hwr : w ≤ r
    · simp only [hwr, ↓reduceIte] at hm_lo
      have hsc_ge := div_le_div_of_nonneg_right (c := 8 * (K : F))
        (by exact_mod_cast hw.1 : (1 : F) ≤ (w : F)) (by positivity)
      have hinv_gap : (5 / 2 : F) * ε ≤ (1 : F) / (8 * (K : F)) := by
        rw [← sub_nonneg, show ε = 1 / (K : F) ^ 3 from rfl]
        field_simp [hKne]
        nlinarith
      nlinarith
    · simp only [hwr, ↓reduceIte] at hm_lo
      have hsc_le : scale ≤ (1 : F) / (K : F) :=
        (div_le_div_of_nonneg_right hw4 (by positivity)).trans (by
          rw [← sub_nonneg]
          field_simp [hKne]
          nlinarith)
      nlinarith [hhi_lt (by omega)]
  have hmod := hrem_eq ▸ hmod_gen r id
  simp only [satGate_iff, satGateWith_iff] at hsub
  have hrem_top : x remNode ≤ (1 : F) / (K : F) + ε := by
    linarith [hsub.2, max_le hsub_le_inv (show (0 : F) ≤ (1 : F) / (K : F) by positivity)]
  rw [min_eq_left hsub_le_inv, max_eq_left (by
    nlinarith [show (0 : F) ≤ ((r % w : ℕ) : F) / (8 * (K : F)) by positivity])] at hsub
  refine ⟨hbit, by linarith [hsub.1], fun hr1 => ?_, hrem_top⟩
  have hmod1 := hmod_gen (r + 1) (fun h => by omega)
  have hrem1 : (if w ≤ r then r + 1 - w else r + 1) = r % w + 1 := by
    rw [← hrem_eq]
    split_ifs <;> omega
  rw [hrem1] at hmod1
  linarith [hsub.2, hhi hr1]

private lemma extractBits_lsb {K cNode inNode bitNode r : ℕ} {x : ℕ → F} (hr : r < 2)
    (hxc : (1 : F) / (8 * (K : F)) - (1 : F) / (K : F) ^ 3 ≤ x cNode ∧
      x cNode ≤ (1 : F) / (8 * (K : F)) + (1 : F) / (K : F) ^ 3)
    (hlo : (r : F) / (8 * (K : F)) + 2 * ((1 : F) / (K : F) ^ 3) < x inNode)
    (hhi : r = 0 → x inNode < (1 : F) / (8 * (K : F)) - 2 * ((1 : F) / (K : F) ^ 3))
    (hlt : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.lt, cNode, inNode, bitNode, 0⟩ x) :
    BoolValEps K ((1 : F) / (K : F) ^ 3) (decide (r = 1)) (x bitNode) := by
  rw [satGate_iff, satGateWith_iff] at hlt
  dsimp only at hlt
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · exact hlt.2 (by linarith [hhi rfl, hxc.1])
  · exact hlt.1 (by simpa only [Nat.cast_one] using (by linarith [hlo, hxc.2] :
      x cNode < x inNode - (1 : F) / (K : F) ^ 3))

/-- **`ExtractBits` correctness** (Lemma 8.3 of [ChenDengTeng2009]): on any well-positioned
coordinate `a = 8 * K * x v`, the 7-gate `extractBitsGates` gadget outputs
`BoolValEps K (1 / K ^ 3)` encodings of the three binary bits of `truncCoord a` at
`base + 3 * (2 - r)` (`r ∈ {0, 1, 2}`). -/
theorem extractBitsGates_correct {K halfK quarterK eighthK v base : ℕ} {x : ℕ → F}
    (hK : 1 ≤ K)
    (hxh : (1 : F) / (2 * (K : F)) - (1 : F) / (K : F) ^ 3 ≤ x halfK ∧
      x halfK ≤ (1 : F) / (2 * (K : F)) + (1 : F) / (K : F) ^ 3)
    (hxq : (1 : F) / (4 * (K : F)) - (1 : F) / (K : F) ^ 3 ≤ x quarterK ∧
      x quarterK ≤ (1 : F) / (4 * (K : F)) + (1 : F) / (K : F) ^ 3)
    (hxe : (1 : F) / (8 * (K : F)) - (1 : F) / (K : F) ^ 3 ≤ x eighthK ∧
      x eighthK ≤ (1 : F) / (8 * (K : F)) + (1 : F) / (K : F) ^ 3)
    (hv_range : 0 ≤ x v ∧ x v ≤ (1 : F) / (K : F) + (1 : F) / (K : F) ^ 3)
    (hsat : ∀ g ∈ extractBitsGates halfK quarterK eighthK v base,
      SatGate K ((1 : F) / (K : F) ^ 3) g x)
    (hgood : ¬ IsPoorlyPositioned K (8 * (K : F) * x v)) :
    ∀ r < 3, BoolValEps K ((1 : F) / (K : F) ^ 3)
      ((truncCoord (8 * (K : F) * x v)).testBit r) (x (base + 3 * (2 - r))) := by
  have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h8K : (0 : F) < 8 * (K : F) := by exact_mod_cast (by omega : 0 < 8 * K)
  have hK5 : 5 ≤ K := by
    by_contra hKlt
    have hK4 : (K : F) ≤ 4 := by exact_mod_cast (show K ≤ 4 by omega)
    have hle : 8 * (K : F) * x v ≤ 8 + 8 / (K : F) ^ 2 :=
      (mul_le_mul_of_nonneg_left hv_range.2 h8K.le).trans_eq (by field_simp [hKne])
    have hgap : (4 : F) + 8 / (K : F) ^ 2 ≤ 80 / (K : F) ^ 2 :=
      sub_nonneg.mp (by
        field_simp [hKne]
        nlinarith)
    exact hgood ⟨⟨4, by decide⟩, by
      simpa using abs_le.mpr ⟨by linarith [mul_nonneg h8K.le hv_range.1,
        show (0 : F) ≤ 8 / (K : F) ^ 2 by positivity], by linarith⟩⟩
  have h80 : 8 * (K : F) * (10 * ((1 : F) / (K : F) ^ 3)) = (80 : F) / (K : F) ^ 2 := by
    field_simp [hKne]
    norm_num
  set ε : F := (1 : F) / (K : F) ^ 3
  set t : ℕ := truncCoord (8 * (K : F) * x v)
  have ht8 : t < 8 := truncCoord_lt _
  have hεpos : (0 : F) < ε := by positivity
  have hbounds := not_isPoorlyPositioned_bounds (mul_nonneg h8K.le hv_range.1) hgood
  simp only [extractBitsGates, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hsat
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6⟩ := hsat
  have hxlo : (t : F) / (8 * (K : F)) + 10 * ε < x v := (mul_lt_mul_iff_right₀ h8K).mp <| by
    simpa only [mul_add, mul_div_cancel₀ _ h8K.ne', h80] using hbounds.1
  have hxhi : t + 1 < 8 → x v < ((t + 1 : ℕ) : F) / (8 * (K : F)) - 10 * ε := fun ht7 =>
    (mul_lt_mul_iff_right₀ h8K).mp <| by
      simpa only [mul_sub, mul_div_cancel₀ _ h8K.ne', h80] using hbounds.2 (by omega)
  have h4f : ((4 : ℕ) : F) / (8 * (K : F)) = (1 : F) / (2 * (K : F)) := by
    rw [Nat.cast_ofNat, ← div_div, show (4 : F) / 8 = 1 / 2 by norm_num, div_div]
  have h2f : ((2 : ℕ) : F) / (8 * (K : F)) = (1 : F) / (4 * (K : F)) := by
    rw [Nat.cast_ofNat, ← div_div, show (2 : F) / 8 = 1 / 4 by norm_num, div_div]
  have hs1 := extractBits_step (w := 4) (r := t) (margin := 10 * ε) hK5 ⟨by decide, by decide⟩ ht8
    (by linarith) (by simpa only [h4f] using hxh) hxlo hxhi hv_range.2 hg0
    (by simpa only [show ((4 : ℕ) : ℚ) / 8 = 1 / 2 by norm_num] using hg1) hg2
  simp only [Nat.cast_ofNat] at hs1
  have hs2 := extractBits_step (w := 2) (r := t % 4) (margin := (15 / 2 : F) * ε) hK5
    ⟨by decide, by decide⟩ (Nat.mod_lt t (by decide)) (by linarith) (by simpa only [h2f] using hxq)
    (by linarith [hs1.2.1]) (fun _ => by linarith [hs1.2.2.1 (by omega)]) hs1.2.2.2 hg3
    (by simpa only [show ((2 : ℕ) : ℚ) / 8 = 1 / 4 by norm_num] using hg4) hg5
  simp only [Nat.cast_ofNat] at hs2
  have hb0 := extractBits_lsb (inNode := base + 5) (bitNode := base + 6) (r := t % 4 % 2)
    (by omega) hxe (by linarith [hs2.2.1]) (fun h0 => by
      have hhi3 := hs2.2.2.1 (by omega)
      rw [h0, Nat.zero_add, Nat.cast_one] at hhi3
      linarith) hg6
  have hbits : decide (4 ≤ t) = t.testBit 2 ∧ decide (2 ≤ t % 4) = t.testBit 1 ∧
      decide (t % 4 % 2 = 1) = t.testBit 0 := by
    generalize ht_eq : t = n at ht8 ⊢
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro r hr
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    first | exact hbits.2.2 ▸ hb0 | exact hbits.2.1 ▸ hs2.1 | exact hbits.1 ▸ hs1.1

/-- Single-gate De Morgan simulation (Lemma 8.4 of [ChenDengTeng2009]). -/
theorem simBoolGate_sat {K zeroNode oneNode numInputs j out : ℕ} {wireNode : ℕ → ℕ} {ε : F}
    {x : ℕ → F} {vals : List Bool} {gate : Boolean.Op × List ℕ}
    (hlen : vals.length ≤ numInputs + j)
    (hzero : BoolValEps K ε false (x zeroNode)) (hone : BoolValEps K ε true (x oneNode))
    (hvals : ∀ w < numInputs + j, BoolValEps K ε (vals.getD w false) (x (wireNode w)))
    (hsat : SatGate K ε (simBoolGate K zeroNode oneNode numInputs j out wireNode gate) x)
    (hout_nn : 0 ≤ x out) :
    BoolValEps K ε
      (Boolean.interpretation gate.1 fun a => gate.2[a.val]?.elim false (vals.getD · false))
      (x out) := by
  have harg (a : ℕ) : BoolValEps K ε (gate.2[a]?.elim false (vals.getD · false))
      (x (simBoolArg zeroNode (numInputs + j) wireNode gate.2 a)) := by
    unfold simBoolArg
    cases h : gate.2[a]? with
    | none => simpa using hzero
    | some w =>
      dsimp only [Option.elim]
      split_ifs with hlt
      · exact hvals w hlt
      · rw [List.getD_eq_default _ _ (by omega)]
        exact hzero
  have hself {u : ℕ} {b : Bool} (hu : BoolValEps K ε b (x u))
      (h : SatGate K ε ⟨.and, u, oneNode, out, 0⟩ x) : BoolValEps K ε b (x out) := by
    rw [satGate_iff, satGateWith_iff] at h
    dsimp only at h
    cases b <;> [exact h.1 (Or.inl hu); exact h.2 ⟨hu, hone⟩]
  rcases gate with ⟨op, args⟩
  cases op with
  | const b =>
    cases b <;> simp only [simBoolGate, satGate_iff, satGateWith_iff, Rat.cast_zero, zero_add,
      Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hsat
    · exact (boolValEps_false_iff K ε (x out)).mpr ⟨hout_nn, hsat.2⟩
    · exact (boolValEps_true_iff K ε (x out)).mpr hsat
  | not =>
    have ha0 := harg 0
    dsimp only at ha0
    simp only [simBoolGate, satGate_iff, satGateWith_iff] at hsat
    cases hb : args[0]?.elim false (vals.getD · false) <;>
      simp only [Boolean.interpretation, Fin.val_zero, hb, Bool.not_false, Bool.not_true]
    · exact hsat.2 (by rwa [hb] at ha0)
    · exact hsat.1 (by rwa [hb] at ha0)
  | and | or =>
    have ha0 := harg 0
    have ha1 := harg 1
    dsimp only at ha0 ha1
    dsimp only [simBoolGate] at hsat
    split_ifs at hsat with heq
    · cases hb0 : args[0]?.elim false (vals.getD · false) <;>
        cases hb1 : args[1]?.elim false (vals.getD · false) <;>
        simp only [Boolean.interpretation, Fin.val_zero, Fin.val_one, hb0, hb1, Bool.false_and,
          Bool.true_and, Bool.and_false, Bool.false_or, Bool.true_or, Bool.or_false] <;>
        first | exact hself (by rwa [hb0] at ha0) hsat
              | exact hself (by rwa [← heq, hb1] at ha1) hsat
    · rw [satGate_iff, satGateWith_iff] at hsat
      dsimp only at hsat
      cases hb0 : args[0]?.elim false (vals.getD · false) <;>
        cases hb1 : args[1]?.elim false (vals.getD · false) <;>
        simp only [Boolean.interpretation, Fin.val_zero, Fin.val_one, hb0, hb1, Bool.false_and,
          Bool.true_and, Bool.and_false, Bool.false_or, Bool.true_or, Bool.or_false] <;>
        first | exact hsat.1 (Or.inl (by rwa [hb0] at ha0))
              | exact hsat.1 (Or.inr (by rwa [hb1] at ha1))
              | exact hsat.2 ⟨by rwa [hb0] at ha0, by rwa [hb1] at ha1⟩

/-- **De Morgan gate-list simulation** (Lemma 8.4 of [ChenDengTeng2009], trace form). -/
theorem evalCode_boolValEps {K zeroNode oneNode : ℕ} {wireNode : ℕ → ℕ} {ε : F} {x : ℕ → F}
    {u : List Bool} {gates : List (Boolean.Op × List ℕ)}
    (hzero : BoolValEps K ε false (x zeroNode)) (hone : BoolValEps K ε true (x oneNode))
    (hin : ∀ w < u.length, BoolValEps K ε (u.getD w false) (x (wireNode w)))
    (hnn : ∀ j < gates.length, 0 ≤ x (wireNode (u.length + j)))
    (hgates : ∀ j (hj : j < gates.length),
      SatGate K ε (simBoolGate K zeroNode oneNode u.length j (wireNode (u.length + j)) wireNode
        gates[j]) x) :
    ∀ w < u.length + gates.length,
      BoolValEps K ε ((evalCode Boolean.interpretation false u gates).getD w false)
        (x (wireNode w)) := by
  have hprefix : ∀ n ≤ gates.length, ∀ w < u.length + n,
      BoolValEps K ε ((evalCode Boolean.interpretation false u (gates.take n)).getD w false)
        (x (wireNode w)) := fun n hn => by
    induction n with
    | zero =>
      intro w hw
      rw [List.take_zero, evalCode_nil]
      exact hin w (by omega)
    | succ n ih =>
      have hn' : n < gates.length := by omega
      rw [show gates.take (n + 1) = gates.take n ++ [gates[n]] by
        rw [List.take_add_one, List.getElem?_eq_getElem hn', Option.toList_some],
        evalCode_append_singleton]
      have hlen : (evalCode Boolean.interpretation false u (gates.take n)).length =
          u.length + n := by rw [length_evalCode, List.length_take, Nat.min_eq_left hn'.le]
      intro w hw
      by_cases hlt : w < u.length + n
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact ih hn'.le w hlt
      · have hw_eq : w = u.length + n := by omega
        subst hw_eq
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero]
        exact simBoolGate_sat hlen.le hzero hone (ih hn'.le) (hgates n hn') (hnn n hn')
  simpa using hprefix gates.length le_rfl

/-- **De Morgan circuit output simulation** (Lemma 8.4 of [ChenDengTeng2009], output form). -/
theorem evalCircuitOutputs_boolValEps {K zeroNode oneNode : ℕ} {wireNode : ℕ → ℕ} {ε : F}
    {x : ℕ → F} {u : List Bool} {code : CircuitCode}
    (hzero : BoolValEps K ε false (x zeroNode)) (hone : BoolValEps K ε true (x oneNode))
    (hin : ∀ w < u.length, BoolValEps K ε (u.getD w false) (x (wireNode w)))
    (hnn : ∀ j < code.1.length, 0 ≤ x (wireNode (u.length + j)))
    (hgates : ∀ j (hj : j < code.1.length),
      SatGate K ε (simBoolGate K zeroNode oneNode u.length j (wireNode (u.length + j)) wireNode
        code.1[j]) x)
    (m : ℕ) :
    BoolValEps K ε ((evalCircuitOutputs code u).getD m false)
      (x (simBoolArg zeroNode (u.length + code.1.length) wireNode code.2 m)) := by
  have htrace := evalCode_boolValEps hzero hone hin hnn hgates
  dsimp only [evalCircuitOutputs, evalOutputs, simBoolArg]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : code.2[m]? with
  | none => simpa using hzero
  | some w =>
    dsimp only [Option.map_some, Option.getD_some]
    split_ifs with hlt
    · exact htrace w hlt
    · rw [getD_evalCode_of_le _ _ _ _ (by omega)]
      exact hzero

/-- **Color-vector encoding accuracy** (Lemma 8.7 of [ChenDengTeng2009]): on a grid point `q` whose
circuit output satisfies `IsValidColorBits inst.dim (inst.evalColorBits q)`,
`(1 / K) * (x uPos - x uNeg)` matches `colorVec K (inst.color q) i` within `2 * ε / K`. -/
theorem colorOutput_diff_approx {K : ℕ} {ε : F} {inst : BrouwerF1Instance} {q : Fin inst.dim → ℕ}
    {x : ℕ → F} {uPos uNeg : ℕ} (hK : 1 ≤ K)
    (hval : IsValidColorBits inst.dim (inst.evalColorBits q)) (i : Fin inst.dim)
    (hpos : BoolValEps K ε ((inst.evalColorBits q).getD (2 * i.val) false) (x uPos))
    (hneg : BoolValEps K ε ((inst.evalColorBits q).getD (2 * i.val + 1) false) (x uNeg)) :
    |(1 / (K : F)) * (x uPos - x uNeg) - colorVec K (inst.color q) i| ≤ 2 * ε / (K : F) := by
  have hKpos : (0 : F) < (K : F) := by positivity
  have hKne : (K : F) ≠ 0 := hKpos.ne'
  have hbits : inst.evalColorBits q = encodeColorBits inst.dim (inst.color q) := by
    simpa only [BrouwerF1Instance.color_eq] using (isValidColorBits_iff inst.dim _).mp hval
  rw [hbits, encodeColorBits, getD_encodeColorBitsRaw_even i.isLt] at hpos
  rw [hbits, encodeColorBits, getD_encodeColorBitsRaw_odd i.isLt] at hneg
  have hraw : |x uPos - x uNeg - (K : F) * colorVec K (inst.color q) i| ≤ 2 * ε := by
    by_cases hc0 : inst.color q = 0
    · simp only [hc0, Fin.val_zero, Nat.zero_ne_add_one, decide_false, decide_true,
        boolValEps_false_iff, boolValEps_true_iff] at hpos hneg
      rw [hc0, colorVec_zero, show (K : F) * (-(1 : F) / (K : F) ^ 2) = -(1 / (K : F)) by
        field_simp [hKne], abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    · by_cases hci : inst.color q = i.succ
      · simp only [hci, Fin.val_succ, decide_true, Nat.succ_ne_zero, decide_false,
          boolValEps_true_iff, boolValEps_false_iff] at hpos hneg
        simp only [hci, colorVec_succ, ↓reduceIte]
        rw [show (K : F) * ((1 : F) / (K : F) ^ 2) = 1 / (K : F) by field_simp [hKne],
          abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩
      · have hval0 : (inst.color q).val ≠ 0 := fun h => hc0 (Fin.ext h)
        have hvali : (inst.color q).val ≠ i.val + 1 := fun h => hci (Fin.ext h)
        simp only [hval0, hvali, decide_false, boolValEps_false_iff] at hpos hneg
        simp only [colorVec, hc0, hci, ↓reduceIte, mul_zero, sub_zero, abs_le]
        exact ⟨by linarith, by linarith⟩
  rw [show (1 / (K : F)) * (x uPos - x uNeg) - colorVec K (inst.color q) i =
      (1 / (K : F)) * (x uPos - x uNeg - (K : F) * colorVec K (inst.color q) i) by
    field_simp [hKne], abs_mul, abs_of_pos (one_div_pos.mpr hKpos)]
  exact (mul_le_mul_of_nonneg_left hraw (by positivity)).trans_eq (by ring)

end Gadgets

/-! ### Part 4 loop-closing and Lemma 8.10 (CDT Section 8.3) -/

section LoopClosing

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Part 4 loop-closing lower bound** (Lemma 8.8(1) of [ChenDengTeng2009]): if `x v0 > 4 * ε`,
then `x vPos - x vNeg > -4 * ε`. -/
theorem part4_loop_lower {K v0 vPos vNeg v1 v2 : ℕ} {x : ℕ → F} (hK : 1 ≤ K)
    (hadd : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.add, v0, vPos, v1, 0⟩ x)
    (hsub : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.sub, v1, vNeg, v2, 0⟩ x)
    (hcopy : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.copy, v2, 0, v0, 0⟩ x)
    (hgt : 4 * ((1 : F) / (K : F) ^ 3) < x v0) :
    -(4 * ((1 : F) / (K : F) ^ 3)) < x vPos - x vNeg := by
  set ε : F := (1 : F) / (K : F) ^ 3
  have hεpos : (0 : F) < ε := div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr (by omega)) 3)
  rw [satGate_iff, satGateWith_iff] at hadd hsub hcopy
  dsimp only at hadd hsub hcopy
  by_contra hle
  push Not at hle
  have hv1 : x v1 ≤ x v0 + x vPos + ε := by
    linarith [hadd.2, min_le_left (x v0 + x vPos) ((1 : F) / (K : F))]
  have hv2 : x v2 ≤ x v0 - 2 * ε := by
    linarith [hsub.2, max_le (show x v1 - x vNeg ≤ x v0 - 3 * ε by linarith)
      (show (0 : F) ≤ x v0 - 3 * ε by linarith)]
  linarith [hcopy.2, min_le_left (x v2) ((1 : F) / (K : F))]

/-- **Part 4 loop-closing upper bound** (Lemma 8.8(2) of [ChenDengTeng2009]): if
`x v0 < 1 / K - 2 * H / K ^ 2`, then `x vPos - x vNeg < 4 * ε`. -/
theorem part4_loop_upper {H K v0 vPos vNeg v1 v2 : ℕ} {x : ℕ → F}
    (hH : 1 ≤ H) (hKH : 100 * H ≤ K)
    (hvPos_hi : x vPos ≤ (H : F) / (K : F) ^ 2 + 3 * (H : F) / (K : F) ^ 3)
    (hadd : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.add, v0, vPos, v1, 0⟩ x)
    (hsub : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.sub, v1, vNeg, v2, 0⟩ x)
    (hcopy : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.copy, v2, 0, v0, 0⟩ x)
    (hlt : x v0 < (1 : F) / (K : F) - 2 * (H : F) / (K : F) ^ 2) :
    x vPos - x vNeg < 4 * ((1 : F) / (K : F) ^ 3) := by
  set ε : F := (1 : F) / (K : F) ^ 3
  have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKH' : (100 : F) * (H : F) ≤ (K : F) := by exact_mod_cast hKH
  have hHpos : (1 : F) ≤ (H : F) := by exact_mod_cast hH
  have hεpos : (0 : F) < ε := by positivity
  have hslack : 3 * (H : F) / (K : F) ^ 3 + 3 * ε ≤ (H : F) / (K : F) ^ 2 := by
    rw [← sub_nonneg, show ε = 1 / (K : F) ^ 3 from rfl]
    field_simp [hKne]
    nlinarith
  have h2H : (H : F) / (K : F) ^ 2 + (H : F) / (K : F) ^ 2 = 2 * (H : F) / (K : F) ^ 2 := by ring
  simp only [satGate_iff, satGateWith_iff] at hadd hsub hcopy
  by_contra hge
  push Not at hge
  have h3ε : x v0 + 3 * ε ≤ (1 : F) / (K : F) := by
    linarith [show (0 : F) ≤ 3 * (H : F) / (K : F) ^ 3 by positivity,
      show (0 : F) ≤ (H : F) / (K : F) ^ 2 by positivity]
  have hv1 : x v0 + x vPos - ε ≤ x v1 := by
    linarith [hadd.1, le_min le_rfl (show x v0 + x vPos ≤ (1 : F) / (K : F) by linarith)]
  have hv2 : x v0 + 2 * ε ≤ x v2 := by
    linarith [hsub.1, le_min (show x v0 + 3 * ε ≤ x v1 - x vNeg by linarith) h3ε]
  linarith [hcopy.1, le_min hv2 (show x v0 + 2 * ε ≤ (1 : F) / (K : F) by linarith)]

/-- If base coordinate `x (v k 0) ≤ 4 / K ^ 3`, every sample coordinate along `k` truncates to `0`.
-/
theorem part1_base_low_trunc_zero {H d K : ℕ}
    {v : Fin d → ℕ → ℕ} {x : ℕ → F} (hKH : 100 * H ≤ K)
    (hp1 : Part1Approx H K v x) {k : Fin d} (hlow : x (v k 0) ≤ 4 * ((1 : F) / (K : F) ^ 3))
    (t : Fin H) : samplePt K v x t k = 0 := by
  unfold samplePt
  have hH : 1 ≤ H := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)
  have hbound : 8 * (K : F) * (4 * ((1 : F) / (K : F) ^ 3) + (H : F) / (8 * (K : F) ^ 2) +
      2 * ((1 : F) / (K : F) ^ 3)) ≤ 1 := by
    rw [← sub_nonneg]
    field_simp [Nat.cast_ne_zero.mpr (by omega : K ≠ 0)]
    exact div_nonneg (by nlinarith [show (100 : F) * (H : F) ≤ (K : F) by exact_mod_cast hKH,
      show (1 : F) ≤ (H : F) by exact_mod_cast hH]) (by positivity)
  exact Nat.eq_zero_of_le_zero ((truncCoord_le_iff (t := 0) (by decide)).mpr
    (by simpa using (show 8 * (K : F) * x (v k t.val) ≤ 1 by
      have hxt : x (v k t.val) ≤
          x (v k 0) + (t.val : F) / (8 * (K : F) ^ 2) + 2 * ((1 : F) / (K : F) ^ 3) := by
        linarith [(abs_sub_le_iff.mp (hp1 k t.val t.isLt)).1,
          min_le_left (x (v k 0) + (t.val : F) / (8 * (K : F) ^ 2)) ((1 : F) / (K : F))]
      have h3 := div_le_div_of_nonneg_right (c := 8 * (K : F) ^ 2)
        (by exact_mod_cast t.isLt.le : (t.val : F) ≤ (H : F)) (by positivity)
      nlinarith)))

/-- If base coordinate `x (v k 0) ≥ 1 / K - 2 * H / K ^ 2`, every sample coordinate along `k`
truncates to `7`. -/
theorem part1_base_high_trunc_seven {H d K : ℕ}
    {v : Fin d → ℕ → ℕ} {x : ℕ → F} (hKH : 100 * H ≤ K)
    (hp1 : Part1Approx H K v x) {k : Fin d}
    (hhigh : (1 : F) / (K : F) - 2 * (H : F) / (K : F) ^ 2 ≤ x (v k 0)) (t : Fin H) :
    samplePt K v x t k = 7 := by
  unfold samplePt
  have hH : 1 ≤ H := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)
  have hmin : (1 : F) / (K : F) - 2 * (H : F) / (K : F) ^ 2 ≤
      min (x (v k 0) + (t.val : F) / (8 * (K : F) ^ 2)) ((1 : F) / (K : F)) :=
    le_min (by linarith [show (0 : F) ≤ (t.val : F) / (8 * (K : F) ^ 2) by positivity])
      (by linarith [show (0 : F) ≤ 2 * (H : F) / (K : F) ^ 2 by positivity])
  have hbound : (7 : F) < 8 * (K : F) *
      ((1 : F) / (K : F) - 2 * (H : F) / (K : F) ^ 2 - 2 * ((1 : F) / (K : F) ^ 3)) := by
    rw [← sub_pos]
    field_simp [Nat.cast_ne_zero.mpr (by omega : K ≠ 0)]
    exact div_pos (by nlinarith [show (100 : F) * (H : F) ≤ (K : F) by exact_mod_cast hKH,
      show (1 : F) ≤ (H : F) by exact_mod_cast hH]) (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
  have hge7 := (le_truncCoord_iff (a := 8 * (K : F) * x (v k t.val)) (t := 7) (by decide)
    (by decide)).mpr (by simpa using (show (7 : F) < 8 * (K : F) * x (v k t.val) by
      nlinarith [(abs_sub_le_iff.mp (hp1 k t.val t.isLt)).2]))
  have hlt8 := truncCoord_lt (8 * (K : F) * x (v k t.val))
  omega

/-- Bundled hypotheses for Section 8.3 loop closing (Lemma 8.10 and color coverage). -/
structure EquiangleLoopHyp (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (H K : ℕ) (inst : BrouwerF1Instance) (v : Fin inst.dim → ℕ → ℕ)
    (vPos vNeg : Fin inst.dim → ℕ) (x : ℕ → F) : Prop where
  /-- Sample count dominates `2 * inst.dim ^ 2 + 5 * inst.dim`. -/
  hH : 2 * inst.dim ^ 2 + 5 * inst.dim < H
  /-- Node count dominates `100 * H`. -/
  hKH : 100 * H ≤ K
  /-- Part 1 approximate equiangle segment invariant. -/
  hp1 : Part1Approx H K v x
  /-- Part 4 lower loop-closing implication (Lemma 8.8(1)). -/
  hloop_lo : ∀ i : Fin inst.dim, 4 * ((1 : F) / (K : F) ^ 3) < x (v i 0) →
    -(4 * ((1 : F) / (K : F) ^ 3)) < x (vPos i) - x (vNeg i)
  /-- Part 4 upper loop-closing implication (Lemma 8.8(2)). -/
  hloop_hi : ∀ i : Fin inst.dim, x (v i 0) < (1 : F) / (K : F) - 2 * (H : F) / (K : F) ^ 2 →
    x (vPos i) - x (vNeg i) < 4 * ((1 : F) / (K : F) ^ 3)
  /-- Every well-positioned sample satisfies Definition 4.4 of [ChenDengTeng2009]. -/
  hvalid : ∀ k ∈ wellPosSet H K v x, inst.IsValidAt (samplePt K v x k)
  /-- Aggregate Part 3 residual stays below `(inst.dim + 2) / K ^ 2 - 4 / K ^ 3`. -/
  hres : ∀ i : Fin inst.dim, |(x (vPos i) - x (vNeg i)) -
      goodColorSum K (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) i| +
      4 * ((1 : F) / (K : F) ^ 3) < ((inst.dim + 2 : ℕ) : F) / (K : F) ^ 2

section LoopHyp

variable {H K : ℕ} {inst : BrouwerF1Instance} {v : Fin inst.dim → ℕ → ℕ}
  {vPos vNeg : Fin inst.dim → ℕ} {x : ℕ → F}

private lemma boundary_contradict_pos_color (hyp : EquiangleLoopHyp F H K inst v vPos vNeg x)
    {i l : Fin inst.dim} (hbi : ∀ t : Fin H, samplePt K v x t i = 0 ∨ samplePt K v x t i = 7)
    (hpos : 0 < colorCount (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) l.succ)
    (hgt : ((inst.dim + 2 : ℕ) : F) / (K : F) ^ 2 <
      goodColorSum K (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) l) :
    False := by
  by_cases hlhi : x (v l 0) < (1 : F) / (K : F) - 2 * (H : F) / (K : F) ^ 2
  · linarith [hyp.hres l, hyp.hloop_hi l hlhi, neg_abs_le ((x (vPos l) - x (vNeg l)) -
      goodColorSum K (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) l)]
  · push Not at hlhi
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    obtain ⟨htIG, hct⟩ := Finset.mem_filter.mp ht
    have hqtl := part1_base_high_trunc_seven hyp.hKH hyp.hp1 hlhi t
    have hbd := ((BrouwerF1Instance.isValidAt_iff _ _).mp (hyp.hvalid t htIG)).2 ⟨i, hbi t⟩
    exact hypergridBoundaryColor_ne_succ (p := samplePt K v x t) (i := l) (by simp [hqtl])
      (hbd.symm.trans hct)

private lemma colorCount_eq_zero_of_boundary (hyp : EquiangleLoopHyp F H K inst v vPos vNeg x)
    {i : Fin inst.dim} {c : Fin (inst.dim + 1)}
    (hbdy : ∀ t : Fin H, samplePt K v x t i = 0 ∨ samplePt K v x t i = 7)
    (hne : ∀ t ∈ wellPosSet H K v x, hypergridBoundaryColor (samplePt K v x t) ≠ c) :
    colorCount (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) c = 0 := by
  rw [colorCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hct
  have hbd := ((BrouwerF1Instance.isValidAt_iff _ _).mp (hyp.hvalid t ht)).2 ⟨i, hbdy t⟩
  exact hne t ht (hbd.symm.trans hct)

private lemma EquiangleLoopHyp.one_le_K (hyp : EquiangleLoopHyp F H K inst v vPos vNeg x) :
    1 ≤ K := by
  have := hyp.hH
  have := hyp.hKH
  omega

private lemma equiangle_base_gt_four_eps (hyp : EquiangleLoopHyp F H K inst v vPos vNeg x)
    (i : Fin inst.dim) : 4 * ((1 : F) / (K : F) ^ 3) < x (v i 0) := by
  have hKpos : (0 : F) < (K : F) ^ 2 := pow_pos (Nat.cast_pos.mpr hyp.one_le_K) 2
  by_contra hlow
  push Not at hlow
  have hbdy : ∀ t : Fin H, samplePt K v x t i = 0 ∨ samplePt K v x t i = 7 :=
    fun t => Or.inl (part1_base_low_trunc_zero hyp.hKH hyp.hp1 hlow t)
  have h0 := colorCount_eq_zero_of_boundary hyp hbdy fun t _ heq => by
    have hlt := castSucc_lt_hypergridBoundaryColor (p := samplePt K v x t) (i := i)
      (part1_base_low_trunc_zero hyp.hKH hyp.hp1 hlow t)
    rw [heq] at hlt
    exact absurd hlt (not_lt.mpr (Fin.zero_le _))
  obtain ⟨l, hl⟩ := exists_colorCount_succ_gt_of_zero (by nlinarith [hyp.hH])
    (card_wellPositioned_ge hyp.hp1 hyp.hKH) h0
  refine boundary_contradict_pos_color hyp hbdy (Nat.lt_of_le_of_lt (Nat.zero_le _) hl) ?_
  rw [goodColorSum_eq, h0, Nat.cast_zero, sub_zero]
  exact div_lt_div_of_pos_right (by exact_mod_cast hl) hKpos

private lemma equiangle_base_lt_upper (hyp : EquiangleLoopHyp F H K inst v vPos vNeg x)
    (i : Fin inst.dim) : x (v i 0) < (1 : F) / (K : F) - 2 * (H : F) / (K : F) ^ 2 := by
  have hH1 : 1 ≤ H := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hyp.hH)
  have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hyp.one_le_K)
  have hKpos : (0 : F) < (K : F) ^ 2 := pow_pos (Nat.cast_pos.mpr hyp.one_le_K) 2
  by_contra hhigh
  push Not at hhigh
  have hbdy : ∀ t : Fin H, samplePt K v x t i = 0 ∨ samplePt K v x t i = 7 :=
    fun t => Or.inr (part1_base_high_trunc_seven hyp.hKH hyp.hp1 hhigh t)
  have hk0 := colorCount_eq_zero_of_boundary hyp hbdy fun t _ heq =>
    hypergridBoundaryColor_ne_succ (p := samplePt K v x t) (i := i)
      (by simp [part1_base_high_trunc_seven hyp.hKH hyp.hp1 hhigh t]) heq
  rcases colorCount_gap_of_succ_zero hyp.hH (card_wellPositioned_ge hyp.hp1 hyp.hKH) hk0 with
    hred | ⟨l, -, hl⟩
  · have hg : goodColorSum K (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) i <
        -(((inst.dim + 2 : ℕ) : F) / (K : F) ^ 2) := by
      rw [goodColorSum_eq, hk0, Nat.cast_zero, zero_sub, neg_div]
      exact neg_lt_neg (div_lt_div_of_pos_right (by exact_mod_cast hred) hKpos)
    have hgt4 : 4 * ((1 : F) / (K : F) ^ 3) < (1 : F) / (K : F) - 2 * (H : F) / (K : F) ^ 2 := by
      rw [← sub_pos]
      field_simp [hKne]
      nlinarith [show (100 : F) * (H : F) ≤ (K : F) by exact_mod_cast hyp.hKH,
        show (1 : F) ≤ (H : F) by exact_mod_cast hH1]
    linarith [hyp.hres i, hyp.hloop_lo i (lt_of_lt_of_le hgt4 hhigh), le_abs_self
      ((x (vPos i) - x (vNeg i)) -
        goodColorSum K (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) i)]
  · refine boundary_contradict_pos_color hyp hbdy (Nat.lt_of_le_of_lt (Nat.zero_le _) hl) ?_
    rw [goodColorSum_eq]
    have hlF : (colorCount (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) 0 : F) +
        ((inst.dim + 2 : ℕ) : F) <
        colorCount (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) l.succ := by
      exact_mod_cast hl
    exact div_lt_div_of_pos_right (by linarith) hKpos

/-- **Well-conditioned base coordinates** (Lemma 8.10 of [ChenDengTeng2009]): every base coordinate
`x (v i 0)` lies strictly inside `(4 / K ^ 3, 1 / K - 2 * H / K ^ 2)`. -/
theorem equiangle_wellConditioned (hyp : EquiangleLoopHyp F H K inst v vPos vNeg x)
    (i : Fin inst.dim) :
    4 * ((1 : F) / (K : F) ^ 3) < x (v i 0) ∧
      x (v i 0) < (1 : F) / (K : F) - 2 * (H : F) / (K : F) ^ 2 :=
  ⟨equiangle_base_gt_four_eps hyp i, equiangle_base_lt_upper hyp i⟩

/-- **All `d + 1` colors appear among well-positioned samples** (Section 8.3 conclusion of
[ChenDengTeng2009]): every color `c : Fin (d + 1)` occurs on some well-positioned sample `k`. -/
theorem equiangle_all_colors_present (hyp : EquiangleLoopHyp F H K inst v vPos vNeg x) :
    ∀ c : Fin (inst.dim + 1),
      ∃ k ∈ wellPosSet H K v x,
        inst.evalColorBits (samplePt K v x k) = encodeColorBits inst.dim c := by
  have hwc := equiangle_wellConditioned hyp
  have hIG := card_wellPositioned_ge hyp.hp1 hyp.hKH
  intro c
  have hpos : 0 < colorCount (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) c := by
    by_contra h0
    obtain ⟨l, hl⟩ := goodColorSum_large_of_missing_color (F := F) (K := K) hyp.one_le_K hyp.hH hIG
      (Nat.eq_zero_of_le_zero (not_lt.mp h0))
    have hrl : |x (vPos l) - x (vNeg l)| < 4 * ((1 : F) / (K : F) ^ 3) :=
      abs_lt.mpr ⟨hyp.hloop_lo l (hwc l).1, hyp.hloop_hi l (hwc l).2⟩
    set gcs := goodColorSum (F := F) K (wellPosSet H K v x)
      (fun k => inst.color (samplePt K v x k)) l
    have htri := abs_sub_abs_le_abs_sub gcs (x (vPos l) - x (vNeg l))
    rw [abs_sub_comm gcs] at htri
    linarith [hyp.hres l]
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  obtain ⟨hkIG, hkc⟩ := Finset.mem_filter.mp hk
  dsimp only at hkc
  have hv := (isValidColorBits_iff inst.dim _).mp
    ((BrouwerF1Instance.isValidAt_iff _ _).mp (hyp.hvalid k hkIG)).1
  exact ⟨k, hkIG, by rwa [← BrouwerF1Instance.color_eq, hkc] at hv⟩

end LoopHyp

/-- Any choice of samples along an approximate equiangle segment realizing all `inst.dim + 1`
colors encodes a valid panchromatic simplex witness for `inst`. -/
theorem equiangle_isPanchromaticSimplexWitness {H K : ℕ} {inst : BrouwerF1Instance}
    {v : Fin inst.dim → ℕ → ℕ} {x : ℕ → F}
    (hp1 : Part1Approx H K v x) (hKH : 100 * H ≤ K)
    {pick : Fin (inst.dim + 1) → Fin H}
    (hcol : ∀ c, inst.evalColorBits (samplePt K v x (pick c)) = encodeColorBits inst.dim c) :
    inst.IsPanchromaticSimplexWitness (encodeSimplex fun c => samplePt K v x (pick c)) := by
  have hlt8 : ∀ c i, samplePt K v x (pick c) i < 8 := fun _ _ => truncCoord_lt _
  rw [BrouwerF1Instance.isPanchromaticSimplexWitness_iff]
  refine ⟨length_encodeSimplex _, fun c => ?_, fun c₁ c₂ i => ?_⟩
  · rw [decodeSimplex_encodeSimplex hlt8]
    exact hcol c
  · rw [decodeSimplex_encodeSimplex hlt8]
    exact wellPositioned_coords_step_le_one hp1 hKH i

end LoopClosing

/-! ### Inline boundary and non-vacuity witnesses -/

section Witnesses

private example : truncCoord (0 : ℚ) = 0 ∧ truncCoord (1 : ℚ) = 0 ∧
    truncCoord (3 / 2 : ℚ) = 1 ∧ truncCoord (7 : ℚ) = 6 ∧ truncCoord (15 / 2 : ℚ) = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [truncCoord]

private example : IsPoorlyPositioned (K := 20) (6 / 5 : ℚ) ∧
    ¬ IsPoorlyPositioned (K := 20) (3 / 2 : ℚ) := by
  refine ⟨⟨1, by norm_num⟩, fun ⟨t, ht⟩ => ?_⟩
  rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨
      t.val = 4 ∨ t.val = 5 ∨ t.val = 6 ∨ t.val = 7) with
    h | h | h | h | h | h | h | h <;> rw [h] at ht <;> norm_num at ht

private example : ∀ g ∈ extractBitsGates 2 3 4 5 6, g.WellFormed 20 :=
  extractBitsGates_wellFormed (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end Witnesses

end Cslib.Complexity.GCircuit
