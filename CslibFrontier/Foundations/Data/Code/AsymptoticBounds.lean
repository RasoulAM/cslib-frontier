/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.FamilyLimits
public import CslibFrontier.Foundations.Data.Code.HammingBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.Data.Code.Plotkin.Asymptotic
import CslibFrontier.Foundations.Data.Code.Singleton
import CslibFrontier.Foundations.Data.Code.SpherePacking
import CslibFrontier.Foundations.Probability.EntropyBounds

/-!
# Asymptotic bounds for code families

The finite packing bound applies eventually at each relative radius strictly below
half the limiting relative distance. Taking the radius to the endpoint avoids any
assumptions on the direction of convergence or on integer rounding.
-/

public section

namespace Cslib.Code

open Real Filter Set
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
  {n : ℕ → ℕ} {C : (i : ℕ) → Set (Fin (n i) → α)} {R δ : ℝ}

private theorem packing_rate {m : ℕ} (hm : 0 < m) {D : Set (Fin m → α)}
    (hD : D.Nonempty) {p : ℝ} (hp : 0 ≤ p) (hd : 2 * p < relativeMinDist D) :
    rate D + log (∑ j ∈ Finset.range (⌊p * m⌋₊ + 1),
      m.choose j * (Fintype.card α - 1) ^ j : ℕ) / m / log (Fintype.card α) ≤ 1 := by
  classical
  have hm' : 0 < (m : ℝ) := by positivity
  rw [relativeMinDist, Fintype.card_fin, lt_div_iff₀ hm'] at hd
  have hr : 2 * ⌊p * m⌋₊ < (minDist D).toNat := by
    have hf := Nat.floor_le (mul_nonneg hp hm'.le)
    exact_mod_cast (show 2 * (⌊p * m⌋₊ : ℝ) < (minDist D).toNat by linarith)
  have hr' : ((↑(2 * ⌊p * m⌋₊ + 1)) : ℕ∞) ≤ minDist (D.toFinset : Set (Fin m → α)) := by
    rw [Set.coe_toFinset]
    exact le_trans (ENat.natCast_le_natCast.mpr hr) (ENat.natCast_toNat_le_self _)
  have h := dimension_le_sub_logb_hammingVolume (Set.toFinset_nonempty.mpr hD)
    (by omega) hr'
  rw [Set.coe_toFinset, Fintype.card_fin, Nat.add_sub_cancel, Nat.mul_div_cancel_left _
    (by decide : 0 < 2)] at h
  rw [rate, Fintype.card_fin, div_right_comm _ (m : ℝ) _, ← logb, ← add_div, div_le_one hm']
  exact le_sub_iff_add_le.mp h

/-- Exercise 4.1 of [Guruswami, Rudra and Sudan][GuruswamiRudraSudan2025].
The cutoff is a block length, even when the family skips lengths. Only relative
distance needs to converge. -/
theorem eventually_rate_lt_of_tendsto_relativeMinDist (hg : StrictMono n)
    (hC : ∀ i, (C i).Nontrivial)
    (hdist : Tendsto (fun i => relativeMinDist (C i)) atTop (𝓝 δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i, N ≤ n i →
      rate (C i) < 1 - qaryEntropy (Fintype.card α) (δ / 2) / log (Fintype.card α) + ε := by
  have hd : δ ≤ 1 := le_of_tendsto hdist <| Eventually.of_forall fun i => by
    rw [relativeMinDist]
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast ENat.toNat_le_of_le_natCast (minDist_le_card (hC i))
  have h0 : 0 ≤ δ := ge_of_tendsto hdist <| Eventually.of_forall
    fun i => by unfold relativeMinDist; positivity
  rcases h0.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_div, qaryEntropy_zero, zero_div, sub_zero]
    exact ⟨0, fun i _ => (rate_le_one (hC i).nonempty).trans_lt (lt_add_of_pos_right _ hε)⟩
  have hn := hg.tendsto_atTop
  have hq : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have hq' : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hq
  have hc := ((qaryEntropy_continuous (q := Fintype.card α)).continuousWithinAt
    (s := Iio (δ / 2)) (x := δ / 2)).tendsto
  let B := 1 - qaryEntropy (Fintype.card α) (δ / 2) / log (Fintype.card α) + ε
  have hb := ((hc.div_const (log (Fintype.card α))).const_sub 1).eventually
    (gt_mem_nhds (show _ < B from lt_add_of_pos_right _ hε))
  have hnear : ∀ᶠ p in 𝓝[<] (δ / 2), p < δ / 2 ∧ 0 < p ∧
      1 - qaryEntropy (Fintype.card α) p / log (Fintype.card α) < B := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (half_pos hpos)), hb] with p hp hp0 hbp using ⟨hp, hp0, hbp⟩
  obtain ⟨p, hp, hp0, hbp⟩ := hnear.exists
  have hp' : 2 * p < δ := by linarith [show p < δ / 2 from hp]
  have hlim := (tendsto_log_sum_choose_mul_pow_div hq
    (show p ∈ Icc 0 (1 - 1 / (Fintype.card α : ℝ)) from
      ⟨le_of_lt hp0, by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hq']⟩))
  have hev : ∀ᶠ i in atTop, rate (C i) < B := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hdist.eventually (lt_mem_nhds hp'),
      (((hlim.comp hn).div_const (log (Fintype.card α))).const_sub 1).eventually
        (gt_mem_nhds hbp)] with i hi hi' hi''
    exact (le_sub_iff_add_le.mpr (packing_rate hi (hC i).nonempty hp0.le hi')).trans_lt hi''
  obtain ⟨i, hi⟩ := eventually_atTop.1 hev
  exact ⟨n i, fun j hj => hi j (hg.le_iff_le.mp hj)⟩

/-- Proposition 4.1.1 of [Guruswami, Rudra and Sudan][GuruswamiRudraSudan2025].
Entropy in nats is converted to base the alphabet size. -/
theorem HasAsymptoticParameters.hamming_bound (h : HasAsymptoticParameters C R δ) :
    R ≤ 1 - qaryEntropy (Fintype.card α) (δ / 2) / log (Fintype.card α) := by
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto h.rate_tendsto ?_
  obtain ⟨N, hN⟩ := eventually_rate_lt_of_tendsto_relativeMinDist h.length_strictMono
    h.nontrivial h.relativeMinDist_tendsto hε
  filter_upwards [h.length_strictMono.tendsto_atTop.eventually (eventually_ge_atTop N)]
    with i hi using (hN i hi).le

/-- The asymptotic Singleton bound [GuruswamiRudraSudan2025, Theorem 4.3.1].
The alphabets may grow with the block lengths. -/
theorem HasAsymptoticParameters.singleton_bound {A : ℕ → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nontrivial (A i)] {D : (i : ℕ) → Set (Fin (n i) → A i)}
    (h : HasAsymptoticParameters D R δ) : R ≤ 1 - δ := by
  classical
  have hn := h.length_strictMono.tendsto_atTop
  have hi : Tendsto (fun i => 1 + 1 / (n i : ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_div, add_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)).const_add (1 : ℝ)
  apply le_sub_iff_add_le.mpr
  apply le_of_tendsto_of_tendsto (h.rate_tendsto.add h.relativeMinDist_tendsto) hi
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  let d := (minDist (D i)).toNat
  have hd : d ≤ n i := by
    simpa only [Fintype.card_fin] using
      ENat.toNat_le_of_le_natCast (minDist_le_card (h.nontrivial i))
  have hc := card_le_pow_of_le_minDist (C := (D i).toFinset) (d := d)
    (by rw [Set.coe_toFinset]; exact ENat.natCast_toNat_le_self _)
  rw [Fintype.card_fin, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hc
  have hq : 1 < (Fintype.card (A i) : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have := (h.nontrivial i).nonempty.to_subtype
  have hl := logb_le_logb_of_le hq (by exact_mod_cast Nat.card_pos : 0 < (Nat.card (D i) : ℝ))
    (show (Nat.card (D i) : ℝ) ≤ (Fintype.card (A i) : ℝ) ^ (n i - d + 1) by exact_mod_cast hc)
  rw [logb_self_pow (zero_lt_one.trans hq) hq.ne', Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hd] at hl
  change rate (D i) + relativeMinDist (D i) ≤ _
  rw [rate, relativeMinDist, Fintype.card_fin, ← add_div, div_le_iff₀ (by positivity),
    add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [hl]

/-- Corollary 4.4.2 [GuruswamiRudraSudan2025], assuming convergence of relative
distances, which can approach their limit from below. -/
theorem HasAsymptoticParameters.plotkin_bound (h : HasAsymptoticParameters C R δ)
    (hd : δ ≤ 1 - 1 / (Fintype.card α : ℝ)) :
    R ≤ 1 - Fintype.card α / (Fintype.card α - 1 : ℝ) * δ := by
  classical
  let q : ℝ := Fintype.card α
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card
  have h0 : 0 ≤ δ := ge_of_tendsto h.relativeMinDist_tendsto <| Eventually.of_forall
    fun i => by unfold relativeMinDist; positivity
  rcases h0.eq_or_lt with hz | hpos
  · simpa only [← hz, mul_zero, sub_zero] using h.singleton_bound
  have hc : Tendsto (fun x => 1 - q / (q - 1) * x) (𝓝[<] δ) (𝓝 (1 - q / (q - 1) * δ)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _).const_sub _
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)] with p hp hp0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.relativeMinDist_tendsto.eventually
    (lt_mem_nhds (show p < δ from hp)))
  let D (i : ℕ) := (C (i + N)).toFinset
  have hn := h.length_strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hdist (i : ℕ) : ∀ x ∈ D i, ∀ y ∈ D i, x ≠ y →
      p * Fintype.card (Fin (n (i + N))) ≤ hammingDist x y := by
    intro x hx y hy hxy
    have hh := hN (i + N) (Nat.le_add_left _ _)
    change p < relativeMinDist (C (i + N)) at hh
    rw [relativeMinDist] at hh
    have hcard : 0 < (Fintype.card (Fin (n (i + N))) : ℝ) := by
      by_contra! hle
      rw [le_antisymm hle (by positivity), div_zero] at hh
      exact (not_lt_of_ge (le_of_lt hp0)) hh
    refine ((lt_div_iff₀ hcard).mp hh).le.trans ?_
    exact_mod_cast ENat.toNat_le_of_le_natCast
      (minDist_le_hammingDist (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) hxy)
  have hpq : q * p ≤ q - 1 := by
    have h := mul_le_mul_of_nonneg_left ((le_of_lt hp).trans hd) (zero_lt_one.trans hq).le
    rwa [mul_sub, mul_one, mul_one_div_cancel (zero_lt_one.trans hq).ne'] at h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hl := eventually_logb_card_le_of_le_hammingDist (C := D)
    (Eventually.of_forall fun i => Set.toFinset_nonempty.mpr (h.nontrivial _).nonempty)
    (le_of_lt hp0) hpq hdist (by simpa only [Function.comp_def, Fintype.card_fin] using hn) hε
  apply le_of_tendsto (h.rate_tendsto.comp (tendsto_add_atTop_nat N))
  filter_upwards [hl, hn.eventually (eventually_gt_atTop 0)] with i hi hi'
  rw [show D i = (C (i + N)).toFinset from rfl, Set.toFinset_card,
    ← Nat.card_eq_fintype_card (α := C (i + N))] at hi
  apply (div_le_iff₀ _).mpr hi
  rw [Fintype.card_fin]
  exact Nat.cast_pos.mpr hi'

omit [DecidableEq α] [Nontrivial α] in
private theorem nontrivial_of_rate_pos {m : ℕ} {D : Set (Fin m → α)} (h : 0 < rate D) :
    D.Nontrivial := by
  by_contra! hs
  have hc : Nat.card D ≤ 1 := by
    classical
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr (D.subsingleton_coe.mpr hs)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hz | ho
  · simp [rate, logb, hz] at h
  · simp [rate, logb, ho] at h

/-- A sequence meeting fixed positive rate and distance targets has a subsequence
with limiting parameters meeting both targets. The indices retain the original codes. -/
theorem exists_subseq_hasAsymptoticParameters (hn : StrictMono n) (hr : 0 < R)
    (hR : ∀ i, R ≤ rate (C i)) (hd : ∀ i, δ ≤ relativeMinDist (C i)) :
    ∃ (φ : ℕ → ℕ) (r d : ℝ), StrictMono φ ∧ R ≤ r ∧ δ ≤ d ∧
      HasAsymptoticParameters (n := n ∘ φ) (fun i => C (φ i)) r d := by
  have ht (i : ℕ) := nontrivial_of_rate_pos (hr.trans_le (hR i))
  have hb (i : ℕ) : (rate (C i), relativeMinDist (C i)) ∈
      Icc R 1 ×ˢ Icc δ 1 := by
    refine ⟨⟨hR i, rate_le_one (ht i).nonempty⟩, hd i, ?_⟩
    rw [relativeMinDist]
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast ENat.toNat_le_of_le_natCast (minDist_le_card (ht i))
  obtain ⟨⟨r, d⟩, hm, φ, hφ, hl⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hb
  exact ⟨φ, r, d, hφ, hm.1.1, hm.2.1, hn.comp hφ, fun i => ht (φ i), hl.fst_nhds, hl.snd_nhds⟩

private theorem entropy_rate_pos {q : ℕ} (hq : 2 ≤ q)
    (hd : δ ∈ Ico 0 (1 - 1 / (q : ℝ))) : 0 < 1 - qaryEntropy q δ / log q := by
  have hlog := log_pos (show (1 : ℝ) < q by exact_mod_cast hq)
  have he := qaryEntropy_strictMonoOn hq (Ico_subset_Icc_self hd)
    ⟨hd.1.trans hd.2.le, le_rfl⟩ hd.2
  exact sub_pos.mpr ((div_lt_one hlog).mpr (he.trans_eq (qaryEntropy_one_sub_one_div hq)))

omit [Nontrivial α] [Fintype α] in
private theorem relativeMinDist_of_floor_lt {m : ℕ} (hm : 0 < m) {D : Set (Fin m → α)}
    (ht : D.Nontrivial) (hd : (⌊δ * m⌋₊ : ℕ∞) < minDist D) : δ ≤ relativeMinDist D := by
  obtain ⟨x, _, y, _, _, he⟩ := exists_hammingDist_eq_minDist ht
  rw [relativeMinDist, Fintype.card_fin, ← he, ENat.toNat_natCast, le_div_iff₀ (by positivity)]
  rw [← he, ENat.natCast_lt_natCast] at hd
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast Nat.succ_le_of_lt hd)

/-- Linear family part of Theorem 4.2.1 [GuruswamiRudraSudan2025]. For every
finite field a subsequence of the finite Gilbert–Varshamov codes realizes both
limiting parameters. -/
theorem exists_linearCode_family_of_entropy (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hd : δ ∈ Ico 0 (1 - 1 / (Fintype.card F : ℝ))) :
    ∃ (n : ℕ → ℕ) (C : (i : ℕ) → Submodule F (Fin (n i) → F)) (R d : ℝ),
      1 - qaryEntropy (Fintype.card F) δ / log (Fintype.card F) ≤ R ∧ δ ≤ d ∧
      HasAsymptoticParameters (n := n) (fun i => (C i : Set (Fin (n i) → F))) R d := by
  let r := 1 - qaryEntropy (Fintype.card F) δ / log (Fintype.card F)
  have hr : 0 < r := entropy_rate_pos Fintype.one_lt_card hd
  let m (i : ℕ) := i + 1
  have hm (i : ℕ) : 0 < m i := Nat.succ_pos _
  choose D hdim hdist using fun i : ℕ =>
    exists_linearCode_of_le_entropyRate F (n := m i) (Ico_subset_Icc_self hd)
      (Nat.ceil_lt_add_one (show 0 ≤ (m i : ℝ) * r by positivity))
  let A (i : ℕ) := (D i : Set (Fin (m i) → F))
  have hR (i : ℕ) : r ≤ rate (A i) := by
    unfold A
    rw [rate_linearCode_eq_finrank_div_card (by simpa only [Fintype.card_fin] using hm i),
      Fintype.card_fin, hdim, le_div_iff₀ (by positivity), mul_comm]
    exact Nat.le_ceil _
  have hd' (i : ℕ) := relativeMinDist_of_floor_lt (hm i)
    (nontrivial_of_rate_pos (hr.trans_le (hR i))) (hdist i)
  obtain ⟨φ, R, d, _, hR', hd'', hh⟩ := exists_subseq_hasAsymptoticParameters
    (show StrictMono m from fun _ _ h => Nat.succ_lt_succ h) hr hR hd'
  exact ⟨m ∘ φ, fun i => D (φ i), R, d, hR', hd'', hh⟩

/-- The finite rate guarantee for Algorithm 4.2.1 [GuruswamiRudraSudan2025].
Any enumeration of all words works, and the same output has the required distance. -/
theorem gilbertGreedy_rate {m : ℕ} (hm : 0 < m) (xs : List (Fin m → α))
    (hall : ∀ x, x ∈ xs) (hd : δ ∈ Icc 0 (1 - 1 / (Fintype.card α : ℝ))) :
    let D := (gilbertGreedy ⌊δ * m⌋₊ xs : Set (Fin m → α))
    1 - qaryEntropy (Fintype.card α) δ / log (Fintype.card α) ≤ rate D ∧
      δ ≤ relativeMinDist D := by
  let q := Fintype.card α
  let r := ⌊δ * m⌋₊
  let D := gilbertGreedy r xs
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hm' : 0 < (m : ℝ) := by positivity
  obtain ⟨_, hp, hc⟩ := gilbertGreedy_spec r xs
  have hv := pow_le_card_mul_sum_choose_of_cover (q := q) (fun _ => rfl)
    (fun y => hc y (hall y))
  rw [Fintype.card_fin] at hv
  have hv' := sum_choose_mul_pow_le_exp_mul_qaryEntropy hq hd.1 hd.2
    (Nat.floor_le (mul_nonneg hd.1 hm'.le))
  have hb : (q : ℝ) ^ m ≤ (D.card : ℝ) * exp (m * qaryEntropy q δ) :=
    le_trans (by exact_mod_cast hv) (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg D.card))
  have hpos := pow_pos (zero_lt_one.trans hq') m
  have hl := log_le_log hpos hb
  rw [log_pow, log_mul (pos_of_mul_pos_left (hpos.trans_le hb) (exp_pos _).le).ne'
    (exp_pos _).ne', log_exp] at hl
  have hR : 1 - qaryEntropy q δ / log q ≤ rate (D : Set (Fin m → α)) := by
    have hlog := log_pos hq'
    rw [rate, show Nat.card (D : Set (Fin m → α)) = Nat.card D from rfl,
      Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin, logb, le_div_iff₀ hm']
    change _ ≤ log D.card / log q
    rw [le_div_iff₀ hlog, mul_right_comm, sub_mul, one_mul, div_mul_cancel₀ _ hlog.ne']
    linarith
  have ht : (D : Set (Fin m → α)).Nontrivial := by
    obtain ⟨z⟩ := (inferInstance : Nonempty α)
    obtain ⟨u, hu, _⟩ := hc _ (hall (fun _ => z))
    choose v hv using fun i => exists_ne (u i)
    obtain ⟨w, hw, hw'⟩ := hc v (hall v)
    refine ⟨w, hw, u, hu, ?_⟩
    rintro rfl
    have hlt : δ < 1 := hd.2.trans_lt (sub_lt_self _ (by positivity))
    have hm₁ : r < m := (Nat.floor_lt (mul_nonneg hd.1 hm'.le)).mpr
      (by simpa using mul_lt_mul_of_pos_right hlt hm')
    exact hm₁.not_ge (by simpa [hammingDist, fun i => (hv i).symm] using hw')
  exact ⟨hR, relativeMinDist_of_floor_lt hm ht
    (natCast_lt_minDist_iff.mpr fun _ hx _ hy hne => hp hx hy hne)⟩

private theorem exact_greedy (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α]
    {m r : ℕ} (hr : r < m) :
    ∃ xs : List (Fin m → α), (∀ x, x ∈ xs) ∧
      minDist (gilbertGreedy r xs : Set (Fin m → α)) = ↑(r+1 : ℕ) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨u⟩ := (inferInstance : Nonempty (Fin m → α))
  have hs := card_filter_hammingDist_eq_choose_mul_pow (fun _ => rfl) u (r+1)
  rw [Fintype.card_fin] at hs
  have hq : 1 < Fintype.card α := Fintype.one_lt_card
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (hs.trans_gt
    (Nat.mul_pos (Nat.choose_pos hr) (pow_pos (by omega) _)))
  have he := (Finset.mem_filter.mp hv).2
  let xs := (Finset.univ : Finset (Fin m → α)).toList ++ [v,u]
  have hsub (l : List (Fin m → α)) :
      gilbertGreedy r [v,u] ⊆ gilbertGreedy r (l ++ [v,u]) := by
    induction l with
    | nil => exact Finset.Subset.rfl
    | cons a l ih =>
      rw [List.cons_append]
      conv_rhs => rw [gilbertGreedy]
      dsimp only
      split
      · exact ih.trans (Finset.subset_insert _ _)
      · exact ih
  have hboth : u ∈ gilbertGreedy r [v,u] ∧ v ∈ gilbertGreedy r [v,u] := by
    simp [gilbertGreedy, he]
  refine ⟨xs, fun _ => by simp [xs], le_antisymm ?_ ?_⟩
  · rw [← he]
    exact minDist_le_hammingDist (hsub _ hboth.1) (hsub _ hboth.2)
      (by rintro rfl; simp at he)
  · exact le_minDist_iff.mpr fun x hx y hy hxy => ENat.natCast_le_natCast.mpr
      (Nat.succ_le_of_lt ((gilbertGreedy_spec r xs).2.1 hx hy hxy))

/-- Theorem 4.2.1 and the closed endpoint of Lemma 4.2.2
[GuruswamiRudraSudan2025]. Start each greedy enumeration with a pair at
the required distance so the limiting relative distance is exactly δ. -/
theorem exists_gilbertGreedy_family (α : Type*) [Fintype α] [DecidableEq α] [Nontrivial α]
    (hd : δ ∈ Icc 0 (1 - 1 / (Fintype.card α : ℝ))) :
    ∃ (n : ℕ → ℕ) (xs : (i : ℕ) → List (Fin (n i) → α)) (R : ℝ),
      (∀ i x, x ∈ xs i) ∧ 1 - qaryEntropy (Fintype.card α) δ / log (Fintype.card α) ≤ R ∧
      HasAsymptoticParameters (n := n) (fun i =>
        (gilbertGreedy ⌊δ * n i⌋₊ (xs i) : Set (Fin (n i) → α))) R δ := by
  have hr (i : ℕ) : ⌊δ * (i.succ : ℝ)⌋₊ < i.succ := by
    have hlt : δ < 1 := hd.2.trans_lt (sub_lt_self _ (by positivity))
    exact (Nat.floor_lt (mul_nonneg hd.1 (by positivity))).mpr
      (by simpa using mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < i.succ))
  choose xs hall he using fun i => exact_greedy α (hr i)
  let D := fun i : ℕ => (gilbertGreedy ⌊δ * (i.succ : ℝ)⌋₊ (xs i) : Set (Fin i.succ → α))
  have ht (i : ℕ) : (D i).Nontrivial := by
    rw [← not_subsingleton_iff, ← minDist_eq_top_iff]
    exact fun htop => ENat.natCast_ne_top _ ((he i).symm.trans htop)
  have h (i : ℕ) := gilbertGreedy_rate (Nat.succ_pos i) (xs i) (hall i) hd
  have hb (i : ℕ) : rate (D i) ∈ Icc
      (1 - qaryEntropy (Fintype.card α) δ / log (Fintype.card α)) 1 :=
    ⟨(h i).1, rate_le_one (ht i).nonempty⟩
  obtain ⟨R, hR, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq hb
  have hn := (show StrictMono Nat.succ from fun _ _ h => Nat.succ_lt_succ h).comp hφ
  refine ⟨Nat.succ ∘ φ, fun i => xs (φ i), R, fun i => hall (φ i), hR.1, hn,
    fun i => ht (φ i), hl, ?_⟩
  have hu := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop)).const_add δ
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => (h (φ i)).2) ?_
  intro i
  simp only [relativeMinDist, Function.comp_apply, Fintype.card_fin, he, ENat.toNat_natCast]
  rw [Nat.cast_add, Nat.cast_one]
  have hp : 0 < ((φ i).succ : ℝ) := by positivity
  rw [div_le_iff₀ hp, add_mul, inv_mul_cancel₀ hp.ne']
  exact add_le_add_left (Nat.floor_le (mul_nonneg hd.1 hp.le)) _

end Cslib.Code
