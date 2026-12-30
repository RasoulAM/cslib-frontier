/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.SymmetricChannel
import CslibFrontier.Foundations.Data.Code.BallVolume
import CslibFrontier.Foundations.Data.Code.LinearCodeEnsemble
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.Probability.BinaryEntropy
import CslibFrontier.Probability.BinaryKL
import CslibFrontier.Probability.Coding.ConcatenationExponent
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith

/-!
# Distance-margin decoding on a symmetric channel

A word is decoded only when its Hamming distance beats that of every
competitor by more than the prescribed margin. The margin enlarges the
competitor ball for decoding error and shrinks it for undetected error.
-/

public section

namespace Cslib.Code

open Finset Cslib.Probability

section Decoder

variable {ι A : Type*} [Fintype ι] [DecidableEq A]

/-- Return the codeword whose distance beats every competitor by more than s,
or return none if no codeword does. The correctness characterization uses
a nonnegative s, which ensures uniqueness. -/
noncomputable def distanceMarginDecode (C : Set (ι → A)) (s : ℝ) (y : ι → A) :
    Option (ι → A) :=
  open Classical in
  if h : ∃ c ∈ C, ∀ u ∈ C, u ≠ c →
      (hammingDist y c : ℝ) + s < hammingDist y u then some h.choose else none

/-- For nonnegative margins, the decoder returns exactly the word satisfying
the distance-gap criterion. -/
theorem distanceMarginDecode_eq_some_iff {C : Set (ι → A)} {s : ℝ} (hs : 0 ≤ s)
    {y c : ι → A} : distanceMarginDecode C s y = some c ↔
      c ∈ C ∧ ∀ u ∈ C, u ≠ c → (hammingDist y c : ℝ) + s < hammingDist y u := by
  classical
  unfold distanceMarginDecode
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · rintro ⟨hc, hgap⟩
      by_contra hne
      have h₁ := h.choose_spec.2 c hc (Ne.symm hne)
      have h₂ := hgap h.choose h.choose_spec.1 hne
      linarith
  · simp only [false_iff]
    exact fun hc => h ⟨c, hc⟩

end Decoder

section Events

variable {ι F : Type*} [Fintype ι] [Field F] [Fintype F] [DecidableEq F] {p : ℝ}

omit [Fintype F] in
private theorem dist_add_eq_norm_sub (c e u : ι → F) :
    hammingDist (c + e) u = hammingNorm (e - (u - c)) := by
  calc
    hammingDist (c + e) u = hammingDist (c + e) (c + (u - c)) := by rw [add_sub_cancel]
    _ = hammingDist e (u - c) := hammingDist_add_left c _ _
    _ = _ := (ForMathlib.hammingNorm_sub _ _).symm

omit [Fintype F] in
/-- A received word `c + e` fails to decode to `c` exactly when a nonzero codeword
lies within distance `wt e + s` of the noise `e`. -/
theorem distanceMarginDecode_add_ne_some_iff
    (C : Submodule F (ι → F)) {s : ℝ} (hs : 0 ≤ s) {c : ι → F} (hc : c ∈ C)
    (e : ι → F) :
    distanceMarginDecode C s (c + e) ≠ some c ↔
      ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) ≤ hammingNorm e + s := by
  simp only [Ne, distanceMarginDecode_eq_some_iff hs, show c ∈ (C : Set _) from hc, true_and]
  push Not
  constructor
  · rintro ⟨u, hu, huc, h⟩
    refine ⟨u - c, C.sub_mem hu hc, sub_ne_zero.mpr huc, ?_⟩
    rwa [dist_add_eq_norm_sub, dist_add_eq_norm_sub, sub_self, sub_zero] at h
  · rintro ⟨u, hu, hu0, h⟩
    refine ⟨c + u, C.add_mem hc hu,
      fun h => hu0 (add_left_cancel (h.trans (add_zero c).symm)), ?_⟩
    rwa [dist_add_eq_norm_sub, dist_add_eq_norm_sub, sub_self, sub_zero, add_sub_cancel_left]

/-- After translation by the transmitted codeword, decoding error for margin s is
exactly the event that a nonzero codeword lies within distance wt e + s of the noise. -/
theorem memorylessError_qarySymmetric_distanceMarginDecode_eq
    (hp : p ∈ Set.Icc 0 1) (C : Submodule F (ι → F)) {s : ℝ} (hs : 0 ≤ s)
    {c : ι → F} (hc : c ∈ C) :
    memorylessError (qarySymmetric hp) c (distanceMarginDecode C s) (some c) =
      ((PMF.pi fun _ : ι => qaryNoise hp).toOuterMeasure
        {e | ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) ≤ hammingNorm e + s}).toReal := by
  rw [memorylessError_qarySymmetric]
  congr 2
  ext e
  exact distanceMarginDecode_add_ne_some_iff C hs hc e

omit [Fintype F] in
/-- A wrong output for `c + e` must beat the transmitted word by more than `s`. -/
theorem exists_nonzero_hammingNorm_add_lt_of_distanceMarginDecode
    (C : Submodule F (ι → F)) {s : ℝ} (hs : 0 ≤ s) {c : ι → F} (hc : c ∈ C)
    {e : ι → F} (h : ∃ u ≠ c, distanceMarginDecode C s (c + e) = some u) :
    ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) + s < hammingNorm e := by
  obtain ⟨u, huc, hdecode⟩ := h
  obtain ⟨hu, hgap⟩ := (distanceMarginDecode_eq_some_iff hs).mp hdecode
  refine ⟨u - c, C.sub_mem hu hc, sub_ne_zero.mpr huc, ?_⟩
  have h := hgap c hc huc.symm
  rwa [dist_add_eq_norm_sub, dist_add_eq_norm_sub, sub_self, sub_zero] at h

/-- An undetected error for margin s requires a nonzero codeword strictly closer
to the noise than wt e - s. -/
theorem qarySymmetric_toOuterMeasure_distanceMargin_undetected_le
    (hp : p ∈ Set.Icc 0 1) (C : Submodule F (ι → F)) {s : ℝ} (hs : 0 ≤ s)
    {c : ι → F} (hc : c ∈ C) :
    ((PMF.pi (qarySymmetric hp ∘ c)).toOuterMeasure
      {y | ∃ u ≠ c, distanceMarginDecode C s y = some u}).toReal ≤
      ((PMF.pi fun _ : ι => qaryNoise hp).toOuterMeasure
        {e | ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) + s < hammingNorm e}).toReal := by
  rw [qarySymmetric_toOuterMeasure]
  refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_
  exact fun _ => exists_nonzero_hammingNorm_add_lt_of_distanceMarginDecode C hs hc

end Events

section Ensemble

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

open Classical in
private theorem card_codes_meeting_div_le (hn : 0 < n) (hk : k ≤ n) (B : Finset (Fin n → F)) :
    (#{C ∈ linearCodes F n k | ∃ u ∈ C, u ≠ 0 ∧ u ∈ B} : ℝ) /
        #(linearCodes F n k) ≤
      (((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n - 1)) * #B := by
  let q := (Fintype.card F : ℝ)
  have hq : 1 < q := by
    dsimp only [q]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hqn : 0 < q ^ n - 1 := sub_pos.mpr (one_lt_pow₀ hq hn.ne')
  have hqk : 1 ≤ q ^ k := one_le_pow₀ hq.le
  have hcodes : (0 : ℝ) < #(linearCodes F n k) := by
    exact_mod_cast (linearCodes_nonempty (F := F) hk).card_pos
  let Cx (x : Fin n → F) := (linearCodes F n k).filter fun C => x ∈ C
  have hratio (x : Fin n → F) (hx : x ≠ 0) :
      (#(Cx x) : ℝ) = #(linearCodes F n k) * ((q ^ k - 1) / (q ^ n - 1)) := by
    have h := congrArg (fun z : ℕ => (z : ℝ)) (card_filter_linearCodes_containing_mul (k := k) hx)
    have hqkNat : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow _ _ Fintype.card_pos
    have hqnNat : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow _ _ Fintype.card_pos
    push_cast [Nat.cast_sub hqkNat, Nat.cast_sub hqnNat] at h
    rw [← mul_div_assoc]
    apply (eq_div_iff hqn.ne').mpr
    calc
      _ = (q ^ n - 1) * #(Cx x) := mul_comm _ _
      _ = _ := h
  have hsub : {C ∈ linearCodes F n k | ∃ u ∈ C, u ≠ 0 ∧ u ∈ B} ⊆
      (B.erase 0).biUnion Cx := by
    intro C hC
    obtain ⟨hC, u, hu, hu0, huB⟩ := mem_filter.mp hC
    exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hu0, huB⟩, mem_filter.mpr ⟨hC, hu⟩⟩
  have hb := (card_le_card hsub).trans card_biUnion_le
  rw [div_le_iff₀ hcodes]
  calc
    _ ≤ ∑ x ∈ B.erase 0, (#(Cx x) : ℝ) := by exact_mod_cast hb
    _ = (#(B.erase 0) : ℝ) * (#(linearCodes F n k) * ((q ^ k - 1) / (q ^ n - 1))) := by
      rw [sum_congr rfl (fun x hx => hratio x (ne_of_mem_erase hx)), sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hb' : (#(B.erase 0) : ℝ) ≤ #B := by exact_mod_cast card_erase_le
      calc
        _ ≤ (#B : ℝ) * (#(linearCodes F n k) * ((q ^ k - 1) / (q ^ n - 1))) :=
          mul_le_mul_of_nonneg_right hb'
            (mul_nonneg hcodes.le (div_nonneg (sub_nonneg.mpr hqk) hqn.le))
        _ = _ := by ring

open Classical in
/-- For a fixed noise event, average over all linear codes the probability that the noise
lies in the event and within radius `r` of a nonzero codeword. The bound is the event mass
times the ball volume times the incidence probability of one nonzero word. -/
theorem sum_linearCodes_toOuterMeasure_ball_div_le (k : ℕ)
    (μ : PMF (Fin n → F)) (A : Set (Fin n → F)) (r : ℝ) :
    (∑ C ∈ linearCodes F n k, (μ.toOuterMeasure {e ∈ A |
        ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) ≤ r}).toReal) /
        #(linearCodes F n k) ≤
      (μ.toOuterMeasure A).toReal *
        ((((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n - 1)) *
          #{u : Fin n → F | (hammingNorm u : ℝ) ≤ r}) := by
  have hq (j : ℕ) : 0 ≤ (Fintype.card F : ℝ) ^ j - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F)))
  have hrhs := mul_nonneg (ENNReal.toReal_nonneg (a := μ.toOuterMeasure A))
    (mul_nonneg (div_nonneg (hq k) (hq n))
      (Nat.cast_nonneg #{u : Fin n → F | (hammingNorm u : ℝ) ≤ r}))
  by_cases hk : k ≤ n
  swap
  · rwa [linearCodes_eq_empty (F := F) (not_le.mp hk), sum_empty, zero_div]
  rcases n.eq_zero_or_pos with rfl | hn
  · refine (div_le_of_le_mul₀ (Nat.cast_nonneg _) hrhs ?_)
    refine (sum_nonpos fun C _ => ?_).trans (mul_nonneg hrhs (Nat.cast_nonneg _))
    have hz : {e ∈ A | ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) ≤ r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, u, _, hu, _⟩ => hu (Subsingleton.elim u 0)
    have h0 : μ.toOuterMeasure ∅ = 0 := μ.toOuterMeasure.empty
    rw [hz, h0, ENNReal.toReal_zero]
  let K : ℝ := (((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n - 1)) *
    #{u : Fin n → F | (hammingNorm u : ℝ) ≤ r}
  let N := linearCodes F n k
  have hN : (0 : ℝ) < #N := by
    exact_mod_cast (linearCodes_nonempty (F := F) hk).card_pos
  have hcount (e : Fin n → F) :
      (#{C ∈ N | ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) ≤ r} : ℝ) ≤ K * #N := by
    let B : Finset (Fin n → F) := {u | (hammingNorm (e - u) : ℝ) ≤ r}
    have hB : #B = #{u : Fin n → F | (hammingNorm u : ℝ) ≤ r} := by
      refine card_bij' (fun u _ => e - u) (fun u _ => e - u) (fun u hu => ?_)
        (fun u hu => ?_) (fun u _ => sub_sub_cancel e u) (fun u _ => sub_sub_cancel e u)
      · simpa only [B, mem_filter, mem_univ, true_and] using hu
      · simpa only [B, mem_filter, mem_univ, true_and, sub_sub_cancel] using hu
    have h := card_codes_meeting_div_le hn hk B
    rw [hB, div_le_iff₀ hN] at h
    simpa only [B, mem_filter, mem_univ, true_and, K] using h
  rw [div_le_iff₀ hN]
  simp only [PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq]
  rw [sum_comm, mul_assoc, sum_mul]
  refine sum_le_sum fun e _ => ?_
  by_cases he : e ∈ A
  · simp only [he, true_and, ite_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm (μ e).toReal]
    exact mul_le_mul_of_nonneg_right (hcount e) ENNReal.toReal_nonneg
  · simp only [he, false_and, ite_false, sum_const_zero, zero_mul, le_refl]

open Classical in
private theorem sum_linearCodes_toOuterMeasure_light_div_le
    (μ : PMF (Fin n → F))
    (D : Submodule F (Fin n → F) → (Fin n → F) → Prop) (t r : ℝ)
    (hm : 0 < (μ.toOuterMeasure {e | (hammingNorm e : ℝ) ≤ t}).toReal)
    (hD : ∀ C ∈ linearCodes F n k, ∀ e, (hammingNorm e : ℝ) ≤ t → D C e →
      ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) ≤ r) :
    ((∑ C ∈ linearCodes F n k, (μ.toOuterMeasure
      {e | (hammingNorm e : ℝ) ≤ t ∧ D C e}).toReal) / #(linearCodes F n k)) /
        (μ.toOuterMeasure {e | (hammingNorm e : ℝ) ≤ t}).toReal ≤
      (((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n - 1)) *
        #{u : Fin n → F | (hammingNorm u : ℝ) ≤ r} := by
  refine (div_le_iff₀ hm).mpr ?_
  rw [mul_comm _ ((μ.toOuterMeasure {e | (hammingNorm e : ℝ) ≤ t}).toReal)]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun C hC => ?_) (Nat.cast_nonneg _)).trans
    (sum_linearCodes_toOuterMeasure_ball_div_le k μ {e | (hammingNorm e : ℝ) ≤ t} r)
  exact Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ
    (fun e h => ⟨h.1, hD C hC e h.1 h.2⟩)

omit [DecidableEq F] in
private theorem code_incidence_lt (hk : k < n) :
    ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n - 1) <
      (Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ n := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hkn := pow_lt_pow_right₀ hq hk
  rw [div_lt_div_iff₀ (sub_pos.mpr (one_lt_pow₀ hq (Nat.zero_lt_of_lt hk).ne')) (by positivity)]
  nlinarith

open Classical in
/-- **The margin decoder on a noise ball** [Roth2006], Problem 4.31(1) (p. 133).
Conditioned on noise of weight at most `t` and averaged over all linear `[n,k]` codes,
decoding error is strictly less than `q ^ k / q ^ n` times the volume of radius `t+s`.
Undetected error is at most the same factor times the volume of radius `t-s`.
The transmitted word can be any codeword, chosen separately for each code. -/
theorem sum_linearCodes_distanceMargin_light_div_bounds
    (hk : k < n) (μ : PMF (Fin n → F)) {s t : ℝ} (hs : 0 ≤ s)
    (hm : 0 < (μ.toOuterMeasure {e | (hammingNorm e : ℝ) ≤ t}).toReal)
    (c : Submodule F (Fin n → F) → Fin n → F) (hc : ∀ C ∈ linearCodes F n k, c C ∈ C) :
    ((∑ C ∈ linearCodes F n k, (μ.toOuterMeasure {e | (hammingNorm e : ℝ) ≤ t ∧
        distanceMarginDecode C s (c C + e) ≠ some (c C)}).toReal) / #(linearCodes F n k)) /
        (μ.toOuterMeasure {e | (hammingNorm e : ℝ) ≤ t}).toReal <
      ((Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ n) *
        #{u : Fin n → F | (hammingNorm u : ℝ) ≤ t + s} ∧
    ((∑ C ∈ linearCodes F n k, (μ.toOuterMeasure {e | (hammingNorm e : ℝ) ≤ t ∧
        ∃ u ≠ c C, distanceMarginDecode C s (c C + e) = some u}).toReal) / #(linearCodes F n k)) /
        (μ.toOuterMeasure {e | (hammingNorm e : ℝ) ≤ t}).toReal ≤
      ((Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ n) *
        #{u : Fin n → F | (hammingNorm u : ℝ) ≤ t - s} := by
  have ht : 0 ≤ t := by
    by_contra! hneg
    have hempty : {e : Fin n → F | (hammingNorm e : ℝ) ≤ t} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun e he =>
        (not_le_of_gt (hneg.trans_le (Nat.cast_nonneg (hammingNorm e)))) he
    have hz : μ.toOuterMeasure (∅ : Set (Fin n → F)) = 0 := μ.toOuterMeasure.empty
    rw [hempty, hz, ENNReal.toReal_zero] at hm
    exact (lt_irrefl 0) hm
  have hn := Nat.zero_lt_of_lt hk
  constructor
  · refine (sum_linearCodes_toOuterMeasure_light_div_le μ
      (fun C e => distanceMarginDecode C s (c C + e) ≠ some (c C)) t (t + s) hm
      (fun C hC e he h => ?_)).trans_lt (mul_lt_mul_of_pos_right (code_incidence_lt hk) ?_)
    · obtain ⟨u, hu, hu0, hle⟩ := (distanceMarginDecode_add_ne_some_iff C hs (hc C hC) e).mp h
      exact ⟨u, hu, hu0, hle.trans (add_le_add_left he s)⟩
    · refine Nat.cast_pos.mpr (card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
      simpa only [hammingNorm_zero, Nat.cast_zero] using add_nonneg ht hs
  · refine (sum_linearCodes_toOuterMeasure_light_div_le μ
      (fun C e => ∃ u ≠ c C, distanceMarginDecode C s (c C + e) = some u) t (t - s) hm
      (fun C hC e he h => ?_)).trans (mul_le_mul_of_nonneg_right (code_incidence_lt hk).le
        (Nat.cast_nonneg _))
    obtain ⟨u, hu, hu0, hlt⟩ :=
      exists_nonzero_hammingNorm_add_lt_of_distanceMarginDecode C hs (hc C hC) h
    exact ⟨u, hu, hu0, (le_sub_iff_add_le).mpr (hlt.le.trans he)⟩

-- The source noise law satisfies the conditioning hypothesis even at radius zero.
example {p : ℝ} (hp : p ∈ Set.Ico 0 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < ((PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ico_subset_Icc_self hp)).toOuterMeasure
      {e | (hammingNorm e : ℝ) ≤ t}).toReal := by
  let μ := PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ico_subset_Icc_self hp)
  have hzero : ({0} : Set (Fin n → F)) ⊆ {e | (hammingNorm e : ℝ) ≤ t} := by
    rw [Set.singleton_subset_iff]
    simpa only [Set.mem_ofPred_eq, hammingNorm_zero, Nat.cast_zero] using ht
  refine lt_of_lt_of_le ?_ (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hzero)
  rw [PMF.toOuterMeasure_apply_singleton, qaryNoise_mass (Set.Ico_subset_Icc_self hp),
    hammingNorm_zero, pow_zero, one_mul]
  exact pow_pos (sub_pos.mpr hp.2) _

open Classical in
private theorem sum_linearCodes_toOuterMeasure_le_tail_add_ball (hk : k ≤ n)
    (μ : PMF (Fin n → F)) (D : Submodule F (Fin n → F) → (Fin n → F) → Prop) (t r : ℝ)
    (hD : ∀ C ∈ linearCodes F n k, ∀ e, (hammingNorm e : ℝ) ≤ t → D C e →
      ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) ≤ r) :
    (∑ C ∈ linearCodes F n k, (μ.toOuterMeasure {e | D C e}).toReal) /
        #(linearCodes F n k) ≤
      (μ.toOuterMeasure {e | t < (hammingNorm e : ℝ)}).toReal +
        (((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n - 1)) *
          #{u : Fin n → F | (hammingNorm u : ℝ) ≤ r} := by
  let A : Set (Fin n → F) := {e | (hammingNorm e : ℝ) ≤ t}
  let N := linearCodes F n k
  let tail := (μ.toOuterMeasure {e | t < (hammingNorm e : ℝ)}).toReal
  have hN : (0 : ℝ) < #N := by exact_mod_cast (linearCodes_nonempty (F := F) hk).card_pos
  let light (C : Submodule F (Fin n → F)) := (μ.toOuterMeasure {e ∈ A |
    ∃ u ∈ C, u ≠ 0 ∧ (hammingNorm (e - u) : ℝ) ≤ r}).toReal
  have hsplit C (hC : C ∈ N) : (μ.toOuterMeasure {e | D C e}).toReal ≤ tail + light C := by
    simp only [tail, light, PMF.toOuterMeasure_apply_toReal, ← sum_add_distrib,
      Set.mem_ofPred_eq, A]
    refine sum_le_sum fun e _ => ?_
    have he := ENNReal.toReal_nonneg (a := μ e)
    by_cases ht : (hammingNorm e : ℝ) ≤ t
    · simp only [not_lt.mpr ht, ite_false, ht, true_and, zero_add]
      by_cases h : D C e
      · rw [ite_eq_left h, ite_eq_left (hD C hC e ht h)]
      · rw [ite_eq_right h]
        split_ifs <;> first | exact he | rfl
    · simp only [lt_of_not_ge ht, ite_true, ht, false_and, ite_false, add_zero]
      split_ifs <;> first | exact he | rfl
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hK : 0 ≤ (((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n - 1)) *
      #{u : Fin n → F | (hammingNorm u : ℝ) ≤ r} :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (one_le_pow₀ hq.le))
      (sub_nonneg.mpr (one_le_pow₀ hq.le))) (Nat.cast_nonneg _)
  calc
    _ ≤ (∑ C ∈ N, (tail + light C)) / #N := div_le_div_of_nonneg_right (sum_le_sum hsplit) hN.le
    _ = tail + (∑ C ∈ N, light C) / #N := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hN.ne']
    _ ≤ _ := by
      gcongr
      exact (sum_linearCodes_toOuterMeasure_ball_div_le k μ A r).trans
        (mul_le_of_le_one_left hK (Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ A))

open Classical in
private theorem card_hammingNorm_real_le_exp (hn : 0 < n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    (#{u : Fin n → F | (hammingNorm u : ℝ) ≤ α * n} : ℝ) ≤
      Real.exp (n * Real.qaryEntropy (Fintype.card F) α) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnonneg : 0 ≤ α * (n : ℝ) := mul_nonneg hα0 (Nat.cast_nonneg _)
  have hfloor : (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ α * n := Nat.floor_le hnonneg
  have heq : ({u : Fin n → F | (hammingNorm u : ℝ) ≤ α * n} : Finset (Fin n → F)) =
      ({u : Fin n → F | hammingDist (0 : Fin n → F) u ≤ ⌊α * (n : ℝ)⌋₊} :
        Finset (Fin n → F)) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, hammingDist_zero_left,
      Nat.le_floor_iff hnonneg]
  rw [heq]
  have h := card_filter_hammingDist_le_le_exp_mul_qaryEntropy (β := fun _ : Fin n => F)
    (fun _ => rfl) (0 : Fin n → F) (r := ⌊α * (n : ℝ)⌋₊) hα
  simpa only [Fintype.card_fin] using h (by simpa only [Fintype.card_fin] using hfloor)

open Real in
omit [DecidableEq F] in
private theorem codeBallTerm_eq {R α : ℝ} (hkR : (k : ℝ) = R * n) :
    ((Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ n) *
      exp (n * qaryEntropy (Fintype.card F) α) =
      exp (n * (qaryEntropy (Fintype.card F) α - (1 - R) * log (Fintype.card F))) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [show (n : ℝ) * (qaryEntropy (Fintype.card F) α - (1 - R) * log (Fintype.card F)) =
    (k * log (Fintype.card F) - n * log (Fintype.card F)) +
      n * qaryEntropy (Fintype.card F) α from by
        rw [hkR]
        ring,
    exp_add, exp_sub]
  simp only [exp_natCast_mul, exp_log hq]

open Real in
private theorem qaryNoise_tail_bound {p θ : ℝ} (hn : 0 < n)
    (hp : p ∈ Set.Ioo 0 1) (hpθ : p ≤ θ) :
    ((PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ioo_subset_Icc_self hp)).toOuterMeasure
      {e | θ * n < (hammingNorm e : ℝ)}).toReal ≤
      if θ ≤ 1 then exp (-(n * binaryKL θ p)) else 0 := by
  let μ := PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ioo_subset_Icc_self hp)
  by_cases hθ : θ ≤ 1
  · rw [ite_eq_left hθ]
    exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ
      (show {e : Fin n → F | θ * n < (hammingNorm e : ℝ)} ⊆
        {e | θ * Fintype.card (Fin n) ≤ (hammingNorm e : ℝ)} from
        fun e (he : θ * n < _) => by
          simpa only [Fintype.card_fin, Set.mem_ofPred_eq] using he.le)).trans
      (by simpa only [Fintype.card_fin] using (qaryNoise_le_hammingNorm_le_exp
        (ι := Fin n) (F := F) (Set.Ioo_subset_Icc_self hp) hp.1 hpθ hθ))
  · rw [ite_eq_right hθ]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hset : {e : Fin n → F | θ * n < (hammingNorm e : ℝ)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun e (he : θ * n < (hammingNorm e : ℝ)) => ?_
      have hb : (hammingNorm e : ℝ) ≤ n := by
        exact_mod_cast (Fintype.card_fin n ▸ hammingNorm_le_card_fintype (x := e))
      exact (not_lt_of_ge hb) ((lt_mul_of_one_lt_left hnR (lt_of_not_ge hθ)).trans he)
    rw [hset, MeasureTheory.measure_empty, ENNReal.toReal_zero]

open Real Classical in
private theorem distanceMargin_ball_factor_lt (hk : k < n) {R α : ℝ}
    (hkR : (k : ℝ) = R * n) (hα0 : 0 ≤ α) (hα : α ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    (((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) ^ n - 1)) *
      #{u : Fin n → F | (hammingNorm u : ℝ) ≤ α * n} <
      exp (n * (qaryEntropy (Fintype.card F) α - (1 - R) * log (Fintype.card F))) := by
  have hn := Nat.zero_lt_of_lt hk
  have hV : (0 : ℝ) < #{u : Fin n → F | (hammingNorm u : ℝ) ≤ α * n} := by
    refine Nat.cast_pos.mpr (card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    simpa only [hammingNorm_zero, Nat.cast_zero] using mul_nonneg hα0 (Nat.cast_nonneg (α := ℝ) n)
  rw [← codeBallTerm_eq hkR]
  exact (mul_lt_mul_of_pos_right (code_incidence_lt hk) hV).trans_le
    (mul_le_mul_of_nonneg_left (card_hammingNorm_real_le_exp hn hα0 hα) (by positivity))

open Real Classical in
/-- The entropy plus tail decoding-error bound [Roth2006], Problem 4.31(2), p. 133. -/
theorem sum_linearCodes_distanceMargin_error_div_lt (hk : k < n)
    {p R s θ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hkR : (k : ℝ) = R * n) (hs : 0 ≤ s)
    (hθ : θ ∈ Set.Icc p (1 - 1 / (Fintype.card F : ℝ) - s / n))
    (c : Submodule F (Fin n → F) → Fin n → F) (hc : ∀ C ∈ linearCodes F n k, c C ∈ C) :
    (∑ C ∈ linearCodes F n k,
      ((PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ioo_subset_Icc_self hp)).toOuterMeasure
        {e | distanceMarginDecode C s (c C + e) ≠ some (c C)}).toReal) / #(linearCodes F n k) <
      exp (n * (qaryEntropy (Fintype.card F) (θ + s / n) - (1 - R) * log (Fintype.card F))) +
        exp (-(n * binaryKL θ p)) := by
  let μ := PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ioo_subset_Icc_self hp)
  have hn := Nat.zero_lt_of_lt hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ : 0 ≤ s / (n : ℝ) := div_nonneg hs hnR.le
  have hθ1 : θ ≤ 1 := by linarith [hθ.2, show 0 ≤ 1 / (Fintype.card F : ℝ) by positivity]
  have hb := sum_linearCodes_toOuterMeasure_le_tail_add_ball hk.le μ
    (fun C e => distanceMarginDecode C s (c C + e) ≠ some (c C))
    (θ * n) ((θ + s / n) * n) (fun C hC e he h => by
      obtain ⟨u, hu, hu0, huwt⟩ := (distanceMarginDecode_add_ne_some_iff C hs (hc C hC) e).mp h
      rw [add_mul, div_mul_cancel₀ _ hnR.ne']
      exact ⟨u, hu, hu0, huwt.trans (add_le_add_left he s)⟩)
  have ht := qaryNoise_tail_bound (F := F) hn hp hθ.1
  rw [ite_eq_left hθ1] at ht
  have hball := distanceMargin_ball_factor_lt (F := F) hk hkR
    (show 0 ≤ θ + s / (n : ℝ) by linarith [hp.1, hθ.1])
    (show θ + s / (n : ℝ) ≤ 1 - 1 / (Fintype.card F : ℝ) by linarith [hθ.2])
  linarith [hb, hball, ht]

open Real Classical in
/-- The entropy plus tail undetected-error bound [Roth2006], Problem 4.31(2), p. 133.
The ball term is zero for negative radii and the tail is zero beyond the maximum noise weight. -/
theorem sum_linearCodes_distanceMargin_undetected_div_le (hk : k < n)
    {p R s θ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hkR : (k : ℝ) = R * n) (hs : 0 ≤ s)
    (hθ : θ ∈ Set.Icc p (1 - 1 / (Fintype.card F : ℝ) + s / n))
    (c : Submodule F (Fin n → F) → Fin n → F) (hc : ∀ C ∈ linearCodes F n k, c C ∈ C) :
    (∑ C ∈ linearCodes F n k,
      ((PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ioo_subset_Icc_self hp)).toOuterMeasure
        {e | ∃ u ≠ c C, distanceMarginDecode C s (c C + e) = some u}).toReal) /
        #(linearCodes F n k) ≤
      (if 0 ≤ θ - s / n then exp (n * (qaryEntropy (Fintype.card F) (θ - s / n) -
        (1 - R) * log (Fintype.card F))) else 0) +
      (if θ ≤ 1 then exp (-(n * binaryKL θ p)) else 0) := by
  let μ := PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ioo_subset_Icc_self hp)
  have hn := Nat.zero_lt_of_lt hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := sum_linearCodes_toOuterMeasure_le_tail_add_ball hk.le μ
    (fun C e => ∃ u ≠ c C, distanceMarginDecode C s (c C + e) = some u)
    (θ * n) ((θ - s / n) * n) (fun C hC e he h => by
      obtain ⟨u, hu, hu0, huwt⟩ :=
        exists_nonzero_hammingNorm_add_lt_of_distanceMarginDecode C hs (hc C hC) h
      rw [sub_mul, div_mul_cancel₀ _ hnR.ne']
      exact ⟨u, hu, hu0, (le_sub_iff_add_le).mpr (huwt.le.trans he)⟩)
  have ht := qaryNoise_tail_bound (F := F) hn hp hθ.1
  by_cases hα : 0 ≤ θ - s / (n : ℝ)
  · rw [ite_eq_left hα]
    have hball := distanceMargin_ball_factor_lt (F := F) hk hkR hα
      (show θ - s / (n : ℝ) ≤ 1 - 1 / (Fintype.card F : ℝ) by linarith [hθ.2])
    linarith [hb, hball, ht]
  · rw [ite_eq_right hα]
    have hvol : ({u : Fin n → F | (hammingNorm u : ℝ) ≤ (θ - s / n) * n} :
        Finset (Fin n → F)) = ∅ := by
      refine filter_false_of_mem fun u _ hu => ?_
      have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hα) hnR
      exact (not_lt_of_ge (Nat.cast_nonneg (α := ℝ) _)) (hu.trans_lt hneg)
    rw [hvol, card_empty, Nat.cast_zero, mul_zero, add_zero] at hb
    simpa only [zero_add] using hb.trans ht

end Ensemble

section Slopes

open Real Set

private theorem comparisonSlopes_pos {q : ℕ} {p θ : ℝ} (hq : 2 ≤ q) (hp0 : 0 < p)
    (hθ : θ ∈ Set.Ioo p (1 - 1 / (q : ℝ))) :
    0 < deriv (qaryEntropy q) θ ∧ 0 < deriv (fun z => binaryKL z p) θ := by
  have ha : (1 - 1 / (q : ℝ)) < 1 := sub_lt_self _ (by positivity)
  have hθ0 := hp0.trans hθ.1
  have hθ1 := hθ.2.trans ha
  have hp1 := hθ.1.trans hθ1
  constructor
  · rw [deriv_qaryEntropy hθ0.ne' hθ1.ne]
    exact (qaryInnerExponent_slope hq ⟨hθ0, hθ.2⟩).1
  · rw [(hasDerivAt_binaryKL_left hθ0 hθ1 hp0 hp1).deriv]
    apply sub_pos.mpr
    apply log_lt_log (div_pos (sub_pos.mpr hθ1) (sub_pos.mpr hp1))
    rw [div_lt_div_iff₀ (sub_pos.mpr hp1) hp0]
    nlinarith [hθ.1]

/-- The comparison point of the symmetric-channel random-coding exponent has positive
entropy and divergence slopes. At that point the entropy gap and divergence both
equal the exponent multiplied by `log q` [Roth2006], Problem 4.31(4), p. 134. -/
theorem qaryInnerExponent_exists_positive_slopes {q : ℕ} {p R : ℝ} (hq : 2 ≤ q)
    (hp : p ∈ Set.Ioo 0 (1 - 1 / q : ℝ)) (hR : R ∈ Set.Ico 0 (1 - qaryEntropy q p / log q)) :
    ∃ θ ∈ Set.Ioo p (1 - 1 / q : ℝ),
      θ * (log (q - 1 : ℝ) + log (1 - p) - log p) = log (1 - p) + (1 - R) * log q ∧
      0 < deriv (qaryEntropy q) θ ∧ 0 < deriv (fun z => binaryKL z p) θ ∧
      qaryInnerExponent q p R * log q = (1 - R) * log q - qaryEntropy q θ ∧
      qaryInnerExponent q p R * log q = binaryKL θ p := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have ha : (1 - 1 / (q : ℝ)) < 1 := sub_lt_self _ (by positivity)
  have hp1 : p < 1 := hp.2.trans ha
  obtain ⟨-, θ, hθ, hθeq, hE⟩ := qaryInnerExponent_spec hq hp hR
  have hθ0 := hp.1.trans hθ.1
  have hθ1 := hθ.2.trans ha
  obtain ⟨hA, hB⟩ := comparisonSlopes_pos hq hp.1 hθ
  have hbase : qaryInnerExponent q p R * log q = (1 - R) * log q - qaryEntropy q θ := by
    rw [hE]
    field_simp [(log_pos hqR).ne']
    ring
  refine ⟨θ, hθ, hθeq, hA, hB, hbase, ?_⟩
  have hkl := binaryKL_eq_neg_binEntropy_sub (q := θ) hp.1 hp1
  rw [hbase, qaryEntropy_eq q hθ0.le hθ1.le]
  linarith [hkl, hθeq]

/-- An upper tangent also bounds the graph at the point of contact. -/
private theorem tangent_le_of_lt {f : ℝ → ℝ} {θ a x : ℝ}
    (h : x ≠ θ → f x < f θ + a * (x - θ)) : f x ≤ f θ + a * (x - θ) := by
  by_cases hx : x = θ
  · simp only [hx, sub_self, mul_zero, add_zero, le_refl]
  · exact (h hx).le

/-- At the comparison point the ball exponent has intercept `-E` and entropy slope. -/
private theorem ball_exponent_tangent {q : ℕ} {R θ E x : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hE : E = (1 - R) * log q - qaryEntropy q θ) (hx : x ∈ Set.Icc 0 1) :
    qaryEntropy q x - (1 - R) * log q ≤ -E + deriv (qaryEntropy q) θ * (x - θ) ∧
    (x ≠ θ → qaryEntropy q x - (1 - R) * log q < -E + deriv (qaryEntropy q) θ * (x - θ)) := by
  have h := qaryEntropy_lt_tangent (q := q) hθ hx
  exact ⟨by linarith [tangent_le_of_lt h], fun hne => by linarith [h hne]⟩

/-- The negative tail exponent has the same intercept and negative divergence slope. -/
private theorem tail_exponent_tangent {p θ E x : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hθ : θ ∈ Set.Ioo 0 1) (hE : E = binaryKL θ p) (hx : x ∈ Set.Icc 0 1) :
    -binaryKL x p ≤ -E - deriv (fun z => binaryKL z p) θ * (x - θ) ∧
    (x ≠ θ → -binaryKL x p < -E - deriv (fun z => binaryKL z p) θ * (x - θ)) := by
  have h (hne : x ≠ θ) :
      -binaryKL x p < -binaryKL θ p + (-deriv (fun z => binaryKL z p) θ) * (x - θ) := by
    linarith [binaryKL_tangent_lt hp hθ hx hne]
  exact ⟨by linarith [tangent_le_of_lt (f := fun z => -binaryKL z p) h],
    fun hne => by linarith [h hne]⟩

/-- Each exponential cutoff term can be compared with its first-order bound before scaling
by the block length. -/
private theorem exp_mul_bound {n x y : ℝ} (hn : 0 < n) :
    (exp (n * x) ≤ exp (n * y) ↔ x ≤ y) ∧ (exp (n * x) < exp (n * y) ↔ x < y) :=
  ⟨exp_le_exp.trans (mul_le_mul_iff_right₀ hn), exp_lt_exp.trans (mul_lt_mul_iff_right₀ hn)⟩

private theorem nonneg_margin_of_balanced_shifts {n s δ τ : ℝ} (hn : 0 < n)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hsum : δ + τ = s / n) : 0 ≤ s := by
  have h : 0 ≤ s / n := hsum ▸ add_nonneg hδ hτ
  simpa only [zero_mul] using (le_div_iff₀ hn).mp h

open Classical in
/-- At a prescribed comparison point, balancing the entropy and divergence shifts gives the
averaged decoding-error bound of [Roth2006], Problem 4.31(5), p. 134. Each shift incurs the same
first-order cost `L` over the block, and the bound holds even when the cutoff leaves its range. -/
theorem sum_linearCodes_distanceMargin_error_div_lt_of_balanced
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ} (hk : k < n)
    {p R s θ E δ τ L : ℝ} (hp : p ∈ Set.Ioo 0 1) (hkR : (k : ℝ) = R * n)
    (hθ : θ ∈ Set.Ioo p (1 - 1 / (Fintype.card F : ℝ))) (hδ0 : 0 ≤ δ)
    (hsum : δ + τ = s / n)
    (hE : E = (1 - R) * log (Fintype.card F) - qaryEntropy (Fintype.card F) θ)
    (hD : E = binaryKL θ p)
    (hτ : n * (deriv (qaryEntropy (Fintype.card F)) θ * τ) = L)
    (hδ : n * (deriv (fun z => binaryKL z p) θ * δ) = L)
    (c : Submodule F (Fin n → F) → Fin n → F) (hc : ∀ C ∈ linearCodes F n k, c C ∈ C) :
    (∑ C ∈ linearCodes F n k,
      ((PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ioo_subset_Icc_self hp)).toOuterMeasure
        {e | distanceMarginDecode C s (c C + e) ≠ some (c C)}).toReal) / #(linearCodes F n k) <
      2 * exp (-(n * E) + L) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hk
  obtain ⟨hA, hB⟩ := comparisonSlopes_pos hq hp.1 hθ
  have hτ0 : 0 ≤ τ := (mul_nonneg_iff_of_pos_left hA).mp
    ((mul_nonneg_iff_of_pos_left hn).mp (hτ.trans hδ.symm ▸ by positivity))
  have hs := nonneg_margin_of_balanced_shifts hn hδ0 hτ0 hsum
  let a : ℝ := 1 - 1 / q
  have ha : a < 1 := sub_lt_self _ (by positivity)
  have hθI : θ ∈ Set.Ioo 0 1 := ⟨hp.1.trans hθ.1, hθ.2.trans ha⟩
  by_cases hcut : p ≤ θ - δ ∧ θ + τ ≤ a
  · have hcut' : θ - δ ∈ Set.Icc p (1 - 1 / (q : ℝ) - s / n) :=
      ⟨hcut.1, by
        change θ - δ ≤ a - s / n
        linarith [hcut.2]⟩
    have hb := sum_linearCodes_distanceMargin_error_div_lt hk hp hkR hs hcut' c hc
    rw [show θ - δ + s / (n : ℝ) = θ + τ by linarith] at hb
    refine hb.trans_le ?_
    have hx : θ + τ ∈ Set.Icc 0 1 := ⟨by linarith [hθI.1], hcut.2.trans ha.le⟩
    have hy : θ - δ ∈ Set.Icc 0 1 := ⟨hp.1.le.trans hcut.1, by linarith [hθI.2]⟩
    rw [two_mul]
    apply add_le_add
    · rw [← hτ, ← mul_neg, ← mul_add, (exp_mul_bound hn).1]
      linarith [(ball_exponent_tangent hθI hE hx).1]
    · rw [← hδ, ← mul_neg (a := (n : ℝ)), ← mul_neg (a := (n : ℝ)), ← mul_add,
        (exp_mul_bound hn).1]
      linarith [(tail_exponent_tangent hp hθI hD hy).1]
  · refine lt_of_le_of_lt ?_ (show (1 : ℝ) < 2 * exp (-(n * E) + L) from ?_)
    · have hN : (0 : ℝ) < #(linearCodes F n k) := by
        exact_mod_cast (linearCodes_nonempty (F := F) hk.le).card_pos
      apply (div_le_iff₀ hN).mpr
      rw [one_mul, card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      exact sum_le_sum fun C _ => Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
    have hb : 1 ≤ exp (-(n * E) + L) := by
      apply Real.one_le_exp
      push Not at hcut
      by_cases hlo : p ≤ θ - δ
      · have haI : a ∈ Set.Icc 0 1 := ⟨(hp.1.trans (hθ.1.trans hθ.2)).le, ha.le⟩
        have hH := (ball_exponent_tangent hθI hE haI).1
        rw [qaryEntropy_one_sub_one_div hq] at hH
        have hgap := mul_le_mul_of_nonneg_left (show a - θ ≤ τ by linarith [hcut hlo]) hA.le
        have hlog : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
        have hR : 0 ≤ R := nonneg_of_mul_nonneg_left (hkR ▸ Nat.cast_nonneg k) hn
        rw [← hτ, ← mul_neg, ← mul_add]
        exact mul_nonneg hn.le (by linarith [hH, hgap, mul_nonneg hR hlog])
      · have hP := (tail_exponent_tangent hp hθI hD (Set.Ioo_subset_Icc_self hp)).1
        rw [binaryKL_self] at hP
        have hgap := mul_le_mul_of_nonneg_left (show θ - p ≤ δ by linarith [lt_of_not_ge hlo]) hB.le
        rw [← hδ, ← mul_neg, ← mul_add]
        exact mul_nonneg hn.le (by linarith [hP, hgap])
    linarith

open Classical in
/-- At a prescribed comparison point with positive balanced shifts, the averaged undetected
error satisfies the strict bound of [Roth2006], Problem 4.31(5), p. 134. There is no need
for either shifted entropy argument to stay within the support of its term. -/
theorem sum_linearCodes_distanceMargin_undetected_div_lt_of_balanced
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ} (hk : k < n)
    {p R s θ E δ τ L : ℝ} (hp : p ∈ Set.Ioo 0 1) (hkR : (k : ℝ) = R * n)
    (hθ : θ ∈ Set.Ioo p (1 - 1 / (Fintype.card F : ℝ))) (hδ0 : 0 < δ)
    (hsum : δ + τ = s / n)
    (hE : E = (1 - R) * log (Fintype.card F) - qaryEntropy (Fintype.card F) θ)
    (hD : E = binaryKL θ p)
    (hτ : n * (deriv (qaryEntropy (Fintype.card F)) θ * τ) = L)
    (hδ : n * (deriv (fun z => binaryKL z p) θ * δ) = L)
    (c : Submodule F (Fin n → F) → Fin n → F) (hc : ∀ C ∈ linearCodes F n k, c C ∈ C) :
    (∑ C ∈ linearCodes F n k,
      ((PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ioo_subset_Icc_self hp)).toOuterMeasure
        {e | ∃ u ≠ c C, distanceMarginDecode C s (c C + e) = some u}).toReal) /
        #(linearCodes F n k) < 2 * exp (-(n * E) - L) := by
  set q := Fintype.card F
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hk
  obtain ⟨hA, hB⟩ := comparisonSlopes_pos Fintype.one_lt_card hp.1 hθ
  have hτ0 : 0 < τ := (mul_pos_iff_of_pos_left hA).mp
    ((mul_pos_iff_of_pos_left hn).mp (hτ.trans hδ.symm ▸ by positivity))
  have hs := nonneg_margin_of_balanced_shifts hn hδ0.le hτ0.le hsum
  have ha : (1 - 1 / (q : ℝ)) < 1 := sub_lt_self _ (by positivity)
  have hθI : θ ∈ Set.Ioo 0 1 := ⟨hp.1.trans hθ.1, hθ.2.trans ha⟩
  have hcut : θ + δ ∈ Set.Icc p (1 - 1 / (q : ℝ) + s / n) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hb := sum_linearCodes_distanceMargin_undetected_div_le hk hp hkR hs hcut c hc
  rw [show θ + δ - s / (n : ℝ) = θ - τ by linarith] at hb
  refine hb.trans_lt ?_
  rw [two_mul]
  apply add_lt_add
  · split_ifs with h0
    · have hx : θ - τ ∈ Set.Icc 0 1 := ⟨h0, by linarith [hθI.2]⟩
      rw [← hτ, ← mul_neg, ← mul_sub, (exp_mul_bound hn).2]
      linarith [(ball_exponent_tangent hθI hE hx).2 (by linarith : θ - τ ≠ θ)]
    · positivity
  · split_ifs with h1
    · have hy : θ + δ ∈ Set.Icc 0 1 := ⟨by linarith [hθI.1], h1⟩
      rw [← hδ, ← mul_neg (a := (n : ℝ)), ← mul_neg (a := (n : ℝ)), ← mul_sub,
        (exp_mul_bound hn).2]
      linarith [(tail_exponent_tangent hp hθI hD hy).2 (by linarith : θ + δ ≠ θ)]
    · positivity

open Classical in
/-- **Shannon coding with error detection** [Roth2006], Problem 4.31(5–6) (p. 134).
At fixed rate below capacity, a positive constant `γ` controls the trade-off. Relative to
twice the Shannon random-coding bound, margin `s` multiplies the averaged error bound by
`exp (γ*s)` and the averaged misdetection bound by `exp (-γ*s)`. The rates of the two
changes are equal, and the trade-off factor ranges over `[1,∞)`. The transmitted word may
be chosen separately for each code. -/
theorem sum_linearCodes_distanceMargin_tradeoff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p R : ℝ}
    (hp : p ∈ Set.Ioo 0 (1 - 1 / (Fintype.card F : ℝ)))
    (hR : R ∈ Set.Ico 0 (1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))) :
    let q := Fintype.card F
    let hpI : p ∈ Set.Icc 0 1 :=
      Set.Ioo_subset_Icc_self ⟨hp.1, hp.2.trans (sub_lt_self _ (by positivity))⟩
    let μ (n : ℕ) := PMF.pi fun _ : Fin n => qaryNoise (F := F) hpI
    ∃ θ ∈ Set.Ioo p (1 - 1 / (q : ℝ)),
      θ * (log (q - 1 : ℝ) + log (1 - p) - log p) = log (1 - p) + (1 - R) * log q ∧
      qaryInnerExponent q p R * log q = (1 - R) * log q - qaryEntropy q θ ∧
      qaryInnerExponent q p R * log q = binaryKL θ p ∧
      ∃ γ > 0,
      γ = deriv (qaryEntropy (Fintype.card F)) θ * deriv (fun z => binaryKL z p) θ /
        (deriv (qaryEntropy (Fintype.card F)) θ + deriv (fun z => binaryKL z p) θ) ∧
      Set.MapsTo (fun s => exp (γ * s)) (Set.Ici 0) (Set.Ici 1) ∧
      Set.SurjOn (fun s => exp (γ * s)) (Set.Ici 0) (Set.Ici 1) ∧
      ∀ (k n : ℕ), k < n → (k : ℝ) = R * n → ∀ s : ℝ, 0 ≤ s →
      ∀ c : Submodule F (Fin n → F) → Fin n → F, (∀ C ∈ linearCodes F n k, c C ∈ C) →
      (∑ C ∈ linearCodes F n k, ((μ n).toOuterMeasure
        {e | distanceMarginDecode C s (c C + e) ≠ some (c C)}).toReal) / #(linearCodes F n k) <
        2 * exp (-(n * qaryInnerExponent (Fintype.card F) p R * log (Fintype.card F))) *
          exp (γ * s) ∧
      (∑ C ∈ linearCodes F n k, ((μ n).toOuterMeasure
        {e | ∃ u ≠ c C, distanceMarginDecode C s (c C + e) = some u}).toReal) /
        #(linearCodes F n k) <
        2 * exp (-(n * qaryInnerExponent (Fintype.card F) p R * log (Fintype.card F))) /
          exp (γ * s) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpI : p ∈ Set.Ioo 0 1 := ⟨hp.1, hp.2.trans (sub_lt_self _ (by positivity))⟩
  obtain ⟨θ, hθ, hθeq, hA, hB, hE, hD⟩ := qaryInnerExponent_exists_positive_slopes hq hp hR
  let A := deriv (qaryEntropy q) θ
  let B := deriv (fun z => binaryKL z p) θ
  let γ := A * B / (A + B)
  have hAB : 0 < A + B := add_pos hA hB
  have hγ : 0 < γ := div_pos (mul_pos hA hB) hAB
  let E := qaryInnerExponent q p R * log (q : ℝ)
  refine ⟨θ, hθ, hθeq, hE, hD, γ, hγ, rfl, ?_, ?_, ?_⟩
  · intro s hs
    exact Real.one_le_exp (mul_nonneg hγ.le hs)
  · intro x hx
    refine ⟨log x / γ, div_nonneg (log_nonneg hx) hγ.le, ?_⟩
    change exp (γ * (log x / γ)) = x
    rw [mul_comm γ, div_mul_cancel₀ _ hγ.ne', exp_log (zero_lt_one.trans_le hx)]
  intro k n hk hkR s hs c hc
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hk
  let σ := s / (n : ℝ)
  let δ := A * σ / (A + B)
  let τ := B * σ / (A + B)
  have hσ : 0 ≤ σ := div_nonneg hs hn.le
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg hA.le hσ) hAB.le
  have hsum : δ + τ = σ := by
    dsimp only [δ, τ]
    field_simp [hAB.ne']
  have hδval : (n : ℝ) * (B * δ) = γ * s := by
    dsimp only [δ, σ, γ]
    field_simp [hn.ne', hAB.ne']
  have hτval : (n : ℝ) * (A * τ) = γ * s := by
    dsimp only [τ, σ, γ]
    field_simp [hn.ne', hAB.ne']
  let N := linearCodes F n k
  have hN : (0 : ℝ) < #N := by exact_mod_cast (linearCodes_nonempty (F := F) hk.le).card_pos
  let μ := PMF.pi fun _ : Fin n => qaryNoise (F := F) (Set.Ioo_subset_Icc_self hpI)
  let err := (∑ C ∈ N, (μ.toOuterMeasure
    {e | distanceMarginDecode C s (c C + e) ≠ some (c C)}).toReal) / #N
  let mis := (∑ C ∈ N, (μ.toOuterMeasure
    {e | ∃ u ≠ c C, distanceMarginDecode C s (c C + e) = some u}).toReal) / #N
  rw [mul_assoc, ← exp_add, mul_div_assoc, ← exp_sub]
  simp only [mul_assoc]
  change err < 2 * exp (-((n : ℝ) * E) + γ * s) ∧ mis < 2 * exp (-((n : ℝ) * E) - γ * s)
  have herr : err < 2 * exp (-((n : ℝ) * E) + γ * s) :=
    sum_linearCodes_distanceMargin_error_div_lt_of_balanced hk hpI hkR hθ hδ
      hsum hE hD hτval hδval c hc
  refine ⟨herr, ?_⟩
  rcases hs.eq_or_lt with hs0 | hs'
  · have hm : mis ≤ err := div_le_div_of_nonneg_right (sum_le_sum fun C _ =>
      Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ (fun _ ⟨u, huc, hdec⟩ he =>
        huc (Option.some.inj (hdec.symm.trans he)))) hN.le
    simpa only [← hs0, mul_zero, add_zero, sub_zero] using
      hm.trans_lt (by simpa only [← hs0, mul_zero, add_zero] using herr)
  have hσ' : 0 < σ := div_pos hs' hn
  have hδ' : 0 < δ := div_pos (mul_pos hA hσ') hAB
  exact sum_linearCodes_distanceMargin_undetected_div_lt_of_balanced hk hpI hkR hθ
    hδ' hsum hE hD hτval hδval c hc

end Slopes

end Cslib.Code
