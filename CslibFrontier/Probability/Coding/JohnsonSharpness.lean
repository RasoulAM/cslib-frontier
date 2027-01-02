/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.SymmetricChannel
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Split

/-!
# Random constant-weight bounds near the Johnson bound

The difference of two independent symmetric noises has a symmetric law with a
different crossover probability. The two resulting weight tails control the
probability that a random collection of codewords violates its weight or
distance bound.
-/

public section

namespace Cslib.Code

open Finset Cslib.Probability Real

variable {F : Type*} [Fintype F] [DecidableEq F] [AddCommGroup F] [Nontrivial F]
  {p : ℝ}

private theorem qaryNoise_difference_crossover_lt_one (q : ℕ) (hq : 2 ≤ q) (p : ℝ) :
    2 * p - (q : ℝ) / (q - 1) * p ^ 2 < 1 := by
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hq1 : 0 < (q - 1 : ℝ) := by linarith
  have hs : 0 ≤ (q : ℝ) / (q - 1) * (p - ((q : ℝ) - 1) / q) ^ 2 :=
    mul_nonneg (div_nonneg hq0.le hq1.le) (sq_nonneg _)
  have heq : (q : ℝ) / (q - 1) * (p - ((q : ℝ) - 1) / q) ^ 2 =
      1 - 1 / q - (2 * p - (q : ℝ) / (q - 1) * p ^ 2) := by
    field_simp
    ring
  linarith only [hs, heq, one_div_pos.mpr hq0]

/-- The crossover probability of the difference of two independent symmetric noises is
`2p - q/(q-1) * p^2`, which belongs to `[0,1]`. -/
theorem qaryNoise_difference_crossover_mem (q : ℕ) (hq : 2 ≤ q) (hp : p ∈ Set.Icc 0 1) :
    2 * p - (q : ℝ) / (q - 1) * p ^ 2 ∈ Set.Icc 0 1 := by
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q - 1 : ℝ) := by linarith
  have hq2 : (q : ℝ) / (q - 1) ≤ 2 := (div_le_iff₀ hq0).mpr (by linarith)
  constructor
  · have h := mul_le_mul_of_nonneg_right hq2 (sq_nonneg p)
    have hp2 := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    linarith
  · exact (qaryNoise_difference_crossover_lt_one q hq p).le

/-- Subtracting two independent q-ary symmetric noises gives symmetric noise at the
induced crossover, Roth's Problem 4.30(1), p. 132. -/
theorem qaryNoise_bind_map_sub (hp : p ∈ Set.Icc 0 1) :
    (qaryNoise (F := F) hp).bind (fun x => (qaryNoise hp).map (fun y => x - y)) =
      qaryNoise (qaryNoise_difference_crossover_mem (Fintype.card F) Fintype.one_lt_card hp) := by
  classical
  let q := Fintype.card F
  let crossover := 2 * p - (q : ℝ) / (q - 1) * p ^ 2
  let a := p / ((q : ℝ) - 1)
  let u := qaryNoise (F := F) hp
  let hp' : crossover ∈ Set.Icc 0 1 := qaryNoise_difference_crossover_mem q Fintype.one_lt_card hp
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hu (x : F) : (u x).toReal = if x ≠ 0 then a else 1 - p :=
    qaryNoise_apply_toReal hp x
  ext z
  have hpmf (x : F) : ((u.map (fun y => x - y)) z).toReal =
      if x = z then 1 - p else a := by
    let e : F ≃ F := ⟨(x - ·), (x - ·), fun y => sub_sub_cancel _ _,
      fun y => sub_sub_cancel _ _⟩
    change ((u.map e) z).toReal = _
    rw [PMF.map_equiv_apply]
    change (qaryNoise hp (x - z)).toReal = _
    rw [qaryNoise_apply_toReal]
    simp only [ne_eq, sub_eq_zero]
    by_cases h : x = z <;> simp [h, a, q]
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  change ((u.bind fun x => u.map (fun y => x - y)) z).toReal = (qaryNoise hp' z).toReal
  rw [PMF.bind_apply_toReal, qaryNoise_apply_toReal]
  by_cases hz : z = 0
  · subst z
    simp only [ne_eq, not_true_eq_false, ite_false]
    rw [← sum_erase_add _ _ (mem_univ (0 : F))]
    have hsum : ∑ x ∈ univ.erase (0 : F), (u x).toReal * ((u.map (fun y => x - y)) 0).toReal =
        (q - 1 : ℕ) * (a * a) := by
      rw [sum_congr rfl (fun x hx => by
        have h := ne_of_mem_erase hx
        rw [hpmf, ite_eq_right h, hu, ite_eq_left h]),
        sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    rw [hsum, hpmf, ite_eq_left rfl]
    simp only [u, qaryNoise_apply_toReal, ne_eq, not_true_eq_false, ite_false,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    dsimp [crossover, a]
    field_simp [hq0]
    ring
  · rw [ite_eq_left hz, ← sum_erase_add _ _ (mem_univ (0 : F)),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨hz, mem_univ z⟩)]
    have hsum : ∑ x ∈ (univ.erase (0 : F)).erase z,
        (u x).toReal * ((u.map (fun y => x - y)) z).toReal = (q - 2 : ℕ) * (a * a) := by
      rw [sum_congr rfl (fun x hx => by
        have hxz := ne_of_mem_erase hx
        have hx0 := ne_of_mem_erase (mem_of_mem_erase hx)
        rw [hpmf, ite_eq_right hxz, hu, ite_eq_left hx0]),
        sum_const, card_erase_of_mem (mem_erase.mpr ⟨hz, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, Nat.sub_sub]
    rw [hsum, hpmf, hpmf, ite_eq_left rfl, ite_eq_right (Ne.symm hz)]
    simp only [u, qaryNoise_apply_toReal, hz, ne_eq, not_false_eq_true, not_true_eq_false,
      ite_true, ite_false, Nat.cast_sub hq, Nat.cast_ofNat]
    change (q - 2 : ℝ) * (a * a) + a * (1 - p) + (1 - p) * a = crossover / (q - 1)
    dsimp [crossover, a]
    field_simp [hq0]
    ring

/-- Independently sampled symmetric noise words have a lower distance tail given by the
binary relative entropy at the induced crossover, Roth's Problem 4.30(2), p. 132. -/
theorem qaryNoise_pair_hammingDist_le_le_exp {ι : Type*} [Fintype ι]
    (hp : p ∈ Set.Icc 0 1) {δ : ℝ}
    (hδπ : δ ≤ 2 * p - (Fintype.card F : ℝ) / (Fintype.card F - 1) * p ^ 2) :
    let ν := PMF.pi (fun _ : ι => qaryNoise (F := F) hp)
    ((ν.bind fun x => ν.map (x, ·)).toOuterMeasure
      {xy | (hammingDist xy.1 xy.2 : ℝ) ≤ δ * Fintype.card ι}).toReal ≤
      exp (-(Fintype.card ι *
        binaryKL δ (2 * p - (Fintype.card F : ℝ) / (Fintype.card F - 1) * p ^ 2))) := by
  dsimp only
  let ν := PMF.pi (fun _ : ι => qaryNoise (F := F) hp)
  by_cases hδ : 0 ≤ δ
  swap
  · rcases isEmpty_or_nonempty ι with hι | hι
    · exact (Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _).trans (by simp)
    · have hempty : {xy : (ι → F) × (ι → F) |
          (hammingDist xy.1 xy.2 : ℝ) ≤ δ * Fintype.card ι} = ∅ :=
        Set.eq_empty_of_forall_notMem fun xy h =>
          hδ (nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h)
            (Nat.cast_pos.mpr Fintype.card_pos))
      have hz : (ν.bind fun x => ν.map (x, ·)).toOuterMeasure ∅ = 0 :=
        (ν.bind fun x => ν.map (x, ·)).toOuterMeasure.empty
      rw [hempty, hz, ENNReal.toReal_zero]
      exact (exp_pos _).le
  let hπmem := qaryNoise_difference_crossover_mem (Fintype.card F) Fintype.one_lt_card hp
  have hlaw : (ν.bind fun x => ν.map (x, ·)).map (fun xy => xy.1 - xy.2) =
      PMF.pi (fun _ : ι => qaryNoise (F := F) hπmem) := by
    rw [PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    change (PMF.pi (fun _ : ι => qaryNoise (F := F) hp)).bind
      (fun x => (PMF.pi fun _ : ι => qaryNoise (F := F) hp).map (fun y i => x i - y i)) = _
    simp only [← PMF.pi_map]
    rw [← PMF.pi_bind (fun _ : ι => qaryNoise (F := F) hp)
      (fun _ x => (qaryNoise hp).map (x - ·))]
    simp only [qaryNoise_bind_map_sub]
  have hevent : {xy : (ι → F) × (ι → F) |
        (hammingDist xy.1 xy.2 : ℝ) ≤ δ * Fintype.card ι} =
      (fun xy : (ι → F) × (ι → F) => xy.1 - xy.2) ⁻¹'
        {e | (hammingNorm e : ℝ) ≤ δ * Fintype.card ι} := by
    ext xy
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, add_comm, ← sub_eq_add_neg]
  rw [hevent, ← PMF.toOuterMeasure_map_apply, hlaw]
  exact qaryNoise_hammingNorm_le_le_exp hπmem hδ hδπ
    (qaryNoise_difference_crossover_lt_one _ Fintype.one_lt_card p)

/-- Roth's Problem 4.30(3), p. 132. If the sum of the upper bounds on all bad
weight and pair-distance events is less than one, a code avoids them all. -/
theorem exists_code_of_johnson_union_bound {θ δ : ℝ} {n M : ℕ}
    (hp0 : 0 < p) (hpθ : p ≤ θ) (hθ1 : θ ≤ 1) (hδ : 0 ≤ δ)
    (hδπ : δ ≤ 2 * p - (Fintype.card F : ℝ) / (Fintype.card F - 1) * p ^ 2)
    (hbound : (M : ℝ) * exp (-(n * binaryKL θ p)) +
      (M.choose 2 : ℝ) *
        exp (-(n * binaryKL δ (2 * p - (Fintype.card F : ℝ) /
          (Fintype.card F - 1) * p ^ 2))) < 1) :
    ∃ C : Finset (Fin n → F), C.card = M ∧
      (∀ x ∈ C, (hammingNorm x : ℝ) ≤ θ * n) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ * n < (hammingDist x y : ℝ)) := by
  classical
  have hp : p ∈ Set.Icc 0 1 := ⟨hp0.le, hpθ.trans hθ1⟩
  let ν := PMF.pi (fun _ : Fin n => qaryNoise (F := F) hp)
  let μ := PMF.pi (fun _ : Fin M => ν)
  let w (x : Fin M → Fin n → F) (i : Fin M) := θ * n < (hammingNorm (x i) : ℝ)
  let d (x : Fin M → Fin n → F) (i j : Fin M) := (hammingDist (x i) (x j) : ℝ) ≤ δ * n
  let W : Set (Fin M → Fin n → F) := {x | ∃ i, w x i}
  let D : Set (Fin M → Fin n → F) :=
    {x | ∃ i ∈ (univ : Finset (Fin M)), ∃ j ∈ (univ : Finset (Fin M)), i ≠ j ∧ d x i j}
  let ε := exp (-(n * binaryKL δ (2 * p - (Fintype.card F : ℝ) /
    (Fintype.card F - 1) * p ^ 2)))
  have hW : (μ.toOuterMeasure W).toReal ≤ (M : ℝ) * exp (-(n * binaryKL θ p)) := by
    suffices (μ.toOuterMeasure W).toReal ≤ ((univ : Finset (Fin M)).card : ℝ) *
        exp (-(n * binaryKL θ p)) by
      simpa only [card_univ, Fintype.card_fin] using this
    refine PMF.toOuterMeasure_toReal_le_card_mul μ univ (fun i => {x | w x i})
      (fun _ ⟨i, hi⟩ => ⟨i, mem_univ _, hi⟩) ?_
    intro i _
    have htail := qaryNoise_le_hammingNorm_le_exp (ι := Fin n) (F := F) hp hp0 hpθ hθ1
    rw [Fintype.card_fin] at htail
    let E : Set (Fin n → F) := {e | θ * n ≤ (hammingNorm e : ℝ)}
    have ht : μ.toOuterMeasure ((fun x => x i) ⁻¹' E) ≠ ⊤ := by
      rw [PMF.toOuterMeasure_apply]
      exact μ.tsum_coe_indicator_ne_top _
    have hmono : μ.toOuterMeasure {x | w x i} ≤ μ.toOuterMeasure ((fun x => x i) ⁻¹' E) :=
      μ.toOuterMeasure.mono fun x h => show θ * n ≤ (hammingNorm (x i) : ℝ) from le_of_lt h
    refine (ENNReal.toReal_mono ht hmono).trans ?_
    rw [← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval]
    exact htail
  have hD : (μ.toOuterMeasure D).toReal ≤ (M.choose 2 : ℝ) * ε := by
    have hu := PMF.toOuterMeasure_exists_pair_le μ univ d
      (fun x a b hab => by simpa only [d, hammingDist_comm] using hab)
      (ε := ENNReal.ofReal ε) (fun i _ j _ hij => by
        let E : Set ((Fin n → F) × (Fin n → F)) :=
          {xy | (hammingDist xy.1 xy.2 : ℝ) ≤ δ * n}
        let law := ν.bind fun x => ν.map (x, ·)
        change μ.toOuterMeasure ((fun x => (x i, x j)) ⁻¹' E) ≤ _
        rw [← PMF.toOuterMeasure_map_apply, PMF.pi_map_distinct_pair ν hij]
        change law.toOuterMeasure E ≤ _
        have ht : law.toOuterMeasure E ≠ ⊤ := by
          rw [PMF.toOuterMeasure_apply]
          exact law.tsum_coe_indicator_ne_top _
        rw [← ENNReal.ofReal_toReal ht]
        apply ENNReal.ofReal_le_ofReal
        simpa only [ε, Fintype.card_fin] using
          qaryNoise_pair_hammingDist_le_le_exp (ι := Fin n) (F := F) hp hδπ)
    rw [card_univ, Fintype.card_fin] at hu
    have hu' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hu
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (exp_pos _).le] at hu'
  have hlt : (μ.toOuterMeasure (W ∪ D)).toReal < 1 :=
    ((PMF.toOuterMeasure_toReal_le_add μ fun _ h => h).trans (add_le_add hW hD)).trans_lt hbound
  have hgood : ∃ x, x ∉ W ∪ D := by
    by_contra! h
    have heq : W ∪ D = Set.univ := Set.eq_univ_of_forall h
    rw [heq, PMF.toOuterMeasure_apply, Set.indicator_univ, μ.tsum_coe, ENNReal.toReal_one] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x, hx⟩ := hgood
  have hd i j (hij : i ≠ j) : δ * n < (hammingDist (x i) (x j) : ℝ) :=
    lt_of_not_ge fun h => hx (Or.inr ⟨i, mem_univ _, j, mem_univ _, hij, h⟩)
  have hinj : Function.Injective x := by
    intro i j heq
    by_contra hne
    have h := hd i j hne
    rw [heq, hammingDist_self, Nat.cast_zero] at h
    exact (not_lt_of_ge (mul_nonneg hδ (Nat.cast_nonneg n))) h
  refine ⟨univ.image x, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    exact le_of_not_gt fun h => hx (Or.inl ⟨i, h⟩)
  · intro y hy z hz hne
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    obtain ⟨j, -, rfl⟩ := mem_image.mp hz
    exact hd i j (fun h => hne (congrArg x h))

private theorem eventually_exists_exp_size_of_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ M : ℕ,
      exp (r * n) ≤ M ∧
      (M : ℝ) * exp (-(n * A)) + (M.choose 2 : ℝ) * exp (-(n * B)) < 1 := by
  let c := min A B / 4
  have hc : 0 < c := div_pos (lt_min hA hB) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (log 4 / c)
  refine ⟨c / 2, by positivity, N, fun n hn => ?_⟩
  let M := ⌊exp (c * n)⌋₊
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hn' : log 4 < c * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have h4 : 4 < exp (c * n) := (log_lt_iff_lt_exp (by norm_num)).mp hn'
  have hM : (M : ℝ) ≤ exp (c * n) := Nat.floor_le (exp_pos _).le
  have hM' : exp (c * n) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : exp (c / 2 * n) ^ 2 = exp (c * n) := by
    rw [pow_two, ← exp_add, show c / 2 * n + c / 2 * n = c * n by ring]
  have h2 : 2 ≤ exp (c / 2 * n) := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2 + exp (c / 2 * n) by positivity)]
  refine ⟨M, by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (exp_pos (c / 2 * n)).le], ?_⟩
  have hAn : (4 * c) * n ≤ A * n := mul_le_mul_of_nonneg_right
    (by dsimp [c]; linarith [min_le_left A B]) hn0
  have hBn : (4 * c) * n ≤ B * n := mul_le_mul_of_nonneg_right
    (by dsimp [c]; linarith [min_le_right A B]) hn0
  have hchoose : (M.choose 2 : ℝ) ≤ exp (c * n) ^ 2 := by
    have h := Nat.choose_le_pow M 2
    exact (by exact_mod_cast h : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hM _)
  have h₁ : (M : ℝ) * exp (-(n * A)) ≤ exp (-(c * n)) := by
    refine (mul_le_mul_of_nonneg_right hM (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_nonneg hc.le hn0]
  have h₂ : (M.choose 2 : ℝ) * exp (-(n * B)) ≤ exp (-(c * n)) := by
    refine (mul_le_mul_of_nonneg_right hchoose (exp_pos _).le).trans ?_
    rw [pow_two, ← exp_add, ← exp_add, exp_le_exp]
    nlinarith [mul_nonneg hc.le hn0]
  rw [exp_neg (c * n)] at h₁ h₂
  have hinv : (exp (c * n))⁻¹ < (4 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (exp_pos (c * n)) (by norm_num : (0 : ℝ) < 4)).mpr h4
  norm_num at hinv
  linarith

/-- Roth's Problem 4.30(4), p. 132. Every relative distance strictly below the
Johnson curve supports exponentially many words of weight at most θ n for
every sufficiently large blocklength. -/
theorem exists_exp_size_code_below_johnson (θ δ : ℝ) (hθ : 0 < θ)
    (hδθ : δ < 2 * θ - (Fintype.card F : ℝ) / (Fintype.card F - 1) * θ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ C : Finset (Fin n → F),
      exp (r * n) ≤ (C.card : ℝ) ∧
      (∀ x ∈ C, (hammingNorm x : ℝ) ≤ θ * n) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ * n < (hammingDist x y : ℝ)) := by
  let q := Fintype.card F
  let a := (q : ℝ) / (q - 1)
  change δ < 2 * θ - a * θ ^ 2 at hδθ
  have hq : 1 < (q : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have ha : 1 < a := (one_lt_div (by linarith)).mpr (by linarith)
  have ha0 : 0 < a := zero_lt_one.trans ha
  -- Take the noise level just below `θ`, or at the maximum `a⁻¹` of the curve if `θ` is larger.
  obtain ⟨p, hp0, hpθ, hap, hδp⟩ :
      ∃ p, 0 < p ∧ p < θ ∧ a * p ≤ 1 ∧ δ < 2 * p - a * p ^ 2 := by
    rcases le_or_gt (a * θ) 1 with h | h
    · obtain ⟨p, hpl, hpθ⟩ := exists_between
        (max_lt hθ (by linarith) : max 0 ((δ + a * θ ^ 2) / 2) < θ)
      have hp0 := (le_max_left _ _).trans_lt hpl
      have hl := (le_max_right 0 ((δ + a * θ ^ 2) / 2)).trans_lt hpl
      have hsq : a * p ^ 2 ≤ a * θ ^ 2 := by gcongr
      exact ⟨p, hp0, hpθ, (mul_le_mul_of_nonneg_left hpθ.le ha0.le).trans h, by linarith⟩
    · have e : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
      refine ⟨a⁻¹, inv_pos.mpr ha0, lt_of_mul_lt_mul_left (e.trans_lt h) ha0.le, e.le, ?_⟩
      have hsq : a * (θ - a⁻¹) ^ 2 = a * θ ^ 2 - 2 * θ + a⁻¹ := by
        linear_combination (a⁻¹ - 2 * θ) * e
      have hmax : a * a⁻¹ ^ 2 = a⁻¹ := by linear_combination a⁻¹ * e
      linarith [mul_nonneg ha0.le (sq_nonneg (θ - a⁻¹))]
  have hp1 : p < 1 := (lt_mul_of_one_lt_left hp0 ha).trans_le hap
  let crossover := 2 * p - a * p ^ 2
  have hc0 : 0 < crossover := by
    dsimp only [crossover]
    nlinarith only [mul_le_mul_of_nonneg_right hap hp0.le, hp0]
  let θ₁ := min θ 1
  let δ₁ := max δ (crossover / 2)
  have hpθ₁ : p < θ₁ := lt_min hpθ hp1
  have hθ₁ : θ₁ ≤ 1 := min_le_right _ _
  have hδ₁ : 0 < δ₁ := (half_pos hc0).trans_le (le_max_right _ _)
  have hδπ : δ₁ < crossover := max_lt hδp (half_lt_self hc0)
  have hπ1 : crossover < 1 := qaryNoise_difference_crossover_lt_one q Fintype.one_lt_card p
  have hA : 0 < binaryKL θ₁ p :=
    (mul_pos zero_lt_two (sq_pos_of_pos (sub_pos.mpr hpθ₁))).trans_le
      (two_mul_sq_le_binaryKL ⟨(hp0.trans hpθ₁).le, hθ₁⟩ hp0 hp1)
  have hB : 0 < binaryKL δ₁ crossover :=
    (mul_pos zero_lt_two (sq_pos_of_ne_zero (sub_ne_zero.mpr hδπ.ne))).trans_le
      (two_mul_sq_le_binaryKL ⟨hδ₁.le, (hδπ.trans hπ1).le⟩ hc0 hπ1)
  obtain ⟨r, hr, N, hN⟩ := eventually_exists_exp_size_of_pos hA hB
  refine ⟨r, hr, N, fun n hn => ?_⟩
  obtain ⟨M, hM, hbound⟩ := hN n hn
  obtain ⟨C, hcard, hw, hd⟩ := exists_code_of_johnson_union_bound (F := F) hp0 hpθ₁.le
    hθ₁ hδ₁.le hδπ.le hbound
  refine ⟨C, hcard.symm ▸ hM, fun x hx => (hw x hx).trans ?_, fun x hx y hy hxy =>
    lt_of_le_of_lt ?_ (hd x hx y hy hxy)⟩
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)

end Cslib.Code
