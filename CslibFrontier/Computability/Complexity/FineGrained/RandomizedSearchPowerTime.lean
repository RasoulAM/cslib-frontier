/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedPowerTime
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Tactic.LinarithCast

/-!
# Search with power-exponential time bounds

A seeded search algorithm may return any output satisfying the search relation. A polynomial-time
test of that output and the original input can turn the algorithm into a promise decider.

## Main definitions

* `Cslib.Complexity.SearchesWithErrorInPowerExpTime`: worst-case seeded search on a domain.

## Main results

* `Cslib.Complexity.SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing`:
  compose a search algorithm with a polynomial-time input map with linear parameter growth.
* `Cslib.Complexity.SearchesWithErrorInPowerExpTime.postprocess`: transform a search output in
  polynomial time while preserving the power and the seed error.
* `Cslib.Complexity.SearchesWithErrorInPowerExpTime.solvesWithError`: decide a promise when
  successful search outputs pass the test on yes-instances and all outputs fail on no-instances.
-/

public section

namespace Cslib.Complexity

open PromiseProblem Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool} {μ : α → ℕ} {p : ℝ}

/-- On a domain `D`, a search computation returns an output satisfying `R` except on a fraction
`ε` of its seeds. The time for seed preparation and computing the output on each seed is
`2 ^ (C * (μ a + 1) ^ p) * (L + 1) ^ e` up to constant factors, where `L` is the encoded
input length. The time bound holds even outside `D`. -/
@[expose] def SearchesWithErrorInPowerExpTime (D : Set α) (R : α → β → Prop)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) (ε : ℝ) (μ : α → ℕ) (p : ℝ) : Prop := by
  classical
  exact ∃ (C e : ℕ) (ℓ : α → ℕ) (V : α × List Bool → β) (Tℓ Sℓ : α → ℕ)
      (Tv Sv : α × List Bool → ℕ) (c : ℕ),
    ComputableInOWithOutput ℓ enc encUnary Tℓ Sℓ ∧
    ComputableInOWithOutput V (encProd enc encBits) encOut Tv Sv ∧
    (∀ a w, w.length = ℓ a → ((enc a).length + Tℓ a + Tv (a, w) : ℝ) ≤
      c * ((2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e) + c) ∧
    ∀ a ∈ D, (acceptCount (fun x => decide (¬R x.1 (V x))) a (ℓ a) : ℝ) ≤ ε * 2 ^ ℓ a

private theorem SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing_nonneg {γ : Type}
    {encB : γ ↪ List Bool} {μB : γ → ℕ} {r : α → γ} {D : Set γ} {R : γ → β → Prop}
    {ε : ℝ} (hr : ComputableInPolyTime r enc encB) {K : ℕ}
    (hμ : ∀ a, μB (r a) ≤ K * μ a + K)
    (hp : 0 ≤ p) (h : SearchesWithErrorInPowerExpTime D R encB encOut ε μB p) :
    SearchesWithErrorInPowerExpTime (r ⁻¹' D) (fun a b => R (r a) b) enc encOut ε μ p := by
  have hpoly : ComputableInPowerExpTime r enc encB μ 0 :=
    ComputableInPowerExpTime.of_computableInPolyTime hr
  obtain ⟨C, d, ℓ, V, Tℓ, Sℓ, Tv, Sv, k, hℓ, hV, ht, herr⟩ := h
  obtain ⟨P, X, C', e', hr', hP, hX, hY, hbound⟩ :=
    exists_powerReductionEnvelope (D := C) (e := d) hpoly
      (fun a => add_one_le_mul_rpow_one_of_le_mul_add (hμ a)) hp
  obtain ⟨Tℓ', Sℓ', Tv', Sv', c, hℓ', hV', ht'⟩ :=
    exists_reducedSeedClock hr' hP hX hY hℓ hV ht
  refine ⟨C', e', ℓ ∘ r, _, Tℓ', Sℓ', Tv', Sv', c, hℓ', hV', ?_, fun a ha => herr (r a) ha⟩
  intro a w hw
  have ha := add_le_add_left (mul_le_mul_of_nonneg_left (hbound a) (Nat.cast_nonneg c)) (c : ℝ)
  exact (ht' a w hw).trans (by simpa only [one_mul, max_eq_right hp] using ha)

/-- Polynomial-time preprocessing with a linear parameter bound preserves the exponent power
and the seed error. The output is tested against the search relation of the reduced input. -/
theorem SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing {γ : Type}
    {encB : γ ↪ List Bool} {μB : γ → ℕ} {r : α → γ} {D : Set γ} {R : γ → β → Prop}
    {ε : ℝ} (hr : ComputableInPolyTime r enc encB) {K : ℕ}
    (hμ : ∀ a, μB (r a) ≤ K * μ a + K)
    (h : SearchesWithErrorInPowerExpTime D R encB encOut ε μB p) :
    SearchesWithErrorInPowerExpTime (r ⁻¹' D) (fun a b => R (r a) b) enc encOut ε μ p := by
  by_cases hp : 0 ≤ p
  · exact h.of_polyTime_linear_preprocessing_nonneg hr hμ hp
  have hzero : SearchesWithErrorInPowerExpTime D R encB encOut ε μB 0 := by
    obtain ⟨C, e, ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, herr⟩ := h
    refine ⟨C, e, ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, fun a w hw => (ht a w hw).trans ?_, herr⟩
    have hbase : (1 : ℝ) ≤ μB a + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hpow := Real.rpow_le_rpow_of_exponent_le hbase (le_of_not_ge hp)
    gcongr
    norm_num
  obtain ⟨C, e, ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, herr⟩ :=
    hzero.of_polyTime_linear_preprocessing_nonneg (μ := μ) hr hμ le_rfl
  refine ⟨0, e, ℓ, V, Tℓ, Sℓ, Tv, Sv, c * 2 ^ C, hℓ, hV,
    fun a w hw => (ht a w hw).trans ?_, herr⟩
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, Real.rpow_zero,
    Real.rpow_natCast, mul_one, zero_mul, one_mul]
  rw [← mul_assoc]
  gcongr
  exact le_mul_of_one_le_right (Nat.cast_nonneg c) (one_le_pow₀ (by norm_num))

-- Copying a variable-length input solves the equality relation with an empty seed.
private example : SearchesWithErrorInPowerExpTime Set.univ
    (fun a b : List Bool => a = b) encBits encBits 0 List.length (1 / 2) := by
  refine ⟨0, 1, fun _ => 0, Prod.fst, _, _, _, _, 4, ComputableInOWithOutput.constZero 0,
    ComputableInOWithOutput.fst encBits encBits, ?_, ?_⟩
  · intro a w hw
    change w.length = 0 at hw
    norm_num [length_encProd, encBits_apply, hw]
    linarith
  · intro a _
    simp [acceptCount_zero]

private theorem exists_searchPostprocessClock {γ : Type} {encResult : γ ↪ List Bool}
    {post : α × β → γ} (hpost : ComputableInPolyTime post (encProd enc encOut) encResult)
    {C e c : ℕ} {ℓ Tℓ Sℓ : α → ℕ} {V : α × List Bool → β} {Tv Sv : α × List Bool → ℕ}
    (hℓ : ComputableInOWithOutput ℓ enc encUnary Tℓ Sℓ)
    (hV : ComputableInOWithOutput V (encProd enc encBits) encOut Tv Sv)
    (htime : ∀ a w, w.length = ℓ a → ((enc a).length + Tℓ a + Tv (a, w) : ℝ) ≤
      c * ((2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e) + c) :
    ∃ (C' e' : ℕ) (Tw Sw : α × List Bool → ℕ) (c' : ℕ),
      ComputableInOWithOutput (fun x => post (x.1, V x)) (encProd enc encBits) encResult Tw Sw ∧
      ∀ a w, w.length = ℓ a → ((enc a).length + Tℓ a + Tw (a, w) : ℝ) ≤
        c' * ((2 : ℝ) ^ (C' * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e') + c' := by
  obtain ⟨u, hu⟩ := hℓ.length_le_time
  obtain ⟨v, hv⟩ := hV.length_le_time
  obtain ⟨d, _, hpost⟩ := hpost.exists_degree
  let B (a : α) : ℝ := 2 ^ (C * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e
  let k := 2 * c
  let m := (3 + u + v) * (k + 1) + 2
  refine ⟨C * (d + 1), e * (d + 1), _, _, m + m ^ d,
    hpost.inO.comp ((ComputableInOWithOutput.fst enc encBits).prod hV), ?_⟩
  · intro a w hw
    have hB : 1 ≤ B a := one_le_two_rpow_mul_pow (by positivity)
    have hwork : ((enc a).length + Tℓ a + Tv (a, w) : ℝ) ≤ k * B a := by
      simpa only [k, Nat.cast_mul, Nat.cast_ofNat] using
        le_two_mul_mul_of_le_mul_add (htime a w hw) le_rfl hB
    have hseeds : (w.length : ℝ) ≤ u * ((Tℓ a : ℝ) + 1) := by
      exact_mod_cast (by simpa only [encUnary_apply, List.length_replicate, hw] using hu a)
    have hout : ((encOut (V (a, w))).length : ℝ) ≤ v * ((Tv (a, w) : ℝ) + 1) := by
      exact_mod_cast hv (a, w)
    have hbudget : 1 + (enc a).length + Tℓ a + Tv (a, w) ≤ (k + 1 : ℝ) * B a := by
      linarith
    have hbound : ((enc a).length + Tℓ a + Tv (a, w) : ℝ) +
        (encProd enc encBits (a, w)).length ≤ m * B a := by
      simp only [length_encProd, encBits_apply, m]
      cast_nlinarith [mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (α := ℝ) u),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) v) (show 0 ≤ (k + 1 : ℝ) * B a by positivity)]
    have hmid : ((encProd enc encOut (a, V (a, w))).length : ℝ) + 1 ≤ m * B a := by
      simp only [length_encProd, m]
      cast_nlinarith [mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (α := ℝ) v),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) u) (show 0 ≤ (k + 1 : ℝ) * B a by positivity)]
    have hpow : B a ≤ B a ^ (d + 1) := le_self_pow₀ hB (Nat.succ_ne_zero d)
    have hpost : (m * B a) ^ d ≤ (m : ℝ) ^ d * B a ^ (d + 1) := by
      rw [mul_pow, pow_succ (B a) d]
      gcongr
      exact le_mul_of_one_le_right (by positivity) hB
    have henv : B a ^ (d + 1) ≤
        2 ^ ((C * (d + 1) : ℕ) * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ (e * (d + 1)) := by
      simpa only [B, zero_mul, Real.rpow_zero, one_mul, Nat.ceil_zero, zero_add, max_self] using
        (power_reduction_envelope_le (C := C) (d := e) (e := d) (q := p) (r := p)
          (R := 0) (x := (μ a + 1 : ℝ)) (y := ((enc a).length + 1 : ℝ)) (by simp)
          (by positivity) le_rfl)
    push_cast
    push_cast at henv
    calc
      _ ≤ (m : ℝ) * B a + ((m : ℝ) * B a) ^ d := by
        linarith [pow_le_pow_left₀ (by positivity) hmid d]
      _ ≤ (m : ℝ) * B a ^ (d + 1) + (m : ℝ) ^ d * B a ^ (d + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity)) hpost
      _ ≤ _ := by
        rw [← add_mul]
        exact (mul_le_mul_of_nonneg_left henv (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))

/-- Polynomial-time postprocessing that sends successful outputs to successful outputs preserves
the error bound and the power of the clock. The postprocessor may read the original input. -/
theorem SearchesWithErrorInPowerExpTime.postprocess {γ : Type} {encResult : γ ↪ List Bool}
    {D : Set α} {R : α → β → Prop} {R' : α → γ → Prop} {ε : ℝ} {post : α × β → γ}
    (h : SearchesWithErrorInPowerExpTime D R enc encOut ε μ p)
    (hpost : ComputableInPolyTime post (encProd enc encOut) encResult)
    (hrel : ∀ a ∈ D, ∀ b, R a b → R' a (post (a, b))) :
    SearchesWithErrorInPowerExpTime D R' enc encResult ε μ p := by
  classical
  obtain ⟨C, e, ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, htime, herror⟩ := h
  obtain ⟨C', e', Tw, Sw, c', hW, htime'⟩ := exists_searchPostprocessClock hpost hℓ hV htime
  refine ⟨C', e', ℓ, fun x => post (x.1, V x), Tℓ, Sℓ, Tw, Sw, c', hℓ, hW, htime', ?_⟩
  intro a ha
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (herror a ha)
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hw ⊢
  exact mt (hrel a ha _) hw

/-- A polynomial-time test of a search output yields a decision algorithm at the same power.
For a yes-instance, a related output must pass the test. For a no-instance, every output must
fail. The search error therefore bounds false negatives and there are no false positives. -/
theorem SearchesWithErrorInPowerExpTime.solvesWithError {D : Set α} {R : α → β → Prop}
    {Q : PromiseProblem α} {E : ErrorModel} {test : α × β → Bool}
    (h : SearchesWithErrorInPowerExpTime D R enc encOut E.yesErr μ p)
    (hD : Q.yes ⊆ D) (htest : ComputableInPolyTime test (encProd enc encOut) encBool)
    (hyes : ∀ a ∈ Q.yes, ∀ b, R a b → test (a, b) = true)
    (hno : ∀ a ∈ Q.no, ∀ b, test (a, b) = false) :
    SolvesWithErrorInPowerExpTime Q enc E μ p := by
  classical
  obtain ⟨C, e, ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, htime, herror⟩ := h
  obtain ⟨C', e', Tw, Sw, c', hW, htime'⟩ := exists_searchPostprocessClock htest hℓ hV htime
  let W (x : α × List Bool) := test (x.1, V x)
  refine ⟨C', e', ℓ, W, Tℓ, Sℓ, Tw, Sw, c', hℓ, hW, htime', ?_, ?_⟩
  · intro a ha
    have hcount : acceptCount (fun x => !W x) a (ℓ a) ≤
        acceptCount (fun x => decide (¬R x.1 (V x))) a (ℓ a) := by
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hw ⊢
      intro hR
      simp [W, hyes a ha _ hR] at hw
    exact (Nat.cast_le.mpr hcount).trans (herror a (hD ha))
  · intro a ha
    rw [acceptCount_congr (W := fun _ => false) (fun w => hno a ha _) (ℓ a), acceptCount_false,
      Nat.cast_zero]
    exact mul_nonneg E.noErr_nonneg (by positivity)

end Cslib.Complexity
