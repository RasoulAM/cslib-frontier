/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.LocalTest
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local testers for properties and repetition amplification

Formalizes O'Donnell's notion of a local tester with rejection rate `λ > 0` for a property of
Boolean functions or finite-alphabet strings [O'Donnell, Definitions 7.2 and 7.11][ODonnell2014],
probabilistically checkable proofs of proximity (PCPPs) [O'Donnell, Definition 7.13][ODonnell2014],
together with subtest-mixing rejection bounds [O'Donnell, Remark 7.8][ODonnell2014] and
independent-repetition error amplification [O'Donnell, Exercise 7.1][ODonnell2014].

## Main definitions

* `Cslib.PCP.LocalTest.IsLocalTester`: a `LocalTest` is a local tester for a property
  `𝒞 : Set (P → Γ)` with rejection rate `lam > 0` if every `π ∈ 𝒞` is accepted with probability `1`
  and every `π` accepted with probability at least `1 - lam * ε` (`0 ≤ ε ≤ 1`) is within relative
  Hamming distance `ε` of some `g ∈ 𝒞`.
* `Cslib.PCP.LocalTest.IsPCPP`: a `LocalTest` on `(ι ⊕ π) → Γ` is a PCPP system for
  `C : Set (ι → Γ)` with rejection rate `lam > 0` if every `w ∈ C` admits a proof accepted with
  probability `1` and every `(w, pf)` accepted with probability at least `1 - lam * ε` implies `w`
  is `ε`-close to `C`.

## Main results

* `Cslib.PCP.LocalTest.IsLocalTester.acceptProb_lt_of_far`,
  `Cslib.PCP.LocalTest.IsLocalTester.acceptProb_le_of_far`: contrapositive soundness bounds for
  words strictly or weakly `ε`-far from `𝒞`.
* `Cslib.PCP.LocalTest.IsLocalTester.acceptProb_eq_one_iff`: a local tester accepts with
  probability `1` precisely on `𝒞`.
* `Cslib.PCP.LocalTest.acceptProb_comapRand_fst`, `Cslib.PCP.LocalTest.acceptProb_comapRand_snd`,
  `Cslib.PCP.LocalTest.acceptProb_padQueries`: probability preservation under randomness lifting
  and query padding.
* `Cslib.PCP.LocalTest.one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix_apply`: Remark 7.8
  rejection bound for each component of a uniform `LocalTest.mix`.
* `Cslib.PCP.LocalTest.IsLocalTester.acceptProb_repeatAll_le_of_far`,
  `Cslib.PCP.LocalTest.IsLocalTester.exists_repeatAll_amplified`: Exercise 7.1 amplification of an
  `r`-query `λ`-local tester to error `≤ δ` using at most `2 * (|Q| * log(1 / δ) / (λ * ε))`
  queries for all `0 < λ`, `0 < ε ≤ 1`, and `0 < δ ≤ 1 / 2`.
* `Cslib.PCP.LocalTest.IsPCPP.mono`, `Cslib.PCP.LocalTest.IsPCPP.acceptProb_lt_of_far`,
  `Cslib.PCP.LocalTest.IsPCPP.acceptProb_le_of_far`: monotonicity and contrapositive soundness
  bounds for PCPP systems.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.1–7.2 and Exercise 7.1][ODonnell2014]
-/

public section

namespace Cslib.PCP.LocalTest

open Finset
open scoped BigOperators

section Helpers

variable {P R R' Q Γ E : Type*}

/-- Lifting a local test to the first factor of a product randomness space preserves its acceptance
probability. -/
theorem acceptProb_comapRand_fst [Fintype R] [Fintype R'] [Nonempty R']
    (T : LocalTest P R Q Γ) (π : P → Γ) :
    (T.comapRand (Prod.fst : R × R' → R)).acceptProb π = T.acceptProb π := by
  classical
  rw [acceptProb_eq_card_div, acceptProb_eq_card_div, Fintype.card_prod, Nat.cast_mul]
  have hcard : #(univ.filter fun r : R × R' => (T.comapRand Prod.fst).Passes π r) =
      #(univ.filter fun r : R => T.Passes π r) * Fintype.card R' := by
    rw [show (univ.filter fun r : R × R' => (T.comapRand Prod.fst).Passes π r) =
        (univ.filter fun r : R => T.Passes π r) ×ˢ (univ : Finset R') by ext ⟨a, b⟩; simp,
      card_product, card_univ]
  rw [hcard, Nat.cast_mul, mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero)]

/-- Lifting a local test to the second factor of a product randomness space preserves its acceptance
probability. -/
theorem acceptProb_comapRand_snd [Fintype R] [Fintype R'] [Nonempty R]
    (T : LocalTest P R' Q Γ) (π : P → Γ) :
    (T.comapRand (Prod.snd : R × R' → R')).acceptProb π = T.acceptProb π := by
  classical
  rw [acceptProb_eq_card_div, acceptProb_eq_card_div, Fintype.card_prod, Nat.cast_mul]
  have hcard : #(univ.filter fun r : R × R' => (T.comapRand Prod.snd).Passes π r) =
      Fintype.card R * #(univ.filter fun r : R' => T.Passes π r) := by
    rw [show (univ.filter fun r : R × R' => (T.comapRand Prod.snd).Passes π r) =
        (univ : Finset R) ×ˢ (univ.filter fun r : R' => T.Passes π r) by ext ⟨a, b⟩; simp,
      card_product, card_univ]
  rw [hcard, Nat.cast_mul, mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero)]

/-- Padding a nonempty query layout does not change the acceptance probability. -/
@[simp]
theorem acceptProb_padQueries [Fintype R] {n m : ℕ} (T : LocalTest P R (Fin (n + 1)) Γ)
    (h : n + 1 ≤ m) (π : P → Γ) :
    (T.padQueries h).acceptProb π = T.acceptProb π := by
  classical
  simp only [acceptProb, passes_padQueries]

/-- **Subtest rejection bound for mixed testers** [O'Donnell, Remark 7.8][ODonnell2014]: if a
uniform mixture of `|E|` tests rejects with probability `η`, then every constituent test `T e`
rejects with probability at most `|E| * η`. -/
theorem one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix_apply
    [Fintype R] [Fintype E] (T : E → LocalTest P R Q Γ) (π : P → Γ) (e : E) :
    1 - (T e).acceptProb π ≤ Fintype.card E * (1 - (mix T).acceptProb π) := by
  have : Nonempty E := ⟨e⟩
  have hE : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : Fintype.card E * (1 - (mix T).acceptProb π) = ∑ e', (1 - (T e').acceptProb π) := by
    rw [acceptProb_mix, Fintype.expect_eq_sum_div_card, mul_sub, mul_div_cancel₀ _ hE,
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [hsum]
  exact single_le_sum (fun e' _ => sub_nonneg.mpr (acceptProb_le_one (T e') π)) (mem_univ e)

end Helpers

section IsLocalTester

variable {P R Q Γ : Type*}

/-- A local test `T` on words `π : P → Γ` is a **local tester** for a property `𝒞 : Set (P → Γ)`
with rejection rate `lam > 0` [O'Donnell, Definitions 7.2 and 7.11][ODonnell2014] if every word in
`𝒞` is accepted with probability `1` and every word accepted with probability at least
`1 - lam * ε` (`0 ≤ ε ≤ 1`) lies within relative Hamming distance `ε` of some `g ∈ 𝒞`. -/
structure IsLocalTester [Fintype P] [Fintype R] [DecidableEq Γ]
    (T : LocalTest P R Q Γ) (𝒞 : Set (P → Γ)) (lam : ℝ) : Prop where
  /-- The rejection rate `lam` is strictly positive. -/
  lam_pos : 0 < lam
  /-- Completeness: every word in `𝒞` is accepted with probability `1`. -/
  complete : ∀ π ∈ 𝒞, T.acceptProb π = 1
  /-- Soundness: acceptance probability at least `1 - lam * ε` implies `ε`-closeness to `𝒞`. -/
  sound : ∀ π, ∀ ε, 0 ≤ ε → ε ≤ 1 → 1 - lam * ε ≤ T.acceptProb π →
    ∃ g ∈ 𝒞, (hammingDist π g : ℝ) / Fintype.card P ≤ ε

namespace IsLocalTester

variable [Fintype P] [Fintype R] [DecidableEq Γ]
variable {T : LocalTest P R Q Γ} {𝒞 : Set (P → Γ)} {lam : ℝ}

/-- Decreasing the rejection rate preserves being a local tester. -/
theorem mono (hT : T.IsLocalTester 𝒞 lam) {lam' : ℝ} (hpos : 0 < lam') (hle : lam' ≤ lam) :
    T.IsLocalTester 𝒞 lam' where
  lam_pos := hpos
  complete := hT.complete
  sound π ε hε0 hε1 hacc :=
    hT.sound π ε hε0 hε1 (by nlinarith)

/-- Contrapositive soundness: if `π` is strictly `ε`-far from `𝒞` (`ε ≤ 1`), then `T` rejects
`π` with probability strictly greater than `lam * ε`. -/
theorem acceptProb_lt_of_far (hT : T.IsLocalTester 𝒞 lam) {π : P → Γ} {ε : ℝ}
    (hε1 : ε ≤ 1)
    (hfar : ∀ g ∈ 𝒞, ε < (hammingDist π g : ℝ) / Fintype.card P) :
    T.acceptProb π < 1 - lam * ε := by
  by_cases hε0 : 0 ≤ ε
  · by_contra h
    push Not at h
    obtain ⟨g, hg, hdist⟩ := hT.sound π ε hε0 hε1 h
    exact absurd hdist (not_le_of_gt (hfar g hg))
  · push Not at hε0
    have hneg : lam * ε < 0 := mul_neg_of_pos_of_neg hT.lam_pos hε0
    linarith [T.acceptProb_le_one π]

/-- Weak-inequality soundness: if `π` is at relative Hamming distance at least `ε` from every
`g ∈ 𝒞` (`ε ≤ 1`), then `T` accepts `π` with probability at most `1 - lam * ε`. -/
theorem acceptProb_le_of_far (hT : T.IsLocalTester 𝒞 lam) {π : P → Γ} {ε : ℝ}
    (hε1 : ε ≤ 1)
    (hfar : ∀ g ∈ 𝒞, ε ≤ (hammingDist π g : ℝ) / Fintype.card P) :
    T.acceptProb π ≤ 1 - lam * ε := by
  by_cases hε_pos : 0 < ε
  · by_contra h
    push Not at h
    set δ := min (ε / 2) ((T.acceptProb π - (1 - lam * ε)) / (2 * lam))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (by linarith) (by linarith [hT.lam_pos]))
    have hδ_le₁ : δ ≤ ε / 2 := min_le_left _ _
    have hδ_le₂ : δ ≤ (T.acceptProb π - (1 - lam * ε)) / (2 * lam) := min_le_right _ _
    have hlamδ : 2 * lam * δ ≤ T.acceptProb π - (1 - lam * ε) := by
      have h2 : 0 < 2 * lam := by linarith [hT.lam_pos]
      exact (le_div_iff₀' h2).mp hδ_le₂
    have hacc : 1 - lam * (ε - δ) ≤ T.acceptProb π := by linarith [mul_pos hT.lam_pos hδ_pos]
    obtain ⟨g, hg, hdist⟩ := hT.sound π (ε - δ) (by linarith) (by linarith) hacc
    linarith [hfar g hg]
  · push Not at hε_pos
    have hle : lam * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT.lam_pos.le hε_pos
    linarith [T.acceptProb_le_one π]

/-- Taking `ε = 0` in Definition 7.2/7.11: a local tester characterizes membership in `𝒞` via
acceptance probability `1`. -/
theorem acceptProb_eq_one_iff (hT : T.IsLocalTester 𝒞 lam) {π : P → Γ} :
    T.acceptProb π = 1 ↔ π ∈ 𝒞 := by
  refine ⟨fun h => ?_, hT.complete π⟩
  obtain ⟨g, hg, hdist⟩ := hT.sound π 0 le_rfl zero_le_one (by linarith)
  by_cases hP : Nonempty P
  · have hpos : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
    have hzero : (hammingDist π g : ℝ) ≤ 0 := (div_le_iff₀ hpos).mp hdist |>.trans_eq (zero_mul _)
    have hnat : hammingDist π g = 0 := by exact_mod_cast le_antisymm hzero (Nat.cast_nonneg _)
    rwa [hammingDist_eq_zero.mp hnat]
  · have heq : π = g := funext fun p => (hP ⟨p⟩).elim
    rwa [heq]

/-- Completeness of independent repetition for a local tester. -/
theorem acceptProb_repeatAll_eq_one (hT : T.IsLocalTester 𝒞 lam) (k : ℕ) {π : P → Γ}
    (hπ : π ∈ 𝒞) : (T.repeatAll k).acceptProb π = 1 := by
  rw [acceptProb_repeatAll, hT.complete π hπ, one_pow]

/-- **Amplification soundness** [O'Donnell, Exercise 7.1][ODonnell2014]: repeating a `lam`-local
tester `k` times with `Real.log (1 / δ) / (lam * ε) ≤ k` reduces the acceptance probability on any
word at distance at least `ε` from `𝒞` (`0 < ε ≤ 1`, `0 < δ`) to at most `δ`. -/
theorem acceptProb_repeatAll_le_of_far (hT : T.IsLocalTester 𝒞 lam) {π : P → Γ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ)
    (hfar : ∀ g ∈ 𝒞, ε ≤ (hammingDist π g : ℝ) / Fintype.card P)
    {k : ℕ} (hk : Real.log (1 / δ) / (lam * ε) ≤ k) :
    (T.repeatAll k).acceptProb π ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact ((T.repeatAll k).acceptProb_le_one π).trans hδ1
  push Not at hδ1
  have hacc : T.acceptProb π ≤ 1 - lam * ε := hT.acceptProb_le_of_far hε1 hfar
  have hnonneg : 0 ≤ T.acceptProb π := T.acceptProb_nonneg π
  have hlamε : 0 < lam * ε := mul_pos hT.lam_pos hε0
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, Nat.cast_zero] at hk
    linarith [div_pos hlog_pos hlamε]
  rw [acceptProb_repeatAll]
  by_cases h1 : 1 - lam * ε ≤ 0
  · have hzero : T.acceptProb π = 0 := le_antisymm (hacc.trans h1) hnonneg
    rw [hzero, zero_pow hk_pos.ne']
    exact hδ0.le
  · push Not at h1
    have hexp : 1 - lam * ε ≤ Real.exp (-(lam * ε)) := by
      linarith [Real.add_one_le_exp (-(lam * ε))]
    calc T.acceptProb π ^ k ≤ (1 - lam * ε) ^ k := pow_le_pow_left₀ hnonneg hacc k
      _ ≤ (Real.exp (-(lam * ε))) ^ k := pow_le_pow_left₀ h1.le hexp k
      _ = Real.exp (-(k * (lam * ε))) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-Real.log (1 / δ)) := by
          apply Real.exp_le_exp.mpr
          have hmul : Real.log (1 / δ) ≤ (k : ℝ) * (lam * ε) := (div_le_iff₀ hlamε).mp hk
          linarith
      _ = δ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]

/-- **Amplifying a local tester by repetition** [O'Donnell, Exercise 7.1][ODonnell2014]: given any
`r`-query local tester `T` for `𝒞` with rejection rate `lam > 0` and parameters `0 < ε ≤ 1` and
`0 < δ ≤ 1 / 2`, there is a repetition count `k` yielding a nonadaptive tester making at most
`2 * (|Q| * log(1 / δ) / (lam * ε))` queries that accepts every `π ∈ 𝒞` with probability `1` and
every word at distance at least `ε` from `𝒞` with probability at most `δ`. -/
theorem exists_repeatAll_amplified [Fintype Q] (hT : T.IsLocalTester 𝒞 lam)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ∃ k : ℕ,
      (Fintype.card (Fin k × Q) : ℝ) ≤ 2 * (Fintype.card Q * Real.log (1 / δ) / (lam * ε)) ∧
      (∀ π ∈ 𝒞, (T.repeatAll k).acceptProb π = 1) ∧
      (∀ π, (∀ g ∈ 𝒞, ε ≤ (hammingDist π g : ℝ) / Fintype.card P) →
        (T.repeatAll k).acceptProb π ≤ δ) := by
  have hlamε : 0 < lam * ε := mul_pos hT.lam_pos hε0
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : (1 / 2 : ℝ) ≤ Real.log (1 / δ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith))
  by_cases hgt : 1 < lam * ε
  · refine ⟨0, ?_, fun π hπ => hT.acceptProb_repeatAll_eq_one 0 hπ, fun π hfar => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, zero_mul, Nat.cast_zero]
      have hlog_nonneg : 0 ≤ Real.log (1 / δ) := by linarith
      positivity
    · exfalso
      have hε'0 : 0 ≤ 1 / lam := div_nonneg zero_le_one hT.lam_pos.le
      have hε'lt : 1 / lam < ε := (div_lt_iff₀ hT.lam_pos).mpr (by linarith)
      have hacc : 1 - lam * (1 / lam) ≤ T.acceptProb π := by
        rw [mul_one_div_cancel hT.lam_pos.ne', sub_self]
        exact T.acceptProb_nonneg π
      obtain ⟨g, hg, hdist⟩ := hT.sound π (1 / lam) hε'0 (hε'lt.le.trans hε1) hacc
      linarith [hfar g hg]
  · push Not at hgt
    set x := Real.log (1 / δ) / (lam * ε)
    set k := Nat.ceil x
    have hx_ge : (1 / 2 : ℝ) ≤ x := by
      rw [le_div_iff₀ hlamε]
      linarith
    have hk_le : (k : ℝ) ≤ 2 * x := by
      by_cases hx1 : x ≤ 1
      · have hk1 : k ≤ 1 := Nat.ceil_le.mpr (by simpa only [Nat.cast_one] using hx1)
        have hk1' : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
        linarith
      · push Not at hx1
        have hlt : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
        linarith
    refine ⟨k, ?_, fun π hπ => hT.acceptProb_repeatAll_eq_one k hπ,
      fun π hfar => hT.acceptProb_repeatAll_le_of_far hε0 hε1 hδ0 hfar (Nat.le_ceil x)⟩
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc (k : ℝ) * Fintype.card Q
        ≤ (2 * x) * Fintype.card Q := mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg _)
      _ = 2 * (Fintype.card Q * Real.log (1 / δ) / (lam * ε)) := by ring

end IsLocalTester

end IsLocalTester

section IsPCPP

/-! ### Definition 7.13: Probabilistically checkable proofs of proximity (PCPPs) -/

/-- **Probabilistically checkable proof of proximity (PCPP) system**
[O'Donnell, Definition 7.13, pp. 179–180][ODonnell2014]: a local test `T` on input-proof pairs
`(w, pf) : (ι ⊕ π) → Γ` (making `|Q|` queries with proof length `|π|`) is a PCPP system for
`C : Set (ι → Γ)` with rejection rate `lam > 0` when:
* **Completeness:** every `w ∈ C` has a proof `pf : π → Γ` accepted with probability `1`.
* **Soundness:** for all `0 ≤ ε ≤ 1`, if some proof `pf` makes `T` accept `(w, pf)` with
  probability at least `1 - lam * ε`, then `w` is `ε`-close to `C` in normalized Hamming distance.
-/
structure IsPCPP {ι π R Q Γ : Type*} [Fintype ι] [Fintype R] [DecidableEq Γ]
    (T : LocalTest (ι ⊕ π) R Q Γ) (C : Set (ι → Γ)) (lam : ℝ) : Prop where
  /-- The rejection rate is strictly positive. -/
  lam_pos : 0 < lam
  /-- Every string in `C` admits a proof accepted with probability `1`. -/
  complete : ∀ w ∈ C, ∃ pf : π → Γ, T.acceptProb (Sum.elim w pf) = 1
  /-- Any string with a proof accepted with probability `≥ 1 - lam * ε` is `ε`-close to `C`. -/
  sound : ∀ (w : ι → Γ) (pf : π → Γ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
    1 - lam * ε ≤ T.acceptProb (Sum.elim w pf) →
    ∃ w' ∈ C, (hammingDist w w' : ℝ) / Fintype.card ι ≤ ε

namespace IsPCPP

variable {ι π R Q Γ : Type*} [Fintype ι] [Fintype R] [DecidableEq Γ]
  {T : LocalTest (ι ⊕ π) R Q Γ} {C : Set (ι → Γ)} {lam : ℝ}

/-- Decreasing the rejection rate preserves the PCPP property. -/
theorem mono (h : T.IsPCPP C lam) {lam' : ℝ} (hpos : 0 < lam') (hle : lam' ≤ lam) :
    T.IsPCPP C lam' where
  lam_pos := hpos
  complete := h.complete
  sound w pf ε hε0 hε1 hacc :=
    h.sound w pf ε hε0 hε1 (by nlinarith)

/-- **Contrapositive soundness (strict)** [O'Donnell, Definition 7.13, p. 180][ODonnell2014]: if
`w` is strictly more than `ε`-far from every string in `C` (with `ε ≤ 1`), then for every proof
`pf`, `T` accepts `(w, pf)` with probability strictly less than `1 - lam * ε`. -/
theorem acceptProb_lt_of_far (h : T.IsPCPP C lam) {w : ι → Γ} {ε : ℝ} (hε1 : ε ≤ 1)
    (hfar : ∀ w' ∈ C, ε < (hammingDist w w' : ℝ) / Fintype.card ι) (pf : π → Γ) :
    T.acceptProb (Sum.elim w pf) < 1 - lam * ε := by
  by_cases hε0 : 0 ≤ ε
  · by_contra hge
    push Not at hge
    obtain ⟨w', hw', hdist⟩ := h.sound w pf ε hε0 hε1 hge
    exact not_lt_of_ge hdist (hfar w' hw')
  · have hpos := h.lam_pos
    have hle1 : T.acceptProb (Sum.elim w pf) ≤ 1 := T.acceptProb_le_one _
    nlinarith

/-- **Contrapositive soundness (weak)**: if every string in `C` is at relative distance at least
`ε` from `w` (with `ε ≤ 1`), then for every proof `pf`, `T` accepts `(w, pf)` with probability at
most `1 - lam * ε`. -/
theorem acceptProb_le_of_far (h : T.IsPCPP C lam) {w : ι → Γ} {ε : ℝ} (hε1 : ε ≤ 1)
    (hfar : ∀ w' ∈ C, ε ≤ (hammingDist w w' : ℝ) / Fintype.card ι) (pf : π → Γ) :
    T.acceptProb (Sum.elim w pf) ≤ 1 - lam * ε := by
  by_contra hgt
  push Not at hgt
  have hpos := h.lam_pos
  have hle1 : T.acceptProb (Sum.elim w pf) ≤ 1 := T.acceptProb_le_one _
  have hε0 : 0 < ε := by nlinarith
  let δ := (1 - T.acceptProb (Sum.elim w pf)) / lam
  have hδlt : δ < ε := by
    rw [div_lt_iff₀ hpos]
    linarith
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hpos.le
  have hacc : 1 - lam * δ ≤ T.acceptProb (Sum.elim w pf) := by
    have : lam * δ = 1 - T.acceptProb (Sum.elim w pf) := mul_div_cancel₀ _ hpos.ne'
    linarith
  obtain ⟨w', hw', hdist⟩ := h.sound w pf δ hδ0 (hδlt.le.trans hε1) hacc
  exact not_lt_of_ge (hfar w' hw') (hdist.trans_lt hδlt)

end IsPCPP

end IsPCPP

end Cslib.PCP.LocalTest
