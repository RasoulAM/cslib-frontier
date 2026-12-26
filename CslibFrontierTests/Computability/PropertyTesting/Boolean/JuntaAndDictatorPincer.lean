/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Boolean.JuntaAndDictatorPincer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests and concrete witnesses for `JuntaAndDictatorPincer`

Exercises every headline definition and theorem of
`CslibFrontier.Computability.PropertyTesting.Boolean.JuntaAndDictatorPincer` on concrete Boolean
functions (dictators, 2-bit XOR/parity, constant functions, empty domain `Fin 0`, and computable
`Decidable` acceptance instances on `juntaTest` and `dictatorTest`).
-/

set_option linter.privateModule false

open Finset Cslib Cslib.BitString
open scoped BigOperators

namespace CslibFrontierTests.JuntaAndDictatorPincer

/-! ### Concrete Boolean function witnesses -/

/-- Dictator on coordinate `0` of `BitString 2`. -/
private def dict0 : BitString 2 → Bool := fun x => x 0

/-- 2-bit XOR (parity of both coordinates) on `BitString 2`. -/
private def xor2 : BitString 2 → Bool := fun x => x 0 ^^ x 1

private theorem dict0_isDictator : IsBoolDictator dict0 := ⟨0, rfl⟩

private theorem dict0_isJunta : IsJunta 1 dict0 :=
  ⟨{0}, by decide, fun _ _ h => h 0 (mem_singleton_self 0)⟩

private theorem xor2_not_isDictator : ¬IsBoolDictator xor2 := by
  rintro ⟨i, hi⟩
  fin_cases i
  · have h := congrFun hi ![false, true]
    simp [xor2] at h
  · have h := congrFun hi ![true, false]
    simp [xor2] at h

/-- Concrete algebraic characterization check on `dict0`, `xor2`, and empty-domain `Fin 0`. -/
theorem dictator_char_witnesses :
    ((∀ x y, dict0 (x + y) = (dict0 x ^^ dict0 y)) ∧
      (∀ x y, dict0 (fun i => x i && y i) = (dict0 x && dict0 y)) ∧
      dict0 (fun _ => true) = true) ∧
    ¬((∀ x y, xor2 (x + y) = (xor2 x ^^ xor2 y)) ∧
      (∀ x y, xor2 (fun i => x i && y i) = (xor2 x && xor2 y)) ∧
      xor2 (fun _ => true) = true) ∧
    ¬IsBoolDictator (fun _ : BitString 0 => false) := by
  have hchar := (dictatorTest_char_and_sound (ι := Fin 2) 0).1
  refine ⟨(hchar dict0).1 dict0_isDictator, fun h => xor2_not_isDictator ((hchar xor2).2 h), ?_⟩
  rintro ⟨i, -⟩
  exact i.elim0

/-- Concrete completeness and soundness witnesses for `dictatorTest`. -/
theorem dictatorTest_witnesses :
    ((dictatorTest (Fin 2)).repeatAll 4).acceptProb dict0 = 1 ∧
    ((dictatorTest (Fin 2)).repeatAll 128).acceptProb xor2 ≤ 1 / 3 ∧
    ((dictatorTest (Fin 0)).repeatAll 64).acceptProb (fun _ => false) ≤ 1 / 3 := by
  obtain ⟨_, h2comp, _⟩ := dictatorTest_char_and_sound (ι := Fin 2) 4
  obtain ⟨_, _, h2sound⟩ := dictatorTest_char_and_sound (ι := Fin 2) 128
  obtain ⟨_, _, h0sound⟩ := dictatorTest_char_and_sound (ι := Fin 0) 64
  refine ⟨h2comp dict0 dict0_isDictator, ?_, ?_⟩
  · refine h2sound xor2 (1 / 2) (by norm_num) (by norm_num) ?_ (by norm_num)
    rintro g ⟨i, rfl⟩
    fin_cases i
    · have hd : hammingDist xor2 (fun x : BitString 2 => x (0 : Fin 2)) = 2 := by decide
      simp [hd]
      norm_num
    · have hd : hammingDist xor2 (fun x : BitString 2 => x (1 : Fin 2)) = 2 := by decide
      simp [hd]
      norm_num
  · refine h0sound (fun _ => false) 1 (by norm_num) (by norm_num) ?_ (by norm_num)
    rintro _ ⟨i, -⟩
    exact i.elim0

/-- Concrete computability check for `instDecidableAcceptsDictatorTest` and
`instDecidableAcceptsJuntaTest`. -/
theorem decidable_accepts_witnesses :
    decide ((dictatorTest (Fin 2)).Accepts (0, 0, 0, 0, 0)
      ![false, false, false, false, false, false, true, false]) = true ∧
    decide ((juntaTest (Fin 2) 1 2 1).Accepts
      (fun _ => 0, fun _ _ => (0, 0)) (fun _ => false)) = true := by
  decide

/-- Sum over `BitString 2` as the sum over its four explicit bitstrings. -/
private theorem sum_bitString2 {M : Type*} [AddCommMonoid M] (P : BitString 2 → M) :
    (∑ x : BitString 2, P x) =
      P ![false, false] + P ![false, true] + P ![true, false] + P ![true, true] := by
  let e : BitString 2 ≃ Bool × Bool :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun x => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.sum_equiv e P (fun p => P ![p.1, p.2]) fun x => congrArg P (e.left_inv x).symm,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ac_rfl

/-- Concrete `blockInfluence` values (`1` on `{0}`, `0` on `{1}` for `dict0`), singleton
influence bridge, monotonicity, subadditivity, and junta-distance witnesses. -/
theorem blockInfluence_and_juntaDist_witnesses :
    blockInfluence ({0} : Finset (Fin 2)) dict0 = 1 ∧
    blockInfluence ({1} : Finset (Fin 2)) dict0 = 0 ∧
    blockInfluence ({0} : Finset (Fin 2)) dict0 = influence 0 (fun x => signVal (dict0 x)) ∧
    blockInfluence ({0} : Finset (Fin 2)) dict0 ≤ blockInfluence (univ : Finset (Fin 2)) dict0 ∧
    blockInfluence (({0} : Finset (Fin 2)) ∪ {1}) xor2 ≤
      blockInfluence ({0} : Finset (Fin 2)) xor2 + blockInfluence ({1} : Finset (Fin 2)) xor2 ∧
    ∃ g : BitString 2 → Bool, DependsOn g (({0} : Finset (Fin 2)) : Set (Fin 2)) ∧
      (hammingDist dict0 g : ℝ) / 2 ^ Fintype.card (Fin 2) ≤
        blockInfluence ({0} : Finset (Fin 2))ᶜ dict0 / 2 := by
  have hdict0_0 : blockInfluence ({0} : Finset (Fin 2)) dict0 = 1 := by
    unfold blockInfluence dict0
    simp only [Fintype.expect_eq_sum_div_card, sum_bitString2,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Finset.piecewise, mem_singleton, ↓reduceIte, Matrix.cons_val_zero]
    norm_num
  have hdict0_1 : blockInfluence ({1} : Finset (Fin 2)) dict0 = 0 := by
    unfold blockInfluence dict0
    have hconst (x y : BitString 2) :
        (if x 0 = ({1} : Finset (Fin 2)).piecewise y x 0 then (0 : ℝ) else 1) = 0 := by
      have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
      simp only [Finset.piecewise, h01, ↓reduceIte]
    simp only [hconst, Fintype.expect_const, mul_zero]
  obtain ⟨_, hmono, _⟩ := blockInfluence_fourier_and_subadditive dict0 {0} univ
  obtain ⟨_, _, hsub⟩ := blockInfluence_fourier_and_subadditive xor2 {0} {1}
  exact ⟨hdict0_0, hdict0_1, blockInfluence_singleton dict0 0, hmono (subset_univ _), hsub,
    exists_dependsOn_relDist_le_blockInfluence_compl dict0 {0}⟩

/-- Helper: `xor2` is `1 / 2`-far from every `1`-junta on `BitString 2`. -/
private theorem xor2_far_from_one_junta (g : BitString 2 → Bool) (hg : IsJunta 1 g) :
    (1 / 2 : ℝ) ≤ (hammingDist xor2 g : ℝ) / 2 ^ Fintype.card (Fin 2) := by
  obtain ⟨J, hJcard, hJdep⟩ := hg
  have hmiss : (0 : Fin 2) ∉ J ∨ (1 : Fin 2) ∉ J := by
    by_contra hall
    push Not at hall
    have hsub : (univ : Finset (Fin 2)) ⊆ J := by
      intro i _; fin_cases i <;> [exact hall.1; exact hall.2]
    have h2 := card_le_card hsub
    simp at h2
    omega
  have hge2 : 2 ≤ hammingDist xor2 g := by
    rw [hammingDist, card_filter, sum_bitString2]
    rcases hmiss with h0 | h1
    · have heq0 : g ![true, false] = g ![false, false] :=
        hJdep fun i hi => by fin_cases i <;> [exact (h0 hi).elim; rfl]
      have heq1 : g ![true, true] = g ![false, true] :=
        hJdep fun i hi => by fin_cases i <;> [exact (h0 hi).elim; rfl]
      rw [heq0, heq1]
      cases g ![false, false] <;> cases g ![false, true] <;> decide
    · have heq0 : g ![false, true] = g ![false, false] :=
        hJdep fun i hi => by fin_cases i <;> [rfl; exact (h1 hi).elim]
      have heq1 : g ![true, true] = g ![true, false] :=
        hJdep fun i hi => by fin_cases i <;> [rfl; exact (h1 hi).elim]
      rw [heq0, heq1]
      cases g ![false, false] <;> cases g ![true, false] <;> decide
  rw [Fintype.card_fin]
  have hge2R : (2 : ℝ) ≤ (hammingDist xor2 g : ℝ) := by exact_mod_cast hge2
  linarith

/-- Concrete instantiation of `card_partitions_many_influential_blocks` and
`juntaTest_complete_and_sound` on `dict0` (1-junta) and `xor2` (`1 / 2`-far from 1-juntas). -/
theorem juntaTest_and_partition_witnesses :
    let r := ⌈64 * ((((1 : ℕ) : ℝ) + 1) ^ 2) / (1 / 2 : ℝ)⌉₊
    let s := ⌈512 * ((((1 : ℕ) : ℝ) + 1) ^ 2) * (r : ℝ) / (1 / 2 : ℝ)⌉₊
    let θ := (1 / 2 : ℝ) / (16 * (((1 : ℕ) : ℝ) + 1) * (r : ℝ))
    (3 / 4 : ℝ) ≤ (𝔼 π : Fin 2 → Fin r,
      if 1 + 1 ≤ #{b : Fin r | θ ≤ blockInfluence (univ.filter (π · = b)) xor2} then 1 else 0) ∧
    (juntaTest (Fin 2) 1 r s).acceptProb dict0 = 1 ∧
    (juntaTest (Fin 2) 1 r s).acceptProb xor2 ≤ 1 / 3 := by
  have hpart := card_partitions_many_influential_blocks (ι := Fin 2) (k := 1) (f := xor2)
    (ε := 1 / 2) (by norm_num) (by norm_num) xor2_far_from_one_junta
  obtain ⟨_, hcomp, hsound⟩ := juntaTest_complete_and_sound (ι := Fin 2) 1 (ε := 1 / 2)
    (by norm_num) (by norm_num)
  exact ⟨hpart, hcomp dict0 dict0_isJunta, hsound xor2 xor2_far_from_one_junta⟩

/-- Concrete instantiation of `chocklerGutfreund_adaptive_lower` at `(n, k) = (8, 7)` showing a
depth-1 randomized tree cannot be a valid two-sided `7`-junta tester on `BitString 8`. -/
theorem chocklerGutfreund_witness (μ : RandomizedDecisionTree (BitString 8) Bool)
    (hdepth : μ.depth ≤ 1)
    (hcomp : ∀ g : BitString 8 → Bool, IsJunta 7 g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString 8 → Bool,
      (∀ g, IsJunta 7 g → (1 / 6 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ 8) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) : False := by
  have hlb := (chocklerGutfreund_adaptive_lower (n := 8) (k := 7) (by decide) μ).2 hcomp hsound
  omega

/-- Concrete `k = 0` boundary instantiation of `chocklerGutfreund_adaptive_lower` at `(1, 0)`
showing any valid two-sided `0`-junta (constant-function) tester satisfies `0 + 1 ≤ 7 * μ.depth`. -/
theorem chocklerGutfreund_zero_witness (μ : RandomizedDecisionTree (BitString 1) Bool)
    (hcomp : ∀ g : BitString 1 → Bool, IsJunta 0 g → μ.errorProb (fun _ => true) g ≤ 1 / 3)
    (hsound : ∀ f : BitString 1 → Bool,
      (∀ g, IsJunta 0 g → (1 / 6 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ 1) →
      μ.errorProb (fun _ => false) f ≤ 1 / 3) : 0 + 1 ≤ 7 * μ.depth :=
  (chocklerGutfreund_adaptive_lower (n := 1) (k := 0) (by decide) μ).2 hcomp hsound

end CslibFrontierTests.JuntaAndDictatorPincer
