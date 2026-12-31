/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest.Property
public import CslibFrontier.Computability.PropertyTesting.Dictator
public import CslibFrontier.Foundations.BooleanAnalysis.Subspace
import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Probabilistically checkable proofs of proximity (PCPPs) and affine-subspace testers

Formalizes the PCPP constructions and affine-subspace testers from Chapter 7 of
[O'Donnell, *Analysis of Boolean Functions*, §7.2 & §7.5, pp. 179–182, 197][ODonnell2014] on top of
the general `Cslib.PCP.LocalTest.IsPCPP` interface (Definition 7.13) in
`CslibFrontier.Computability.PCP.LocalTest.Property`:

* **Theorem 7.16** (`Cslib.BitString.longCodePcppTest`, `Cslib.BitString.isPCPP_longCodePcppTest`,
  `Cslib.BitString.exists_isPCPP_of_set`): every string property `C ⊆ {0, 1}^n` has a 3-query,
  length-`2^(2^n)` PCPP system with rejection rate `1 / 1000`, combining the dictator-subclass
  local tester (`dictatorSubclassTest`, Theorem 7.9) with 3-query local-correction consistency
  (`localCorrectConsistencyTest`).
* **Exercise 7.15 (source corrected)** (`Cslib.BitString.affineSubspaceBlrTest`,
  `Cslib.BitString.acceptProb_affineSubspaceBlrTest`,
  `Cslib.BitString.isLocalTester_affineSubspaceBlrTest`,
  `Cslib.BitString.not_isLocalTester_affineSubspaceBlrTest_of_gt_three_fourths`): for any subspace
  `H ≤ 𝔽₂^n` and shift `a ∈ 𝔽₂^n`, the 3-query test `f(x) ⊕ f(y) ⊕ f(x + y + h) = ⟨a, h⟩` (for
  uniform `x, y ∈ 𝔽₂^n` and `h ∈ H`) accepts `f` with exact probability
  `1 / 2 + 1 / 2 ∑_{γ ∈ a + Hᗮ} f̂(γ)^3`. Its sharp unconditional rejection rate is `3 / 4` (with
  rate `1` whenever some character in `a + Hᗮ` has nonnegative Fourier coefficient); Exercise
  7.15(a) claims rate `1` for this test, which fails for every `λ > 3 / 4` on `H = ⊤` over `𝔽₂^2`
  at `f = OR₂` (rejection probability `9 / 16 < 3 / 4 = dist(OR₂, 0)`).
* **Exercise 7.16** (`Cslib.BitString.affineSubspacePcppTest`,
  `Cslib.BitString.isPCPP_affineSubspacePcppTest`): every affine subspace `a + V ⊆ 𝔽₂^n` has a
  3-query, length-`2^n` PCPP system with universal rejection rate `1 / 16`, combining Exercise
  7.15 on `H = Vᗮ` with local correction at the standard basis vectors `e_j`.

## Main definitions

* `Cslib.BitString.localCorrectConsistencyTest`: 3-query local-correction consistency test
  comparing `w j` with `selfCorrect pf (probe j) y`.
* `Cslib.BitString.longCodePcppTest`: 3-query, length-`2^(2^n)` Long-Code PCPP tester.
* `Cslib.BitString.affineSubspaceCharacters`, `Cslib.BitString.affineSubspaceBlrTest`: affine
  subspace character class `{χ_γ | γ ∈ a + Hᗮ}` and its 3-query subspace-BLR local tester.
* `Cslib.BitString.affineCoset`, `Cslib.BitString.affineSubspacePcppTest`: affine subspace
  `{w | w + a ∈ V}` and its 3-query, length-`2^n` Hadamard PCPP tester.

## Main results

* `Cslib.BitString.one_sub_two_mul_mul_hammingDist_le_one_sub_acceptProb_localCorrect`: shared
  local-correction Markov bound driving both Theorem 7.16 and Exercise 7.16.
* `Cslib.BitString.isPCPP_longCodePcppTest`, `Cslib.BitString.exists_isPCPP_of_set`: Theorem 7.16.
* `Cslib.BitString.acceptProb_affineSubspaceBlrTest`,
  `Cslib.BitString.isLocalTester_affineSubspaceBlrTest`,
  `Cslib.BitString.exists_hammingDist_affineSubspaceCharacters_le_of_nonneg_max`,
  `Cslib.BitString.not_isLocalTester_affineSubspaceBlrTest_of_gt_three_fourths`: Exercise 7.15
  (source corrected).
* `Cslib.BitString.isPCPP_affineSubspacePcppTest`: Exercise 7.16.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.2 (Theorem 7.16, pp. 180–182) and
  §7.5 (Exercises 7.15–7.16, p. 197)][ODonnell2014]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.BitString

open PCP

/-! ### Shared 3-query local-correction consistency subtest -/

section LocalCorrectConsistency

/-- **3-query local-correction consistency test**: given a family of probe vectors
`probe : ι → (κ → Bool)`, samples a uniformly random coordinate `j : ι` and a uniformly random
mask `y : κ → Bool`, queries `w j`, `pf y`, and `pf (probe j + y)`, and accepts iff
`selfCorrect pf (probe j) y = w j`. Used in both Theorem 7.16 (`probe j y = y j`) and Exercise
7.16 (`probe j = Pi.single j true`). -/
@[expose] def localCorrectConsistencyTest {ι κ : Type*} (probe : ι → κ → Bool) :
    LocalTest (ι ⊕ (κ → Bool)) (ι × (κ → Bool)) (Fin 3) Bool where
  query
    | (j, y) => ![Sum.inl j, Sum.inr y, Sum.inr (probe j + y)]
  Accepts _ a := (a 1 ^^ a 2) = a 0

/-- Exact acceptance probability of `localCorrectConsistencyTest`. -/
theorem acceptProb_localCorrectConsistencyTest {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (probe : ι → κ → Bool) (w : ι → Bool) (pf : (κ → Bool) → Bool) :
    (localCorrectConsistencyTest probe).acceptProb (Sum.elim w pf) =
      𝔼 j : ι, 𝔼 y : κ → Bool, if selfCorrect pf (probe j) y = w j then (1 : ℝ) else 0 := by
  classical
  rw [LocalTest.acceptProb, Fintype.expect_prod_type]
  refine expect_congr rfl fun j _ => expect_congr rfl fun y _ => if_congr ?_ rfl rfl
  simp only [LocalTest.Passes, localCorrectConsistencyTest, selfCorrect, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl,
    Sum.elim_inr]

/-- **Local-correction Markov bound**: if `pf` is within relative Hamming distance `δ` of
`parityOn S` and `parityOn S (probe j) = w' j` for every coordinate `j : ι`, then any coordinate
where `w j ≠ w' j` fails local-correction consistency with probability at least `1 - 2 * δ`, so
`(1 - 2 * δ) * dist(w, w') ≤ 1 - acceptProb (localCorrectConsistencyTest probe) (Sum.elim w pf)`. -/
theorem one_sub_two_mul_mul_hammingDist_le_one_sub_acceptProb_localCorrect {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {probe : ι → κ → Bool} {S : Finset κ} {w w' : ι → Bool} {pf : (κ → Bool) → Bool} {δ : ℝ}
    (hδ : (hammingDist pf (parityOn S) : ℝ) / 2 ^ Fintype.card κ ≤ δ)
    (hprobe : ∀ j : ι, parityOn S (probe j) = w' j) :
    (1 - 2 * δ) * ((hammingDist w w' : ℝ) / Fintype.card ι) ≤
      1 - (localCorrectConsistencyTest probe).acceptProb (Sum.elim w pf) := by
  classical
  have hcoord (j : ι) :
      (if w j ≠ w' j then 1 - 2 * δ else (0 : ℝ)) ≤
        1 - 𝔼 y : κ → Bool, if selfCorrect pf (probe j) y = w j then (1 : ℝ) else 0 := by
    by_cases hne : w j ≠ w' j
    · rw [ite_eq_left hne]
      have hsc := one_sub_two_mul_le_expect_selfCorrect hδ (probe j)
      rw [hprobe j] at hsc
      have hdisj : (𝔼 y : κ → Bool, if selfCorrect pf (probe j) y = w j then (1 : ℝ) else 0) +
          (𝔼 y : κ → Bool, if selfCorrect pf (probe j) y = w' j then (1 : ℝ) else 0) ≤ 1 := by
        rw [← expect_add_distrib]
        refine Finset.expect_le univ_nonempty fun y _ => ?_
        by_cases h1 : selfCorrect pf (probe j) y = w j
        · simp [h1, hne]
        · split_ifs <;> norm_num
      linarith
    · rw [ite_eq_right hne]
      have hle1 : (𝔼 y : κ → Bool, if selfCorrect pf (probe j) y = w j then (1 : ℝ) else 0) ≤
          1 :=
        Finset.expect_le univ_nonempty fun y _ => by split_ifs <;> norm_num
      linarith
  have havg : (𝔼 j : ι, if w j ≠ w' j then 1 - 2 * δ else (0 : ℝ)) =
      (1 - 2 * δ) * ((hammingDist w w' : ℝ) / Fintype.card ι) := by
    have hrw : (fun j : ι => if w j ≠ w' j then 1 - 2 * δ else (0 : ℝ)) =
        fun j : ι => (1 - 2 * δ) * (if w j ≠ w' j then (1 : ℝ) else 0) := by
      funext j
      split_ifs <;> ring
    rw [hrw, ← Finset.mul_expect, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
    rfl
  have hexp := Finset.expect_le_expect (s := univ) fun j _ => hcoord j
  rw [havg, Finset.expect_sub_distrib, Finset.expect_const univ_nonempty,
    ← acceptProb_localCorrectConsistencyTest] at hexp
  exact hexp

end LocalCorrectConsistency

/-! ### Theorem 7.16: 3-query, length-`2^(2^n)` PCPP for any string property -/

section LongCodePCPP

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The **3-query, length-`2^(2^n)` Long-Code PCPP tester** for a string property
`S : Finset (ι → Bool)` [O'Donnell, Theorem 7.16, pp. 181–182][ODonnell2014]: with probability
`1 / 2` tests that the proof `pf : ((ι → Bool) → Bool) → Bool` lies in the dictator subclass
`{longCode w | w ∈ S}` using `dictatorSubclassTest S`, and with probability `1 / 2` checks
local-correction consistency of `pf` at `X^(j) = (fun y => y j)` against `w j`. -/
@[expose] def longCodePcppTest (S : Finset (ι → Bool)) :
    LocalTest (ι ⊕ ((ι → Bool) → Bool))
      (Bool ×
        ((Bool ×
            ((Bool ×
                ((((ι → Bool) → Bool) × ((ι → Bool) → Bool)) ×
                  ((ι → Bool) → Equiv.Perm (Fin 3)))) ×
              ((ι → Bool) → Bool))) ×
          (ι × ((ι → Bool) → Bool))))
      (Fin 3) Bool :=
  LocalTest.mix fun b =>
    if b then ((dictatorSubclassTest S).map Sum.inr).comapRand Prod.fst
    else (localCorrectConsistencyTest (fun j (y : ι → Bool) => y j)).comapRand Prod.snd

/-- **Theorem 7.16** [O'Donnell, §7.2, pp. 181–182][ODonnell2014]: for any string property
`S : Finset (ι → Bool)` over a nonempty finite coordinate set `ι`, `longCodePcppTest S` is a
3-query, length-`2^(2^|ι|)` PCPP system for `S` with rejection rate `1 / 1000`. -/
theorem isPCPP_longCodePcppTest [Nonempty ι] (S : Finset (ι → Bool)) :
    (longCodePcppTest S).IsPCPP (S : Set (ι → Bool)) (1 / 1000) where
  lam_pos := by norm_num
  complete w hw := by
    refine ⟨longCode w, ?_⟩
    rw [longCodePcppTest, LocalTest.acceptProb_mix, Fintype.expect_eq_sum_div_card]
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, ite_true, Bool.false_eq_true,
      ite_false, LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd,
      LocalTest.acceptProb_map]
    have hcomp : Sum.elim w (longCode w) ∘ Sum.inr = longCode w := rfl
    have h1 : (dictatorSubclassTest S).acceptProb (longCode w) = 1 :=
      (isLocalTester_dictatorSubclassTest S).complete _ ⟨w, hw, rfl⟩
    have h2 : (localCorrectConsistencyTest (fun j (y : ι → Bool) => y j)).acceptProb
        (Sum.elim w (longCode w)) = 1 := by
      rw [acceptProb_localCorrectConsistencyTest]
      have hsc (j : ι) (y : (ι → Bool) → Bool) :
          selfCorrect (longCode w) (fun z => z j) y = w j := by
        rw [show longCode w = parityOn ({w} : Finset (ι → Bool)) from
          (funext (parityOn_singleton w)).symm, selfCorrect_parityOn, parityOn_singleton]
      simp [hsc]
    rw [hcomp, h1, h2]
    norm_num
  sound w pf ε hε0 hε1 hacc := by
    rw [longCodePcppTest] at hacc
    have hsub₁ := LocalTest.one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix_apply
      (fun b => if b then ((dictatorSubclassTest S).map Sum.inr).comapRand Prod.fst else
        (localCorrectConsistencyTest (fun j (y : ι → Bool) => y j)).comapRand Prod.snd)
      (Sum.elim w pf) true
    have hsub₂ := LocalTest.one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix_apply
      (fun b => if b then ((dictatorSubclassTest S).map Sum.inr).comapRand Prod.fst else
        (localCorrectConsistencyTest (fun j (y : ι → Bool) => y j)).comapRand Prod.snd)
      (Sum.elim w pf) false
    simp only [ite_true, Bool.false_eq_true, ite_false, Fintype.card_bool, Nat.cast_ofNat,
      LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd,
      LocalTest.acceptProb_map] at hsub₁ hsub₂
    have hcomp : Sum.elim w pf ∘ Sum.inr = pf := rfl
    rw [hcomp] at hsub₁
    have hdict : 1 - (1 / 100 : ℝ) * ((1 / 5 : ℝ) * ε) ≤ (dictatorSubclassTest S).acceptProb pf :=
      by linarith
    obtain ⟨_, ⟨w', hw', rfl⟩, hdist_pf⟩ :=
      (isLocalTester_dictatorSubclassTest S).sound pf ((1 / 5 : ℝ) * ε)
        (by linarith) (by linarith) hdict
    have hdist_par : (hammingDist pf (parityOn ({w'} : Finset (ι → Bool))) : ℝ) /
        2 ^ Fintype.card (ι → Bool) ≤ (1 / 5 : ℝ) * ε := by
      have hlc : parityOn ({w'} : Finset (ι → Bool)) = longCode w' := funext (parityOn_singleton w')
      rw [hlc]
      simpa only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using hdist_pf
    have hmk := one_sub_two_mul_mul_hammingDist_le_one_sub_acceptProb_localCorrect
      (probe := fun j (y : ι → Bool) => y j) (w := w) (w' := w')
      hdist_par (fun j => by simp [parityOn_singleton])
    refine ⟨w', hw', ?_⟩
    nlinarith

omit [DecidableEq ι] in
/-- **Theorem 7.16 (arbitrary `Set` form)** [O'Donnell, §7.2, p. 181][ODonnell2014]: every string
property `C : Set (ι → Bool)` over a nonempty finite coordinate type `ι` has a 3-query,
length-`2^(2^|ι|)` PCPP system with rejection rate `1 / 1000`. -/
theorem exists_isPCPP_of_set [Nonempty ι] (C : Set (ι → Bool)) :
    ∃ (R : Type u) (_ : Fintype R) (T : LocalTest (ι ⊕ ((ι → Bool) → Bool)) R (Fin 3) Bool),
      T.IsPCPP C (1 / 1000) := by
  classical
  refine ⟨_, inferInstance, longCodePcppTest C.toFinset, ?_⟩
  simpa only [Set.coe_toFinset] using isPCPP_longCodePcppTest C.toFinset

end LongCodePCPP

/-! ### Exercise 7.15: 3-query local tester for linear and affine subspace character classes -/

section AffineSubspaceBLR

variable {ι : Type*} [Fintype ι]

/-- The **affine-subspace character class** `{χ_γ | γ ∈ a + Hᗮ}`
[O'Donnell, Exercise 7.15, p. 197][ODonnell2014]: Boolean parity functions `hadamardCode γ` whose
index `γ` lies in the coset `a + orthogonal H` (taking `a = 0` gives `{χ_γ | γ ∈ Hᗮ}`). -/
@[expose] def affineSubspaceCharacters (H : Submodule Bool (ι → Bool)) (a : ι → Bool) :
    Set ((ι → Bool) → Bool) :=
  {f | ∃ γ : ι → Bool, γ + a ∈ orthogonal H ∧ f = hadamardCode γ}

/-- The **3-query affine-subspace BLR test** [O'Donnell, Exercise 7.15, p. 197][ODonnell2014]:
samples independent uniformly random `x, y : ι → Bool` and `h ∈ H`, queries `f x`, `f y`, and
`f (x + y + h)`, and accepts iff `(f x ^^ f y ^^ f (x + y + h)) = a ⬝ᵥ h`. -/
@[expose] def affineSubspaceBlrTest (H : Submodule Bool (ι → Bool)) (a : ι → Bool) :
    LocalTest (ι → Bool) (((ι → Bool) × (ι → Bool)) × H) (Fin 3) Bool where
  query
    | ((x, y), h) => ![x, y, x + y + h.val]
  Accepts
    | (_, h), q => (q 0 ^^ q 1 ^^ q 2) = a ⬝ᵥ h.val

variable [DecidableEq ι]

/-- **Exercise 7.15 (exact Fourier formula)**: the acceptance probability of
`affineSubspaceBlrTest H a` on `f` is `1 / 2 + 1 / 2 ∑_{γ ∈ a + Hᗮ} f̂(γ)^3`. -/
theorem acceptProb_affineSubspaceBlrTest (H : Submodule Bool (ι → Bool))
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ orthogonal H)] (a : ι → Bool)
    (f : (ι → Bool) → Bool) :
    (affineSubspaceBlrTest H a).acceptProb f =
      1 / 2 + 1 / 2 *
        ∑ S with supportEquiv.symm S + a ∈ orthogonal H,
          fourierCoeff (fun x => signVal (f x)) S ^ 3 := by
  classical
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set G : (ι → Bool) → ℝ := fun z => 𝔼 h : H, signVal (a ⬝ᵥ h.val) * F (z + h.val)
  have hind (u v w c : Bool) :
      (if (u ^^ v ^^ w) = c then (1 : ℝ) else 0) =
        1 / 2 + 1 / 2 * (signVal c * (signVal u * signVal v * signVal w)) := by
    cases u <;> cases v <;> cases w <;> cases c <;> norm_num [signVal]
  have hacc : (affineSubspaceBlrTest H a).acceptProb f =
      1 / 2 + 1 / 2 * 𝔼 z : ι → Bool, G z * convolution F F z := by
    rw [LocalTest.acceptProb, Fintype.expect_prod_type, Fintype.expect_prod_type]
    have hpt (x y : ι → Bool) (h : H) :
        (if (affineSubspaceBlrTest H a).Passes f ((x, y), h) then (1 : ℝ) else 0) =
          1 / 2 + 1 / 2 * (F x * F y * (signVal (a ⬝ᵥ h.val) * F (x + y + h.val))) := by
      simp only [LocalTest.Passes, affineSubspaceBlrTest, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hind, F]
      ring
    simp_rw [hpt, expect_add_distrib, ← mul_expect, Fintype.expect_const]
    congr 2
    have hswap (x : ι → Bool) :
        (𝔼 y : ι → Bool, F x * F y * G (x + y)) = 𝔼 z : ι → Bool, G z * (F x * F (x + z)) := by
      refine (Fintype.expect_equiv (Equiv.addLeft x) _ _ fun y => ?_).symm
      change G y * (F x * F (x + y)) = F x * F (x + y) * G (x + (x + y))
      rw [← add_assoc, show x + x = 0 from funext fun _ => BooleanRing.add_self _, zero_add,
        mul_comm]
    change (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, F x * F y * G (x + y)) = _
    simp_rw [hswap]
    rw [Finset.expect_comm]
    refine expect_congr rfl fun z _ => ?_
    rw [convolution, ← Finset.mul_expect]
    exact congrArg (G z * ·) (expect_congr rfl fun x _ => by rw [add_comm x z])
  have hG : G = fun z =>
      ∑ T, (if supportEquiv.symm T + a ∈ orthogonal H then fourierCoeff F T else 0) *
        chi ℝ T z := by
    funext z
    simp only [G]
    conv_lhs => arg 2; ext h; rw [← sum_fourierCoeff_mul_chi F (z + h.val), mul_sum]
    rw [expect_sum_comm]
    refine sum_congr rfl fun S _ => ?_
    have hterm (h : H) : signVal (a ⬝ᵥ h.val) * (fourierCoeff F S * chi ℝ S (z + h.val)) =
        (fourierCoeff F S * chi ℝ S z) * chi ℝ (supportEquiv (supportEquiv.symm S + a)) h.val := by
      have hsign_add (b₁ b₂ : Bool) : signVal (b₁ + b₂) = signVal b₁ * signVal b₂ :=
        signVal_xor b₁ b₂
      rw [chi_add, supportEquiv_apply, ← signVal_dotProduct, add_dotProduct, hsign_add,
        signVal_dotProduct (supportEquiv.symm S) h.val, ← supportEquiv_apply,
        Equiv.apply_symm_apply]
      ring
    simp_rw [hterm, ← mul_expect, expect_chi_submodule]
    split_ifs <;> ring
  rw [hacc, expect_mul_eq_sum_fourierCoeff_mul]
  congr 2
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [hG, fourierCoeff_sum_mul_chi, fourierCoeff_convolution]
  split_ifs <;> ring

/-- **Exercise 7.15 (conditional rate `1`)**: whenever at least one character in `a + Hᗮ` has
nonnegative correlation with `f`, `affineSubspaceBlrTest H a` achieves rejection rate `1`. -/
theorem exists_hammingDist_affineSubspaceCharacters_le_of_nonneg_max
    (H : Submodule Bool (ι → Bool)) [DecidablePred (· ∈ H)] (a : ι → Bool)
    {f : (ι → Bool) → Bool} {ε : ℝ}
    (hnonneg : ∃ γ : ι → Bool, γ + a ∈ orthogonal H ∧
      0 ≤ fourierCoeff (fun x => signVal (f x)) (supportEquiv γ))
    (hacc : 1 - ε ≤ (affineSubspaceBlrTest H a).acceptProb f) :
    ∃ g ∈ affineSubspaceCharacters H a,
      (hammingDist f g : ℝ) / Fintype.card (ι → Bool) ≤ ε := by
  classical
  rw [acceptProb_affineSubspaceBlrTest] at hacc
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set A := univ.filter fun S : Finset ι => supportEquiv.symm S + a ∈ orthogonal H
  obtain ⟨γ₀, hγ₀, hpos₀⟩ := hnonneg
  have hγ₀mem : supportEquiv γ₀ ∈ A := by
    simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    exact hγ₀
  obtain ⟨S, hSmem, hSmax⟩ := A.exists_max_image (fourierCoeff F) ⟨supportEquiv γ₀, hγ₀mem⟩
  have hSorth : supportEquiv.symm S + a ∈ orthogonal H := (Finset.mem_filter.mp hSmem).2
  have hpos : 0 ≤ fourierCoeff F S := hpos₀.trans (hSmax (supportEquiv γ₀) hγ₀mem)
  have hcube : ∑ T ∈ A, fourierCoeff F T ^ 3 ≤ fourierCoeff F S := by
    calc ∑ T ∈ A, fourierCoeff F T ^ 3
        ≤ ∑ T ∈ A, fourierCoeff F S * fourierCoeff F T ^ 2 :=
          sum_le_sum fun T hT => by
            rw [pow_succ, mul_comm]
            exact mul_le_mul_of_nonneg_right (hSmax T hT) (sq_nonneg _)
      _ = fourierCoeff F S * ∑ T ∈ A, fourierCoeff F T ^ 2 := (mul_sum _ _ _).symm
      _ ≤ fourierCoeff F S * ∑ T : Finset ι, fourierCoeff F T ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun T => sq_nonneg _) hpos
      _ = fourierCoeff F S := by rw [sum_fourierCoeff_sq_signVal, mul_one]
  have hpar : hadamardCode (supportEquiv.symm S) = parityOn S := by
    rw [hadamardCode_eq_parityOn]
    exact congrArg parityOn (Equiv.apply_symm_apply supportEquiv S)
  have hc := fourierCoeff_signVal f S
  rw [mul_div_assoc] at hc
  refine ⟨hadamardCode (supportEquiv.symm S), ⟨supportEquiv.symm S, hSorth, rfl⟩, ?_⟩
  rw [hpar, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  linarith

/-- **Exercise 7.15 (sharp unconditional rate `3 / 4`, source corrected)**
[O'Donnell, Exercise 7.15(a)–(b), p. 197][ODonnell2014]: for any subspace `H ≤ 𝔽₂^n` and shift
`a ∈ 𝔽₂^n`, `affineSubspaceBlrTest H a` is a 3-query local tester for
`affineSubspaceCharacters H a` with rejection rate `3 / 4`. -/
theorem isLocalTester_affineSubspaceBlrTest (H : Submodule Bool (ι → Bool))
    [DecidablePred (· ∈ H)] (a : ι → Bool) :
    (affineSubspaceBlrTest H a).IsLocalTester (affineSubspaceCharacters H a) (3 / 4) where
  lam_pos := by norm_num
  complete := by
    classical
    rintro _ ⟨γ, hγ, rfl⟩
    rw [acceptProb_affineSubspaceBlrTest]
    have hpar : hadamardCode γ = parityOn (supportEquiv γ) := hadamardCode_eq_parityOn γ
    have hcoeff (S : Finset ι) :
        fourierCoeff (fun x => signVal (hadamardCode γ x)) S =
          if S = supportEquiv γ then 1 else 0 := by
      rw [hpar, fourierCoeff_signVal_parityOn, eq_comm]
    simp_rw [hcoeff]
    have hmem : supportEquiv γ ∈ (univ.filter fun S : Finset ι =>
        supportEquiv.symm S + a ∈ orthogonal H) := by
      simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      exact hγ
    rw [Finset.sum_eq_single (supportEquiv γ)
      (fun S _ hne => by simp only [ite_eq_right hne, zero_pow (by decide : 3 ≠ 0)])
      (fun h => (h hmem).elim)]
    norm_num
  sound f ε hε0 _ hacc := by
    classical
    set F : (ι → Bool) → ℝ := fun x => signVal (f x)
    set A := univ.filter fun S : Finset ι => supportEquiv.symm S + a ∈ orthogonal H
    have hAne : A.Nonempty := ⟨supportEquiv a, by
      simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
      rw [show a + a = 0 from funext fun _ => BooleanRing.add_self _]
      exact Submodule.zero_mem _⟩
    obtain ⟨S, hSmem, hSmax⟩ := A.exists_max_image (fourierCoeff F) hAne
    have hSorth : supportEquiv.symm S + a ∈ orthogonal H := (Finset.mem_filter.mp hSmem).2
    by_cases hpos : 0 ≤ fourierCoeff F S
    · exact exists_hammingDist_affineSubspaceCharacters_le_of_nonneg_max H a
        ⟨supportEquiv.symm S, hSorth, by rwa [Equiv.apply_symm_apply]⟩ (by linarith)
    · push Not at hpos
      rw [acceptProb_affineSubspaceBlrTest] at hacc
      have hcube : ∑ T ∈ A, fourierCoeff F T ^ 3 ≤ fourierCoeff F S ^ 3 := by
        have hle0 (T : Finset ι) (hT : T ∈ A) : fourierCoeff F T ^ 3 ≤ 0 := by
          have hTle : fourierCoeff F T ≤ 0 := (hSmax T hT).trans hpos.le
          nlinarith [sq_nonneg (fourierCoeff F T)]
        rw [← Finset.add_sum_erase _ _ hSmem]
        have hrest : ∑ T ∈ A.erase S, fourierCoeff F T ^ 3 ≤ 0 :=
          Finset.sum_nonpos fun T hT => hle0 T (Finset.mem_of_mem_erase hT)
        linarith
      have hpar : hadamardCode (supportEquiv.symm S) = parityOn S := by
        rw [hadamardCode_eq_parityOn]
        exact congrArg parityOn (Equiv.apply_symm_apply supportEquiv S)
      have hc := fourierCoeff_signVal f S
      rw [mul_div_assoc] at hc
      have hcubic : 1 - fourierCoeff F S ^ 3 =
          (1 - fourierCoeff F S) * ((fourierCoeff F S + 1 / 2) ^ 2 + 3 / 4) := by ring
      have hnonneg : (0 : ℝ) ≤ 1 - fourierCoeff F S := by linarith
      refine ⟨hadamardCode (supportEquiv.symm S), ⟨supportEquiv.symm S, hSorth, rfl⟩, ?_⟩
      rw [hpar, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [sq_nonneg (fourierCoeff F S + 1 / 2)]

/-- **Exercise 7.15 (source correction and sharpness of `3 / 4`)**: O'Donnell's Exercise 7.15(a)
asks for rejection rate `1` using the test `⟨φ_H * f, f * f⟩`, but for `H = ⊤` on `𝔽₂^2`
(`Hᗮ = {0}`) and `f = OR₂`, `affineSubspaceBlrTest ⊤ 0` rejects with probability
`9 / 16 = (3 / 4) * dist(OR₂, 0)`, so it fails to be a local tester for every rate `lam > 3 / 4`
(in particular `lam = 1`). -/
theorem not_isLocalTester_affineSubspaceBlrTest_of_gt_three_fourths
    [DecidablePred (· ∈ (⊤ : Submodule Bool (Fin 2 → Bool)))] {lam : ℝ} (hlam : 3 / 4 < lam) :
    ¬(affineSubspaceBlrTest (⊤ : Submodule Bool (Fin 2 → Bool)) 0).IsLocalTester
      (affineSubspaceCharacters (⊤ : Submodule Bool (Fin 2 → Bool)) 0) lam := by
  intro hT
  classical
  let f : (Fin 2 → Bool) → Bool := fun x => x 0 || x 1
  have horth : ∀ γ : Fin 2 → Bool, γ + 0 ∈ orthogonal (⊤ : Submodule Bool (Fin 2 → Bool)) →
      γ = 0 := by
    intro γ hγ
    rw [add_zero, mem_orthogonal] at hγ
    funext i
    have hi := hγ (Pi.single i true) trivial
    rw [dotProduct_comm, ← hadamardCode_apply, hadamardCode_single] at hi
    exact hi
  have hcoeff0 : fourierCoeff (fun x : Fin 2 → Bool => signVal (f x)) ∅ = -(1 / 2 : ℝ) := by
    rw [fourierCoeff_empty, Fintype.expect_eq_sum_div_card]
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x => (x 0, x 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun x => funext fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsum : (∑ x : Fin 2 → Bool, signVal (f x)) = (-2 : ℝ) := by
      rw [Fintype.sum_equiv e (fun x => signVal (f x))
          (fun p : Bool × Bool => signVal (p.1 || p.2)) (fun _ => rfl), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, signVal]
      norm_num
    rw [hsum]
    norm_num [Fintype.card_fun]
  have hacc : (affineSubspaceBlrTest (⊤ : Submodule Bool (Fin 2 → Bool)) 0).acceptProb f =
      7 / 16 := by
    rw [acceptProb_affineSubspaceBlrTest]
    have hflt : (univ.filter fun S : Finset (Fin 2) =>
        supportEquiv.symm S + 0 ∈ orthogonal (⊤ : Submodule Bool (Fin 2 → Bool))) = {∅} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        have := horth _ h
        simpa [this] using (Equiv.apply_symm_apply supportEquiv S).symm
      · rintro rfl
        rw [add_zero, mem_orthogonal]
        intro x _
        change x ⬝ᵥ (0 : Fin 2 → Bool) = 0
        exact dotProduct_zero x
    rw [hflt, sum_singleton, hcoeff0]
    norm_num
  have hlam_pos : 0 < lam := by linarith
  have hε0 : (0 : ℝ) ≤ (9 / 16 : ℝ) / lam := by positivity
  have hε1 : (9 / 16 : ℝ) / lam ≤ 1 := (div_le_one hlam_pos).mpr (by linarith)
  have hacc' : 1 - lam * ((9 / 16 : ℝ) / lam) ≤
      (affineSubspaceBlrTest (⊤ : Submodule Bool (Fin 2 → Bool)) 0).acceptProb f := by
    rw [mul_div_cancel₀ _ hlam_pos.ne', hacc]
    norm_num
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hdist⟩ := hT.sound f ((9 / 16 : ℝ) / lam) hε0 hε1 hacc'
  have hγ0 : γ = 0 := horth γ hγ
  subst hγ0
  have hhd : hammingDist f (hadamardCode (0 : Fin 2 → Bool)) = 3 := by
    change #{x : Fin 2 → Bool | f x ≠ hadamardCode (0 : Fin 2 → Bool) x} = 3
    decide
  rw [hhd, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, le_div_iff₀ hlam_pos] at hdist
  norm_num at hdist
  linarith

end AffineSubspaceBLR

/-! ### Exercise 7.16: 3-query, length-`2^n` PCPP for any affine subspace -/

section AffineSubspacePCPP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An **affine subspace** (coset `a + V`) of `𝔽₂^n`
[O'Donnell, Exercise 7.16, p. 197][ODonnell2014]. -/
@[expose] def affineCoset (V : Submodule Bool (ι → Bool)) (a : ι → Bool) : Set (ι → Bool) :=
  {w | w + a ∈ V}

/-- The **3-query, length-`2^n` PCPP tester for an affine subspace `a + V ⊆ 𝔽₂^n`**
[O'Donnell, Exercise 7.16, p. 197][ODonnell2014]: expects the proof `pf : (ι → Bool) → Bool` to
encode the Hadamard codeword `χ_w = hadamardCode w`; with probability `1 / 2` tests
`pf ∈ affineSubspaceCharacters (orthogonal V) a` using `affineSubspaceBlrTest`, and with
probability `1 / 2` checks local-correction consistency of `pf` at `Pi.single j true` against
`w j`. -/
@[expose] def affineSubspacePcppTest (V : Submodule Bool (ι → Bool)) (a : ι → Bool) :
    LocalTest (ι ⊕ (ι → Bool))
      (Bool × ((((ι → Bool) × (ι → Bool)) × orthogonal V) × (ι × (ι → Bool))))
      (Fin 3) Bool :=
  LocalTest.mix fun b =>
    if b then ((affineSubspaceBlrTest (orthogonal V) a).map Sum.inr).comapRand Prod.fst
    else (localCorrectConsistencyTest (fun j : ι => Pi.single j true)).comapRand Prod.snd

/-- **Exercise 7.16** [O'Donnell, §7.5, p. 197][ODonnell2014]: for any affine subspace
`affineCoset V a ⊆ 𝔽₂^n` over a nonempty finite coordinate set `ι`, `affineSubspacePcppTest V a`
is a 3-query, length-`2^|ι|` PCPP system with universal rejection rate `1 / 16`. -/
theorem isPCPP_affineSubspacePcppTest [Nonempty ι] (V : Submodule Bool (ι → Bool))
    [DecidablePred (· ∈ orthogonal V)] (a : ι → Bool) :
    (affineSubspacePcppTest V a).IsPCPP (affineCoset V a) (1 / 16) where
  lam_pos := by norm_num
  complete w hw := by
    refine ⟨hadamardCode w, ?_⟩
    rw [affineSubspacePcppTest, LocalTest.acceptProb_mix, Fintype.expect_eq_sum_div_card]
    simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, ite_true, Bool.false_eq_true,
      ite_false, LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd,
      LocalTest.acceptProb_map]
    have hcomp : Sum.elim w (hadamardCode w) ∘ Sum.inr = hadamardCode w := rfl
    have hmem : hadamardCode w ∈ affineSubspaceCharacters (orthogonal V) a :=
      ⟨w, by rwa [orthogonal_orthogonal_bool], rfl⟩
    have h1 : (affineSubspaceBlrTest (orthogonal V) a).acceptProb (hadamardCode w) = 1 :=
      (isLocalTester_affineSubspaceBlrTest (orthogonal V) a).complete _ hmem
    have h2 : (localCorrectConsistencyTest (fun j : ι => Pi.single j true)).acceptProb
        (Sum.elim w (hadamardCode w)) = 1 := by
      rw [acceptProb_localCorrectConsistencyTest]
      simp_rw [selfCorrect_hadamardCode, hadamardCode_single]
      simp
    rw [hcomp, h1, h2]
    norm_num
  sound w pf ε hε0 hε1 hacc := by
    let T : Bool → LocalTest (ι ⊕ (ι → Bool))
        ((((ι → Bool) × (ι → Bool)) × orthogonal V) × (ι × (ι → Bool))) (Fin 3) Bool :=
      fun b => if b then ((affineSubspaceBlrTest (orthogonal V) a).map Sum.inr).comapRand Prod.fst
        else (localCorrectConsistencyTest (fun j : ι => Pi.single j true)).comapRand Prod.snd
    change 1 - (1 / 16 : ℝ) * ε ≤ (LocalTest.mix T).acceptProb (Sum.elim w pf) at hacc
    have hsub₁ := LocalTest.one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix_apply T
      (Sum.elim w pf) true
    have hsub₂ := LocalTest.one_sub_acceptProb_le_card_mul_one_sub_acceptProb_mix_apply T
      (Sum.elim w pf) false
    simp only [T, ite_true, Bool.false_eq_true, ite_false, Fintype.card_bool, Nat.cast_ofNat,
      LocalTest.acceptProb_comapRand_fst, LocalTest.acceptProb_comapRand_snd,
      LocalTest.acceptProb_map] at hsub₁ hsub₂
    have hcomp : Sum.elim w pf ∘ Sum.inr = pf := rfl
    rw [hcomp] at hsub₁
    have hblr : 1 - (3 / 4 : ℝ) * ((1 / 6 : ℝ) * ε) ≤
        (affineSubspaceBlrTest (orthogonal V) a).acceptProb pf := by linarith
    obtain ⟨_, ⟨w', hw', rfl⟩, hdist_pf⟩ :=
      (isLocalTester_affineSubspaceBlrTest (orthogonal V) a).sound pf ((1 / 6 : ℝ) * ε)
        (by linarith) (by linarith) hblr
    rw [orthogonal_orthogonal_bool] at hw'
    have hdist_par : (hammingDist pf (parityOn (supportEquiv w')) : ℝ) / 2 ^ Fintype.card ι ≤
        (1 / 6 : ℝ) * ε := by
      have hhd : parityOn (supportEquiv w') = hadamardCode w' := (hadamardCode_eq_parityOn w').symm
      rw [hhd]
      simpa only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using hdist_pf
    have hmk := one_sub_two_mul_mul_hammingDist_le_one_sub_acceptProb_localCorrect
      (probe := fun j : ι => Pi.single j true) (w := w) (w' := w')
      hdist_par (fun j => by
        rw [show parityOn (supportEquiv w') = hadamardCode w' from
          (hadamardCode_eq_parityOn w').symm, hadamardCode_single])
    refine ⟨w', hw', ?_⟩
    nlinarith

end AffineSubspacePCPP

end Cslib.BitString
