/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.LowDensityFPSI.ConflictColoring
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod

/-!
# Hamming Threshold Inner-Product Encoding and Ideal Shared-Output IPE Hybrid Fuzzy PSI

Original algebraic formalization of a `±1` multilinear threshold-polynomial inner-product
encoding (motivated by Katz–Sahai–Waters [KatzSahaiWaters2008] and Blass–Noubir
[BlassNoubir2026]) together with an original single-point ideal shared-output IPE / ideal-OR
hybrid fuzzy PSI model, tracked under `#14000`:

1. **Univariate threshold polynomial (`hammingThresholdPoly`)**:
   `P_θ(z) = ∏_{j=0}^{θ} (z - j)` over `ZMod p`. For prime `p` and `n < p`, it vanishes at
   `hammingDist x y` if and only if `hammingDist x y ≤ θ` (`eval_hammingThresholdPoly_eq_zero_iff`);
   the guard `n < p` is sharp (`hammingThresholdPoly_wraparound_false_positive`).
2. **Compact multilinear inner-product linearization (`signEnc`, `hammingIPEVecX`,
   `hammingIPEVecY`)**: reusing `Cslib.BitString.chi` and
   `Cslib.BitString.signInner_eq_card_sub_two_mul_hammingDist`, `signEnc_dotProduct` proves
   `⟨x̂, ŷ⟩ = n - 2 · hammingDist x y` over `ZMod p`, and expanding `P_θ((n - ⟨x̂, ŷ⟩) / 2)` over
   `MonomialIdx n (θ + 1)` (dimension `∑_{j ≤ θ + 1} (n choose j)`, `card_monomialIdx_eq`) gives
   `hammingIPEVecX θ x ⬝ᵥ hammingIPEVecY θ y = P_θ(hammingDist x y)`
   (`dotProduct_hammingIPE_eq_eval`), hence zero if and only if `hammingDist x y ≤ θ` whenever
   `2 < p` and `n < p` (`dotProduct_hammingIPE_eq_zero_iff`), with coefficient depending only on
   subset cardinality (`supersetCount_eq_choose`).
3. **Direct predicate-only vs. aggregated shared-output IPE / ideal-OR hybrid steps
   (`idealIPEBit`, `idealSharedIPE`, `obliviousOR`)**: reusing `LowDensityFPSI.SymmDist`,
   `LowDensityFPSI.fuzzyBit`, and `LowDensityFPSI.matchCount` on `hammingSymmDist n`:
   * *Ideal direct per-element protocol* (`idealDirectIPEPSI`, view `idealDirectView`): exact
     correctness against `hammingFuzzyInter` (`idealDirectIPEPSI_eq_hammingFuzzyInter`), while
     `idealDirectView_eq_shuffleSim`, `card_eq_matchCount_of_mem_support_idealDirectView`,
     `idealDirectView_dist_eq_one_of_matchCount_ne`, and
     `idealDirectView_not_simulatable_of_matchCount_ne` characterize single-query leakage showing
     `idealDirectView` leaks `LowDensityFPSI.matchCount` with statistical distance `1` (no
     simulator beats error `1 / 2`; reusing one shuffle across `k ≥ 2` queries leaks additional
     cross-query correlations).
   * *Ideal aggregated XOR-share protocol* (`idealSharedIPE`, `idealHammingIPEPSI`, `aggSim`):
     composes `m` independent instances of the strictly stronger XOR-secret-shared-output
     predicate-IPE functionality `idealSharedIPE` (delivering `(ρᵢ, idealIPEBit p θ (X i) y ⊕ ρᵢ)`
     so neither party sees `idealIPEBit` in the clear) with `obliviousOR`, recovering
     `[j ∈ hammingFuzzyInter X Y θ]` (`idealHammingIPEPSI_map_snd`) and satisfying zero
     statistical-distance sender privacy (simulating the receiver view from
     `LowDensityFPSI.fuzzyBit` alone, `idealHammingIPEPSI_sender_private_eq_aggSim`).

## Scope and assumption boundary

* **Ideal hybrid step over `idealSharedIPE` and `obliviousOR` (not a concrete `[BlassNoubir2026]`
  or `[KatzSahaiWaters2008]` protocol):** This module does not formalize a concrete pairing- or
  lattice-based IPE scheme (such as [KatzSahaiWaters2008]) nor `[BlassNoubir2026]`'s full
  multi-point weak-simulation protocol or distributed key derivation (the full PDF of
  `[BlassNoubir2026]` was not inspected). Moreover, `idealHammingIPEPSI` assumes the strictly
  stronger XOR-secret-shared-output predicate-IPE functionality `idealSharedIPE` (not plain
  predicate-only `idealIPEBit`, which cannot locally negate the degree-`(θ + 1)` zero test on
  `MonomialIdx n (θ + 1)`) together with the ideal `obliviousOR` functionality. Realizing both
  `idealSharedIPE` and `obliviousOR`, as well as concrete cryptographic IPE instantiation and
  hardness assumptions, remains open under tracking issue `#14000`.
* **Sender privacy only (sender view / receiver privacy unmodeled):**
  `idealHammingIPEPSI_sender_private_eq_aggSim` models only the receiver's view (sender privacy);
  the sender's view and receiver privacy are not modeled here. Likewise, `idealDirectView` and
  `idealDirectView_eq_shuffleSim` characterize single-query leakage for one receiver point `y`
  (reusing a single shuffle across `k ≥ 2` queries leaks cross-query correlation).
* **No input separation or density premise:** Unlike structure-aware/low-density constructions
  motivated by [GarimellaRosulekSingh2022], the algebraic threshold encoding and single-point
  hybrid statements hold for arbitrary overlapping sender and receiver sets `X` and `Y`.
* **`hammingFuzzyInter` vs. `LowDensityFPSI.fuzzyInter`:** `LowDensityFPSI.fuzzyBit` and
  `LowDensityFPSI.matchCount` are reused directly over `hammingSymmDist n`; `hammingFuzzyInter`
  returns `Finset (Fin k)` on an indexed receiver family `Y : Fin k → Fin n → Bool` (matching
  `FuzzyMapping` / `ObliviousRoutingPSI`) rather than `Finset α` on `LowDensityFPSI.fuzzyInter`.

## Main definitions

* `Cslib.Crypto.Protocols.HammingPredicatePSI.hammingThresholdPoly`: univariate threshold
  polynomial `∏_{j=0}^{θ} (X - j)` over `ZMod p`.
* `Cslib.Crypto.Protocols.HammingPredicatePSI.MonomialIdx`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.signEnc`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.supersetCount`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.hammingIPECoeff`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.hammingIPEVecX`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.hammingIPEVecY`: multilinear IPE linearization
  reusing `Cslib.BitString.chi`.
* `Cslib.Crypto.Protocols.HammingPredicatePSI.hammingSymmDist`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.hammingFuzzyInter`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.idealIPEBit`: Hamming pseudometric (`SymmDist`),
  indexed fuzzy intersection, and ideal predicate-only IPE oracle.
* `Cslib.Crypto.Protocols.HammingPredicatePSI.idealDirectIPEPSI`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.idealDirectView`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.shuffleSim`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.idealSharedIPE`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.obliviousOR`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.idealHammingIPEPSI`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.aggSim`: ideal direct predicate-only and aggregated
  shared-output IPE / ideal-OR hybrid steps.

## Main results

* `Cslib.Crypto.Protocols.HammingPredicatePSI.eval_hammingThresholdPoly_eq_zero_iff`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.hammingThresholdPoly_wraparound_false_positive`:
  exact threshold test below `p` and wrap-around counterexample for `p ≤ n`.
* `Cslib.Crypto.Protocols.HammingPredicatePSI.signEnc_dotProduct`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.dotProduct_hammingIPE_eq_eval`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.dotProduct_hammingIPE_eq_zero_iff`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.card_monomialIdx_eq`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.supersetCount_eq_choose`: multilinear inner-product
  characterization, encoding dimension, and symmetric coefficient formula.
* `Cslib.Crypto.Protocols.HammingPredicatePSI.idealDirectIPEPSI_eq_hammingFuzzyInter`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.idealDirectView_eq_shuffleSim`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.card_eq_matchCount_of_mem_support_idealDirectView`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.idealDirectView_dist_eq_one_of_matchCount_ne`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.idealDirectView_not_simulatable_of_matchCount_ne`:
  correctness and match-count leakage of the ideal direct protocol.
* `Cslib.Crypto.Protocols.HammingPredicatePSI.idealHammingIPEPSI_sender_private_eq_aggSim`,
  `Cslib.Crypto.Protocols.HammingPredicatePSI.idealHammingIPEPSI_map_snd`: receiver-view
  simulation from `LowDensityFPSI.fuzzyBit` alone (sender privacy) and exact output recovery for
  the ideal aggregated protocol.

## References

* [E.-O. Blass and G. Noubir, *Assumption-Free Fuzzy PSI via Predicate Encryption*, USENIX Security
  2026 / IACR ePrint 2025/217][BlassNoubir2026].
* [J. Katz, A. Sahai, and B. Waters, *Predicate Encryption Supporting Disjunctions, Polynomial
  Equations, and Inner Products*, EUROCRYPT 2008][KatzSahaiWaters2008].
* [G. Garimella, M. Rosulek, and J. Singh, *Structure-Aware Private Set Intersection, with
  Applications to Fuzzy Matching*, CRYPTO 2022][GarimellaRosulekSingh2022].
-/

public section

namespace Cslib.Crypto.Protocols.HammingPredicatePSI

open Finset Polynomial Cslib.Probability.PMF Cslib.Crypto.Protocols

/-! ### 1. The univariate Hamming threshold polynomial -/

section ThresholdPoly

variable {p n : ℕ}

/-- The **Hamming threshold polynomial** `P_θ(z) = ∏_{j=0}^{θ} (z - j)` over `ZMod p`. -/
@[expose] noncomputable def hammingThresholdPoly (p θ : ℕ) : (ZMod p)[X] :=
  ∏ j ∈ range (θ + 1), (X - C (j : ZMod p))

/-- Evaluating the threshold polynomial: `P_θ(z) = ∏_{j < θ + 1} (z - j)`. -/
theorem eval_hammingThresholdPoly (θ : ℕ) (z : ZMod p) :
    (hammingThresholdPoly p θ).eval z = ∏ j ∈ range (θ + 1), (z - j) := by
  simp [hammingThresholdPoly, eval_prod]

/-- At a natural number `d`, `P_θ(d) = (θ + 1)! · (d choose (θ + 1))`. -/
theorem eval_natCast_hammingThresholdPoly (θ d : ℕ) :
    (hammingThresholdPoly p θ).eval (d : ZMod p) =
      (((θ + 1).factorial * d.choose (θ + 1) : ℕ) : ZMod p) := by
  rw [eval_hammingThresholdPoly, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rcases le_or_gt (θ + 1) d with h | h
  · exact prod_congr rfl fun j hj ↦ by rw [Nat.cast_sub (by rw [mem_range] at hj; omega)]
  · rw [prod_eq_zero (mem_range.2 h) (sub_self _), prod_eq_zero (mem_range.2 h) (by simp)]

/-- Below the characteristic `p`, `P_θ(d) = 0 ↔ d ≤ θ`. -/
theorem eval_natCast_hammingThresholdPoly_eq_zero_iff [Fact p.Prime] {θ d : ℕ} (hd : d < p) :
    (hammingThresholdPoly p θ).eval (d : ZMod p) = 0 ↔ d ≤ θ := by
  rw [eval_hammingThresholdPoly, prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hd] at h
    have := Nat.mod_le j p
    rw [mem_range] at hj
    omega
  · exact fun h ↦ ⟨d, mem_range.2 (by omega), sub_self _⟩

/-- **Exact threshold test.** For prime `p > n`, `P_θ(hammingDist x y) = 0 ↔ hammingDist x y ≤ θ`
for all `x y : Fin n → Bool`. -/
theorem eval_hammingThresholdPoly_eq_zero_iff [Fact p.Prime] (hn : n < p) (θ : ℕ)
    (x y : Fin n → Bool) :
    (hammingThresholdPoly p θ).eval (hammingDist x y : ZMod p) = 0 ↔ hammingDist x y ≤ θ :=
  eval_natCast_hammingThresholdPoly_eq_zero_iff
    (lt_of_le_of_lt (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)) hn)

private theorem eval_natCast_self_hammingThresholdPoly (θ : ℕ) :
    (hammingThresholdPoly p θ).eval (p : ZMod p) = 0 := by
  rw [eval_hammingThresholdPoly]
  exact prod_eq_zero (mem_range.2 (Nat.succ_pos θ)) (by rw [ZMod.natCast_self]; simp)

/-- **Necessity of `n < p`.** If `p ≤ n` and `θ < p`, `0ⁿ` and `1ᵖ0ⁿ⁻ᵖ` are at Hamming distance
`p > θ`, yet `P_θ` vanishes at `p` by wrap-around modulo `p`. -/
theorem hammingThresholdPoly_wraparound_false_positive {θ : ℕ} (hpn : p ≤ n) (hθ : θ < p) :
    ∃ x y : Fin n → Bool, hammingDist x y = p ∧ θ < hammingDist x y ∧
      (hammingThresholdPoly p θ).eval (hammingDist x y : ZMod p) = 0 := by
  have hd : hammingDist (fun _ : Fin n ↦ false) (fun i ↦ decide ((i : ℕ) < p)) = p := by
    simp [hammingDist, Fin.card_filter_val_lt, min_eq_right hpn]
  refine ⟨_, _, hd, ?_, ?_⟩
  · rw [hd]
    exact hθ
  · rw [hd]
    exact eval_natCast_self_hammingThresholdPoly θ

end ThresholdPoly

/-! ### 2. Compact multilinear inner-product linearization -/

section Linearization

variable {p n : ℕ}

/-- Monomial indices: the subsets of `Fin n` with at most `k` elements. -/
abbrev MonomialIdx (n k : ℕ) : Type := {S : Finset (Fin n) // S.card ≤ k}

/-- The `±1` encoding `x̂ᵢ = (-1)^{xᵢ}` of a bit string in `ZMod p`. -/
@[expose] def signEnc (p : ℕ) (x : Fin n → Bool) (i : Fin n) : ZMod p :=
  if x i then -1 else 1

/-- The number of `k`-subsets of `Fin n` containing `S`. -/
@[expose] def supersetCount (n k : ℕ) (S : Finset (Fin n)) : ℕ :=
  #{T ∈ powersetCard k univ | S ⊆ T}

/-- The coefficient `(θ + 1)! · 2^{-(θ + 1)} · (-1)^{|S|} · #{T ⊇ S : |T| = θ + 1}` of the
monomial `∏_{i ∈ S} x̂ᵢ ŷᵢ` in the multilinearization of `P_θ((n - ⟨x̂, ŷ⟩) / 2)`. -/
@[expose] def hammingIPECoeff (p θ : ℕ) (S : Finset (Fin n)) : ZMod p :=
  ((θ + 1).factorial : ZMod p) * (2 : ZMod p)⁻¹ ^ (θ + 1) * (-1) ^ S.card *
    (supersetCount n (θ + 1) S : ZMod p)

/-- The sender-side (ciphertext attribute) vector: `S ↦ c_S · ∏_{i ∈ S} x̂ᵢ` using
`Cslib.BitString.chi`. -/
@[expose] def hammingIPEVecX {p : ℕ} (θ : ℕ) (x : Fin n → Bool) :
    MonomialIdx n (θ + 1) → ZMod p :=
  fun S ↦ hammingIPECoeff p θ S.val * Cslib.BitString.chi (ZMod p) S.val x

/-- The receiver-side (key predicate) vector: `S ↦ ∏_{i ∈ S} ŷᵢ` using `Cslib.BitString.chi`. -/
@[expose] def hammingIPEVecY {p : ℕ} (θ : ℕ) (y : Fin n → Bool) :
    MonomialIdx n (θ + 1) → ZMod p :=
  fun S ↦ Cslib.BitString.chi (ZMod p) S.val y

/-- The product of two `±1` encodings is `1 - 2 · [xᵢ ≠ yᵢ]`. -/
theorem signEnc_mul_signEnc (x y : Fin n → Bool) (i : Fin n) :
    signEnc p x i * signEnc p y i = 1 - 2 * (if x i ≠ y i then 1 else 0) := by
  unfold signEnc
  cases x i <;> cases y i <;> norm_num

/-- **The `±1` inner product** is `⟨x̂, ŷ⟩ = n - 2 · hammingDist x y`, derived from
`Cslib.BitString.signInner_eq_card_sub_two_mul_hammingDist`. -/
theorem signEnc_dotProduct (x y : Fin n → Bool) :
    signEnc p x ⬝ᵥ signEnc p y = n - 2 * (hammingDist x y : ZMod p) := by
  have hcast := congrArg (fun k : ℤ ↦ (k : ZMod p))
    (Cslib.BitString.signInner_eq_card_sub_two_mul_hammingDist x y)
  rw [Int.cast_sub, Int.cast_natCast, Fintype.card_fin, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast] at hcast
  refine Eq.trans ?_ hcast
  simp only [dotProduct, Cslib.BitString.signInner, Int.cast_sum, Int.cast_mul, signEnc]
  refine sum_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> simp

/-- The Hamming distance recovered from the `±1` inner product: `d = (n - ⟨x̂, ŷ⟩) / 2`. -/
theorem hammingDist_eq_signEnc [Fact p.Prime] (h2 : 2 < p) (x y : Fin n → Bool) :
    (hammingDist x y : ZMod p) = ((n : ZMod p) - signEnc p x ⬝ᵥ signEnc p y) * 2⁻¹ := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_two h2
  rw [signEnc_dotProduct, sub_sub_cancel, mul_comm, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

private theorem one_sub_signEnc_mul [Fact p.Prime] (h2 : 2 < p) (x y : Fin n → Bool)
    (i : Fin n) :
    (1 - signEnc p x i * signEnc p y i) * (2 : ZMod p)⁻¹ = if x i ≠ y i then 1 else 0 := by
  rw [signEnc_mul_signEnc]
  split_ifs
  · have h2ne : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_two h2
    rw [mul_one, sub_sub_cancel, mul_inv_cancel₀ h2ne]
  · simp

private theorem sum_powerset_neg_one_pow (T : Finset (Fin n)) (s : Fin n → ZMod p) :
    ∑ S ∈ T.powerset, (-1) ^ S.card * ∏ i ∈ S, s i = ∏ i ∈ T, (1 - s i) := by
  rw [show ∏ i ∈ T, (1 - s i) = ∏ i ∈ T, (-s i + 1) from prod_congr rfl fun _ _ ↦ by ring,
    prod_add]
  exact sum_congr rfl fun S _ ↦ by rw [prod_neg, prod_const_one, mul_one]

private theorem sum_powersetCard_prod_indicator (x y : Fin n → Bool) (k : ℕ) :
    ∑ T ∈ powersetCard k univ, ∏ i ∈ T, (if x i ≠ y i then (1 : ZMod p) else 0) =
      ((hammingDist x y).choose k : ZMod p) := by
  simp_rw [prod_boole]
  rw [show ((hammingDist x y).choose k : ZMod p) =
      ((#{T ∈ powersetCard k (univ : Finset (Fin n)) | ∀ i ∈ T, x i ≠ y i} : ℕ) : ZMod p)
        from ?_]
  · rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun T _ ↦ by split_ifs <;> simp
  · rw [show {T ∈ powersetCard k (univ : Finset (Fin n)) | ∀ i ∈ T, x i ≠ y i} =
        powersetCard k (univ.filter fun i ↦ x i ≠ y i) from ?_, card_powersetCard]
    · rfl
    · ext T
      simp [mem_powersetCard, subset_iff, and_comm]

private theorem dotProduct_hammingIPE_eq_sum (θ : ℕ) (x y : Fin n → Bool) :
    hammingIPEVecX (p := p) θ x ⬝ᵥ hammingIPEVecY θ y =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ θ + 1),
        hammingIPECoeff p θ S * ∏ i ∈ S, signEnc p x i * signEnc p y i := by
  rw [sum_subtype (p := fun S : Finset (Fin n) ↦ S.card ≤ θ + 1) _ (fun S ↦ by simp)]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [hammingIPEVecX, hammingIPEVecY, Cslib.BitString.chi, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i <;> by_cases hyi : y i <;> simp [signEnc, hxi, hyi]

private theorem sum_hammingIPECoeff_eq (θ : ℕ) (s : Fin n → ZMod p) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ θ + 1),
        hammingIPECoeff p θ S * ∏ i ∈ S, s i =
      ((θ + 1).factorial : ZMod p) * ∑ T ∈ powersetCard (θ + 1) univ,
        (2 : ZMod p)⁻¹ ^ (θ + 1) * ∑ S ∈ T.powerset, (-1) ^ S.card * ∏ i ∈ S, s i := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ θ + 1))
    (s' := fun S ↦ (powersetCard (θ + 1) univ).filter (S ⊆ ·))]
  · refine sum_congr rfl fun S _ ↦ ?_
    rw [sum_const, nsmul_eq_mul, hammingIPECoeff, supersetCount]
    ring
  · intro T S
    simp only [mem_powersetCard, mem_powerset, mem_filter, subset_univ, true_and, mem_univ]
    exact ⟨fun ⟨hT, hS⟩ ↦ ⟨⟨hT, hS⟩, hT ▸ card_le_card hS⟩, fun ⟨h, _⟩ ↦ h⟩

/-- **The inner product is the threshold polynomial.** For prime `p > 2`,
`hammingIPEVecX θ x ⬝ᵥ hammingIPEVecY θ y = P_θ(hammingDist x y)` for all `x, y`. -/
theorem dotProduct_hammingIPE_eq_eval [Fact p.Prime] (h2 : 2 < p) (θ : ℕ)
    (x y : Fin n → Bool) :
    hammingIPEVecX (p := p) θ x ⬝ᵥ hammingIPEVecY θ y =
      (hammingThresholdPoly p θ).eval (hammingDist x y : ZMod p) := by
  have h3 : ∀ T ∈ powersetCard (θ + 1) univ,
      (2 : ZMod p)⁻¹ ^ (θ + 1) *
          ∑ S ∈ T.powerset, (-1) ^ S.card * ∏ i ∈ S, signEnc p x i * signEnc p y i =
        ∏ i ∈ T, (if x i ≠ y i then (1 : ZMod p) else 0) := by
    intro T hT
    rw [sum_powerset_neg_one_pow, ← (mem_powersetCard.1 hT).2, ← prod_const,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by rw [mul_comm]; exact one_sub_signEnc_mul h2 x y i
  rw [dotProduct_hammingIPE_eq_sum, sum_hammingIPECoeff_eq, sum_congr rfl h3,
    sum_powersetCard_prod_indicator, eval_natCast_hammingThresholdPoly, Nat.cast_mul]

/-- **Exact Hamming threshold predicate encoding.** For prime `p` with `2 < p` and `n < p`, and
all `x y : Fin n → Bool`, `hammingIPEVecX θ x ⬝ᵥ hammingIPEVecY θ y = 0 ↔ hammingDist x y ≤ θ`. -/
theorem dotProduct_hammingIPE_eq_zero_iff [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (x y : Fin n → Bool) :
    hammingIPEVecX (p := p) θ x ⬝ᵥ hammingIPEVecY θ y = 0 ↔ hammingDist x y ≤ θ := by
  rw [dotProduct_hammingIPE_eq_eval h2, eval_hammingThresholdPoly_eq_zero_iff hn]

/-- **Dimension of the encoding**: there are `∑_{j ≤ k} (n choose j)` monomial indices. -/
theorem card_monomialIdx_eq (n k : ℕ) :
    Fintype.card (MonomialIdx n k) = ∑ j ∈ range (k + 1), n.choose j := by
  rw [Fintype.card_subtype, card_eq_sum_card_fiberwise (f := Finset.card) (t := range (k + 1))]
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    trans #(powersetCard j (univ : Finset (Fin n)))
    · congr 1
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      omega
    · rw [card_powersetCard, card_univ, Fintype.card_fin]
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hS ⊢
    omega

/-- **Closed form of the coefficients**: a set `S` with `|S| ≤ k` lies in
`(n - |S|) choose (k - |S|)` subsets of size `k`, so `hammingIPECoeff p θ S` depends only on
`|S|`. -/
theorem supersetCount_eq_choose {k : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ k) :
    supersetCount n k S = (n - S.card).choose (k - S.card) := by
  rw [supersetCount, show n - S.card = Sᶜ.card by rw [card_compl, Fintype.card_fin],
    ← card_powersetCard]
  refine card_nbij' (· \ S) (· ∪ S) (fun T hT ↦ ?_) (fun U hU ↦ ?_) (fun T hT ↦ ?_)
    (fun U hU ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
    simp only [mem_coe, mem_powersetCard]
    refine ⟨fun i hi ↦ mem_compl.2 (mem_sdiff.1 hi).2, ?_⟩
    rw [card_sdiff_of_subset hT.2, hT.1]
  · simp only [mem_coe, mem_powersetCard] at hU
    simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, subset_union_right⟩
    rw [card_union_of_disjoint (disjoint_left.2 fun i hi hiS ↦ mem_compl.1 (hU.1 hi) hiS), hU.2]
    omega
  · simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
    exact sdiff_union_of_subset hT.2
  · simp only [mem_coe, mem_powersetCard] at hU
    exact union_sdiff_cancel_right (disjoint_left.2 fun i hi hiS ↦ mem_compl.1 (hU.1 hi) hiS)

end Linearization

/-! ### 3. Ideal predicate-only vs. shared-output IPE / ideal-OR hybrid fuzzy PSI -/

section IdealIPE

variable {p n m k : ℕ}

/-- `LowDensityFPSI.SymmDist` instance for `hammingDist` on `Fin n → Bool`. -/
@[expose] def hammingSymmDist (n : ℕ) : LowDensityFPSI.SymmDist (Fin n → Bool) where
  toFun := hammingDist
  self_zero' := hammingDist_self
  symm' := hammingDist_comm
  triangle' := hammingDist_triangle

/-- Indexed Hamming fuzzy intersection: receiver indices `j : Fin k` within distance `θ` of at
least one sender point `X i` (indexed variant complementing `LowDensityFPSI.fuzzyInter`). -/
@[expose] def hammingFuzzyInter (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) (θ : ℕ) :
    Finset (Fin k) :=
  {j | ∃ i, hammingDist (X i) (Y j) ≤ θ}

/-- Ideal predicate-only IPE zero-test oracle on the threshold inner-product encoding of
`(x, y)`. -/
@[expose] def idealIPEBit (p θ : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (hammingIPEVecX (p := p) θ x ⬝ᵥ hammingIPEVecY θ y = 0)

/-- The ideal predicate-only IPE oracle evaluates `[hammingDist x y ≤ θ]` when `2 < p` and
`n < p`. -/
theorem idealIPEBit_eq [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ) (x y : Fin n → Bool) :
    idealIPEBit p θ x y = decide (hammingDist x y ≤ θ) :=
  decide_eq_decide.2 (dotProduct_hammingIPE_eq_zero_iff h2 hn θ x y)

/-- **Ideal direct per-element IPE fuzzy PSI** (hybrid abstraction, not a concrete cryptographic IPE
scheme): tests each ciphertext-key pair via `idealIPEBit` and outputs receiver indices with at least
one match. -/
@[expose] def idealDirectIPEPSI (p θ : ℕ) (X : Fin m → Fin n → Bool)
    (Y : Fin k → Fin n → Bool) : Finset (Fin k) :=
  {j | ∃ i, idealIPEBit p θ (X i) (Y j) = true}

/-- **Correctness of `idealDirectIPEPSI`:** matches `hammingFuzzyInter` exactly for arbitrary
sender/receiver sets when `2 < p` and `n < p`. -/
theorem idealDirectIPEPSI_eq_hammingFuzzyInter [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) :
    idealDirectIPEPSI p θ X Y = hammingFuzzyInter X Y θ := by
  ext j
  simp [idealDirectIPEPSI, hammingFuzzyInter, idealIPEBit_eq h2 hn]

/-- Receiver view of the ideal direct protocol at receiver point `y`: sender ciphertexts are
uniformly shuffled and `idealIPEBit` reveals every match bit. -/
@[expose] noncomputable def idealDirectView (p θ : ℕ) (X : Fin m → Fin n → Bool)
    (y : Fin n → Bool) : PMF (Fin m → Bool) :=
  (uniformOfFintype (Equiv.Perm (Fin m))).map fun σ i ↦ idealIPEBit p θ (X (σ i)) y

/-- Direct-view simulator from a match count `c`: uniformly shuffled vector with `c` leading ones.
-/
@[expose] noncomputable def shuffleSim (m c : ℕ) : PMF (Fin m → Bool) :=
  (uniformOfFintype (Equiv.Perm (Fin m))).map fun σ i ↦ decide (((σ i : Fin m) : ℕ) < c)

private theorem exists_perm_comp_eq {b b' : Fin m → Bool}
    (h : #{i | b i = true} = #{i | b' i = true}) :
    ∃ τ : Equiv.Perm (Fin m), ∀ i, b (τ i) = b' i := by
  have e₁ : {i // b' i = true} ≃ {i // b i = true} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  have e₂ : {i // ¬ b' i = true} ≃ {i // ¬ b i = true} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_subtype,
        Fintype.card_subtype, h])
  refine ⟨e₁.subtypeCongr e₂, fun i ↦ ?_⟩
  by_cases hi : b' i = true
  · simpa [Equiv.subtypeCongr, hi] using (e₁ ⟨i, hi⟩).property
  · simpa [Equiv.subtypeCongr, hi] using (e₂ ⟨i, hi⟩).property

private theorem card_filter_comp_perm (b : Fin m → Bool) (σ : Equiv.Perm (Fin m)) :
    #{i | b (σ i) = true} = #{i | b i = true} := by
  rw [card_filter, card_filter]
  exact Equiv.sum_comp σ (fun i ↦ if b i = true then 1 else 0)

private theorem card_idealIPEBit_eq [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (y : Fin n → Bool) :
    #{i | idealIPEBit p θ (X i) y = true} =
      LowDensityFPSI.matchCount (hammingSymmDist n) θ X y := by
  rw [LowDensityFPSI.matchCount]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  rw [mem_filter, mem_filter]
  simp [idealIPEBit_eq h2 hn, hammingSymmDist, hammingDist_comm]

/-- **Exact single-query leakage of the ideal direct protocol:** for a single receiver point `y`,
`idealDirectView` equals the simulator from `LowDensityFPSI.matchCount (hammingSymmDist n) θ X y`.
(Reusing one ciphertext shuffle across `k ≥ 2` receiver queries leaks additional cross-query
correlations between matched sender indices.) -/
theorem idealDirectView_eq_shuffleSim [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (y : Fin n → Bool) :
    idealDirectView p θ X y =
      shuffleSim m (LowDensityFPSI.matchCount (hammingSymmDist n) θ X y) := by
  set c := LowDensityFPSI.matchCount (hammingSymmDist n) θ X y
  have hc : #{i : Fin m | decide ((i : ℕ) < c) = true} =
      #{i | idealIPEBit p θ (X i) y = true} := by
    rw [card_idealIPEBit_eq h2 hn]
    simp only [decide_eq_true_eq, Fin.card_filter_val_lt]
    exact min_eq_right ((card_le_univ _).trans_eq (Fintype.card_fin m))
  obtain ⟨τ, hτ⟩ := exists_perm_comp_eq hc
  rw [idealDirectView, shuffleSim]
  relabel_uniform (Equiv.mulLeft τ) with σ
  funext i
  exact (hτ (σ i)).symm

/-- **The ideal direct protocol reveals the match count:** every supported view has exactly
`LowDensityFPSI.matchCount (hammingSymmDist n) θ X y` ones. -/
theorem card_eq_matchCount_of_mem_support_idealDirectView [Fact p.Prime] (h2 : 2 < p)
    (hn : n < p) (θ : ℕ) (X : Fin m → Fin n → Bool) (y : Fin n → Bool)
    {v : Fin m → Bool} (hv : v ∈ (idealDirectView p θ X y).support) :
    #{i | v i = true} = LowDensityFPSI.matchCount (hammingSymmDist n) θ X y := by
  rw [idealDirectView] at hv
  supp_cases hv
  exact (card_filter_comp_perm (fun i ↦ idealIPEBit p θ (X i) y) _).trans
    (card_idealIPEBit_eq h2 hn θ X y)

/-- **Exact statistical leakage of the ideal direct protocol:** if two sender sets `X₁` and `X₂`
have different `LowDensityFPSI.matchCount` at `y`, their `idealDirectView` distributions have
statistical distance `1`. -/
theorem idealDirectView_dist_eq_one_of_matchCount_ne [Fact p.Prime] (h2 : 2 < p) (hn : n < p)
    (θ : ℕ) {X₁ X₂ : Fin m → Fin n → Bool} {y : Fin n → Bool}
    (hne : LowDensityFPSI.matchCount (hammingSymmDist n) θ X₁ y ≠
      LowDensityFPSI.matchCount (hammingSymmDist n) θ X₂ y) :
    dist (idealDirectView p θ X₁ y) (idealDirectView p θ X₂ y) = 1 := by
  refine dist_eq_one_of_disjoint_support (Set.disjoint_left.2 fun v hv₁ hv₂ ↦ ?_)
  have h1 := card_eq_matchCount_of_mem_support_idealDirectView h2 hn θ X₁ y hv₁
  have h2' := card_eq_matchCount_of_mem_support_idealDirectView h2 hn θ X₂ y hv₂
  exact hne (h1.symm.trans h2')

/-- No simulator observing only a common ideal output bit on `X₁, X₂` can simulate both ideal
direct views within error `< 1 / 2` when their match counts differ. -/
theorem idealDirectView_not_simulatable_of_matchCount_ne [Fact p.Prime] (h2 : 2 < p)
    (hn : n < p) (θ : ℕ) {X₁ X₂ : Fin m → Fin n → Bool} {y : Fin n → Bool}
    (hne : LowDensityFPSI.matchCount (hammingSymmDist n) θ X₁ y ≠
      LowDensityFPSI.matchCount (hammingSymmDist n) θ X₂ y)
    (sim : PMF (Fin m → Bool)) {ε : ℝ}
    (h₁ : dist (idealDirectView p θ X₁ y) sim ≤ ε)
    (h₂ : dist (idealDirectView p θ X₂ y) sim ≤ ε) :
    1 / 2 ≤ ε := by
  have htri := (dist_triangle_right (idealDirectView p θ X₁ y)
    (idealDirectView p θ X₂ y) sim).trans (add_le_add h₁ h₂)
  rw [idealDirectView_dist_eq_one_of_matchCount_ne h2 hn θ hne] at htri
  linarith

/-- Ideal **XOR-secret-shared-output predicate-IPE functionality** on `(x, y)` (distinct from, and
strictly stronger than, predicate-only `idealIPEBit`): samples a uniform sender mask `ρ : Bool`
and outputs `(ρ, idealIPEBit p θ x y ⊕ ρ)` so neither party observes `idealIPEBit p θ x y` alone.
Realizing this functionality (rather than plain predicate-only IPE) is open under `#14000`. -/
@[expose] noncomputable def idealSharedIPE (p θ : ℕ) (x y : Fin n → Bool) : PMF (Bool × Bool) :=
  (uniformOfFintype Bool).map fun ρ ↦ (ρ, xor (idealIPEBit p θ x y) ρ)

/-- The ideal oblivious OR on XOR shares `(r, ρ)`: `⋁ᵢ (rᵢ ⊕ ρᵢ)`. Realizing this functionality is
open under `#14000`. -/
@[expose] def obliviousOR (r ρ : Fin m → Bool) : Bool :=
  decide (∃ i, xor (r i) (ρ i) = true)

/-- **Ideal aggregated shared-output IPE / ideal-OR hybrid protocol** for one receiver point `y`
(ideal hybrid over `idealSharedIPE` and `obliviousOR`, not plain predicate-only `idealIPEBit` or a
concrete cryptographic IPE protocol; sender view and receiver privacy are unmodeled): runs `m`
independent copies of `idealSharedIPE` to produce `(ρᵢ, rᵢ)` with
`rᵢ = idealIPEBit p θ (X i) y ⊕ ρᵢ`, evaluates `obliviousOR r ρ`, and outputs the receiver's
view `(r, out)`. -/
@[expose] noncomputable def idealHammingIPEPSI (p θ : ℕ) (X : Fin m → Fin n → Bool)
    (y : Fin n → Bool) : PMF ((Fin m → Bool) × Bool) :=
  (piFin fun i ↦ idealSharedIPE p θ (X i) y).map fun s ↦
    (fun i ↦ (s i).2, obliviousOR (fun i ↦ (s i).2) (fun i ↦ (s i).1))

/-- Ideal receiver-view simulator seeing only the single boolean output bit `out`: uniform
receiver shares paired with `out`. -/
@[expose] noncomputable def aggSim (m : ℕ) (out : Bool) : PMF ((Fin m → Bool) × Bool) :=
  (uniformOfFintype (Fin m → Bool)).map fun r ↦ (r, out)

/-- **Ideal sender privacy via receiver-view simulation (`idealHammingIPEPSI`):** in the
`idealSharedIPE` + `obliviousOR` hybrid, the receiver's view equals `aggSim` evaluated on
`LowDensityFPSI.fuzzyBit` alone, hiding sender multiplicity identically (sender view and receiver
privacy are not modeled). -/
theorem idealHammingIPEPSI_sender_private_eq_aggSim [Fact p.Prime] (h2 : 2 < p) (hn : n < p)
    (θ : ℕ) (X : Fin m → Fin n → Bool) (y : Fin n → Bool) :
    idealHammingIPEPSI p θ X y =
      aggSim m (LowDensityFPSI.fuzzyBit (hammingSymmDist n) θ X y) := by
  set b : Fin m → Bool := fun i ↦ idealIPEBit p θ (X i) y
  have hpi : (piFin fun i ↦ idealSharedIPE p θ (X i) y) =
      (uniformOfFintype (Fin m → Bool)).map fun ρ i ↦ (ρ i, xor (b i) (ρ i)) := by
    simp only [idealSharedIPE, piFin_map, piFin_const, iid_uniformOfFintype, b]
  rw [idealHammingIPEPSI, hpi, PMF.map_comp, aggSim]
  dsimp only [Function.comp_def]
  relabel_uniform (fun (ρ : Fin m → Bool) (i : Fin m) ↦ xor (b i) (ρ i)) with ρ
  refine Prod.ext rfl ?_
  simp only [obliviousOR, LowDensityFPSI.fuzzyBit, hammingSymmDist, idealIPEBit_eq h2 hn,
    Bool.xor_assoc, Bool.xor_self, Bool.xor_false, hammingDist_comm, decide_eq_true_eq, b]
  by_cases h : ∃ i, hammingDist y (X i) ≤ θ <;> simp [h]

/-- **Correctness of `idealHammingIPEPSI`:** the output bit for `Y j` is
`decide (j ∈ hammingFuzzyInter X Y θ)` with probability `1`. -/
theorem idealHammingIPEPSI_map_snd [Fact p.Prime] (h2 : 2 < p) (hn : n < p) (θ : ℕ)
    (X : Fin m → Fin n → Bool) (Y : Fin k → Fin n → Bool) (j : Fin k) :
    (idealHammingIPEPSI p θ X (Y j)).map Prod.snd =
      PMF.pure (decide (j ∈ hammingFuzzyInter X Y θ)) := by
  rw [idealHammingIPEPSI_sender_private_eq_aggSim h2 hn, aggSim, PMF.map_comp]
  have : (Prod.snd ∘ fun r : Fin m → Bool ↦
      (r, LowDensityFPSI.fuzzyBit (hammingSymmDist n) θ X (Y j))) =
      Function.const _ (decide (j ∈ hammingFuzzyInter X Y θ)) := by
    funext r
    simp [LowDensityFPSI.fuzzyBit, hammingFuzzyInter, hammingSymmDist, hammingDist_comm]
  rw [this, PMF.map_const]

end IdealIPE

/-! ### Non-Vacuity and Boundary Witnesses -/

section Witnesses

/-- Concrete `n = 4, θ = 1, p = 11` threshold witness, `p = 3 ≤ 4` wrap-around false positive,
and `p = 2` (`2 < p` necessity) witness: at `p = 2, n = 1, θ = 0`, `(2 : ZMod 2)⁻¹ = 0` collapses
`hammingIPEVecX 0 ![false] ⬝ᵥ hammingIPEVecY 0 ![true] = 0` despite `hammingDist = 1 > 0`. -/
private example :
    let X₁ : Fin 3 → Fin 4 → Bool :=
      ![![false, false, false, false], ![false, false, false, true], ![false, false, true, false]]
    let Y : Fin 3 → Fin 4 → Bool :=
      ![![false, false, true, true], ![true, true, false, false], ![false, false, false, false]]
    Fintype.card (MonomialIdx 4 2) = 11 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, false, false, false] = 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, false, false, true] = 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, false, true, true] ≠ 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![false, true, true, true] ≠ 0 ∧
    hammingIPEVecX (p := 11) 1 ![false, false, false, false] ⬝ᵥ
      hammingIPEVecY 1 ![true, true, true, true] ≠ 0 ∧
    idealDirectIPEPSI 11 1 X₁ Y = {0, 2} ∧
    hammingFuzzyInter X₁ Y 1 = {0, 2} ∧
    (fun j ↦ LowDensityFPSI.matchCount (hammingSymmDist 4) 1 X₁ (Y j)) = ![2, 0, 3] ∧
    (∀ j : Fin 3, (idealHammingIPEPSI 11 1 X₁ (Y j)).map Prod.snd =
      PMF.pure (decide (j ∈ ({0, 2} : Finset (Fin 3))))) ∧
    (1 < hammingDist ![false, false, false, false] ![true, true, true, false] ∧
      (hammingThresholdPoly 3 1).eval
        (hammingDist ![false, false, false, false] ![true, true, true, false] : ZMod 3) = 0) ∧
    (0 < hammingDist ![false] ![true] ∧
      hammingIPEVecX (p := 2) 0 ![false] ⬝ᵥ hammingIPEVecY 0 ![true] = 0) := by
  intro X₁ Y
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hiff := fun y ↦ dotProduct_hammingIPE_eq_zero_iff (p := 11) (by norm_num) (by norm_num) 1
    ![false, false, false, false] y
  have hfi : hammingFuzzyInter X₁ Y 1 = {0, 2} := by decide
  have hd : hammingDist ![false, false, false, false] ![true, true, true, false] = 3 := by decide
  refine ⟨by rw [card_monomialIdx_eq]; decide, (hiff _).2 (by decide), (hiff _).2 (by decide),
    fun h ↦ absurd ((hiff _).1 h) (by decide), fun h ↦ absurd ((hiff _).1 h) (by decide),
    fun h ↦ absurd ((hiff _).1 h) (by decide),
    (idealDirectIPEPSI_eq_hammingFuzzyInter (by norm_num) (by norm_num) 1 _ _).trans hfi, hfi,
    by decide, fun j ↦ hfi ▸ idealHammingIPEPSI_map_snd (by norm_num) (by norm_num) 1 _ _ j,
    ⟨by rw [hd]; norm_num, by rw [hd]; exact eval_natCast_self_hammingThresholdPoly 1⟩,
    by decide, ?_⟩
  simp [dotProduct, hammingIPEVecX, hammingIPECoeff, show (2 : ZMod 2) = 0 from by decide]

/-- Multiplicity-leakage vs. aggregated sender-privacy witness (`n = 4, θ = 1, p = 11`):
`X₁` and `X₂` have the same `LowDensityFPSI.fuzzyBit = true` at `0011` (`matchCount` `2 ≠ 1`), so
`idealDirectView` has statistical distance `1` (no simulator beats `1 / 2`) while
`idealHammingIPEPSI` produces identical distributions. -/
private example :
    let X₁ : Fin 3 → Fin 4 → Bool :=
      ![![false, false, false, false], ![false, false, false, true], ![false, false, true, false]]
    let X₂ : Fin 3 → Fin 4 → Bool :=
      ![![false, false, false, true], ![true, true, true, true], ![true, true, true, false]]
    let y : Fin 4 → Bool := ![false, false, true, true]
    LowDensityFPSI.fuzzyBit (hammingSymmDist 4) 1 X₁ y =
      LowDensityFPSI.fuzzyBit (hammingSymmDist 4) 1 X₂ y ∧
    LowDensityFPSI.matchCount (hammingSymmDist 4) 1 X₁ y = 2 ∧
    LowDensityFPSI.matchCount (hammingSymmDist 4) 1 X₂ y = 1 ∧
    dist (idealDirectView 11 1 X₁ y) (idealDirectView 11 1 X₂ y) = 1 ∧
    (∀ (sim : PMF (Fin 3 → Bool)) (ε : ℝ),
      dist (idealDirectView 11 1 X₁ y) sim ≤ ε →
      dist (idealDirectView 11 1 X₂ y) sim ≤ ε → 1 / 2 ≤ ε) ∧
    idealHammingIPEPSI 11 1 X₁ y = idealHammingIPEPSI 11 1 X₂ y := by
  intro X₁ X₂ y
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hne : LowDensityFPSI.matchCount (hammingSymmDist 4) 1 X₁ y ≠
      LowDensityFPSI.matchCount (hammingSymmDist 4) 1 X₂ y := by decide
  have hfb : LowDensityFPSI.fuzzyBit (hammingSymmDist 4) 1 X₁ y =
      LowDensityFPSI.fuzzyBit (hammingSymmDist 4) 1 X₂ y := by decide
  exact ⟨hfb, by decide, by decide,
    idealDirectView_dist_eq_one_of_matchCount_ne (by norm_num) (by norm_num) 1 hne,
    fun sim _ h₁ h₂ ↦
      idealDirectView_not_simulatable_of_matchCount_ne (by norm_num) (by norm_num) 1 hne sim
        h₁ h₂,
    by rw [idealHammingIPEPSI_sender_private_eq_aggSim (by norm_num) (by norm_num) 1 X₁ y,
      idealHammingIPEPSI_sender_private_eq_aggSim (by norm_num) (by norm_num) 1 X₂ y, hfb]⟩

/-- Negative witness (`n = 2, θ = 0, p = 5`, prime with `2 < p` and `n < p`): predicate-only IPE on
`MonomialIdx 2 1` cannot locally negate the `hammingDist ![false, false] y ≤ 0` zero test (needed
to flip `bᵢ` to `bᵢ ⊕ ρᵢ` when `ρᵢ = true`): any `c : MonomialIdx 2 1 → ZMod 5` vanishing on all
`y` with `hammingDist ![false, false] y > 0` must also vanish at `![false, false]`, confirming
`idealSharedIPE` is strictly stronger than plain predicate-only `idealIPEBit` at degree `θ + 1`. -/
private example :
    ¬ ∃ c : MonomialIdx 2 1 → ZMod 5,
      ∀ y : Fin 2 → Bool,
        (c ⬝ᵥ hammingIPEVecY (p := 5) 0 y = 0 ↔ ¬ hammingDist ![false, false] y ≤ 0) := by
  rintro ⟨c, hc⟩
  let e : MonomialIdx 2 1 := ⟨∅, by decide⟩
  let s0 : MonomialIdx 2 1 := ⟨{0}, by decide⟩
  let s1 : MonomialIdx 2 1 := ⟨{1}, by decide⟩
  have hsum (y : Fin 2 → Bool) :
      c ⬝ᵥ hammingIPEVecY (p := 5) 0 y =
        c e * hammingIPEVecY 0 y e + c s0 * hammingIPEVecY 0 y s0 +
          c s1 * hammingIPEVecY 0 y s1 := by
    have huniv : (Finset.univ : Finset (MonomialIdx 2 1)) = {e, s0, s1} := by decide
    rw [dotProduct, huniv]
    simp [e, s0, s1, add_assoc]
  have h01 : c e + c s0 - c s1 = 0 := by
    have h := (hc ![false, true]).2 (by decide)
    rw [hsum] at h
    simpa [e, s0, s1, hammingIPEVecY, Cslib.BitString.chi, sub_eq_add_neg] using h
  have h10 : c e - c s0 + c s1 = 0 := by
    have h := (hc ![true, false]).2 (by decide)
    rw [hsum] at h
    simpa [e, s0, s1, hammingIPEVecY, Cslib.BitString.chi, sub_eq_add_neg] using h
  have h11 : c e - c s0 - c s1 = 0 := by
    have h := (hc ![true, true]).2 (by decide)
    rw [hsum] at h
    simpa [e, s0, s1, hammingIPEVecY, Cslib.BitString.chi, sub_eq_add_neg] using h
  have h00 : c e + c s0 + c s1 ≠ 0 := by
    have h := mt (hc ![false, false]).1 (by decide)
    rw [hsum] at h
    simpa [e, s0, s1, hammingIPEVecY, Cslib.BitString.chi] using h
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hce : c e = 0 := by
    have h : (2 : ZMod 5) * c e = (c e + c s0 - c s1) + (c e - c s0 + c s1) := by ring
    rw [h01, h10, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h2
  have hc1 : c s1 = 0 := by
    have h : (2 : ZMod 5) * c s1 = (c e - c s0 + c s1) - (c e - c s0 - c s1) := by ring
    rw [h10, h11, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h2
  have hc0 : c s0 = 0 := by
    have h : (2 : ZMod 5) * c s0 = (c e + c s0 - c s1) - (c e - c s0 - c s1) := by ring
    rw [h01, h11, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h2
  exact h00 (by simp [hce, hc0, hc1])

end Witnesses

end Cslib.Crypto.Protocols.HammingPredicatePSI
