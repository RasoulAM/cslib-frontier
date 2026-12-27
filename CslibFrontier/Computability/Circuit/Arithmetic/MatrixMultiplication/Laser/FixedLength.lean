/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Laser.Restriction
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Value
import CslibFrontier.Foundations.Combinatorics.Additive.ThreeAPFreeZMod
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ValueOps
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ValueProduct
import Mathlib.NumberTheory.Bertrand

/-!
# The laser method at a fixed sequence length

One round of the laser method ([Coppersmith and Winograd][CoppersmithWinograd1990], §§6–7;
[Le Gall][LeGall2014], arXiv:1401.7714v1, Appendix A.3) for a tensor `S` with a tight block
decomposition and an `n`-type `c` of blocks with value bounds. If at most `D` compatible
sequences share a marginal sequence with a good one, then, with a prime `p ∈ (6 R D, 12 R D]`
(Bertrand's postulate) where `R > ∑ |a| + ∑ |b|` bounds the tight weights, a 3-AP-free set of
Behrend size in `ZMod p` (`Cslib.Combinatorics.Additive.exists_threeAPFree_zmod_card_ge`), and
the hashing and zeroing-out step
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.exists_isRestriction_unit_tprodPi`), at least
`|T(c)| e^{-4 √(ln p)} / (72 R D)` copies of one block product `⊗_t S_{σ₀ t}` are a restriction of
`S^{⊗ n}`. Taking values gives
`log₂ |T(c)| - log₂ (72 R) - log₂ D - 4 √(ln (12 R D)) / ln 2 + ∑_s c(s) v(s) ≤ n log₂ V_ρ(S)`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.leLogValue_of_card_compat_le`).

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.leLogValue_of_card_compat_le`: the value
  bound at one sequence length `n`.

## References

* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990], §§6–7
* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  Appendix A.3
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser

open Finset Cslib.Tensor Cslib.Probability.PMF

/-- Injective integer weights stay injective modulo a prime larger than twice their total size. -/
private theorem injective_intCast_zmod {ι : Type*} [Fintype ι] {a : ι → ℤ}
    (ha : Function.Injective a) {p : ℕ} (hp : 2 * ∑ i, (a i).natAbs < p) :
    Function.Injective fun i => (a i : ZMod p) := by
  intro i i' h
  refine ha (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h.symm) ?_))
  have hi := Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  have hi' := Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i')
  have h1 : |a i - a i'| ≤ (a i).natAbs + (a i').natAbs := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs]
    exact abs_sub _ _
  have : ((a i).natAbs + (a i').natAbs : ℤ) < p := by exact_mod_cast (by omega)
  linarith

/-- **Choosing the modulus and the 3-AP-free set**: for `D ≥ 1` there are a prime
`p ∈ (6 R D, 12 R D]` and a 3-AP-free `B ⊆ ZMod p` of Behrend size, and the weights `a`, `b` stay
injective modulo `p`. -/
private theorem exists_prime_threeAPFree {I J : Type*} [Fintype I] [Fintype J] {a : I → ℤ}
    {b : J → ℤ} (ha : Function.Injective a) (hb : Function.Injective b) {R : ℕ}
    (hR : ∑ i, (a i).natAbs + ∑ j, (b j).natAbs < R) {D : ℕ} (hD : 0 < D) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, 6 * D < p ∧ p ≤ 12 * (R * D) ∧
      (Function.Injective fun i => (a i : ZMod p)) ∧
      (Function.Injective fun j => (b j : ZMod p)) ∧ ∃ B : Finset (ZMod p),
        ThreeAPFree (B : Set (ZMod p)) ∧
        (p : ℝ) * Real.exp (-4 * Real.sqrt (Real.log p)) / 3 ≤ B.card := by
  have hR1 : 1 ≤ R := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (6 * (R * D)) (by positivity)
  have hRD : R ≤ R * D := Nat.le_mul_of_pos_right _ hD
  have hDD : D ≤ R * D := Nat.le_mul_of_pos_left _ hR1
  obtain ⟨B, hB, hcard⟩ := Cslib.Combinatorics.Additive.exists_threeAPFree_zmod_card_ge p
  exact ⟨p, ⟨hp⟩, by omega, by omega, injective_intCast_zmod ha (by omega),
    injective_intCast_zmod hb (by omega), B, hB, hcard⟩

/-- The arithmetic of the counting, in `log₂` form: from `p |G| |B| ≤ p³ E + 3 D |G| |B|` with
`6 D < p ≤ 12 R D` and the Behrend bound on `|B|`, `E > 0` and
`log₂ |G| - log₂ (72 R) - log₂ D - 4 √(ln (12 R D)) / ln 2 ≤ log₂ E`. -/
private theorem logb_le_logb_card {p D R G B E : ℕ} (hp : 6 * D < p) (hpM : p ≤ 12 * (R * D))
    (hG : 0 < G) (hB : (p : ℝ) * Real.exp (-4 * Real.sqrt (Real.log p)) / 3 ≤ B)
    (hE : p * (G * B) ≤ p ^ 3 * E + 3 * D * (G * B)) :
    0 < E ∧ Real.logb 2 G - Real.logb 2 (72 * R) - Real.logb 2 D -
      4 * Real.sqrt (Real.log (12 * (R * D))) / Real.log 2 ≤ Real.logb 2 E := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hM : (p : ℝ) ≤ 12 * (R * D) := by exact_mod_cast hpM
  have hR0 : (0 : ℝ) < R := pos_of_mul_pos_left (by linarith : (0 : ℝ) < R * D) (Nat.cast_nonneg D)
  have hD0 : (0 : ℝ) < D := pos_of_mul_pos_right (by linarith : (0 : ℝ) < R * D) hR0.le
  have hEr : (p : ℝ) * (G * B) ≤ p ^ 3 * E + 3 * D * (G * B) := by exact_mod_cast hE
  have hDr : 6 * (D : ℝ) < p := by exact_mod_cast hp
  set x := Real.exp (-4 * Real.sqrt (Real.log p))
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hGB : (G : ℝ) * (p * x / 3) ≤ 2 * p ^ 2 * E := by
    have h1 : (G : ℝ) * (p * x / 3) ≤ G * B := mul_le_mul_of_nonneg_left hB hGr.le
    nlinarith [mul_nonneg hGr.le (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  -- `|G| x ≤ 6 p E ≤ 72 R D E`.
  have hGx : (G : ℝ) * x ≤ 72 * R * D * E := by
    have : (G : ℝ) * x ≤ 6 * p * E := by nlinarith [Real.exp_pos (-4 * Real.sqrt (Real.log p))]
    nlinarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  have hE0 : (0 : ℝ) < E := by nlinarith [Real.exp_pos (-4 * Real.sqrt (Real.log p))]
  refine ⟨by exact_mod_cast hE0, ?_⟩
  have hlog := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) hGx
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) hE0.ne',
    Real.logb_mul (by positivity) hD0.ne', show Real.logb 2 x = -4 * Real.sqrt (Real.log p) /
      Real.log 2 by rw [Real.logb, Real.log_exp]] at hlog
  have hsqrt : Real.sqrt (Real.log p) ≤ Real.sqrt (Real.log (12 * (R * D))) :=
    Real.sqrt_le_sqrt (Real.log_le_log hp0 hM)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : 4 * Real.sqrt (Real.log p) / Real.log 2 ≤
      4 * Real.sqrt (Real.log (12 * (R * D))) / Real.log 2 := by gcongr
  rw [neg_mul, neg_div] at hlog
  linarith

variable {K X Y Z I J L : Type*} [CommRing K] [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- The sum of `v` over the positions of a sequence of type `c` is `∑_s c(s) v(s)`. -/
private theorem sum_comp_eq_sum_mul {n : ℕ} {c : I × J × L → ℕ} {σ : Fin n → I × J × L}
    (hσ : σ ∈ typeClass n c) (v : I × J × L → ℝ) : ∑ t, v (σ t) = ∑ s, (c s : ℝ) * v s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := σ) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2], sum_const, nsmul_eq_mul,
    (mem_typeClass_iff.mp hσ) s]

/-- **The laser method at a fixed sequence length** ([Coppersmith and
Winograd][CoppersmithWinograd1990], §§6–7; [Le Gall][LeGall2014], arXiv:1401.7714v1,
Appendix A.3). Let `S` be tight
along `lx`, `ly`, `lz` for injective `a`, `b`, `c'`, let `R > ∑ |a| + ∑ |b|`, let `c` be an `n`-type
with `v(s) ≤ log₂ V_ρ(S_s)` whenever `c(s) ≠ 0`, and let `D ≥ 1` bound, for
every good sequence, the compatible sequences sharing its first, second or third marginal
sequence. Then
`(log₂ |T(c)| - log₂ (72 R) - log₂ D - 4 √(ln (12 R D)) / ln 2 + ∑_s c(s) v(s)) / n ≤ log₂ V_ρ(S)`.
-/
theorem leLogValue_of_card_compat_le (S : Tensor K X Y Z) (lx : X → I) (ly : Y → J)
    (lz : Z → L) {a : I → ℤ} {b : J → ℤ} {c' : L → ℤ}
    (htight : ∀ x y z, S x y z ≠ 0 → a (lx x) + b (ly y) + c' (lz z) = 0)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc' : Function.Injective c')
    {R : ℕ} (hR : ∑ i, (a i).natAbs + ∑ j, (b j).natAbs < R) {n : ℕ} (hn : 0 < n)
    {c : I × J × L → ℕ} (hsum : ∑ s, c s = n) {ρ : ℝ} {v : I × J × L → ℝ}
    (hv : ∀ s, c s ≠ 0 → LeLogValue ρ (levelBlock lx ly lz s S) (v s)) {D : ℕ}
    (hD₁ : ∀ τ ∈ typeClass n c, ((compatSeqs S lx ly lz n c).filter fun σ =>
      Prod.fst ∘ σ = Prod.fst ∘ τ).card ≤ D)
    (hD₂ : ∀ τ ∈ typeClass n c, ((compatSeqs S lx ly lz n c).filter fun σ =>
      (Prod.fst ∘ Prod.snd) ∘ σ = (Prod.fst ∘ Prod.snd) ∘ τ).card ≤ D)
    (hD₃ : ∀ τ ∈ typeClass n c, ((compatSeqs S lx ly lz n c).filter fun σ =>
      (Prod.snd ∘ Prod.snd) ∘ σ = (Prod.snd ∘ Prod.snd) ∘ τ).card ≤ D) :
    LeLogValue ρ S ((Real.logb 2 (typeClass n c).card - Real.logb 2 (72 * R) - Real.logb 2 D -
      4 * Real.sqrt (Real.log (12 * (R * D))) / Real.log 2 + ∑ s, (c s : ℝ) * v s) / n) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact .of_subsingleton _ _ _
  -- Over a nontrivial ring the blocks with value bounds are nonzero.
  have hcS (s) (hs : c s ≠ 0) : levelBlock lx ly lz s S ≠ 0 := (hv s hs).ne_zero
  obtain ⟨τ, hτ⟩ := typeClass_nonempty n c hsum
  have hτC : τ ∈ (compatSeqs S lx ly lz n c).filter fun σ => Prod.fst ∘ σ = Prod.fst ∘ τ :=
    mem_filter.mpr ⟨typeClass_subset_compatSeqs S lx ly lz hcS hτ, rfl⟩
  have hD : 0 < D := (card_pos.mpr ⟨τ, hτC⟩).trans_le (hD₁ τ hτ)
  obtain ⟨p, _, hpD, hpM, hap, hbp, B, hB, hBcard⟩ := exists_prime_threeAPFree ha hb hR hD
  obtain ⟨E, hE, hres⟩ := exists_isRestriction_unit_tprodPi S lx ly lz htight hc' hap hbp hB
    hD₁ hD₂ hD₃
  obtain ⟨hE0, hlog⟩ :=
    logb_le_logb_card hpD hpM (typeClass_nonempty n c hsum).card_pos hBcard hE
  obtain ⟨σ₀, hσ₀, hR⟩ := hres hE0
  have hval := ((leLogValue_unit hE0 ρ).tprod (LeLogValue.tprodPi fun t =>
    hv (σ₀ t) ((mem_typeClass_iff.mp hσ₀ (σ₀ t)).symm ▸
      (Finset.card_pos.mpr ⟨t, by simp⟩).ne'))).of_isRestriction hR |>.of_tpow hn
  refine hval.mono (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
  rw [sum_comp_eq_sum_mul hσ₀ v]
  linarith

end Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser
