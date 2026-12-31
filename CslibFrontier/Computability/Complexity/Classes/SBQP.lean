/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.Classes.A0PP
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.BQP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime

/-!
# Small-bounded quantum polynomial time

An SBQP circuit need not accept members with a probability bounded away from zero. It must
instead separate members from nonmembers by a constant multiplicative gap around an efficiently
computed threshold. We use the fixed-point threshold convention preceding Lemma 2.12 of
[Kuperberg][Kuperberg2015], not the further normalization to a length-only threshold.

## Main definitions

* `Cslib.Complexity.SBQP`: the small-bounded quantum polynomial-time class.

## Main results

* `Cslib.Complexity.SBQP_subset_A0PP`, `Cslib.Complexity.A0PP_subset_SBQP`: the two inclusions.
* `Cslib.Complexity.SBQP_eq_A0PP`: the native uniform circuit version of Proposition 2.13.

## References

* [G. Kuperberg, *How hard is it to approximate the Jones polynomial?*][Kuperberg2015],
  arXiv:0908.0512v2, §2.5, pp. 8–9.
-/

public section

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **SBQP** in the Hadamard, NOT, CNOT and Toffoli circuit model. A single uniform family and
a constant `c > 1` work for all inputs. The threshold `b` is a signed binary FP numerator
divided by `2 ^ p(|x|)`, giving polynomially many fractional places at each length. Acceptance
must strictly exceed `c * b` on members, and be strictly below `b / c` on nonmembers. -/
@[expose] def SBQP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (F : UniformCircuitFamily) (T : α → ℤ) (p : Polynomial ℕ) (c : ℝ),
    1 < c ∧ ComputableInPolyTime T enc encIntBin ∧
    ∀ a, let b := (T a : ℝ) / 2 ^ p.eval (enc a).length
         (a ∈ A → c * b < F.acceptProb (enc a)) ∧
         (a ∉ A → c * F.acceptProb (enc a) < b)}

/-- **SBQP ⊆ A₀PP**. Clear the dyadic denominators and use a constant power to amplify
the gap for positive thresholds. Nonpositive thresholds occur only on members. -/
theorem SBQP_subset_A0PP : SBQP enc ⊆ A0PP enc := by
  rintro A ⟨F, T, p, c, hc, hT, hA⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 : ℝ) hc
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  let r (a : α) := hadamardCount (F.gates (enc a).length)
  let G (a : α) := acceptGap (F.gates (enc a).length)
    (List.ofFn (inputState (F.width (enc a).length) (enc a))) * 2 ^ p.eval (enc a).length
  let B (a : α) := T a * 2 ^ r a
  let good (a : α) : Bool := decide (0 < T a)
  have hr : ComputableInPolyTime r enc encUnary := by
    simp only [r, hadamardCount_eq_countP]
    exact ComputableInPolyTime.countPWithInput
      (F.computableInPolyTime_gates.comp (.encoding_length enc))
      (encGateCode_isHadamard_polyTime (.snd _ _))
  have hG : G ∈ GapP enc :=
    GapP.mul_mem (acceptGap_mem_GapP F) (GapP.two_pow_mem p)
  have hB : ComputableInPolyTime B enc encIntBin :=
    hT.intBin_mul' (ComputableInPolyTime.intBin_pow' (.const 2) hr)
  have hgood : ComputableInPolyTime good enc encBool := .intBin_lt' (.const 0) hT
  refine ⟨fun a => if good a then (G ^ k) a else 2,
    GapP.ite_mem hgood (GapP.pow_mem hG k) (mem_GapP_of_polyTime (.const 2)),
    fun a => if good a then B a ^ k else 1,
    hgood.ite' (hB.intBin_pow' (.const k)) (.const 1), fun a => ?_⟩
  let d : ℝ := 2 ^ r a * 2 ^ p.eval (enc a).length
  have hd : 0 < d := by dsimp only [d]; positivity
  have hGclear : F.acceptProb (enc a) * d = (G a : ℝ) := by
    rw [show F.acceptProb (enc a) = _ from acceptProb_eq_acceptGap _ (F.wellFormed _) _]
    simp only [G, d, r, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    field_simp
  have hBclear : ((T a : ℝ) / 2 ^ p.eval (enc a).length) * d = (B a : ℝ) := by
    simp only [B, d, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    field_simp
  have hG0 : 0 ≤ (G a : ℝ) := hGclear ▸ mul_nonneg (F.acceptProb_nonneg _) hd.le
  constructor
  · intro ha
    by_cases ht : 0 < T a
    · simp only [good, ht, decide_true, ↓reduceIte, Pi.pow_apply]
      have hB0 : 0 < (B a : ℝ) := by
        have hT0 : 0 < (T a : ℝ) := by exact_mod_cast ht
        simpa only [B, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
          mul_pos hT0 (show (0 : ℝ) < 2 ^ r a by positivity)
      have hy := mul_lt_mul_of_pos_right ((hA a).1 ha) hd
      rw [mul_assoc, hBclear, hGclear] at hy
      have hlt : (B a : ℝ) < (G a : ℝ) :=
        (lt_mul_of_one_lt_left hB0 hc).trans hy
      exact_mod_cast pow_lt_pow_left₀ hlt hB0.le hk0
    · simp [good, ht]
  · intro ha
    have hn := mul_lt_mul_of_pos_right ((hA a).2 ha) hd
    rw [mul_assoc, hGclear, hBclear] at hn
    have hB0 := (mul_nonneg (zero_le_one.trans hc.le) hG0).trans_lt hn
    have ht : 0 < T a := by
      have h := (mul_pos_iff_of_pos_right (show (0 : ℝ) < 2 ^ r a by positivity)).mp
        (by simpa only [B, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hB0)
      exact_mod_cast h
    simp only [good, ht, decide_true, ↓reduceIte, Pi.pow_apply]
    have hpow := pow_lt_pow_left₀ hn (mul_nonneg (zero_le_one.trans hc.le) hG0) hk0
    rw [mul_pow] at hpow
    have hGpow : 0 ≤ (G a : ℝ) ^ k := pow_nonneg hG0 _
    have hhalf : 2 * (G a : ℝ) ^ k < (B a : ℝ) ^ k :=
      (mul_le_mul_of_nonneg_right hk.le hGpow).trans_lt hpow
    exact ⟨by exact_mod_cast hGpow, by exact_mod_cast hhalf⟩

/-- **A₀PP ⊆ SBQP**. Replace the gap and threshold by `2` and `1` on inputs with nonpositive
thresholds, then use a circuit whose acceptance probability is the square of the normalized gap. -/
theorem A0PP_subset_SBQP : A0PP enc ⊆ SBQP enc := by
  rintro A ⟨g, hg, T, hT, hA⟩
  let good (a : α) : Bool := decide (0 < T a)
  let g' (a : α) := if good a then g a else 2
  let T' (a : α) := if good a then T a else 1
  have hgood : ComputableInPolyTime good enc encBool := .intBin_lt' (.const 0) hT
  have hg' : g' ∈ GapP enc := GapP.ite_mem hgood hg (mem_GapP_of_polyTime (.const 2))
  have hT' : ComputableInPolyTime T' enc encIntBin := hgood.ite' hT (.const 1)
  have hpos (a : α) : 0 < T' a := by
    by_cases ht : 0 < T a <;> simp [T', good, ht]
  obtain ⟨F, p, hF⟩ := exists_uniformCircuitFamily_acceptProb_sq_of_mem_GapP hg'
  refine ⟨F, fun a => T' a ^ 2, p + p + 1, 2, by norm_num, hT'.intBin_pow' (.const 2),
    fun a => ?_⟩
  let D : ℝ := 2 ^ p.eval (enc a).length
  let x : ℝ := (g' a : ℝ) / D
  let y : ℝ := (T' a : ℝ) / D
  have hD : 0 < D := by dsimp only [D]; positivity
  have hy : 0 < y := div_pos (by exact_mod_cast hpos a) hD
  have hthreshold :
      (↑(T' a ^ 2) : ℝ) / 2 ^ (p + p + 1).eval (enc a).length = y ^ 2 / 2 := by
    have he : (p + p + 1).eval (enc a).length =
        p.eval (enc a).length + p.eval (enc a).length + 1 := by simp
    rw [Int.cast_pow, he, pow_succ (2 : ℝ), pow_add (2 : ℝ)]
    change (T' a : ℝ) ^ 2 / (D * D * 2) = ((T' a : ℝ) / D) ^ 2 / 2
    rw [div_pow, pow_two D, div_div]
  dsimp only
  rw [hthreshold, hF a]
  change (a ∈ A → 2 * (y ^ 2 / 2) < x ^ 2) ∧ (a ∉ A → 2 * x ^ 2 < y ^ 2 / 2)
  constructor
  · intro ha
    have hlt : T' a < g' a := by
      by_cases ht : 0 < T a <;> simp [T', g', good, ht, (hA a).1 ha]
    have hyx : y < x := div_lt_div_of_pos_right (by exact_mod_cast hlt) hD
    have hs := pow_lt_pow_left₀ hyx hy.le (by decide : 2 ≠ 0)
    linarith
  · intro ha
    obtain ⟨hg0, hlt⟩ := (hA a).2 ha
    have ht : 0 < T a := by omega
    have hge : 0 ≤ (g' a : ℝ) := by
      simpa only [g', good, ht, decide_true, ↓reduceIte] using
        (show 0 ≤ (g a : ℝ) by exact_mod_cast hg0)
    have hlt' : 2 * (g' a : ℝ) < (T' a : ℝ) := by
      simp only [g', T', good, ht, decide_true, ↓reduceIte]
      exact_mod_cast hlt
    have hxy : 2 * x < y := by
      dsimp only [x, y]
      rw [← mul_div_assoc]
      exact div_lt_div_of_pos_right hlt' hD
    have hs := pow_lt_pow_left₀ hxy (mul_nonneg (by norm_num) (div_nonneg hge hD.le))
      (by decide : 2 ≠ 0)
    nlinarith only [hs]

/-- **SBQP = A₀PP**, the uniform Hadamard, NOT, CNOT and Toffoli circuit version of
[Kuperberg][Kuperberg2015], Proposition 2.13 (arXiv:0908.0512v2). The native A₀PP
definition uses an integer GapP value, not a classical success probability shifted by `1/2`.
On inputs with a nonpositive A₀PP threshold, which must be members, replace the gap and
threshold by `2` and `1` before applying the squared-gap realization. -/
theorem SBQP_eq_A0PP : SBQP enc = A0PP enc :=
  Set.Subset.antisymm SBQP_subset_A0PP A0PP_subset_SBQP

private example :
    let A : Set (List Bool) := {w | w.getD 0 false = true}
    A ∈ SBQP encBits ∧ [true] ∈ A ∧ [false] ∉ A ∧ [] ∉ A := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [SBQP_eq_A0PP]
  let T (w : List Bool) : ℤ := if w.getD 0 false then -1 else 1
  have hbit : ComputableInPolyTime (fun w : List Bool => w.getD 0 false) encBits encBool :=
    .bitsGetDWithInput .id' (.const 0) false
  refine ⟨0, GapP.zero_mem, T, hbit.ite' (.const (-1)) (.const 1), fun w => ?_⟩
  cases h : w.getD 0 false <;> simp only [Set.mem_ofPred_eq, Pi.zero_apply, T, h] <;> decide

end Cslib.Complexity
