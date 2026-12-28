/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.InterpolationRate
public import CslibFrontier.Computability.Complexity.Problems.Bipartization
import CslibFrontier.Computability.Complexity.Problems.Bipartization.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Certificate
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lifting bipartization algorithms to arbitrary words

Pass a typed certificate algorithm through the strict decoder. The encoded input length
includes a binary budget of unrestricted size. Replacing the polynomial in that length
by one in the graph order adds only a logarithmic term to the exponent in the budget.
On malformed inputs the decoder suffices and the budget is charged at zero.

## Main results

* `Cslib.Complexity.OCT.certificateOnWords` preserves the subexponential rate and
  supplies a decision machine with the same bounds. The typed algorithm is a hypothesis.

## References

Adapted from the [OCT formalization][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeTheorem.lean
-/

public section

namespace Cslib.Complexity.OCT

open Filter Asymptotics Real Turing.MultiTapeTM InterpolationRate

private lemma input_length (z : BipartizationInstance) :
    (encBipartizationInstance z).length + 2 ≤ (z.G.n + 2) ^ 3 * (z.k + 1) := by
  have h := length_encNat_le_self z.k
  rw [encBipartizationInstance_apply, encBipartizationInstanceFields,
    Cslib.Encoding.length_encProd, encUGraph_apply, UGraphInstance.length_encode]
  nlinarith [Nat.zero_le (z.G.n ^ 3 * z.k), Nat.zero_le (z.G.n ^ 2 * z.k),
    Nat.zero_le (z.G.n * z.k), Nat.zero_le (z.G.n ^ 3)]

private noncomputable def overhead (k : ℕ) := logb 2 ((k : ℝ) + 1)

private lemma overhead_rate : overhead =O[atTop] octRate := by
  apply IsBigO.of_bound (2 / log 2)
  filter_upwards [InterpolationRate.log_le] with k hk
  rw [norm_of_nonneg (show 0 ≤ overhead k from logb_nonneg one_lt_two (by simp)),
    overhead, logb, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (hk.trans (mul_le_mul_of_nonneg_left (le_norm_self _) (by norm_num))) (log_nonneg one_le_two)

private lemma absorb {a d k l u : ℕ} {N b : ℝ} (c : ℕ)
    (hn : 2 ≤ N) (hl : (l : ℝ) + 2 ≤ N ^ 3 * (k + 1 : ℝ))
    (hu : (u : ℝ) ≤ (l + 2 : ℝ) ^ a * (2 : ℝ) ^ b) :
    c * ((l + 1) ^ d + u + 1) ≤
      ⌊N ^ (3 * c + 3 * (d + a)) * (2 : ℝ) ^ (‖b‖ + (d + a : ℕ) * overhead k)⌋₊ := by
  let X := (l + 2 : ℝ) ^ (d + a) * (2 : ℝ) ^ ‖b‖
  have hl1 : 1 ≤ (l + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hp : (l + 1 : ℝ) ^ d ≤ X := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_rpow one_le_two
      (norm_nonneg b)))
    exact (pow_le_pow_left₀ (by positivity) (by linarith : (l + 1 : ℝ) ≤ l + 2) d).trans
      (pow_le_pow_right₀ hl1 (Nat.le_add_right _ _))
  have hx : 1 ≤ X := (one_le_pow₀ (by simp : 1 ≤ (l + 1 : ℝ))).trans hp
  have hy : (u : ℝ) ≤ X := by
    refine hu.trans ?_
    unfold X
    gcongr
    · omega
    · exact one_le_two
    · exact le_norm_self _
  have hc : ((3 * c : ℕ) : ℝ) ≤ N ^ (3 * c) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hn _)
    exact_mod_cast (Nat.lt_two_pow_self (n := 3 * c)).le
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ ((3 * c : ℕ) : ℝ) * X := by
      cast_nlinarith
    _ ≤ N ^ (3 * c) * ((N ^ 3 * (k + 1 : ℝ)) ^ (d + a) * (2 : ℝ) ^ ‖b‖) := by
      unfold X
      gcongr
    _ = _ := by
      rw [pow_add N, pow_mul N 3 (d + a), mul_pow, rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Nat.cast_add, mul_comm (↑(d + a) : ℝ),
        rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        overhead, rpow_logb (by norm_num) (by norm_num) (by positivity)]
      ring

/-- A typed certificate machine whose answer begins with the decision bit yields word
machines for the decision problem and the entire certificate. The polynomial now depends
on the graph order. No upper bound on the binary budget is required. -/
theorem certificateOnWords {L : Set BipartizationInstance} {f : BipartizationInstance → List Bool}
    {t s : BipartizationInstance → ℕ} {g : ℕ → ℝ} {a : ℕ}
    (hf : ComputableInTimeAndSpace f encBipartizationInstance encBits t s)
    (tag : ∀ z, (f z).head? = some (indicator L z))
    (ht : ∀ z, (t z : ℝ) ≤ ((encBipartizationInstance z).length + 2 : ℝ) ^ a * (2 : ℝ) ^ g z.k)
    (hr : g =O[atTop] octRate) :
    ∃ (ans : List Bool → List Bool) (time : List Bool → ℕ) (d : ℕ) (b : ℕ → ℝ),
      (∀ k, 0 ≤ b k) ∧ (b =o[atTop] fun k : ℕ => (k : ℝ)) ∧ b =O[atTop] octRate ∧
      (∀ z, time (encBipartizationInstance z) = ⌊(z.G.n + 2 : ℝ) ^ d * (2 : ℝ) ^ b z.k⌋₊ ∧
        ans (encBipartizationInstance z) = f z) ∧
      (∀ w, w ∉ Set.range encBipartizationInstance →
        time w = ⌊(w.length + 5 : ℝ) ^ d * (2 : ℝ) ^ b 0⌋₊ ∧ ans w = [false]) ∧
      (∀ w, (ans w).head? = some (indicator (encBipartizationInstance '' L) w)) ∧
      DecidableInTimeAndSpace (encBipartizationInstance '' L) encBits time time ∧
      ComputableInTimeAndSpace ans encBits encBits time time := by
  let D := BipartizationInstance.decoder
  obtain ⟨ans, c, d, good, bad, first, read, write⟩ := D.certificateOnWords hf tag
  let b (k : ℕ) := ‖g k‖ + (↑(d + a) : ℝ) * overhead k
  let p := 3 * c + 3 * (d + a)
  let time (w : List Bool) := (D.decode w).elim ⌊(w.length + 5 : ℝ) ^ p * (2 : ℝ) ^ b 0⌋₊
    fun z => ⌊(z.G.n + 2 : ℝ) ^ p * (2 : ℝ) ^ b z.k⌋₊
  have bound (w : List Bool) :
      c * ((w.length + 1) ^ d + (D.decode w).elim 0 t + 1) ≤ time w := by
    unfold time
    cases he : D.decode w with
    | some z =>
      rw [← (D.decode_eq_some_iff w z).mp he]
      exact absorb c (by simp) (by exact_mod_cast input_length z) (ht z)
    | none =>
      refine absorb (a := a) (k := 0) (b := g 0) (N := w.length + 5) c
        (by linarith [Nat.cast_nonneg (α := ℝ) w.length]) ?_ ?_
      · cast_nlinarith [show 0 ≤ (w.length : ℝ) ^ 3 by positivity]
      · simp only [Option.elim_none, Nat.cast_zero]
        positivity
  have rate : b =O[atTop] octRate := hr.norm_left.add (overhead_rate.const_mul_left _)
  refine ⟨ans, time, p, b, ?_, rate.trans_isLittleO isLittleO_octRate, rate, ?_, ?_, first,
    read.mono bound bound, write.mono bound bound⟩
  · intro k
    exact add_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (logb_nonneg one_lt_two (by simp)))
  · exact fun z => ⟨by simp only [time, D.decode_enc, Option.elim_some], good z⟩
  · exact fun w h => ⟨by simp [time, (D.decode_eq_none_iff w).mpr h], bad w h⟩

end Cslib.Complexity.OCT
