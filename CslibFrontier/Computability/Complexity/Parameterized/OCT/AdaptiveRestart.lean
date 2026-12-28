/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapeGuard
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Tactic.PolyTime

/-!
# A multitape scheduler for OCT restart trials

Try each scheduled block size at fuel one, then at fuel two, and so on. Only a timeout
advances the counter. The machine returns the first completed trial's word even if that
word is empty. The bound on each SAT call and the index witnessing the best tradeoff
enter the analysis only.

## Main results

* `Cslib.Complexity.OCT.Adaptive.restart` turns a polynomial-time trial meeting the OCT
  deadline into a single deterministic machine with a pointwise time bound.

## References

Adapted from SiliconRaven's
[OCT/TapeAdaptive.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeAdaptive.lean)
and [OCT/Quasi.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Quasi.lean).
-/

public section

namespace Cslib.Complexity.OCT.Adaptive

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

-- For a successful trial of index i and fuel T, the first completion can occur
-- no later than position (T - 1) * period + i in the flattened schedule.
private lemma schedule_bound {k I T i j b d : ℕ} (hi : i ≤ Nat.log 2 (k + 1))
    (hk : k + 1 ≤ T) (hj : j ≤ (Nat.log 2 (k + 1) + 1) * (T - 1) + i) :
    b * (j + I + 1) ^ d ≤ (I + T + 2) ^ (b + 2 * d) := by
  have hp : Nat.log 2 (k + 1) + 1 ≤ I + T + 2 := by
    have := Nat.log_le_self 2 (k + 1)
    omega
  have hlen : j + I + 1 ≤ (I + T + 2) ^ 2 := calc
    _ ≤ (Nat.log 2 (k + 1) + 1) * T + I := by
      rw [← Nat.sub_add_cancel (show 1 ≤ T by omega), Nat.mul_succ]
      omega
    _ ≤ (I + T + 2) ^ 2 := by nlinarith only [Nat.mul_le_mul_right T hp]
  have hb : b ≤ (I + T + 2) ^ b :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul hb (Nat.pow_le_pow_left hlen _)

/-- Run the unary index and fuel schedule on a fixed multitape machine. The parameter
itself is read in binary. The trial must be polynomial-time on the input paired with
a framed pair of unary operands, and must finish at its deadline. Only the proof uses
the SAT exponent `f`, its polynomial degree `e`, the isolation scale `c` and the
padding factor `C` used in the readiness hypothesis.

The machine searches in order of increasing fuel, breaking ties by index.
The output is the word of a completed trial. The exponent in the pointwise time bound
is sublinear for sublinear `f` by `Cslib.Complexity.OCT.Premises.joint_sublinear`. -/
theorem restart {k : α → ℕ} (hk : ComputableInPolyTime k enc encNat)
    {trial : α → ℕ → ℕ → Option (List Bool)}
    (ht : ComputableInPolyTime (fun p : α × ℕ × ℕ => trial p.1 p.2.1 p.2.2)
      (encProd enc (encProd encUnary encUnary)) (encSilentOption encBits))
    {c C e : ℕ} {f : ℕ → ℝ}
    (hf : ∀ x i, i ≤ Nat.log 2 (k x + 1) → 0 ≤ f (Rates.padded C (k x + 1) i))
    (ready : ∀ x i, i ≤ Nat.log 2 (k x + 1) →
      (trial x i (Premises.deadline (k x) (enc x).length (Isolation.budget c (k x))
        C e f i)).isSome = true) :
    let D := Premises.thresholdDegree C e
    ∃ (answer : α → List Bool) (time space : α → ℕ) (A : ℝ) (a : ℕ),
      ComputableInTimeAndSpace answer enc encBits time space ∧
      ∀ x, (∃ i ≤ Nat.log 2 (k x + 1), ∃ t ≥ 1, trial x i t = some (answer x)) ∧
        (time x : ℝ) ≤ ((enc x).length + 2 : ℝ) ^ ((3 * D + 5) * a) *
          (2 : ℝ) ^ ((a : ℝ) * Premises.joint A D C f (k x)) := by
  let period (x : α) := Nat.log 2 (k x + 1) + 1
  let test (x : α) (j : ℕ) := trial x (j % period x) (j / period x + 1)
  have hp : ComputableInPolyTime period enc encUnary :=
    unary_add' (binary_log_two.comp (binary_add' hk (const 1))) (const 1)
  have htest : ComputableInPolyTime (fun p : α × ℕ => test p.1 p.2)
      (encProd enc encUnary) (encSilentOption encBits) := by
    unfold test
    apply ht.comp' (g := fun p : α × ℕ => (p.1, p.2 % period p.1, p.2 / period p.1 + 1))
    polytime
  have hit (x : α) (i : ℕ) (hi : i ≤ Nat.log 2 (k x + 1)) :
      let T := Premises.deadline (k x) (enc x).length (Isolation.budget c (k x))
        C e f i
      (test x (period x * (T - 1) + i)).isSome = true := by
    intro T
    have hp' : 0 < period x := Nat.succ_pos _
    have hi' : i < period x := Nat.lt_succ_of_le hi
    have hpos : 1 ≤ T := le_max_left ..
    simpa only [test, Nat.mul_add_mod, Nat.mod_eq_of_lt hi', Nat.mul_add_div hp',
      Nat.div_eq_of_lt hi', Nat.add_zero, Nat.sub_add_cancel hpos] using ready x i hi
  obtain ⟨tapes, State, finite, tm, b, d, run, -⟩ := exists_unboundedSearch htest
  have done (x) : ∃ j, (test x j).isSome = true := ⟨_, hit x 0 (Nat.zero_le _)⟩
  let first (x) := Nat.find (done x)
  have out (x) : ∃ w, test x (first x) = some w :=
    Option.isSome_iff_exists.mp (Nat.find_spec (done x))
  choose ans hans using out
  let cost (x) := b * (first x + (enc x).length + 1) ^ d
  obtain ⟨A, hA⟩ := Isolation.budget_le_exp_log_sq c
  refine ⟨ans, cost, cost, A, b + 2 * d, ⟨tapes, State, finite, tm, fun x => ?_⟩, fun x => ?_⟩
  · exact run x (first x) (ans x)
      (fun j hj => Option.not_isSome_iff_eq_none.mp (Nat.find_min (done x) hj)) (hans x)
  refine ⟨⟨_, Nat.le_of_lt_succ (Nat.mod_lt (first x) (Nat.succ_pos _)), _, Nat.succ_pos _,
    hans x⟩, ?_⟩
  obtain ⟨i, hi, hb⟩ := Premises.restart_budget (I := (enc x).length) (e := e)
    (a := b + 2 * d) (hf x) (hA (k x))
  have hT : k x + 1 ≤ Premises.deadline (k x) (enc x).length (Isolation.budget c (k x))
      C e f i := by
    apply le_max_of_le_right
    apply le_max_of_le_left
    have hpow : 0 < 2 ^ Rates.block (k x + 1) i := Nat.pow_pos (by decide)
    dsimp [Resources.base]
    omega
  have hj : first x ≤ _ := Nat.find_min' (done x) (hit x i hi)
  exact (Nat.cast_le.mpr (schedule_bound hi hT hj)).trans hb

end Cslib.Complexity.OCT.Adaptive
