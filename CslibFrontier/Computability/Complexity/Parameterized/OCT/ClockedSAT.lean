/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.CountingScale
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.SatSearch
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.FineGrained.ArbitraryDensityCounter
import CslibFrontier.Computability.Complexity.FineGrained.CountingScaleBounds
import CslibFrontier.Computability.Complexity.FineGrained.WordRAM
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# Clocked SAT queries for Odd Cycle Transversal

Run the native width-three decider on a formula with natural-number variable names.
The fuel is the number of steps allowed to the decider. The universal simulation
takes polynomial time in the encoded formula length and unary fuel together.
The declared arity bounds the number of distinct names even when some variables
do not occur. The clock bound thus applies before and after padding.

## Main results

* `Cslib.Complexity.OCT.SatSearch.exists_clocked` provides a polynomial-time simulator
  and a bound on the first slice returning a decision.

## References

Adapted from SiliconRaven's [OCT/SatBridge.lean][original] and [OCT/TimedSAT.lean][timed].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/SatBridge.lean

[timed]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TimedSAT.lean
-/

public section

namespace Cslib.Complexity.OCT.SatSearch

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Counter SubexponentialSAT

/-- A single clocked Boolean decider suffices at all arities. On a width-three
formula, the simulator times out strictly before the decider's first halt and returns
its answer from then on. For formulas that use every variable, the answer decides
satisfiability, so an unsatisfiable formula yields a definite `false`.
The halt bound uses the declared arity and clause count. -/
theorem exists_clocked :
    ∃ (check : CNF ℕ × ℕ → Option Bool) (dec : SAT) (e : ℕ) (A : ℝ),
      ComputableInPolyTime check (encProd encCNF encUnary) (encSilentOption encBool) ∧
      Spec dec ∧ 0 ≤ A ∧
      ∀ n (F : Formula n), Width3 F →
        ∃ u ≤ (n + F.length + 2) ^ e * ⌈Real.exp (A * interpolationScale n)⌉₊,
          ∀ t, check (F.relabel Fin.val, t) = if u ≤ t then some (dec n F) else none := by
  obtain ⟨time, space, A, E, c, hd, bound, -⟩ :=
    CountingNativeEndpoint.exists_decidableInTimeAndSpace_KSAT 3
  obtain ⟨g, ⟨k, S, _, tm, run⟩, mem⟩ := decidableInTimeAndSpace_iff.mp hd
  let := Fintype.ofFinite S
  let code : S ↪ ℕ := (Fintype.equivFin S).toEmbedding.trans Fin.valEmbedding
  let check (p : CNF ℕ × ℕ) := Universal.runBool (Universal.desc code Universal.eBit tm)
    (encCNF p.1) p.2
  refine ⟨check, fun _ F => g (F.relabel Fin.val), c + 44 * E, Real.log 2 * A,
    Universal.computableInPolyTime_runBool (const _) (encoding_comp (fst _ _)) (snd _ _),
    ?_, by positivity, ?_⟩
  · intro n F hw _
    rw [← mem]
    exact (and_iff_right ((width_rename Fin.val F).mpr hw)).trans
      (CNF.satisfiable_relabel Fin.val_injective F)
  intro n F hw
  let φ := F.relabel Fin.val
  obtain ⟨u, hu, halt⟩ := exists_haltsAt_of_runsInTime (run φ).2.1
  refine ⟨u, hu.trans ((bound φ).trans ?_), fun t => ?_⟩
  · have sub : φ.vars.toFinset ⊆ Finset.range n := by
      intro i hi
      rw [List.mem_toFinset, CNF.vars_relabel] at hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact Finset.mem_range.mpr j.isLt
    have hvars : φ.numVars ≤ n := (Finset.card_le_card sub).trans_eq (Finset.card_range n)
    rw [mul_left_comm, mul_comm]
    apply Nat.mul_le_mul
    · have valid : CNF.validDeclaredInput 3 n φ = true :=
        CNF.validDeclaredInput_eq_true_iff.mpr ⟨(width_rename Fin.val F).mpr hw, sub⟩
      have h := ArbitraryDensityCounter.enc_declared_le valid
      rw [Encoding.length_encProd, show φ.length = F.length from List.length_map _] at h
      have len : (encCNF φ).length + 1 ≤ (n + F.length + 2) ^ 44 := by
        refine le_trans ?_ h
        dsimp only
        omega
      refine (Nat.mul_le_mul_left c (Nat.pow_le_pow_left len E)).trans ?_
      rw [← Nat.pow_mul]
      exact Nat.mul_pow_le_pow_of_add_le (by omega) le_rfl
    · apply Nat.ceil_mono
      rw [mul_assoc, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (two_pow_mul_sharpCountingExponent_le_interpolationScale A φ.numVars).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left (interpolationScale_mono hvars) (Nat.cast_nonneg A))
  · change Universal.runBool _ (encCNF φ) t = if u ≤ t then some (g φ) else none
    split
    · rename_i ht
      apply Universal.runBool_eq_some_iff.mpr
      rw [Universal.universal_desc, halt.runFrom_eq ht, output_haltsAt (run φ).1 halt, halt.halted]
      rfl
    · rename_i ht
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro b hb
      rw [Option.mem_def, Universal.runBool_eq_some_iff, Universal.universal_desc,
        Prod.mk.injEq, Option.isNone_iff_eq_none] at hb
      exact ht (halt.le_of_halted hb.2)

end Cslib.Complexity.OCT.SatSearch
