/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT
import Mathlib.Tactic.NormNum

/-!
# Tests and Non-Vacuity Witnesses for `Algorithms/SAT/F2PolySystemSAT`

Ordinary-`import` `module` client verifying concrete `GF(2)` degree-0, degree-2, and degree-3
satisfiable and unsatisfiable polynomial-system witnesses, LPTWY `PMF` bounds, certified Word-RAM
acceptance/rejection witnesses (`lptwyProgram`) with strict sub-`2 ^ n` running time, degenerate
boundaries (`n = 0`, `m = 0`, `reps = 0`, small-`n` fallback), degree-bound sharpness
(`sysDeg1WrongD0`), and asymptotic headline instantiations.
-/

public section

namespace CslibFrontierTests.Algorithms.SAT.F2PolySystemSAT

open Cslib Cslib.Algorithms.SAT Cslib.Probability Cslib.WordRAM
open scoped ENNReal

/-! ### Concrete `GF(2)` degree-2 and degree-3 polynomial-system witnesses -/

/-- `n = 4, m = 2` degree-2 satisfiable system:
`P₀(x) = x₀ x₁ + x₂ + 1`, `P₁(x) = x₁ x₃ + x₀ + 1`. Satisfied by `(1, 1, 0, 0)`. -/
def sysDeg2Sat4 : F2PolySystem 4 2 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩], [⟨2, by decide⟩], []]⟩
    | ⟨1, _⟩ => ⟨[[⟨1, by decide⟩, ⟨3, by decide⟩], [⟨0, by decide⟩], []]⟩

/-- Satisfying assignment `(1, 1, 0, 0)` for `sysDeg2Sat4`. -/
def witnessDeg2Sat4 : BitString 4
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => false

/-- `n = 4, m = 2` degree-2 unsatisfiable system:
`P₀(x) = x₀ x₁ + 1`, `P₁(x) = x₀`. -/
def sysDeg2Unsat4 : F2PolySystem 4 2 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩], []]⟩
    | ⟨1, _⟩ => ⟨[[⟨0, by decide⟩]]⟩

/-- `n = 5, m = 1` degree-3 satisfiable system:
`P₀(x) = x₀ x₁ x₂ + x₃ x₄`. -/
def sysDeg3Sat5 : F2PolySystem 5 1 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩],
                  [⟨3, by decide⟩, ⟨4, by decide⟩]]⟩

/-- `n = 5, m = 2` degree-3 unsatisfiable system:
`P₀(x) = x₀ x₁ x₂ + 1`, `P₁(x) = x₀ x₁`. -/
def sysDeg3Unsat5 : F2PolySystem 5 2 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], []]⟩
    | ⟨1, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩]]⟩

/-- `n = 260, m = 2` degree-2 satisfiable system demonstrating strictly sub-`2 ^ 260` Word-RAM time:
`P₀(x) = x₀ x₁ + x₂`, `P₁(x) = x₁ x₃ + x₄`. -/
def sysDeg2Large : F2PolySystem 260 2 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩, ⟨1, by decide⟩], [⟨2, by decide⟩]]⟩
    | ⟨1, _⟩ => ⟨[[⟨1, by decide⟩, ⟨3, by decide⟩], [⟨4, by decide⟩]]⟩

/-! ### Kernel-checked executable witnesses -/

/-- `sysDeg2Unsat4` has no satisfying assignment. -/
theorem not_sat_sysDeg2Unsat4 : ¬ sysDeg2Unsat4.IsSatisfiable := by
  rintro ⟨x, hx⟩
  have h0 := hx ⟨0, by decide⟩
  have h1 := hx ⟨1, by decide⟩
  simp only [sysDeg2Unsat4, F2Poly.eval_cons, F2Poly.eval_nil, F2Poly.evalMono_cons,
    F2Poly.evalMono_nil, add_zero] at h0 h1
  cases hx0 : x ⟨0, by decide⟩ <;>
    simp only [hx0, Bool.false_eq_true, ↓reduceIte, zero_add] at h0 h1
  · exact one_ne_zero h0
  · exact one_ne_zero h1

/-- `sysDeg3Unsat5` has no satisfying assignment. -/
theorem not_sat_sysDeg3Unsat5 : ¬ sysDeg3Unsat5.IsSatisfiable := by
  rintro ⟨x, hx⟩
  have h0 := hx ⟨0, by decide⟩
  have h1 := hx ⟨1, by decide⟩
  simp only [sysDeg3Unsat5, F2Poly.eval_cons, F2Poly.eval_nil, F2Poly.evalMono_cons,
    F2Poly.evalMono_nil, add_zero] at h0 h1
  cases hx0 : x ⟨0, by decide⟩ <;> cases hx1 : x ⟨1, by decide⟩ <;>
    simp only [hx0, hx1, Bool.false_eq_true, ↓reduceIte, zero_add] at h0 h1
  · exact one_ne_zero h0
  · exact one_ne_zero h0
  · exact one_ne_zero h0
  · exact one_ne_zero h1

example : sysDeg2Sat4.degreeBound 2 := by
  intro i
  fin_cases i <;> simp [sysDeg2Sat4]

example : sysDeg2Sat4.Satisfies witnessDeg2Sat4 := by
  intro i
  fin_cases i <;> decide

example : sysDeg3Sat5.degreeBound 3 := by
  intro i
  fin_cases i
  simp [sysDeg3Sat5]

example : sysDeg3Sat5.Satisfies (fun _ => false) := by
  intro i
  fin_cases i
  decide

/-! ### LPTWY block evaluation and `PMF` bounds -/

example : lptwyBlock 260 2 = 28 := by decide

example : lptwyPMF 2 sysDeg2Unsat4 = PMF.pure false :=
  lptwyPMF_false_of_not_satisfiable not_sat_sysDeg2Unsat4

example : (3 / 8 : ℝ≥0∞) ≤ lptwyPMF 2 sysDeg2Sat4 true :=
  lptwyPMF_true_ge_of_satisfiable
    (fun i mono hmono => by
      fin_cases i <;>
        simp only [sysDeg2Sat4, List.mem_cons, List.not_mem_nil, or_false] at hmono <;>
        rcases hmono with rfl | rfl | rfl <;> decide)
    ⟨witnessDeg2Sat4, fun i => by fin_cases i <;> decide⟩

/-- Degree-0 boundary witness (`d = 0`, constant `P₀(x) = 0` on `n = 2` variables):
`lptwyPMF 0` accepts with probability at least `3 / 8`. -/
def sysDeg0Sat2 : F2PolySystem 2 1 where
  polys
    | ⟨0, _⟩ => ⟨[]⟩

example : (3 / 8 : ℝ≥0∞) ≤ lptwyPMF 0 sysDeg0Sat2 true :=
  lptwyPMF_true_ge_of_satisfiable
    (fun i mono hmono => by
      fin_cases i
      cases hmono)
    ⟨fun _ => false, fun i => by fin_cases i; decide⟩

/-! ### Certified Word-RAM program and explicit strict sub-`2 ^ n` witnesses -/

/-- Non-vacuous end-to-end Word-RAM acceptance witness with strictly sub-`2 ^ 260` fuel
(`T = lptwyWordRAMTime 2 1 sysDeg2Large < 2 ^ 260`) and concrete word width `w = 240`. -/
example :
    lptwyWordRAMTime 2 1 sysDeg2Large < 2 ^ 260 ∧
    (3 / 8 : ℝ≥0∞) ≤
      ((evalRand 240 lptwyProgram (lptwyWordRAMTime 2 1 sysDeg2Large)
        (State.init (encodeLptwyInput 2 1 sysDeg2Large))).map RandCfg.accepts) true := by
  have hsz : sysDeg2Large.syntaxSize = 12 := by decide
  have hblk : lptwyBlock 260 2 = 28 := by decide
  have hlt : lptwyWordRAMTime 2 1 sysDeg2Large < 2 ^ 260 := by
    refine lptwyWordRAMTime_lt_two_pow sysDeg2Large ?_
    rw [hsz, hblk]
    norm_num
  have hw : Fits 240 (lptwyWordBound 2 1 sysDeg2Large) := by
    change lptwyWordBound 2 1 sysDeg2Large < 2 ^ 240
    unfold lptwyWordBound
    rw [hsz, hblk]
    norm_num
  have hdeg : sysDeg2Large.degreeBound 2 := fun i mono hmono => by
    fin_cases i <;>
      simp only [sysDeg2Large, List.mem_cons, List.not_mem_nil, or_false] at hmono <;>
      rcases hmono with rfl | rfl <;> decide
  have hsat : sysDeg2Large.IsSatisfiable := ⟨fun _ => false, fun i => by fin_cases i <;> decide⟩
  have hacc := lptwyProgram_accept_ge_of_satisfiable (w := 240) (reps := 1)
    (T := lptwyWordRAMTime 2 1 sysDeg2Large) hdeg hsat hw le_rfl
  refine ⟨hlt, le_trans ?_ hacc⟩
  have hsum : (3 / 8 : ℝ≥0∞) + 5 / 8 = 1 := by
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 5 = 8 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  rw [pow_one, ← hsum,
    ENNReal.add_sub_cancel_right (ENNReal.div_ne_top (by norm_num) (by norm_num))]

/-- Non-vacuous amplified Word-RAM acceptance witness (`≥ 1 - 2 ^ (-3)`) on `sysDeg3Sat5`. -/
example :
    1 - (2⁻¹ : ℝ≥0∞) ^ 3 ≤
      ((evalRand 32 lptwyProgram (lptwyWordRAMTime 3 (2 * 3) sysDeg3Sat5)
        (State.init (encodeLptwyInput 3 (2 * 3) sysDeg3Sat5))).map RandCfg.accepts) true := by
  have hsz : sysDeg3Sat5.syntaxSize = 8 := by decide
  have hblk : lptwyBlock 5 3 = 0 := by decide
  have hw : Fits 32 (lptwyWordBound 3 (2 * 3) sysDeg3Sat5) := by
    change lptwyWordBound 3 (2 * 3) sysDeg3Sat5 < 2 ^ 32
    unfold lptwyWordBound
    rw [hsz, hblk]
    norm_num
  have hdeg : sysDeg3Sat5.degreeBound 3 := fun i mono hmono => by
    fin_cases i
    simp only [sysDeg3Sat5, List.mem_cons, List.not_mem_nil, or_false] at hmono
    rcases hmono with rfl | rfl <;> decide
  have hsat : sysDeg3Sat5.IsSatisfiable := ⟨fun _ => false, fun i => by fin_cases i; decide⟩
  exact lptwyProgram_accept_two_mul_ge_of_satisfiable (w := 32) (k := 3)
    (T := lptwyWordRAMTime 3 (2 * 3) sysDeg3Sat5) hdeg hsat hw le_rfl

/-- Non-vacuous end-to-end Word-RAM zero-false-positive witness on `sysDeg2Unsat4`. -/
example :
    (evalRand 32 lptwyProgram (lptwyWordRAMTime 2 2 sysDeg2Unsat4)
      (State.init (encodeLptwyInput 2 2 sysDeg2Unsat4))).map RandCfg.accepts = PMF.pure false := by
  have hsz : sysDeg2Unsat4.syntaxSize = 8 := by decide
  have hblk : lptwyBlock 4 2 = 0 := by decide
  have hw : Fits 32 (lptwyWordBound 2 2 sysDeg2Unsat4) := by
    change lptwyWordBound 2 2 sysDeg2Unsat4 < 2 ^ 32
    unfold lptwyWordBound
    rw [hsz, hblk]
    norm_num
  exact lptwyProgram_reject_of_not_satisfiable not_sat_sysDeg2Unsat4 hw le_rfl

/-! ### Boundary witnesses, degree-bound sharpness, and asymptotic instantiations -/

/-- `n = 1, m = 1` degree-1 satisfiable system `P₀(x) = x₀ + 1` (satisfied by `x₀ = true`) used
as a degree-violation sharpness counterexample when run at `d = 0`. -/
def sysDeg1WrongD0 : F2PolySystem 1 1 where
  polys
    | ⟨0, _⟩ => ⟨[[⟨0, by decide⟩], []]⟩

/-- `sysDeg1WrongD0` is satisfiable (`x₀ = true`) and has degree `1`, violating `degreeBound 0`. -/
theorem sat_and_not_deg0_sysDeg1WrongD0 :
    sysDeg1WrongD0.IsSatisfiable ∧ sysDeg1WrongD0.degreeBound 1 ∧
      ¬ sysDeg1WrongD0.degreeBound 0 := by
  refine ⟨⟨fun _ => true, fun i => by fin_cases i; decide⟩,
    fun i => by fin_cases i; simp [sysDeg1WrongD0], ?_⟩
  intro h0
  have h := h0 ⟨0, by decide⟩
  simp [sysDeg1WrongD0] at h

private theorem evalLowDegByFMT_zero (k : ℕ) (f : BitString k → ZMod 2)
    (idx : ℕ) (hidx : idx < 2 ^ k) :
    (LptwyInternal.evalLowDegByFMT k 0 f)[idx] = f (fun _ => false) := by
  let F : Finset (Fin k) → ZMod 2 := fun S => if S = ∅ then f (fun _ => false) else 0
  have hzeta (S : Finset (Fin k)) : Cslib.BitString.subsetZeta F S = f (fun _ => false) := by
    simp [Cslib.BitString.subsetZeta, F]
  have htrunc : ∀ (j : ℕ) (hj : j < 2 ^ k),
      (LptwyInternal.truncTable k 0 f)[j] = F (Cslib.Algorithms.Lean.Yates.maskSet k j) := by
    intro j hj
    simp only [LptwyInternal.truncTable, Vector.getElem_ofFn, Nat.le_zero, Finset.card_eq_zero, F]
    split_ifs with h
    · congr 1
      rw [Cslib.Algorithms.Lean.Yates.equivFin_symm_eq_decide_mem_maskSet, h]
      rfl
    · rfl
  have hmask : ∀ (j : ℕ) (hj : j < 2 ^ k),
      (LptwyInternal.maskLowDeg k 0
        (Cslib.Algorithms.Lean.Yates.zeta (LptwyInternal.truncTable k 0 f)))[j] =
      F (Cslib.Algorithms.Lean.Yates.maskSet k j) := by
    intro j hj
    simp only [LptwyInternal.maskLowDeg, Vector.getElem_ofFn, Nat.le_zero, Finset.card_eq_zero, F]
    split_ifs with h
    · rw [Cslib.Algorithms.Lean.Yates.getElem_zeta _ F htrunc j hj, hzeta]
    · rfl
  rw [LptwyInternal.evalLowDegByFMT,
    Cslib.Algorithms.Lean.Yates.getElem_zeta _ F hmask idx hidx, hzeta]

private theorem lptwyCopySum_sysDeg1WrongD0_eq_one_iff
    (rg : LptwyInternal.LptwyCopyRand 0 1) :
    LptwyInternal.lptwyCopySum (rfl : 1 + 0 = 1) sysDeg1WrongD0 rg (fun _ => false) = 1 ↔
      rg = (0, fun _ => 1) := by
  rcases rg with ⟨R, G⟩
  have huniv0 : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
    ext y
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ => Finset.mem_univ _⟩
  have hpeval :
      (sysDeg1WrongD0.polys 0).eval
        (LptwyInternal.splitJoin (rfl : 1 + 0 = 1) (fun _ => false) Fin.elim0) = 1 := by
    decide
  have hsum :
      LptwyInternal.lptwyCopySum (rfl : 1 + 0 = 1) sysDeg1WrongD0 (R, G) (fun _ => false) =
      (1 + R 0 0) * (1 + R 1 0) * (1 + R 2 0) * G Fin.elim0 := by
    rw [LptwyInternal.lptwyCopySum, huniv0, Finset.sum_singleton, LptwyInternal.isolatingProduct]
    simp only [Fin.sum_univ_one, hpeval, mul_one]
    exact congrArg (· * G Fin.elim0) (Fin.prod_univ_three (f := fun j : Fin 3 => 1 + R j 0))
  rw [hsum]
  have hprod1 : ∀ a b c g : ZMod 2,
      (1 + a) * (1 + b) * (1 + c) * g = 1 → a = 0 ∧ b = 0 ∧ c = 0 ∧ g = 1 := by decide
  constructor
  · intro h1
    obtain ⟨h0, h1', h2, hg⟩ := hprod1 _ _ _ _ h1
    ext i j
    · fin_cases j
      fin_cases i <;> assumption
    · rw [Subsingleton.elim i Fin.elim0]
      exact hg
  · rintro ⟨rfl, rfl⟩
    decide

/-- **Degree-bound sharpness counterexample (exact probability `1 / 16`):** running `lptwyPMF 0`
on the satisfiable degree-1 system `sysDeg1WrongD0` (`P₀(x) = x₀ + 1`) succeeds on only `1` of
`16` random tapes. -/
theorem lptwyPMF_sysDeg1WrongD0_eq : lptwyPMF 0 sysDeg1WrongD0 true = 1 / 16 := by
  let ω₀ : LptwyInternal.LptwyRoundRand 0 1 := fun _ => (0, fun _ => 1)
  have hdec : ∀ ω : LptwyInternal.LptwyRoundRand 0 1,
      LptwyInternal.lptwyDecide 0 sysDeg1WrongD0 ω = true ↔ ω = ω₀ := by
    intro ω
    have hvotes (x : BitString 1) :
        LptwyInternal.lptwyVotes (rfl : 1 + 0 = 1) 0 sysDeg1WrongD0 ω x =
          if ω 0 = (0, fun _ => 1) then 1 else 0 := by
      simp only [LptwyInternal.lptwyVotes, LptwyInternal.lptwyCopyTable, Nat.mul_zero,
        evalLowDegByFMT_zero, lptwyCopySum_sysDeg1WrongD0_eq_one_iff]
      split_ifs with h
      · simp [Finset.univ_unique, Finset.filter_singleton, h]
      · simp [Finset.univ_unique, h]
    have hpred :
        (fun x : BitString 1 =>
          decide (1 ≤ LptwyInternal.lptwyVotes (rfl : 1 + 0 = 1) 0 sysDeg1WrongD0 ω x)) =
        fun _ => decide (ω 0 = (0, fun _ => 1)) := by
      funext x
      rw [hvotes x]
      split_ifs with h <;> simp [h]
    have htrue :
        (LptwyInternal.cappedVerifyScan (rfl : 1 + 0 = 1) sysDeg1WrongD0
          (fun _ => true) (List.finRange 2) 2).isSome = true := by decide
    have hfalse :
        (LptwyInternal.cappedVerifyScan (rfl : 1 + 0 = 1) sysDeg1WrongD0
          (fun _ => false) (List.finRange 2) 2).isSome = false := by decide
    have hdec_eq : LptwyInternal.lptwyDecide 0 sysDeg1WrongD0 ω =
        (LptwyInternal.cappedVerifyScan (rfl : 1 + 0 = 1) sysDeg1WrongD0
          (fun x => decide (1 ≤ LptwyInternal.lptwyVotes (rfl : 1 + 0 = 1) 0 sysDeg1WrongD0 ω x))
          (List.finRange 2) 2).isSome := rfl
    rw [hdec_eq, hpred]
    by_cases h0 : ω 0 = (0, fun _ => 1)
    · simp only [h0, decide_true, htrue, true_iff]
      funext ℓ
      fin_cases ℓ
      exact h0
    · simp only [h0, decide_false, hfalse, Bool.false_eq_true, false_iff]
      intro heq
      exact h0 (congrFun heq 0)
  have hcard : Fintype.card (LptwyInternal.LptwyRoundRand (lptwyBlock 1 0) 1) = 16 := by
    change Fintype.card (LptwyInternal.LptwyRoundRand 0 1) = 16
    simp [LptwyInternal.LptwyRoundRand, LptwyInternal.LptwyCopyRand, Matrix]
  rw [LptwyInternal.lptwyPMF_def, PMF.map_apply, tsum_fintype]
  refine (Finset.sum_eq_single (a := (ω₀ : LptwyInternal.LptwyRoundRand (lptwyBlock 1 0) 1))
    (fun ω _ hne => ?_) (fun hmem => absurd (Finset.mem_univ _) hmem)).trans ?_
  · have hfalse : LptwyInternal.lptwyDecide 0 sysDeg1WrongD0 ω ≠ true :=
      fun ht => hne ((hdec ω).mp ht)
    simp [eq_comm (a := true), hfalse]
  · simp only [(hdec ω₀).mpr rfl, ↓reduceIte]
    exact (PMF.uniformOfFintype_apply _).trans (by rw [hcard]; norm_num)

/-- **Degree-bound sharpness:** dropping `sys.degreeBound d` violates the `≥ 3 / 8` bound
(`1 / 16 < 3 / 8`). -/
theorem lptwyPMF_sysDeg1WrongD0_lt : lptwyPMF 0 sysDeg1WrongD0 true < 3 / 8 := by
  rw [lptwyPMF_sysDeg1WrongD0_eq]
  have h38 : (3 / 8 : ℝ≥0∞) = (6 : ℝ≥0∞) / 16 := by
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [h38]
  exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)

/-- Empty zero-variable, zero-equation system (`n = 0, m = 0`), vacuously satisfiable. -/
def sysEmpty0 : F2PolySystem 0 0 where
  polys i := Fin.elim0 i

/-- Zero-variable unsatisfiable system (`n = 0, m = 1`, `P₀ = 1`). -/
def sysEmpty0Unsat : F2PolySystem 0 1 where
  polys
    | ⟨0, _⟩ => ⟨[[]]⟩

/-- End-to-end Word-RAM acceptance witness (`≥ 3 / 8` at `w = 10`) on the degenerate empty
zero-variable system `sysEmpty0 : F2PolySystem 0 0`. -/
example :
    lptwyWordBound 2 1 sysEmpty0 = 432 ∧
    lptwyWordRAMTime 2 1 sysEmpty0 = 293 ∧
    (3 / 8 : ℝ≥0∞) ≤
      ((evalRand 10 lptwyProgram (lptwyWordRAMTime 2 1 sysEmpty0)
        (State.init (encodeLptwyInput 2 1 sysEmpty0))).map RandCfg.accepts) true := by
  have hwb : lptwyWordBound 2 1 sysEmpty0 = 432 := by
    simp [lptwyWordBound, lptwyBlock]
  have htm : lptwyWordRAMTime 2 1 sysEmpty0 = 293 := by
    simp [lptwyWordRAMTime, lptwyBlock]
  have hw : Fits 10 (lptwyWordBound 2 1 sysEmpty0) := by
    change lptwyWordBound 2 1 sysEmpty0 < 2 ^ 10
    rw [hwb]
    norm_num
  have hsat : sysEmpty0.IsSatisfiable := ⟨Fin.elim0, by simp⟩
  have hacc := lptwyProgram_accept_ge_of_satisfiable (w := 10) (reps := 1)
    (T := lptwyWordRAMTime 2 1 sysEmpty0) (by simp) hsat hw le_rfl
  refine ⟨hwb, htm, le_trans ?_ hacc⟩
  have hsum : (3 / 8 : ℝ≥0∞) + 5 / 8 = 1 := by
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 5 = 8 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  rw [pow_one, ← hsum,
    ENNReal.add_sub_cancel_right (ENNReal.div_ne_top (by norm_num) (by norm_num))]

/-- Zero-variable unsatisfiable Word-RAM boundary witness (`n = 0, m = 1` at `w = 10`). -/
example :
    (evalRand 10 lptwyProgram (lptwyWordRAMTime 2 1 sysEmpty0Unsat)
      (State.init (encodeLptwyInput 2 1 sysEmpty0Unsat))).map RandCfg.accepts =
      PMF.pure false := by
  have hunsat : ¬ sysEmpty0Unsat.IsSatisfiable := by
    rintro ⟨x, hx⟩
    have h0 := hx ⟨0, by decide⟩
    simp [sysEmpty0Unsat] at h0
  have hsz : sysEmpty0Unsat.syntaxSize = 2 := by decide
  have hblk : lptwyBlock 0 2 = 0 := by decide
  have hw : Fits 10 (lptwyWordBound 2 1 sysEmpty0Unsat) := by
    change lptwyWordBound 2 1 sysEmpty0Unsat < 2 ^ 10
    unfold lptwyWordBound
    rw [hsz, hblk]
    norm_num
  exact lptwyProgram_reject_of_not_satisfiable hunsat hw le_rfl

/-- `reps = 0` boundary: `lptwyAmplifiedPMF 0 2 sysDeg2Sat4 = PMF.pure false` and `lptwyProgram`
halts and rejects within `64` instructions at `w = 32`. -/
theorem lptwyAmplifiedPMF_zero_sysDeg2Sat4 :
    lptwyAmplifiedPMF 0 2 sysDeg2Sat4 = PMF.pure false ∧
    (evalRand 32 lptwyProgram 64
      (State.init (encodeLptwyInput 2 0 sysDeg2Sat4))).map RandCfg.accepts = PMF.pure false := by
  have hpmf : lptwyAmplifiedPMF 0 2 sysDeg2Sat4 = PMF.pure false := by
    have hconst : (fun ωs : Fin 0 → LptwyInternal.LptwyRoundRand (lptwyBlock 4 2) 2 =>
        decide (∃ j : Fin 0, LptwyInternal.lptwyDecide 2 sysDeg2Sat4 (ωs j) = true)) =
        Function.const _ false := by
      funext ωs
      simp
    rw [LptwyInternal.lptwyAmplifiedPMF_def, hconst, PMF.map_const]
  have hsz : sysDeg2Sat4.syntaxSize = 14 := by decide
  have hblk : lptwyBlock 4 2 = 0 := by decide
  have hw : Fits 32 (lptwyWordBound 2 0 sysDeg2Sat4) := by
    change lptwyWordBound 2 0 sysDeg2Sat4 < 2 ^ 32
    unfold lptwyWordBound
    rw [hsz, hblk]
    norm_num
  have htm : lptwyWordRAMTime 2 0 sysDeg2Sat4 = 64 := by simp [lptwyWordRAMTime]
  have hlaw := (lptwyProgram_spec (w := 32) (d := 2) (reps := 0) (T := 64) sysDeg2Sat4 hw
    (by omega)).2.2.2
  exact ⟨hpmf, hlaw.trans hpmf⟩

/-- Small-`n` fallback witness: when `lptwyBlock 4 2 = 0`, `lptwyWordRAMTime` exceeds `2 ^ 4`. -/
example : 2 ^ 4 < lptwyWordRAMTime 2 1 sysDeg2Sat4 := by
  have hsz : sysDeg2Sat4.syntaxSize = 14 := by decide
  have hblk : lptwyBlock 4 2 = 0 := by decide
  unfold lptwyWordRAMTime
  rw [hsz, hblk]
  norm_num

/-- Concrete instantiation of the upgraded uniform-`reps` asymptotic theorems at `reps = 2 * n`
for `d = 1` (`1 / 6` saving), `d = 3` (`1 / 15` saving), and unified end-to-end Word-RAM
execution at `d = 2` (`1 / 10` saving with `2 ^ (-n)` error). -/
example :
    (∃ N₀ : ℕ, ∀ (n m : ℕ) (sys : F2PolySystem n m),
      N₀ ≤ n → sys.syntaxSize ≤ 10 * (n + 1) ^ 2 →
      lptwyWordRAMTime 1 (2 * n) sys < 2 ^ (n - n / 6)) ∧
    (∃ N₀ : ℕ, ∀ (n m : ℕ) (sys : F2PolySystem n m),
      N₀ ≤ n → sys.syntaxSize ≤ 10 * (n + 1) ^ 2 →
      lptwyWordRAMTime 3 (2 * n) sys < 2 ^ (n - n / 15)) ∧
    (∃ N₀ : ℕ, ∀ (n m w : ℕ) (sys : F2PolySystem n m),
      N₀ ≤ n → sys.syntaxSize ≤ 10 * (n + 1) ^ 2 →
      Fits w (lptwyWordBound 2 (2 * n) sys) →
      lptwyWordRAMTime 2 (2 * n) sys < 2 ^ (n - n / 10) ∧
        RandHaltsWithin w lptwyProgram (State.init (encodeLptwyInput 2 (2 * n) sys))
          (2 ^ (n - n / 10)) ∧
        (¬ sys.IsSatisfiable →
          (evalRand w lptwyProgram (2 ^ (n - n / 10))
            (State.init (encodeLptwyInput 2 (2 * n) sys))).map RandCfg.accepts =
            PMF.pure false) ∧
        (sys.degreeBound 2 → sys.IsSatisfiable →
          1 - (2⁻¹ : ℝ≥0∞) ^ n ≤
            ((evalRand w lptwyProgram (2 ^ (n - n / 10))
              (State.init (encodeLptwyInput 2 (2 * n) sys))).map RandCfg.accepts) true)) := by
  refine ⟨?_, ?_, exists_lptwyProgram_asymptotic_of_two_le 2 (by decide) 2 10⟩
  · obtain ⟨N₀, hN₀⟩ := exists_lptwyWordRAMTime_lt_two_pow 1 2 10 1 2
    exact ⟨N₀, fun n m sys hn hsz => hN₀ n m (2 * n) sys hn hsz (by rw [pow_one]; omega)⟩
  · obtain ⟨N₀, hN₀⟩ := exists_lptwyWordRAMTime_lt_two_pow_of_two_le 3 (by decide) 2 10 1 2
    exact ⟨N₀, fun n m sys hn hsz => hN₀ n m (2 * n) sys hn hsz (by rw [pow_one]; omega)⟩

end CslibFrontierTests.Algorithms.SAT.F2PolySystemSAT
