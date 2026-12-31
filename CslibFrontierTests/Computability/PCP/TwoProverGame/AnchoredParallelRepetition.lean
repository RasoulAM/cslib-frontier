/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredParallelRepetition
import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson

/-!
# Concrete tests for `AnchoredParallelRepetition`

Exercises `Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le`,
`Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le_of_quantumValue_le`,
`Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le_base`, and
`Cslib.PCP.TwoProverGame.quantumWinProb_anchored_pow_le` on concrete games and boundary regimes:

* Strict decay `< 1` at `n = 1` and arbitrary vanishing `≤ δ` for anchored CHSH at `α = 1 / 2`
  (exercising `anchoredDecayConst_pos` substantively).
* Fixed-dimension decay via `quantumWinProb_anchored_pow_le` on anchored CHSH over 1-dimensional
  local Hilbert spaces `ι = κ = Unit`, achieving the sharper classical-value single-round bound
  `1 - (1 - α) ^ 2 / 4`.
* Boundary cases: `n = 0`, `α = 0`, `α = 1`, negative gap `ε = -1` (upper bound `v > 1`),
  singleton answer alphabets (`log (|A| * |B|) = 0`), and empty answer alphabets.

## References

* Built on the `Anchoring`, `AnchoredDecay`, and `Tsirelson` modules in
  `https://github.com/cslib-community/cslib-frontier`
  (commit `88d233f47466a9fc4f5436babe087c5de44444d5`, Apache-2.0), crediting
  Christian Reitwiessner (`@chris-ai1`).
* Broader `MIP* = RE` project architecture reference: Thomas Vidick et al.,
  `https://github.com/vidick/MIPRE-formalization`
  (commit `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0); no code was copied from it.
-/

namespace CslibFrontierTests.AnchoredParallelRepetition

open Cslib.PCP
open Cslib.PCP.TwoProverGame
open scoped unitInterval Real

/-- Fixed-dimension anchored parallel repetition (`quantumWinProb_anchored_pow_le`) on `chsh`
over 1-dimensional local Hilbert spaces `ι = κ = Unit`: every single-round strategy on
`(Unit, Unit)` is unentangled and wins `chsh` with probability at most `3 / 4`, yielding a
strictly sharper decay rate than the entangled value `cos²(π / 8)`. -/
example (α : I) (n : ℕ)
    (S : QuantumStrategy (Fin n → Option Bool) (Fin n → Option Bool)
      (Fin n → Bool) (Fin n → Bool) Unit Unit) :
    ((chsh.anchored α).pow n).quantumWinProb S ≤
      Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 * ((1 - (α : ℝ)) ^ 2 / 4) ^ 9 * (n : ℝ) /
        max (Real.log ((Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ))) 1)) := by
  refine (quantumWinProb_anchored_pow_le chsh α n S
    (v := 1 - (1 - (α : ℝ)) ^ 2 / 4) ?_).trans_eq (congrArg Real.exp (by ring))
  intro T
  let T' : QuantumStrategy Bool Bool Bool Bool Unit Unit :=
    ⟨T.state, T.norm_state, fun x => T.alice (some x), fun y => T.bob (some y)⟩
  let e : EuclideanSpace ℂ Unit := EuclideanSpace.single () 1
  let z : ℂ := T'.state.ofLp ((), ())
  have hobs (M : Cslib.Quantum.POVM Bool Unit) :
      M.observable () () = ((M.prob e false - M.prob e true : ℝ) : ℂ) ∧
        -1 ≤ M.prob e false - M.prob e true ∧ M.prob e false - M.prob e true ≤ 1 := by
    have heff (c : Bool) : M.effect c () () = (M.prob e c : ℂ) := by
      simpa [e, dotProduct, Matrix.mulVec] using (M.ofReal_prob e c).symm
    have hsum : M.prob e true + M.prob e false = 1 := by
      simpa [e, Fintype.sum_bool] using M.sum_prob e
    refine ⟨by simp [Cslib.Quantum.POVM.observable, heff],
      by linarith [M.prob_nonneg e false, M.prob_nonneg e true],
      by linarith [M.prob_nonneg e false, M.prob_nonneg e true]⟩
  have hst : star z * z = 1 := by
    have hn := T'.norm_state
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
    simp only [Fintype.sum_prod_type, Fintype.sum_unique] at hn
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hn, Complex.ofReal_one]
  let a (x : Bool) : ℝ := (T'.alice x).prob e false - (T'.alice x).prob e true
  let b (y : Bool) : ℝ := (T'.bob y).prob e false - (T'.bob y).prob e true
  have hcorr (x y : Bool) : T'.correlation x y = a x * b y := by
    rw [QuantumStrategy.correlation]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_unique,
      Matrix.kroneckerMap_apply, Pi.star_apply, (hobs (T'.alice x)).1, (hobs (T'.bob y)).1]
    change (star z * (((a x : ℂ) * (b y : ℂ)) * z)).re = a x * b y
    rw [show star z * (((a x : ℂ) * (b y : ℂ)) * z) = (star z * z) * ((a x : ℂ) * (b y : ℂ))
      by ring, hst, one_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hchsh : chsh.quantumWinProb T' ≤ 3 / 4 := by
    rw [quantumWinProb_chsh, hcorr, hcorr, hcorr, hcorr]
    rcases le_total 0 (b false + b true) with hbp | hbp <;>
      rcases le_total 0 (b false - b true) with hbm | hbm <;>
      nlinarith [(hobs (T'.alice false)).2, (hobs (T'.alice true)).2,
        (hobs (T'.bob false)).2, (hobs (T'.bob true)).2]
  have hanch : (chsh.anchored α).quantumWinProb T =
      1 - (1 - (α : ℝ)) ^ 2 * (1 - chsh.quantumWinProb T') := by
    rw [TwoProverGame.quantumWinProb, answersWinProb_anchored]
    rfl
  rw [hanch]
  nlinarith [sq_nonneg (1 - (α : ℝ))]

/-- Anchored CHSH at `α = 1 / 2` has strictly positive decay rate, so even a single repetition
has entangled value strictly below `1`, and `((chsh.anchored α).pow n).quantumValue` vanishes
as `n → ∞` (in particular, drops below any positive `δ` at some repetition count `n`). -/
example :
    let α : I := ⟨1 / 2, by norm_num, by norm_num⟩
    ((chsh.anchored α).pow 1).quantumValue < 1 ∧
      ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ((chsh.anchored α).pow n).quantumValue ≤ δ := by
  intro α
  set c : ℝ := anchoredDecayConst * (α : ℝ) ^ 16 * (1 - (α : ℝ)) ^ 18 *
    (1 - chsh.quantumValue) ^ 9 /
    max (Real.log ((Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ))) 1
  have hq_lt : chsh.quantumValue < 1 := by
    rw [quantumValue_chsh]
    have hsin : 0 < Real.sin (π / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hpyth := Real.sin_sq_add_cos_sq (π / 8)
    nlinarith
  have hq : 0 < 1 - chsh.quantumValue := sub_pos.mpr hq_lt
  have hα0 : 0 < (α : ℝ) := by norm_num [α]
  have hα1 : 0 < 1 - (α : ℝ) := by norm_num [α]
  have hL : 0 < max (Real.log ((Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ))) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc : 0 < c := by
    dsimp only [c]
    have hconst := anchoredDecayConst_pos
    positivity
  have hbase (n : ℕ) : ((chsh.anchored α).pow n).quantumValue ≤ Real.exp (-(c * (n : ℝ))) := by
    have h := quantumValue_anchored_pow_le_base chsh α n
    refine h.trans_eq (congrArg Real.exp ?_)
    dsimp only [c]
    ring
  refine ⟨?_, fun δ hδ => ?_⟩
  · have h1 := hbase 1
    rw [Nat.cast_one, mul_one] at h1
    exact h1.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  · obtain ⟨n, hn⟩ := exists_nat_gt (max (-Real.log δ) 0 / c)
    refine ⟨n, (hbase n).trans ?_⟩
    have hcn : max (-Real.log δ) 0 < c * (n : ℝ) := by
      have h1 := (div_lt_iff₀ hc).mp hn
      linarith
    have hle : -(c * (n : ℝ)) ≤ Real.log δ := by linarith [le_max_left (-Real.log δ) 0]
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hδ)

/-- Boundary cases: `n = 0`, `α = 0`, and `α = 1` all reduce cleanly to `≤ 1`. -/
example (α : I) (n : ℕ) :
    ((chsh.anchored α).pow 0).quantumValue ≤ 1 ∧
      ((chsh.anchored (0 : I)).pow n).quantumValue ≤ 1 ∧
      ((chsh.anchored (1 : I)).pow n).quantumValue ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using quantumValue_anchored_pow_le chsh α 0
  · simpa using quantumValue_anchored_pow_le chsh (0 : I) n
  · have h1 : (chsh.anchored (1 : I)).quantumValue = 1 := by
      rw [quantumValue_anchored]
      norm_num
    simpa [h1] using quantumValue_anchored_pow_le chsh (1 : I) n

/-- Singleton answer alphabets (`|A| = |B| = 1`, so `log (|A| * |B|) = 0`) are handled cleanly
by the `max (log (|A| * |B|)) 1` denominator with no division by zero. -/
example (n : ℕ) :
    let G : TwoProverGame PUnit PUnit PUnit PUnit :=
      { questions := PMF.pure (PUnit.unit, PUnit.unit)
        accepts := fun _ _ _ _ => False }
    let α : I := ⟨1 / 2, by norm_num, by norm_num⟩
    ((G.anchored α).pow n).quantumValue ≤
      Real.exp (-(anchoredDecayConst * (1 / 2 : ℝ) ^ 16 * (1 / 2 : ℝ) ^ 18 * (n : ℝ))) := by
  intro G α
  have hG0 : G.quantumValue = 0 := by
    refine le_antisymm (G.quantumValue_le le_rfl fun S => ?_) G.quantumValue_nonneg
    rw [TwoProverGame.quantumWinProb_eq_sum]
    simp [G]
  have h := quantumValue_anchored_pow_le_base G α n
  refine h.trans_eq (congrArg Real.exp ?_)
  have hL : max (Real.log ((Fintype.card PUnit : ℝ) * (Fintype.card PUnit : ℝ))) 1 = 1 := by
    simp
  rw [hG0, hL]
  norm_num [α]

/-- Empty answer alphabets and negative value gaps (`ε < 0`, equivalently `v > 1`) are both handled
without extra hypotheses. -/
example (α : I) (n : ℕ) :
    let G : TwoProverGame PUnit PUnit PEmpty PUnit :=
      { questions := PMF.pure (PUnit.unit, PUnit.unit)
        accepts := fun _ _ a _ => a.elim }
    ((G.anchored α).pow n).quantumValue ≤
      Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 * (1 - (α : ℝ)) ^ 18 *
        (1 - G.quantumValue) ^ 9 * (n : ℝ) /
        max (Real.log ((Fintype.card PEmpty : ℝ) * (Fintype.card PUnit : ℝ))) 1)) ∧
    ((chsh.anchored α).pow n).quantumValue ≤
      Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 * (-1 : ℝ) ^ 9 * (n : ℝ) /
        max (Real.log ((Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ))) 1)) := by
  intro G
  refine ⟨quantumValue_anchored_pow_le_base G α n,
    quantumValue_anchored_pow_le_of_quantumValue_le chsh α n (ε := -1) ?_⟩
  linarith [(chsh.anchored α).quantumValue_le_one]

end CslibFrontierTests.AnchoredParallelRepetition
