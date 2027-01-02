/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union

/-!
# Hash maps with balanced fibers on prescribed cells

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, "Identifying a word from its reports"].**
Let `C_1, …, C_K` be subsets of a finite set `A`, each with at least `μ₀ |B|` elements, and let
`0 ≤ ε ≤ 1`. If `2 K |B| e^{-ε² μ₀ / 3} < 1`, some map `σ : A → B` has every fiber inside every cell
within a factor `1 ± ε` of its mean: `|#{a ∈ C_k : σ a = b} - |C_k| / |B|| < ε |C_k| / |B|`
(`Cslib.Probability.exists_balanced_hash`). A uniformly random map has this property for one
cell and one value except with probability `2 e^{-ε² |C_k| / (3 |B|)}`, by the multiplicative
Chernoff bound (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`), and a union bound over the
`K |B|` tests leaves a good map. In the paper the cells are the typical report cells and the maps
are the hashes `σ_a` between successive batches.

## Main results

* `Cslib.Probability.exists_balanced_hash`: a map whose fibers on every cell are within a factor
  `1 ± ε` of their means.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Probability

/-- **Balanced hash maps exist.** If the cells `cell k ⊆ A` have at least `μ₀ |B|` elements and
`2 K |B| e^{-ε² μ₀ / 3} < 1` for `K` cells and `0 ≤ ε ≤ 1`, some map `σ : A → B` puts
`|cell k| / |B| (1 ± ε)` points of every cell `cell k` into every fiber `σ⁻¹ b`, with strict
inequalities. -/
theorem exists_balanced_hash {A B κ : Type*} [Finite A] [Fintype B] [Nonempty B]
    [DecidableEq B] [Fintype κ] (cell : κ → Finset A) {ε μ₀ : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hcell : ∀ k, μ₀ ≤ #(cell k) / Fintype.card B)
    (hunion : Fintype.card κ * Fintype.card B * (2 * Real.exp (-(ε ^ 2 * μ₀ / 3))) < 1) :
    ∃ σ : A → B, ∀ k b, |(#{a ∈ cell k | σ a = b} : ℝ) - #(cell k) / Fintype.card B| <
      ε * (#(cell k) / Fintype.card B) := by
  classical
  have := Fintype.ofFinite A
  let p : A → _root_.PMF B := fun _ => PMF.uniformOfFintype B
  let score : κ × B → A → B → ℝ := fun kb a x => if a ∈ cell kb.1 ∧ x = kb.2 then 1 else 0
  have hmean (kb : κ × B) :
      ∑ a, ∑ x, (p a x).toReal * score kb a x = #(cell kb.1) / Fintype.card B := by
    simp [p, score, ite_and, sum_ite_mem, div_eq_mul_inv]
  have hX (kb : κ × B) (σ : A → B) : ∑ a, score kb a (σ a) = #{a ∈ cell kb.1 | σ a = kb.2} := by
    simp [score, ite_and, sum_ite_mem]
  -- The bad events: some fiber is off by a factor `ε`.
  let Bad : κ × B → Set (A → B) := fun kb =>
    {σ | ε * ∑ a, ∑ x, (p a x).toReal * score kb a x ≤
      |∑ a, score kb a (σ a) - ∑ a, ∑ x, (p a x).toReal * score kb a x|}
  have hbad (kb : κ × B) : ((PMF.pi p).toOuterMeasure (Bad kb)).toReal ≤
      2 * Real.exp (-(ε ^ 2 * μ₀ / 3)) := by
    refine (PMF.pi_sum_abs_sub_mean_ge_mul p (score kb) (fun a x _ => by
      simp only [score]; split_ifs <;> norm_num) hε hε₁).le.trans ?_
    rw [hmean]
    gcongr
    exact hcell kb.1
  have hU : ((PMF.pi p).toOuterMeasure (⋃ kb ∈ (univ : Finset (κ × B)), Bad kb)).toReal < 1 := by
    refine (PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _).trans_lt ?_
    refine (sum_le_sum fun kb _ => hbad kb).trans_lt ?_
    simpa [Fintype.card_prod, mul_assoc] using hunion
  obtain ⟨σ, hσ, -⟩ := (PMF.toOuterMeasure_toReal_pos_iff (PMF.pi p)
    (⋃ kb ∈ (univ : Finset (κ × B)), Bad kb)ᶜ).1 (by
      linarith [PMF.toOuterMeasure_toReal_add_compl (PMF.pi p)
        (⋃ kb ∈ (univ : Finset (κ × B)), Bad kb)])
  refine ⟨σ, fun k b => ?_⟩
  have hkb : σ ∉ Bad (k, b) := fun h => hσ (Set.mem_biUnion (Finset.mem_coe.2 (mem_univ _)) h)
  simpa [Bad, hmean, hX] using hkb

end Cslib.Probability
