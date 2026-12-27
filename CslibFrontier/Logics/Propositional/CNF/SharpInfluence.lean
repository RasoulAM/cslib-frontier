/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Logics.Propositional.DNF
import CslibFrontier.Logics.Propositional.CNF.Coding
import CslibFrontier.Logics.Propositional.DNF.Influence

/-!
# Sharp total influence bound for bounded-width formulas

Count boundary edges from satisfying assignments. Each sensitive variable
is forced on at least a `1/w` fraction of the orders. A solution with `m`
forced coordinates uses `2^m` seeds. Since `2m ≤ 2^m` for natural `m`, the
coding bound pays for both orientations of every boundary edge.

## Main results

* `Cslib.BitString.totalInfluence_cnf_le_width` bounds total influence by the CNF width.
* `Cslib.BitString.totalInfluence_dnf_le_width` gives the dual statement.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.17(e), p. 109.
* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability coding lemma*][PaturiPudlakZane1999].
-/

public section

namespace Cslib.BitString

open Logic.PL Finset Function

variable {n w : ℕ}

private theorem two_mul_sum_isolated_le {φ : CNF (Fin n)} (hw : ∀ c ∈ φ, c.length ≤ w) :
    2 * (∑ x : BitString n with φ.eval x = true,
      #{i | φ.eval (update x i (!x i)) = false}) ≤ w * 2 ^ n := by
  let X : Finset (BitString n) := {x | φ.eval x = true}
  have h (σ : Equiv.Perm (Fin n)) : 2 * (∑ x ∈ X, (φ.forced σ x).card) ≤ 2 ^ n := by
    rw [mul_sum]
    exact (sum_le_sum fun _ _ => Nat.mul_le_pow (by decide : 2 ≠ 1) _).trans
      (CNF.sum_two_pow_card_forced_le φ σ)
  have hsum := sum_le_sum (s := univ) fun σ _ => h σ
  rw [← mul_sum, sum_comm, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, smul_eq_mul] at hsum
  apply Nat.le_of_mul_le_mul_right _ n.factorial_pos
  rw [mul_assoc, sum_mul]
  refine le_trans (Nat.mul_le_mul_left 2 (sum_le_sum fun x hx =>
    CNF.card_isolated_mul_factorial_le hw (mem_filter.mp hx).2)) ?_
  rw [← mul_sum, mul_left_comm, mul_assoc w, mul_comm (2 ^ n)]
  exact Nat.mul_le_mul_left w hsum

/-- **Exercise 4.17(e)** [O'Donnell][ODonnell2014]. A CNF of width at most
`w` has total influence at most `w`, including when `w = 0`. -/
theorem totalInfluence_cnf_le_width {φ : CNF (Fin n)} (hw : ∀ c ∈ φ, c.length ≤ w) :
    totalInfluence (fun x => signVal (φ.eval x)) ≤ (w : ℝ) := by
  rw [totalInfluence_signVal_eq_two_mul_expect_true, Fintype.expect_eq_sum_div_card,
    ← sum_filter, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq (congrArg (2 * ·) (sum_congr rfl fun x hx => ?_)))
    (show (2 : ℝ) * (∑ x : BitString n with φ.eval x = true,
      (#{i | φ.eval (update x i (!x i)) = false} : ℝ)) ≤ _ from
        by exact_mod_cast two_mul_sum_isolated_le hw)
  simp only [(mem_filter.mp hx).2, ne_eq, Bool.not_eq_true]

/-- The same sharp bound for DNFs by complementing the output. -/
theorem totalInfluence_dnf_le_width {φ : DNF (Fin n)} (hw : ∀ t ∈ φ, t.length ≤ w) :
    totalInfluence (fun x => signVal (φ.eval x)) ≤ (w : ℝ) := by
  have h : ∀ c ∈ φ.negate, c.length ≤ w := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    simpa only [Term.length_negate] using hw t ht
  simpa only [totalInfluence_signVal, DNF.eval_negate, ne_eq, Bool.not_inj_iff]
    using totalInfluence_cnf_le_width h

end Cslib.BitString
