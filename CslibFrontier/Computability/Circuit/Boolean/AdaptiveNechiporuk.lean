/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.DecisionTree.AdaptiveCut
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import CslibFrontier.Computability.Circuit.Boolean.Nechiporuk
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Tactic.NatLog

/-!
# Adaptive queries to subfunctions of formulas

Each level of a binary decision tree has a fixed formula. At each node the tree may choose
any assignment outside the block `Y` and query the resulting subfunction. We combine
Nechiporuk's subfunction count [Nechiporuk1966] with the adaptive cut bound. The application
to this model is an independent formulation.

## Main results

* `Cslib.Circuits.Boolean.exists_not_computed_of_leafSizeIn` gives a lower bound when the
  number of leaves in `Y` beyond the first two per formula sums to at most ten.

A formula with `e` such extra leaves offers at most `2 ^ (6 + 4e)` subfunctions. A suffix of
length `q` therefore costs at most `7 · 2 ^ q` bits before extra leaves, including the output
bits. When `q ≥ 1`, the ten extra leaves cost at most `20 · 2 ^ q` bits anywhere in the tree.
This leaves `5 · 2 ^ q` of the `32 · 2 ^ q` bits for the prefix.

## References

* [E. I. Nechiporuk, *On a Boolean function*][Nechiporuk1966]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString

variable {σ : Signature} {n : ℕ} (harity : ∀ op, σ.Arity op ≤ 2)
    (I : Interpretation σ Bool) (Y : Finset (Fin n))

include harity

private theorem card_subfunctions_le_of_excess (F : Formula σ n) :
    #(subfunctions (F.eval I) Y) ≤ 2 ^ (6 + 4 * (F.leafSizeIn Y - 2)) := by
  by_cases hz : F.leafSizeIn Y = 0
  · exact (card_subfunctions_le harity I F Y).trans (by nat_log)
  · exact Nat.le_of_mul_le_mul_left
      ((four_mul_card_subfunctions_le harity I F hz).trans (by nat_log)) (by decide : 0 < 4)

/-- Each level in the prefix contributes just one subfunction on a fixed path. -/
private theorem prefix_le (P : List (Formula σ n)) :
    (P.map (fun F => #(subfunctions (F.eval I) Y))).prod ≤
      2 ^ (6 * P.length + 4 * (P.map fun F => F.leafSizeIn Y - 2).sum) := by
  induction P with
  | nil => simp
  | cons F P ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.length_cons]
    refine (Nat.mul_le_mul (card_subfunctions_le_of_excess harity I Y F) ih).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- In a suffix of length `q`, each extra leaf costs at most four bits at each of at most
`2 ^ (q - 1)` nodes. The factor `2 ^ 6` accounts for the missing node in `2 ^ q - 1`. -/
private theorem suffix_le (Q : List (Formula σ n)) :
    (Q.map fun F => subfunctions (F.eval I) Y).foldr (fun L c => #L * c ^ 2) 2 * 2 ^ 6 ≤
      2 ^ ((7 + 2 * (Q.map fun F => F.leafSizeIn Y - 2).sum) * 2 ^ Q.length) := by
  induction Q with
  | nil => simp
  | cons F Q ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (card_subfunctions_le_of_excess harity I Y F))).trans ?_
    have step (e c : ℕ) :
        2 ^ (6 + 4 * e) * c ^ 2 * 2 ^ 6 = 2 ^ (4 * e) * (c * 2 ^ 6) ^ 2 := by
      rw [pow_add, mul_pow, sq (2 ^ 6)]
      simp only [mul_comm, mul_left_comm]
    rw [step]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 2)).trans ?_
    rw [← pow_mul, ← pow_add, pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.le_mul_of_pos_right (2 * (F.leafSizeIn Y - 2)) (Nat.two_pow_pos Q.length)
    simp only [mul_add, add_mul, ← mul_assoc]
    omega

private theorem cut_lt (P Q : List (Formula σ n))
    (hexcess : ((P ++ Q).map fun F => F.leafSizeIn Y - 2).sum ≤ 10)
    (hlen : 6 * P.length < 5 * 2 ^ Q.length) :
    ((P.map fun F => subfunctions (F.eval I) Y).map Finset.card).prod *
      (Q.map fun F => subfunctions (F.eval I) Y).foldr (fun L c => #L * c ^ 2) 2 <
        2 ^ (32 * 2 ^ Q.length) := by
  rw [List.map_map]
  refine (Nat.mul_le_mul (prefix_le harity I Y P)
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2 ^ 6)).trans
      (suffix_le harity I Y Q))).trans_lt ?_
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  by_cases hq : Q.length = 0
  · have hp : P.length = 0 := by
      rw [hq] at hlen
      omega
    simp [List.length_eq_zero_iff.mp hp, List.length_eq_zero_iff.mp hq]
  -- The suffix allowance per extra leaf also covers the cost in the prefix.
  rw [List.map_append, List.sum_append] at hexcess
  have h := Nat.mul_le_mul_left (2 * (P.map fun F => F.leafSizeIn Y - 2).sum)
    (Nat.le_self_pow hq 2)
  have htotal := Nat.mul_le_mul_right (2 ^ Q.length) (Nat.mul_le_mul_left 2 hexcess)
  simp only [mul_add, add_mul] at htotal ⊢
  omega

/-- A lower bound for adaptive queries to subfunctions of fan-in-two formulas.
Split the levels into a prefix `P` and a suffix `Q` of length `q`. Suppose any labeling of any
`D = 32 · 2 ^ q` rows is realized by at most a `2 ^ (-D)` fraction of seeds. With at least
`2 ^ P.length · D` rows and the given bounds on length and excess leaves, some seed defeats
every such tree. Both the choice of subfunctions and the leaf labels may depend on the seed. -/
theorem exists_not_computed_of_leafSizeIn {Ω : Type*} (f : Ω → BooleanFunction n)
    (S : Finset Ω) (rows : Finset (BitString n)) (P Q : List (Formula σ n))
    (hS : S.Nonempty) (hrows : 2 ^ (P.length + Q.length + 5) ≤ #rows)
    (hexcess : ((P ++ Q).map fun F => F.leafSizeIn Y - 2).sum ≤ 10)
    (hlen : 6 * P.length < 5 * 2 ^ Q.length)
    (hspread : ∀ A ⊆ rows, #A = 32 * 2 ^ Q.length → ∀ g : BooleanFunction n,
      #{s ∈ S | ∀ x ∈ A, f s x = g x} * 2 ^ (32 * 2 ^ Q.length) ≤ #S) :
    ∃ s ∈ S, ∀ t : DecisionTree (BooleanFunction n) Bool,
      t.UsesLevels ((P ++ Q).map fun F => subfunctions (F.eval I) Y) →
        ∃ x ∈ rows, f s x ≠ t.eval (fun q => q x) := by
  rw [List.map_append]
  refine DecisionTree.exists_not_computed_of_cut (fun x (q : BooleanFunction n) => q x) f S rows _ _
    (32 * 2 ^ Q.length) hS ?_ ?_ (cut_lt harity I Y P Q hexcess hlen)
  · rw [List.length_map, mul_comm 32, ← mul_assoc, ← pow_add]
    rw [pow_add _ _ 5] at hrows
    exact hrows
  · intro A hA hcard g
    convert! hspread A hA hcard g using 4

-- A nonempty prefix and suffix, with all truth tables as seeds on 512 rows.
omit harity in
private example :
    ∃ f : BooleanFunction 9, ∀ t : DecisionTree (BooleanFunction 9) Bool,
      t.UsesLevels (([.input 0, .input 1, .input 2, .input 3] : List (Formula signature 9)).map
        fun F => subfunctions (F.eval interpretation) univ) →
        ∃ x, f x ≠ t.eval (fun q => q x) := by
  have h := exists_not_computed_of_leafSizeIn arity_le_two interpretation
    (univ : Finset (Fin 9)) id (univ : Finset (BooleanFunction 9)) univ
    [.input 0] [.input 1, .input 2, .input 3] univ_nonempty
    (by simp [BitString]) (by simp) (by decide) (by
      intro A _ hA g
      simp only [id_eq, BooleanFunction]
      rw [ForMathlib.Fintype.card_filter_forall_mem_eq A g, Fintype.card_bool, card_compl,
        ← hA, ← pow_add, Nat.sub_add_cancel (card_le_univ A), card_univ,
        Fintype.card_fun (α := BitString 9), Fintype.card_bool])
  simpa using h

end Cslib.Circuits.Boolean
