/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Combinatorics.SetFamily.FranklWilsonInclusion
import CslibFrontier.Foundations.Combinatorics.SetFamily.RayChaudhuriWilson
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.FranklWilson
import CslibFrontier.Computability.Complexity.ExplicitRamsey.FranklWilson
import Mathlib.Tactic.NormNum.Prime

/-!
# Ray-Chaudhuri–Wilson and Frankl–Wilson: checked instances

* The six `2`-subsets of a `4`-set attain the Ray-Chaudhuri–Wilson bound `C(4, 2)` with
  `L = {0, 1}`, and the modular Frankl–Wilson bound with `p = 3`.
* The side condition `|L| ≤ d` cannot be dropped: with `p = 5` and `L = {0, 1, 3, 4}` the same
  family satisfies the other hypotheses, but `6 > C(4, 4)`.
* The near-pencil on four points (one triple and the three pairs through the remaining point),
  pairwise meeting in one point, is a nonuniform instance of the bound `∑_{i ≤ 1} C(4, i) = 5`.
* The Frankl-Wilson graph for `p = 2`: `56 < R(9, 9)`; adjacency and recognition on names, the
  strict-sortedness test `Cslib.ForMathlib.List.isSortedLT`, concrete `p = 2` (`N = 56`)
  logarithmic encoding-length and polylog runtime checks, and the `p = 0, 1` (`Nat.log 2 1 = 0`)
  boundary checks.
-/

open Finset SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.ForMathlib.Fintype
  Cslib.ExplicitRamsey Turing.MultiTapeTM
open Cslib.ForMathlib.List (isSortedLT)

/-! ### The intersection bounds -/

/-- The six `2`-subsets of `Fin 4`. -/
def pairs : Fin 6 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]

/-- Ray-Chaudhuri–Wilson is tight: six `2`-sets pairwise meeting in `0` or `1` points. -/
example : Fintype.card (Fin 6) ≤ (Fintype.card (Fin 4)).choose #({0, 1} : Finset ℕ) :=
  card_le_choose_of_card_inter_mem_of_lt pairs (d := 2) {0, 1} (by decide) (by decide)
    (by decide)

/-- Modular Frankl–Wilson is tight at `p = 3`, `d = 2`, `L = {0, 1}`. -/
example : Fintype.card (Fin 6) ≤ (Fintype.card (Fin 4)).choose #({0, 1} : Finset (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact card_le_choose_of_card_inter_mem_zmod pairs (d := 2) {0, 1} (by decide)
    (by decide) (by decide) (by decide)

/-- Without `|L| ≤ d` the bound fails: at `p = 5`, `L = {0, 1, 3, 4}` contains every
intersection size mod `5` and avoids `d = 2`, yet six sets exceed `C(4, 4) = 1`. -/
example : (∀ i j, i ≠ j → ((#(pairs i ∩ pairs j) : ℕ) : ZMod 5) ∈ ({0, 1, 3, 4} : Finset _)) ∧
    ((2 : ℕ) : ZMod 5) ∉ ({0, 1, 3, 4} : Finset (ZMod 5)) ∧
    ¬ #({0, 1, 3, 4} : Finset (ZMod 5)) ≤ 2 ∧
    ¬ Fintype.card (Fin 6) ≤ (Fintype.card (Fin 4)).choose #({0, 1, 3, 4} : Finset (ZMod 5)) := by
  decide

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The near-pencil on `Fin 4`: pairwise intersections have exactly one point. -/
def nearPencil : Fin 4 → Finset (Fin 4) := ![{1, 2, 3}, {0, 1}, {0, 2}, {0, 3}]

/-- The nonuniform bound over `ZMod 5` with `L = {1}`: at most `1 + 4 = 5` sets. -/
example : Fintype.card (Fin 4) ≤
    ∑ i ∈ range (#({1} : Finset (ZMod 5)) + 1), (Fintype.card (Fin 4)).choose i :=
  card_le_sum_choose_of_card_inter_mem nearPencil {1} (by decide) (by decide)

/-! ### The Frankl–Wilson graph -/

/-- For `p = 3`, `d = 4` (`p - 1 ≤ d` while `d % p = 1 ≠ p - 1`): no clique of size
`C(6, 2) + 1`. -/
example : (franklWilsonGraph (Fin 6) 3 4).CliqueFree ((Fintype.card (Fin 6)).choose 2 + 1) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact cliqueFree_franklWilsonGraph (p := 3) (d := 4) (by decide)

/-- For `p = 2`: `C(8, 3) = 56 < R(9, 9)`, where `9 = C(8, 1) + 1`. -/
example : 56 < ramseyNumber 9 9 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := choose_lt_ramseyNumber_franklWilson 2
  rwa [show (2 ^ 3 : ℕ).choose (2 ^ 2 - 1) = 56 by decide,
    show (2 ^ 3 : ℕ).choose (2 - 1) + 1 = 9 by decide] at h

/-- The superpolynomial bound at `c = 2`, which needs a prime `p ≥ 15`. -/
example : ((17 ^ 3 : ℕ).choose (17 - 1) + 1) ^ 2 <
    ramseyNumber ((17 ^ 3 : ℕ).choose (17 - 1) + 1) ((17 ^ 3 : ℕ).choose (17 - 1) + 1) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact pow_lt_ramseyNumber_franklWilson (by norm_num)

/-- For `p = 2`, `d = 3`: `{0, 1, 2}` and `{0, 3, 4}` meet in one point, which is `≡ d`, so they
are not adjacent. -/
example : franklWilsonAdj { prime := 2, first := [0, 1, 2], second := [0, 3, 4] } = false := by
  decide

/-- `{0, 1, 2}` and `{0, 1, 3}` meet in two points, `≢ d (mod 2)`: adjacent. -/
example : franklWilsonAdj { prime := 2, first := [0, 1, 2], second := [0, 1, 3] } = true := by
  decide

/-- Disjoint sets meet in zero points: adjacent for `p = 2`. -/
example : franklWilsonAdj { prime := 2, first := [0, 1, 2], second := [3, 4, 5] } = true := by
  decide

/-- A vertex is not adjacent to itself. -/
example : franklWilsonAdj { prime := 2, first := [0, 1, 2], second := [0, 1, 2] } = false := by
  decide

example : franklWilsonIsLabel (2, [0, 5, 7]) = true := by decide

/-- Entries must lie below `p ^ 3 = 8`. -/
example : franklWilsonIsLabel (2, [0, 5, 8]) = false := by decide

/-- Entries must be strictly increasing. -/
example : franklWilsonIsLabel (2, [0, 5, 5]) = false := by decide

/-- Names must have `p ^ 2 - 1 = 3` entries. -/
example : franklWilsonIsLabel (2, [0, 5]) = false := by decide

example : isSubsetLabel { bound := 10, size := 2, entries := [3, 9] } = true := by decide

example : isSortedLT [1, 4, 6] = true := by decide

example : isSortedLT [1, 4, 4] = false := by decide

example : isSortedLT ([] : List ℕ) = true := by decide

example : subsetAdj { modulus := 3, residue := 2, first := [1, 2], second := [2, 4] } = true := by
  decide

/-- Adjacency in the Frankl–Wilson graph on `Fin 8` with `p = 2`, `d = 3` is `franklWilsonAdj`. -/
example (s t : {s : Finset (Fin (2 ^ 3)) // #s = 2 ^ 2 - 1}) :
    (franklWilsonGraph (Fin (2 ^ 3)) 2 (2 ^ 2 - 1)).Adj s t ↔
      franklWilsonAdj { prime := 2, first := subsetLabel s, second := subsetLabel t } = true :=
  franklWilsonGraph_adj_iff_franklWilsonAdj s t

/-! ### Query structure encodings and decidable equality -/

-- Encoded words unchanged from the former right-nested binary-natural tuple encodings.
example (q : SubsetLabelQuery) :
    encSubsetLabelQuery q =
      encProd encNat (encProd encNat (encList encNat)) (q.bound, q.size, q.entries) := rfl

example (q : SubsetAdjQuery) :
    encSubsetAdjQuery q =
      encProd encNat (encProd encNat (encProd (encList encNat) (encList encNat)))
        (q.modulus, q.residue, q.first, q.second) := rfl

example (q : FranklWilsonAdjQuery) :
    encFranklWilsonAdjQuery q =
      encProd encNat (encProd (encList encNat) (encList encNat))
        (q.prime, q.first, q.second) := rfl

-- Computable `DecidableEq` distinguishes every field of each query structure.
example :
    let q : SubsetLabelQuery := { bound := 10, size := 2, entries := [3, 9] }
    q = ⟨10, 2, [3, 9]⟩ ∧
      q ≠ { q with bound := 11 } ∧
      q ≠ { q with size := 3 } ∧
      q ≠ { q with entries := [3, 8] } := by
  decide

example :
    let q : SubsetAdjQuery := { modulus := 3, residue := 2, first := [1, 2], second := [2, 4] }
    q = ⟨3, 2, [1, 2], [2, 4]⟩ ∧
      q ≠ { q with modulus := 5 } ∧
      q ≠ { q with residue := 1 } ∧
      q ≠ { q with first := [1, 3] } ∧
      q ≠ { q with second := [2, 5] } := by
  decide

example :
    let q : FranklWilsonAdjQuery := { prime := 2, first := [0, 1, 2], second := [0, 1, 3] }
    q = ⟨2, [0, 1, 2], [0, 1, 3]⟩ ∧
      q ≠ { q with prime := 3 } ∧
      q ≠ { q with first := [0, 1, 4] } ∧
      q ≠ { q with second := [0, 1, 2] } := by
  decide

/-! ### Logarithmic encoding-length bounds and `p < 2` boundaries -/

/-- Positive `p = 2` (`N = C(8, 3) = 56`, `Nat.log 2 56 = 5`) encoding-length check: concrete
3-subsets of `Fin 8` satisfy `length_encList_subsetLabel_le`,
`length_encFranklWilsonLabelQuery_le`, and `length_encFranklWilsonAdjQuery_le`, and instantiate the
polylogarithmic-in-`N` bounds. -/
example :
    let s : {s : Finset (Fin (2 ^ 3)) // #s = 2 ^ 2 - 1} := ⟨{0, 5, 7}, by decide⟩
    let t : {s : Finset (Fin (2 ^ 3)) // #s = 2 ^ 2 - 1} := ⟨{0, 1, 2}, by decide⟩
    (2 ^ 3 : ℕ).choose (2 ^ 2 - 1) = 56 ∧
      Nat.log 2 ((2 ^ 3 : ℕ).choose (2 ^ 2 - 1)) = 5 ∧
      (encList encNat (subsetLabel s)).length ≤ 13 * Nat.log 2 ((2 ^ 3).choose (2 ^ 2 - 1)) ∧
      (encFranklWilsonLabelQuery (2, subsetLabel s)).length ≤
        15 * Nat.log 2 ((2 ^ 3).choose (2 ^ 2 - 1)) ∧
      (encFranklWilsonAdjQuery
        { prime := 2, first := subsetLabel s, second := subsetLabel t }).length ≤
        41 * Nat.log 2 ((2 ^ 3).choose (2 ^ 2 - 1)) ∧
      (∃ (c d k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
        tm.ComputesInTimeAndSpace
          (encFranklWilsonLabelQuery (2, subsetLabel s))
          (encBool (franklWilsonIsLabel (2, subsetLabel s)))
          (c * 5 ^ d) (c * 5 ^ d)) := by
  intro s t
  have h56 : (2 ^ 3 : ℕ).choose (2 ^ 2 - 1) = 56 := by decide
  have hlog : Nat.log 2 ((2 ^ 3 : ℕ).choose (2 ^ 2 - 1)) = 5 := by rw [h56]; decide
  obtain ⟨c, d, k, State, hfin, tm, -, hpoly⟩ := franklWilsonIsLabel_polylog_on_labels
  refine ⟨h56, hlog, length_encList_subsetLabel_le s,
    length_encFranklWilsonLabelQuery_le le_rfl s, length_encFranklWilsonAdjQuery_le le_rfl s t,
    c, d, k, State, hfin, tm, ?_⟩
  simpa only [hlog] using hpoly 2 le_rfl s

/-- Concrete `p = 2` bit-length `decide` checks on valid vertex labels `[0, 5, 7]` and `[0, 1, 2]`
(`N = C(8, 3) = 56`, `Nat.log 2 56 = 5`), confirming exact encoded lengths lie well within the
`13 * 5`, `15 * 5`, and `41 * 5` bounds. -/
example :
    franklWilsonIsLabel (2, [0, 5, 7]) = true ∧
      franklWilsonIsLabel (2, [0, 1, 2]) = true ∧
      (encList encNat [0, 5, 7]).length = 15 ∧
      (encFranklWilsonLabelQuery (2, [0, 5, 7])).length = 20 ∧
      (encFranklWilsonAdjQuery
        { prime := 2, first := [0, 5, 7], second := [0, 1, 2] }).length = 45 := by
  decide

/-- Boundary check at `p = 0` and `p = 1`: `mul_log_le_log_choose_franklWilson` and
`length_encList_subsetLabel_le` hold unconditionally, whereas at `p = 1` (`N = C(1, 0) = 1`,
`Nat.log 2 1 = 0`) both encoded queries have strictly positive bit length (`3` and `4`), showing
`2 ≤ p` is necessary for a pure multiplicative `c * Nat.log 2 N` query-length bound. -/
example :
    let s0 : {s : Finset (Fin (0 ^ 3)) // #s = 0 ^ 2 - 1} := ⟨∅, by decide⟩
    let s1 : {s : Finset (Fin (1 ^ 3)) // #s = 1 ^ 2 - 1} := ⟨∅, by decide⟩
    (0 ^ 2 - 1) * Nat.log 2 0 ≤ Nat.log 2 ((0 ^ 3).choose (0 ^ 2 - 1)) ∧
      (1 ^ 2 - 1) * Nat.log 2 1 ≤ Nat.log 2 ((1 ^ 3).choose (1 ^ 2 - 1)) ∧
      (encList encNat (subsetLabel s0)).length ≤ 13 * Nat.log 2 ((0 ^ 3).choose (0 ^ 2 - 1)) ∧
      (encList encNat (subsetLabel s1)).length ≤ 13 * Nat.log 2 ((1 ^ 3).choose (1 ^ 2 - 1)) ∧
      (1 ^ 3 : ℕ).choose (1 ^ 2 - 1) = 1 ∧
      Nat.log 2 ((1 ^ 3 : ℕ).choose (1 ^ 2 - 1)) = 0 ∧
      (encFranklWilsonLabelQuery (1, subsetLabel s1)).length = 3 ∧
      (encFranklWilsonAdjQuery
        { prime := 1, first := subsetLabel s1, second := subsetLabel s1 }).length = 4 ∧
      ∀ c : ℕ, ¬ (encFranklWilsonLabelQuery (1, subsetLabel s1)).length ≤
        c * Nat.log 2 ((1 ^ 3).choose (1 ^ 2 - 1)) := by
  intro s0 s1
  have hsub : subsetLabel s1 = [] := by
    have hmem : subsetLabel s1 ∈
        {l | isSubsetLabel { bound := 1 ^ 3, size := 1 ^ 2 - 1, entries := l } = true} := by
      rw [← range_subsetLabel]
      exact ⟨s1, rfl⟩
    simp only [Set.mem_ofPred_eq, isSubsetLabel, Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact List.eq_nil_of_length_eq_zero hmem.1.1
  have h1 : (1 ^ 3 : ℕ).choose (1 ^ 2 - 1) = 1 := by decide
  have hlog : Nat.log 2 ((1 ^ 3 : ℕ).choose (1 ^ 2 - 1)) = 0 := by rw [h1]; decide
  have hp : (encFranklWilsonLabelQuery (1, subsetLabel s1)).length = 3 := by
    rw [hsub]; decide
  have ha : (encFranklWilsonAdjQuery
      { prime := 1, first := subsetLabel s1, second := subsetLabel s1 }).length = 4 := by
    rw [hsub]; decide
  refine ⟨mul_log_le_log_choose_franklWilson 0, mul_log_le_log_choose_franklWilson 1,
    length_encList_subsetLabel_le s0, length_encList_subsetLabel_le s1, h1, hlog, hp, ha,
    fun c hc => ?_⟩
  rw [hp, hlog, Nat.mul_zero] at hc
  exact Nat.not_succ_le_zero 2 hc
