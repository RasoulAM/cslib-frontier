/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.RandomizedEquality.PublicCoin
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RectangleRank

/-!
# One-sided randomized communication versus exactly-one rectangle witnesses

Two-party non-equality has a two-bit public-coin protocol with error at most `1/2` on unequal
pairs, and no error on equal pairs. In contrast, any family of rectangles that hits every unequal
pair exactly once and every equal pair zero or at least twice has at least `2 ^ n - 1` members on
`n`-bit inputs. In particular its `US` cost is linear, separating `RP^cc` from `US^cc`.

## Main definitions

* `Cslib.Communication.PublicCoin.SolvesRP`: one-sided public-coin correctness.
* `Cslib.Communication.Nondeterministic.IsExactOneCover`: the `US` rectangle condition.
* `Cslib.Communication.Nondeterministic.usComplexityFun`: minimum `US` witness length.
* `Cslib.Communication.RPCC`, `Cslib.Communication.USCC`: polylogarithmic-cost classes of
  families of total two-party Boolean functions.

## Main results

* `Cslib.Communication.exists_rpProtocol_not_equality`: a two-bit one-sided protocol.
* `Cslib.Communication.Nondeterministic.IsExactOneCover.card_sub_one_le`: an exactly-one
  rectangle representation of non-equality on a finite type of size `N` needs `N - 1` rectangles.
* `Cslib.Communication.Nondeterministic.usComplexityFun_not_equality`: exact `US` cost `n`.
* `Cslib.Communication.RPCC_not_subset_USCC`: the class separation witnessed by non-equality.

## References

* [M. Göös, T. Pitassi, T. Watson, *The Landscape of Communication Complexity
  Classes*][GoosPitassiWatson2018Landscape], Observation 7.2 and Definitions B.2 and B.9
  ([NSF copy](https://par.nsf.gov/servlets/purl/10090758), pp. 35, 44 and 46).
-/

public section

namespace Cslib.Communication

variable {X Y ι : Type*}

/-- RP correctness on a total Boolean function: at most `1/2` error on yes inputs and no error on
no inputs (Definition B.9 of [GoosPitassiWatson2018Landscape]). -/
@[expose] def PublicCoin.SolvesRP (μ : PublicCoin X Y Bool) (f : X → Y → Bool) : Prop :=
  ∀ x y, μ.errorProb (fun x y b => f x y = b) x y ≤ if f x y then 1 / 2 else 0

open Probability in
/-- Negating the one-bit equality hash test gives a depth-two RP protocol for non-equality. -/
theorem exists_rpProtocol_not_equality [Finite X] [DecidableEq X] :
    ∃ μ : PublicCoin X X Bool, μ.SolvesRP (fun x y => !equality x y) ∧ μ.depth ≤ 2 := by
  have := Fintype.ofFinite X
  let μ := eqHashPublicCoin X 1
  refine ⟨μ.map (Protocol.map Bool.not), fun x y => ?_, ?_⟩
  · have herr :
        PublicCoin.errorProb (μ.map (Protocol.map Bool.not))
            (fun x y b => (!equality x y) = b) x y =
          μ.errorProb (fun x y b => equality x y = b) x y := by
      simp only [PublicCoin.errorProb, PMF.errorProb_map, Protocol.run_map, Bool.not_inj_iff]
    rw [herr]
    by_cases hxy : x = y
    · subst y
      rw [show μ.errorProb (fun x y b => equality x y = b) x x = 0 from
        eqHashPublicCoin_errorProb_self 1 x]
      simp [equality]
    · simpa [equality, hxy, pow_one] using
        eqHashPublicCoin_solves (X := X) 1 x (Set.mem_univ _) y (Set.mem_univ _)
  · exact (PMF.maxCost_map_le Protocol.depth Protocol.depth (Protocol.map Bool.not) μ
      fun p _ => (Protocol.depth_map Bool.not p).le).trans (eqHashPublicCoin_depth_le 1)

namespace Nondeterministic

/-- A `US` rectangle family outputs true exactly when a unique index hits the input
(Definition B.2 of [GoosPitassiWatson2018Landscape]). Unlike `IsPartitionCover` for a total
function's true entries, it may hit a rejecting input two or more times. Repeated rectangles
count as separate indices. -/
@[expose] def IsExactOneCover (f : X → Y → Bool) (C : ι → Set X × Set Y) : Prop :=
  ∀ x y, (∃! i, x ∈ (C i).1 ∧ y ∈ (C i).2) ↔ f x y = true

/-- Minimum length of the witnesses indexing an exactly-one rectangle family, or `⊤` if no
such family exists. -/
@[expose] noncomputable def usComplexityFun (f : X → Y → Bool) : ℕ∞ :=
  ⨅ k : {k : ℕ // ∃ C : BitString k → Set X × Set Y, IsExactOneCover f C}, (k.val : ℕ∞)

open Finset Cslib.ForMathlib.Matrix in
/-- **Observation 7.2** of [GoosPitassiWatson2018Landscape], rectangle lower bound:
subtracting the all-ones matrix from the hit-count matrix leaves a full-rank diagonal matrix. -/
theorem IsExactOneCover.card_sub_one_le [Fintype X] [DecidableEq X] [Fintype ι]
    {C : ι → Set X × Set X} (hC : IsExactOneCover (fun x y => !equality x y) C) :
    Fintype.card X - 1 ≤ Fintype.card ι := by
  classical
  let count (x y : X) := #{i | x ∈ (C i).1 ∧ y ∈ (C i).2}
  have hcount (x y : X) : count x y = 1 ↔ x ≠ y :=
    (Fintype.existsUnique_iff_card_one _).symm.trans (by simpa [equality] using hC x y)
  let d (x : X) : ℚ := (count x x : ℚ) - 1
  let rect : Option ι → Set X × Set X := fun i => i.elim (Set.univ, Set.univ) C
  let w : Option ι → ℚ := fun i => i.elim (-1) (fun _ => 1)
  have hrank : (Matrix.diagonal d).rank ≤
      (weightedRectangleSupport univ rect w).card := by
    apply rank_le_card_weightedRectangleSupport
    intro x y
    have hsum : (∑ i : ι, if x ∈ (C i).1 ∧ y ∈ (C i).2 then (1 : ℚ) else 0) = count x y := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [Fintype.sum_option]
    simp only [rect, w, Option.elim, Set.mem_univ, and_self, ite_true]
    calc
      _ = -1 + (count x y : ℚ) := by
        by_cases hxy : x = y
        · subst y
          simp [d, sub_eq_add_neg, add_comm]
        · simp [Matrix.diagonal_apply_ne _ hxy, (hcount x y).mpr hxy]
      _ = _ := congrArg (fun r : ℚ => -1 + r) hsum.symm
  have hd (x : X) : d x ≠ 0 := by
    have hc : count x x ≠ 1 := fun h => (hcount x x).mp h rfl
    exact sub_ne_zero.mpr (by exact_mod_cast hc)
  rw [Matrix.rank_diagonal, Fintype.card_congr (Equiv.subtypeUnivEquiv hd)] at hrank
  have hle := hrank.trans (card_weightedRectangleSupport_le univ rect w)
  rw [card_univ, Fintype.card_option] at hle
  omega

/-- Non-equality on `n`-bit strings has exactly `n` bits of `US` complexity, including at lengths
zero and one. For `n ≥ 2` the lower bound follows from the rectangle count; for `n = 1` a single
rectangle covering both off-diagonal inputs also hits both diagonal inputs. The upper bound
uses one rectangle per row. -/
theorem usComplexityFun_not_equality (n : ℕ) :
    usComplexityFun (fun x y : BitString n => !equality x y) = n := by
  classical
  apply le_antisymm
  · apply ENat.iInf_subtype_natCast_le (d := id) (w := n)
    refine ⟨fun i => ({i}, {y | i ≠ y}), fun x y => ?_⟩
    constructor
    · rintro ⟨i, ⟨hi, hne⟩, _⟩
      simpa [equality, show x = i from hi] using hne
    · intro h
      exact ⟨x, ⟨rfl, by simpa [equality] using h⟩, fun i hi => (show x = i from hi.1).symm⟩
  · rw [usComplexityFun, le_iInf_iff]
    rintro ⟨k, C, hC⟩
    apply Nat.cast_le.mpr
    change n ≤ k
    by_contra! hkn
    have hcard := hC.card_sub_one_le
    simp only [BitString.card] at hcard
    by_cases h1 : n = 1
    · have hk : k = 0 := by omega
      subst k
      obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card (BitString n) by
        simp [h1])
      obtain ⟨i, hi, _⟩ := (hC x y).mpr (by simp [equality, hxy])
      obtain ⟨j, hj, _⟩ := (hC y x).mpr (by simp [equality, hxy.symm])
      rw [Subsingleton.elim j i] at hj
      simpa [equality] using (hC x x).mp ⟨i, ⟨hi.1, hj.2⟩, fun _ _ => Subsingleton.elim _ _⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have hpow : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      have hm : 1 < 2 ^ m := Nat.one_lt_pow (by omega) Nat.one_lt_two
      rw [pow_succ] at hcard
      omega

end Nondeterministic

/-- Polylogarithmic-cost public-coin RP on families of total two-party Boolean functions. -/
@[expose] def RPCC : Set (∀ n, BitString n → BitString n → Bool) :=
  {F | ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
    ∃ μ : PublicCoin (BitString n) (BitString n) Bool,
      μ.SolvesRP (F n) ∧ μ.depth ≤ (p (Nat.clog 2 n + 1) : ℕ∞)}

/-- Polylogarithmic witness length in the exactly-one rectangle model on families of total
two-party Boolean functions. -/
@[expose] def USCC : Set (∀ n, BitString n → BitString n → Bool) :=
  {F | ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
    Nondeterministic.usComplexityFun (F n) ≤ (p (Nat.clog 2 n + 1) : ℕ∞)}

open Filter in
/-- **`RP^cc ⊄ US^cc`** (Observation 7.2 of [GoosPitassiWatson2018Landscape]):
non-equality has constant-cost RP protocols but cannot have polylogarithmic `US` cost. -/
theorem RPCC_not_subset_USCC : ¬ RPCC ⊆ USCC := by
  intro h
  have hRP : (fun _ x y => !equality x y) ∈ RPCC :=
    ⟨fun _ => 2, PolynomiallyBounded.const 2, fun _ => exists_rpProtocol_not_equality⟩
  obtain ⟨p, hp, hUS⟩ := h hRP
  have hpoly : PolynomiallyBounded (fun m => p (m + 1)) :=
    hp.comp (by fun_prop)
  obtain ⟨m, hm⟩ := hpoly.eventually_lt_two_pow.exists
  have hle := hUS (2 ^ m)
  rw [Nondeterministic.usComplexityFun_not_equality, Nat.clog_pow _ _ Nat.one_lt_two] at hle
  exact hm.not_ge (Nat.cast_le.mp hle)

private example :
    (fun _ x y => (!equality x (fun _ => false)) && (!equality y (fun _ => false))) ∈ USCC := by
  refine ⟨fun _ => 0, PolynomiallyBounded.const 0, fun n => ?_⟩
  let S : Set (BitString n) := {x | x ≠ fun _ => false}
  apply ENat.iInf_subtype_natCast_le (d := id) (w := 0)
  refine ⟨fun _ => (S, S), fun x y => ?_⟩
  constructor
  · rintro ⟨_, h, _⟩
    simpa [S, equality] using h
  · intro h
    have hmem : x ∈ S ∧ y ∈ S := by simpa [S, equality] using h
    exact ⟨fun _ => false, hmem, fun _ _ => Subsingleton.elim _ _⟩

-- These two rectangles hit the off-diagonal once, (false, false) twice, and (true, true) never.
private example :
    ∃ C : Bool → Set Bool × Set Bool,
      Nondeterministic.IsExactOneCover (fun x y => !equality x y) C ∧
      ∀ i, false ∈ (C i).1 ∧ false ∈ (C i).2 := by
  refine ⟨fun i => if i then ({false}, Set.univ) else (Set.univ, {false}), ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [equality, ExistsUnique, Bool.exists_bool, Bool.forall_bool]
  · intro i
    cases i <;> simp

private example : Nondeterministic.usComplexityFun
    (fun x y : BitString 2 => !equality x y) = 2 :=
  Nondeterministic.usComplexityFun_not_equality 2

end Cslib.Communication
