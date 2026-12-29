/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.Nat.Log2
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Babai Recursion Potential, Measure Well-Foundedness, and Step Inequalities

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It defines the pure-math recursion measure `Measure` (window size
`win` and optional hint base size `base`), its well-founded lexicographic order `Measure.Lt` and
linear rank `Measure.rank`, the potential function

`pot Q b n m = n ^ 2 * (m + 1) * Q ^ (b * potExp n m)`,

where `potExp n m = kap m + 4 * (Nat.log 2 n + 6) ^ 2` and `kap m = Nat.log 2 (m ^ 5)` (with
unhinted instances charged at effective base `2 * win + 1`), and the multi-child potential
inequalities for branching, non-branching, and chain-rule macro-steps.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.Measure`: structured recursion measure
  `(win, base)` with `Measure.effBase`, lexicographic order `Measure.Lt`, and linear rank
  `Measure.rank`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.kap`, `potExp`, `pot`, `Measure.pot`:
  base-logarithm term, potential exponent, and Babai's potential function.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.StepChild`, `FreeChild`, `ChainChild`,
  `ChildBudget`: child progress predicates (`3 / 4` base shrinkage, strict base/window decrease,
  `1 / 2` window drop) and budgeted child lists.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.Measure.wf_lt`,
  `Measure.rank_lt_of_lt`, `Measure.length_le_rank`: well-foundedness of the recursion order and
  polynomial stack-depth bound on any descending chain with bounded effective base.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.kap_add_two_le`, `exp_dropped`,
  `potExp_shrink`: exponent drops of at least `2` under `3 / 4` base shrinkage and
  at least `3 * Nat.log 2 n + 40` under `1 / 2` window drop.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.pot_mono`, `pow_le_pot`, `le_pot`,
  `pot_lt_of_shrink`, `pot_lt_of_drop`, `pot_none_le_closed`: unconditional monotonicity, lower
  bounds, strict single-child decrease, and closed-form upper bound for `pot`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.pot_dropped_four_mul_le`,
  `pot_step_mul`, `pot_step`, `pot_step_off`, `pot_free_sum_le`, `pot_free`, `pot_free_off`,
  `pot_chain_sum_le`, `pot_chain_off`: window-drop and multi-child potential recurrence
  inequalities with slack and per-child call offsets.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically
  lean/GraphIso/Recursion/Potential.lean, lean/GraphIso/Recursion/PotOffset.lean,
  lean/GraphIso/Main/Frame.lean (`MeasLt`, `StepChild`, `FreeChild`, `ChainChild`, `ChildList`),
  and lean/GraphIso/Main/Mini.lean (`miniRk`).
  Modifications (Apache-2.0 Section 4(b)): placed in
  `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion` on Lean 4.38, replaced raw `ℕ × Option ℕ`
  pairs with the documented `Measure` structure, factored `potExp` to eliminate repeated exponent
  expressions, used `Nat.log 2` directly without a wrapper `lam` (reusing
  `CslibFrontier.Foundations.Data.Nat.Log2`), proved well-foundedness
  `Measure.wf_lt` and chain-length bound `Measure.length_le_rank`, strengthened `exp_dropped` to
  `3 * Nat.log 2 n + 40` under `2 ≤ n` (including `x = 0`), sharpened hypotheses across `pot_mono`,
  `pot_kept_step`, `pow_le_pot`, `le_pot`, `pot_dropped_four_mul_le`, `pot_lt_of_shrink`,
  `pot_lt_of_drop`, `pot_step_mul`, `pot_step`, `pot_step_off`, `pot_free_child`, `pot_free`,
  `pot_free_off`, `pot_chain_sum_le`, and `pot_chain_off` (dropping `1 ≤ Q`, dropping `1 ≤ b` on
  `pot_chain_sum_le`, dropping `2 ≤ Q` on `pot_chain_off`, and dropping `1 ≤ n` from `pot_step_mul`,
  `pot_step_off`, `pot_free_child`, and `pot_free_off`, replacing `1 ≤ m` and `4 * m' ≤ 3 * m` with
  `m' < m` on `pot_lt_of_shrink`, replacing `∀ x ∈ ch, 1 ≤ x.win` with `ch.length ≤ n` on
  `pot_free_off` and `pot_chain_off`, weakening `n + 2 ≤ Q` to `2 ≤ Q` across drop, branching, and
  free steps, weakening `2 ≤ b` to `1 ≤ b` on `pot_step`, `pot_step_off`, and free steps, and
  relaxing `ch.length ≤ Q ^ 3` to `ch.length ≤ Q ^ 3 * n` on `pot_step_off`), minimized `@[expose]`,
  and added scoped `simp`/`grind` APIs and boundary witnesses.
* [Babai2017GraphIsomorphism]: recursion potential accounting (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* László Pyber (2017), *A CFSG-free analysis of Babai's quasipolynomial GI-algorithm*,
  `arXiv:1605.08266v2`.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Recursion

/-! ### 1. Recursion measure, well-foundedness, and stack-depth rank -/

/-- Measure of a Babai recursion instance: active window size `win` and optional hint base size
`base` (`none` represents an unhinted instance, charged at effective base `2 * win + 1`). -/
@[ext]
structure Measure where
  /-- Number of points `|W|` in the active invariant window. -/
  win : ℕ
  /-- Number of points `|Γ|` in the hint base, or `none` when no hint is attached. -/
  base : Option ℕ
  deriving DecidableEq, Repr, Inhabited

namespace Measure

/-- Effective base size of a measure: `m` for a hinted instance `some m`, or `2 * win + 1` for an
unhinted instance `none`. -/
@[expose] def effBase (x : Measure) : ℕ :=
  x.base.getD (2 * x.win + 1)

/-- Effective base of an unhinted measure. -/
@[simp, scoped grind =]
theorem effBase_mk_none (n : ℕ) : (Measure.mk n none).effBase = 2 * n + 1 := rfl

/-- Effective base of a hinted measure. -/
@[simp, scoped grind =]
theorem effBase_mk_some (n m : ℕ) : (Measure.mk n (some m)).effBase = m := rfl

/-- Lexicographic strict order on `Measure` by `(win, effBase)`. -/
@[expose] def Lt (x y : Measure) : Prop :=
  x.win < y.win ∨ (x.win = y.win ∧ x.effBase < y.effBase)

/-- Decreasing the window size strictly decreases `Measure.Lt`. -/
theorem lt_of_win_lt {x y : Measure} (h : x.win < y.win) : x.Lt y :=
  Or.inl h

/-- Preserving the window size while decreasing the effective base strictly decreases
`Measure.Lt`. -/
theorem lt_of_effBase_lt {x y : Measure} (hw : x.win = y.win) (hb : x.effBase < y.effBase) :
    x.Lt y :=
  Or.inr ⟨hw, hb⟩

/-- `Measure.Lt` is well-founded, supporting recursion and induction over Babai macro-steps. -/
theorem wf_lt : WellFounded Measure.Lt := by
  have hlex : WellFounded (Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) fun x : Measure =>
      (x.win, x.effBase)) (fun {x y} h => ?_) (InvImage.wf _ hlex)
  rcases h with hw | ⟨hw, hb⟩
  · exact Prod.Lex.left _ _ hw
  · change Prod.Lex (· < ·) (· < ·) (x.win, x.effBase) (y.win, y.effBase)
    rw [hw]
    exact Prod.Lex.right _ hb

/-- Linearized rank of a measure on a domain whose effective base never exceeds `bound + 1`. -/
@[expose] def rank (bound : ℕ) (x : Measure) : ℕ :=
  x.win * (bound + 2) + x.effBase

/-- Rank of a zero-window measure equals its effective base. -/
@[simp, scoped grind =]
theorem rank_mk_zero (bound : ℕ) (b : Option ℕ) :
    (Measure.mk 0 b).rank bound = b.getD 1 := by
  simp only [rank, effBase, zero_mul, zero_add, mul_zero]

/-- A strictly smaller measure with `effBase ≤ bound + 1` has strictly smaller `rank bound`. -/
theorem rank_lt_of_lt {bound : ℕ} {x y : Measure} (h : x.Lt y) (hb : x.effBase ≤ bound + 1) :
    x.rank bound < y.rank bound := by
  unfold rank
  rcases h with hw | ⟨hw, hbe⟩
  · have hmul : (x.win + 1) * (bound + 2) ≤ y.win * (bound + 2) := Nat.mul_le_mul_right _ hw
    rw [Nat.succ_mul] at hmul
    omega
  · rw [hw]
    omega

/-- Upper bound on `rank bound` from window and effective-base bounds. -/
theorem rank_le_of_bounds {bound n : ℕ} {x : Measure} (hw : x.win ≤ n)
    (hb : x.effBase ≤ bound + 1) :
    x.rank bound ≤ n * (bound + 2) + (bound + 1) := by
  unfold rank
  have hmul : x.win * (bound + 2) ≤ n * (bound + 2) := Nat.mul_le_mul_right _ hw
  omega

/-- Any `Measure.Lt`-descending stack `x :: xs` whose descendants have effective base at most
`bound + 1` has tail length at most `x.rank bound`. -/
theorem length_le_rank {bound : ℕ} :
    ∀ {x : Measure} {xs : List Measure},
      List.IsChain (fun parent child => child.Lt parent) (x :: xs) →
      (∀ y ∈ xs, y.effBase ≤ bound + 1) →
      xs.length ≤ x.rank bound
  | _, [], _, _ => Nat.zero_le _
  | x, y :: ys, hch, hb => by
    rw [List.isChain_cons_cons] at hch
    have hy : y.effBase ≤ bound + 1 := hb y List.mem_cons_self
    have hlt : y.rank bound < x.rank bound := rank_lt_of_lt hch.1 hy
    have htail : ys.length ≤ y.rank bound :=
      length_le_rank hch.2 fun z hz => hb z (List.mem_cons_of_mem _ hz)
    simp only [List.length_cons]
    omega

end Measure

/-! ### 2. Base logarithm `kap` and potential exponent `potExp` -/

/-- Base-logarithm term `kap m = Nat.log 2 (m ^ 5)`. -/
@[expose] def kap (m : ℕ) : ℕ :=
  Nat.log 2 (m ^ 5)

/-- Value of `kap` at `0`. -/
@[simp, scoped grind =]
theorem kap_zero : kap 0 = 0 := by
  simp only [kap, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.log_zero_right]

/-- Value of `kap` at `1`. -/
@[simp, scoped grind =]
theorem kap_one : kap 1 = 0 := by
  simp only [kap, one_pow, Nat.log_one_right]

/-- `kap` is monotone. -/
theorem monotone_kap : Monotone kap := fun _ _ h =>
  Nat.log_mono_right (Nat.pow_le_pow_left h 5)

/-- Upper bound `kap m ≤ 5 * Nat.log 2 m + 4`. -/
theorem kap_le (m : ℕ) : kap m ≤ 5 * Nat.log 2 m + 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  have h2 : m ^ 5 < 2 ^ (5 * Nat.log 2 m + 5) := calc
    m ^ 5 < (2 ^ (Nat.log 2 m + 1)) ^ 5 := Nat.pow_lt_pow_left h1 (by decide)
    _ = 2 ^ (5 * Nat.log 2 m + 5) := by rw [← pow_mul]; congr 1; ring
  have hlt : kap m < 5 * Nat.log 2 m + 5 := Nat.log_lt_of_lt_pow (by positivity) h2
  omega

/-- **`kap` drops by at least `2` when the base shrinks to three quarters (`4 * m' ≤ 3 * m`).** -/
theorem kap_add_two_le {m m' : ℕ} (hm : 2 ≤ m) (h : 4 * m' ≤ 3 * m) : kap m' + 2 ≤ kap m := by
  have h32 : 2 ^ 5 ≤ m ^ 5 := Nat.pow_le_pow_left hm 5
  rcases Nat.eq_zero_or_pos m' with rfl | hm'
  · have h5 : 5 ≤ kap m := Nat.le_log_of_pow_le one_lt_two h32
    rw [kap_zero]
    omega
  have h4 : 4 * m' ^ 5 ≤ m ^ 5 := by
    have hpow : (4 * m') ^ 5 ≤ (3 * m) ^ 5 := Nat.pow_le_pow_left h 5
    have e1 : (4 * m') ^ 5 = 1024 * m' ^ 5 := by ring
    have e2 : (3 * m) ^ 5 = 243 * m ^ 5 := by ring
    omega
  have hp : 2 ^ kap m' ≤ m' ^ 5 := Nat.pow_log_le_self 2 (by positivity)
  refine Nat.le_log_of_pow_le one_lt_two ?_
  calc 2 ^ (kap m' + 2) = 4 * 2 ^ kap m' := by ring
    _ ≤ 4 * m' ^ 5 := Nat.mul_le_mul_left 4 hp
    _ ≤ m ^ 5 := h4

/-- Potential exponent `potExp n m = kap m + 4 * (Nat.log 2 n + 6) ^ 2`. -/
@[expose] def potExp (n m : ℕ) : ℕ :=
  kap m + 4 * (Nat.log 2 n + 6) ^ 2

/-- Value of `potExp` at `n = 0`. -/
@[simp, scoped grind =]
theorem potExp_zero (m : ℕ) : potExp 0 m = kap m + 144 := by
  simp only [potExp, Nat.log_zero_right, zero_add]

/-- Value of `potExp` at `n = 1`. -/
@[simp, scoped grind =]
theorem potExp_one (m : ℕ) : potExp 1 m = kap m + 144 := by
  simp only [potExp, Nat.log_one_right, zero_add]

/-- Every potential exponent is at least `144`. -/
theorem le_potExp (n m : ℕ) : 144 ≤ potExp n m := by
  unfold potExp
  have h36 : 36 ≤ (Nat.log 2 n + 6) ^ 2 := by
    calc 36 = 6 ^ 2 := by decide
      _ ≤ (Nat.log 2 n + 6) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

scoped grind_pattern le_potExp => potExp n m

/-- `potExp` is monotone in both arguments. -/
theorem potExp_mono {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    potExp n m ≤ potExp n' m' := by
  unfold potExp
  have hk : kap m ≤ kap m' := monotone_kap hm
  have hl : (Nat.log 2 n + 6) ^ 2 ≤ (Nat.log 2 n' + 6) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hn) 6) 2
  omega

/-- Dropping the hint on at most half the window decreases the exponent by at least
`3 * Nat.log 2 n + 40` (sharp at `x = 3, n = 6`; valid for all `2 ≤ n`, including `x = 0`). -/
theorem exp_dropped {x n : ℕ} (hn : 2 ≤ n) (h : 2 * x ≤ n) :
    potExp x (2 * x + 1) + (3 * Nat.log 2 n + 40) ≤ 4 * (Nat.log 2 n + 6) ^ 2 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 1 ≤ n)
    simp only [mul_zero, zero_add, potExp_zero, kap_one]
    nlinarith
  · unfold potExp
    have hl := Cslib.ForMathlib.Nat.log_two_add_one_le hx h
    have h1 := kap_le (2 * x + 1)
    have h2 := Cslib.ForMathlib.Nat.log_two_mul_add_one_le x
    have hp : (Nat.log 2 x + 6) ^ 2 ≤ (Nat.log 2 n + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hq : (Nat.log 2 n + 6) ^ 2 = (Nat.log 2 n + 5) ^ 2 + 2 * Nat.log 2 n + 11 := by ring
    omega

/-- Shrinking the base to three quarters decreases `potExp` by at least `2`. -/
theorem potExp_shrink {n n' m m' : ℕ} (hm : 2 ≤ m) (hm' : 4 * m' ≤ 3 * m) (hn : n' ≤ n) :
    potExp n' m' + 2 ≤ potExp n m := by
  unfold potExp
  have hk := kap_add_two_le hm hm'
  have hl : (Nat.log 2 n' + 6) ^ 2 ≤ (Nat.log 2 n + 6) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hn) 6) 2
  omega

/-- Closed upper bound on the unhinted potential exponent. -/
theorem potExp_none_le (n : ℕ) :
    potExp n (2 * n + 1) ≤ 5 * Nat.log 2 n + 9 + 4 * (Nat.log 2 n + 6) ^ 2 := by
  unfold potExp
  have h1 := kap_le (2 * n + 1)
  have h2 := Cslib.ForMathlib.Nat.log_two_mul_add_one_le n
  omega

/-- Quadratic-in-logarithm bound on `2 * potExp n (2 * n + 1)`. -/
theorem two_mul_potExp_none_le (n : ℕ) :
    2 * potExp n (2 * n + 1) ≤ 306 * (Nat.log 2 n + 1) ^ 2 := by
  have h := potExp_none_le n
  nlinarith

/-! ### 3. The potential `pot` and `Measure.pot` -/

/-- Babai's potential for a window of `n` points and effective base of `m` points, with step-work
and branching parameter `Q` and exponent multiplier `b`. -/
@[expose] def pot (Q b n m : ℕ) : ℕ :=
  n ^ 2 * (m + 1) * Q ^ (b * potExp n m)

/-- Potential of a `Measure`: evaluates `pot` at `(x.win, x.effBase)`. -/
@[expose] def Measure.pot (Q b : ℕ) (x : Measure) : ℕ :=
  Recursion.pot Q b x.win x.effBase

/-- A zero-window instance has zero potential. -/
@[simp, scoped grind =]
theorem pot_zero_win (Q b m : ℕ) : pot Q b 0 m = 0 := by
  simp only [pot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]

/-- Potential of an unhinted measure. -/
@[simp, scoped grind =]
theorem Measure.pot_mk_none (Q b n : ℕ) :
    (Measure.mk n none).pot Q b = Recursion.pot Q b n (2 * n + 1) := rfl

/-- Potential of a hinted measure. -/
@[simp, scoped grind =]
theorem Measure.pot_mk_some (Q b n m : ℕ) :
    (Measure.mk n (some m)).pot Q b = Recursion.pot Q b n m := rfl

/-- `pot` is monotone in window size `n` and base size `m` for all `Q` and `b`. -/
theorem pot_mono {Q b n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    pot Q b n m ≤ pot Q b n' m' := by
  unfold pot
  have hpre : n ^ 2 * (m + 1) ≤ n' ^ 2 * (m' + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) (by omega)
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simpa only [zero_mul, pow_zero, mul_one] using hpre
    · have hpos : 0 < b * potExp n m := Nat.mul_pos hb (by grind)
      rw [zero_pow hpos.ne', mul_zero]
      exact Nat.zero_le _
  · exact Nat.mul_le_mul hpre
      (Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left b (potExp_mono hn hm)))

/-- `pot` is monotone in the parameter `Q`. -/
theorem pot_mono_Q {Q Q' b n m : ℕ} (hQ : Q ≤ Q') : pot Q b n m ≤ pot Q' b n m :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ _)

/-- The unhinted potential is monotone in the window size. -/
theorem Measure.pot_none_mono {Q b x y : ℕ} (h : x ≤ y) :
    (Measure.mk x none).pot Q b ≤ (Measure.mk y none).pot Q b :=
  pot_mono (m := 2 * x + 1) (m' := 2 * y + 1) h (by omega)

/-- Power lower bound on `pot`: for `1 ≤ n` and `e ≤ 144 * b` (with `1 ≤ e` or `1 ≤ Q`),
`Q ^ e ≤ pot Q b n m`. -/
theorem pow_le_pot {Q b n m e : ℕ} (hn : 1 ≤ n) (he : e ≤ 144 * b) (h : 1 ≤ e ∨ 1 ≤ Q) :
    Q ^ e ≤ pot Q b n m := by
  unfold pot
  have he' : e ≤ b * potExp n m := by
    have h144 : 144 ≤ potExp n m := le_potExp n m
    calc e ≤ 144 * b := he
      _ = b * 144 := mul_comm 144 b
      _ ≤ b * potExp n m := Nat.mul_le_mul_left b h144
  have hpre : 1 ≤ n ^ 2 * (m + 1) := Nat.mul_pos (Nat.pow_pos hn) (Nat.succ_pos m)
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · rcases h with he1 | hQ1
    · rw [zero_pow (by omega)]
      exact Nat.zero_le _
    · omega
  · calc Q ^ e ≤ Q ^ (b * potExp n m) := Nat.pow_le_pow_right hQ he'
      _ ≤ n ^ 2 * (m + 1) * Q ^ (b * potExp n m) := Nat.le_mul_of_pos_left _ hpre

/-- When `1 ≤ b` and `1 ≤ n`, `Q ≤ pot Q b n m`. -/
theorem le_pot {Q b n m : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) : Q ≤ pot Q b n m := by
  simpa only [pow_one] using pow_le_pot (Q := Q) (b := b) (m := m) (e := 1) hn (by omega)
    (Or.inl le_rfl)

/-! ### 4. Single-child shrinkage, window drop, and closed upper bound -/

/-- Window-drop inequality in cancelled form `Q ^ 4 * pot ≤ x * Q ^ (b * potExp)` (valid for all
`1 ≤ b` and `2 ≤ Q`). -/
theorem pot_dropped_four_mul_le {Q b n m x : ℕ} (hb : 1 ≤ b) (hxn : 2 * x ≤ n)
    (hQ : 2 ≤ Q) :
    Q ^ 4 * pot Q b x (2 * x + 1) ≤ x * Q ^ (b * potExp n m) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  set L := Nat.log 2 n
  have hlog : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have h2L : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
  have h2L2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [pow_succ']
  have h2ge : 2 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_pos L)
  have hx2 : x * (2 * x + 2) ≤ Q ^ (2 * L + 2) := calc
    x * (2 * x + 2) ≤ 2 ^ L * 2 ^ (L + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; congr 1; omega
    _ ≤ Q ^ (2 * L + 2) := Nat.pow_le_pow_left hQ _
  have hdiff : potExp x (2 * x + 1) + (3 * L + 40) ≤ potExp n m :=
    (exp_dropped (by omega) hxn).trans (Nat.le_add_left _ _)
  have hexp : 2 * L + 2 + (4 + b * potExp x (2 * x + 1)) ≤ b * potExp n m := by
    have hb1 : 3 * L + 40 ≤ b * (3 * L + 40) := Nat.le_mul_of_pos_left _ hb
    have hmul : b * potExp x (2 * x + 1) + b * (3 * L + 40) ≤ b * potExp n m := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left b hdiff
    omega
  have hpow : Q ^ (2 * L + 2) * (Q ^ 4 * Q ^ (b * potExp x (2 * x + 1))) ≤
      Q ^ (b * potExp n m) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) hexp
  calc Q ^ 4 * pot Q b x (2 * x + 1)
      = x * (x * (2 * x + 2) * (Q ^ 4 * Q ^ (b * potExp x (2 * x + 1)))) := by
          unfold pot; ring
    _ ≤ x * (Q ^ (2 * L + 2) * (Q ^ 4 * Q ^ (b * potExp x (2 * x + 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx2)
    _ ≤ x * Q ^ (b * potExp n m) := Nat.mul_le_mul_left _ hpow

/-- Base-shrinkage inequality: a child keeping a hint with `4 * m' ≤ 3 * m` loses `Q ^ 4`. -/
theorem pot_kept_step {Q b n m x m' : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (hm' : 4 * m' ≤ 3 * m)
    (hx : x ≤ n) :
    Q ^ 4 * pot Q b x m' ≤ x * (n * (m + 1) * Q ^ (b * potExp n m)) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  unfold pot
  have hpow : Q ^ 4 * Q ^ (b * potExp x m') ≤ Q ^ (b * potExp n m) := by
    rw [← pow_add]
    refine Nat.pow_le_pow_right hQ ?_
    have h1 : potExp x m' + 2 ≤ potExp n m := potExp_shrink hm hm' hx
    have h2 := Nat.mul_le_mul_left b h1
    rw [Nat.mul_add] at h2
    omega
  have hx2 : x ^ 2 * (m' + 1) ≤ x * (n * (m + 1)) := calc
    x ^ 2 * (m' + 1) = x * (x * (m' + 1)) := by ring
    _ ≤ x * (n * (m + 1)) := Nat.mul_le_mul_left x (Nat.mul_le_mul hx (by omega))
  calc Q ^ 4 * (x ^ 2 * (m' + 1) * Q ^ (b * potExp x m'))
      = x ^ 2 * (m' + 1) * (Q ^ 4 * Q ^ (b * potExp x m')) := by ring
    _ ≤ x * (n * (m + 1)) * Q ^ (b * potExp n m) := Nat.mul_le_mul hx2 hpow
    _ = x * (n * (m + 1) * Q ^ (b * potExp n m)) := by ring

/-- Strict potential decrease under strict base shrinkage `m' < m` and `x ≤ n` (valid for all
`1 ≤ Q`, `1 ≤ n`, and any `b`). -/
theorem pot_lt_of_shrink {Q b n m x m' : ℕ} (hQ : 1 ≤ Q) (hn : 1 ≤ n)
    (hm' : m' < m) (hx : x ≤ n) :
    pot Q b x m' < pot Q b n m := by
  unfold pot
  have hpow : Q ^ (b * potExp x m') ≤ Q ^ (b * potExp n m) :=
    Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left b (potExp_mono hx hm'.le))
  have hpre : x ^ 2 * (m' + 1) < n ^ 2 * (m + 1) :=
    calc x ^ 2 * (m' + 1) ≤ n ^ 2 * (m' + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx 2)
      _ < n ^ 2 * (m + 1) := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hm') (Nat.pow_pos hn)
  calc x ^ 2 * (m' + 1) * Q ^ (b * potExp x m')
      ≤ x ^ 2 * (m' + 1) * Q ^ (b * potExp n m) := Nat.mul_le_mul_left _ hpow
    _ < n ^ 2 * (m + 1) * Q ^ (b * potExp n m) := Nat.mul_lt_mul_of_pos_right hpre (Nat.pow_pos hQ)

/-- Strict potential decrease when dropping the hint on at most half the window (valid for all
`1 ≤ b` and `2 ≤ Q`). -/
theorem pot_lt_of_drop {Q b n m x : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hxn : 2 * x ≤ n)
    (hQ : 2 ≤ Q) :
    pot Q b x (2 * x + 1) < pot Q b n m := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [pot_zero_win]
    exact lt_of_lt_of_le (by omega) (le_pot hb hn)
  have hpos : 0 < pot Q b x (2 * x + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hx) (Nat.succ_pos _)) (Nat.pow_pos (by omega))
  have h1 : pot Q b x (2 * x + 1) < Q ^ 4 * pot Q b x (2 * x + 1) :=
    lt_mul_of_one_lt_left hpos (Nat.one_lt_pow (by decide) (by omega))
  have h2 : x * Q ^ (b * potExp n m) ≤ pot Q b n m :=
    Nat.mul_le_mul_right _
      (((by omega : x ≤ n).trans (Nat.le_self_pow (by decide) n)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)))
  exact lt_of_lt_of_le h1 ((pot_dropped_four_mul_le (m := m) hb hxn hQ).trans h2)

/-- Closed-form upper bound on the potential of an unhinted instance on `n` points. -/
theorem pot_none_le_closed (Q b n : ℕ) :
    (Measure.mk n none).pot Q b ≤
      (2 * n + 2) * n ^ 2 * Q ^ (b * (5 * Nat.log 2 n + 9 + 4 * (Nat.log 2 n + 6) ^ 2)) := by
  simp only [Measure.pot_mk_none, pot]
  have hexp := potExp_none_le n
  have hpow : Q ^ (b * potExp n (2 * n + 1)) ≤
      Q ^ (b * (5 * Nat.log 2 n + 9 + 4 * (Nat.log 2 n + 6) ^ 2)) := by
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · have hpos : 0 < b * potExp n (2 * n + 1) := Nat.mul_pos hb (by grind)
        rw [zero_pow hpos.ne']
        exact Nat.zero_le _
    · exact Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left b hexp)
  calc n ^ 2 * (2 * n + 1 + 1) * Q ^ (b * potExp n (2 * n + 1))
      ≤ n ^ 2 * (2 * n + 1 + 1) *
          Q ^ (b * (5 * Nat.log 2 n + 9 + 4 * (Nat.log 2 n + 6) ^ 2)) :=
        Nat.mul_le_mul_left _ hpow
    _ = (2 * n + 2) * n ^ 2 *
          Q ^ (b * (5 * Nat.log 2 n + 9 + 4 * (Nat.log 2 n + 6) ^ 2)) := by ring

/-! ### 5. Child predicates and multi-child potential inequalities -/

/-- Child predicate for a branching macro-step on window `n` and base `m`: either the hint is
kept with `3 / 4` base shrinkage (`4 * m' ≤ 3 * m`), or dropped on at most half the window. -/
@[expose] def StepChild (n m : ℕ) (x : Measure) : Prop :=
  x.win ≤ n ∧ ((∃ m', x.base = some m' ∧ 4 * m' ≤ 3 * m) ∨ (x.base = none ∧ 2 * x.win ≤ n))

/-- Child predicate for a non-branching macro-step on window `n` and base `m`: either the hint is
kept with `m' ≤ m` and strictly smaller base or window, or dropped on at most half the window. -/
@[expose] def FreeChild (n m : ℕ) (x : Measure) : Prop :=
  x.win ≤ n ∧
    ((∃ m', x.base = some m' ∧ m' ≤ m ∧ (m' < m ∨ x.win < n)) ∨ (x.base = none ∧ 2 * x.win ≤ n))

/-- Child predicate for the unhinted chain rule: unhinted child on a strictly smaller window. -/
@[expose] def ChainChild (n : ℕ) (x : Measure) : Prop :=
  x.base = none ∧ x.win < n

/-- Every `StepChild` strictly decreases `Measure.Lt` when `1 ≤ n` and `1 ≤ m`. -/
theorem StepChild.measure_lt {n m : ℕ} {x : Measure} (h : StepChild n m x) (hn : 1 ≤ n)
    (hm : 1 ≤ m) :
    x.Lt (Measure.mk n (some m)) := by
  obtain ⟨hx, ⟨m', he, hm'⟩ | ⟨he, h2⟩⟩ := h
  · rcases Nat.lt_or_eq_of_le hx with hlt | heq
    · exact Measure.lt_of_win_lt hlt
    · exact Measure.lt_of_effBase_lt heq (by simp [Measure.effBase, he]; omega)
  · exact Measure.lt_of_win_lt (by dsimp only; omega)

/-- Every `FreeChild` strictly decreases `Measure.Lt` when `1 ≤ n`. -/
theorem FreeChild.measure_lt {n m : ℕ} {x : Measure} (h : FreeChild n m x) (hn : 1 ≤ n) :
    x.Lt (Measure.mk n (some m)) := by
  obtain ⟨hx, ⟨m', he, hm', hlt⟩ | ⟨he, h2⟩⟩ := h
  · rcases Nat.lt_or_eq_of_le hx with hw | heq
    · exact Measure.lt_of_win_lt hw
    · exact Measure.lt_of_effBase_lt heq (by simp [Measure.effBase, he]; omega)
  · exact Measure.lt_of_win_lt (by dsimp only; omega)

/-- Every `ChainChild` strictly decreases `Measure.Lt`. -/
theorem ChainChild.measure_lt {n : ℕ} {b : Option ℕ} {x : Measure} (h : ChainChild n x) :
    x.Lt (Measure.mk n b) :=
  Measure.lt_of_win_lt h.2

/-- Effective base bound for a `StepChild`. -/
theorem StepChild.effBase_le {n m : ℕ} {x : Measure} (h : StepChild n m x) :
    x.effBase ≤ max m (n + 1) := by
  obtain ⟨-, ⟨m', he, hm'⟩ | ⟨he, h2⟩⟩ := h <;>
    simp only [Measure.effBase, he, Option.getD_some, Option.getD_none] <;> omega

/-- Effective base bound for a `FreeChild`. -/
theorem FreeChild.effBase_le {n m : ℕ} {x : Measure} (h : FreeChild n m x) :
    x.effBase ≤ max m (n + 1) := by
  obtain ⟨-, ⟨m', he, hm', -⟩ | ⟨he, h2⟩⟩ := h <;>
    simp only [Measure.effBase, he, Option.getD_some, Option.getD_none] <;> omega

/-- Effective base bound for a `ChainChild`. -/
theorem ChainChild.effBase_le {n : ℕ} {x : Measure} (h : ChainChild n x) :
    x.effBase ≤ 2 * n + 1 := by
  obtain ⟨he, hlt⟩ := h
  simp only [Measure.effBase, he, Option.getD_none]
  omega

/-- Budgeted child list of a macro-step on window `n` with branching factor `c` and child
predicate `pred`: total child window size is at most `c * n`, and every child is nonempty and
satisfies `pred`. -/
structure ChildBudget (n c : ℕ) (pred : Measure → Prop) (ch : List Measure) : Prop where
  /-- Total window size across all children is at most `c * n`. -/
  sum_win_le : (ch.map Measure.win).sum ≤ c * n
  /-- Every child satisfies the step's progress predicate. -/
  all_pred : ∀ x ∈ ch, pred x
  /-- Every child has a nonempty window. -/
  all_win_pos : ∀ x ∈ ch, 1 ≤ x.win

namespace ChildBudget

/-- A budgeted child list has at most `c * n` children. -/
theorem length_le {n c : ℕ} {pred : Measure → Prop} {ch : List Measure}
    (h : ChildBudget n c pred ch) :
    ch.length ≤ c * n := by
  have key : ∀ l : List Measure, (∀ x ∈ l, 1 ≤ x.win) → l.length ≤ (l.map Measure.win).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hl x List.mem_cons_self
      have h2 := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      omega
  exact (key ch h.all_win_pos).trans h.sum_win_le

/-- Weakening the branching factor `c` preserves `ChildBudget`. -/
theorem mono_factor {n c c' : ℕ} {pred : Measure → Prop} {ch : List Measure}
    (h : ChildBudget n c pred ch) (hc : c ≤ c') :
    ChildBudget n c' pred ch :=
  ⟨h.sum_win_le.trans (Nat.mul_le_mul_right n hc), h.all_pred, h.all_win_pos⟩

/-- A budgeted child list on an empty window is empty. -/
theorem eq_nil_of_zero {c : ℕ} {pred : Measure → Prop} {ch : List Measure}
    (h : ChildBudget 0 c pred ch) :
    ch = [] := by
  have hl := h.length_le
  rw [Nat.mul_zero, Nat.le_zero, List.length_eq_zero_iff] at hl
  exact hl

end ChildBudget

/-- **Branching-step potential contraction:** under `StepChild` with branching factor `c ≤ Q ^ 2`,
the children's potentials sum to at most `pot Q b n m / Q ^ 2` (for all `2 ≤ b` and `2 ≤ Q`). -/
theorem pot_step_mul {Q b n m c : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (hQ : 2 ≤ Q)
    (hc : c ≤ Q ^ 2) {ch : List Measure} (hsum : (ch.map Measure.win).sum ≤ c * n)
    (hch : ∀ x ∈ ch, StepChild n m x) :
    Q ^ 2 * (ch.map (Measure.pot Q b)).sum ≤ pot Q b n m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (ch.map (Measure.pot Q b)).sum = 0 :=
      List.sum_eq_zero fun v hv => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        have hx0 : x.win = 0 := Nat.le_zero.1 (hch x hx).1
        simp only [Measure.pot, hx0, pot_zero_win]
    simp [hzero]
  have hQ2pos : 0 < Q ^ 2 := Nat.pow_pos (by omega)
  have hchild : ∀ x ∈ ch, Q ^ 4 * x.pot Q b ≤ x.win * (n * (m + 1) * Q ^ (b * potExp n m)) := by
    intro x hx
    obtain ⟨hxn, ⟨m', hm'e, hm'⟩ | ⟨he, h2⟩⟩ := hch x hx
    · simpa only [Measure.pot, Measure.effBase, hm'e, Option.getD_some] using
        pot_kept_step (Q := Q) hb hm hm' hxn
    · have h4 : Q ^ 4 * x.pot Q b ≤ x.win * Q ^ (b * potExp n m) := by
        simpa only [Measure.pot, Measure.effBase, he, Option.getD_none] using
          pot_dropped_four_mul_le (b := b) (m := m) (by omega) h2 hQ
      exact h4.trans (Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos hn (Nat.succ_pos m))))
  have hsum' : Q ^ 4 * (ch.map (Measure.pot Q b)).sum ≤
      (ch.map Measure.win).sum * (n * (m + 1) * Q ^ (b * potExp n m)) := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
    exact List.sum_le_sum hchild
  refine Nat.le_of_mul_le_mul_left ?_ hQ2pos
  calc Q ^ 2 * (Q ^ 2 * (ch.map (Measure.pot Q b)).sum)
      = Q ^ 4 * (ch.map (Measure.pot Q b)).sum := by ring
    _ ≤ (ch.map Measure.win).sum * (n * (m + 1) * Q ^ (b * potExp n m)) := hsum'
    _ ≤ c * n * (n * (m + 1) * Q ^ (b * potExp n m)) := Nat.mul_le_mul_right _ hsum
    _ ≤ Q ^ 2 * n * (n * (m + 1) * Q ^ (b * potExp n m)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = Q ^ 2 * pot Q b n m := by unfold pot; ring

private theorem pot_step_sum_le {Q b n m c : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hQ : 2 ≤ Q) (hc : c ≤ Q ^ 2) {ch : List Measure} (hsum : (ch.map Measure.win).sum ≤ c * n)
    (hch : ∀ x ∈ ch, StepChild n m x) :
    (ch.map (Measure.pot Q b)).sum ≤ n ^ 2 * m * Q ^ (b * potExp n m) := by
  have hQ1 : 1 ≤ Q := by omega
  have hQ2pos : 0 < Q ^ 2 := Nat.pow_pos hQ1
  have hchild : ∀ x ∈ ch, Q ^ 2 * x.pot Q b ≤ x.win * (n * m * Q ^ (b * potExp n m)) := by
    intro x hx
    obtain ⟨hxn, ⟨m', hm'e, hm'⟩ | ⟨he, h2⟩⟩ := hch x hx
    · simp only [Measure.pot, Measure.effBase, hm'e, Option.getD_some, pot]
      have hpow : Q ^ 2 * Q ^ (b * potExp x.win m') ≤ Q ^ (b * potExp n m) := by
        rw [← pow_add]
        refine Nat.pow_le_pow_right hQ1 ?_
        have h1 : potExp x.win m' + 2 ≤ potExp n m := potExp_shrink hm hm' hxn
        have h2 := Nat.mul_le_mul_left b h1
        rw [Nat.mul_add] at h2
        omega
      have hx2 : x.win ^ 2 * (m' + 1) ≤ x.win * (n * m) := calc
        x.win ^ 2 * (m' + 1) = x.win * (x.win * (m' + 1)) := by ring
        _ ≤ x.win * (n * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hxn (by omega))
      calc Q ^ 2 * (x.win ^ 2 * (m' + 1) * Q ^ (b * potExp x.win m'))
          = x.win ^ 2 * (m' + 1) * (Q ^ 2 * Q ^ (b * potExp x.win m')) := by ring
        _ ≤ x.win * (n * m) * Q ^ (b * potExp n m) := Nat.mul_le_mul hx2 hpow
        _ = x.win * (n * m * Q ^ (b * potExp n m)) := by ring
    · have h4 : Q ^ 4 * x.pot Q b ≤ x.win * Q ^ (b * potExp n m) := by
        simpa only [Measure.pot, Measure.effBase, he, Option.getD_none] using
          pot_dropped_four_mul_le (b := b) (m := m) hb h2 hQ
      have h24 : Q ^ 2 * x.pot Q b ≤ Q ^ 4 * x.pot Q b :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hQ1 (by decide))
      exact (h24.trans h4).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos hn (by omega))))
  have hsum' : Q ^ 2 * (ch.map (Measure.pot Q b)).sum ≤
      (ch.map Measure.win).sum * (n * m * Q ^ (b * potExp n m)) := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
    exact List.sum_le_sum hchild
  refine Nat.le_of_mul_le_mul_left ?_ hQ2pos
  calc Q ^ 2 * (ch.map (Measure.pot Q b)).sum
      ≤ (ch.map Measure.win).sum * (n * m * Q ^ (b * potExp n m)) := hsum'
    _ ≤ c * n * (n * m * Q ^ (b * potExp n m)) := Nat.mul_le_mul_right _ hsum
    _ ≤ Q ^ 2 * n * (n * m * Q ^ (b * potExp n m)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = Q ^ 2 * (n ^ 2 * m * Q ^ (b * potExp n m)) := by ring

/-- **Branching macro-step potential inequality** (without child offsets, for all `1 ≤ b` and
`2 ≤ Q`). -/
theorem pot_step {Q b n m c : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hm : 2 ≤ m) (hQ : 2 ≤ Q)
    (hc : c ≤ Q ^ 2) {ch : List Measure} (hsum : (ch.map Measure.win).sum ≤ c * n)
    (hch : ∀ x ∈ ch, StepChild n m x) :
    (ch.map (Measure.pot Q b)).sum + Q ≤ pot Q b n m := by
  have hS := pot_step_sum_le hb hn hm hQ hc hsum hch
  have hKQ : Q ≤ n ^ 2 * Q ^ (b * potExp n m) := calc
    Q = Q ^ 1 := (pow_one Q).symm
    _ ≤ Q ^ (b * potExp n m) :=
        Nat.pow_le_pow_right (by omega) (by have := le_potExp n m; nlinarith)
    _ ≤ n ^ 2 * Q ^ (b * potExp n m) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hn)
  have hpot : pot Q b n m = n ^ 2 * m * Q ^ (b * potExp n m) + n ^ 2 * Q ^ (b * potExp n m) := by
    unfold pot; ring
  omega

/-- **Branching macro-step potential inequality with per-child offsets:** up to `Q ^ 3 * n`
children, each carrying offset `R ≤ 2 * Q`, plus step work `W ≤ Q` (for all `1 ≤ b` and
`2 ≤ Q`). -/
theorem pot_step_off {Q b n m c R W : ℕ} (hb : 1 ≤ b) (hm : 2 ≤ m) (hQ : 2 ≤ Q)
    (hc : c ≤ Q ^ 2) {ch : List Measure} (hsum : (ch.map Measure.win).sum ≤ c * n)
    (hch : ∀ x ∈ ch, StepChild n m x) (hlen : ch.length ≤ Q ^ 3 * n) (hR : R ≤ 2 * Q)
    (hW : W ≤ Q) :
    (ch.map fun x => x.pot Q b + R).sum + W ≤ pot Q b n m + Q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.mul_zero, Nat.le_zero, List.length_eq_zero_iff] at hlen
    rw [hlen]
    simp only [List.map_nil, List.sum_nil, pot_zero_win, zero_add]
    exact hW
  have hS := pot_step_sum_le hb hn hm hQ hc hsum hch
  have hL : ch.length * R ≤ n ^ 2 * Q ^ (b * potExp n m) := calc
    ch.length * R ≤ Q ^ 3 * n * (2 * Q) := Nat.mul_le_mul hlen hR
    _ = n * (2 * Q ^ 4) := by ring
    _ ≤ n ^ 2 * Q ^ 5 := Nat.mul_le_mul (Nat.le_self_pow (by decide) n)
          (by rw [pow_succ' Q 4]; exact Nat.mul_le_mul_right _ hQ)
    _ ≤ n ^ 2 * Q ^ (b * potExp n m) := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) (by have := le_potExp n m; nlinarith))
  have hpot : pot Q b n m = n ^ 2 * m * Q ^ (b * potExp n m) + n ^ 2 * Q ^ (b * potExp n m) := by
    unfold pot; ring
  rw [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  omega

/-- Each `FreeChild` leaves at least `x.win * Q ^ (b * potExp n m)` of slack in its share of the
parent's potential (valid for all `1 ≤ b` and `2 ≤ Q`). -/
theorem pot_free_child {Q b n m : ℕ} (hb : 1 ≤ b) (hQ : 2 ≤ Q) {x : Measure}
    (hx : FreeChild n m x) :
    x.pot Q b + x.win * Q ^ (b * potExp n m) ≤
      x.win * (n * (m + 1) * Q ^ (b * potExp n m)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 : x.win = 0 := Nat.le_zero.1 hx.1
    simp [Measure.pot, hx0]
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨hxn, ⟨m', hm'e, hm'm, hlt⟩ | ⟨he, h2⟩⟩ := hx
  · simp only [Measure.pot, Measure.effBase, hm'e, Option.getD_some, pot]
    have hpow : Q ^ (b * potExp x.win m') ≤ Q ^ (b * potExp n m) :=
      Nat.pow_le_pow_right hQ1 (Nat.mul_le_mul_left b (potExp_mono hxn hm'm))
    generalize Q ^ (b * potExp n m) = K at hpow ⊢
    generalize Q ^ (b * potExp x.win m') = K' at hpow ⊢
    rcases hlt with hlt | hlt
    · have hx2 : x.win ^ 2 * (m' + 1) ≤ x.win * (n * m) := calc
        x.win ^ 2 * (m' + 1) = x.win * (x.win * (m' + 1)) := by ring
        _ ≤ x.win * (n * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hxn (by omega))
      calc x.win ^ 2 * (m' + 1) * K' + x.win * K
          ≤ x.win * (n * m) * K + x.win * K := Nat.add_le_add_right (Nat.mul_le_mul hx2 hpow) _
        _ = x.win * (n * m + 1) * K := by ring
        _ ≤ x.win * (n * (m + 1)) * K :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by rw [Nat.mul_add, mul_one]; omega))
        _ = x.win * (n * (m + 1) * K) := by ring
    · have hx2 : x.win ^ 2 * (m' + 1) ≤ x.win * (x.win * (m + 1)) := calc
        x.win ^ 2 * (m' + 1) = x.win * (x.win * (m' + 1)) := by ring
        _ ≤ x.win * (x.win * (m + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      have hxm : x.win * (m + 1) + 1 ≤ n * (m + 1) := calc
        x.win * (m + 1) + 1 ≤ (x.win + 1) * (m + 1) := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ n * (m + 1) := Nat.mul_le_mul_right _ (by omega)
      calc x.win ^ 2 * (m' + 1) * K' + x.win * K
          ≤ x.win * (x.win * (m + 1)) * K + x.win * K :=
            Nat.add_le_add_right (Nat.mul_le_mul hx2 hpow) _
        _ = x.win * (x.win * (m + 1) + 1) * K := by ring
        _ ≤ x.win * (n * (m + 1)) * K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hxm)
        _ = x.win * (n * (m + 1) * K) := by ring
  · rcases Nat.eq_zero_or_pos x.win with h0 | hx0
    · simp [Measure.pot, h0]
    have h4 : Q ^ 4 * x.pot Q b ≤ x.win * Q ^ (b * potExp n m) := by
      simpa only [Measure.pot, Measure.effBase, he, Option.getD_none] using
        pot_dropped_four_mul_le (b := b) (m := m) hb h2 hQ
    have h3 : x.pot Q b ≤ x.win * Q ^ (b * potExp n m) :=
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos hQ1)).trans h4
    have hn2 : 2 ≤ n * (m + 1) := le_trans (by omega : 2 ≤ n) (Nat.le_mul_of_pos_right _ (by omega))
    calc x.pot Q b + x.win * Q ^ (b * potExp n m)
        ≤ x.win * Q ^ (b * potExp n m) + x.win * Q ^ (b * potExp n m) :=
          Nat.add_le_add_right h3 _
      _ = x.win * (2 * Q ^ (b * potExp n m)) := by ring
      _ ≤ x.win * (n * (m + 1) * Q ^ (b * potExp n m)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn2)

/-- **Non-branching potential contraction with slack:** under `FreeChild n m` with total child
window at most `n`, the children's potentials leave at least `n * Q ^ (b * potExp n m)` slack
(valid for all `1 ≤ b` and `2 ≤ Q`). -/
theorem pot_free_sum_le {Q b n m : ℕ} (hb : 1 ≤ b) (hQ : 2 ≤ Q)
    {ch : List Measure} (hsum : (ch.map Measure.win).sum ≤ n)
    (hch : ∀ x ∈ ch, FreeChild n m x) :
    (ch.map (Measure.pot Q b)).sum + n * Q ^ (b * potExp n m) ≤ pot Q b n m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (ch.map (Measure.pot Q b)).sum = 0 :=
      List.sum_eq_zero fun v hv => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        have hx0 : x.win = 0 := Nat.le_zero.1 (hch x hx).1
        simp only [Measure.pot, hx0, pot_zero_win]
    simp [hzero]
  have hfc := List.sum_le_sum fun x hx => pot_free_child hb hQ (hch x hx)
  rw [List.sum_map_add, List.sum_map_mul_right, List.sum_map_mul_right] at hfc
  set K := Q ^ (b * potExp n m)
  set s := (ch.map Measure.win).sum
  have hd : (n - s) * K ≤ (n - s) * (n * (m + 1) * K) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left K (Nat.mul_pos hn (Nat.succ_pos m)))
  have he1 : n * K = s * K + (n - s) * K := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hsum]
  have he2 : pot Q b n m = s * (n * (m + 1) * K) + (n - s) * (n * (m + 1) * K) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hsum]
    unfold pot
    ring
  omega

/-- **Non-branching macro-step potential inequality** (without child offsets, for all `1 ≤ b` and
`2 ≤ Q`). -/
theorem pot_free {Q b n m : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hQ : 2 ≤ Q)
    {ch : List Measure} (hsum : (ch.map Measure.win).sum ≤ n)
    (hch : ∀ x ∈ ch, FreeChild n m x) :
    (ch.map (Measure.pot Q b)).sum + Q ≤ pot Q b n m := by
  have hsum' := pot_free_sum_le hb hQ hsum hch
  have hKQ : Q ≤ n * Q ^ (b * potExp n m) := calc
    Q = Q ^ 1 := (pow_one Q).symm
    _ ≤ Q ^ (b * potExp n m) :=
        Nat.pow_le_pow_right (by omega) (by have := le_potExp n m; nlinarith)
    _ ≤ n * Q ^ (b * potExp n m) := Nat.le_mul_of_pos_left _ hn
  omega

/-- **Non-branching macro-step potential inequality with per-child offsets:** at most `n` children,
child offset `R ≤ 2 * Q`, and step work `W ≤ Q` (for all `1 ≤ b` and `2 ≤ Q`). -/
theorem pot_free_off {Q b n m R W : ℕ} (hb : 1 ≤ b) (hQ : 2 ≤ Q)
    {ch : List Measure} (hsum : (ch.map Measure.win).sum ≤ n) (hch : ∀ x ∈ ch, FreeChild n m x)
    (hlen : ch.length ≤ n) (hR : R ≤ 2 * Q) (hW : W ≤ Q) :
    (ch.map fun x => x.pot Q b + R).sum + W ≤ pot Q b n m + Q := by
  have hsum' := pot_free_sum_le hb hQ hsum hch
  have hKQ : R ≤ Q ^ (b * potExp n m) := calc
    R ≤ 2 * Q := hR
    _ ≤ Q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Q hQ
    _ ≤ Q ^ (b * potExp n m) :=
        Nat.pow_le_pow_right (by omega) (by have := le_potExp n m; nlinarith)
  have hLR : ch.length * R ≤ n * Q ^ (b * potExp n m) := Nat.mul_le_mul hlen hKQ
  rw [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  omega

/-- **Unhinted chain-rule potential contraction with slack:** under `ChainChild n` with total child
window at most `n`, the children's potentials leave at least
`2 * n * Q ^ (b * potExp n (2 * n + 1))` slack (valid for all `Q`, `b`, and `n`). -/
theorem pot_chain_sum_le {Q b n : ℕ}
    {ch : List Measure} (hsum : (ch.map Measure.win).sum ≤ n)
    (hch : ∀ x ∈ ch, ChainChild n x) :
    (ch.map (Measure.pot Q b)).sum + 2 * n * Q ^ (b * potExp n (2 * n + 1)) ≤
      (Measure.mk n none).pot Q b := by
  by_cases hQb : Q = 0 ∧ 0 < b
  · rcases hQb with ⟨rfl, hb⟩
    have hzero : (ch.map (Measure.pot 0 b)).sum = 0 :=
      List.sum_eq_zero fun v hv => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
        have hexp : 0 < b * potExp x.win x.effBase := Nat.mul_pos hb (by grind)
        simp only [Measure.pot, pot, zero_pow hexp.ne', mul_zero]
    have hexp : 0 < b * potExp n (2 * n + 1) := Nat.mul_pos hb (by grind)
    simp [hzero, zero_pow hexp.ne']
  set K := Q ^ (b * potExp n (2 * n + 1))
  have hchild : ∀ x ∈ ch, x.pot Q b ≤ x.win * (2 * (n - 1) * n * K) := fun x hx => by
    obtain ⟨he, hlt⟩ := hch x hx
    simp only [Measure.pot, Measure.effBase, he, Option.getD_none, pot]
    have hpow : Q ^ (b * potExp x.win (2 * x.win + 1)) ≤ K := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [K]
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left b (potExp_mono hlt.le (by omega)))
    have hx2 : x.win ^ 2 * (2 * x.win + 1 + 1) ≤ x.win * (2 * (n - 1) * n) := calc
      x.win ^ 2 * (2 * x.win + 1 + 1) = x.win * (2 * x.win * (x.win + 1)) := by ring
      _ ≤ x.win * (2 * (n - 1) * n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega))
    exact (Nat.mul_le_mul hx2 hpow).trans_eq (by ring)
  have hs := (List.sum_le_sum hchild).trans_eq (List.sum_map_mul_right _ _ _)
  have hsm := hs.trans (Nat.mul_le_mul_right _ hsum)
  have hfin : n * (2 * (n - 1) * n * K) + 2 * n * K ≤ (Measure.mk n none).pot Q b := by
    simp only [Measure.pot_mk_none, pot]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have he : (d + 1) * (2 * d * (d + 1) * K) + 2 * (d + 1) * K =
        ((d + 1) * (2 * d * (d + 1) + 2)) * K := by ring
    rw [he]
    exact Nat.mul_le_mul_right K (by nlinarith)
  omega

/-- **Unhinted chain-rule potential inequality with per-child offsets:** unhinted parent and at most
`n` unhinted children on strictly smaller windows summing to at most `n` (valid for all `Q` and
`1 ≤ b`). -/
theorem pot_chain_off {Q b n R W : ℕ} (hb : 1 ≤ b) {ch : List Measure}
    (hsum : (ch.map Measure.win).sum ≤ n) (hch : ∀ x ∈ ch, ChainChild n x)
    (hlen : ch.length ≤ n) (hR : R ≤ 2 * Q) (hW : W ≤ Q) :
    (ch.map fun x => x.pot Q b + R).sum + W ≤ (Measure.mk n none).pot Q b + Q := by
  have hsum' := pot_chain_sum_le (Q := Q) (b := b) hsum hch
  have hLR : ch.length * R ≤ 2 * n * Q ^ (b * potExp n (2 * n + 1)) := by
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · have : R = 0 := by omega
      simp [this]
    have hKQ : R ≤ 2 * Q ^ (b * potExp n (2 * n + 1)) := calc
      R ≤ 2 * Q := hR
      _ = 2 * Q ^ 1 := by rw [pow_one]
      _ ≤ 2 * Q ^ (b * potExp n (2 * n + 1)) :=
          Nat.mul_le_mul_left 2
            (Nat.pow_le_pow_right hQ (by have := le_potExp n (2 * n + 1); nlinarith))
    exact (Nat.mul_le_mul hlen hKQ).trans_eq (by ring)
  rw [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  omega

/-! ### 6. Inline boundary witnesses -/

-- Boundary values at `n = 0, 1` and `scoped grind` lower bound on `potExp`.
private example (n m : ℕ) :
    kap 0 = 0 ∧ kap 1 = 0 ∧ potExp 0 0 = 144 ∧ 144 ≤ potExp n m ∧ pot 3 2 0 m = 0 := by
  grind

-- Concrete strict decrease at sharp boundaries (`m' = 4 < 5` shrink beyond `3 / 4`,
-- `Q = 2, b = 1, m = 0` drop), sharp `exp_dropped` (`x = 0, n = 2` and tight `x = 3, n = 6`),
-- and chain-rule slack at `Q = 0, b = 0`.
private example :
    potExp 0 1 + (3 * Nat.log 2 2 + 40) ≤ 4 * (Nat.log 2 2 + 6) ^ 2 ∧
      potExp 3 7 + (3 * Nat.log 2 6 + 40) ≤ 4 * (Nat.log 2 6 + 6) ^ 2 ∧
      pot 1 0 1 4 < pot 1 0 1 5 ∧ pot 2 1 1 3 < pot 2 1 2 0 ∧
      (Measure.mk 1 none).Lt (Measure.mk 2 (some 4)) ∧
      ([Measure.mk 1 none, Measure.mk 1 none].map (Measure.pot 0 0)).sum +
        2 * 2 * 0 ^ (0 * potExp 2 (2 * 2 + 1)) ≤ (Measure.mk 2 none).pot 0 0 :=
  ⟨exp_dropped le_rfl (by decide),
    exp_dropped (by decide) (by decide),
    pot_lt_of_shrink le_rfl le_rfl (by decide) le_rfl,
    pot_lt_of_drop le_rfl (by decide) (by decide) le_rfl,
    Measure.lt_of_win_lt (by decide),
    pot_chain_sum_le (by decide) (by simp [ChainChild])⟩

end Cslib.Algorithms.GraphIsomorphism.Babai.Recursion
