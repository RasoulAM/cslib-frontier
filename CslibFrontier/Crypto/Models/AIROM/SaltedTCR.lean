/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Target Collision Resistance and Second-Preimage Resistance in `BF-ROM` and `AI-ROM`

Sharp bit-fixing (`BF-ROM`) and auxiliary-input (`AI-ROM`) random-oracle bounds for a salted hash
`H : K x X -> R`, contrasting with `CslibFrontier.Crypto.Models.AIROM.SaltedCollision`
(`P / |K| + (T + 1)^2 / |R|`):

1. **Random-target second-preimage resistance (`saltedSprExp`, `saltedSprGame`)**: sample uniform
   `(a, x) <- K x X`, run `B (a, x)`, and accept `x' != x` with `H (a, x) = H (a, x')`. This gives
   `P / (|K| * |X|) + P / (|K| * |R|) + (T + 1) / |R|` (linear in `T`, shrunk in `P`).
2. **Two-stage target collision resistance / UOWHF (`saltedTcrExp`, `saltedTcrGame`)**: stage 1
   commits to `(x, st)` before seeing uniform salt `a <- K`, and stage 2 outputs `x' != x` with
   `H (a, x) = H (a, x')`. This gives `(P + T_1) / |K| + (T_2 + 1) / |R|` (`P / |K|` is unavoidable
   via `P / 2` fixed colliding pairs `(a_i, x_0), (a_i, x_1)`, and stage-1 queries are charged
   `T_1 / |K|` for hitting the uniform salt `a`, matching `O(S * T / |K| + T / |R|)` in `AI-ROM`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTCR.tcrCheck`: target-collision verification check for `(a, x)`.
* `Cslib.Crypto.AIROM.SaltedTCR.saltedSprExp`, `Cslib.Crypto.AIROM.SaltedTCR.saltedSprGame`:
  random-target salted second-preimage experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedTCR.saltedTcrExp`, `Cslib.Crypto.AIROM.SaltedTCR.saltedTcrGame`:
  two-stage salted TCR (UOWHF) experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedTCR.unsaltedTcrAdversary`: zero-query colliding-pair adversary for
  unsalted two-stage TCR (`K = Unit`).

## Main results

* `Cslib.Crypto.AIROM.SaltedTCR.isQueryBounded_saltedSprExp`,
  `Cslib.Crypto.AIROM.SaltedTCR.isQueryBounded_saltedTcrExp`: query-overhead bounds.
* `Cslib.Crypto.AIROM.SaltedTCR.bfrom_saltedSpr_le`,
  `Cslib.Crypto.AIROM.SaltedTCR.bfrom_saltedTcr_le`: concrete `BF-ROM` upper bounds.
* `Cslib.Crypto.AIROM.SaltedTCR.airom_saltedSpr_le`,
  `Cslib.Crypto.AIROM.SaltedTCR.airom_saltedSpr_le_two`,
  `Cslib.Crypto.AIROM.SaltedTCR.negligible_airom_saltedSpr`: `AI-ROM` random-target
  second-preimage bounds.
* `Cslib.Crypto.AIROM.SaltedTCR.airom_saltedTcr_le`,
  `Cslib.Crypto.AIROM.SaltedTCR.airom_saltedTcr_le_two`,
  `Cslib.Crypto.AIROM.SaltedTCR.negligible_airom_saltedTcr`: `AI-ROM` two-stage TCR bounds.
* `Cslib.Crypto.AIROM.SaltedTCR.isQueryBounded_unsaltedTcrAdversary`,
  `Cslib.Crypto.AIROM.SaltedTCR.succProbability_unsaltedTcr_eq_one`,
  `Cslib.Crypto.AIROM.SaltedTCR.salted_vs_unsalted_tcr_separation`: unsalted separation witness.
-/

namespace Cslib.Crypto.AIROM.SaltedTCR

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {K X R State : Type}

/-! ### Experiments and Query Bounds -/

/-- Target-collision check for salt `a` and target `x`: run `p` to obtain `x'`, query `H (a, x)`
and `H (a, x')`, and accept iff `x' != x` and both answers agree. -/
@[expose] public noncomputable def tcrCheck [DecidableEq X] [DecidableEq R] (a : K) (x : X)
    (p : ProbOracleComp (fun _ : K × X => R) X) : ProbOracleComp (fun _ : K × X => R) Bool := do
  let x' ← p
  let y ← ProbOracleComp.query (a, x)
  let y' ← ProbOracleComp.query (a, x')
  return decide (x' ≠ x ∧ y = y')

/-- Random-target salted second-preimage experiment: sample uniform salt `a <- K` and uniform
target `x <- X`, run `B (a, x)`, and check for `x' != x` with `H (a, x) = H (a, x')`. -/
@[expose] public noncomputable def saltedSprExp [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    [DecidableEq X] [DecidableEq R] (B : K × X → ProbOracleComp (fun _ : K × X => R) X) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let x ← ProbOracleComp.sample ($ᵗ X)
  tcrCheck a x (B (a, x))

/-- The `AI-ROM` random-target salted second-preimage game. -/
@[expose] public noncomputable def saltedSprGame [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [Nonempty X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (A : AIROMAdversary (K × X) R S (K × X) X) : Game :=
  airomGame saltedSprExp A

/-- Two-stage salted target collision resistance (UOWHF) experiment: run `B none` to commit to
`(x, st)`, sample uniform salt `a <- K`, run `B (some (a, st))` to obtain `x'`, and accept iff
`x' != x` and `H (a, x) = H (a, x')`. Wrong-branch tags reject. -/
@[expose] public noncomputable def saltedTcrExp [Fintype K] [Nonempty K] [DecidableEq X]
    [DecidableEq R]
    (B : Option (K × State) → ProbOracleComp (fun _ : K × X => R) ((X × State) ⊕ X)) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  match ← B none with
  | Sum.inr _ => return false
  | Sum.inl (x, st) =>
    let a ← ProbOracleComp.sample ($ᵗ K)
    match ← B (some (a, st)) with
    | Sum.inl _ => return false
    | Sum.inr x' => tcrCheck a x (pure x')

/-- The `AI-ROM` two-stage salted target collision resistance (UOWHF) game. -/
@[expose] public noncomputable def saltedTcrGame [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (A : AIROMAdversary (K × X) R S (Option (K × State)) ((X × State) ⊕ X)) : Game :=
  airomGame saltedTcrExp A

/-- `saltedSprExp` turns a `T`-query adversary into a `(T + 2)`-query experiment. -/
public theorem isQueryBounded_saltedSprExp [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    [DecidableEq X] [DecidableEq R] {T : ℕ}
    {B : K × X → ProbOracleComp (fun _ : K × X => R) X}
    (hB : ∀ c, (B c).IsQueryBounded T) : (saltedSprExp B).IsQueryBounded (T + 2) := by
  unfold saltedSprExp tcrCheck
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun x =>
      (hB (a, x)).bind fun x' => (IsQueryBounded.query (a, x)).bind fun _ =>
        (IsQueryBounded.query (a, x')).bind fun _ => .pure _ 0).mono (by omega)

/-- `saltedTcrExp` turns a `T`-query adversary into a `(2 * T + 2)`-query experiment. -/
public theorem isQueryBounded_saltedTcrExp [Fintype K] [Nonempty K]
    [DecidableEq X] [DecidableEq R] {T : ℕ}
    {B : Option (K × State) → ProbOracleComp (fun _ : K × X => R) ((X × State) ⊕ X)}
    (hB : ∀ c, (B c).IsQueryBounded T) : (saltedTcrExp B).IsQueryBounded (2 * T + 2) := by
  unfold saltedTcrExp tcrCheck
  refine ((hB none).bind (m := T + 2) fun resp => ?_).mono (by omega)
  cases resp with
  | inr _ => exact .pure false (T + 2)
  | inl p =>
    refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
      (hB (some (a, p.2))).bind (m := 2) fun resp' => ?_).mono (by omega)
    cases resp' with
    | inl _ => exact .pure false 2
    | inr x' =>
      exact (IsQueryBounded.query (a, p.1)).bind fun _ =>
        (IsQueryBounded.query (a, x')).bind fun _ => .pure _ 0

/-! ### Private `cylinderAcc` Helpers -/

section Helpers

variable [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
  [DecidableEq R]

private noncomputable def optTcrCheck (a : K) (x : X)
    (p : ProbOracleComp (fun _ : K × X => R) (Option X)) :
    ProbOracleComp (fun _ : K × X => R) Bool :=
  p >>= fun
    | none => pure false
    | some x' => tcrCheck a x (pure x')

omit [Fintype K] [DecidableEq K] [Fintype X] [Fintype R] [Nonempty R] in
private theorem optTcrCheck_bind {α : Type} (a : K) (x : X)
    (p : ProbOracleComp (fun _ : K × X => R) α)
    (cont : α → ProbOracleComp (fun _ : K × X => R) (Option X)) :
    optTcrCheck a x (p >>= cont) = p >>= fun v => optTcrCheck a x (cont v) := by
  simp [optTcrCheck, bind_assoc]

private def saltPts (a : K) (J : Finset (K × X)) : Finset (K × X) :=
  J.filter fun u => u.1 = a

omit [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] in
private theorem sum_saltPts_card_eq (J : Finset (K × X)) :
    ∑ a : K, (saltPts a J).card = J.card := by
  simpa [saltPts] using
    (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := J) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _).symm

private def FreshTarget {P : ℕ} (O : BitFixingOracle (K × X) R P) (a : K) (x : X)
    (J : Finset (K × X)) (z : K × X → R) : Prop :=
  (∀ u ∈ J, u.1 = a → u ≠ (a, x) → z u ≠ z (a, x)) ∧
  (∀ v ∈ O.fixed, v.1 = a → O.vals v ≠ z (a, x))

omit [Fintype K] [Fintype X] [Fintype R] [Nonempty R] [DecidableEq R] in
private theorem freshTarget_insert_ne {P : ℕ} {O : BitFixingOracle (K × X) R P} {a : K} {x : X}
    {J : Finset (K × X)} {z : K × X → R} (hax : (a, x) ∈ J) (hf : FreshTarget O a x J z)
    {q : K × X} (hqJ : q ∉ J) {r : R} (hry : r ≠ z (a, x)) :
    FreshTarget O a x (insert q J) (Function.update z q r) := by
  have hne {w : K × X} (hw : w ∈ J) : w ≠ q := fun h => hqJ (by rwa [← h])
  refine ⟨fun u hu hua hux => ?_, fun v hv hva => ?_⟩
  · rw [Function.update_of_ne (hne hax)]
    rcases Finset.mem_insert.mp hu with rfl | huJ
    · simpa using hry
    · rw [Function.update_of_ne (hne huJ)]
      exact hf.1 u huJ hua hux
  · rw [Function.update_of_ne (hne hax)]
    exact hf.2 v hv hva

omit [Fintype K] [Fintype X] [Fintype R] [Nonempty R] in
private theorem freshTarget_insert_target {P : ℕ} {O : BitFixingOracle (K × X) R P} {a : K} {x : X}
    {J : Finset (K × X)} {z : K × X → R} {y : R}
    (hyO : y ∉ (saltPts a O.fixed).image O.vals) (hyJ : y ∉ (saltPts a J).image z) :
    FreshTarget O a x (insert (a, x) J) (Function.update z (a, x) y) := by
  refine ⟨fun u hu hua hux => ?_, fun v hv hva => ?_⟩
  · rcases Finset.mem_insert.mp hu with rfl | huJ
    · exact absurd rfl hux
    · rw [Function.update_self, Function.update_of_ne hux]
      exact fun h => hyJ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huJ, hua⟩, h⟩)
  · rw [Function.update_self]
    exact fun h => hyO (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hva⟩, h⟩)

omit [Fintype K] [DecidableEq K] [Fintype X] [Fintype R] [Nonempty R] in
private theorem tcrCheck_pure_eq (a : K) (x x' : X) :
    tcrCheck a x (pure x') =
      OracleComp.query (spec := probOracleSpec (fun _ : K × X => R)) (Sum.inr (a, x)) >>= fun y =>
        OracleComp.query (spec := probOracleSpec (fun _ : K × X => R)) (Sum.inr (a, x')) >>=
          fun y' => pure (decide (x' ≠ x ∧ y = y')) := by
  simp [tcrCheck, ProbOracleComp.query]

private theorem cylinderAcc_optTcr_fresh_pure {P : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} {x : X} {J : Finset (K × X)} (hJI : Disjoint J O.fixed) {z : K × X → R}
    (hax : (a, x) ∈ J) (hf : FreshTarget O a x J z) (o : Option X) :
    cylinderAcc O.toPMF J z (optTcrCheck a x (pure o)) ≤
      (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  cases o with
  | none =>
    simp only [optTcrCheck, pure_bind, cylinderAcc_pure_false]
    positivity
  | some x' =>
    change cylinderAcc O.toPMF J z (tcrCheck a x (pure x')) ≤ _
    rw [tcrCheck_pure_eq, cylinderAcc_query_inr_mem O.toPMF z hax]
    by_cases hxx : x' = x
    · subst hxx
      rw [cylinderAcc_query_inr_mem O.toPMF z hax, decide_eq_false (by simp),
        cylinderAcc_pure_false]
      positivity
    by_cases hxI : (a, x') ∈ O.fixed
    · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun H hH => (O.mem_support_toPMF_iff H).mp hH)
        hxI, decide_eq_false fun h => hf.2 (a, x') hxI rfl h.2.symm, cylinderAcc_pure_false]
      positivity
    by_cases hxJ : (a, x') ∈ J
    · rw [cylinderAcc_query_inr_mem O.toPMF z hxJ, decide_eq_false fun h =>
        hf.1 (a, x') hxJ rfl (fun e => hxx (congrArg Prod.snd e)) h.2.symm, cylinderAcc_pure_false]
      positivity
    rw [cylinderAcc_split_coord O.toPMF z hxJ, Finset.sum_eq_single (z (a, x))]
    · rw [decide_eq_true ⟨hxx, rfl⟩, cylinderAcc_pure_true,
        O.toPMF_cylinder_toReal (Finset.disjoint_insert_left.mpr ⟨hxI, hJI⟩),
        Finset.card_insert_of_notMem hxJ, pow_succ]
      exact le_of_eq (by field_simp [hR.ne'])
    · exact fun r _ hne => by rw [decide_eq_false fun h => hne h.2.symm, cylinderAcc_pure_false]
    · exact fun h => absurd (Finset.mem_univ _) h

private theorem cylinderAcc_optTcr_fresh_le {P : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} {x : X} {p : ProbOracleComp (fun _ : K × X => R) (Option X)} {k : ℕ}
    (hp : p.IsQueryBounded k) :
    ∀ J : Finset (K × X), Disjoint J O.fixed → ∀ z : K × X → R,
      (a, x) ∈ J → FreshTarget O a x J z →
      cylinderAcc O.toPMF J z (optTcrCheck a x p) ≤
        (((k + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  induction hp with
  | pure o n =>
    intro J hJI z hax hf
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact (cylinderAcc_optTcr_fresh_pure O hJI hax hf o).trans (by gcongr)
  | liftBind q cont n _ ih =>
    intro J hJI z hax hf
    rw [optTcrCheck_bind]
    have hle : n + 1 ≤ n + 1 + 1 := Nat.le_succ _
    cases q with
    | inl m => simpa only [Sum.elim_inl, add_zero] using
        cylinderAcc_query_inl_le _ _ _ m _ fun i => ih i J hJI z hax hf
    | inr q =>
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih (O.vals q) J hJI z hax hf).trans (by gcongr)
      by_cases hqJ : q ∈ J
      · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
        exact (ih (z q) J hJI z hax hf).trans (by gcongr)
      rw [cylinderAcc_split_coord O.toPMF z hqJ]
      have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
      have hcard' : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
      refine (Finset.sum_le_sum (g := fun r : R =>
          (if r = z (a, x) then 1 / (Fintype.card R : ℝ) ^ (J.card + 1) else 0) +
            (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
              (1 / (Fintype.card R : ℝ) ^ (J.card + 1))) fun r _ => ?_).trans_eq ?_
      · by_cases hry : r = z (a, x)
        · rw [ite_eq_left hry, ← hcard', ← O.toPMF_cylinder_toReal hJI']
          exact le_add_of_le_of_nonneg (cylinderAcc_le_cylinder _ _ _ _) (by positivity)
        · rw [ite_eq_right hry, zero_add]
          simpa only [hcard'] using ih r (insert q J) hJI' (Function.update z q r)
            (Finset.mem_insert_of_mem hax) (freshTarget_insert_ne hax hf hqJ hry)
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
        push_cast
        field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := R))]
        ring

private theorem cylinderAcc_target_step {P : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} {x : X} {J : Finset (K × X)} (hJI : Disjoint J O.fixed) {z : K × X → R}
    (htO : (a, x) ∉ O.fixed) (htJ : (a, x) ∉ J) {n : ℕ}
    (cont : R → ProbOracleComp (fun _ : K × X => R) Bool)
    (hfresh : ∀ y, FreshTarget O a x (insert (a, x) J) (Function.update z (a, x) y) →
      cylinderAcc O.toPMF (insert (a, x) J) (Function.update z (a, x) y) (cont y) ≤
        (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ (J.card + 1))) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr (a, x)) >>= cont) ≤
      ((((saltPts a O.fixed).card + (saltPts a J).card + n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
        (1 / (Fintype.card R : ℝ) ^ J.card) := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hJI' : Disjoint (insert (a, x) J) O.fixed := Finset.disjoint_insert_left.mpr ⟨htO, hJI⟩
  have hcard' : (insert (a, x) J).card = J.card + 1 := Finset.card_insert_of_notMem htJ
  let Bad : Finset R := (saltPts a O.fixed).image O.vals ∪ (saltPts a J).image z
  have hBad : Bad.card ≤ (saltPts a O.fixed).card + (saltPts a J).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  rw [cylinderAcc_split_coord O.toPMF z htJ]
  refine (Finset.sum_le_sum (g := fun y : R =>
      (if y ∈ Bad then 1 / (Fintype.card R : ℝ) ^ (J.card + 1) else 0) +
        (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
          (1 / (Fintype.card R : ℝ) ^ (J.card + 1))) fun y _ => ?_).trans ?_
  · by_cases hy : y ∈ Bad
    · rw [ite_eq_left hy]
      have h := cylinderAcc_le_cylinder O.toPMF (insert (a, x) J) (Function.update z (a, x) y)
        (cont y)
      rw [O.toPMF_cylinder_toReal hJI', hcard'] at h
      exact le_add_of_le_of_nonneg h (by positivity)
    · rw [ite_eq_right hy, zero_add]
      have hnot := Finset.notMem_union.mp hy
      exact hfresh y (freshTarget_insert_target hnot.1 hnot.2)
  · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, pow_succ, show
      (Bad.card : ℝ) * (1 / ((Fintype.card R : ℝ) ^ J.card * (Fintype.card R : ℝ))) +
        (Fintype.card R : ℝ) * ((((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
          (1 / ((Fintype.card R : ℝ) ^ J.card * (Fintype.card R : ℝ)))) =
      (((Bad.card : ℝ) + ((n + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ)) *
        (1 / (Fintype.card R : ℝ) ^ J.card) by field_simp [hR.ne']]
    gcongr
    cast_linarith

private theorem cylinderAcc_optTcr_unq_pure {P : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} {x : X} (htO : (a, x) ∉ O.fixed) {J : Finset (K × X)} (hJI : Disjoint J O.fixed)
    {z : K × X → R} (htJ : (a, x) ∉ J) (o : Option X) :
    cylinderAcc O.toPMF J z (optTcrCheck a x (pure o)) ≤
      ((((saltPts a O.fixed).card + (saltPts a J).card + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
        (1 / (Fintype.card R : ℝ) ^ J.card) := by
  cases o with
  | none =>
    simp only [optTcrCheck, pure_bind, cylinderAcc_pure_false]
    positivity
  | some x' =>
    simp only [optTcrCheck, pure_bind, tcrCheck_pure_eq]
    refine cylinderAcc_target_step O hJI htO htJ (n := 0) _ fun y hf => ?_
    simpa only [optTcrCheck, pure_bind, tcrCheck_pure_eq, Nat.zero_add, Nat.cast_one,
      cylinderAcc_query_inr_mem O.toPMF _ (Finset.mem_insert_self _ _),
      Function.update_self, Finset.card_insert_of_notMem htJ] using
      cylinderAcc_optTcr_fresh_pure O (Finset.disjoint_insert_left.mpr ⟨htO, hJI⟩)
        (Finset.mem_insert_self _ _) hf (some x')

private theorem cylinderAcc_optTcr_unq_le {P : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} {x : X} (htO : (a, x) ∉ O.fixed)
    {p : ProbOracleComp (fun _ : K × X => R) (Option X)} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∀ J : Finset (K × X), Disjoint J O.fixed → ∀ z : K × X → R, (a, x) ∉ J →
      cylinderAcc O.toPMF J z (optTcrCheck a x p) ≤
        ((((saltPts a O.fixed).card + (saltPts a J).card + k + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
          (1 / (Fintype.card R : ℝ) ^ J.card) := by
  induction hp with
  | pure o n =>
    intro J hJI z htJ
    have hle : (saltPts a O.fixed).card + (saltPts a J).card + 1 ≤
        (saltPts a O.fixed).card + (saltPts a J).card + n + 1 := by omega
    exact (cylinderAcc_optTcr_unq_pure O htO hJI htJ o).trans (by gcongr)
  | liftBind q cont n hcont ih =>
    intro J hJI z htJ
    rw [optTcrCheck_bind]
    have hle1 : (saltPts a O.fixed).card + (saltPts a J).card + n + 1 ≤
        (saltPts a O.fixed).card + (saltPts a J).card + (n + 1) + 1 := by omega
    cases q with
    | inl m => simpa only [Sum.elim_inl, add_zero] using
        cylinderAcc_query_inl_le _ _ _ m _ fun i => ih i J hJI z htJ
    | inr q =>
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih (O.vals q) J hJI z htJ).trans (by gcongr)
      by_cases hqJ : q ∈ J
      · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
        exact (ih (z q) J hJI z htJ).trans (by gcongr)
      by_cases hqt : q = (a, x)
      · subst hqt
        refine (cylinderAcc_target_step O hJI htO htJ (n := n) (fun y => optTcrCheck a x (cont y))
          fun y hf => ?_).trans (by gcongr)
        simpa only [Finset.card_insert_of_notMem htJ] using cylinderAcc_optTcr_fresh_le O
          (hcont y) (insert (a, x) J) (Finset.disjoint_insert_left.mpr ⟨htO, hJI⟩)
          (Function.update z (a, x) y) (Finset.mem_insert_self _ _) hf
      rw [cylinderAcc_split_coord O.toPMF z hqJ]
      have hs_le : (saltPts a (insert q J)).card ≤ (saltPts a J).card + 1 :=
        (Finset.card_le_card fun u hu => by simp_all [saltPts]).trans (Finset.card_insert_le q _)
      have hle : (saltPts a O.fixed).card + (saltPts a (insert q J)).card + n + 1 ≤
          (saltPts a O.fixed).card + (saltPts a J).card + (n + 1) + 1 := by omega
      refine (Finset.sum_le_sum (g := fun _ : R =>
        ((((saltPts a O.fixed).card + (saltPts a J).card + (n + 1) + 1 : ℕ) : ℝ) /
          (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ (J.card + 1))) fun r _ =>
        (ih r _ (Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩) (Function.update z q r)
          (by simp [Ne.symm hqt, htJ])).trans (by
          rw [Finset.card_insert_of_notMem hqJ]
          gcongr)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
      field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := R))]

private noncomputable def tcrStage1Prog [Nonempty K]
    (B₁ : ProbOracleComp (fun _ : K × X => R) ((X × State) ⊕ X))
    (B₂ : Option (K × State) → ProbOracleComp (fun _ : K × X => R) ((X × State) ⊕ X)) :
    ProbOracleComp (fun _ : K × X => R) Bool :=
  B₁ >>= fun
    | Sum.inr _ => pure false
    | Sum.inl (x, st) => ProbOracleComp.sample ($ᵗ K) >>= fun a =>
        optTcrCheck a x (Sum.elim (fun _ => none) some <$> B₂ (some (a, st)))

private theorem cylinderAcc_tcrStage1_le [Nonempty K] {P T₁ T₂ : ℕ}
    (O : BitFixingOracle (K × X) R P)
    {B₁ : ProbOracleComp (fun _ : K × X => R) ((X × State) ⊕ X)} (hB₁ : B₁.IsQueryBounded T₁)
    (B₂ : Option (K × State) → ProbOracleComp (fun _ : K × X => R) ((X × State) ⊕ X))
    (hB₂ : ∀ a st, (B₂ (some (a, st))).IsQueryBounded T₂) :
    ∀ J : Finset (K × X), Disjoint J O.fixed → ∀ z : K × X → R,
      cylinderAcc O.toPMF J z (tcrStage1Prog B₁ B₂) ≤
        (((O.fixed.card + J.card + T₁ : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          ((T₂ + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) / (Fintype.card R : ℝ) ^ J.card := by
  induction hB₁ with
  | pure resp n =>
    intro J hJI z
    cases resp with
    | inr _ =>
      simp only [tcrStage1Prog, pure_bind, cylinderAcc_pure_false]
      positivity
    | inl p =>
      let bad : Finset K := (O.fixed ∪ J).image Prod.fst
      have hbad : bad.card ≤ O.fixed.card + J.card + n :=
        (Finset.card_image_le.trans (Finset.card_union_le _ _)).trans (Nat.le_add_right _ _)
      rw [tcrStage1Prog, pure_bind, cylinderAcc_sample_unif_eq]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun a : K =>
          ((if a ∈ bad then (1 : ℝ) else 0) + ((T₂ + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) /
            (Fintype.card R : ℝ) ^ J.card) fun a _ => ?_) (by positivity)).trans ?_
      · by_cases ha : a ∈ bad
        · rw [ite_eq_left ha]
          exact (O.toPMF_cylinder_toReal hJI z ▸ cylinderAcc_le_cylinder O.toPMF J z _).trans
            (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
        · have hne {u : K × X} (h : u ∈ O.fixed ∪ J) : u.1 ≠ a :=
            fun he => ha (Finset.mem_image.mpr ⟨u, h, he⟩)
          have h0 {S : Finset (K × X)} (hS : S ⊆ O.fixed ∪ J) : (saltPts a S).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u hu => hne (hS hu))
          simpa [ha, h0 Finset.subset_union_left, h0 Finset.subset_union_right,
            div_eq_mul_inv] using cylinderAcc_optTcr_unq_le O (x := p.1)
            (fun hf => hne (Finset.mem_union_left _ hf) rfl)
            ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hB₂ a p.2)) J hJI z
            (fun hj => hne (Finset.mem_union_right _ hj) rfl)
      · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc,
          mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
          inv_mul_eq_div]
        gcongr
  | liftBind q cont n _ ih =>
    intro J hJI z
    have hle : O.fixed.card + J.card + n ≤ O.fixed.card + J.card + (n + 1) := Nat.le_succ _
    change cylinderAcc O.toPMF J z (OracleComp.query q >>= fun r => tcrStage1Prog (cont r) B₂) ≤ _
    cases q with
    | inl m =>
      simpa only [Sum.elim_inl, add_zero] using
        cylinderAcc_query_inl_le _ _ _ m _ fun i => ih i J hJI z
    | inr q =>
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih (O.vals q) J hJI z).trans (by gcongr)
      by_cases hqJ : q ∈ J
      · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
        exact (ih (z q) J hJI z).trans (by gcongr)
      rw [cylinderAcc_split_coord O.toPMF z hqJ]
      have hcard : O.fixed.card + (insert q J).card + n = O.fixed.card + J.card + (n + 1) := by
        rw [Finset.card_insert_of_notMem hqJ]
        omega
      refine (Finset.sum_le_sum fun r _ => by
        simpa only [hcard] using ih r (insert q J)
          (Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩) (Function.update z q r)).trans_eq ?_
      rw [Finset.card_insert_of_notMem hqJ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        pow_succ]
      field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := R))]

end Helpers

/-! ### Main `BF-ROM` and `AI-ROM` Security Bounds -/

section Bounds

variable [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R]
  [Nonempty R] [DecidableEq R]

/-- **BF-ROM Random-Target Salted Second-Preimage Bound.** Against any `P`-bit-fixing oracle `O`
on `K x X -> R`, every `T`-query algorithm given uniform `(a, x) <- K x X` finds `x' != x` with
`H (a, x') = H (a, x)` with probability at most
`P / (|K| * |X|) + P / (|K| * |R|) + (T + 1) / |R|`. -/
public theorem bfrom_saltedSpr_le [Nonempty X] {P T : ℕ} (O : BitFixingOracle (K × X) R P)
    (B : K × X → ProbOracleComp (fun _ : K × X => R) X) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedSprExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
        (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card R : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hsum_ind : ∑ a : K, ∑ x : X, (if (a, x) ∈ O.fixed then (1 : ℝ) else 0) = O.fixed.card := by
    rw [← Fintype.sum_prod_type', Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hterm (a : K) (x : X) : cylinderAcc O.toPMF ∅ O.vals (tcrCheck a x (B (a, x))) ≤
      (if (a, x) ∈ O.fixed then (1 : ℝ) else 0) +
        ((saltPts a O.fixed).card : ℝ) / (Fintype.card R : ℝ) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    by_cases hax : (a, x) ∈ O.fixed
    · rw [ite_eq_left hax, cylinderAcc_empty]
      linarith [Probability.PMF.toReal_apply_le_one
        (evalAgainstOracle O.toPMF (tcrCheck a x (B (a, x)))) true,
        show 0 ≤ ((saltPts a O.fixed).card : ℝ) / (Fintype.card R : ℝ) +
          ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) by positivity]
    · rw [ite_eq_right hax, zero_add,
        show tcrCheck a x (B (a, x)) = optTcrCheck a x (some <$> B (a, x)) by
          simp [tcrCheck, optTcrCheck, bind_pure_comp]]
      exact (cylinderAcc_optTcr_unq_le O hax
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hB (a, x)))
        ∅ (Finset.disjoint_empty_left _) O.vals (Finset.notMem_empty _)).trans_eq
        (by
          simp [saltPts]
          ring)
  rw [Game.coe_succProbability, bfromGame, ← cylinderAcc_empty O.toPMF O.vals]
  unfold saltedSprExp
  rw [cylinderAcc_sample_unif_eq]
  have hinner (a : K) : cylinderAcc O.toPMF ∅ O.vals
      (ProbOracleComp.sample ($ᵗ X) >>= fun x => tcrCheck a x (B (a, x))) ≤
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (if (a, x) ∈ O.fixed then (1 : ℝ) else 0) +
        ((saltPts a O.fixed).card : ℝ) / (Fintype.card R : ℝ) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    rw [cylinderAcc_sample_unif_eq]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm a x)
      (by positivity)).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_add, inv_mul_cancel_left₀ hX.ne']
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hinner a)
    (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ind, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Nat.cast_sum, sum_saltPts_card_eq]
  have hP : (O.fixed.card : ℝ) ≤ P := by exact_mod_cast O.card_le
  refine (le_of_eq (show _ = (O.fixed.card : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
      (O.fixed.card : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card R : ℝ)) +
      ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) by field_simp [hK.ne', hX.ne'])).trans (by gcongr)

/-- **BF-ROM Two-Stage Salted TCR Bound.** Against any `P`-bit-fixing oracle `O` on `K x X -> R`,
any two-stage adversary making at most `T_1` queries before seeing the uniform salt `a <- K` and
at most `T_2` queries afterwards wins `saltedTcrExp` with probability at most
`(P + T_1) / |K| + (T_2 + 1) / |R|`. -/
public theorem bfrom_saltedTcr_le {P T₁ T₂ : ℕ} (O : BitFixingOracle (K × X) R P)
    (B : Option (K × State) → ProbOracleComp (fun _ : K × X => R) ((X × State) ⊕ X))
    (hB₁ : (B none).IsQueryBounded T₁) (hB₂ : ∀ a st, (B (some (a, st))).IsQueryBounded T₂) :
    (Game.succProbability (bfromGame O saltedTcrExp B) : ℝ) ≤
      ((P + T₁ : ℕ) : ℝ) / (Fintype.card K : ℝ) + ((T₂ + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have heq : saltedTcrExp B = tcrStage1Prog (B none) B := by
    unfold saltedTcrExp tcrStage1Prog optTcrCheck
    refine congrArg (B none >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      refine congrArg (ProbOracleComp.sample ($ᵗ K) >>= ·) (funext fun a => ?_)
      simp only [bind_map_left]
      refine congrArg (B (some (a, p.2)) >>= ·) (funext fun r => ?_)
      cases r
      · simp
      · simp
  rw [Game.coe_succProbability, bfromGame, heq, ← cylinderAcc_empty O.toPMF O.vals]
  refine (cylinderAcc_tcrStage1_le O hB₁ B hB₂ ∅ (Finset.disjoint_empty_left _) O.vals).trans ?_
  rw [Finset.card_empty, pow_zero, div_one, add_zero]
  have hP : O.fixed.card + T₁ ≤ P + T₁ := Nat.add_le_add_right O.card_le T₁
  gcongr

/-- **AI-ROM Random-Target Salted Second-Preimage Bound.** -/
public theorem airom_saltedSpr_le [Nonempty X] {S T P : ℕ}
    (A : AIROMAdversary (K × X) R S (K × X) X) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedSprGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
            (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card R : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le saltedSprExp (fun _ hB => isQueryBounded_saltedSprExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedSpr_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Random-Target Salted Second-Preimage Bound** in the regime
`(S + slack) * (T + 2) <= P`. -/
public theorem airom_saltedSpr_le_two [Nonempty X] {S T P : ℕ}
    (A : AIROMAdversary (K × X) R S (K × X) X) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedSprGame A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
            (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card R : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le saltedSprExp (fun _ hB => isQueryBounded_saltedSprExp hB)
    A hA hslack hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedSpr_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Two-Stage Salted TCR Bound.** -/
public theorem airom_saltedTcr_le {S T P : ℕ}
    (A : AIROMAdversary (K × X) R S (Option (K × State)) ((X × State) ⊕ X))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedTcrGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          (((P + T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le saltedTcrExp (fun _ hB => isQueryBounded_saltedTcrExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedTcr_le O (A.online σ) (hA.online_bounded σ none)
          fun a st => hA.online_bounded σ (some (a, st))

/-- **AI-ROM Two-Stage Salted TCR Bound** in the regime `(S + slack) * (2 * T + 2) <= P`. -/
public theorem airom_saltedTcr_le_two {S T P : ℕ}
    (A : AIROMAdversary (K × X) R S (Option (K × State)) ((X × State) ⊕ X))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedTcrGame A) : ℝ) ≤
      2 * (((P + T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le saltedTcrExp (fun _ hB => isQueryBounded_saltedTcrExp hB)
    A hA hslack hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedTcr_le O (A.online σ) (hA.online_bounded σ none)
          fun a st => hA.online_bounded σ (some (a, st))

end Bounds

/-- **Asymptotic `AI-ROM` Random-Target Salted Second-Preimage Resistance.** Valid for
polynomially bounded `T` and arbitrary advice `S` eventually satisfying
`(S n + n + 1) * 2 ^ n <= |K n| * |X n|`, `(S n + n + 1) * 2 ^ n <= |K n| * |R n|`, and
`2 ^ n <= |R n|`. -/
public theorem negligible_airom_saltedSpr {K X R : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hKX : ∀ᶠ n in Filter.atTop, (S n + n + 1) * 2 ^ n ≤ Fintype.card (K n) * Fintype.card (X n))
    (hKR : ∀ᶠ n in Filter.atTop, (S n + n + 1) * 2 ^ n ≤ Fintype.card (K n) * Fintype.card (R n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × X n) (R n) (S n) (K n × X n) (X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedSprGame (A n))) := by
  have hmul_div {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (h : b * d ≤ c) :
      a * b / c ≤ a / d := by
    rw [div_le_div_iff₀ hc hd]
    calc a * b * d = a * (b * d) := by ring
      _ ≤ a * c := mul_le_mul_of_nonneg_left h ha
  let poly : ℕ → ℕ := fun n => 2 * (3 * T n + 5)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul (((PolynomiallyBounded.const 3).mul hT).add (.const 5))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedSprGame (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hKX, hKR, hR] with n hKXn hKRn hRn
    set P : ℕ := (S n + (n + 1)) * (T n + 2)
    have hb := airom_saltedSpr_le_two (A n) (hA n) (P := P) (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) (le_of_eq (by
        simp only [P]
        push_cast
        ring))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hPcast : (P : ℝ) = ((T n + 2 : ℕ) : ℝ) * ((S n + (n + 1) : ℕ) : ℝ) := by
      simp only [P]
      push_cast
      ring
    have hKpos : (0 : ℝ) < Fintype.card (K n) := Nat.cast_pos.mpr Fintype.card_pos
    have hXpos : (0 : ℝ) < Fintype.card (X n) := Nat.cast_pos.mpr Fintype.card_pos
    have hRpos : (0 : ℝ) < Fintype.card (R n) := Nat.cast_pos.mpr Fintype.card_pos
    have ht1 := hPcast ▸ hmul_div (Nat.cast_nonneg (T n + 2)) (mul_pos hKpos hXpos)
      (pow_pos two_pos n) (by
        rw [add_assoc] at hKXn
        exact_mod_cast hKXn : ((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ _)
    have ht2 := hPcast ▸ hmul_div (Nat.cast_nonneg (T n + 2)) (mul_pos hKpos hRpos)
      (pow_pos two_pos n) (by
        rw [add_assoc] at hKRn
        exact_mod_cast hKRn : ((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ _)
    have hR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hRn
    have ht3 : ((T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) ≤
        ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
    have hrhs : 2 * (((T n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n + ((T n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n +
        ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) = (poly n : ℝ) / (2 : ℝ) ^ n := by
      simp only [poly]
      push_cast
      ring
    linarith
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Two-Stage Salted TCR Security.** Valid for polynomially bounded `(S, T)`
whenever `2 ^ n <= |K n|` and `2 ^ n <= |R n|` eventually. -/
public theorem negligible_airom_saltedTcr {K X R State : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × X n) (R n) (S n)
      (Option (K n × State n)) ((X n × State n) ⊕ X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedTcrGame (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (2 * T n + 2)
  let poly : ℕ → ℕ := fun n => 2 * (P n + 2 * T n + 1)
  have hP : PolynomiallyBounded P :=
    (hS.add (PolynomiallyBounded.id.add (.const 1))).mul
      (((PolynomiallyBounded.const 2).mul hT).add (.const 2))
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      ((hP.add ((PolynomiallyBounded.const 2).mul hT)).add (.const 1))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedTcrGame (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hR] with n hKn hRn
    have hb := airom_saltedTcr_le_two (A n) (hA n) (P := P n) (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) (le_of_eq (by
        simp only [P]
        push_cast
        ring))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
    have hR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hRn
    have ht1 : ((P n + T n : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) ≤
        ((P n + T n : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
    have ht2 : ((T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) ≤
        ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
    have hrhs : 2 * (((P n + T n : ℕ) : ℝ) / (2 : ℝ) ^ n + ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) =
        (poly n : ℝ) / (2 : ℝ) ^ n := by
      simp only [poly]
      push_cast
      ring
    linarith
  negligible eventually hle

/-! ### Unsalted Fixed-Advice Separation Witness -/

/-- Zero-query preprocessing adversary against unsalted two-stage TCR (`K = Unit`): stores a
colliding pair `(x_0, x_1)` of `H ((), _)` when `|X x X| <= 2 ^ S`, commits to `x_0` with state
`x_1`, and outputs `x_1` in stage 2. -/
public noncomputable def unsaltedTcrAdversary [Fintype X] [Nonempty X] {S : ℕ}
    (hS : Fintype.card (X × X) ≤ 2 ^ S) :
    AIROMAdversary (Unit × X) R S (Option (Unit × X)) ((X × X) ⊕ X) :=
  open scoped Classical in
  let coll (H : Unit × X → R) : X × X :=
    if h : ∃ p : X × X, p.1 ≠ p.2 ∧ H ((), p.1) = H ((), p.2) then Classical.choose h
    else Classical.arbitrary _
  { preprocess := fun H => BitString.fintypeEncodingOfCardLe (X × X) hS (coll H)
    online := fun σ c =>
      match c with
      | none => pure (Sum.inl (Function.invFun (BitString.fintypeEncodingOfCardLe (X × X) hS) σ))
      | some (_, x') => pure (Sum.inr x') }

/-- `unsaltedTcrAdversary` makes zero online oracle queries. -/
public theorem isQueryBounded_unsaltedTcrAdversary [Fintype X] [Nonempty X] {S : ℕ}
    (hS : Fintype.card (X × X) ≤ 2 ^ S) :
    (unsaltedTcrAdversary (R := R) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    cases c
    · exact .pure _ 0
    · exact .pure _ 0

/-- **Unsalted Two-Stage TCR Break.** For `K = Unit`, `|R| < |X|`, and `|X x X| <= 2 ^ S`, the
zero-query `unsaltedTcrAdversary` wins `saltedTcrGame` with probability `1`. -/
public theorem succProbability_unsaltedTcr_eq_one [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ} (hS : Fintype.card (X × X) ≤ 2 ^ S)
    (hXR : Fintype.card R < Fintype.card X) :
    Game.succProbability (saltedTcrGame (unsaltedTcrAdversary (R := R) hS)) = 1 := by
  classical
  have hgame : saltedTcrGame (unsaltedTcrAdversary (R := R) hS) = PMF.pure true := by
    unfold saltedTcrGame airomGame saltedTcrExp tcrCheck unsaltedTcrAdversary
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨x, y, hxy, hH⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => H ((), x)) hXR
    have hex : ∃ p : X × X, p.1 ≠ p.2 ∧ H ((), p.1) = H ((), p.2) := ⟨(x, y), hxy, hH⟩
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (X × X) hS).injective,
      dite_eq_left hex]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    cases u
    simp [h1.symm, h2]
  rw [hgame]
  simp [Game.succProbability]

/-- **Salted vs. Unsalted Two-Stage TCR Separation.** On `R = BitString 4`, `X = Fin 17`, `S = 9`,
and `T = 0`: unsalted hashing (`K = Unit`) is broken with probability `1`, whereas every
`(9, 0)`-`AI-ROM` adversary against salted hashing with `K = BitString 20` succeeds with
probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_tcr_separation :
    (∃ hS : Fintype.card (Fin 17 × Fin 17) ≤ 2 ^ 9,
      (unsaltedTcrAdversary (R := BitString 4) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedTcrGame (unsaltedTcrAdversary (R := BitString 4) hS)) = 1) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 20 × Fin 17) (BitString 4) 9
        (Option (BitString 20 × State)) ((Fin 17 × State) ⊕ Fin 17)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedTcrGame A) : ℝ) < 1 / 4) := by
  have hR4 : Fintype.card (BitString 4) = 16 := by simp [BitString]
  have hK20 : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
  constructor
  · have hS : Fintype.card (Fin 17 × Fin 17) ≤ 2 ^ 9 := by
      rw [Fintype.card_prod, Fintype.card_fin]
      norm_num
    exact ⟨hS, isQueryBounded_unsaltedTcrAdversary hS,
      succProbability_unsaltedTcr_eq_one hS (by
        rw [hR4, Fintype.card_fin]
        norm_num)⟩
  · intro State A hA
    have h := airom_saltedTcr_le_two (T := 0) (P := 26) (slack := 4) A hA (by norm_num)
      (by norm_num)
    rw [hK20, hR4, Real.rpow_neg zero_le_two] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-vacuity Witnesses -/

-- Contrasts with `SaltedCollision`: at `T = 4`, `|R| = 16`, `(T + 1)^2 / |R| = 25 / 16 > 1`
-- is vacuous, while `bfrom_saltedSpr_le` yields `23 / 64 < 1 / 2`.
private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 8 × Fin 8) (Fin 16) 2)
      saltedSprExp fun c => pure (c.2 + 1)) : ℝ) ≤ 23 / 64 :=
  (bfrom_saltedSpr_le _ _ fun _ => .pure _ 4).trans_eq (by
    simp only [Fintype.card_fin]
    norm_num)

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 8 × Fin 4) (Fin 16) 2)
      saltedTcrExp fun
        | none => pure (Sum.inl (0, 1))
        | some (_, x') => pure (Sum.inr x')) : ℝ) ≤ 5 / 16 :=
  (bfrom_saltedTcr_le (T₁ := 0) (T₂ := 0) _ _ (.pure _ 0) (fun _ _ => .pure _ 0)).trans_eq (by
    simp only [Fintype.card_fin]
    norm_num)

end Cslib.Crypto.AIROM.SaltedTCR
