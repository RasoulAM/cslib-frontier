/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedCollision
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Hash-Based Commitments in the `BF-ROM` and `AI-ROM`

This module formalizes hiding and binding bounds for the salted random-oracle commitment
`Com(a, m, r) = H(a, (m, r))` in the bit-fixing random oracle model (`BF-ROM`) and the
auxiliary-input random oracle model (`AI-ROM`), reusing `AIROM.Core` and `AIROM.SaltedCollision`.

For hiding, an adaptive two-stage adversary receives a uniform public salt `a`, chooses `(m0, m1)`
and private state `st` using at most `T` oracle queries, receives `c = H(a, (m_b, r))` for uniform
`r` (or uniform `c` in the ideal experiment), and outputs a guess using at most `T` further oracle
queries. Tracking the cylinder-level shift from conditioning on one unfixed coordinate `(a, (m, r))`
yields bounds independent of `|Out|` (valid even for 1-bit commitments).

Opening-binding (`(m, r) != (m', r')` with `H(a, (m, r)) = H(a, (m', r'))`) is identically
`SaltedCollision.saltedRoCollisionExp` on `(Salt x (M x Rnd)) -> Out`; message-binding (`m != m'`)
follows by monotonicity. Finally, a zero-query preprocessing adversary breaks unsalted
(`Salt = Unit`) hiding with advantage at least `1 - |Rnd| / |Out|` whenever `|Rnd -> Out| <= 2 ^ S`,
giving a concrete separation (`>= 3 / 4` unsalted vs `< 1 / 4` with `Salt = BitString 16`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedCommitment.saltedCommitHidingExp`,
  `Cslib.Crypto.AIROM.SaltedCommitment.saltedCommitIdealExp`: adaptive hiding and ideal experiments.
* `Cslib.Crypto.AIROM.SaltedCommitment.saltedCommitHidingGame`,
  `Cslib.Crypto.AIROM.SaltedCommitment.saltedCommitIdealGame`: corresponding `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedCommitment.saltedCommitMsgBindingExp`,
  `Cslib.Crypto.AIROM.SaltedCommitment.saltedCommitMsgBindingGame`: message-binding experiment
  and its `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedCommitment.unsaltedHidingAdversary`: zero-query preprocessing
  distinguisher against the unsalted commitment (`Salt = Unit`).

## Main results

* `Cslib.Crypto.AIROM.SaltedCommitment.isQueryBounded_saltedCommitHidingExp`,
  `Cslib.Crypto.AIROM.SaltedCommitment.isQueryBounded_saltedCommitIdealExp`,
  `Cslib.Crypto.AIROM.SaltedCommitment.isQueryBounded_saltedCommitMsgBindingExp`: query bounds.
* `Cslib.Crypto.AIROM.SaltedCommitment.bfrom_saltedCommitHiding_ideal_le`,
  `Cslib.Crypto.AIROM.SaltedCommitment.bfrom_saltedCommitHiding_le`: concrete `(P, T)`-`BF-ROM`
  real-vs-random (`P / (|Salt| * |Rnd|) + (2 * T) / |Rnd|`) and left-vs-right
  (`P / (|Salt| * |Rnd|) + (3 * T) / |Rnd|`) hiding bounds.
* `Cslib.Crypto.AIROM.SaltedCommitment.airom_saltedCommitHiding_ideal_le`,
  `Cslib.Crypto.AIROM.SaltedCommitment.airom_saltedCommitHiding_le`,
  `Cslib.Crypto.AIROM.SaltedCommitment.negligible_airom_saltedCommitHiding`: concrete and asymptotic
  `AI-ROM` hiding bounds.
* `Cslib.Crypto.AIROM.SaltedCommitment.succProbability_saltedCommitMsgBinding_le`,
  `Cslib.Crypto.AIROM.SaltedCommitment.bfrom_saltedCommitMsgBinding_le`,
  `Cslib.Crypto.AIROM.SaltedCommitment.airom_saltedCommitMsgBinding_le`,
  `Cslib.Crypto.AIROM.SaltedCommitment.airom_saltedCommitMsgBinding_le_two`,
  `Cslib.Crypto.AIROM.SaltedCommitment.negligible_airom_saltedCommitMsgBinding`: message-binding
  bounds via reduction to `SaltedCollision` on `Salt x (M x Rnd)`.
* `Cslib.Crypto.AIROM.SaltedCommitment.isQueryBounded_unsaltedHidingAdversary`,
  `Cslib.Crypto.AIROM.SaltedCommitment.advantage_unsaltedHidingAdversary_ge`,
  `Cslib.Crypto.AIROM.SaltedCommitment.salted_vs_unsalted_hiding_separation`: unsalted fixed-advice
  attack and concrete separation witness.
-/

namespace Cslib.Crypto.AIROM.SaltedCommitment

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Experiments and Query Bounds -/

/-- Adaptive two-stage hiding experiment for `Com(a, m, r) = H(a, (m, r))`: sample a uniform salt
`a`, run `B (a, none)` to obtain an early guess `Sum.inr g` or challenge `Sum.inl (m0, m1, st)`,
sample `r <- $t Rnd`, query `c = H(a, (if b then m1 else m0, r))`, and invoke `B (a, some (st, c))`.
-/
@[expose] public noncomputable def saltedCommitHidingExp {Salt M Rnd Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Rnd] [Nonempty Rnd] (b : Bool)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let resp₁ ← B (a, none)
  match resp₁ with
  | Sum.inr guess => return guess
  | Sum.inl (m₀, m₁, st) =>
    let r ← ProbOracleComp.sample ($ᵗ Rnd)
    let c ← ProbOracleComp.query (a, (if b then m₁ else m₀, r))
    let resp₂ ← B (a, some (st, c))
    match resp₂ with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- Ideal hiding experiment replacing `H(a, (m_b, r))` with an independent uniform `c <- $t Out`. -/
@[expose] public noncomputable def saltedCommitIdealExp {Salt M Rnd Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out]
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let resp₁ ← B (a, none)
  match resp₁ with
  | Sum.inr guess => return guess
  | Sum.inl (_, _, st) =>
    let c ← ProbOracleComp.sample ($ᵗ Out)
    let resp₂ ← B (a, some (st, c))
    match resp₂ with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- The `AI-ROM` hiding game for `saltedCommitHidingExp b`. -/
@[expose] public noncomputable def saltedCommitHidingGame {Salt M Rnd Out State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd] [Fintype Out] [Nonempty Out] {S : ℕ} (b : Bool)
    (A : AIROMAdversary (Salt × (M × Rnd)) Out S
      (Salt × Option (State × Out)) ((M × M × State) ⊕ Bool)) : Game :=
  airomGame (saltedCommitHidingExp b) A

/-- The `AI-ROM` ideal hiding game for `saltedCommitIdealExp`. -/
@[expose] public noncomputable def saltedCommitIdealGame {Salt M Rnd Out State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype Rnd] [DecidableEq Rnd] [Fintype Out] [Nonempty Out] {S : ℕ}
    (A : AIROMAdversary (Salt × (M × Rnd)) Out S
      (Salt × Option (State × Out)) ((M × M × State) ⊕ Bool)) : Game :=
  airomGame saltedCommitIdealExp A

/-- Message-binding experiment for `Com(a, m, r) = H(a, (m, r))`: sample a uniform salt `a`, run
`B a` to obtain two openings `(m, r)` and `(m', r')`, query both commitments under `a`, and accept
iff `m != m'` and the digests match. -/
@[expose] public noncomputable def saltedCommitMsgBindingExp {Salt M Rnd Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq Out]
    (B : Salt → ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × Rnd) × (M × Rnd))) :
    ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ((m, r), (m', r')) ← B a
  let y ← ProbOracleComp.query (a, (m, r))
  let y' ← ProbOracleComp.query (a, (m', r'))
  return decide (m ≠ m' ∧ y = y')

/-- The `AI-ROM` message-binding game for `saltedCommitMsgBindingExp`. -/
@[expose] public noncomputable def saltedCommitMsgBindingGame {Salt M Rnd Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype Rnd] [DecidableEq Rnd] [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ}
    (A : AIROMAdversary (Salt × (M × Rnd)) Out S Salt ((M × Rnd) × (M × Rnd))) : Game :=
  airomGame saltedCommitMsgBindingExp A

private noncomputable def finishGuess {D Out α : Type}
    (p : ProbOracleComp (fun _ : D => Out) (α ⊕ Bool)) : ProbOracleComp (fun _ : D => Out) Bool :=
  p >>= fun resp => match resp with | Sum.inr g => pure g | Sum.inl _ => pure false

private noncomputable def hidingTailReal {Salt M Rnd Out State : Type}
    [Fintype Rnd] [Nonempty Rnd] (b : Bool) (a : Salt)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool)) :
    ((M × M × State) ⊕ Bool) → ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool
  | Sum.inr guess => pure guess
  | Sum.inl (m₀, m₁, st) => do
    let r ← ProbOracleComp.sample ($ᵗ Rnd)
    let c ← ProbOracleComp.query (a, (if b then m₁ else m₀, r))
    finishGuess (B (a, some (st, c)))

private noncomputable def hidingTailIdeal {Salt M Rnd Out State : Type}
    [Fintype Out] [Nonempty Out] (a : Salt)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool)) :
    ((M × M × State) ⊕ Bool) → ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool
  | Sum.inr guess => pure guess
  | Sum.inl (_, _, st) => do
    let c ← ProbOracleComp.sample ($ᵗ Out)
    finishGuess (B (a, some (st, c)))

private theorem hidingExp_eq_tail {Salt M Rnd Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Rnd] [Nonempty Rnd] (b : Bool)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool)) :
    saltedCommitHidingExp b B =
      ProbOracleComp.sample ($ᵗ Salt) >>= fun a => B (a, none) >>= hidingTailReal b a B := by
  unfold saltedCommitHidingExp
  refine congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun resp => ?_))
  cases resp with
  | inr _ => rfl
  | inl p =>
    rcases p with ⟨m₀, m₁, st⟩
    dsimp only [hidingTailReal, finishGuess]
    refine congrArg (_ >>= ·) (funext fun r => congrArg (_ >>= ·) (funext fun c =>
      congrArg (_ >>= ·) (funext fun resp₂ => by cases resp₂ <;> rfl)))

private theorem idealExp_eq_tail {Salt M Rnd Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out]
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool)) :
    saltedCommitIdealExp B =
      ProbOracleComp.sample ($ᵗ Salt) >>= fun a => B (a, none) >>= hidingTailIdeal a B := by
  unfold saltedCommitIdealExp
  refine congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun resp => ?_))
  cases resp with
  | inr _ => rfl
  | inl p =>
    rcases p with ⟨_, _, st⟩
    dsimp only [hidingTailIdeal, finishGuess]
    refine congrArg (_ >>= ·) (funext fun c =>
      congrArg (_ >>= ·) (funext fun resp₂ => by cases resp₂ <;> rfl))

private theorem isQueryBounded_finishGuess {D Out α : Type} {T : ℕ}
    {p : ProbOracleComp (fun _ : D => Out) (α ⊕ Bool)} (hp : p.IsQueryBounded T) :
    (finishGuess p).IsQueryBounded T :=
  (hp.bind fun resp => by cases resp <;> exact .pure _ 0).mono (by omega)

/-- `saltedCommitHidingExp b` lifts a per-stage `T`-query adversary to a `(2 * T + 1)`-query
experiment. -/
public theorem isQueryBounded_saltedCommitHidingExp {Salt M Rnd Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Rnd] [Nonempty Rnd] {T : ℕ} (b : Bool)
    {B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCommitHidingExp b B).IsQueryBounded (2 * T + 1) := by
  rw [hidingExp_eq_tail]
  have hstep : ∀ a : Salt, (B (a, none) >>= hidingTailReal b a B).IsQueryBounded (2 * T + 1) :=
    fun a => ((hB (a, none)).bind (m := 1 + T) fun resp₁ => by
      cases resp₁ with
      | inr g => exact .pure g (1 + T)
      | inl p =>
        exact ((IsQueryBounded.sample ($ᵗ Rnd)).bind fun r =>
          (IsQueryBounded.query (a, (if b then p.2.1 else p.1, r))).bind fun c =>
            isQueryBounded_finishGuess (hB (a, some (p.2.2, c)))).mono (by omega)).mono (by omega)
  simpa only [zero_add] using (IsQueryBounded.sample ($ᵗ Salt)).bind hstep

/-- `saltedCommitIdealExp` lifts a per-stage `T`-query adversary to a `(2 * T)`-query
experiment. -/
public theorem isQueryBounded_saltedCommitIdealExp {Salt M Rnd Out State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] {T : ℕ}
    {B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCommitIdealExp B).IsQueryBounded (2 * T) := by
  rw [idealExp_eq_tail]
  have hstep : ∀ a : Salt, (B (a, none) >>= hidingTailIdeal a B).IsQueryBounded (2 * T) :=
    fun a => ((hB (a, none)).bind (m := T) fun resp₁ => by
      cases resp₁ with
      | inr g => exact .pure g T
      | inl p =>
        exact ((IsQueryBounded.sample ($ᵗ Out)).bind fun c =>
          isQueryBounded_finishGuess (hB (a, some (p.2.2, c)))).mono (by omega)).mono (by omega)
  simpa only [zero_add] using (IsQueryBounded.sample ($ᵗ Salt)).bind hstep

/-- `saltedCommitMsgBindingExp` adds two oracle queries to a `T`-query adversary. -/
public theorem isQueryBounded_saltedCommitMsgBindingExp {Salt M Rnd Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq Out] {T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × Rnd) × (M × Rnd))}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedCommitMsgBindingExp B).IsQueryBounded (T + 2) := by
  unfold saltedCommitMsgBindingExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun _ => (IsQueryBounded.query _).bind fun _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-! ### Private Cylinder-Level Hiding Lemmas -/

section HidingHelpers

variable {Salt M Rnd Out State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]
  [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
  [Fintype Out] [Nonempty Out] [DecidableEq Out]

private theorem cylinderAcc_sample_uniform {D R α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Fintype α] [Nonempty α]
    (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (cont : α → ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (ProbOracleComp.sample ($ᵗ α) >>= cont) =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, cylinderAcc μ J z (cont a) := by
  unfold cylinderAcc
  rw [Finset.mul_sum]
  trans ∑ H : D → R, ∑ a : α, (Fintype.card α : ℝ)⁻¹ * if ∀ x ∈ J, H x = z x then
      (μ H).toReal * Pr[(cont a).run fun x => pure (H x)] else 0
  · refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hJ : ∀ x ∈ J, H x = z x
    · simp only [ite_eq_left hJ, run_bind, run_sample, ProbComp.probability_bind,
        ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [hJ]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

private theorem abs_sub_le_of_mem_Icc {x y B : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B)
    (hy0 : 0 ≤ y) (hyB : y ≤ B) : |x - y| ≤ B :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_cylinderAcc_insert_self_le {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle D R P) {J : Finset D} (hJI : Disjoint J O.fixed)
    (z : D → R) {x : D} (hxI : x ∉ O.fixed) (hxJ : x ∉ J) (c : R)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    |cylinderAcc O.toPMF (insert x J) (Function.update z x c) p -
      (Fintype.card R : ℝ)⁻¹ * cylinderAcc O.toPMF J z p| ≤
      1 / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hJI' := Finset.disjoint_insert_left.mpr ⟨hxI, hJI⟩
  have h1 := (cylinderAcc_le_cylinder O.toPMF (insert x J) (Function.update z x c) p).trans_eq
    (by rw [O.toPMF_cylinder_toReal hJI', Finset.card_insert_of_notMem hxJ])
  have h2 := (mul_le_mul_of_nonneg_left (cylinderAcc_le_cylinder O.toPMF J z p)
    (inv_nonneg.mpr hR.le)).trans_eq (by
      rw [O.toPMF_cylinder_toReal hJI, one_div, ← mul_inv, ← pow_succ', ← one_div])
  exact abs_sub_le_of_mem_Icc (cylinderAcc_nonneg _ _ _ _) h1
    (mul_nonneg (inv_nonneg.mpr hR.le) (cylinderAcc_nonneg _ _ _ _)) h2

private theorem sum_abs_cylinderAcc_insert_erase_le {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (μ : PMF (D → R)) (T I : Finset D) {J : Finset D} {x : D} (hxJ : x ∉ J)
    (z : D → R) (c : R) (cont : R → ProbOracleComp (fun _ : D => R) Bool) :
    ∑ u ∈ (T.filter fun u => u ∉ J ∧ u ∉ I).erase x,
      |cylinderAcc μ (insert u J) (Function.update z u c) (OracleComp.query (Sum.inr x) >>= cont) -
        (Fintype.card R : ℝ)⁻¹ * cylinderAcc μ J z (OracleComp.query (Sum.inr x) >>= cont)| ≤
      ∑ y : R, ∑ u ∈ T.filter fun u => u ∉ insert x J ∧ u ∉ I,
        |cylinderAcc μ (insert u (insert x J))
            (Function.update (Function.update z x y) u c) (cont y) -
          (Fintype.card R : ℝ)⁻¹ *
            cylinderAcc μ (insert x J) (Function.update z x y) (cont y)| := by
  rw [show (T.filter fun u => u ∉ J ∧ u ∉ I).erase x =
      T.filter fun u => u ∉ insert x J ∧ u ∉ I from Finset.ext fun u => by
    simp [Finset.mem_insert, not_or, and_assoc, and_left_comm]]
  refine (Finset.sum_le_sum fun u hu => ?_).trans Finset.sum_comm.le
  have hux := ne_of_mem_of_not_mem (Finset.mem_insert_self x J) (Finset.mem_filter.mp hu).2.1
  rw [cylinderAcc_split_coord μ _ (by simp [hux, hxJ]), cylinderAcc_split_coord μ z hxJ,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ => by
    rw [Finset.insert_comm x u J, Function.update_comm hux.symm c y z])

private theorem abs_cylinderAcc_insert_inl_le {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (μ : PMF (D → R)) (J : Finset D) (z : D → R) (u : D) (c : R) (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : D => R) Bool) :
    |cylinderAcc μ (insert u J) (Function.update z u c) (OracleComp.query (Sum.inl d) >>= cont) -
      (Fintype.card R : ℝ)⁻¹ * cylinderAcc μ J z (OracleComp.query (Sum.inl d) >>= cont)| ≤
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (d + 1),
        |cylinderAcc μ (insert u J) (Function.update z u c) (cont i) -
          (Fintype.card R : ℝ)⁻¹ * cylinderAcc μ J z (cont i)| := by
  rw [cylinderAcc_query_inl, cylinderAcc_query_inl, mul_left_comm (Fintype.card R : ℝ)⁻¹,
    Finset.mul_sum (s := Finset.univ) (a := (Fintype.card R : ℝ)⁻¹), ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem sum_abs_cylinderAcc_insert_sub_le {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle D R P) (T : Finset D) (c : R)
    {prog : ProbOracleComp (fun _ : D => R) Bool} {k : ℕ} (hp : prog.IsQueryBounded k) :
    ∀ (J : Finset D), Disjoint J O.fixed → ∀ (z : D → R),
      ∑ u ∈ T.filter (fun u => u ∉ J ∧ u ∉ O.fixed),
        |cylinderAcc O.toPMF (insert u J) (Function.update z u c) prog -
          (Fintype.card R : ℝ)⁻¹ * cylinderAcc O.toPMF J z prog| ≤
        (k : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  induction hp with
  | pure b n =>
    intro J hJI z
    cases b
    · simp [cylinderAcc_pure_false, div_nonneg]
    · refine (Finset.sum_eq_zero fun u hu => ?_).trans_le (by positivity)
      have hu2 := (Finset.mem_filter.mp hu).2
      rw [cylinderAcc_pure_true, cylinderAcc_pure_true,
        O.toPMF_cylinder_toReal (Finset.disjoint_insert_left.mpr ⟨hu2.2, hJI⟩),
        O.toPMF_cylinder_toReal hJI, Finset.card_insert_of_notMem hu2.1, pow_succ,
        one_div, one_div, mul_inv, mul_comm (Fintype.card R : ℝ)⁻¹, sub_self, abs_zero]
  | liftBind q cont n _ ih =>
    intro J hJI z
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      refine (Finset.sum_le_sum fun u _ =>
        abs_cylinderAcc_insert_inl_le O.toPMF J z u c d cont).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i J hJI z)
        (by positivity)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)])
    | inr x =>
      simp only [Sum.elim_inr]
      by_cases hxI : x ∈ O.fixed
      · refine (Finset.sum_congr rfl fun u _ => ?_).trans_le ((ih (O.vals x) J hJI z).trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr n.le_succ) (by positivity)))
        simp only [cylinderAcc_query_inr_fixed O.toPMF _ _
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hxI]
      · by_cases hxJ : x ∈ J
        · refine (Finset.sum_congr rfl fun u hu => ?_).trans_le ((ih (z x) J hJI z).trans
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr n.le_succ) (by positivity)))
          rw [cylinderAcc_query_inr_mem O.toPMF _ (Finset.mem_insert_of_mem hxJ),
            cylinderAcc_query_inr_mem O.toPMF _ hxJ,
            Function.update_of_ne (ne_of_mem_of_not_mem hxJ (Finset.mem_filter.mp hu).2.1)]
        · set S := T.filter fun u => u ∉ J ∧ u ∉ O.fixed
          have hrest : ∑ u ∈ S.erase x, |cylinderAcc O.toPMF (insert u J) (Function.update z u c)
              (OracleComp.query (Sum.inr x) >>= cont) - (Fintype.card R : ℝ)⁻¹ *
              cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr x) >>= cont)| ≤
              (n : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) :=
            ((sum_abs_cylinderAcc_insert_erase_le O.toPMF T O.fixed hxJ z c cont).trans
              (Finset.sum_le_sum fun y _ => ih y (insert x J)
                (Finset.disjoint_insert_left.mpr ⟨hxI, hJI⟩) _)).trans_eq (by rw [Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, Finset.card_insert_of_notMem hxJ, pow_succ,
              mul_comm (_ ^ _), ← mul_div_assoc, mul_div_mul_left _ _ hR.ne'])
          by_cases hxS : x ∈ S
          · rw [← Finset.add_sum_erase S _ hxS]
            exact (add_le_add (abs_cylinderAcc_insert_self_le O hJI z hxI hxJ c _) hrest).trans_eq
              (by rw [← add_div, Nat.cast_add, Nat.cast_one, add_comm 1])
          · rw [Finset.erase_eq_of_notMem hxS] at hrest
            exact hrest.trans
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr n.le_succ) (by positivity))

omit [Nonempty Salt] [Nonempty Rnd] in
private theorem sum_abs_stage2Real_sub_ideal_le {P T : ℕ}
    (O : BitFixingOracle (Salt × (M × Rnd)) Out P) (a : Salt) (m : M)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) (st : State)
    {J : Finset (Salt × (M × Rnd))} (hJI : Disjoint J O.fixed) (z : Salt × (M × Rnd) → Out) :
    let S := Finset.univ.filter fun r : Rnd => (a, (m, r)) ∉ J ∧ (a, (m, r)) ∉ O.fixed
    ∑ r ∈ S,
      |cylinderAcc O.toPMF J z
          (ProbOracleComp.query (a, (m, r)) >>= fun c => finishGuess (B (a, some (st, c)))) -
        cylinderAcc O.toPMF J z
          (ProbOracleComp.sample ($ᵗ Out) >>= fun c => finishGuess (B (a, some (st, c))))| ≤
      (T : ℝ) / (Fintype.card Out : ℝ) ^ J.card := by
  intro S
  have hOut : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  let domT := Finset.univ.image fun r : Rnd => (a, (m, r))
  have himg : domT.filter (fun u => u ∉ J ∧ u ∉ O.fixed) = S.image fun r : Rnd => (a, (m, r)) :=
    Finset.ext fun u => by
      simp only [domT, S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨r, hr⟩, h⟩ => ⟨r, hr ▸ h, hr⟩, fun ⟨r, h, hr⟩ => ⟨⟨r, hr⟩, hr ▸ h⟩⟩
  calc _ ≤ ∑ r ∈ S, ∑ c : Out,
        |cylinderAcc O.toPMF (insert (a, (m, r)) J) (Function.update z (a, (m, r)) c)
            (finishGuess (B (a, some (st, c)))) -
          (Fintype.card Out : ℝ)⁻¹ *
            cylinderAcc O.toPMF J z (finishGuess (B (a, some (st, c))))| := by
        refine Finset.sum_le_sum fun r hr => ?_
        change |cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr (a, (m, r))) >>= _) - _| ≤ _
        rw [cylinderAcc_split_coord O.toPMF z (Finset.mem_filter.mp hr).2.1,
          cylinderAcc_sample_uniform, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c : Out, ∑ u ∈ domT.filter (fun u => u ∉ J ∧ u ∉ O.fixed),
        |cylinderAcc O.toPMF (insert u J) (Function.update z u c)
            (finishGuess (B (a, some (st, c)))) -
          (Fintype.card Out : ℝ)⁻¹ *
            cylinderAcc O.toPMF J z (finishGuess (B (a, some (st, c))))| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [himg, Finset.sum_image]
        intro r₁ _ r₂ _ h
        exact (Prod.mk.inj (Prod.mk.inj h).2).2
    _ ≤ ∑ _c : Out, (T : ℝ) / (Fintype.card Out : ℝ) ^ (J.card + 1) :=
        Finset.sum_le_sum fun c _ =>
          sum_abs_cylinderAcc_insert_sub_le O domT c (isQueryBounded_finishGuess (hB _)) J hJI z
    _ = (T : ℝ) / (Fintype.card Out : ℝ) ^ J.card := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
        field_simp [hOut.ne']

omit [Fintype Salt] [Nonempty Salt] [Fintype M] [Nonempty Rnd] [Fintype Out] [Nonempty Out]
  [DecidableEq Out] in
private theorem card_bad_rnd_le {P : ℕ} (O : BitFixingOracle (Salt × (M × Rnd)) Out P)
    (a : Salt) (J : Finset (Salt × (M × Rnd))) (m₀ m₁ : M) :
    (Finset.univ.filter fun r : Rnd =>
        (a, (m₀, r)) ∈ J ∪ O.fixed ∨ (a, (m₁, r)) ∈ J ∪ O.fixed).card ≤
      J.card + (O.fixed.filter fun u => u.1 = a).card := by
  have hsub (A : Finset (Salt × (M × Rnd))) :
      (Finset.univ.filter fun r : Rnd => (a, (m₀, r)) ∈ A ∨ (a, (m₁, r)) ∈ A).card ≤
        (A.filter fun u => u.1 = a).card := by
    let A' := A.filter fun u => u.1 = a ∧ (u.2.1 = m₀ ∨ u.2.1 = m₁)
    refine (Finset.card_le_card (t := A'.image fun u => u.2.2) fun r hr => ?_).trans
      (Finset.card_image_le.trans (Finset.card_le_card fun _ hu => ?_))
    · rcases (Finset.mem_filter.mp hr).2 with h | h
      · exact Finset.mem_image.mpr ⟨(a, (m₀, r)), Finset.mem_filter.mpr ⟨h, rfl, Or.inl rfl⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(a, (m₁, r)), Finset.mem_filter.mpr ⟨h, rfl, Or.inr rfl⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
  have hcov : (Finset.univ.filter fun r : Rnd =>
        (a, (m₀, r)) ∈ J ∪ O.fixed ∨ (a, (m₁, r)) ∈ J ∪ O.fixed) ⊆
      (Finset.univ.filter fun r : Rnd => (a, (m₀, r)) ∈ J ∨ (a, (m₁, r)) ∈ J) ∪
      (Finset.univ.filter fun r : Rnd => (a, (m₀, r)) ∈ O.fixed ∨ (a, (m₁, r)) ∈ O.fixed) := by
    intro r hr
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    tauto
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
    (add_le_add ((hsub J).trans (Finset.card_filter_le _ _)) (hsub O.fixed)))

omit [Nonempty Salt] [Nonempty Rnd] in
private theorem sum_abs_bad_rnd_le {P : ℕ} (O : BitFixingOracle (Salt × (M × Rnd)) Out P)
    {J : Finset (Salt × (M × Rnd))} (hJI : Disjoint J O.fixed) (z : Salt × (M × Rnd) → Out)
    (T : Finset Rnd) (p₁ p₂ : Rnd → ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool) :
    ∑ r ∈ T, |cylinderAcc O.toPMF J z (p₁ r) - cylinderAcc O.toPMF J z (p₂ r)| ≤
      (T.card : ℝ) * (1 / (Fintype.card Out : ℝ) ^ J.card) :=
  (Finset.sum_le_sum fun r _ => abs_sub_le_of_mem_Icc (cylinderAcc_nonneg _ _ _ _)
    (by simpa only [O.toPMF_cylinder_toReal hJI] using cylinderAcc_le_cylinder O.toPMF J z _)
    (cylinderAcc_nonneg _ _ _ _)
    (by simpa only [O.toPMF_cylinder_toReal hJI] using
      cylinderAcc_le_cylinder O.toPMF J z _)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

omit [Nonempty Salt] in
private theorem abs_avg_tail_le {P : ℕ} (O : BitFixingOracle (Salt × (M × Rnd)) Out P)
    (a : Salt) {J : Finset (Salt × (M × Rnd))} (hJI : Disjoint J O.fixed)
    (z : Salt × (M × Rnd) → Out) (p₁ p₂ : ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool)
    (q₁ q₂ : Rnd → ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool)
    (B : Finset Rnd) (k : ℕ)
    (havg : cylinderAcc O.toPMF J z p₁ - cylinderAcc O.toPMF J z p₂ =
      (Fintype.card Rnd : ℝ)⁻¹ * ∑ r : Rnd,
        (cylinderAcc O.toPMF J z (q₁ r) - cylinderAcc O.toPMF J z (q₂ r)))
    (hBcard : B.card ≤ J.card + (O.fixed.filter fun u => u.1 = a).card)
    (hgood : ∑ r ∈ Bᶜ, |cylinderAcc O.toPMF J z (q₁ r) - cylinderAcc O.toPMF J z (q₂ r)| ≤
      (k : ℝ) / (Fintype.card Out : ℝ) ^ J.card) :
    |cylinderAcc O.toPMF J z p₁ - cylinderAcc O.toPMF J z p₂| ≤
      (((J.card + ((O.fixed.filter fun u => u.1 = a).card + k) : ℕ) : ℝ) /
        (Fintype.card Rnd : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  have hRnd : (0 : ℝ) < Fintype.card Rnd := by exact_mod_cast Fintype.card_pos (α := Rnd)
  have hsum := (Finset.sum_add_sum_compl B
    (fun r => |cylinderAcc O.toPMF J z (q₁ r) - cylinderAcc O.toPMF J z (q₂ r)|)).symm.trans_le
    (add_le_add (sum_abs_bad_rnd_le O hJI z B q₁ q₂) hgood)
  rw [havg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hRnd.le)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum)
    (inv_nonneg.mpr hRnd.le)).trans ?_
  rw [div_mul_eq_mul_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hRnd.le
  calc (B.card : ℝ) * (1 / (Fintype.card Out : ℝ) ^ J.card) +
          (k : ℝ) / (Fintype.card Out : ℝ) ^ J.card
      = ((B.card : ℝ) + (k : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) := by ring
    _ ≤ _ := by
        gcongr
        exact_mod_cast (Nat.add_le_add_right hBcard k).trans_eq (Nat.add_assoc _ _ _)

omit [Nonempty Salt] in
private theorem abs_cylinderAcc_tail_real_ideal_le {P T : ℕ}
    (O : BitFixingOracle (Salt × (M × Rnd)) Out P) (b : Bool) (a : Salt)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) (v : (M × M × State) ⊕ Bool)
    {J : Finset (Salt × (M × Rnd))} (hJI : Disjoint J O.fixed) (z : Salt × (M × Rnd) → Out) :
    |cylinderAcc O.toPMF J z (hidingTailReal b a B v) -
      cylinderAcc O.toPMF J z (hidingTailIdeal a B v)| ≤
      (((J.card + ((O.fixed.filter fun u => u.1 = a).card + T) : ℕ) : ℝ) /
        (Fintype.card Rnd : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  cases v with
  | inr _ =>
    simp only [hidingTailReal, hidingTailIdeal, sub_self, abs_zero]
    positivity
  | inl p =>
    rcases p with ⟨m₀, m₁, st⟩
    let m := if b then m₁ else m₀
    let realR (r : Rnd) := ProbOracleComp.query (a, (m, r)) >>= fun c =>
      finishGuess (B (a, some (st, c)))
    let ideal := ProbOracleComp.sample ($ᵗ Out) >>= fun c => finishGuess (B (a, some (st, c)))
    let S := Finset.univ.filter fun r : Rnd => (a, (m, r)) ∉ J ∧ (a, (m, r)) ∉ O.fixed
    have hRnd : (0 : ℝ) < Fintype.card Rnd := by exact_mod_cast Fintype.card_pos (α := Rnd)
    refine abs_avg_tail_le O a hJI z _ _ realR (fun _ => ideal) Sᶜ T ?_ ?_ ?_
    · have hid : cylinderAcc O.toPMF J z ideal = (Fintype.card Rnd : ℝ)⁻¹ * ∑ _r : Rnd,
          cylinderAcc O.toPMF J z ideal := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hRnd.ne', one_mul]
      change cylinderAcc O.toPMF J z (ProbOracleComp.sample ($ᵗ Rnd) >>= fun r => realR r) -
        cylinderAcc O.toPMF J z ideal = _
      rw [cylinderAcc_sample_uniform]
      conv_lhs => rw [hid]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    · exact (Finset.card_le_card (t := Finset.univ.filter fun r : Rnd =>
        (a, (m, r)) ∈ J ∪ O.fixed ∨ (a, (m, r)) ∈ J ∪ O.fixed) fun r hr => by
          simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union] at hr ⊢
          tauto).trans (card_bad_rnd_le O a J m m)
    · rw [compl_compl]
      exact sum_abs_stage2Real_sub_ideal_le O a m B hB st hJI z

omit [Nonempty Salt] in
private theorem abs_cylinderAcc_tail_lr_le {P T : ℕ}
    (O : BitFixingOracle (Salt × (M × Rnd)) Out P) (a : Salt)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) (v : (M × M × State) ⊕ Bool)
    {J : Finset (Salt × (M × Rnd))} (hJI : Disjoint J O.fixed) (z : Salt × (M × Rnd) → Out) :
    |cylinderAcc O.toPMF J z (hidingTailReal false a B v) -
      cylinderAcc O.toPMF J z (hidingTailReal true a B v)| ≤
      (((J.card + ((O.fixed.filter fun u => u.1 = a).card + 2 * T) : ℕ) : ℝ) /
        (Fintype.card Rnd : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  cases v with
  | inr _ =>
    simp only [hidingTailReal, sub_self, abs_zero]
    positivity
  | inl p =>
    rcases p with ⟨m₀, m₁, st⟩
    let realR (m : M) (r : Rnd) := ProbOracleComp.query (a, (m, r)) >>= fun c =>
      finishGuess (B (a, some (st, c)))
    let ideal := ProbOracleComp.sample ($ᵗ Out) >>= fun c => finishGuess (B (a, some (st, c)))
    let Bad := Finset.univ.filter fun r : Rnd =>
      (a, (m₀, r)) ∈ J ∪ O.fixed ∨ (a, (m₁, r)) ∈ J ∪ O.fixed
    let f (p₁ p₂ : ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool) :=
      |cylinderAcc O.toPMF J z p₁ - cylinderAcc O.toPMF J z p₂|
    refine abs_avg_tail_le O a hJI z _ _ (realR m₀) (realR m₁) Bad (2 * T) ?_
      (card_bad_rnd_le O a J m₀ m₁) ?_
    · simp only [hidingTailReal, Bool.false_eq_true, ↓reduceIte, cylinderAcc_sample_uniform,
        ← mul_sub, ← Finset.sum_sub_distrib, realR]
    · have hsub (m : M) (hm : ∀ r ∈ Badᶜ, (a, (m, r)) ∉ J ∧ (a, (m, r)) ∉ O.fixed) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm r hr⟩) fun _ _ _ => abs_nonneg _).trans
          (sum_abs_stage2Real_sub_ideal_le O a m B hB st hJI z)
      have hmem_not (m : M) (hm : ∀ r, (a, (m, r)) ∈ J ∪ O.fixed →
          (a, (m₀, r)) ∈ J ∪ O.fixed ∨ (a, (m₁, r)) ∈ J ∪ O.fixed) :
          ∀ r ∈ Badᶜ, (a, (m, r)) ∉ J ∧ (a, (m, r)) ∉ O.fixed := fun r hr => by
        simp only [Bad, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨fun h => hr (hm r (Finset.mem_union_left _ h)),
          fun h => hr (hm r (Finset.mem_union_right _ h))⟩
      have htri : ∑ r ∈ Badᶜ, f (realR m₀ r) (realR m₁ r) ≤
          ∑ r ∈ Badᶜ, (f (realR m₀ r) ideal + f (realR m₁ r) ideal) :=
        Finset.sum_le_sum fun r _ => by
          dsimp only [f]
          rw [show cylinderAcc O.toPMF J z (realR m₀ r) - cylinderAcc O.toPMF J z (realR m₁ r) =
            (cylinderAcc O.toPMF J z (realR m₀ r) - cylinderAcc O.toPMF J z ideal) -
            (cylinderAcc O.toPMF J z (realR m₁ r) - cylinderAcc O.toPMF J z ideal) by ring]
          exact abs_sub _ _
      refine htri.trans ?_
      rw [Finset.sum_add_distrib, Nat.cast_mul, Nat.cast_two]
      exact (add_le_add (hsub m₀ (hmem_not m₀ fun _ => Or.inl))
        (hsub m₁ (hmem_not m₁ fun _ => Or.inr))).trans_eq (by ring)

private theorem abs_cylinderAcc_bind_sub_le {D R α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {P c₀ : ℕ} {denom : ℝ} (hdenom : 0 ≤ denom) (O : BitFixingOracle D R P)
    (f₁ f₂ : α → ProbOracleComp (fun _ : D => R) Bool)
    {p : ProbOracleComp (fun _ : D => R) α} {k : ℕ} (hp : p.IsQueryBounded k)
    (hbase : ∀ (v : α) (J : Finset D), Disjoint J O.fixed → ∀ z,
      |cylinderAcc O.toPMF J z (f₁ v) - cylinderAcc O.toPMF J z (f₂ v)| ≤
        ((J.card + c₀ : ℕ) : ℝ) / denom * (1 / (Fintype.card R : ℝ) ^ J.card)) :
    ∀ (J : Finset D), Disjoint J O.fixed → ∀ z,
      |cylinderAcc O.toPMF J z (p >>= f₁) - cylinderAcc O.toPMF J z (p >>= f₂)| ≤
        ((J.card + k + c₀ : ℕ) : ℝ) / denom * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  induction hp with
  | pure v n =>
    intro J hJI z
    simp only [pure_bind]
    refine (hbase v J hJI z).trans ?_
    gcongr
    omega
  | liftBind q cont n _ ih =>
    intro J hJI z
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      change |cylinderAcc O.toPMF J z (OracleComp.query (Sum.inl d) >>= fun i => cont i >>= f₁) -
        cylinderAcc O.toPMF J z (OracleComp.query (Sum.inl d) >>= fun i => cont i >>= f₂)| ≤ _
      rw [cylinderAcc_query_inl, cylinderAcc_query_inl, ← mul_sub, ← Finset.sum_sub_distrib,
        abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ih i J hJI z)) (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul])
    | inr x =>
      simp only [Sum.elim_inr]
      have hsup := fun H hH => (O.mem_support_toPMF_iff H).mp hH
      change |cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr x) >>= fun r => cont r >>= f₁) -
        cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr x) >>= fun r => cont r >>= f₂)| ≤ _
      by_cases hxI : x ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF _ _ hsup hxI,
          cylinderAcc_query_inr_fixed O.toPMF _ _ hsup hxI]
        refine (ih (O.vals x) J hJI z).trans ?_
        gcongr
        omega
      · by_cases hxJ : x ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF _ hxJ, cylinderAcc_query_inr_mem O.toPMF _ hxJ]
          refine (ih (z x) J hJI z).trans ?_
          gcongr
          omega
        · have hJI' : Disjoint (insert x J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hxI, hJI⟩
          rw [cylinderAcc_split_coord O.toPMF z hxJ, cylinderAcc_split_coord O.toPMF z hxJ,
            ← Finset.sum_sub_distrib]
          exact ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun y _ => ih y (insert x J) hJI' (Function.update z x y))).trans_eq
            (by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                Finset.card_insert_of_notMem hxJ, show J.card + 1 + n + c₀ = J.card + (n + 1) + c₀
                  by omega, pow_succ]
              field_simp [hR.ne'])

omit [Nonempty Rnd] [DecidableEq Out] in
private theorem bfrom_avg_advantage_le {P c : ℕ}
    (O : BitFixingOracle (Salt × (M × Rnd)) Out P)
    (e₀ e₁ : (Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool)) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool)
    (t₀ t₁ : Salt → ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) Bool)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool))
    (h0 : e₀ B = ProbOracleComp.sample ($ᵗ Salt) >>= t₀)
    (h1 : e₁ B = ProbOracleComp.sample ($ᵗ Salt) >>= t₁)
    (hstep : ∀ a : Salt, |Pr[evalAgainstOracle O.toPMF (t₀ a)] -
        Pr[evalAgainstOracle O.toPMF (t₁ a)]| ≤
      (((O.fixed.filter fun u => u.1 = a).card + c : ℕ) : ℝ) / (Fintype.card Rnd : ℝ)) :
    (Game.advantage (bfromGame O e₀ B) (bfromGame O e₁ B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        (c : ℝ) / (Fintype.card Rnd : ℝ) := by
  classical
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hsum_fixed : ∑ a : Salt, (O.fixed.filter fun u => u.1 = a).card ≤ P :=
    (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) fun _ _ => Finset.mem_univ _).symm.trans_le
      O.card_le
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, bfromGame, bfromGame,
    ← cylinderAcc_empty O.toPMF O.vals, ← cylinderAcc_empty O.toPMF O.vals, h0, h1,
    cylinderAcc_sample_uniform, cylinderAcc_sample_uniform, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hSalt.le)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => by simpa only [cylinderAcc_empty] using hstep a))
    (inv_nonneg.mpr hSalt.le)).trans ?_
  simp_rw [Nat.cast_add, add_div]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, inv_mul_eq_div, div_div, inv_mul_cancel_left₀ hSalt.ne',
    mul_comm (Fintype.card Rnd : ℝ) (Fintype.card Salt : ℝ)]
  gcongr
  exact_mod_cast hsum_fixed

end HidingHelpers

/-! ### Main `BF-ROM` and `AI-ROM` Hiding Bounds -/

section HidingBounds

variable {Salt M Rnd Out State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
  [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd] [Fintype Out] [Nonempty Out]

/-- **BF-ROM Real-vs-Random Salted Commitment Hiding Bound.** Against any `P`-bit-fixing oracle `O`
on `Salt x (M x Rnd) -> Out`, every adaptive `T`-query-per-stage adversary distinguishes
`saltedCommitHidingExp b` from `saltedCommitIdealExp` with advantage at most
`P / (|Salt| * |Rnd|) + (2 * T) / |Rnd|`, independent of `|Out|`. -/
public theorem bfrom_saltedCommitHiding_ideal_le {P T : ℕ} (b : Bool)
    (O : BitFixingOracle (Salt × (M × Rnd)) Out P)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCommitHidingExp b) B)
      (bfromGame O saltedCommitIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Rnd : ℝ) := by
  classical
  exact bfrom_avg_advantage_le O (saltedCommitHidingExp b) saltedCommitIdealExp
    (fun a => B (a, none) >>= hidingTailReal b a B)
    (fun a => B (a, none) >>= hidingTailIdeal a B) B
    (hidingExp_eq_tail b B) (idealExp_eq_tail B) fun a => by
      have h := abs_cylinderAcc_bind_sub_le (denom := (Fintype.card Rnd : ℝ)) (by positivity) O
        (hidingTailReal b a B) (hidingTailIdeal a B) (hB (a, none))
        (fun v J hJI z => abs_cylinderAcc_tail_real_ideal_le O b a B hB v hJI z)
        ∅ (Finset.disjoint_empty_left _) O.vals
      rw [cylinderAcc_empty, cylinderAcc_empty, Finset.card_empty, zero_add, pow_zero, div_one,
        mul_one] at h
      refine h.trans_eq ?_
      congr 1
      push_cast
      ring

/-- **BF-ROM Left-vs-Right Salted Commitment Hiding Bound.** Against any `P`-bit-fixing oracle `O`
on `Salt x (M x Rnd) -> Out`, every adaptive `T`-query-per-stage adversary distinguishes
`saltedCommitHidingExp false` from `saltedCommitHidingExp true` with advantage at most
`P / (|Salt| * |Rnd|) + (3 * T) / |Rnd|`, independent of `|Out|`. -/
public theorem bfrom_saltedCommitHiding_le {P T : ℕ}
    (O : BitFixingOracle (Salt × (M × Rnd)) Out P)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCommitHidingExp false) B)
      (bfromGame O (saltedCommitHidingExp true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        ((3 * T : ℕ) : ℝ) / (Fintype.card Rnd : ℝ) := by
  classical
  exact bfrom_avg_advantage_le O (saltedCommitHidingExp false) (saltedCommitHidingExp true)
    (fun a => B (a, none) >>= hidingTailReal false a B)
    (fun a => B (a, none) >>= hidingTailReal true a B) B
    (hidingExp_eq_tail false B) (hidingExp_eq_tail true B) fun a => by
      have h := abs_cylinderAcc_bind_sub_le (denom := (Fintype.card Rnd : ℝ)) (by positivity) O
        (hidingTailReal false a B) (hidingTailReal true a B) (hB (a, none))
        (fun v J hJI z => abs_cylinderAcc_tail_lr_le O a B hB v hJI z)
        ∅ (Finset.disjoint_empty_left _) O.vals
      rw [cylinderAcc_empty, cylinderAcc_empty, Finset.card_empty, zero_add, pow_zero, div_one,
        mul_one] at h
      refine h.trans_eq ?_
      congr 1
      push_cast
      ring

/-- **AI-ROM Real-vs-Random Salted Commitment Hiding Bound.** Lifts
`bfrom_saltedCommitHiding_ideal_le` to `(S, T)`-`AI-ROM` adversaries via
`airom_to_bfrom_distinguish_of_le`. -/
public theorem airom_saltedCommitHiding_ideal_le {S T P : ℕ} (b : Bool)
    (A : AIROMAdversary (Salt × (M × Rnd)) Out S
      (Salt × Option (State × Out)) ((M × M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCommitHidingGame b A) (saltedCommitIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Rnd : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedCommitHidingExp b) saltedCommitIdealExp
    (fun _ hB => isQueryBounded_saltedCommitHidingExp b hB)
    (fun _ hB => (isQueryBounded_saltedCommitIdealExp hB).mono (by omega))
    A hA hP hslack fun O σ =>
      bfrom_saltedCommitHiding_ideal_le b O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Left-vs-Right Salted Commitment Hiding Bound.** Lifts `bfrom_saltedCommitHiding_le` to
`(S, T)`-`AI-ROM` adversaries via `airom_to_bfrom_distinguish_of_le`. -/
public theorem airom_saltedCommitHiding_le {S T P : ℕ}
    (A : AIROMAdversary (Salt × (M × Rnd)) Out S
      (Salt × Option (State × Out)) ((M × M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCommitHidingGame false A) (saltedCommitHidingGame true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Rnd : ℝ)) +
        ((3 * T : ℕ) : ℝ) / (Fintype.card Rnd : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedCommitHidingExp false) (saltedCommitHidingExp true)
    (fun _ hB => isQueryBounded_saltedCommitHidingExp false hB)
    (fun _ hB => isQueryBounded_saltedCommitHidingExp true hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedCommitHiding_le O (A.online σ) (hA.online_bounded σ)

end HidingBounds

/-- **Asymptotic `AI-ROM` Salted Commitment Hiding.** For polynomially bounded per-stage
random-oracle queries `T`, and any advice schedule `S` eventually satisfying
`(S n + n + 1) * 2 ^ n <= |Salt n| * |Rnd n|` together with `2 ^ n <= |Rnd n|`, every
`(S n, T n)`-`AI-ROM` adversary family has negligible hiding advantage (for any output type
`Out n`). -/
public theorem negligible_airom_saltedCommitHiding {Salt M Rnd Out State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Rnd n)] [∀ n, Nonempty (Rnd n)] [∀ n, DecidableEq (Rnd n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    {S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hSaltRnd : ∀ᶠ n in Filter.atTop,
      (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (Rnd n))
    (hRnd : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Rnd n))
    (A : ∀ n, AIROMAdversary (Salt n × (M n × Rnd n)) (Out n) (S n)
      (Salt n × Option (State n × Out n)) ((M n × M n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCommitHidingGame false (A n))
      (saltedCommitHidingGame true (A n))) := by
  let poly : ℕ → ℕ := fun n => 5 * T n + 4
  have hpoly : PolynomiallyBounded poly := ((PolynomiallyBounded.const 5).mul hT).add (.const 4)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedCommitHidingGame false (A n))
        (saltedCommitHidingGame true (A n)) : ℝ) ≤ (poly n : ℝ) / (2 : ℝ) ^ (n / 2) := by
    filter_upwards [hSaltRnd, hRnd] with n hSRn hRn
    set Q : ℕ := (S n + (n + 1)) * (2 * T n + 1)
    set P : ℕ := Q * 2 ^ (n / 2)
    have hQpos : 1 ≤ Q := Nat.mul_pos (by omega) (by omega)
    have hb := airom_saltedCommitHiding_le (P := P) (A n) (hA n)
      (Nat.mul_pos hQpos Nat.one_le_two_pow) (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hhalf_add : n / 2 + n / 2 ≤ n := by omega
    have hhalf_le : n / 2 ≤ n := by omega
    have hSR' : ((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        (Fintype.card (Salt n) : ℝ) * (Fintype.card (Rnd n) : ℝ) := by
      rw [add_assoc] at hSRn
      exact_mod_cast hSRn
    have hR' : (2 : ℝ) ^ (n / 2) ≤ (Fintype.card (Rnd n) : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) hhalf_le).trans (by exact_mod_cast hRn)
    have ht1 : (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Rnd n) : ℝ)) ≤
        ((2 * T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (P : ℝ) * (2 : ℝ) ^ (n / 2)
          = ((2 * T n + 1 : ℕ) : ℝ) *
              (((S n + (n + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2))) := by
            simp only [P, Q]
            push_cast
            ring
        _ ≤ ((2 * T n + 1 : ℕ) : ℝ) * (((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
            rw [← pow_add]
            gcongr
            norm_num
        _ ≤ ((2 * T n + 1 : ℕ) : ℝ) *
              ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Rnd n) : ℝ)) := by gcongr
    have ht2 : ((3 * T n : ℕ) : ℝ) / (Fintype.card (Rnd n) : ℝ) ≤
        ((3 * T n : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by gcongr
    have ht3 : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 1 : ℕ) : ℝ) /
        (P : ℝ) ≤ 2 / (2 : ℝ) ^ (n / 2) := by
      have hQpos' : (0 : ℝ) < Q := by exact_mod_cast hQpos
      have hQeq : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 1 : ℕ) : ℝ) = (Q : ℝ) := by
        simp only [Q]
        push_cast
        ring
      have hPeq : 2 * Real.log 2 * (Q : ℝ) / (P : ℝ) = 2 * Real.log 2 / (2 : ℝ) ^ (n / 2) := by
        simp only [P]
        push_cast
        field_simp [hQpos'.ne']
      rw [mul_assoc (2 * Real.log 2), hQeq, hPeq]
      gcongr
      linarith [Real.log_two_lt_one]
    have ht4 : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 / (2 : ℝ) ^ (n / 2) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    refine hb.trans ((add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq ?_)
    simp only [poly]
    push_cast
    ring
  negligible eventually hle

/-! ### Message-Binding via `SaltedCollision` -/

section BindingBounds

variable {Salt M Rnd Out : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype Rnd] [DecidableEq Rnd]
  [Fintype Out] [Nonempty Out] [DecidableEq Out]

private theorem prob_msgBinding_le_collCheck {Salt M Rnd Out : Type}
    [DecidableEq M] [DecidableEq Rnd] [DecidableEq Out] (H : Salt × (M × Rnd) → Out) (a : Salt)
    (p : ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × Rnd) × (M × Rnd))) :
    Pr[(p >>= fun ((m, r), (m', r')) => do
          let y ← ProbOracleComp.query (a, (m, r))
          let y' ← ProbOracleComp.query (a, (m', r'))
          return decide (m ≠ m' ∧ y = y')).run fun x => pure (H x)] ≤
      Pr[(SaltedCollision.collCheck a p).run fun x => pure (H x)] := by
  induction p using OracleComp.induction with
  | pure xs =>
    rcases xs with ⟨⟨m, r⟩, ⟨m', r'⟩⟩
    simp only [pure_bind, SaltedCollision.collCheck, run_bind, run_query, run_pure,
      ProbComp.eval_pure, PMF.pure_apply]
    by_cases h : m ≠ m' ∧ H (a, (m, r)) = H (a, (m', r'))
    · simp [h, show (m, r) ≠ (m', r') from fun e => h.1 (congrArg Prod.fst e)]
    · simp only [h, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
  | query_bind q cont ih =>
    have hcc : SaltedCollision.collCheck a (OracleComp.query q >>= cont) =
        OracleComp.query q >>= fun r => SaltedCollision.collCheck a (cont r) := by
      simp [SaltedCollision.collCheck, bind_assoc]
    cases q with
    | inl d =>
      change Pr[ProbOracleComp.run ((OracleComp.query (Sum.inl d) >>= cont) >>= _) _] ≤
        Pr[ProbOracleComp.run (SaltedCollision.collCheck a
          (OracleComp.query (Sum.inl d) >>= cont)) _]
      rw [bind_assoc, prob_run_query_inl, hcc, prob_run_query_inl]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i) (by positivity)
    | inr x =>
      change Pr[ProbOracleComp.run ((OracleComp.query (Sum.inr x) >>= cont) >>= _) _] ≤
        Pr[ProbOracleComp.run (SaltedCollision.collCheck a
          (OracleComp.query (Sum.inr x) >>= cont)) _]
      rw [bind_assoc, prob_run_query_inr, hcc, prob_run_query_inr]
      exact ih (H x)

/-- Opening-binding implies message-binding: for any oracle distribution `mu` and online adversary
`B`, winning `saltedCommitMsgBindingExp` is at most as likely as finding a salted collision in
`SaltedCollision.saltedRoCollisionExp`. -/
public theorem succProbability_saltedCommitMsgBinding_le {Salt M Rnd Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq Rnd] [DecidableEq Out]
    (μ : PMF (Salt × (M × Rnd) → Out))
    (B : Salt → ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × Rnd) × (M × Rnd))) :
    Game.succProbability (evalAgainstOracle μ (saltedCommitMsgBindingExp B)) ≤
      Game.succProbability (evalAgainstOracle μ
        (SaltedCollision.saltedRoCollisionExp (K := Salt) (X := M × Rnd) (R := Out) B)) := by
  have hle : Pr[evalAgainstOracle μ (saltedCommitMsgBindingExp B)] ≤
      Pr[evalAgainstOracle μ
        (SaltedCollision.saltedRoCollisionExp (K := Salt) (X := M × Rnd) (R := Out) B)] := by
    have hpt (H : Salt × (M × Rnd) → Out) :
        ProbComp.eval ((saltedCommitMsgBindingExp B).run fun x => pure (H x)) true ≤
          ProbComp.eval ((SaltedCollision.saltedRoCollisionExp (K := Salt) (X := M × Rnd) (R := Out)
            B).run fun x => pure (H x)) true := by
      have h := prob_msgBinding_le_collCheck H
      have hr : Pr[(saltedCommitMsgBindingExp B).run fun x => pure (H x)] ≤
          Pr[(SaltedCollision.saltedRoCollisionExp (K := Salt) (X := M × Rnd) (R := Out)
            B).run fun x => pure (H x)] := by
        unfold saltedCommitMsgBindingExp SaltedCollision.saltedRoCollisionExp
        rw [run_bind, run_sample, ProbComp.probability_bind,
          run_bind, run_sample, ProbComp.probability_bind]
        simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
        exact Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (h a (B a)) (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hr
    exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mpr <| by
      simp only [evalAgainstOracle, PMF.bind_apply]
      exact tsum_le_tsum fun H => mul_le_mul_right (hpt H) _
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, Game.coe_succProbability]
  exact hle

private theorem succProbability_airom_msgBinding_le {Salt M Rnd Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype Rnd] [DecidableEq Rnd] [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ}
    (A : AIROMAdversary (Salt × (M × Rnd)) Out S Salt ((M × Rnd) × (M × Rnd))) :
    Game.succProbability (saltedCommitMsgBindingGame A) ≤
      Game.succProbability (SaltedCollision.saltedRoCollisionGame A) := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, Game.coe_succProbability]
  simp only [saltedCommitMsgBindingGame, SaltedCollision.saltedRoCollisionGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  unfold saltedCommitMsgBindingExp SaltedCollision.saltedRoCollisionExp
  rw [run_bind, run_sample, ProbComp.probability_bind,
    run_bind, run_sample, ProbComp.probability_bind]
  simp only [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal]
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (prob_msgBinding_le_collCheck H a (A.online (A.preprocess H) a))
      (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **BF-ROM Salted Commitment Message-Binding Bound.** -/
public theorem bfrom_saltedCommitMsgBinding_le {P T : ℕ}
    (O : BitFixingOracle (Salt × (M × Rnd)) Out P)
    (B : Salt → ProbOracleComp (fun _ : Salt × (M × Rnd) => Out) ((M × Rnd) × (M × Rnd)))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedCommitMsgBindingExp B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (Fintype.card Out : ℝ) :=
  (NNReal.coe_le_coe.mpr (succProbability_saltedCommitMsgBinding_le O.toPMF B)).trans
    (SaltedCollision.bfrom_saltedRoCollision_le O B hB)

/-- **AI-ROM Salted Commitment Message-Binding Bound.** -/
public theorem airom_saltedCommitMsgBinding_le {S T P : ℕ}
    (A : AIROMAdversary (Salt × (M × Rnd)) Out S Salt ((M × Rnd) × (M × Rnd)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedCommitMsgBindingGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  (NNReal.coe_le_coe.mpr (succProbability_airom_msgBinding_le A)).trans
    (SaltedCollision.airom_saltedRoCollision_le A hA hP hslack)

/-- **AI-ROM Salted Commitment Message-Binding Bound (`(S + slack) * (T + 2) <= P`).** -/
public theorem airom_saltedCommitMsgBinding_le_two {S T P : ℕ}
    (A : AIROMAdversary (Salt × (M × Rnd)) Out S Salt ((M × Rnd) × (M × Rnd)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedCommitMsgBindingGame A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  (NNReal.coe_le_coe.mpr (succProbability_airom_msgBinding_le A)).trans
    (SaltedCollision.airom_saltedRoCollision_le_two A hA hslack hregime)

end BindingBounds

/-- **Asymptotic `AI-ROM` Salted Commitment Message-Binding.** Any family of `(S n, T n)`-`AI-ROM`
adversaries with polynomially bounded advice and queries has negligible message-binding success
probability whenever `2 ^ n <= |Salt n|` and `2 ^ n <= |Out n|` eventually. -/
public theorem negligible_airom_saltedCommitMsgBinding {Salt M Rnd Out : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Rnd n)] [∀ n, DecidableEq (Rnd n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)] [∀ n, DecidableEq (Out n)]
    {S T : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hOut : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Out n))
    (A : ∀ n, AIROMAdversary (Salt n × (M n × Rnd n)) (Out n) (S n) (Salt n)
      ((M n × Rnd n) × (M n × Rnd n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedCommitMsgBindingGame (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + 2)
  let Q : ℕ → ℕ := fun n => P n + (T n + 1) * (T n + 1)
  have hQ : PolynomiallyBounded Q :=
    ((hS.add (PolynomiallyBounded.id.add (.const 1))).mul (hT.add (.const 2))).add
      ((hT.add (.const 1)).mul (hT.add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedCommitMsgBindingGame (A n)) : ℝ) ≤
        2 * ((Q n : ℝ) / (2 : ℝ) ^ n) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSalt, hOut] with n hSn hOn
    have hb := airom_saltedCommitMsgBinding_le_two (A n) (hA n) (P := P n)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (le_of_eq (by simp only [P]; push_cast; ring))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hK : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) := by exact_mod_cast hSn
    have hR : (2 : ℝ) ^ n ≤ (Fintype.card (Out n) : ℝ) := by exact_mod_cast hOn
    have hsum : (P n : ℝ) / (Fintype.card (Salt n) : ℝ) +
        ((T n + 1 : ℝ) ^ 2) / (Fintype.card (Out n) : ℝ) ≤ (Q n : ℝ) / (2 : ℝ) ^ n := by
      calc _ ≤ (P n : ℝ) / (2 : ℝ) ^ n + ((T n + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by gcongr
        _ = _ := by rw [← add_div]; simp only [Q]; push_cast; ring
    exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left hsum zero_le_two) le_rfl)
  negligible eventually hle

/-! ### Unsalted Fixed-Advice Separation -/

/-- Zero-query preprocessing adversary against hiding of the unsalted commitment
`Com((), m, r) = H((), (m, r))`: when `|Rnd -> Out| <= 2 ^ S`, `preprocess H` stores the full
table `r |-> H((), (m0, r))`. Online, stage 1 outputs `(m0, m1, ())`, and stage 2 accepts `c` iff
`c` lies in the stored image. -/
@[expose] public noncomputable def unsaltedHidingAdversary {M Rnd Out : Type}
    [Fintype Rnd] [DecidableEq Rnd] [Fintype Out] [Nonempty Out]
    (m₀ m₁ : M) {S : ℕ} (hS : Fintype.card (Rnd → Out) ≤ 2 ^ S) :
    AIROMAdversary (Unit × (M × Rnd)) Out S (Unit × Option (Unit × Out))
      ((M × M × Unit) ⊕ Bool) :=
  open scoped Classical in
  let hcard : Fintype.card (Rnd → Out) ≤ Fintype.card (BitString S) := by simpa using hS
  let emb : (Rnd → Out) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  { preprocess := fun H => emb fun r => H ((), (m₀, r))
    online := fun σ c =>
      match c.2 with
      | none => pure (Sum.inl (m₀, m₁, ()))
      | some (_, y) => pure (Sum.inr (decide (∃ r : Rnd, Function.invFun emb σ r = y))) }

/-- `unsaltedHidingAdversary` makes zero oracle queries on every advice string and challenge. -/
@[simp] public theorem isQueryBounded_unsaltedHidingAdversary {M Rnd Out : Type}
    [Fintype Rnd] [DecidableEq Rnd] [Fintype Out] [Nonempty Out]
    (m₀ m₁ : M) {S : ℕ} (hS : Fintype.card (Rnd → Out) ≤ 2 ^ S) :
    (unsaltedHidingAdversary m₀ m₁ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedHidingAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

open Classical in
private theorem prob_hit_image_le {M Rnd Out : Type}
    [Fintype M] [DecidableEq M] [Fintype Rnd] [DecidableEq Rnd]
    [Fintype Out] [Nonempty Out] {m₀ m₁ : M} (hne : m₀ ≠ m₁) (r : Rnd) :
    ∑ H : Unit × (M × Rnd) → Out, (uniformOracle _ Out H).toReal *
      (if ∃ r' : Rnd, H ((), (m₀, r')) = H ((), (m₁, r)) then (1 : ℝ) else 0) ≤
    (Fintype.card Rnd : ℝ) / (Fintype.card Out : ℝ) := by
  have hOut : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  let ev (H : Unit × (M × Rnd) → Out) : Game :=
    PMF.pure (decide (∃ r' : Rnd, H ((), (m₀, r')) = H ((), (m₁, r))))
  have hupd := congrArg (fun ν : Game => Pr[ν])
    (Probability.PMF.bind_uniformOfFintype_update (ι := Unit × (M × Rnd)) (γ := Out)
      ((), (m₁, r)) ev)
  have hinner (y : Out) :
      Pr[(PMF.uniformOfFintype (Unit × (M × Rnd) → Out)).bind fun H =>
        ev (Function.update H ((), (m₁, r)) y)] =
      ∑ H : Unit × (M × Rnd) → Out, (uniformOracle _ Out H).toReal *
        (if ∃ r' : Rnd, H ((), (m₀, r')) = y then (1 : ℝ) else 0) := by
    rw [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => ?_
    have hupd_eq (r' : Rnd) :
        Function.update H ((), (m₁, r)) y ((), (m₀, r')) = H ((), (m₀, r')) :=
      Function.update_of_ne (fun e => hne (Prod.mk.inj (Prod.mk.inj e).2).1) y H
    dsimp only [ev, uniformOracle]
    simp_rw [hupd_eq, Function.update_self]
    by_cases h : ∃ r' : Rnd, H ((), (m₀, r')) = y <;> simp [h]
  calc _ = Pr[(uniformOracle (Unit × (M × Rnd)) Out).bind ev] := by
        rw [Probability.PMF.bind_apply_toReal]
        exact Finset.sum_congr rfl fun H _ => by
          by_cases h : ∃ r' : Rnd, H ((), (m₀, r')) = H ((), (m₁, r)) <;> simp [ev, h]
    _ = (Fintype.card Out : ℝ)⁻¹ * ∑ y : Out, ∑ H, (uniformOracle _ Out H).toReal *
          (if ∃ r' : Rnd, H ((), (m₀, r')) = y then (1 : ℝ) else 0) := by
        conv_lhs =>
          rw [show uniformOracle (Unit × (M × Rnd)) Out = PMF.uniformOfFintype _ from rfl, hupd]
        rw [Probability.PMF.bind_apply_toReal]
        simp only [Probability.PMF.uniformOfFintype_apply_toReal, hinner, ← Finset.mul_sum]
    _ = ∑ H, (uniformOracle _ Out H).toReal * ((Fintype.card Out : ℝ)⁻¹ *
          ∑ y : Out, if ∃ r' : Rnd, H ((), (m₀, r')) = y then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun H _ => by simp only [Finset.mul_sum, mul_left_comm]
    _ ≤ ∑ H, (uniformOracle _ Out H).toReal * ((Fintype.card Rnd : ℝ) / (Fintype.card Out : ℝ)) :=
        Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (by
          rw [show (∑ y : Out, if ∃ r' : Rnd, H ((), (m₀, r')) = y then (1 : ℝ) else 0) =
            ((Finset.univ.image fun r' : Rnd => H ((), (m₀, r'))).card : ℝ) by simp, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast Finset.card_image_le.trans (by simp)) hOut.le) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Unsalted Hiding Fixed-Advice Break.** Without salt (`Salt = Unit`), whenever `m0 != m1` and
`|Rnd -> Out| <= 2 ^ S`, the zero-query `unsaltedHidingAdversary` distinguishes `m0` from `m1` with
advantage at least `1 - |Rnd| / |Out|`. -/
public theorem advantage_unsaltedHidingAdversary_ge {M Rnd Out : Type}
    [Fintype M] [DecidableEq M] [Fintype Rnd] [Nonempty Rnd] [DecidableEq Rnd]
    [Fintype Out] [Nonempty Out] {m₀ m₁ : M} (hne : m₀ ≠ m₁) {S : ℕ}
    (hS : Fintype.card (Rnd → Out) ≤ 2 ^ S) :
    1 - (Fintype.card Rnd : ℝ) / (Fintype.card Out : ℝ) ≤
      (Game.advantage (saltedCommitHidingGame (Salt := Unit) false
          (unsaltedHidingAdversary m₀ m₁ hS))
        (saltedCommitHidingGame (Salt := Unit) true
          (unsaltedHidingAdversary m₀ m₁ hS)) : ℝ) := by
  classical
  have hRnd : (0 : ℝ) < Fintype.card Rnd := by exact_mod_cast Fintype.card_pos (α := Rnd)
  let A := unsaltedHidingAdversary m₀ m₁ hS
  have hrun (b : Bool) (H : Unit × (M × Rnd) → Out) :
      Pr[(saltedCommitHidingExp b (A.online (A.preprocess H))).run fun x => pure (H x)] =
        (Fintype.card Rnd : ℝ)⁻¹ * ∑ r : Rnd,
          if ∃ r' : Rnd, H ((), (m₀, r')) = H ((), (if b then m₁ else m₀, r))
          then (1 : ℝ) else 0 := by
    dsimp only [A]
    unfold saltedCommitHidingExp unsaltedHidingAdversary
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.probability_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton]
    rw [Function.leftInverse_invFun
        (Function.Embedding.injective (Classical.choice
          (Function.Embedding.nonempty_of_card_le (by simpa using hS)))),
      ← Finset.mul_sum]
    refine congrArg ((Fintype.card Rnd : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ => ?_)
    change Pr[PMF.pure (decide (∃ r', H ((), (m₀, r')) = H ((), (if b then m₁ else m₀, r))))] = _
    by_cases h : ∃ r', H ((), (m₀, r')) = H ((), (if b then m₁ else m₀, r)) <;> simp [h]
  have h0 : (Game.succProbability (saltedCommitHidingGame (Salt := Unit) false A) : ℝ) = 1 := by
    rw [Game.coe_succProbability, saltedCommitHidingGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_congr rfl fun H _ => ?_).trans
      (Probability.PMF.sum_toReal (uniformOracle _ Out))
    rw [hrun false H]
    have hone : ∑ r : Rnd, (if ∃ r' : Rnd, H ((), (m₀, r')) = H ((), (m₀, r))
        then (1 : ℝ) else 0) = Fintype.card Rnd :=
      (Finset.sum_congr rfl fun r _ => ite_eq_left ⟨r, rfl⟩).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])
    simp only [Bool.false_eq_true, reduceIte, hone, inv_mul_cancel₀ hRnd.ne', mul_one]
  have h1 : (Game.succProbability (saltedCommitHidingGame (Salt := Unit) true A) : ℝ) ≤
      (Fintype.card Rnd : ℝ) / (Fintype.card Out : ℝ) := by
    rw [Game.coe_succProbability, saltedCommitHidingGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    simp_rw [hrun true, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm _ (Fintype.card Rnd : ℝ)⁻¹, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => prob_hit_image_le hne r)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hRnd.ne',
      one_mul]
  rw [Game.coe_advantage, h0]
  exact (show 1 - (Fintype.card Rnd : ℝ) / (Fintype.card Out : ℝ) ≤
    1 - (Game.succProbability (saltedCommitHidingGame (Salt := Unit) true A) : ℝ) by
    linarith).trans (le_abs_self _)

/-- **Salted vs. Unsalted Commitment Hiding Separation Witness.** On `M = Bool`,
`Rnd = BitString 1`, `Out = BitString 3`, `S = 6`, and `T = 0` online random-oracle queries: the
unsalted (`Salt = Unit`) commitment is broken with advantage at least `3 / 4` by
`unsaltedHidingAdversary false true`, whereas every `(6, 0)`-`AI-ROM` adversary against the salted
commitment with `Salt = BitString 16` has hiding advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_hiding_separation :
    (∃ (hS : Fintype.card (BitString 1 → BitString 3) ≤ 2 ^ 6),
      (unsaltedHidingAdversary false true hS).IsQueryBounded 0 ∧
      (3 / 4 : ℝ) ≤
        (Game.advantage (saltedCommitHidingGame (Salt := Unit) false
            (unsaltedHidingAdversary false true hS))
          (saltedCommitHidingGame (Salt := Unit) true
            (unsaltedHidingAdversary false true hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 16 × (Bool × BitString 1)) (BitString 3) 6
        (BitString 16 × Option (State × BitString 3)) ((Bool × Bool × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedCommitHidingGame false A) (saltedCommitHidingGame true A) : ℝ) <
        1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 1 → BitString 3) ≤ 2 ^ 6 := by simp [BitString]
    refine ⟨hS, isQueryBounded_unsaltedHidingAdversary false true hS, ?_⟩
    have h := advantage_unsaltedHidingAdversary_ge (M := Bool) (Rnd := BitString 1)
      (Out := BitString 3) Bool.false_ne_true hS
    have hR : Fintype.card (BitString 1) = 2 := by simp [BitString]
    have hO : Fintype.card (BitString 3) = 8 := by simp [BitString]
    rw [hR, hO] at h
    linarith
  · intro State A hA
    have h := airom_saltedCommitHiding_le (P := 256) (slack := 4) A hA (by decide) (by norm_num)
    have hSa : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hR : Fintype.card (BitString 1) = 2 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSa, hR, h2pow] at h
    linarith [Real.log_two_lt_one]

/-! ### Non-Vacuity Witnesses -/

private example :
    let B : BitString 4 × Option (Unit × Bool) →
        ProbOracleComp (fun _ : BitString 4 × (Bool × BitString 4) => Bool)
          ((Bool × Bool × Unit) ⊕ Bool) := fun c =>
      match c.2 with | none => pure (Sum.inl (false, true, ())) | some _ => pure (Sum.inr false)
    let O : BitFixingOracle (BitString 4 × (Bool × BitString 4)) Bool 2 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => false }
    (Game.advantage (bfromGame O (saltedCommitHidingExp false) B)
      (bfromGame O (saltedCommitHidingExp true) B) : ℝ) < 1 / 4 := by
  intro B O
  have h := bfrom_saltedCommitHiding_le (T := 1) O B fun c => by
    dsimp only [B]
    split <;> exact OracleComp.IsCostBounded.pure _ 1
  have hcard : Fintype.card (BitString 4) = 16 := by simp [BitString]
  rw [hcard] at h
  linarith [show (2 : ℝ) / ((16 : ℝ) * 16) + ((3 * 1 : ℕ) : ℝ) / 16 < 1 / 4 by norm_num]

private example :
    let O : BitFixingOracle (Unit × (Bool × Unit)) Bool 2 :=
      { fixed := Finset.univ, card_le := by decide, vals := fun _ => false }
    Game.succProbability
      (bfromGame O saltedCommitMsgBindingExp fun _ => pure ((false, ()), (true, ()))) = 1 ∧
    Game.succProbability
      (bfromGame O saltedCommitMsgBindingExp fun _ => pure ((false, ()), (false, ()))) = 0 := by
  intro O
  constructor
  · rw [← NNReal.coe_inj, Game.coe_succProbability, bfromGame, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    trans ∑ H : Unit × (Bool × Unit) → Bool, (O.toPMF H).toReal
    · refine Finset.sum_congr rfl fun H _ => ?_
      by_cases hH : H ∈ O.toPMF.support
      · have hH' := (BitFixingOracle.mem_support_toPMF_iff O H).mp hH
        simp [saltedCommitMsgBindingExp, run_bind, run_sample, run_query,
          hH' ((), (false, ())) (Finset.mem_univ _), hH' ((), (true, ())) (Finset.mem_univ _),
          ProbComp.eval_uniform, O]
      · rw [PMF.mem_support_iff, not_not] at hH
        simp [hH]
    · exact Probability.PMF.sum_toReal O.toPMF
  · rw [← NNReal.coe_inj, Game.coe_succProbability, bfromGame, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    simp [saltedCommitMsgBindingExp, run_bind, run_sample, run_query, ProbComp.eval_uniform]

private example :
    (Game.succProbability
      (bfromGame
        ({ fixed := ∅, card_le := by simp, vals := fun _ => (0 : Fin 16) } :
          BitFixingOracle (Fin 8 × (Bool × Fin 2)) (Fin 16) 2)
        saltedCommitMsgBindingExp fun _ => pure ((false, 0), (true, 0))) : ℝ) ≤ 1 / 2 :=
  (bfrom_saltedCommitMsgBinding_le _ _ fun _ => .pure _ 1).trans_eq (by
    simp
    norm_num)

private example
    (A : AIROMAdversary (BitString 16 × (Bool × BitString 8)) Bool 4
      (BitString 16 × Option (Unit × Bool)) ((Bool × Bool × Unit) ⊕ Bool))
    (hA : A.IsQueryBounded 1) :
    (Game.advantage (saltedCommitHidingGame false A) (saltedCommitHidingGame true A) : ℝ) <
      1 / 4 := by
  have h := airom_saltedCommitHiding_le (P := 1024) (slack := 4) A hA (by decide) (by norm_num)
  have hSa : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hR : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSa, hR, h2pow] at h
  linarith [Real.log_two_lt_one]

private example :
    ∃ A : ∀ n, AIROMAdversary (BitString n × (Bool × BitString n)) Bool n
        (BitString n × Option (Unit × Bool)) ((Bool × Bool × Unit) ⊕ Bool),
      (∀ n, (A n).IsQueryBounded n) ∧
      Negligible (fun n => Game.advantage (saltedCommitHidingGame false (A n))
        (saltedCommitHidingGame true (A n))) := by
  let A : ∀ n, AIROMAdversary (BitString n × (Bool × BitString n)) Bool n
      (BitString n × Option (Unit × Bool)) ((Bool × Bool × Unit) ⊕ Bool) :=
    fun _ => { preprocess := fun _ _ => false
               online := fun _ c => match c.2 with
                 | none => pure (Sum.inl (false, true, ()))
                 | some _ => pure (Sum.inr false) }
  have hA : ∀ n, (A n).IsQueryBounded n := fun _ =>
    AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      dsimp only [A]
      split <;> exact OracleComp.IsCostBounded.pure _ _
  exact ⟨A, hA, negligible_airom_saltedCommitHiding PolynomiallyBounded.id
    (Filter.eventually_atTop.2 ⟨3, fun n hn => by
      have h : n + n + 1 ≤ 2 ^ n := by
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k _ ih => rw [Nat.pow_succ]; omega
      simpa [BitString] using Nat.mul_le_mul_right (2 ^ n) h⟩)
    (Filter.Eventually.of_forall fun n => by simp [BitString]) A hA⟩

private example :
    ∃ A : ∀ n, AIROMAdversary (BitString n × (Bool × BitString n)) (BitString n) n
        (BitString n) ((Bool × BitString n) × (Bool × BitString n)),
      (∀ n, (A n).IsQueryBounded n) ∧
      Negligible (fun n => Game.succProbability (saltedCommitMsgBindingGame (A n))) := by
  let A : ∀ n, AIROMAdversary (BitString n × (Bool × BitString n)) (BitString n) n
      (BitString n) ((Bool × BitString n) × (Bool × BitString n)) :=
    fun _ => { preprocess := fun _ _ => false
               online := fun _ _ => pure ((false, fun _ => false), (true, fun _ => false)) }
  have hA : ∀ n, (A n).IsQueryBounded n := fun _ =>
    AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ _
  exact ⟨A, hA, negligible_airom_saltedCommitMsgBinding PolynomiallyBounded.id
    PolynomiallyBounded.id (Filter.Eventually.of_forall fun n => by simp [BitString])
    (Filter.Eventually.of_forall fun n => by simp [BitString]) A hA⟩

end Cslib.Crypto.AIROM.SaltedCommitment
