/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GenericGroup.Relabel
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Computational.GenericGroup.LinearGame
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Choose
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Field.ZMod

/-!
# Generic Group Model lower bounds for multi-instance DL and CDH

Information-theoretic generic-group lower bounds, in the Shoup-style model of
`CslibFrontier/Crypto/Computational/GenericGroup/` ([BonehShoup2023], Section 16.3), for
multi-instance games with `k` challenge handles handed out up front:

1. **Multi-instance discrete logarithm (`ggmMultiDlogGame`):** the adversary receives the
   handles `L 1, L x_0, ..., L x_(k-1)` of `k` uniform challenges and wins if it outputs an index
   `i` and the discrete logarithm `x_i`. For prime `q` and `T` group-oracle queries it wins with
   probability at most `(C(3T + k + 1, 2) + 1) / q`
   (`succProbability_ggmMultiDlogGame_le`).
2. **Multi-instance computational Diffie-Hellman (`ggmMultiCDHGame`):** the adversary receives
   the handles of the generator, of a secret key `sk` and of `k` uniform challenges `y_i`, and
   wins if it outputs an index `i` with the handle of `sk * y_i`. For prime `q` it wins with
   probability at most `(C(3T + k + 3, 2) + 2) / q` (`succProbability_ggmMultiCDHGame_le`), using
   degree-2 Schwartz-Zippel for the winning test.
3. **Asymptotic corollaries (`negligible_ggmMultiDlogGame`, `negligible_ggmMultiCDHGame`):**
   for polynomially bounded query budgets and challenge counts and group orders `q n` with
   negligible `1 / q n`, both success probabilities are negligible.

Scope: the adversary has only the group oracle; no discrete-logarithm, DH-evaluation, or
decision oracle is modeled.

## Main definitions

* `Cslib.Crypto.Models.GGMMultiInstance.ggmMultiDlogGame`: generic-group multi-instance discrete
  logarithm game.
* `Cslib.Crypto.Models.GGMMultiInstance.ggmMultiCDHGame`: generic-group multi-instance
  computational Diffie-Hellman game.

## Main results

* `Cslib.Crypto.Models.GGMMultiInstance.succProbability_ggmMultiDlogGame_le`,
  `Cslib.Crypto.Models.GGMMultiInstance.succProbability_ggmMultiCDHGame_le`: concrete quadratic
  query-count bounds.
* `Cslib.Crypto.Models.GGMMultiInstance.negligible_ggmMultiDlogGame`,
  `Cslib.Crypto.Models.GGMMultiInstance.negligible_ggmMultiCDHGame`: asymptotic negligibility.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 16.3 (generic-group model and Theorem 16.3), and [V. Shoup, *Lower Bounds for Discrete
  Logarithms and Related Problems*][Shoup1997] (background metadata; no theorem locators
  claimed).
-/

public section

namespace Cslib.Crypto.Models.GGMMultiInstance

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup
open Cslib.Probability OracleComp
open scoped BigOperators ENNReal NNReal

variable {q k : ℕ} {S : Type}

/-! ### Multi-instance discrete logarithm -/

section Dlog

/-- The generic-group multi-instance discrete-logarithm game: draws a uniform injective labeling
`L` and uniform challenges `x : Fin k -> ZMod q`, gives the adversary `L 1` and the challenge
handles `L (x i)`, runs it against the group oracle of `L`, and accepts an output `(i, v)` when
`v = x i`. -/
@[expose] noncomputable def ggmMultiDlogGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (A : S → (Fin k → S) → ProbOracleComp (GroupOracleSpec q S) (Fin k × ZMod q)) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let x ← PMF.uniformOfFintype (Fin k → ZMod q)
  let out ← runLabeled L (A (L 1) fun i => L (x i))
  return decide (out.2 = x out.1)

private theorem ggmMultiDlogGame_eq_linearGame [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)]
    (A : S → (Fin k → S) → ProbOracleComp (GroupOracleSpec q S) (Fin k × ZMod q)) :
    ggmMultiDlogGame A = linearGame (κ := Empty) (fun x o _ => decide (o.2 = x o.1))
      (fun g u => (fun o => (o, Empty.elim)) <$> A g u) := by
  unfold ggmMultiDlogGame linearGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine congrArg (PMF.bind _) (funext fun L => congrArg (PMF.bind _) (funext fun x => ?_))
  unfold runLabeled
  rw [OracleComp.interpret_map, PMF.monad_map_eq_map, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun out => congrArg PMF.pure (decide_eq_decide.mpr
    ⟨fun h => ⟨Empty.elim, fun e => e.elim, decide_eq_true h⟩,
      fun ⟨_, _, hv⟩ => of_decide_eq_true hv⟩))

private theorem card_filter_eq_apply_le [NeZero q] (hq : q.Prime) (i : Fin k) (v : ZMod q) :
    (((Finset.univ.filter fun x : Fin k → ZMod q => decide (v = x i) = true).card : ℕ) :
      ℝ≥0) ≤ 1 / q * (q : ℝ≥0) ^ Fintype.card (Fin k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := i.pos; omega⟩
  have hc : (Finset.univ.filter fun x : Fin (m + 1) → ZMod q => decide (v = x i) = true).card =
      q ^ m := by
    rw [← Fintype.piFinset_univ]
    convert Fintype.card_filter_piFinset_const (Finset.univ : Finset (ZMod q)) i v using 2 <;>
      simp [eq_comm]
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [hc, Fintype.card_fin, pow_succ, mul_comm _ (q : ℝ≥0), one_div,
    inv_mul_cancel_left₀ hq0, Nat.cast_pow]

/-- **Generic-group multi-instance discrete-logarithm bound**: for prime `q` and an adversary
making at most `T` group-oracle queries on every path, the multi-instance discrete-logarithm game
with `k` challenges is won with probability at most `(C(3T + k + 1, 2) + 1) / q`. -/
theorem succProbability_ggmMultiDlogGame_le [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {T : ℕ}
    {A : S → (Fin k → S) → ProbOracleComp (GroupOracleSpec q S) (Fin k × ZMod q)}
    (hA : ∀ g u, (A g u).IsQueryBounded T) :
    (ggmMultiDlogGame A).succProbability ≤
      (((3 * T + k + 1).choose 2 + 1 : ℕ) : ℝ≥0) / q := by
  let : DecidableEq S := Classical.decEq S
  rw [ggmMultiDlogGame_eq_linearGame]
  refine (succProbability_linearGame_le hq
    (fun (x : Fin k → ZMod q) (o : Fin k × ZMod q) (_ : Empty → ZMod q) => decide (o.2 = x o.1))
    (A := fun g u => (fun o => (o, Empty.elim)) <$> A g u)
    (fun g u => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hA g u)) _
    (fun o _ => card_filter_eq_apply_le hq o.1 o.2)).trans_eq ?_
  rw [Fintype.card_fin, Fintype.card_empty, ← add_div]
  push_cast; rfl

end Dlog

/-! ### Multi-instance computational Diffie-Hellman -/

section CDH

/-- The generic-group multi-instance computational Diffie-Hellman game: draws a uniform injective
labeling `L` and uniform exponents `x : Fin (k + 1) -> ZMod q`, where `x 0` is the secret key and
`x i.succ` is the `i`-th challenge, gives the adversary `L 1`, `L (x 0)` and the challenge handles,
runs it against the group oracle of `L`, and accepts an output `(i, w)` when `w` is the handle of
`x 0 * x i.succ`. -/
@[expose] noncomputable def ggmMultiCDHGame [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)]
    (A : S → S → (Fin k → S) → ProbOracleComp (GroupOracleSpec q S) (Fin k × S)) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let x ← PMF.uniformOfFintype (Fin (k + 1) → ZMod q)
  let out ← runLabeled L (A (L 1) (L (x 0)) fun i => L (x i.succ))
  return decide (out.2 = L (x 0 * x out.1.succ))

private theorem ggmMultiCDHGame_eq_linearGame [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)]
    (A : S → S → (Fin k → S) → ProbOracleComp (GroupOracleSpec q S) (Fin k × S)) :
    ggmMultiCDHGame A = linearGame (κ := Unit)
      (fun x (i : Fin k) v => decide (v () = x 0 * x i.succ))
      (fun g u => (fun o => (o.1, fun _ => o.2)) <$> A g (u 0) fun i => u i.succ) := by
  unfold ggmMultiCDHGame linearGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine congrArg (PMF.bind _) (funext fun L => congrArg (PMF.bind _) (funext fun x => ?_))
  unfold runLabeled
  rw [OracleComp.interpret_map, PMF.monad_map_eq_map, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun out => congrArg PMF.pure (decide_eq_decide.mpr
    ⟨fun h => ⟨fun _ => x 0 * x out.1.succ, fun _ => h.symm, decide_eq_true rfl⟩,
      fun ⟨v, hL, hv⟩ => (hL ()).symm.trans (congrArg L (of_decide_eq_true hv))⟩))

private theorem card_filter_linearForm_eq_mul_le [NeZero q] (hq : q.Prime) (i : Fin k)
    (F : (Fin (k + 1) → ZMod q) × ZMod q) :
    (((Finset.univ.filter fun x : Fin (k + 1) → ZMod q =>
      decide (∑ j, F.1 j * x j + F.2 = x 0 * x i.succ) = true).card : ℕ) : ℝ≥0) ≤
        2 / q * (q : ℝ≥0) ^ Fintype.card (Fin (k + 1)) := by
  have : Fact q.Prime := ⟨hq⟩
  let p : MvPolynomial (Fin (k + 1)) (ZMod q) :=
    ∑ j, MvPolynomial.C (F.1 j) * MvPolynomial.X j + MvPolynomial.C F.2 -
      MvPolynomial.X 0 * MvPolynomial.X i.succ
  have hev (u : Fin (k + 1) → ZMod q) :
      MvPolynomial.eval u p = ∑ j, F.1 j * u j + F.2 - u 0 * u i.succ := by
    simp [p]
  have hp : p ≠ 0 := fun h0 => by
    have he (u : Fin (k + 1) → ZMod q) := (hev u).symm.trans (by rw [h0, map_zero])
    have hs : i.succ ≠ 0 := Fin.succ_ne_zero i
    have e0 := he 0
    have e1 := he (Pi.single 0 1)
    have e2 := he (Pi.single i.succ 1)
    have e3 := he (Pi.single 0 1 + Pi.single i.succ 1)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, sub_zero, Pi.add_apply,
      Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs,
      hs.symm, ite_false, mul_add, Finset.sum_add_distrib, add_zero] at e0 e1 e2 e3
    exact one_ne_zero (by linear_combination e1 + e2 - e3 - e0 : (1 : ZMod q) = 0)
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hp (d := 2) (by total_degree)
  rw [ZMod.card, pow_succ] at hsz
  have hcard := Nat.le_of_mul_le_mul_right (hsz.trans_eq (mul_assoc _ _ _).symm) hq.pos
  have heq : (Finset.univ.filter fun x : Fin (k + 1) → ZMod q =>
      decide (∑ j, F.1 j * x j + F.2 = x 0 * x i.succ) = true) =
        Finset.univ.filter fun x => MvPolynomial.eval x p = 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hev, sub_eq_zero]
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [heq, Fintype.card_fin, pow_succ, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc,
    div_self hq0, mul_one]
  exact_mod_cast hcard

/-- **Generic-group multi-instance CDH bound**: for prime `q` and an adversary making at most
`T` group-oracle queries on every path, the multi-instance computational Diffie-Hellman game with
`k` challenges is won with probability at most `(C(3T + k + 3, 2) + 2) / q`. -/
theorem succProbability_ggmMultiCDHGame_le [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (hq : q.Prime) {T : ℕ}
    {A : S → S → (Fin k → S) → ProbOracleComp (GroupOracleSpec q S) (Fin k × S)}
    (hA : ∀ g u v, (A g u v).IsQueryBounded T) :
    (ggmMultiCDHGame A).succProbability ≤
      (((3 * T + k + 3).choose 2 + 2 : ℕ) : ℝ≥0) / q := by
  rw [ggmMultiCDHGame_eq_linearGame]
  refine (succProbability_linearGame_le hq
    (fun (x : Fin (k + 1) → ZMod q) (i : Fin k) (v : Unit → ZMod q) =>
      decide (v () = x 0 * x i.succ))
    (A := fun g u => (fun o => (o.1, fun _ => o.2)) <$> A g (u 0) fun i => u i.succ)
    (fun g u => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hA _ _ _)) (2 / q)
    ?_).trans_eq ?_
  · intro i F
    exact card_filter_linearForm_eq_mul_le hq i (F ())
  rw [Fintype.card_fin, Fintype.card_unit, ← add_div,
    show 3 * T + (k + 1) + 1 + 1 = 3 * T + k + 3 by omega]
  push_cast; rfl

end CDH

/-! ### Asymptotic corollaries -/

section Asymptotic

/-- **Asymptotic multi-instance DL hardness in the GGM**: for prime group orders `q n` with
negligible `1 / q n`, and polynomially bounded query budgets `T n` and challenge counts `k n`,
every family of generic adversaries respecting the budget wins `ggmMultiDlogGame` with negligible
probability. -/
theorem negligible_ggmMultiDlogGame (q k T : ℕ → ℕ) (S : ℕ → Type)
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (hq : ∀ n, (q n).Prime) (hinv : Negligible fun n => (1 : ℝ≥0) / q n)
    (hT : PolynomiallyBounded T) (hk : PolynomiallyBounded k)
    (A : ∀ n, S n → (Fin (k n) → S n) →
      ProbOracleComp (GroupOracleSpec (q n) (S n)) (Fin (k n) × ZMod (q n)))
    (hA : ∀ n g u, (A n g u).IsQueryBounded (T n)) :
    Negligible fun n => (ggmMultiDlogGame (A n)).succProbability := by
  have hp : PolynomiallyBounded fun n => (3 * T n + k n + 1).choose 2 + 1 := by fun_prop
  refine negligible_of_le (hinv.polynomiallyBounded_mul hp) fun n => ?_
  exact (succProbability_ggmMultiDlogGame_le (hq n) (hA n)).trans_eq (by rw [mul_one_div])

/-- **Asymptotic multi-instance CDH hardness in the GGM**: for prime group orders `q n` with
negligible `1 / q n`, and polynomially bounded query budgets `T n` and challenge counts `k n`,
every family of generic adversaries respecting the budget wins `ggmMultiCDHGame` with negligible
probability. -/
theorem negligible_ggmMultiCDHGame (q k T : ℕ → ℕ) (S : ℕ → Type)
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (hq : ∀ n, (q n).Prime) (hinv : Negligible fun n => (1 : ℝ≥0) / q n)
    (hT : PolynomiallyBounded T) (hk : PolynomiallyBounded k)
    (A : ∀ n, S n → S n → (Fin (k n) → S n) →
      ProbOracleComp (GroupOracleSpec (q n) (S n)) (Fin (k n) × S n))
    (hA : ∀ n g u v, (A n g u v).IsQueryBounded (T n)) :
    Negligible fun n => (ggmMultiCDHGame (A n)).succProbability := by
  have hp : PolynomiallyBounded fun n => (3 * T n + k n + 3).choose 2 + 2 := by fun_prop
  refine negligible_of_le (hinv.polynomiallyBounded_mul hp) fun n => ?_
  exact (succProbability_ggmMultiCDHGame_le (hq n) (hA n)).trans_eq (by rw [mul_one_div])

end Asymptotic

/-! ### Witnesses -/

private example :
    letI : Nonempty (ZMod 5 ↪ Fin 8) := ⟨Fin.castLEEmb (by decide)⟩
    (ggmMultiDlogGame (q := 5) (S := Fin 8) (k := 2)
      (fun _ _ => pure ((0 : Fin 2), (0 : ZMod 5)))).succProbability ≤
        (((3 * 0 + 2 + 1).choose 2 + 1 : ℕ) : ℝ≥0) / 5 ∧
      (((3 * 0 + 2 + 1).choose 2 + 1 : ℕ) : ℝ≥0) / 5 < 1 := by
  let : Nonempty (ZMod 5 ↪ Fin 8) := ⟨Fin.castLEEmb (by decide)⟩
  refine ⟨succProbability_ggmMultiDlogGame_le Nat.prime_five
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0), ?_⟩
  norm_num [Nat.choose]

private example :
    letI : Nonempty (ZMod 17 ↪ Fin 20) := ⟨Fin.castLEEmb (by decide)⟩
    (ggmMultiCDHGame (q := 17) (S := Fin 20) (k := 2)
      (fun _ u _ => pure ((1 : Fin 2), u))).succProbability ≤
        (((3 * 0 + 2 + 3).choose 2 + 2 : ℕ) : ℝ≥0) / 17 ∧
      (((3 * 0 + 2 + 3).choose 2 + 2 : ℕ) : ℝ≥0) / 17 < 1 := by
  let : Nonempty (ZMod 17 ↪ Fin 20) := ⟨Fin.castLEEmb (by decide)⟩
  refine ⟨succProbability_ggmMultiCDHGame_le (by decide : Nat.Prime 17)
    (fun _ _ _ => OracleComp.IsCostBounded.pure _ 0), ?_⟩
  norm_num [Nat.choose]

private example :
    letI : Nonempty (ZMod 5 ↪ Fin 8) := ⟨Fin.castLEEmb (by decide)⟩
    0 < (ggmMultiDlogGame (q := 5) (S := Fin 8) (k := 2)
      (fun _ _ => pure ((0 : Fin 2), (0 : ZMod 5)))).succProbability := by
  let : Nonempty (ZMod 5 ↪ Fin 8) := ⟨Fin.castLEEmb (by decide)⟩
  have hmem : true ∈ (ggmMultiDlogGame (q := 5) (S := Fin 8) (k := 2)
      (fun _ _ => pure ((0 : Fin 2), (0 : ZMod 5)))).support := by
    simp only [ggmMultiDlogGame, runLabeled, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.uniformOfFintype,
      PMF.mem_support_uniformOfFinset_iff, Finset.mem_univ, PMF.mem_support_pure_iff,
      exists_eq_left, true_and]
    exact ⟨Fin.castLEEmb (by decide), 0, rfl⟩
  exact ENNReal.toNNReal_pos ((PMF.mem_support_iff _ _).mp hmem) (PMF.apply_ne_top _ _)

private example :
    letI : Nonempty (ZMod 5 ↪ Fin 8) := ⟨Fin.castLEEmb (by decide)⟩
    0 < (ggmMultiCDHGame (q := 5) (S := Fin 8) (k := 2)
      (fun _ u _ => pure ((1 : Fin 2), u))).succProbability := by
  let : Nonempty (ZMod 5 ↪ Fin 8) := ⟨Fin.castLEEmb (by decide)⟩
  have hmem : true ∈ (ggmMultiCDHGame (q := 5) (S := Fin 8) (k := 2)
      (fun _ u _ => pure ((1 : Fin 2), u))).support := by
    simp only [ggmMultiCDHGame, runLabeled, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.uniformOfFintype,
      PMF.mem_support_uniformOfFinset_iff, Finset.mem_univ, PMF.mem_support_pure_iff,
      exists_eq_left, true_and]
    exact ⟨Fin.castLEEmb (by decide), 0, by simp⟩
  exact ENNReal.toNNReal_pos ((PMF.mem_support_iff _ _).mp hmem) (PMF.apply_ne_top _ _)

end Cslib.Crypto.Models.GGMMultiInstance
