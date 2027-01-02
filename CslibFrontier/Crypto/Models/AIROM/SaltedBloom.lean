/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBloom.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedBloom.Engine
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Bloom Filter Security in the `AI-ROM`

This module lifts the `BF-ROM` false-positive bound from
`CslibFrontier.Crypto.Models.AIROM.SaltedBloom.Engine` to the auxiliary-input random oracle model
(`AI-ROM`), derives an asymptotic `Negligible` security theorem, proves the zero-query unsalted
preprocessing attack lower bound, and exhibits a concrete salted-vs-unsalted separation witness.

## Main results

* `Cslib.Crypto.AIROM.SaltedBloom.airom_saltedBloom_le`: concrete `(S, T)`-`AI-ROM` bound for
  arbitrary real `slack` and `1 <= P`, lifted via the curried oracle `Salt -> (Fin k x X -> Fin m)`
  with experiment query bound `T + 1`.
* `Cslib.Crypto.AIROM.SaltedBloom.airom_saltedBloom_le_two`: standard-regime bound under
  `(S + slack) * (T + 1) <= P`, valid for arbitrary real `slack`.
* `Cslib.Crypto.AIROM.SaltedBloom.negligible_airom_saltedBloom`: asymptotic `Negligible` corollary
  for polynomially bounded `T`, eventual `lam <= k` and `2 * D.card * k <= m`, negligible
  advice-to-salt ratio `S / |Salt|`, and eventually `T`-query adversaries `A`.
* `Cslib.Crypto.AIROM.SaltedBloom.succProbability_unsaltedBloomAdversary_ge`: zero-query unsalted
  attack lower bound `1 - (1 - 1 / m ^ k) ^ (|X| - D.card)`.
* `Cslib.Crypto.AIROM.SaltedBloom.salted_vs_unsalted_bloom_separation`: concrete separation on
  `X = BitString 10`, `D = {0}`, `k = 3`, `m = 8`, `S = 10`, `T = 0` (`>= 1/2` unsalted vs `< 1/4`
  with `Salt = BitString 20`).
-/

public section

namespace Cslib.Crypto.AIROM.SaltedBloom

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Curried-Oracle `AI-ROM` Presampling Lifts -/

section CurriedLift

private def curryHandler {Salt X : Type} {k m : ℕ} :
    Salt × Fin k × X → ProbOracleComp (fun _ : Salt => Fin k × X → Fin m) (Fin m) :=
  fun (a, i, x) => do
    let f ← ProbOracleComp.query a
    pure (f (i, x))

private theorem isQueryBounded_simulate_curry {Salt X α : Type} {k m t : ℕ}
    {p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) α} (hp : p.IsQueryBounded t) :
    (ProbOracleComp.simulate (curryHandler (Salt := Salt) (X := X) (k := k) (m := m))
      p).IsQueryBounded t :=
  hp.simulate fun ⟨a, i, x⟩ =>
    ((IsQueryBounded.query (spec := fun _ : Salt => Fin k × X → Fin m) a).bind
      fun f => .pure (f (i, x)) 0).mono (by omega)

private theorem run_simulate_curry {Salt X α : Type} {k m : ℕ}
    (H' : Salt → Fin k × X → Fin m)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) α) :
    (ProbOracleComp.simulate curryHandler p).run (fun a => pure (H' a)) =
      p.run (fun u => pure (Function.uncurry H' u)) := by
  rw [ProbOracleComp.run_simulate]
  congr 1

private def curryAdv {Salt X : Type} {k m S : ℕ}
    (A : AIROMAdversary (Salt × Fin k × X) (Fin m) S Salt X) :
    AIROMAdversary Salt (Fin k × X → Fin m) S Salt X where
  preprocess H' := A.preprocess (Function.uncurry H')
  online σ a := ProbOracleComp.simulate curryHandler (A.online σ a)

private theorem isQueryBounded_curryAdv {Salt X : Type} {k m S T : ℕ}
    {A : AIROMAdversary (Salt × Fin k × X) (Fin m) S Salt X} (hA : A.IsQueryBounded T) :
    (curryAdv A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ a =>
    isQueryBounded_simulate_curry (hA.online_bounded σ a)

private noncomputable def curryBloomCheck {Salt X : Type} {k m : ℕ} [DecidableEq X]
    (a : Salt) (D : Finset X)
    (p : ProbOracleComp (fun _ : Salt => Fin k × X → Fin m) X) :
    ProbOracleComp (fun _ : Salt => Fin k × X → Fin m) Bool := do
  let x ← p
  let f ← ProbOracleComp.query a
  let bits := D.biUnion fun y => Finset.univ.image fun j : Fin k => f (j, y)
  return decide (x ∉ D ∧ ∀ i : Fin k, f (i, x) ∈ bits)

private noncomputable def curryBloomExp {Salt X : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq X] (k m : ℕ) (D : Finset X)
    (B : Salt → ProbOracleComp (fun _ : Salt => Fin k × X → Fin m) X) :
    ProbOracleComp (fun _ : Salt => Fin k × X → Fin m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  curryBloomCheck a D (B a)

private theorem isQueryBounded_curryBloomExp {Salt X : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq X] {k m T : ℕ} (D : Finset X)
    {B : Salt → ProbOracleComp (fun _ : Salt => Fin k × X → Fin m) X}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (curryBloomExp k m D B).IsQueryBounded (T + 1) := by
  unfold curryBloomExp curryBloomCheck
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun x =>
      (IsQueryBounded.query a).bind fun _ => .pure _ 0).mono (by omega)

private theorem run_curryBloomCheck_simulate {Salt X : Type} {k m : ℕ} [DecidableEq X]
    (H' : Salt → Fin k × X → Fin m) (a : Salt) (D : Finset X)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X) :
    (curryBloomCheck a D (ProbOracleComp.simulate curryHandler p)).run (fun s => pure (H' s)) =
      (bloomCheck a D p).run (fun u => pure (Function.uncurry H' u)) := by
  rw [curryBloomCheck, run_bloomCheck]
  simp only [run_bind, run_query, run_pure, pure_bind, run_simulate_curry]
  rfl

private theorem airomGame_curryBloomExp {Salt X : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] {k m S : ℕ} [Nonempty (Fin m)] (D : Finset X)
    (A : AIROMAdversary (Salt × Fin k × X) (Fin m) S Salt X) :
    airomGame (curryBloomExp k m D) (curryAdv A) = saltedBloomGame k m D A := by
  have hmap : (uniformOracle Salt (Fin k × X → Fin m)).map
      (Equiv.curry Salt (Fin k × X) (Fin m)).symm =
      uniformOracle (Salt × Fin k × X) (Fin m) :=
    Probability.PMF.uniformOfFintype_map_equiv (Equiv.curry Salt (Fin k × X) (Fin m)).symm
  change _ = (uniformOracle (Salt × Fin k × X) (Fin m)).bind _
  rw [← hmap, PMF.bind_map]
  unfold airomGame curryBloomExp saltedBloomExp curryAdv
  refine congrArg ((uniformOracle Salt (Fin k × X → Fin m)).bind ·) (funext fun H' => ?_)
  simp only [Function.comp_def, Equiv.curry_symm_apply, run_bind, run_sample,
    run_curryBloomCheck_simulate]

private def offSaltOracle {Salt X : Type} {k m : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X]
    (a : Salt) (H' : Salt → Fin k × X → Fin m) :
    BitFixingOracle (Salt × Fin k × X) (Fin m) (Fintype.card (Salt × Fin k × X)) where
  fixed := Finset.univ.filter fun u : Salt × Fin k × X => u.1 ≠ a
  card_le := Finset.card_le_univ _
  vals := Function.uncurry H'

private theorem evalAgainstOracle_update_eq_offSalt {Salt X : Type} {k m : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (a : Salt) (D : Finset X) (H' : Salt → Fin k × X → Fin m)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X) :
    ((uniformOracle (Fin k × X) (Fin m)).bind fun g =>
      ProbComp.eval ((bloomCheck a D p).run fun u =>
        pure (Function.uncurry (Function.update H' a g) u))) =
      evalAgainstOracle (offSaltOracle a H').toPMF (bloomCheck a D p) := by
  let O_a := offSaltOracle a H'
  let e : Fin k × X → Salt × Fin k × X := fun q => (a, q)
  have he : Function.Injective e := fun _ _ h => (Prod.mk.inj h).2
  have hfree : ∀ q, e q ∉ O_a.fixed := fun q => by simp [O_a, offSaltOracle, e]
  have hxt (H : Salt × Fin k × X → Fin m) (hH : H ∈ O_a.toPMF.support)
      (g : Fin k × X → Fin m) :
      Function.extend e g H = Function.uncurry (Function.update H' a g) := by
    funext ⟨a', q⟩
    by_cases ha' : a' = a
    · subst ha'
      simpa [e, Function.uncurry] using he.extend_apply g H q
    · have hnot : ¬ ∃ r : Fin k × X, e r = (a', q) := by
        rintro ⟨_, hr⟩
        exact ha' (Prod.mk.inj hr).1.symm
      rw [Function.extend_apply' _ _ _ hnot, (O_a.mem_support_toPMF_iff H).mp hH (a', q)
        (by simp [O_a, offSaltOracle, ha'])]
      simp [O_a, offSaltOracle, Function.uncurry, ha']
  rw [evalAgainstOracle, ← O_a.toPMF_bind_bind_extend he hfree]
  symm
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ =>
    (uniformOracle (Fin k × X) (Fin m)).bind fun g =>
      ProbComp.eval ((bloomCheck a D p).run fun u =>
        pure (Function.uncurry (Function.update H' a g) u))) fun H hH =>
    congrArg ((uniformOracle (Fin k × X) (Fin m)).bind ·)
      (funext fun g => by rw [hxt H hH g])).trans (PMF.bind_const _ _)

private theorem bfrom_curryBloom_good_salt_le {Salt X : Type} {k m P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (D : Finset X) (O' : BitFixingOracle Salt (Fin k × X → Fin m) P) {a : Salt}
    (ha : a ∉ O'.fixed) (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X)
    (hp : p.IsQueryBounded T) :
    Pr[evalAgainstOracle O'.toPMF
      (curryBloomCheck a D (ProbOracleComp.simulate curryHandler p))] ≤
      (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k := by
  have hres := congrArg (fun ν : PMF (Salt → Fin k × X → Fin m) =>
    Pr[evalAgainstOracle ν (curryBloomCheck a D (ProbOracleComp.simulate curryHandler p))])
    (O'.toPMF_bind_update_uniform ha).symm
  rw [hres]
  have heq : evalAgainstOracle
      (O'.toPMF.bind fun H' =>
        (PMF.uniformOfFintype (Fin k × X → Fin m)).map fun g => Function.update H' a g)
      (curryBloomCheck a D (ProbOracleComp.simulate curryHandler p)) =
      O'.toPMF.bind fun H' =>
        evalAgainstOracle (offSaltOracle a H').toPMF (bloomCheck a D p) := by
    unfold evalAgainstOracle
    rw [PMF.bind_bind]
    refine congrArg (O'.toPMF.bind ·) (funext fun H' => ?_)
    rw [PMF.bind_map]
    refine (congrArg ((uniformOracle (Fin k × X) (Fin m)).bind ·)
      (funext fun g => by simp [run_curryBloomCheck_simulate])).trans
      (evalAgainstOracle_update_eq_offSalt a D H' p)
  rw [heq, Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H' _ => mul_le_mul_of_nonneg_left
    (bfrom_saltedBloom_good_salt_le D (offSaltOracle a H')
      (fun _ _ _ hm => by simp [offSaltOracle] at hm) p hp)
    ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

private theorem bfrom_curryBloomExp_le {Salt X : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] {k m P T : ℕ} [Nonempty (Fin m)]
    (D : Finset X) (O' : BitFixingOracle Salt (Fin k × X → Fin m) P)
    (B : Salt → ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X)
    (hB : ∀ a, (B a).IsQueryBounded T) :
    Pr[bfromGame O' (curryBloomExp k m D)
      (fun a => ProbOracleComp.simulate curryHandler (B a))] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k := by
  have hS_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) := by exact_mod_cast Fintype.card_pos (α := Salt)
  set bound : ℝ := (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k
  have hbound_nn : 0 ≤ bound := by positivity
  have havg : Pr[bfromGame O' (curryBloomExp k m D)
      (fun a => ProbOracleComp.simulate curryHandler (B a))] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, Pr[evalAgainstOracle O'.toPMF
        (curryBloomCheck a D (ProbOracleComp.simulate curryHandler (B a)))] := by
    rw [bfromGame, ← cylinderAcc_empty O'.toPMF O'.vals, curryBloomExp, cylinderAcc_sample_unif_eq]
    simp_rw [cylinderAcc_empty]
  rw [havg]
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, Pr[evalAgainstOracle O'.toPMF
          (curryBloomCheck a D (ProbOracleComp.simulate curryHandler (B a)))]
      ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, if a ∈ O'.fixed then (1 : ℝ) else bound := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        by_cases ha : a ∈ O'.fixed
        · rw [ite_eq_left ha]
          exact Probability.PMF.toReal_apply_le_one _ _
        · rw [ite_eq_right ha]
          exact bfrom_curryBloom_good_salt_le D O' ha (B a) (hB a)
    _ = (Fintype.card Salt : ℝ)⁻¹ *
          ((O'.fixed.card : ℝ) * 1 + ((Fintype.card Salt : ℝ) - (O'.fixed.card : ℝ)) * bound) := by
        rw [Fintype.sum_ite_mem_const O'.fixed (1 : ℝ) bound]
    _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ((P : ℝ) + (Fintype.card Salt : ℝ) * bound) := by
        have hbad : (O'.fixed.card : ℝ) ≤ (P : ℝ) := by exact_mod_cast O'.card_le
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) O'.fixed.card]
    _ = (P : ℝ) / (Fintype.card Salt : ℝ) + bound := by
        field_simp [hS_pos.ne']

end CurriedLift

section AIROM

variable {Salt X : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype X] [DecidableEq X]

/-- **AI-ROM Salted Bloom Filter Bound.** For any `1 <= P` and arbitrary real `slack`, every
`(S, T)`-`AI-ROM` adversary finds an accepted non-member `x not in D` with probability at most
`exp(log 2 * (S + slack) * (T + 1) / P) *
  (P / |Salt| + (T + 1) * (min 1 (D.card * k / m)) ^ k) + 2 ^ (-slack)`. -/
theorem airom_saltedBloom_le {k m S T P : ℕ} [Nonempty (Fin m)] (D : Finset X)
    (A : AIROMAdversary (Salt × Fin k × X) (Fin m) S Salt X) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedBloomGame k m D A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · rw [← airomGame_curryBloomExp D A]
    exact airom_to_bfrom_search_of_le (curryBloomExp k m D)
      (fun _ hB => isQueryBounded_curryBloomExp D hB) (curryAdv A) (isQueryBounded_curryAdv hA)
      hP hslack fun O' σ => bfrom_curryBloomExp_le D O' (A.online σ) (hA.online_bounded σ)
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hprob : (Game.succProbability (saltedBloomGame k m D A) : ℝ) ≤ 1 := by
      exact_mod_cast Game.succProbability_le_one (saltedBloomGame k m D A)
    have hnn : 0 ≤ Real.exp
        (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) +
          (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k) := by
      positivity
    linarith

/-- **AI-ROM Salted Bloom Filter Bound in the Standard Regime.** For arbitrary real `slack` and
`(S + slack) * (T + 1) <= P` (including `T = k = P = 0`), every `(S, T)`-`AI-ROM` adversary finds
an accepted non-member `x not in D` with probability at most
`2 * (P / |Salt| + (T + 1) * (min 1 (D.card * k / m)) ^ k) + 2 ^ (-slack)`. -/
theorem airom_saltedBloom_le_two {k m S T P : ℕ} [Nonempty (Fin m)] (D : Finset X)
    (A : AIROMAdversary (Salt × Fin k × X) (Fin m) S Salt X) (hA : A.IsQueryBounded T)
    (slack : ℝ) (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedBloomGame k m D A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le : Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := by
      have hdiv : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) ≤ 1 :=
        (div_le_one hP_pos).mpr hregime
      have hlog : Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) ≤ Real.log 2 := by
        rw [mul_assoc, mul_div_assoc]
        exact mul_le_of_le_one_right (Real.log_nonneg (by norm_num)) hdiv
      exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log two_pos)
    exact (airom_saltedBloom_le D A hA hP slack).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hprob : (Game.succProbability (saltedBloomGame k m D A) : ℝ) ≤ 1 := by
      exact_mod_cast Game.succProbability_le_one (saltedBloomGame k m D A)
    have hnn : 0 ≤ 2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
        (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k) := by
      positivity
    linarith

end AIROM

/-! ### Asymptotic `AI-ROM` Security -/

/-- **Asymptotic `AI-ROM` Salted Bloom Filter Security.** For polynomially bounded `T`, eventual
bounds `lam <= k` and `2 * D.card * k <= m`, negligible advice-to-salt ratio `S / |Salt|`, and
eventually `T`-query adversaries `A`, the false-positive probability is negligible. -/
theorem negligible_airom_saltedBloom {Salt X : ℕ → Type}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
    [∀ lam, Fintype (X lam)] [∀ lam, DecidableEq (X lam)]
    {k m S T : ℕ → ℕ} [∀ lam, Nonempty (Fin (m lam))]
    (D : ∀ lam, Finset (X lam))
    (hT : PolynomiallyBounded T)
    (hk_lb : ∀ᶠ lam in Filter.atTop, lam ≤ k lam)
    (hm_lb : ∀ᶠ lam in Filter.atTop, 2 * (D lam).card * k lam ≤ m lam)
    (hS : Negligible (fun lam => (S lam : ℝ≥0) / (Fintype.card (Salt lam) : ℝ≥0)))
    (A : ∀ lam, AIROMAdversary (Salt lam × Fin (k lam) × X lam) (Fin (m lam)) (S lam)
      (Salt lam) (X lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam => Game.succProbability
      (saltedBloomGame (k lam) (m lam) (D lam) (A lam))) := by
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedBloomGame (k lam) (m lam) (D lam) (A lam)) : ℝ) ≤
        2 * (((T lam + 1 : ℕ) : ℝ) * ((lam + 2 : ℕ) : ℝ) *
            ((S lam : ℝ) / (Fintype.card (Salt lam) : ℝ)) +
            ((T lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam) + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hk_lb, hm_lb, hA] with lam hkL hmL hAL
    have ht2 : (T lam + 1 : ℝ) * (min 1 ((((D lam).card * k lam : ℕ) : ℝ) / (m lam : ℝ))) ^ k lam ≤
        ((T lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
      have hfrac : min 1 ((((D lam).card * k lam : ℕ) : ℝ) / (m lam : ℝ)) ≤ 1 / 2 :=
        (min_le_right _ _).trans <|
          (div_le_iff₀ (Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin (m lam))))).mpr
            <| by
              linarith [show (2 : ℝ) * (((D lam).card * k lam : ℕ) : ℝ) ≤ m lam by
                exact_mod_cast (by linarith : 2 * ((D lam).card * k lam) ≤ m lam)]
      rw [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hfrac _).trans <|
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkL).trans_eq (by rw [one_div, inv_pow]))
        (by positivity)
    by_cases hS0 : S lam = 0
    · let O₀ : BitFixingOracle (Salt lam × Fin (k lam) × X lam) (Fin (m lam)) 0 :=
        ⟨∅, le_rfl, fun _ => Fin.mk 0 (by simpa using Fintype.card_pos (α := Fin (m lam)))⟩
      have hprep H : (A lam).preprocess H = fun _ => false := funext fun i => Fin.elim0 (hS0 ▸ i)
      have hb := bfrom_saltedBloom_le (P := 0) (D lam) O₀ ((A lam).online fun _ => false)
        (hAL.online_bounded _)
      simp only [Nat.cast_zero, zero_div, zero_add] at hb
      rw [show saltedBloomGame (k lam) (m lam) (D lam) (A lam) =
          bfromGame O₀ (saltedBloomExp (k lam) (m lam) (D lam)) ((A lam).online fun _ => false) by
        simp only [saltedBloomGame, airomGame, bfromGame, evalAgainstOracle,
          O₀.toPMF_of_fixed_eq_empty rfl, hprep]]
      linarith [show 0 ≤ 2 * (((T lam + 1 : ℕ) : ℝ) * ((lam + 2 : ℕ) : ℝ) *
          ((S lam : ℝ) / (Fintype.card (Salt lam) : ℝ))) +
          ((T lam + 1 : ℕ) : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ by positivity]
    · set P : ℕ := (S lam + (lam + 1)) * (T lam + 1)
      have hb := airom_saltedBloom_le_two (P := P) (D lam) (A lam) hAL ((lam + 1 : ℕ) : ℝ)
        (by simp [P])
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      have hP_le : (P : ℝ) ≤ ((T lam + 1 : ℕ) : ℝ) * ((lam + 2 : ℕ) : ℝ) * (S lam : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right (T lam + 1)
          (show S lam + (lam + 1) ≤ (lam + 2) * S lam by
            nlinarith [Nat.pos_of_ne_zero hS0])).trans_eq (by ring)
      linarith [(div_le_div_of_nonneg_right hP_le
        (Nat.cast_nonneg (Fintype.card (Salt lam)))).trans_eq (mul_div_assoc' _ _ _).symm]
  negligible eventually hle

/-! ### Unsalted Zero-Query Preprocessing Attack and Separation -/

private theorem prob_exists_accepted_eq {X : Type} [Fintype X] [DecidableEq X]
    {k m : ℕ} [Nonempty (Fin m)] (D : Finset X) (S : Finset (Fin m)) :
    Pr[uniformOracle (Fin k × X) (Fin m),
        {g | ∃ x ∈ Dᶜ, ∀ i : Fin k, g (i, x) ∈ S}] =
      1 - (1 - ((S.card : ℝ) / (m : ℝ)) ^ k) ^ (Fintype.card X - D.card) := by
  let e : ↥(Dᶜ) × Fin k ↪ Fin k × X :=
    ⟨fun p => (p.2, p.1.val), fun _ _ h =>
      Prod.ext (Subtype.ext (Prod.mk.inj h).2) (Prod.mk.inj h).1⟩
  let eqv : (↥(Dᶜ) × Fin k → Fin m) ≃ (Fin Dᶜ.card → Fin k → Fin m) :=
    (Equiv.curry ↥(Dᶜ) (Fin k) (Fin m)).trans
      (Equiv.piCongrLeft' (fun _ => Fin k → Fin m) (Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ)))
  let E : Set (Fin k → Fin m) := {v | ∀ i : Fin k, v i ∈ (S : Set (Fin m))}
  have hpre : {g : Fin k × X → Fin m | ∃ x ∈ Dᶜ, ∀ i : Fin k, g (i, x) ∈ S} =
      (fun g => eqv fun p => g (e p)) ⁻¹' {w | ∃ j : Fin Dᶜ.card, w j ∈ E} := by
    ext g
    refine ⟨fun ⟨x, hx, hg⟩ => ⟨Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ) ⟨x, hx⟩,
      fun i => ?_⟩,
      fun ⟨j, hj⟩ => ⟨((Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ)).symm j).val,
        ((Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ)).symm j).property, hj⟩⟩
    change g (e (((Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ)).symm
      (Fintype.equivFinOfCardEq (Fintype.card_coe Dᶜ) ⟨x, hx⟩)), i)) ∈ S
    rw [Equiv.symm_apply_apply]
    exact hg i
  have hE_eq : (PMF.uniformOfFintype (Fin k → Fin m)).toOuterMeasure E =
      ((S.card : ℝ≥0∞) / (m : ℝ≥0∞)) ^ k := by
    have h1 := Probability.PMF.toOuterMeasure_iid_forall (PMF.uniformOfFintype (Fin m)) S k
    rw [Probability.PMF.iid_uniformOfFintype] at h1
    rw [h1, Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin]
    congr 2
    exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun r => by simp))
  have hmap : (uniformOracle (Fin k × X) (Fin m)).map (fun g => eqv fun p => g (e p)) =
      Probability.PMF.iid (PMF.uniformOfFintype (Fin k → Fin m)) Dᶜ.card := by
    change (PMF.uniformOfFintype (Fin k × X → Fin m)).map (eqv ∘ fun g p => g (e p)) = _
    rw [← PMF.map_comp, Probability.PMF.uniformOfFintype_pi_map_comp_embedding e,
      Probability.PMF.uniformOfFintype_map_equiv eqv, Probability.PMF.iid_uniformOfFintype]
  have hex := Probability.PMF.toOuterMeasure_iid_exists
    (PMF.uniformOfFintype (Fin k → Fin m)) E Dᶜ.card
  rw [← hmap, PMF.toOuterMeasure_map_apply, ← hpre, hE_eq] at hex
  have hle1 : ((S.card : ℝ≥0∞) / (m : ℝ≥0∞)) ^ k ≤ 1 := pow_le_one₀ (by positivity)
    (ENNReal.div_le_of_le_mul (by
      rw [one_mul]
      exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ m)))
  rw [← Finset.card_compl]
  ennreal_to_real using hex

/-- Whenever an unsalted oracle `H` admits a false positive outside `D`, the zero-query
`unsaltedBloomAdversary` outputs an accepted non-member with probability `1`. -/
theorem unsaltedBloomAdversary_wins_of_exists {X : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {k m S : ℕ}
    (D : Finset X) (hS : Fintype.card X ≤ 2 ^ S) (H : Unit × Fin k × X → Fin m)
    (hex : ∃ x ∈ Dᶜ, bloomAccepts H () D x) :
    ProbComp.eval ((saltedBloomExp k m D ((unsaltedBloomAdversary D hS).online
      ((unsaltedBloomAdversary D hS).preprocess H))).run fun q => pure (H q)) =
      PMF.pure true := by
  classical
  let emb : X ↪ BitString S := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [BitString.card] using hS))
  obtain ⟨x, hxD, hacc⟩ := hex
  have hx : ∃ y : X, y ∉ D ∧ bloomAccepts H () D y := ⟨x, Finset.mem_compl.mp hxD, hacc⟩
  obtain ⟨hnot, hacc'⟩ := Classical.choose_spec hx
  unfold saltedBloomExp
  simp only [run_bind, run_sample, run_bloomCheck, unsaltedBloomAdversary,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
    (PMF.bind_const _ _)
  rw [Function.leftInverse_invFun emb.injective, dite_eq_left hx]
  simp [hnot, hacc']

/-- **Unsalted Bloom Filter Fixed-Advice Break.** Without salt (`Salt = Unit`), whenever
`|X| <= 2 ^ S` and either `k = 0` or `D` is nonempty, the zero-query `unsaltedBloomAdversary`
finds an accepted non-member `x not in D` with probability at least
`1 - (1 - 1 / m ^ k) ^ (|X| - D.card)`. -/
theorem succProbability_unsaltedBloomAdversary_ge {X : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {k m S : ℕ} [Nonempty (Fin m)]
    (D : Finset X) (hS : Fintype.card X ≤ 2 ^ S) (hnonempty : k = 0 ∨ D.Nonempty) :
    1 - (1 - 1 / (m : ℝ) ^ k) ^ (Fintype.card X - D.card) ≤
      (Game.succProbability (saltedBloomGame (Salt := Unit) k m D
        (unsaltedBloomAdversary D hS)) : ℝ) := by
  classical
  let O₀ : BitFixingOracle (Unit × Fin k × X) (Fin m) 0 :=
    ⟨∅, le_rfl, fun _ =>
      ⟨0, by exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)⟩⟩
  have hO₀ : O₀.toPMF = uniformOracle (Unit × Fin k × X) (Fin m) :=
    O₀.toPMF_of_fixed_eq_empty rfl
  have hgame_ge : Pr[uniformOracle (Unit × Fin k × X) (Fin m),
      {H | ∃ x ∈ Dᶜ, bloomAccepts H () D x}] ≤
      (Game.succProbability (saltedBloomGame (Salt := Unit) k m D
        (unsaltedBloomAdversary D hS)) : ℝ) := by
    have henn : (uniformOracle (Unit × Fin k × X) (Fin m)).toOuterMeasure
        {H | ∃ x ∈ Dᶜ, bloomAccepts H () D x} ≤
        saltedBloomGame (Salt := Unit) k m D (unsaltedBloomAdversary D hS) true := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, saltedBloomGame, airomGame,
        PMF.bind_apply, tsum_fintype]
      refine Finset.sum_le_sum fun H _ => ?_
      by_cases hx : ∃ x ∈ Dᶜ, bloomAccepts H () D x
      · rw [Set.indicator_of_mem hx, unsaltedBloomAdversary_wins_of_exists D hS H hx,
          PMF.pure_apply_self, mul_one]
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
    ennreal_to_real using henn
  have hplant := congrArg (fun ν : PMF (Unit × Fin k × X → Fin m) =>
    Pr[ν, {H | ∃ x ∈ Dᶜ, bloomAccepts H () D x}])
    (toPMF_bind_plantNonMembers O₀ () D (fun _ _ _ => by simp [O₀])).symm
  rw [hO₀] at hplant
  refine le_trans ?_ hgame_ge
  rw [hplant, PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq fun _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (Probability.PMF.toOuterMeasure_ne_top _ _),
    tsum_fintype]
  refine (Finset.sum_le_sum fun H _ => ?_).trans_eq'
    (by rw [← Finset.sum_mul,
      Probability.PMF.sum_toReal (uniformOracle (Unit × Fin k × X) (Fin m)), one_mul])
  rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply,
    show (plantNonMembers () D H) ⁻¹' {H' | ∃ x ∈ Dᶜ, bloomAccepts H' () D x} =
      {g | ∃ x ∈ Dᶜ, ∀ i : Fin k, g (i, x) ∈ bloomBits H () D} from
      Set.ext fun g => exists_congr fun x => and_congr_right fun hx => forall_congr' fun i => by
        simp [bloomBits_plantNonMembers, plantNonMembers, Finset.mem_compl.mp hx],
    prob_exists_accepted_eq D (bloomBits H () D)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)
  have hp_lb : 1 / (m : ℝ) ^ k ≤ (((bloomBits H () D).card : ℝ) / (m : ℝ)) ^ k := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · obtain ⟨y, hy⟩ := hnonempty.resolve_left hk0
      have h1 : 1 ≤ (bloomBits H () D).card := Finset.card_pos.mpr
        ⟨H ((), ⟨0, Nat.pos_of_ne_zero hk0⟩, y),
          bloomAccepts_of_mem H () hy ⟨0, Nat.pos_of_ne_zero hk0⟩⟩
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast h1) hm_pos.le) k
  have hp_ub : (((bloomBits H () D).card : ℝ) / (m : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one hm_pos).mpr
      (by exact_mod_cast (by simpa using Finset.card_le_univ (bloomBits H () D) : _ ≤ m)))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hp_ub) (sub_le_sub_left hp_lb 1) _) 1) ENNReal.toReal_nonneg

/-! ### Concrete Separation Witness -/

/-- **Salted vs. Unsalted Bloom Filter Separation.** On `X = BitString 10`, `D = {0}`, `k = 3`,
`m = 8`, `S = 10`, and `T = 0` online queries: the zero-query `unsaltedBloomAdversary` breaks the
unsalted (`Salt = Unit`) Bloom filter with probability at least `1 / 2`, whereas every
`(10, 0)`-`AI-ROM` adversary against the salted filter with `Salt = BitString 20` succeeds with
probability strictly below `1 / 4`. -/
theorem salted_vs_unsalted_bloom_separation :
    let D : Finset (BitString 10) := {fun _ => false}
    (∃ (hS : Fintype.card (BitString 10) ≤ 2 ^ 10),
      (unsaltedBloomAdversary (k := 3) (m := 8) D hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedBloomGame (Salt := Unit) 3 8 D
          (unsaltedBloomAdversary (k := 3) (m := 8) D hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 20 × Fin 3 × BitString 10) (Fin 8) 10
        (BitString 20) (BitString 10)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedBloomGame 3 8 D A) : ℝ) < 1 / 4) := by
  intro D
  constructor
  · have hS : Fintype.card (BitString 10) ≤ 2 ^ 10 := by simp
    refine ⟨hS, isQueryBounded_unsaltedBloomAdversary D hS, ?_⟩
    have h := succProbability_unsaltedBloomAdversary_ge (k := 3) (m := 8) D hS
      (Or.inr (Finset.singleton_nonempty _))
    have hcard : Fintype.card (BitString 10) - D.card = 1023 := by simp [D]
    rw [hcard] at h
    rw [Game.coe_succProbability]
    push_cast at h
    have hhalf := one_sub_pow_le_half (p := (1 : ℝ) / (8 : ℝ) ^ 3) (k := 1023)
      (by norm_num) (by norm_num)
    exact (by norm_num : (1 / 2 : ℝ) = 1 - 1 / 2).trans_le
      ((sub_le_sub_left hhalf 1).trans (by simpa using h))
  · intro A hA
    have hD_card : D.card = 1 := Finset.card_singleton _
    have h := airom_saltedBloom_le_two (k := 3) (m := 8) (S := 10) (T := 0) (P := 14)
      D A hA 4 (by norm_num)
    have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card (n := 20)
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hD_card, h2pow] at h
    have hmin : min (1 : ℝ) (((1 * 3 : ℕ) : ℝ) / (8 : ℝ)) ≤ 3 / 8 := by
      exact (min_le_right _ _).trans_eq (by norm_num)
    have hpow : (min (1 : ℝ) (((1 * 3 : ℕ) : ℝ) / (8 : ℝ))) ^ 3 ≤ (3 / 8 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hmin 3
    linarith

/-! ### Non-Vacuity and Cheating-Satisfiability Witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (BitString 4 × Fin 2 × BitString 4) (Fin 8) 0)
      (saltedBloomExp 2 8 (∅ : Finset (BitString 4)))
      (fun _ => pure (fun _ => false))) : ℝ) ≤ 0 :=
  (bfrom_saltedBloom_le _ _ _ fun _ => .pure _ 0).trans_eq (by simp)

private example
    (A : AIROMAdversary (BitString 4 × Fin 0 × BitString 4) (Fin 8) 0
      (BitString 4) (BitString 4))
    (hA : A.IsQueryBounded 0) :
    (Game.succProbability (saltedBloomGame 0 8 (∅ : Finset (BitString 4)) A) : ℝ) ≤
      2 * (0 + 1) + (2 : ℝ) ^ (-(-1 : ℝ)) := by
  have h := airom_saltedBloom_le_two (P := 0) (∅ : Finset (BitString 4)) A hA (-1) (by simp)
  simpa using h

private example :
    ∃ A : ∀ lam, AIROMAdversary (BitString lam × Fin lam × BitString (lam + 1))
        (Fin (2 * lam ^ 2 + 1)) lam (BitString lam) (BitString (lam + 1)),
      (∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded lam) ∧
      Negligible (fun lam => Game.succProbability
        (saltedBloomGame lam (2 * lam ^ 2 + 1)
          ({fun _ => false} : Finset (BitString (lam + 1))) (A lam))) := by
  let A : ∀ lam, AIROMAdversary (BitString lam × Fin lam × BitString (lam + 1))
      (Fin (2 * lam ^ 2 + 1)) lam (BitString lam) (BitString (lam + 1)) :=
    fun _ => { preprocess := fun _ _ => false, online := fun _ _ => pure fun _ => false }
  have hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded lam :=
    Filter.Eventually.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ _
  have hS : Negligible (fun lam => (lam : ℝ≥0) / (Fintype.card (BitString lam) : ℝ≥0)) := by
    have hle : ∀ (lam : ℕ), (lam : ℝ≥0) / (Fintype.card (BitString lam) : ℝ≥0) ≤
        (lam : ℝ≥0) / (2 : ℝ≥0) ^ lam := fun lam => by
      simp
    negligible using hle
  refine ⟨A, hA, negligible_airom_saltedBloom
    (k := fun lam => lam) (m := fun lam => 2 * lam ^ 2 + 1)
    (S := fun lam => lam) (T := fun lam => lam)
    (fun _ => {fun _ => false})
    PolynomiallyBounded.id
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun lam => by
      simp only [Finset.card_singleton]
      nlinarith)
    hS A hA⟩

private example :
    let D : Finset (BitString 4) := {fun _ => false}
    let A : AIROMAdversary (BitString 4 × Fin 2 × BitString 4) (Fin 8) 0
        (BitString 4) (BitString 4) :=
      { preprocess := fun _ i => i.elim0, online := fun _ _ => pure fun _ => false }
    (∀ (H : BitString 4 × Fin 2 × BitString 4 → Fin 8) (a : BitString 4),
      bloomAccepts H a D (fun _ => false)) ∧
    Game.succProbability (saltedBloomGame 2 8 D A) = 0 := by
  intro D A
  refine ⟨fun H a => bloomAccepts_of_mem H a (Finset.mem_singleton_self _), ?_⟩
  have hgame : saltedBloomGame 2 8 D A = PMF.pure false := by
    unfold saltedBloomGame airomGame saltedBloomExp A
    simp only [run_bind, run_sample, run_bloomCheck, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    simp [D]
  rw [hgame]
  simp [Game.succProbability]

end Cslib.Crypto.AIROM.SaltedBloom
