/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle MAC Unforgeability in `BF-ROM` and `AI-ROM`

This module formalizes existential/strong unforgeability under adaptive chosen-message attacks
(EUF-CMA, coinciding with SUF-CMA for deterministic MACs) for the salted random-oracle MAC
`H(a, k, m)` in the bit-fixing random oracle model (`BF-ROM`) and the auxiliary-input random
oracle model (`AI-ROM`), reusing the presampling engine of `CslibFrontier.Crypto.Models.AIROM.Core`.
It also gives a zero-online-query preprocessing attack on the unsalted MAC (`Salt = Unit`) and a
concrete separation witness showing that salting is necessary against large advice.

## Main definitions

* `Cslib.Crypto.AIROM.saltedMacLoop`: adaptive `r`-signing-query interaction loop against
  `H(a, k, m)` with arbitrary adversary state `State`.
* `Cslib.Crypto.AIROM.saltedMacExp`, `Cslib.Crypto.AIROM.saltedMacGame`: the salted MAC
  chosen-message forgery experiment and its `AI-ROM` game.
* `Cslib.Crypto.AIROM.unsaltedMacTableAdversary`: zero-RO-query, one-signing-query preprocessing
  adversary storing a tag-to-tag lookup table for the unsalted MAC `H((), k, m)`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedMac_le`: concrete `(P, T)`-`BF-ROM` forgery upper bound
  `P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / |R|`.
* `Cslib.Crypto.AIROM.airom_saltedMac_le`, `Cslib.Crypto.AIROM.airom_saltedMac_le_two`: concrete
  `(S, T)`-`AI-ROM` forgery upper bounds obtained via `airom_to_bfrom_search_of_le`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedMac`: asymptotic unforgeability for polynomially
  bounded `(q, T)` and arbitrary advice `S` satisfying
  `(S n + n + 1) * 2 ^ n <= |Salt n| * |K n|`.
* `Cslib.Crypto.AIROM.succProbability_unsaltedMacTableAdversary_ge`: lower bound on the unsalted
  zero-RO-query table attack probability.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_mac_separation`: concrete separation witness on
  `K = R = BitString 3`, `M = Bool`, `S = 24`, `q = 1`, `T = 0` (`>= 1/2` unsalted vs `< 1/2`
  for `Salt = BitString 30`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Salted Random-Oracle MAC Experiment -/

/-- Adaptive `r`-signing-query loop for the salted random-oracle MAC `H(a, k, m)`.
At each round, `B (a, st)` either requests a signature `Sum.inl (m, st')` (answered with
`H(a, k, m)` while prepending `m` to `log`) or submits a forgery `Sum.inr (m, t)` (accepted iff
`m not in log` and `H(a, k, m) = t`). If all `r` signing queries are spent and `B` requests another
signature, the experiment rejects with `false`. -/
@[expose] public noncomputable def saltedMacLoop {Salt K M R State : Type}
    [DecidableEq M] [DecidableEq R] (a : Salt) (k : K)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ℕ → List M → Option (State × R) → ProbOracleComp (fun _ : Salt × K × M => R) Bool
  | r, log, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr (m, t) =>
      let t' ← ProbOracleComp.query (a, k, m)
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← ProbOracleComp.query (a, k, m)
        saltedMacLoop a k B r' (m :: log) (some (st', t))

/-- Salted random-oracle MAC EUF-CMA experiment with `q` signing queries: sample a public salt
`a` uniform in `Salt` and secret key `k` uniform in `K`, then run
`saltedMacLoop a k B q [] none`. -/
@[expose] public noncomputable def saltedMacExp {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq R] (q : ℕ)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ProbOracleComp (fun _ : Salt × K × M => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedMacLoop a k B q [] none

/-- The `AI-ROM` EUF-CMA game for the salted random-oracle MAC `H(a, k, m)`. -/
@[expose] public noncomputable def saltedMacGame {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × K × M) R S (Salt × Option (State × R)) ((M × State) ⊕ (M × R))) :
    Game :=
  airomGame (saltedMacExp q) A

private theorem isQueryBounded_saltedMacLoop {Salt K M R State : Type}
    [DecidableEq M] [DecidableEq R] {T : ℕ} (a : Salt) (k : K)
    {B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × R)),
      (saltedMacLoop a k B r log st).IsQueryBounded ((r + 1) * (T + 1))
  | 0, log, st => by
    unfold saltedMacLoop
    refine ((hB (a, st)).bind (m := 1) fun resp => ?_).mono (by simp)
    cases resp with
    | inr p => exact (IsQueryBounded.query (a, k, p.1)).bind fun _ => .pure _ 0
    | inl _ => exact .pure false 1
  | r' + 1, log, st => by
    unfold saltedMacLoop
    have heq : T + (1 + (r' + 1) * (T + 1)) = (r' + 2) * (T + 1) := by ring
    refine ((hB (a, st)).bind fun resp => ?_).mono heq.le
    cases resp with
    | inr p =>
      exact ((IsQueryBounded.query (a, k, p.1)).bind fun _ => .pure _ 0).mono (by omega)
    | inl p =>
      exact (IsQueryBounded.query (a, k, p.1)).bind fun t =>
        isQueryBounded_saltedMacLoop a k hB r' (p.1 :: log) (some (p.2, t))

/-- `saltedMacExp q` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 1))`-query
experiment. -/
public theorem isQueryBounded_saltedMacExp {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq R] {q T : ℕ}
    {B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedMacExp q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold saltedMacExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedMacLoop a k hB q [] none

/-! ### Private Slice-Planting and Blind Simulation Helpers -/

section Helpers

variable {Salt K M R State : Type}

private noncomputable def blindMacLoop [DecidableEq M] [DecidableEq R]
    (H : Salt × K × M → R) (a : Salt)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ℕ → List M → Option (State × R) → ProbOracleComp (fun _ : M => R) Bool
  | r, log, st => do
    let resp ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x))
    match resp with
    | Sum.inr (m, t) =>
      let t' ← ProbOracleComp.query m
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← ProbOracleComp.query m
        blindMacLoop H a B r' (m :: log) (some (st', t))

private theorem cylinderAcc_verify_le
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    (log : List M) (z : M → R) (m : M) (t : R) :
    cylinderAcc (uniformOracle M R) log.toFinset z
      (ProbOracleComp.query m >>= fun t' => pure (decide (m ∉ log ∧ t' = t))) ≤
      (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  by_cases hm : m ∈ log.toFinset
  · have hml : m ∈ log := List.mem_toFinset.mp hm
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) ≤ _
    rw [cylinderAcc_query_inr_mem _ z hm]
    simp only [hml, not_true_eq_false, false_and, decide_false, cylinderAcc_pure_false]
    positivity
  · have hml : m ∉ log := fun h => hm (List.mem_toFinset.mpr h)
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) ≤ _
    rw [cylinderAcc_split_coord _ z hm, Finset.sum_eq_single t]
    · simp only [hml, not_false_eq_true, true_and, decide_true, cylinderAcc_pure_true,
        uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hm, pow_succ]
      have : (1 : ℝ) / ((Fintype.card R : ℝ) ^ log.toFinset.card * (Fintype.card R : ℝ)) =
          1 / (Fintype.card R : ℝ) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) := by
        field_simp [hR_pos.ne']
      exact this.le
    · intro y _ hne
      simp [hne, cylinderAcc_pure_false]
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem cylinderAcc_blindMacLoop_le
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    (H : Salt × K × M → R) (a : Salt)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × R)) (z : M → R),
      cylinderAcc (uniformOracle M R) log.toFinset z (blindMacLoop H a B r log st) ≤
        (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card)
  | 0, log, st, z => by
    unfold blindMacLoop
    refine cylinderAcc_sample_le _ _ _ _ _ ?_
    rintro (p | p)
    · rw [cylinderAcc_pure_false]
      positivity
    · exact cylinderAcc_verify_le log z p.1 p.2
  | r' + 1, log, st, z => by
    have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    unfold blindMacLoop
    refine cylinderAcc_sample_le _ _ _ _ _ ?_
    rintro (⟨m, st'⟩ | ⟨m, t⟩)
    · change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) ≤ _
      by_cases hm : m ∈ log.toFinset
      · have hfin : (m :: log).toFinset = log.toFinset := by
          ext x
          simp only [List.toFinset_cons, Finset.mem_insert, or_iff_right_iff_imp]
          exact fun h => h ▸ hm
        rw [cylinderAcc_query_inr_mem _ z hm]
        simpa only [hfin] using cylinderAcc_blindMacLoop_le H a B r' (m :: log) (some (st', z m)) z
      · rw [cylinderAcc_split_coord _ z hm]
        calc ∑ y : R, cylinderAcc (uniformOracle M R) (insert m log.toFinset)
                (Function.update z m y) (blindMacLoop H a B r' (m :: log) (some (st', y)))
            ≤ ∑ _y : R, (1 / (Fintype.card R : ℝ)) *
                (1 / (Fintype.card R : ℝ) ^ (log.toFinset.card + 1)) := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hstep := cylinderAcc_blindMacLoop_le H a B r' (m :: log) (some (st', y))
                (Function.update z m y)
              rwa [List.toFinset_cons, Finset.card_insert_of_notMem hm] at hstep
          _ = (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
              field_simp [hR_pos.ne']
    · exact cylinderAcc_verify_le log z m t

private def hitMacLoop
    [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (f : M → R) (a : Salt) (k : K)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ℕ → Option (State × R) → ProbComp Bool
  | r, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if hit then return true
    else match resp with
      | Sum.inr _ => return false
      | Sum.inl (m, st') =>
        match r with
        | 0 => return false
        | r' + 1 => hitMacLoop H f a k B r' (some (st', f m))

private theorem abs_saltedMacLoop_plant_sub_blind_le
    [DecidableEq Salt] [DecidableEq K] [DecidableEq M] [DecidableEq R]
    (H : Salt × K × M → R) (f : M → R) (a : Salt) (k : K)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × R)),
      |Pr[(saltedMacLoop a k B r log st).run fun x => pure (plantOracle a k H f x)] -
        Pr[(blindMacLoop H a B r log st).run fun m => pure (f m)]| ≤
          Pr[hitMacLoop H f a k B r st]
  | r, log, st => by
    let c₁ : (M × State) ⊕ (M × R) → ProbOracleComp (fun _ : Salt × K × M => R) Bool
      | .inr (m, t) => ProbOracleComp.query (a, k, m) >>= fun t' => pure (decide (m ∉ log ∧ t' = t))
      | .inl (m, st') => match r with
        | 0 => pure false
        | r' + 1 => ProbOracleComp.query (a, k, m) >>= fun t =>
            saltedMacLoop a k B r' (m :: log) (some (st', t))
    let c₂ : (M × State) ⊕ (M × R) → ProbOracleComp (fun _ : Salt × K × M => R) Bool
      | .inr (m, t) => ProbOracleComp.sample (pure (decide (m ∉ log ∧ f m = t)))
      | .inl (m, st') => match r with
        | 0 => pure false
        | r' + 1 => ProbOracleComp.sample
            ((blindMacLoop H a B r' (m :: log) (some (st', f m))).run fun m => pure (f m))
    have hhit : Pr[hitMacLoop H f a k B r st] =
        Pr[evalFlag H a k false (B (a, st)) (fun resp => match resp with
          | .inr _ => pure false
          | .inl (m, st') => match r with
            | 0 => pure false
            | r' + 1 => hitMacLoop H f a k B r' (some (st', f m)))] := by
      cases r
      · exact congrArg (Pr[·]) (by simp [hitMacLoop, evalFlag])
      · rw [hitMacLoop]
        rfl
    have hblind : Pr[(blindMacLoop H a B r log st).run fun m => pure (f m)] =
        Pr[(B (a, st) >>= c₂).run fun x => pure (H x)] := by
      rw [blindMacLoop, run_bind, run_sample, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext ?_))
      rintro (⟨m, st'⟩ | ⟨m, t⟩) <;>
        cases r <;> simp [c₂, run_bind, run_query, run_pure, run_sample]
    rw [saltedMacLoop, hhit, hblind]
    refine abs_plant_step_le H f a k c₁ c₂ _ ?_
    rintro (⟨m, st'⟩ | ⟨m, t⟩)
    · cases r with
      | zero => simp [c₁, c₂, run_pure]
      | succ r' =>
        simpa [c₁, c₂, plantOracle, run_bind, run_query, run_sample] using
          abs_saltedMacLoop_plant_sub_blind_le H f a k B r' (m :: log) (some (st', f m))
    · simp [c₁, c₂, plantOracle, run_query, run_pure]

private theorem sum_hitMacLoop_le
    [Fintype K] [DecidableEq Salt] [DecidableEq K]
    {T : ℕ} (H : Salt × K × M → R) (f : M → R) (a : Salt)
    {B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × R)),
      ∑ k : K, Pr[hitMacLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    have heq (k : K) : hitMacLoop H f a k B 0 st =
        evalFlag H a k false (B (a, st)) (fun _ => pure false) := by
      unfold hitMacLoop evalFlag
      congr 1
      funext ⟨resp, hit⟩
      cases hit <;> cases resp <;> rfl
    simp_rw [heq]
    simpa using sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, st => by
    unfold hitMacLoop
    refine (sum_evalFlag_le H a (hB (a, st))
      (fun k resp => match resp with
        | .inr _ => pure false
        | .inl (m, st') => hitMacLoop H f a k B r' (some (st', f m)))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by push_cast; ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl p => exact sum_hitMacLoop_le H f a hB r' (some (p.2, f p.1))

end Helpers

/-! ### Main `BF-ROM` and `AI-ROM` Security Bounds -/

/-- **BF-ROM Salted MAC Unforgeability Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x K x M -> R`, every adaptive `q`-signing-query adversary making at most `T` random-oracle
queries per round forges a fresh message-tag pair in `saltedMacExp q` with probability at most
`P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / |R|`. -/
public theorem bfrom_saltedMac_le {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {P q T : ℕ} (O : BitFixingOracle (Salt × K × M) R P)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedMacExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        1 / (Fintype.card R : ℝ) := by
  let : Fintype (Salt × K × M → R) := Pi.instFintype
  have hsplit : (Game.succProbability (bfromGame O (saltedMacExp q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H : Salt × K × M → R, (O.toPMF H).toReal *
          (Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)] - 0) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [sub_zero, saltedMacExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun H _ => by ring)
  rw [hsplit]
  exact (le_abs_self _).trans <| bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindMacLoop H a B q [] none).run fun m => pure (f m)])
    (fun a k H f => Pr[hitMacLoop H f a k B q none])
    (fun _ _ => 0)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun a k H f => abs_saltedMacLoop_plant_sub_blind_le H f a k B q [] none)
    (fun a H f => sum_hitMacLoop_le H f a hB q none)
    (fun a H => by
      simpa only [sub_zero, cylinderAcc_empty, evalAgainstOracle,
        Probability.PMF.bind_apply_toReal, List.toFinset_nil, Finset.card_empty, pow_zero,
        div_one, mul_one, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] using
        cylinderAcc_blindMacLoop_le H a B q [] none (fun _ => Classical.choice ‹Nonempty R›))

/-- **AI-ROM Salted MAC Unforgeability Bound.** Every `(S, T)`-`AI-ROM` adversary making at most
`q` signing queries and `T` random-oracle queries per round forges in `saltedMacGame q` with
probability at most
`exp(log 2 * (S + slack) * (q + 1) * (T + 1) / P) *
  (P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / |R|) + 2 ^ (-slack)`. -/
public theorem airom_saltedMac_le {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × M) R S (Salt × Option (State × R)) ((M × State) ⊕ (M × R)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedMacGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedMacExp q) (fun _ hB => isQueryBounded_saltedMacExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMac_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted MAC Unforgeability Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + 1) <= P`.** -/
public theorem airom_saltedMac_le_two {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × M) R S (Salt × Option (State × R)) ((M × State) ⊕ (M × R)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedMacGame q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hT_pos : (0 : ℝ) < (((q + 1) * (T + 1) : ℕ) : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hexp_le :
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
      _ = 2 := Real.exp_log two_pos
  exact (airom_saltedMac_le A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)

/-- **Asymptotic `AI-ROM` Salted MAC Unforgeability.** For polynomially bounded signing queries `q`
and per-round random-oracle queries `T`, and any advice schedule `S` eventually satisfying
`(S n + n + 1) * 2 ^ n <= |Salt n| * |K n|` together with `2 ^ n <= |K n|` and `2 ^ n <= |R n|`,
every `(S n, T n)`-`AI-ROM` adversary family has negligible forgery probability. -/
public theorem negligible_airom_saltedMac
    {Salt K M R State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop,
      (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × M n) (R n) (S n)
      (Salt n × Option (State n × R n)) ((M n × State n) ⊕ (M n × R n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedMacGame (q n) (A n))) := by
  let poly : ℕ → ℕ := fun n => 2 * (2 * ((q n + 1) * (T n + 1)) + 1)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      (((PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul (hT.add (.const 1)))).add
        (.const 1))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedMacGame (q n) (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSK, hK, hR] with n hSKn hKn hRn
    set P : ℕ := (S n + (n + 1)) * ((q n + 1) * (T n + 1))
    have hregime : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤
        (P : ℝ) := by
      dsimp only [P]
      cast_linarith
    have hb := airom_saltedMac_le_two (A n) (hA n) (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
      hregime
    have hSK' : ((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        (Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ) := by
      rw [add_assoc] at hSKn
      exact_mod_cast hSKn
    have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
    have hR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hRn
    have ht1 : (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤
        (((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (P : ℝ) * (2 : ℝ) ^ n
          = (((q n + 1) * (T n + 1) : ℕ) : ℝ) * (((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
            dsimp only [P]
            push_cast
            ring
        _ ≤ _ := by gcongr
    have ht2 : (((q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) ≤
        (((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
      (by gcongr; omega : _ ≤ (((q n + 1) * (T n + 1) : ℕ) : ℝ) / (Fintype.card (K n) : ℝ)).trans
        (by gcongr)
    have ht3 : 1 / (Fintype.card (R n) : ℝ) ≤ 1 / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    refine hb.trans_eq' rfl |>.trans ?_
    have hrhs : 2 * ((((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n +
          (((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) =
          (poly n : ℝ) / (2 : ℝ) ^ n := by
      dsimp only [poly]
      push_cast
      ring
    linarith
  negligible eventually hle

/-! ### Unsalted Fixed-Advice Zero-RO-Query Separation Witness -/

private noncomputable def unsaltedMacEmb {R : Type} [Fintype R] [DecidableEq R]
    {S : ℕ} (hS : Fintype.card (R → R) ≤ 2 ^ S) : (R → R) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

private noncomputable def unsaltedMacTable {K M R : Type} [Nonempty R]
    (m0 m1 : M) (H : Unit × K × M → R) : R → R :=
  open scoped Classical in
  Function.extend (fun k : K => H ((), k, m0)) (fun k => H ((), k, m1))
    fun _ => Classical.choice ‹Nonempty R›

/-- Zero-RO-query, one-signing-query preprocessing adversary against the unsalted MAC
`H((), k, m)`: when `|R -> R| <= 2 ^ S`, `preprocess H` records a table mapping each tag `t` in the
image of `k |-> H((), k, m0)` to `H((), k, m1)` for a chosen preimage `k`. Online, the adversary
requests a signature on `m0` and outputs `(m1, table t0)` with zero random-oracle queries. -/
public noncomputable def unsaltedMacTableAdversary {K M R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R]
    (m0 m1 : M) {S : ℕ} (hS : Fintype.card (R → R) ≤ 2 ^ S) :
    AIROMAdversary (Unit × K × M) R S (Unit × Option (Unit × R)) ((M × Unit) ⊕ (M × R)) where
  preprocess H := unsaltedMacEmb hS (unsaltedMacTable m0 m1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (m0, ()))
    | some (_, t0) => pure (Sum.inr (m1, Function.invFun (unsaltedMacEmb hS) σ t0))

/-- `unsaltedMacTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedMacTableAdversary_isQueryBounded {K M R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R]
    (m0 m1 : M) {S : ℕ} (hS : Fintype.card (R → R) ≤ 2 ^ S) :
    (unsaltedMacTableAdversary (K := K) m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedMacTableAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

/-- **Unsalted MAC Fixed-Advice Break.** Whenever `m0 != m1` and `|R -> R| <= 2 ^ S`, the
zero-RO-query, one-signing-query `unsaltedMacTableAdversary` breaks the unsalted (`Salt = Unit`) MAC
with probability at least `(|R| / |K|) * (1 - (1 - 1 / |R|) ^ |K|)`. -/
public theorem succProbability_unsaltedMacTableAdversary_ge {K M R : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {m0 m1 : M} (hne : m0 ≠ m1) {S : ℕ} (hS : Fintype.card (R → R) ≤ 2 ^ S) :
    ((Fintype.card R : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedMacGame (Salt := Unit) 1
        (unsaltedMacTableAdversary (K := K) m0 m1 hS)) : ℝ) := by
  classical
  have hwin_eq (H : Unit × K × M → R) :
      Pr[(saltedMacExp 1 ((unsaltedMacTableAdversary (K := K) m0 m1 hS).online
        ((unsaltedMacTableAdversary (K := K) m0 m1 hS).preprocess H))).run fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if H ((), k, m1) = unsaltedMacTable m0 m1 H (H ((), k, m0)) then (1 : ℝ) else 0 := by
    have hrun_unit (k : K) :
        Pr[(saltedMacLoop () k ((unsaltedMacTableAdversary (K := K) m0 m1 hS).online
          ((unsaltedMacTableAdversary (K := K) m0 m1 hS).preprocess H)) 1 [] none).run
          fun x => pure (H x)] =
          if H ((), k, m1) = unsaltedMacTable m0 m1 H (H ((), k, m0)) then (1 : ℝ) else 0 := by
      unfold saltedMacLoop unsaltedMacTableAdversary
      dsimp only
      simp only [run_bind]
      unfold saltedMacLoop
      rw [Function.leftInverse_invFun (unsaltedMacEmb hS).injective (unsaltedMacTable m0 m1 H)]
      by_cases h : H ((), k, m1) = unsaltedMacTable m0 m1 H (H ((), k, m0)) <;> simp [h, hne.symm]
    unfold saltedMacExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hrun_unit,
      ← Finset.mul_sum]
  let e : K ↪ Unit × K × M := ⟨fun k => ((), k, m0), fun _ _ h => by simpa using h⟩
  rw [Game.coe_succProbability, saltedMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hwin_eq]
  have hexp : ∑ H : Unit × K × M → R, (uniformOracle (Unit × K × M) R H).toReal *
      ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) =
      (Fintype.card R : ℝ) * (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) := by
    convert expected_image_card_uniformOracle e
  have hlhs : ((Fintype.card R : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H : Unit × K × M → R,
        (uniformOracle (Unit × K × M) R H).toReal *
          ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) := by
    rw [hexp]
    ring
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (image_card_le_sum_extend (fun k : K => H ((), k, m0)) (fun k _ => H ((), k, m1))
      (fun _ => Classical.choice ‹Nonempty R›)) (by positivity))
    ENNReal.toReal_nonneg

/-- **Salted vs. Unsalted Separation Witness.** On `K = R = BitString 3`, `M = Bool`, `S = 24`,
`q = 1`, and `T = 0` online random-oracle queries: the unsalted (`Salt = Unit`) MAC is broken with
probability at least `1 / 2` by `unsaltedMacTableAdversary false true`, whereas every
`(24, 0)`-`AI-ROM` adversary against the salted MAC with `Salt = BitString 30` has forgery
probability strictly below `1 / 2`. -/
public theorem salted_vs_unsalted_mac_separation :
    (∃ (hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24),
      (unsaltedMacTableAdversary (K := BitString 3) false true hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedMacGame (Salt := Unit) 1
        (unsaltedMacTableAdversary (K := BitString 3) false true hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 30 × BitString 3 × Bool) (BitString 3) 24
        (BitString 30 × Option (State × BitString 3))
        ((Bool × State) ⊕ (Bool × BitString 3))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedMacGame 1 A) : ℝ) < 1 / 2) := by
  constructor
  · have hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24 := by simp [BitString]
    refine ⟨hS, unsaltedMacTableAdversary_isQueryBounded false true hS, ?_⟩
    have h := succProbability_unsaltedMacTableAdversary_ge (K := BitString 3)
      (m0 := false) (m1 := true) Bool.false_ne_true hS
    have hcard : Fintype.card (BitString 3) = 8 := by simp [BitString]
    rw [hcard] at h
    exact le_trans (by norm_num) h
  · intro State A hA
    have h := airom_saltedMac_le_two (q := 1) (T := 0) (P := 56) (slack := 4)
      A hA (by norm_num) (by norm_num)
    have hS_card : Fintype.card (BitString 30) = 2 ^ 30 := by simp [BitString]
    have hK_card : Fintype.card (BitString 3) = 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hS_card, hK_card, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end Cslib.Crypto.AIROM
