/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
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

private def plantSlice [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (s : Finset M) [DecidablePred (· ∈ s)]
    (H : Salt × K × M → R) (f : M → R) : Salt × K × M → R :=
  fun x => if x.1 = a ∧ x.2.1 = k ∧ x.2.2 ∈ s then f x.2.2 else H x

private def plantOracle [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (H : Salt × K × M → R) (f : M → R) : Salt × K × M → R :=
  fun x => if x.1 = a ∧ x.2.1 = k then f x.2.2 else H x

private theorem toPMF_bind_plantSlice
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × M) R P) (a : Salt) (k : K) :
    ∀ (s : Finset M), (∀ m ∈ s, (a, k, m) ∉ O.fixed) →
      (O.toPMF.bind fun H => (uniformOracle M R).map fun f => plantSlice a k s H f) = O.toPMF := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    have h0 (H : Salt × K × M → R) :
        ((uniformOracle M R).map fun f => plantSlice a k ∅ H f) = PMF.pure H := by
      ext y
      have heq (f : M → R) : plantSlice a k ∅ H f = H := funext fun _ => by simp [plantSlice]
      simp only [PMF.map_apply, heq, PMF.pure_apply, tsum_fintype]
      by_cases hy : y = H
      · simp only [hy, ↓reduceIte]
        exact (tsum_fintype (uniformOracle M R)).symm.trans (PMF.tsum_coe _)
      · simp [hy]
    exact (congrArg (O.toPMF.bind ·) (funext h0)).trans (PMF.bind_pure _)
  | @insert m s hms ih =>
    intro hdisj
    have hm : (a, k, m) ∉ O.fixed := hdisj m (Finset.mem_insert_self m s)
    have hcomm (H : Salt × K × M → R) (f : M → R) (y : R) :
        plantSlice a k (insert m s) H (Function.update f m y) =
          plantSlice a k s (Function.update H (a, k, m) y) f := by
      funext ⟨a', k', m'⟩
      by_cases h0 : (a', k', m') = (a, k, m)
      · obtain ⟨rfl, rfl, rfl⟩ := h0
        simp [plantSlice, hms]
      · simp only [plantSlice, Finset.mem_insert, Function.update_of_ne h0]
        by_cases h2 : a' = a ∧ k' = k ∧ m' ∈ s
        · have hm' : m' ≠ m := fun h => hms (h ▸ h2.2.2)
          simp [h2, Function.update_of_ne hm']
        · have h1 : ¬ (a' = a ∧ k' = k ∧ (m' = m ∨ m' ∈ s)) := by
            rintro ⟨rfl, rfl, rfl | hms'⟩ <;> [exact h0 rfl; exact h2 ⟨rfl, rfl, hms'⟩]
          simp [h2, h1]
    have hstep (H : Salt × K × M → R) :
        ((uniformOracle M R).map fun f => plantSlice a k (insert m s) H f) =
          (PMF.uniformOfFintype R).bind fun y =>
            (uniformOracle M R).map fun f =>
              plantSlice a k s (Function.update H (a, k, m) y) f := by
      conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update m]
      simp only [uniformOracle, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, hcomm]
    calc (O.toPMF.bind fun H => (uniformOracle M R).map fun f => plantSlice a k (insert m s) H f)
        = (O.toPMF.bind fun H => (PMF.uniformOfFintype R).bind fun y =>
            (uniformOracle M R).map fun f => plantSlice a k s (Function.update H (a, k, m) y) f) :=
          congrArg (O.toPMF.bind ·) (funext hstep)
      _ = ((O.toPMF.bind fun H => (PMF.uniformOfFintype R).map fun y =>
            Function.update H (a, k, m) y).bind fun H =>
              (uniformOracle M R).map fun f => plantSlice a k s H f) := by
          simp only [pmf_norm, Function.comp_def]
      _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform hm,
            ih fun m' hm' => hdisj m' (Finset.mem_insert_of_mem hm')]

private theorem toPMF_bind_plantOracle
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × M) R P) (a : Salt) (k : K)
    (hfree : ∀ m : M, (a, k, m) ∉ O.fixed) :
    (O.toPMF.bind fun H => (uniformOracle M R).map fun f => plantOracle a k H f) = O.toPMF := by
  have heq : (fun (H : Salt × K × M → R) (f : M → R) => plantSlice a k Finset.univ H f) =
      plantOracle a k := by
    funext H f x
    simp [plantSlice, plantOracle]
  simpa only [heq] using toPMF_bind_plantSlice O a k Finset.univ fun m _ => hfree m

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

private theorem cylinderAcc_bind_of_isQueryBounded_zero {α : Type}
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
    (μ : PMF (M → R)) (J : Finset M) (z : M → R)
    {p : ProbOracleComp (fun _ : M => R) α} (hp : p.IsQueryBounded 0)
    (cont : α → ProbOracleComp (fun _ : M => R) Bool) {C : ℝ}
    (hcont : ∀ v, cylinderAcc μ J z (cont v) ≤ C) :
    cylinderAcc μ J z (p >>= cont) ≤ C := by
  generalize hk : (0 : ℕ) = k at hp
  induction hp with
  | pure v _ => simpa only [pure_bind] using hcont v
  | liftBind q next _ _ ih =>
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero] at hk
      rw [bind_assoc, cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c hk)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr _ => simp at hk

private theorem cylinderAcc_verify_le
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    (log : List M) (z : M → R) (m : M) (t : R) :
    cylinderAcc (uniformOracle M R) log.toFinset z
      (ProbOracleComp.query m >>= fun t' => pure (decide (m ∉ log ∧ t' = t))) ≤
      (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hcyl_unif (J : Finset M) (w : M → R) :
      Pr[uniformOracle M R, {f | ∀ x ∈ J, f x = w x}] = 1 / (Fintype.card R : ℝ) ^ J.card := by
    have hevent : {f : M → R | ∀ x ∈ J, f x = w x} =
        (fun f : M → R => J.restrict f) ⁻¹' {J.restrict w} := by
      ext f
      exact ⟨fun h => funext fun x => h x.val x.property, fun h x hx => congrFun h ⟨x, hx⟩⟩
    rw [uniformOracle, hevent, ← PMF.toOuterMeasure_map_apply,
      Probability.PMF.uniformOfFintype_pi_map_restrict, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply]
    simp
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
        hcyl_unif, Finset.card_insert_of_notMem hm, pow_succ]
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
    refine cylinderAcc_bind_of_isQueryBounded_zero _ _ _ (IsQueryBounded.sample _) _ ?_
    rintro (p | p)
    · rw [cylinderAcc_pure_false]
      positivity
    · exact cylinderAcc_verify_le log z p.1 p.2
  | r' + 1, log, st, z => by
    have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    unfold blindMacLoop
    refine cylinderAcc_bind_of_isQueryBounded_zero _ _ _ (IsQueryBounded.sample _) _ ?_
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

private def flagKeyOracle [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K) :
    (Salt × K × M) → StateT Bool ProbComp R :=
  fun q s => pure (H q, s || decide (q.1 = a ∧ q.2.1 = k))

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

private def evalFlag {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K) (s : Bool)
    (p : ProbOracleComp (fun _ : Salt × K × M => R) α) (next : α → ProbComp Bool) :
    ProbComp Bool :=
  (ProbOracleComp.runState p (flagKeyOracle H a k)).run s >>=
    fun vh => if vh.2 then pure true else next vh.1

private theorem evalFlag_query_inr {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K) (s : Bool) (q : Salt × K × M)
    (cont : R → ProbOracleComp (fun _ : Salt × K × M => R) α) (next : α → ProbComp Bool) :
    evalFlag H a k s (OracleComp.query (Sum.inr q) >>= cont) next =
      evalFlag H a k (s || decide (q.1 = a ∧ q.2.1 = k)) (cont (H q)) next := by
  change evalFlag H a k s (ProbOracleComp.query q >>= cont) next = _
  rw [evalFlag, runState_bind, runState_query, evalFlag]
  congr 1

private theorem prob_evalFlag_inl {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K) (s : Bool) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : Salt × K × M => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k s (OracleComp.query (Sum.inl m) >>= cont) next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalFlag H a k s (cont c) next] := by
  have heq : evalFlag H a k s (OracleComp.query (Sum.inl m) >>= cont) next =
      ProbComp.unifFin m >>= fun c => evalFlag H a k s (cont c) next := by
    simp only [evalFlag, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem evalFlag_true {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K)
    (p : ProbOracleComp (fun _ : Salt × K × M => R) α) (next : α → ProbComp Bool) :
    Pr[evalFlag H a k true p next] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalFlag, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalFlag H a k true (OracleComp.query (Sum.inl m) >>= cont) next] = 1
      rw [prob_evalFlag_inl]
      simp_rw [ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      change Pr[evalFlag H a k true (OracleComp.query (Sum.inr q) >>= cont) next] = 1
      rw [evalFlag_query_inr, Bool.true_or]
      exact ih (H q)

private theorem prob_evalFlag_inr {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K) (q : Salt × K × M)
    (cont : R → ProbOracleComp (fun _ : Salt × K × M => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k false (OracleComp.query (Sum.inr q) >>= cont) next] =
      if q.1 = a ∧ q.2.1 = k then 1 else Pr[evalFlag H a k false (cont (H q)) next] := by
  rw [evalFlag_query_inr, Bool.false_or]
  by_cases h : q.1 = a ∧ q.2.1 = k <;> simp [h, evalFlag_true]

private theorem plant_step_le_blind_add_hit {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (f : M → R) (a : Salt) (k : K)
    {p : ProbOracleComp (fun _ : Salt × K × M => R) α}
    (c₁ c₂ : α → ProbOracleComp (fun _ : Salt × K × M => R) Bool) (h : α → ProbComp Bool)
    (hbase : ∀ v, Pr[(c₁ v).run fun x => pure (plantOracle a k H f x)] ≤
      Pr[(c₂ v).run fun x => pure (H x)] + Pr[h v]) :
    Pr[(p >>= c₁).run fun x => pure (plantOracle a k H f x)] ≤
      Pr[(p >>= c₂).run fun x => pure (H x)] + Pr[evalFlag H a k false p h] := by
  induction p using OracleComp.induction with
  | pure v => simpa [evalFlag, runState_pure, pure_bind] using hbase v
  | query_bind q cont ih =>
    change Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c₁) _] ≤
      Pr[ProbOracleComp.run ((OracleComp.query q >>= cont) >>= c₂) _] +
        Pr[evalFlag H a k false (OracleComp.query q >>= cont) h]
    cases q with
    | inl m =>
      rw [bind_assoc, prob_run_query_inl, bind_assoc, prob_run_query_inl, prob_evalFlag_inl,
        ← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q =>
      rw [bind_assoc, prob_run_query_inr, bind_assoc, prob_run_query_inr, prob_evalFlag_inr]
      by_cases hqk : q.1 = a ∧ q.2.1 = k
      · rw [ite_eq_left hqk]
        have h1 : Pr[ProbOracleComp.run (cont (plantOracle a k H f q) >>= c₁)
            fun x => pure (plantOracle a k H f x)] ≤ 1 := Probability.PMF.toReal_apply_le_one _ _
        exact h1.trans (le_add_of_nonneg_of_le ENNReal.toReal_nonneg le_rfl)
      · rw [ite_eq_right hqk, show plantOracle a k H f q = H q by simp [plantOracle, hqk]]
        exact ih (H q)

private theorem sum_evalFlag_le {α : Type} [Fintype K] [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt)
    {p : ProbOracleComp (fun _ : Salt × K × M => R) α} {n : ℕ}
    (hp : p.IsQueryBounded n) (next : K → α → ProbComp Bool) {C : ℝ}
    (hnext : ∀ v, ∑ k : K, Pr[next k v] ≤ C) :
    ∑ k : K, Pr[evalFlag H a k false p (next k)] ≤ C + (n : ℝ) := by
  induction hp with
  | pure v m =>
    have h := hnext v
    have hrew (k : K) : Pr[evalFlag H a k false (pure v) (next k)] = Pr[next k v] := by
      simp [evalFlag, runState_pure, pure_bind]
    simp_rw [hrew]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      have hrew (k : K) :
          Pr[evalFlag H a k false (PFunctor.FreeM.liftBind (Sum.inl d) cont) (next k)] =
            ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c, Pr[evalFlag H a k false (cont c) (next k)] :=
        prob_evalFlag_inl H a k false d cont (next k)
      trans ∑ k : K, ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c, Pr[evalFlag H a k false (cont c) (next k)]
      · exact le_of_eq (Finset.sum_congr rfl fun k _ => hrew k)
      · rw [← Finset.mul_sum, Finset.sum_comm]
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
          (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hrew (k : K) :
          Pr[evalFlag H a k false (PFunctor.FreeM.liftBind (Sum.inr q) cont) (next k)] =
            if q.1 = a ∧ q.2.1 = k then 1 else Pr[evalFlag H a k false (cont (H q)) (next k)] :=
        prob_evalFlag_inr H a k q cont (next k)
      trans ∑ k : K, (if q.1 = a ∧ q.2.1 = k then (1 : ℝ) else
          Pr[evalFlag H a k false (cont (H q)) (next k)])
      · exact le_of_eq (Finset.sum_congr rfl fun k _ => hrew k)
      · by_cases ha : q.1 = a
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2.1), ite_eq_left ⟨ha, rfl⟩]
          have hrest : ∑ k ∈ Finset.univ.erase q.2.1,
              (if q.1 = a ∧ q.2.1 = k then (1 : ℝ) else
                Pr[evalFlag H a k false (cont (H q)) (next k)]) ≤ C + (m : ℝ) :=
            calc _ = ∑ k ∈ Finset.univ.erase q.2.1,
                  Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                  Finset.sum_congr rfl fun k hk => by simp [Ne.symm (Finset.ne_of_mem_erase hk)]
              _ ≤ ∑ k : K, Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
              _ ≤ C + (m : ℝ) := ih (H q)
          cast_linarith
        · calc _ = ∑ k : K, Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                Finset.sum_congr rfl fun k _ => by simp [ha]
            _ ≤ C + (m : ℝ) := ih (H q)
            _ ≤ C + ((m + 1 : ℕ) : ℝ) := by cast_linarith

private theorem saltedMacLoop_plant_le_blind_add_hit
    [DecidableEq Salt] [DecidableEq K] [DecidableEq M] [DecidableEq R]
    (H : Salt × K × M → R) (f : M → R) (a : Salt) (k : K)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × R)),
      Pr[(saltedMacLoop a k B r log st).run fun x => pure (plantOracle a k H f x)] ≤
        Pr[(blindMacLoop H a B r log st).run fun m => pure (f m)] +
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
    refine plant_step_le_blind_add_hit H f a k c₁ c₂ _ ?_
    rintro (⟨m, st'⟩ | ⟨m, t⟩)
    · cases r with
      | zero => simp [c₁, c₂, run_pure]
      | succ r' =>
        simpa [c₁, c₂, plantOracle, run_bind, run_query, run_sample] using
          saltedMacLoop_plant_le_blind_add_hit H f a k B r' (m :: log) (some (st', f m))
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

private theorem bfrom_saltedMac_key_term_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {P q : ℕ} (O : BitFixingOracle (Salt × K × M) R P)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R)))
    (a : Salt) (k : K) :
    (∑ H : Salt × K × M → R, (O.toPMF H).toReal *
      Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)]) ≤
      (if k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1 then (1 : ℝ) else 0) +
        ∑ H : Salt × K × M → R, (O.toPMF H).toReal *
          ∑ f : M → R, (uniformOracle M R f).toReal *
            (Pr[(blindMacLoop H a B q [] none).run fun m => pure (f m)] +
              Pr[hitMacLoop H f a k B q none]) := by
  by_cases hk : k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  · rw [ite_eq_left hk]
    exact ((Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
  · have hplant := congrArg (fun ν : PMF (Salt × K × M → R) =>
      Pr[ν.bind fun H => ProbComp.eval ((saltedMacLoop a k B q [] none).run fun x => pure (H x))])
      (toPMF_bind_plantOracle O a k fun m hm =>
        hk (Finset.mem_image.mpr ⟨(a, k, m), Finset.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩)).symm
    simp only [pmf_norm, Function.comp_def, Probability.PMF.bind_apply_toReal] at hplant
    rw [ite_eq_right hk, zero_add, hplant]
    exact Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_left (saltedMacLoop_plant_le_blind_add_hit H f a k B q [] none)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

private theorem bfrom_saltedMac_key_avg_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {P q T : ℕ} (O : BitFixingOracle (Salt × K × M) R P)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R)))
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
      ∑ H : Salt × K × M → R, (O.toPMF H).toReal *
        Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)] ≤
      (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card : ℝ) / (Fintype.card K : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        1 / (Fintype.card R : ℝ) := by
  let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  let bTerm (H : Salt × K × M → R) : ℝ := ∑ f : M → R,
    (uniformOracle M R f).toReal * Pr[(blindMacLoop H a B q [] none).run fun m => pure (f m)]
  let hTerm (k : K) (H : Salt × K × M → R) : ℝ :=
    ∑ f : M → R, (uniformOracle M R f).toReal * Pr[hitMacLoop H f a k B q none]
  have hblind : ∑ H, (O.toPMF H).toReal * bTerm H ≤ 1 / (Fintype.card R : ℝ) :=
    (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (by
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        List.toFinset_nil, Finset.card_empty, pow_zero, div_one, mul_one] using
        cylinderAcc_blindMacLoop_le H a B q [] none (fun _ => Classical.choice ‹Nonempty R›))
      ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  have hhit : ∑ k : K, ∑ H, (O.toPMF H).toReal * hTerm k H ≤ (((q + 1) * T : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
      (sum_hitMacLoop_le H f a hB q none) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  have hsum_le : ∑ k : K, ∑ H, (O.toPMF H).toReal *
      Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)] ≤
      (badKeys.card : ℝ) + (Fintype.card K : ℝ) * (1 / (Fintype.card R : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum (g := fun k : K => (if k ∈ badKeys then (1 : ℝ) else 0) +
        ∑ H, (O.toPMF H).toReal * (bTerm H + hTerm k H)) fun k _ =>
        (bfrom_saltedMac_key_term_le O B a k).trans_eq ?_).trans ?_
    · simp only [bTerm, hTerm, badKeys, Finset.sum_add_distrib, mul_add]
    · simp only [mul_add, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, add_assoc]
      gcongr
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  dsimp only [badKeys]
  field_simp [(by exact_mod_cast Fintype.card_pos (α := K) : (0 : ℝ) < Fintype.card K).ne']
  ring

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
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  have hsplit : (Game.succProbability (bfromGame O (saltedMacExp q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H : Salt × K × M → R, (O.toPMF H).toReal *
          Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedMacExp, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun H _ => by ring)
  refine hsplit.trans_le <| (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => bfrom_saltedMac_key_avg_le O B hB a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_add, mul_add,
    inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := Salt)),
    inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := Salt)),
    mul_div_assoc', inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast hbad_sum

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

private theorem prob_hit_tag_eq {K M R : Type}
    [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype R] [Nonempty R] [DecidableEq R] (m0 : M) (t : R) :
    ∑ H : Unit × K × M → R, (uniformOracle (Unit × K × M) R H).toReal *
        (if ∃ k : K, H ((), k, m0) = t then (1 : ℝ) else 0) =
      1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K := by
  let e : Fin (Fintype.card K) ↪ Unit × K × M :=
    ⟨fun i => ((), (Fintype.equivFin K).symm i, m0), fun i j hij => by simpa using hij⟩
  have hset : {H : Unit × K × M → R | ∃ k : K, H ((), k, m0) = t} =
      (fun H i => H (e i)) ⁻¹' {v | ∃ i, v i ∈ ({t} : Set R)} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨Fintype.equivFin K k, by
        change H ((), (Fintype.equivFin K).symm (Fintype.equivFin K k), m0) = t
        simpa using hk⟩,
      fun ⟨i, hi⟩ => ⟨(Fintype.equivFin K).symm i, hi⟩⟩
  have hsum : ∑ H : Unit × K × M → R, (uniformOracle (Unit × K × M) R H).toReal *
        (if ∃ k : K, H ((), k, m0) = t then (1 : ℝ) else 0) =
      Pr[uniformOracle (Unit × K × M) R, {H | ∃ k : K, H ((), k, m0) = t}] := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun H _ => by by_cases h : ∃ k : K, H ((), k, m0) = t <;> simp [h]
  have hprob := Probability.PMF.toOuterMeasure_iid_exists
    (PMF.uniformOfFintype R) ({t} : Set R) (Fintype.card K)
  rw [Probability.PMF.iid_uniformOfFintype,
    ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding e, PMF.toOuterMeasure_map_apply,
    ← hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply] at hprob
  have hle : (Fintype.card R : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos (α := R))
  rw [hsum, one_div]
  unfold uniformOracle
  ennreal_to_real using hprob

private theorem expected_image_card_eq {K M R : Type}
    [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype R] [Nonempty R] [DecidableEq R] (m0 : M) :
    ∑ H : Unit × K × M → R, (uniformOracle (Unit × K × M) R H).toReal *
      ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) =
      (Fintype.card R : ℝ) * (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) := by
  have hind (H : Unit × K × M → R) :
      ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) =
        ∑ t : R, if ∃ k : K, H ((), k, m0) = t then (1 : ℝ) else 0 := by
    simp
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [prob_hit_tag_eq m0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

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
  have himg_le (H : Unit × K × M → R) :
      ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) ≤
        ∑ k : K, if H ((), k, m1) = unsaltedMacTable m0 m1 H (H ((), k, m0))
          then (1 : ℝ) else 0 := by
    let img := Finset.univ.image fun k : K => H ((), k, m0)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := img)
      (g := fun k : K => H ((), k, m0)) (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k)),
      ← nsmul_one img.card, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨k0, _, hk0⟩ := Finset.mem_image.mp ht
    have hex : ∃ k : K, H ((), k, m0) = t := ⟨k0, hk0⟩
    have hmem :
        Classical.choose hex ∈ Finset.univ.filter (fun k : K => H ((), k, m0) = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩
    simpa only [Classical.choose_spec hex, unsaltedMacTable, Function.extend_def,
      dite_eq_left hex, ↓reduceIte] using Finset.single_le_sum (f := fun k : K =>
        if H ((), k, m1) = unsaltedMacTable m0 m1 H (H ((), k, m0)) then (1 : ℝ) else 0)
      (fun _ _ => by positivity) hmem
  rw [Game.coe_succProbability, saltedMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hwin_eq]
  have hlhs : ((Fintype.card R : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H : Unit × K × M → R,
        (uniformOracle (Unit × K × M) R H).toReal *
          ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) := by
    rw [expected_image_card_eq m0]
    ring
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (himg_le H) (by positivity))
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
