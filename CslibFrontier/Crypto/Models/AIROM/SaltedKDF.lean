/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Multi-Key KDF Pseudorandomness in `BF-ROM` and `AI-ROM`

Adaptive multi-user, multi-context pseudorandomness distinguishing bounds for the salted
random-oracle key derivation function `H(salt, ikm, info)` in the bit-fixing random oracle model
(`BF-ROM`) and auxiliary-input random oracle model (`AI-ROM`), built on
`CslibFrontier.Crypto.Models.AIROM.Core`.

Across users `j : U`, the challenger samples independent uniform public salts `a j : Salt` and
secret input keying material `ikm j : IKM`. An adaptive adversary with private state `State`
receives `a`, makes up to `q` derivation queries `(j, info)` (answered with `H(a j, ikm j, info)`
or an independent uniform `f j info`), and makes up to `T` random-oracle queries per round.

## Main definitions

* `Cslib.Crypto.AIROM.saltedKdfLoop`: adaptive `r`-derivation-query loop parameterized by `der`.
* `Cslib.Crypto.AIROM.saltedKdfRealExp`, `Cslib.Crypto.AIROM.saltedKdfIdealExp`: multi-user,
  multi-context real and ideal KDF experiments.
* `Cslib.Crypto.AIROM.saltedKdfRealGame`, `Cslib.Crypto.AIROM.saltedKdfIdealGame`: the
  corresponding `AI-ROM` distinguishing games.
* `Cslib.Crypto.AIROM.unsaltedKdfTableAdversary`: zero-RO-query, two-derivation-query
  preprocessing adversary storing a table `Out -> Out` for the unsalted KDF (`Salt = Unit`).
* `Cslib.Crypto.AIROM.unsaltedKdfOneQueryAdversary`: zero-RO-query, single-derivation-query
  preprocessing adversary storing a table `IKM -> Out` for the unsalted KDF (`Salt = Unit`).

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_saltedKdfRealExp`: `saltedKdfRealExp q` makes at most
  `q * (T + 1) + T` oracle queries.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedKdfIdealExp`: `saltedKdfIdealExp q` makes at most
  `(q + 1) * T` oracle queries.
* `Cslib.Crypto.AIROM.bfrom_saltedKdf_le`: concrete `(P, T)`-`BF-ROM` distinguishing bound
  `|U| * P / (|Salt| * |IKM|) + |U| * (|U| - 1) / (2 * |Salt| * |IKM|) + |U| * (q + 1) * T / |IKM|`.
* `Cslib.Crypto.AIROM.airom_saltedKdf_le_exp`, `Cslib.Crypto.AIROM.airom_saltedKdf_le`: concrete
  `(S, T)`-`AI-ROM` distinguishing bounds via `airom_to_bfrom_distinguish_exp_of_le` and
  `airom_to_bfrom_distinguish_of_le`.
* `Cslib.Crypto.AIROM.airom_saltedKdf_le_sqrt`: AM-GM balanced `(S, T)`-`AI-ROM` bound scaling as
  `2 * sqrt(2 * log 2 * |U| * (S + slack) * (q * (T + 1) + T) / (|Salt| * |IKM|))`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedKdf`: asymptotic `Negligible` corollary for
  polynomially bounded `(U, q, T)` and advice `S` satisfying
  `|U n| * (S n + n + 1) * 2 ^ (2 * n) <= |Salt n| * |IKM n|` and `2 ^ n <= |IKM n|`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedKdf_of_polyAdvice`: asymptotic `Negligible` corollary
  for polynomially bounded `(U, S, q, T)` whenever `2 ^ n <= |IKM n|` (even without large salts).
* `Cslib.Crypto.AIROM.negligible_airom_saltedKdf_zeroRO`: asymptotic `Negligible` corollary for
  zero-RO-query adversaries (`T = 0`) and polynomially bounded `(U, S, q)` whenever
  `2 ^ n <= |Salt n| * |IKM n|` (even for small `|IKM n|`).
* `Cslib.Crypto.AIROM.unsaltedKdfTableAdversary_isQueryBounded`: the unsalted table adversary
  makes zero online random-oracle queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedKdfTableAdversary_ge`: distinguishing advantage lower bound
  `(|Out| / |IKM|) * (1 - (1 - 1 / |Out|) ^ |IKM|) - 1 / |Out|` for `Salt = Unit`.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_kdf_separation`: concrete separation witness on
  `U = Unit`, `IKM = Out = BitString 3`, `Info = Bool`, `S = 24`, `q = 2`, `T = 0`
  (`>= 1 / 2` unsalted vs `< 1 / 2` with `Salt = BitString 30`).
* `Cslib.Crypto.AIROM.unsaltedKdfOneQueryAdversary_isQueryBounded`,
  `Cslib.Crypto.AIROM.advantage_unsaltedKdfOneQueryAdversary_ge`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_kdf_oneQuery_separation`: single-derivation-query
  `(IKM -> Out)` table attack achieving `1 - |IKM| / |Out|` and concrete separation at
  `U = Unit`, `IKM = BitString 2`, `Info = Unit`, `Out = BitString 4`, `S = 16`, `q = 1`, `T = 0`.

## Implementation notes

The `BF-ROM` proof resamples all `|U|` unfixed user slices simultaneously via
`Cslib.Crypto.AIROM.BitFixingOracle.toPMF_bind_bind_extend` (after guarding against hitting
`O.fixed` or colliding `(a j, ikm j)` pairs, bounded via `prob_not_injective_uniform_le`), then
compares the planted real and ideal games per round via `OracleComp.latchHandler`,
`ProbOracleComp.identicalUntilBad_latchHandler`, and `runWith_latchHandler_eq_eval_runLog`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Multi-User, Multi-Context Salted Random-Oracle KDF Experiments -/

section Defs
variable {U Salt IKM Info Out State : Type}

/-- Adaptive `r`-derivation-query loop for a salted random-oracle KDF with users `U`, public salts
`a : U -> Salt`, derivation oracle `der`, and adversary `B` carrying state `State`. On
`Sum.inl (j, info, st')`, the challenger returns `der j info` (or `false` if `r = 0`), and on
`Sum.inr b`, it outputs `b`. -/
@[expose] public noncomputable def saltedKdfLoop
    (der : U → Info → ProbOracleComp (fun _ : Salt × IKM × Info => Out) Out) (a : U → Salt)
    (B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)) :
    ℕ → Option (State × Out) → ProbOracleComp (fun _ : Salt × IKM × Info => Out) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (j, info, st') =>
      match r with
      | 0 => return false
      | r' + 1 => saltedKdfLoop der a B r' (some (st', ← der j info))

/-- Real multi-user, multi-context KDF experiment: sample uniform salts `a` and secret keys `ikm`,
and answer each derivation query `(j, info)` with `H (a j, ikm j, info)`. -/
@[expose] public noncomputable def saltedKdfRealExp
    [Fintype U] [DecidableEq U] [Fintype Salt] [Nonempty Salt]
    [Fintype IKM] [Nonempty IKM] (q : ℕ)
    (B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × IKM × Info => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ (U → Salt))
  let ikm ← ProbOracleComp.sample ($ᵗ (U → IKM))
  saltedKdfLoop (fun j info => ProbOracleComp.query (a j, ikm j, info)) a B q none

/-- Ideal multi-user, multi-context KDF experiment: sample uniform salts `a` and independent
uniform random functions `f : U -> Info -> Out`, answering `(j, info)` with `f j info`. -/
@[expose] public noncomputable def saltedKdfIdealExp
    [Fintype U] [DecidableEq U] [Fintype Salt] [Nonempty Salt]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out] (q : ℕ)
    (B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × IKM × Info => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ (U → Salt))
  let f ← ProbOracleComp.sample ($ᵗ (U → Info → Out))
  saltedKdfLoop (fun j info => pure (f j info)) a B q none

/-- The `AI-ROM` real game for the salted random-oracle KDF `H(salt, ikm, info)`. -/
@[expose] public noncomputable def saltedKdfRealGame
    [Fintype U] [DecidableEq U] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × IKM × Info) Out S
      ((U → Salt) × Option (State × Out)) ((U × Info × State) ⊕ Bool)) : Game :=
  airomGame (saltedKdfRealExp q) A

/-- The `AI-ROM` ideal game for the salted random-oracle KDF `H(salt, ikm, info)`. -/
@[expose] public noncomputable def saltedKdfIdealGame
    [Fintype U] [DecidableEq U] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype IKM] [DecidableEq IKM]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × IKM × Info) Out S
      ((U → Salt) × Option (State × Out)) ((U × Info × State) ⊕ Bool)) : Game :=
  airomGame (saltedKdfIdealExp q) A

private theorem isQueryBounded_saltedKdfLoop {T d : ℕ}
    {der : U → Info → ProbOracleComp (fun _ : Salt × IKM × Info => Out) Out}
    (hder : ∀ j info, (der j info).IsQueryBounded d) (a : U → Salt)
    {B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Out)),
      (saltedKdfLoop der a B r st).IsQueryBounded (r * (T + d) + T)
  | 0, st => by
    unfold saltedKdfLoop
    exact ((hB (a, st)).bind (m := 0) fun
      | .inr b => .pure b 0 | .inl _ => .pure false 0).mono (by omega)
  | r' + 1, st => by
    unfold saltedKdfLoop
    refine ((hB (a, st)).bind fun
      | .inr b => .pure b _
      | .inl p => (hder p.1 p.2.1).bind fun k =>
          isQueryBounded_saltedKdfLoop hder a hB r' (some (p.2.2, k))).mono ?_
    exact le_of_eq (by ring)

/-- `saltedKdfRealExp q` lifts a per-round `T`-query adversary to a `(q * (T + 1) + T)`-query
experiment. -/
public theorem isQueryBounded_saltedKdfRealExp
    [Fintype U] [DecidableEq U] [Fintype Salt] [Nonempty Salt]
    [Fintype IKM] [Nonempty IKM] {q T : ℕ}
    {B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKdfRealExp q B).IsQueryBounded (q * (T + 1) + T) := by
  unfold saltedKdfRealExp
  simpa using (IsQueryBounded.sample ($ᵗ (U → Salt))).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (U → IKM))).bind fun ikm =>
      isQueryBounded_saltedKdfLoop
        (fun j info => IsQueryBounded.query (a j, ikm j, info)) a hB q none

/-- `saltedKdfIdealExp q` lifts a per-round `T`-query adversary to a `((q + 1) * T)`-query
experiment. -/
public theorem isQueryBounded_saltedKdfIdealExp
    [Fintype U] [DecidableEq U] [Fintype Salt] [Nonempty Salt]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out] {q T : ℕ}
    {B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKdfIdealExp q B).IsQueryBounded ((q + 1) * T) := by
  unfold saltedKdfIdealExp
  refine ((IsQueryBounded.sample ($ᵗ (U → Salt))).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (U → Info → Out))).bind fun f =>
      isQueryBounded_saltedKdfLoop (fun j info => .pure (f j info) 0) a hB q none).mono ?_
  exact le_of_eq (by ring)

end Defs

/-! ### Multi-Slice Planting and `Latch`/`runLog` Until-Bad Helpers -/

section Helpers

variable {U Salt IKM Info Out State : Type}

private def sliceEmbed (a : U → Salt) (ikm : U → IKM) (p : U × Info) : Salt × IKM × Info :=
  (a p.1, ikm p.1, p.2)

private theorem sliceEmbed_injective {a : U → Salt} {ikm : U → IKM}
    (hinj : Function.Injective fun j : U => (a j, ikm j)) :
    Function.Injective (sliceEmbed (Info := Info) a ikm) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  dsimp only [sliceEmbed] at h
  obtain ⟨h1, h23⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h23
  exact Prod.ext (hinj (Prod.ext h1 h2)) h3

private theorem toPMF_bind_plantMulti
    [Fintype U] [DecidableEq U] [Fintype Salt] [DecidableEq Salt]
    [Fintype IKM] [DecidableEq IKM] [Fintype Info] [DecidableEq Info]
    [Fintype Out] [Nonempty Out]
    {P : ℕ} (O : BitFixingOracle (Salt × IKM × Info) Out P) (a : U → Salt) (ikm : U → IKM)
    (hinj : Function.Injective fun j : U => (a j, ikm j))
    (hfree : ∀ (j : U) (info : Info), (a j, ikm j, info) ∉ O.fixed)
    (g : (Salt × IKM × Info → Out) → PMF Bool) :
    (O.toPMF.bind fun H => (PMF.uniformOfFintype (U → Info → Out)).bind fun f =>
      g (Function.extend (sliceEmbed a ikm) (Function.uncurry f) H)) = O.toPMF.bind g := by
  have heq : (PMF.uniformOfFintype (U → Info → Out)).map (Equiv.curry U Info Out).symm =
      PMF.uniformOfFintype (U × Info → Out) := by
    relabel_uniform (Equiv.curry U Info Out).symm
  have hpull (H : Salt × IKM × Info → Out) :
      ((PMF.uniformOfFintype (U → Info → Out)).bind fun f =>
        g (Function.extend (sliceEmbed a ikm) (Function.uncurry f) H)) =
      (PMF.uniformOfFintype (U × Info → Out)).bind fun t =>
        g (Function.extend (sliceEmbed a ikm) t H) := by
    rw [← heq, PMF.bind_map]
    rfl
  simp_rw [hpull]
  exact O.toPMF_bind_bind_extend (sliceEmbed_injective hinj) (fun p => hfree p.1 p.2) g

private def isBadKdfQuery [Fintype U] [DecidableEq Salt] [DecidableEq IKM]
    (a : U → Salt) (ikm : U → IKM) (q : Salt × IKM × Info) : Bool :=
  decide (∃ j : U, q.1 = a j ∧ q.2.1 = ikm j)

private theorem plantMulti_eq_of_not_bad [Fintype U] [DecidableEq Salt] [DecidableEq IKM]
    (a : U → Salt) (ikm : U → IKM) (H : Salt × IKM × Info → Out) (f : U → Info → Out)
    {q : Salt × IKM × Info} (hbad : isBadKdfQuery a ikm q = false) :
    Function.extend (sliceEmbed a ikm) (Function.uncurry f) H q = H q :=
  Function.extend_apply' _ _ _ fun ⟨⟨j, info⟩, h⟩ => by
    have : isBadKdfQuery a ikm q = true := by
      rw [← h]
      exact decide_eq_true ⟨j, rfl, rfl⟩
    exact Bool.false_ne_true (hbad.symm.trans this)

private theorem tsum_prod_bool_eq {α : Type} (ν : PMF (α × Bool)) (g : α × Bool → ℝ≥0∞) :
    (∑' x : α × Bool, ν x * g x) =
      (∑' v : α, ν (v, false) * g (v, false)) + ∑' v : α, ν (v, true) * g (v, true) := by
  change (∑' x : α × Bool, ν (x.1, x.2) * g (x.1, x.2)) = _
  rw [tsum_prod']
  simp_rw [tsum_bool]
  exact tsum_add

private theorem toOuterMeasure_snd_true_eq {α : Type} (ν : PMF (α × Bool)) :
    ν.toOuterMeasure {x | x.2 = true} = ∑' v : α, ν (v, true) := by
  rw [PMF.toOuterMeasure_apply]
  change (∑' x : α × Bool, Set.indicator {x : α × Bool | x.2 = true} (fun x => ν x)
    (x.1, x.2)) = _
  rw [tsum_prod']
  simp [Set.indicator_of_mem, Set.indicator_of_notMem]

private theorem prob_run_le_add_runLog_aux {α : Type} (μ₁ μ₂ : PMF (α × Bool))
    (hfalse : ∀ v, μ₁ (v, false) = μ₂ (v, false))
    (hbad : μ₁.toOuterMeasure {x | x.2 = true} = μ₂.toOuterMeasure {x | x.2 = true})
    (next₁ next₂ : α → Game) (nextHit : α → PMF Bool)
    (hnext : ∀ v, next₁ v true ≤ next₂ v true + nextHit v true) :
    (μ₁.bind fun x => next₁ x.1) true ≤
      (μ₂.bind fun x => next₂ x.1) true +
        (μ₂.bind fun x => if x.2 then PMF.pure true else nextHit x.1) true := by
  have hgood : (∑' v, μ₁ (v, false) * next₁ v true) ≤
      (∑' v, μ₂ (v, false) * next₂ v true) + ∑' v, μ₂ (v, false) * nextHit v true := by
    rw [← tsum_add]
    exact tsum_le_tsum fun v => by
      rw [hfalse v, ← mul_add]
      exact mul_le_mul_right (hnext v) _
  have hbad_le : (∑' v, μ₁ (v, true) * next₁ v true) ≤ ∑' v, μ₂ (v, true) := by
    rw [← toOuterMeasure_snd_true_eq μ₂, ← hbad, toOuterMeasure_snd_true_eq μ₁]
    exact tsum_le_tsum fun v => mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
  simp only [PMF.bind_apply]
  rw [tsum_prod_bool_eq μ₁ _, tsum_prod_bool_eq μ₂ _, tsum_prod_bool_eq μ₂ _]
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply_self, mul_one]
  calc (∑' v, μ₁ (v, false) * next₁ v true) + (∑' v, μ₁ (v, true) * next₁ v true)
      ≤ ((∑' v, μ₂ (v, false) * next₂ v true) + ∑' v, μ₂ (v, false) * nextHit v true) +
          ∑' v, μ₂ (v, true) := add_le_add hgood hbad_le
    _ = (∑' v, μ₂ (v, false) * next₂ v true) +
          ((∑' v, μ₂ (v, false) * nextHit v true) + ∑' v, μ₂ (v, true)) := add_assoc ..
    _ ≤ _ := add_le_add_left le_self_add _

private theorem prob_run_le_add_runLog_both [Fintype U] [DecidableEq Salt] [DecidableEq IKM]
    {α : Type} (a : U → Salt) (ikm : U → IKM)
    (H : Salt × IKM × Info → Out) (f : U → Info → Out)
    (p : ProbOracleComp (fun _ : Salt × IKM × Info => Out) α)
    (next₁ next₂ : α → Game) (nextHit : α → PMF Bool)
    (hnext : ∀ v, next₁ v true ≤ next₂ v true + nextHit v true ∧
      next₂ v true ≤ next₁ v true + nextHit v true) :
    let hit := ((ProbComp.eval (p.runLog fun q => pure (H q))).bind fun (v, log) =>
      if log.any (fun e => isBadKdfQuery a ikm e.1) then PMF.pure true else nextHit v) true
    let rP := ((ProbComp.eval (p.run fun q => pure
      (Function.extend (sliceEmbed a ikm) (Function.uncurry f) H q))).bind next₁) true
    let iP := ((ProbComp.eval (p.run fun q => pure (H q))).bind next₂) true
    rP ≤ iP + hit ∧ iP ≤ rP + hit := by
  let H' := Function.extend (sliceEmbed a ikm) (Function.uncurry f) H
  let bad : Salt × IKM × Info → Out → Bool := fun q _ => isBadKdfQuery a ikm q
  let μ₁ := ProbOracleComp.runWith (OracleComp.latchHandler (fun q => PMF.pure (H' q)) bad) p false
  let μ₂ := ProbOracleComp.runWith (OracleComp.latchHandler (fun q => PMF.pure (H q)) bad) p false
  have hiub := ProbOracleComp.identicalUntilBad_latchHandler
    (fun q => PMF.pure (H' q)) (fun q => PMF.pure (H q)) bad fun q _ hb => by
      dsimp only [H']
      rw [plantMulti_eq_of_not_bad a ikm H f hb]
  have hfst (K : Salt × IKM × Info → Out) (next : α → Game) :
      ((ProbComp.eval (p.run fun q => pure (K q))).bind next) true =
        ((ProbOracleComp.runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) bad)
          p false).bind fun x => next x.1) true := by
    have hm := ProbOracleComp.runWith_latchHandler_map_fst (fun q => PMF.pure (K q)) bad p false
    rw [ProbOracleComp.interpret_pure_eq_eval_run p K] at hm
    rw [← hm, PMF.bind_map]
    rfl
  have hrhs :
      ((ProbComp.eval (p.runLog fun q => pure (H q))).bind fun (v, log) =>
        if log.any (fun e => isBadKdfQuery a ikm e.1) then PMF.pure true else nextHit v) true =
      (μ₂.bind fun x => if x.2 then PMF.pure true else nextHit x.1) true := by
    have hl := ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun q => pure (H q)) bad p
    rw [show (fun q => ProbComp.eval (pure (H q))) = fun q => PMF.pure (H q) from
      funext fun q => ProbComp.eval_pure (H q)] at hl
    rw [show μ₂ = _ from hl, PMF.bind_map]
    rfl
  have hbad_eq := hiub.bad_eq p false
  have hfalse : ∀ v, μ₁ (v, false) = μ₂ (v, false) := fun v =>
    hiub.run_apply p false v false (by decide)
  dsimp only
  rw [hfst H' next₁, hfst H next₂, hrhs]
  refine ⟨prob_run_le_add_runLog_aux μ₁ μ₂ hfalse hbad_eq next₁ next₂ nextHit (hnext · |>.1), ?_⟩
  have hsp (ν : PMF (α × Bool)) :
      (ν.bind fun x => if x.2 then PMF.pure true else nextHit x.1) true =
        (∑' v, ν (v, false) * nextHit v true) + ν.toOuterMeasure {x | x.2 = true} := by
    rw [PMF.bind_apply, tsum_prod_bool_eq ν _, toOuterMeasure_snd_true_eq ν]
    simp
  have hhit_eq : (μ₁.bind fun x => if x.2 then PMF.pure true else nextHit x.1) true =
      (μ₂.bind fun x => if x.2 then PMF.pure true else nextHit x.1) true := by
    rw [hsp μ₁, hsp μ₂, hbad_eq, tsum_congr fun v => by rw [hfalse v]]
  rw [← hhit_eq]
  exact prob_run_le_add_runLog_aux μ₂ μ₁ (fun v => (hfalse v).symm) hbad_eq.symm
    next₂ next₁ nextHit (hnext · |>.2)

private noncomputable def hitKdfLoop [Fintype U] [DecidableEq Salt] [DecidableEq IKM]
    (H : Salt × IKM × Info → Out) (f : U → Info → Out) (a : U → Salt) (ikm : U → IKM)
    (B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)) :
    ℕ → Option (State × Out) → PMF Bool
  | r, st =>
    (ProbComp.eval ((B (a, st)).runLog fun q => pure (H q))).bind fun (resp, log) =>
      if log.any (fun e => isBadKdfQuery a ikm e.1) then PMF.pure true
      else match resp with
        | .inr _ => PMF.pure false
        | .inl (j, info, st') => match r with
          | 0 => PMF.pure false
          | r' + 1 => hitKdfLoop H f a ikm B r' (some (st', f j info))

private theorem saltedKdfLoop_step_eq (K : Salt × IKM × Info → Out)
    (der : U → Info → ProbOracleComp (fun _ : Salt × IKM × Info => Out) Out) (a : U → Salt)
    (B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool))
    (r : ℕ) (st : Option (State × Out)) (next : (U × Info × State) ⊕ Bool → Game)
    (hder : ∀ resp, ProbComp.eval ((match resp with
        | .inr b => pure b
        | .inl (j, info, st') => match r with
          | 0 => pure false
          | r' + 1 => der j info >>= fun k => saltedKdfLoop der a B r' (some (st', k))).run
      fun q => pure (K q)) = next resp) :
    ProbComp.eval ((saltedKdfLoop der a B r st).run fun q => pure (K q)) =
      (ProbComp.eval ((B (a, st)).run fun q => pure (K q))).bind next := by
  unfold saltedKdfLoop
  rw [run_bind, ProbComp.eval_bind]
  exact congrArg (_ >>= ·) (funext hder)

private theorem saltedKdfLoop_plant_le_add_hit [Fintype U] [DecidableEq Salt] [DecidableEq IKM]
    (H : Salt × IKM × Info → Out) (f : U → Info → Out) (a : U → Salt) (ikm : U → IKM)
    (hinj : Function.Injective fun j : U => (a j, ikm j))
    (B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Out)),
      let rP := (ProbComp.eval
        ((saltedKdfLoop (fun j info => ProbOracleComp.query (a j, ikm j, info)) a B r st).run
          fun q => pure (Function.extend (sliceEmbed a ikm) (Function.uncurry f) H q))) true
      let iP := (ProbComp.eval
        ((saltedKdfLoop (fun j info => pure (f j info)) a B r st).run fun q => pure (H q))) true
      rP ≤ iP + hitKdfLoop H f a ikm B r st true ∧ iP ≤ rP + hitKdfLoop H f a ikm B r st true
  | r, st => by
    let next₁ : (U × Info × State) ⊕ Bool → Game
      | .inr b => PMF.pure b
      | .inl (j, info, st') => match r with
        | 0 => PMF.pure false
        | r' + 1 => ProbComp.eval ((saltedKdfLoop
            (fun j info => ProbOracleComp.query (a j, ikm j, info)) a B r'
            (some (st', Function.extend (sliceEmbed a ikm) (Function.uncurry f) H
              (a j, ikm j, info)))).run
            fun q => pure (Function.extend (sliceEmbed a ikm) (Function.uncurry f) H q))
    let next₂ : (U × Info × State) ⊕ Bool → Game
      | .inr b => PMF.pure b
      | .inl (j, info, st') => match r with
        | 0 => PMF.pure false
        | r' + 1 => ProbComp.eval ((saltedKdfLoop (fun j info => pure (f j info)) a B r'
            (some (st', f j info))).run fun q => pure (H q))
    let nextHit : (U × Info × State) ⊕ Bool → PMF Bool
      | .inr _ => PMF.pure false
      | .inl (j, info, st') => match r with
        | 0 => PMF.pure false
        | r' + 1 => hitKdfLoop H f a ikm B r' (some (st', f j info))
    have h1 := saltedKdfLoop_step_eq (Function.extend (sliceEmbed a ikm) (Function.uncurry f) H)
      (fun j info => ProbOracleComp.query (a j, ikm j, info)) a B r st next₁ fun
      | .inr _ => by simp [next₁]
      | .inl _ => by cases r <;> simp [next₁, run_bind, run_query, ProbComp.eval_pure]
    have h2 := saltedKdfLoop_step_eq H (fun j info => pure (f j info)) a B r st next₂ fun
      | .inr _ => by simp [next₂]
      | .inl _ => by cases r <;> simp [next₂, run_pure, ProbComp.eval_pure]
    dsimp only
    rw [h1, h2, hitKdfLoop]
    refine prob_run_le_add_runLog_both a ikm H f (B (a, st)) next₁ next₂ nextHit fun
      | .inr _ => by simp [next₁, next₂, nextHit]
      | .inl p => by
        cases r with
        | zero => simp [next₁, next₂, nextHit]
        | succ r' =>
          have hv := (sliceEmbed_injective hinj).extend_apply (Function.uncurry f) H (p.1, p.2.1)
          have hih := saltedKdfLoop_plant_le_add_hit H f a ikm hinj B r' (some (p.2.2, f p.1 p.2.1))
          dsimp only [next₁, next₂, nextHit]
          rw [show Function.extend (sliceEmbed a ikm) (Function.uncurry f) H (a p.1, ikm p.1, p.2.1)
              = f p.1 p.2.1 from hv]
          exact hih

private theorem uniform_hit_log_le [Fintype U] [DecidableEq U] [DecidableEq Salt]
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
    (a : U → Salt) (log : List ((Salt × IKM × Info) × Out)) :
    (PMF.uniformOfFintype (U → IKM)).toOuterMeasure
        {ikm | log.any (fun e => isBadKdfQuery a ikm e.1) = true} ≤
      ((Fintype.card U * log.length : ℕ) : ℝ≥0∞) / (Fintype.card IKM : ℝ≥0∞) := by
  let targets : List IKM := log.map (·.1.2.1)
  have hsub : {ikm : U → IKM | log.any (fun e => isBadKdfQuery a ikm e.1) = true} ⊆
      ⋃ j : U, {ikm : U → IKM | ikm j ∈ targets} := fun ikm hikm => by
    simp only [Set.mem_ofPred_eq, List.any_eq_true, isBadKdfQuery, decide_eq_true_eq] at hikm
    obtain ⟨e, he, j, -, hjk⟩ := hikm
    exact Set.mem_iUnion.mpr ⟨j, List.mem_map.mpr ⟨e, he, hjk⟩⟩
  have hj (j : U) : (PMF.uniformOfFintype (U → IKM)).toOuterMeasure
      {ikm : U → IKM | ikm j ∈ targets} ≤ (log.length : ℝ≥0∞) / (Fintype.card IKM : ℝ≥0∞) := by
    change (PMF.uniformOfFintype (U → IKM)).toOuterMeasure
      ((fun ikm : U → IKM => ikm j) ⁻¹' {k | k ∈ targets}) ≤ _
    rw [← PMF.toOuterMeasure_map_apply, Probability.PMF.uniformOfFintype_pi_map_eval]
    exact (Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets).trans_eq
      (by simp [targets, div_eq_mul_inv])
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum fun j _ => hj j).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, Nat.cast_mul]

private theorem avg_hitKdfLoop_le [Fintype U] [DecidableEq U] [DecidableEq Salt]
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM] {T : ℕ}
    (H : Salt × IKM × Info → Out) (f : U → Info → Out) (a : U → Salt)
    {B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Out)),
      ((PMF.uniformOfFintype (U → IKM)).bind fun ikm => hitKdfLoop H f a ikm B r st) true ≤
        (((r + 1) * Fintype.card U * T : ℕ) : ℝ≥0∞) / (Fintype.card IKM : ℝ≥0∞)
  | r, st => by
    let rest (resp : (U × Info × State) ⊕ Bool) (ikm : U → IKM) : PMF Bool :=
      match resp with
      | .inr _ => PMF.pure false
      | .inl (j, info, st') => match r with
        | 0 => PMF.pure false
        | r' + 1 => hitKdfLoop H f a ikm B r' (some (st', f j info))
    have hrest (resp : (U × Info × State) ⊕ Bool) :
        ((PMF.uniformOfFintype (U → IKM)).bind fun ikm => rest resp ikm) true ≤
          ((r * Fintype.card U * T : ℕ) : ℝ≥0∞) / (Fintype.card IKM : ℝ≥0∞) := by
      cases resp with
      | inr _ => simp [rest]
      | inl p =>
        cases r with
        | zero => simp [rest]
        | succ r' => exact avg_hitKdfLoop_le H f a hB r' (some (p.2.2, f p.1 p.2.1))
    have hswap : ((PMF.uniformOfFintype (U → IKM)).bind fun ikm => hitKdfLoop H f a ikm B r st) true
        = ∑' x, ProbComp.eval ((B (a, st)).runLog fun q => pure (H q)) x *
            ((PMF.uniformOfFintype (U → IKM)).bind fun ikm =>
              if x.2.any (fun e => isBadKdfQuery a ikm e.1) then PMF.pure true
              else rest x.1 ikm) true := by
      unfold hitKdfLoop
      rw [PMF.bind_comm, PMF.bind_apply]
    rw [hswap]
    refine Probability.PMF.tsum_mul_le_of_support _ fun x hx => ?_
    have hlen : x.2.length ≤ T := (hB (a, st)).length_runLog_le _ x hx
    have hsplit : ((PMF.uniformOfFintype (U → IKM)).bind fun ikm =>
          if x.2.any (fun e => isBadKdfQuery a ikm e.1) then PMF.pure true else rest x.1 ikm) true ≤
        (PMF.uniformOfFintype (U → IKM)).toOuterMeasure
          {ikm | x.2.any (fun e => isBadKdfQuery a ikm e.1) = true} +
          ((PMF.uniformOfFintype (U → IKM)).bind fun ikm => rest x.1 ikm) true := by
      rw [PMF.bind_apply, PMF.bind_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      refine tsum_le_tsum fun ikm => ?_
      by_cases hb : x.2.any (fun e => isBadKdfQuery a ikm e.1) = true
      · rw [ite_eq_left hb, PMF.pure_apply_self, mul_one, Set.indicator_of_mem hb]
        exact le_self_add
      · rw [ite_eq_right hb, Set.indicator_of_notMem hb, zero_add]
    have hlog : ((Fintype.card U * x.2.length : ℕ) : ℝ≥0∞) / (Fintype.card IKM : ℝ≥0∞) ≤
        ((Fintype.card U * T : ℕ) : ℝ≥0∞) / (Fintype.card IKM : ℝ≥0∞) := by
      gcongr
    refine hsplit.trans
      ((add_le_add ((uniform_hit_log_le a x.2).trans hlog) (hrest x.1)).trans_eq ?_)
    rw [← ENNReal.add_div, ← Nat.cast_add]
    congr 2
    ring

/-! ### Bad-Event Bounds over Uniform `(a, ikm)` Pairs -/

private theorem tsum_uniform_prod_indicator_eq [Fintype U] [DecidableEq U]
    [Fintype Salt] [Nonempty Salt] [Fintype IKM] [Nonempty IKM]
    (S : Set ((U → Salt) × (U → IKM))) (E : Set (U → Salt × IKM))
    (hiff : ∀ a ikm, (a, ikm) ∈ S ↔ (fun j => (a j, ikm j)) ∈ E) :
    (∑' a : U → Salt, PMF.uniformOfFintype (U → Salt) a *
      ∑' ikm : U → IKM, PMF.uniformOfFintype (U → IKM) ikm *
        Set.indicator S (fun _ => (1 : ℝ≥0∞)) (a, ikm)) =
      (PMF.uniformOfFintype (U → Salt × IKM)).toOuterMeasure E := by
  classical
  let e := (Equiv.arrowProdEquivProdArrow U (fun _ => Salt) (fun _ => IKM)).symm
  have he : (PMF.uniformOfFintype ((U → Salt) × (U → IKM))).map e =
      PMF.uniformOfFintype (U → Salt × IKM) := by
    relabel_uniform e
  rw [← he, PMF.toOuterMeasure_map_apply,
    ← Probability.PMF.uniformOfFintype_prod, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun a => congrArg (PMF.uniformOfFintype (U → Salt) a * ·) ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun ikm => ?_
  by_cases h : e (a, ikm) ∈ E
  · rw [Set.indicator_of_mem ((hiff a ikm).mpr h), mul_one,
      Set.indicator_of_mem (show ikm ∈ _ from h)]
  · rw [Set.indicator_of_notMem (mt (hiff a ikm).mp h), mul_zero,
      Set.indicator_of_notMem (show ikm ∉ _ from h)]

private theorem prob_bad_fixed_le [Fintype U] [DecidableEq U]
    [Fintype Salt] [Nonempty Salt] [Fintype IKM] [Nonempty IKM]
    {P : ℕ} (O : BitFixingOracle (Salt × IKM × Info) Out P) :
    (∑' a : U → Salt, PMF.uniformOfFintype (U → Salt) a *
      ∑' ikm : U → IKM, PMF.uniformOfFintype (U → IKM) ikm *
        Set.indicator {p : (U → Salt) × (U → IKM) |
          ∃ (j : U) (info : Info), (p.1 j, p.2 j, info) ∈ O.fixed} (fun _ => (1 : ℝ≥0∞)) (a, ikm)) ≤
      ((Fintype.card U * P : ℕ) : ℝ≥0∞) /
        ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card IKM : ℝ≥0∞)) := by
  classical
  let badPairs : Finset (Salt × IKM) := O.fixed.image fun d => (d.1, d.2.1)
  have hbad_card : badPairs.card ≤ P := Finset.card_image_le.trans O.card_le
  rw [tsum_uniform_prod_indicator_eq _ {g : U → Salt × IKM | ∃ j : U, g j ∈ badPairs}
    fun a ikm => by simp [badPairs]]
  have hj (j : U) : (PMF.uniformOfFintype (U → Salt × IKM)).toOuterMeasure
      {g | g j ∈ badPairs} ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card IKM : ℝ≥0∞)) := by
    change (PMF.uniformOfFintype (U → Salt × IKM)).toOuterMeasure
      ((fun g : U → Salt × IKM => g j) ⁻¹' {x | x ∈ badPairs}) ≤ _
    rw [← PMF.toOuterMeasure_map_apply, Probability.PMF.uniformOfFintype_pi_map_eval,
      Probability.PMF.toOuterMeasure_uniformOfFintype]
    simp only [Set.mem_ofPred_eq, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv]
    gcongr
  refine (MeasureTheory.measure_mono
      (show {g : U → Salt × IKM | ∃ j : U, g j ∈ badPairs} ⊆
        ⋃ j : U, {g | g j ∈ badPairs} from fun _ ⟨j, hj⟩ => Set.mem_iUnion.mpr ⟨j, hj⟩)).trans
    ((MeasureTheory.measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum fun j _ => hj j).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, Nat.cast_mul]

private theorem prob_bad_coll_le [Fintype U] [DecidableEq U]
    [Fintype Salt] [Nonempty Salt] [Fintype IKM] [Nonempty IKM] :
    (∑' a : U → Salt, PMF.uniformOfFintype (U → Salt) a *
      ∑' ikm : U → IKM, PMF.uniformOfFintype (U → IKM) ikm *
        Set.indicator {p : (U → Salt) × (U → IKM) |
          ¬ Function.Injective fun j : U => (p.1 j, p.2 j)} (fun _ => (1 : ℝ≥0∞)) (a, ikm)) ≤
      ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ≥0∞) /
        ((2 * (Fintype.card Salt * Fintype.card IKM) : ℕ) : ℝ≥0∞) := by
  rw [tsum_uniform_prod_indicator_eq _ {g : U → Salt × IKM | ¬ Function.Injective g}
    fun _ _ => Iff.rfl]
  have hreal := Cslib.Probability.prob_not_injective_uniform_le U (Salt × IKM)
  have hden : 0 < ((2 * (Fintype.card Salt * Fintype.card IKM) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (mul_pos two_pos (mul_pos Fintype.card_pos Fintype.card_pos))
  rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [Fintype.card_prod, show (2 * ((Fintype.card Salt * Fintype.card IKM : ℕ) : ℝ)) =
      ((2 * (Fintype.card Salt * Fintype.card IKM) : ℕ) : ℝ) by push_cast; rfl,
    ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end Helpers

/-! ### Main `BF-ROM` and `AI-ROM` Distinguishing Bounds -/

section MainBounds

variable {U Salt IKM Info Out State : Type}
  [Fintype U] [DecidableEq U]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
  [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out]

section
variable {P : ℕ} (O : BitFixingOracle (Salt × IKM × Info) Out P)
  (B : (U → Salt) × Option (State × Out) →
    ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool)) (q : ℕ)

private noncomputable def saltedKdfRealSub (a : U → Salt) (ikm : U → IKM) : ℝ≥0∞ :=
  (O.toPMF.bind fun H => ProbComp.eval
    ((saltedKdfLoop (fun j info => ProbOracleComp.query (a j, ikm j, info)) a B q none).run
      (pure ∘ H))) true

private noncomputable def saltedKdfIdealSub (a : U → Salt) : ℝ≥0∞ :=
  (O.toPMF.bind fun H => (PMF.uniformOfFintype (U → Info → Out)).bind fun f => ProbComp.eval
    ((saltedKdfLoop (fun j info => pure (f j info)) a B q none).run (pure ∘ H))) true

private noncomputable def saltedKdfPtErr (a : U → Salt) (ikm : U → IKM) : ℝ≥0∞ :=
  Set.indicator {p : (U → Salt) × (U → IKM) |
      ∃ (j : U) (info : Info), (p.1 j, p.2 j, info) ∈ O.fixed} (fun _ => 1) (a, ikm) +
    Set.indicator {p : (U → Salt) × (U → IKM) |
      ¬ Function.Injective fun j : U => (p.1 j, p.2 j)} (fun _ => 1) (a, ikm) +
    (O.toPMF.bind fun H => (PMF.uniformOfFintype (U → Info → Out)).bind fun f =>
      hitKdfLoop H f a ikm B q none) true

omit [Nonempty Salt] [Nonempty IKM] in
private theorem bfrom_saltedKdf_pt (a : U → Salt) (ikm : U → IKM) :
    saltedKdfRealSub O B q a ikm ≤ saltedKdfIdealSub O B q a + saltedKdfPtErr O B q a ikm ∧
    saltedKdfIdealSub O B q a ≤ saltedKdfRealSub O B q a ikm + saltedKdfPtErr O B q a ikm := by
  by_cases hbad : (∃ (j : U) (info : Info), (a j, ikm j, info) ∈ O.fixed) ∨
      ¬ Function.Injective fun j : U => (a j, ikm j)
  · have h1 : 1 ≤ saltedKdfPtErr O B q a ikm := by
      rcases hbad with hfix | hinj
      · exact le_add_of_le_left (le_add_of_le_left (by simp [hfix]))
      · exact le_add_of_le_left (le_add_of_le_right (by simp [hinj]))
    exact ⟨(PMF.coe_le_one _ _).trans (h1.trans le_add_self),
      (PMF.coe_le_one _ _).trans (h1.trans le_add_self)⟩
  · push Not at hbad
    have hp : saltedKdfRealSub O B q a ikm = (O.toPMF.bind fun H => (PMF.uniformOfFintype _).bind
        fun f => ProbComp.eval ((saltedKdfLoop (fun j info =>
          ProbOracleComp.query (a j, ikm j, info)) a B q none).run fun x =>
          pure (Function.extend (sliceEmbed a ikm) (Function.uncurry f) H x))) true :=
      congrArg (· true) (toPMF_bind_plantMulti O a ikm hbad.2 hbad.1 fun H => ProbComp.eval
        ((saltedKdfLoop (fun j info => ProbOracleComp.query (a j, ikm j, info)) a B q none).run
          (pure ∘ H))).symm
    have hside (X Y : (Salt × IKM × Info → Out) → (U → Info → Out) → ℝ≥0∞)
        (hXY : ∀ H f, X H f ≤ Y H f + hitKdfLoop H f a ikm B q none true) :
        (∑' H, O.toPMF H * ∑' f, PMF.uniformOfFintype (U → Info → Out) f * X H f) ≤
          (∑' H, O.toPMF H * ∑' f, PMF.uniformOfFintype (U → Info → Out) f * Y H f) +
            (O.toPMF.bind fun H => (PMF.uniformOfFintype (U → Info → Out)).bind fun f =>
              hitKdfLoop H f a ikm B q none) true := by
      simp only [PMF.bind_apply, ← tsum_add, ← mul_add]
      exact tsum_le_tsum fun H => mul_le_mul_right (tsum_le_tsum fun f =>
        mul_le_mul_right (hXY H f) _) _
    have hL := hside _ _ fun H f => (saltedKdfLoop_plant_le_add_hit H f a ikm hbad.2 B q none).1
    have hR := hside _ _ fun H f => (saltedKdfLoop_plant_le_add_hit H f a ikm hbad.2 B q none).2
    simp only [saltedKdfRealSub, saltedKdfIdealSub, ← PMF.bind_apply] at hp hL hR ⊢
    rw [← hp] at hL hR
    exact ⟨hL.trans (add_le_add_right le_add_self _), hR.trans (add_le_add_right le_add_self _)⟩

private theorem bfrom_saltedKdf_one_side {T : ℕ} (hB : ∀ c, (B c).IsQueryBounded T) :
    let Bnd : ℝ≥0∞ :=
      ((Fintype.card U * P : ℕ) : ℝ≥0∞) /
          ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card IKM : ℝ≥0∞)) +
        ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ≥0∞) /
          ((2 * (Fintype.card Salt * Fintype.card IKM) : ℕ) : ℝ≥0∞) +
        ((Fintype.card U * (q + 1) * T : ℕ) : ℝ≥0∞) / (Fintype.card IKM : ℝ≥0∞)
    bfromGame O (saltedKdfRealExp q) B true ≤ bfromGame O (saltedKdfIdealExp q) B true + Bnd ∧
    bfromGame O (saltedKdfIdealExp q) B true ≤ bfromGame O (saltedKdfRealExp q) B true + Bnd := by
  have hreal_eq : bfromGame O (saltedKdfRealExp q) B true = ∑' a, PMF.uniformOfFintype _ a *
      ∑' ikm, PMF.uniformOfFintype _ ikm * saltedKdfRealSub O B q a ikm := by
    simp only [bfromGame, evalAgainstOracle, saltedKdfRealExp, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm, congrArg (PMF.uniformOfFintype (U → Salt)).bind
      (funext fun a => PMF.bind_comm _ _ _)]
    simp only [PMF.bind_apply, saltedKdfRealSub, Function.comp_def]
  have hideal_eq : bfromGame O (saltedKdfIdealExp q) B true = ∑' a : U → Salt,
      PMF.uniformOfFintype _ a *
        ∑' ikm : U → IKM, PMF.uniformOfFintype _ ikm * saltedKdfIdealSub O B q a := by
    simp only [bfromGame, evalAgainstOracle, saltedKdfIdealExp, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    simp only [PMF.bind_apply, saltedKdfIdealSub, Function.comp_def]
    exact tsum_congr fun a => congrArg _ (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hhit : (∑' a, PMF.uniformOfFintype (U → Salt) a * ∑' ikm, PMF.uniformOfFintype _ ikm *
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (U → Info → Out)).bind fun f =>
        hitKdfLoop H f a ikm B q none) true) ≤
      ((Fintype.card U * (q + 1) * T : ℕ) : ℝ≥0∞) / (Fintype.card IKM : ℝ≥0∞) :=
    Probability.PMF.tsum_mul_le_of_support _ fun a _ => by
      rw [← PMF.bind_apply, PMF.bind_comm, PMF.bind_apply]
      refine Probability.PMF.tsum_mul_le_of_support _ fun H _ => ?_
      rw [PMF.bind_comm, PMF.bind_apply]
      exact Probability.PMF.tsum_mul_le_of_support _ fun f _ =>
        (avg_hitKdfLoop_le H f a hB q none).trans_eq (by rw [mul_comm (q + 1)])
  have hmono (F G : (U → Salt) → (U → IKM) → ℝ≥0∞)
      (hFG : ∀ a ikm, F a ikm ≤ G a ikm + saltedKdfPtErr O B q a ikm) :
      (∑' a, PMF.uniformOfFintype _ a * ∑' ikm, PMF.uniformOfFintype _ ikm * F a ikm) ≤
        (∑' a, PMF.uniformOfFintype _ a * ∑' ikm, PMF.uniformOfFintype _ ikm * G a ikm) + _ :=
    (tsum_le_tsum fun a => mul_le_mul_right (tsum_le_tsum fun ikm =>
      mul_le_mul_right (hFG a ikm) _) _).trans
      ((le_of_eq (by simp only [saltedKdfPtErr, mul_add, tsum_add])).trans (add_le_add le_rfl
        (add_le_add (add_le_add (prob_bad_fixed_le (U := U) O)
          (prob_bad_coll_le (U := U) (Salt := Salt) (IKM := IKM))) hhit)))
  rw [hreal_eq, hideal_eq]
  exact ⟨hmono (saltedKdfRealSub O B q) (fun a _ => saltedKdfIdealSub O B q a)
      fun a ikm => (bfrom_saltedKdf_pt O B q a ikm).1,
    hmono (fun a _ => saltedKdfIdealSub O B q a) (saltedKdfRealSub O B q)
      fun a ikm => (bfrom_saltedKdf_pt O B q a ikm).2⟩

end

/-- **BF-ROM Multi-User, Multi-Context Salted KDF Bound.** Against any `P`-bit-fixing oracle `O`
on `Salt x IKM x Info -> Out`, every adaptive `q`-derivation-query adversary making at most `T`
random-oracle queries per round distinguishes `saltedKdfRealExp q` from `saltedKdfIdealExp q` with
advantage at most
`|U| * P / (|Salt| * |IKM|) + |U| * (|U| - 1) / (2 * |Salt| * |IKM|) + |U| * (q + 1) * T / |IKM|`.
For a single user (`U = Unit`), the collision term vanishes identically. -/
public theorem bfrom_saltedKdf_le {P q T : ℕ} (O : BitFixingOracle (Salt × IKM × Info) Out P)
    (B : (U → Salt) × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × IKM × Info => Out) ((U × Info × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedKdfRealExp q) B)
      (bfromGame O (saltedKdfIdealExp q) B) : ℝ) ≤
      ((Fintype.card U * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ)) +
        ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ) /
          (2 * ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ))) +
        ((Fintype.card U * (q + 1) * T : ℕ) : ℝ) / (Fintype.card IKM : ℝ) := by
  obtain ⟨h1, h2⟩ := bfrom_saltedKdf_one_side O B q hB
  have hneS : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hneI : (Fintype.card IKM : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hne1 := ENNReal.div_ne_top (ENNReal.natCast_ne_top (Fintype.card U * P))
    (mul_ne_zero hneS hneI)
  have hne2 : ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ≥0∞) /
      ((2 * (Fintype.card Salt * Fintype.card IKM) : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr
      (mul_ne_zero two_ne_zero (mul_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero)))
  have hne3 := ENNReal.div_ne_top (ENNReal.natCast_ne_top (Fintype.card U * (q + 1) * T)) hneI
  have hle := Game.advantage_le_of_apply_le
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩, hne3⟩) h1 h2
  ennreal_to_real at hle
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle

/-- **AI-ROM Multi-User, Multi-Context Salted KDF Bound (exponential form).** For all `P >= 1` and
`slack > 0`, every `(S, T)`-`AI-ROM` adversary distinguishes `saltedKdfRealGame q` from
`saltedKdfIdealGame q` with advantage at most the `BF-ROM` bound plus
`2 * (1 - exp(-log 2 * (S + slack) * (q * (T + 1) + T) / P)) + 2 ^ (-slack)`. -/
public theorem airom_saltedKdf_le_exp {S q T P : ℕ}
    (A : AIROMAdversary (Salt × IKM × Info) Out S
      ((U → Salt) × Option (State × Out)) ((U × Info × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedKdfRealGame q A) (saltedKdfIdealGame q A) : ℝ) ≤
      ((Fintype.card U * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ)) +
        ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ) /
          (2 * ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ))) +
        ((Fintype.card U * (q + 1) * T : ℕ) : ℝ) / (Fintype.card IKM : ℝ) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) *
          ((q * (T + 1) + T : ℕ) : ℝ) / (P : ℝ)))) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedKdfRealExp q) (saltedKdfIdealExp q)
    (fun _ hB => isQueryBounded_saltedKdfRealExp hB)
    (fun _ hB => (isQueryBounded_saltedKdfIdealExp hB).mono (by
      have heq : q * (T + 1) + T = (q + 1) * T + q := by ring
      omega))
    A hA hP hslack fun O σ => bfrom_saltedKdf_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Multi-User, Multi-Context Salted KDF Bound (linear form).** Linearizes
`1 - exp(-x) <= x` from `airom_saltedKdf_le_exp` via `airom_to_bfrom_distinguish_of_le`. -/
public theorem airom_saltedKdf_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × IKM × Info) Out S
      ((U → Salt) × Option (State × Out)) ((U × Info × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedKdfRealGame q A) (saltedKdfIdealGame q A) : ℝ) ≤
      ((Fintype.card U * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ)) +
        ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ) /
          (2 * ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ))) +
        ((Fintype.card U * (q + 1) * T : ℕ) : ℝ) / (Fintype.card IKM : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKdfRealExp q) (saltedKdfIdealExp q)
    (fun _ hB => isQueryBounded_saltedKdfRealExp hB)
    (fun _ hB => (isQueryBounded_saltedKdfIdealExp hB).mono (by
      have heq : q * (T + 1) + T = (q + 1) * T + q := by ring
      omega))
    A hA hP hslack fun O σ => bfrom_saltedKdf_le O (A.online σ) (hA.online_bounded σ)

/-- **AM-GM Optimized AI-ROM Salted KDF Bound.** Optimizing the presampling budget `P` yields
advantage at most `2 * sqrt(2 * log 2 * |U| * (S + slack) * (q * (T + 1) + T) / (|Salt| * |IKM|)) +
|U| * (|U| + 1) / (2 * |Salt| * |IKM|) + |U| * (q + 1) * T / |IKM| + 2 ^ (-slack)`. -/
public theorem airom_saltedKdf_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (Salt × IKM × Info) Out S
      ((U → Salt) × Option (State × Out)) ((U × Info × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedKdfRealGame q A) (saltedKdfIdealGame q A) : ℝ) ≤
      2 * Real.sqrt (2 * Real.log 2 * (Fintype.card U : ℝ) * ((S : ℝ) + slack) *
          ((q * (T + 1) + T : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ))) +
        ((Fintype.card U * (Fintype.card U + 1) : ℕ) : ℝ) /
          (2 * ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ))) +
        ((Fintype.card U * (q + 1) * T : ℕ) : ℝ) / (Fintype.card IKM : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  let C : ℝ := 2 * Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ)
  by_cases hu0 : Fintype.card U = 0
  · simp only [hu0, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.sqrt_zero, zero_add]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    let P : ℕ := Nat.ceil (C / ε) + 1
    have hbase := airom_saltedKdf_le (q := q) A hA (Nat.le_add_left 1 _) hslack (P := P)
    simp only [hu0, Nat.cast_zero, zero_mul, zero_div, zero_add] at hbase
    have hCP : C / (P : ℝ) < ε := (div_lt_iff₀ (by positivity)).mpr (by
      linarith [(div_lt_iff₀ hε).mp (show C / ε < P from
        (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _))])
    linarith
  · let u : ℝ := Fintype.card U
    let N : ℝ := (Fintype.card Salt : ℝ) * Fintype.card IKM
    have hu_pos : 0 < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0)
    have hN_pos : 0 < N :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    let x : ℝ := Real.sqrt (C * N / u)
    let P : ℕ := max 1 (Nat.ceil x)
    have hC0 : 0 ≤ C :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
        (by positivity)) (Nat.cast_nonneg _)
    have hsqrt_eq : u * x / N = Real.sqrt (u * C / N) := by
      rw [← Real.sqrt_sq (show 0 ≤ u * x / N by positivity)]
      congr 1
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have ht2 : C / (P : ℝ) ≤ Real.sqrt (u * C / N) := by
      rcases hC0.eq_or_lt with hC_zero | hC_pos
      · simp [← hC_zero]
      · have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
        have hCx : C / x = Real.sqrt (u * C / N) := by
          rw [← hsqrt_eq, div_eq_div_iff hx_pos.ne' hN_pos.ne', mul_assoc u,
            Real.mul_self_sqrt (by positivity)]
          field_simp
        exact (div_le_div_of_nonneg_left hC_pos.le hx_pos
          ((Nat.le_ceil x).trans (by exact_mod_cast le_max_right 1 _))).trans_eq hCx
    have ht1 : u * (P : ℝ) / N ≤ Real.sqrt (u * C / N) + u / N := by
      have hP_le : (P : ℝ) ≤ x + 1 := by
        simpa [P] using ⟨by linarith [Real.sqrt_nonneg (C * N / u)],
          (Nat.ceil_lt_add_one (Real.sqrt_nonneg (C * N / u))).le⟩
      have hmul : u * (P : ℝ) / N ≤ u * (x + 1) / N := by gcongr
      linarith [hsqrt_eq, show u * (x + 1) / N = u * x / N + u / N by ring]
    have hcomb : u / N + ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ) / (2 * N) =
        ((Fintype.card U * (Fintype.card U + 1) : ℕ) : ℝ) / (2 * N) := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hu0), Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, show u / N = 2 * (Fintype.card U : ℝ) / (2 * N) by ring, ← add_div]
      congr 1
      ring
    have hbase := airom_saltedKdf_le (q := q) A hA (le_max_left 1 _) hslack (P := P)
    have hrad : u * C / N = 2 * Real.log 2 * (Fintype.card U : ℝ) * ((S : ℝ) + slack) *
        ((q * (T + 1) + T : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ)) := by
      dsimp only [u, N, C]
      ring
    rw [hrad] at ht1 ht2
    dsimp only [u, N, C] at ht1 ht2 hcomb
    simp only [Nat.cast_mul] at hcomb hbase ⊢
    linarith

end MainBounds

private theorem saltedKdf_asymptotic_bound (u S : ℝ) (n : ℕ) (Texp N : ℝ)
    (hu1 : 1 ≤ u) (hS0 : 0 ≤ S) (hT0 : 0 ≤ Texp)
    (hSI : u * (S + (n + 1)) * ((2 : ℝ) ^ n) ^ 2 ≤ N) :
    2 * Real.sqrt (2 * Real.log 2 * u * (S + (n + 1)) * Texp / N) ≤
      4 * (Texp + 1) / (2 : ℝ) ^ n := by
  have hlog2 : 2 * Real.log 2 ≤ 4 := by
    linarith [(Real.log_lt_iff_lt_exp two_pos).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])]
  have h2pos : 0 < (2 : ℝ) ^ n := by positivity
  have hN_pos : 0 < N :=
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)) hSI
  have hrad : 2 * Real.log 2 * u * (S + (n + 1)) * Texp / N ≤
      (2 * (Texp + 1) / (2 : ℝ) ^ n) ^ 2 := by
    rw [div_le_iff₀ hN_pos]
    calc 2 * Real.log 2 * u * (S + (n + 1)) * Texp
        = (2 * Real.log 2) * (u * (S + (n + 1))) * Texp := by ring
      _ ≤ 4 * (u * (S + (n + 1))) * (Texp + 1) ^ 2 := mul_le_mul
          (mul_le_mul_of_nonneg_right hlog2 (by nlinarith)) (by nlinarith) hT0 (by positivity)
      _ = (2 * (Texp + 1) / (2 : ℝ) ^ n) ^ 2 * (u * (S + (n + 1)) * ((2 : ℝ) ^ n) ^ 2) := by
          field_simp [h2pos.ne']
          ring
      _ ≤ (2 * (Texp + 1) / (2 : ℝ) ^ n) ^ 2 * N := by gcongr
  have hs := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_sq (by positivity)] at hs
  exact (mul_le_mul_of_nonneg_left hs zero_le_two).trans_eq (by ring)

/-- **Asymptotic `AI-ROM` Multi-User, Multi-Context Salted KDF Security.** For polynomially bounded
user counts `|U n|`, derivation counts `q n`, and per-round random-oracle queries `T n`, and any
advice schedule `S n` eventually satisfying
`|U n| * (S n + n + 1) * 2 ^ (2 * n) <= |Salt n| * |IKM n|` together with `2 ^ n <= |IKM n|`,
every `(S n, T n)`-`AI-ROM` adversary family has negligible distinguishing advantage. -/
public theorem negligible_airom_saltedKdf
    {U Salt IKM Info Out State : ℕ → Type}
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (IKM n)] [∀ n, Nonempty (IKM n)] [∀ n, DecidableEq (IKM n)]
    [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    {S q T : ℕ → ℕ}
    (hU : PolynomiallyBounded (fun n => Fintype.card (U n)))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSI : ∀ᶠ n in Filter.atTop,
      Fintype.card (U n) * (S n + n + 1) * 2 ^ (2 * n) ≤
        Fintype.card (Salt n) * Fintype.card (IKM n))
    (hIKM : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (IKM n))
    (A : ∀ n, AIROMAdversary (Salt n × IKM n × Info n) (Out n) (S n)
      ((U n → Salt n) × Option (State n × Out n)) ((U n × Info n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedKdfRealGame (q n) (A n))
      (saltedKdfIdealGame (q n) (A n))) := by
  let poly (n : ℕ) : ℕ :=
    4 * (q n * (T n + 1) + T n + 1) + Fintype.card (U n) * (Fintype.card (U n) + 1) +
      Fintype.card (U n) * (q n + 1) * T n
  have hpoly : PolynomiallyBounded poly :=
    (((PolynomiallyBounded.const 4).mul
      (((hq.mul (hT.add (.const 1))).add hT).add (.const 1))).add
      (hU.mul (hU.add (.const 1)))).add ((hU.mul (hq.add (.const 1))).mul hT)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedKdfRealGame (q n) (A n))
        (saltedKdfIdealGame (q n) (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSI, hIKM] with n hSIn hIKMn
    have hb := airom_saltedKdf_le_sqrt (q := q n) (A n) (hA n)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    by_cases hu0 : Fintype.card (U n) = 0
    · rw [hu0] at hb
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.sqrt_zero, mul_zero, zero_add] at hb
      exact hb.trans (le_add_of_nonneg_left (by positivity))
    · have hu1 : (1 : ℝ) ≤ Fintype.card (U n) := by exact_mod_cast Nat.pos_of_ne_zero hu0
      have hSInR : (Fintype.card (U n) : ℝ) * ((S n : ℝ) + ((n : ℝ) + 1)) * ((2 : ℝ) ^ n) ^ 2 ≤
          (Fintype.card (Salt n) : ℝ) * Fintype.card (IKM n) := by
        have hnat : ((Fintype.card (U n) * (S n + n + 1) * 2 ^ (2 * n) : ℕ) : ℝ) ≤
            ((Fintype.card (Salt n) * Fintype.card (IKM n) : ℕ) : ℝ) := Nat.cast_le.mpr hSIn
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul', pow_two] at hnat
        cast_linarith
      have ht1 := saltedKdf_asymptotic_bound (Fintype.card (U n)) (S n) n
        (q n * (T n + 1) + T n : ℕ) ((Fintype.card (Salt n) : ℝ) * Fintype.card (IKM n))
        hu1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hSInR
      have hN_ge : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * Fintype.card (IKM n) := by
        have h1 : (1 : ℝ) ≤ (Fintype.card (U n) : ℝ) * ((S n : ℝ) + ((n : ℝ) + 1)) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (S n), Nat.cast_nonneg (α := ℝ) n]
        have h2 : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ 2 := by
          nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
        nlinarith
      have ht2 : ((Fintype.card (U n) * (Fintype.card (U n) + 1) : ℕ) : ℝ) /
          (2 * ((Fintype.card (Salt n) : ℝ) * Fintype.card (IKM n))) ≤
          ((Fintype.card (U n) * (Fintype.card (U n) + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])
      have ht3 : ((Fintype.card (U n) * (q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (IKM n) : ℝ) ≤
          ((Fintype.card (U n) * (q n + 1) * T n : ℕ) : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hIKMn)
      have hrhs : 4 * (((q n * (T n + 1) + T n : ℕ) : ℝ) + 1) / (2 : ℝ) ^ n +
          ((Fintype.card (U n) * (Fintype.card (U n) + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n +
          ((Fintype.card (U n) * (q n + 1) * T n : ℕ) : ℝ) / (2 : ℝ) ^ n =
          (poly n : ℝ) / (2 : ℝ) ^ n := by
        rw [← add_div, ← add_div]
        congr 1
        dsimp only [poly]
        push_cast
        ring
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hb ht1 ht2 ht3 hrhs
      linarith
  negligible eventually hle

private theorem airom_saltedKdf_le_half_pow
    {U Salt IKM Info Out State : Type}
    [Fintype U] [DecidableEq U]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out]
    (n q : ℕ) {S T : ℕ}
    (hcardSK : 2 ^ n ≤ Fintype.card Salt * Fintype.card IKM)
    (A : AIROMAdversary (Salt × IKM × Info) Out S
      ((U → Salt) × Option (State × Out)) ((U × Info × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    Game.advantage (saltedKdfRealGame q A) (saltedKdfIdealGame q A) ≤
      (((Fintype.card U * Fintype.card U : ℕ) : ℝ≥0) +
          Real.toNNReal (2 * Real.log 2) *
            (((S + (n + 1)) * (q * (T + 1) + T) : ℕ) : ℝ≥0)) /
          (2 : ℝ≥0) ^ (n / 2) +
        (((Fintype.card U * (q + 1) * T : ℕ) : ℝ≥0) / (Fintype.card IKM : ℝ≥0)) +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
  rw [← NNReal.coe_le_coe]
  have hbound := airom_saltedKdf_le (q := q) A hA (P := 2 ^ (n / 2))
    Nat.one_le_two_pow (slack := (n + 1 : ℕ)) (by positivity)
  have hc_eq : (Real.toNNReal (2 * Real.log 2) : ℝ) = 2 * Real.log 2 :=
    Real.coe_toNNReal _ (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
  have h2pow : ((2 ^ (n / 2) : ℕ) : ℝ) = (2 : ℝ) ^ (n / 2) := by push_cast; rfl
  have hslack : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have hSK : (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ) := by
    exact_mod_cast hcardSK
  have ht1 : ((Fintype.card U * (2 ^ (n / 2) : ℕ) : ℕ) : ℝ) /
      ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ)) ≤
      (Fintype.card U : ℝ) / (2 : ℝ) ^ (n / 2) := by
    rw [Nat.cast_mul, h2pow]
    calc (Fintype.card U : ℝ) * (2 : ℝ) ^ (n / 2) /
          ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ))
        ≤ (Fintype.card U : ℝ) * (2 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n := by gcongr
      _ ≤ (Fintype.card U : ℝ) / (2 : ℝ) ^ (n / 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)
  have ht2 : ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ) /
      (2 * ((Fintype.card Salt : ℝ) * (Fintype.card IKM : ℝ))) ≤
      ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
    have hhalf : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (Nat.div_le_self n 2)
    linarith
  have hu_eq : (Fintype.card U : ℝ) + ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ) =
      ((Fintype.card U * Fintype.card U : ℕ) : ℝ) := by
    cases hU : Fintype.card U with
    | zero => simp
    | succ m =>
      push_cast
      ring
  have hrew : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      ((q * (T + 1) + T : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) =
      2 * Real.log 2 * (((S + (n + 1)) * (q * (T + 1) + T) : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
    push_cast
    ring
  rw [h2pow, hslack, hrew] at hbound
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_inv, NNReal.coe_ofNat, hc_eq]
  rw [add_div, ← hu_eq, add_div]
  linarith

/-- **Asymptotic `AI-ROM` Multi-User, Multi-Context Salted KDF Security (Polynomial Advice).**
Any `(S n, T n)`-`AI-ROM` adversary family with polynomially bounded user counts `|U n|`, advice
`S n`, derivation queries `q n`, and per-round RO queries `T n` has negligible distinguishing
advantage whenever `2 ^ n <= |IKM n|` eventually holds (even without large salts, e.g.
`Salt = Unit`). -/
public theorem negligible_airom_saltedKdf_of_polyAdvice
    {U Salt IKM Info Out State : ℕ → Type}
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (IKM n)] [∀ n, Nonempty (IKM n)] [∀ n, DecidableEq (IKM n)]
    [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    {S q T : ℕ → ℕ}
    (hU : PolynomiallyBounded (fun n => Fintype.card (U n)))
    (hS : PolynomiallyBounded S) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hIKM : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (IKM n))
    (A : ∀ n, AIROMAdversary (Salt n × IKM n × Info n) (Out n) (S n)
      ((U n → Salt n) × Option (State n × Out n)) ((U n × Info n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedKdfRealGame (q n) (A n))
      (saltedKdfIdealGame (q n) (A n))) := by
  let c : ℝ≥0 := Real.toNNReal (2 * Real.log 2)
  let poly (n : ℕ) : ℕ :=
    Fintype.card (U n) * Fintype.card (U n) +
      Fintype.card (U n) * (q n + 1) * T n +
      (S n + (n + 1)) * (q n * (T n + 1) + T n)
  have hpoly : PolynomiallyBounded poly :=
    ((hU.mul hU).add ((hU.mul (hq.add (.const 1))).mul hT)).add
      ((hS.add (PolynomiallyBounded.id.add (.const 1))).mul
        ((hq.mul (hT.add (.const 1))).add hT))
  have hle : ∀ᶠ n in Filter.atTop,
      Game.advantage (saltedKdfRealGame (q n) (A n)) (saltedKdfIdealGame (q n) (A n)) ≤
        ((1 + c : ℝ≥0) * (poly n : ℝ≥0)) / (2 : ℝ≥0) ^ (n / 2) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
    filter_upwards [hIKM] with n hIKMn
    have hcardSK : 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (IKM n) :=
      hIKMn.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
    have hIKM_half : (2 : ℝ≥0) ^ (n / 2) ≤ Fintype.card (IKM n) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self n 2)).trans hIKMn
    have ht3 : (((Fintype.card (U n) * (q n + 1) * T n : ℕ) : ℝ≥0) /
          (Fintype.card (IKM n) : ℝ≥0)) ≤
        (((Fintype.card (U n) * (q n + 1) * T n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n / 2)) := by
      gcongr
    refine (airom_saltedKdf_le_half_pow n (q n) hcardSK (A n) (hA n)).trans ?_
    refine add_le_add ?_ le_rfl
    refine (add_le_add le_rfl ht3).trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ zero_le
    set a : ℝ≥0 := ((Fintype.card (U n) * Fintype.card (U n) : ℕ) : ℝ≥0)
    set b : ℝ≥0 := ((Fintype.card (U n) * (q n + 1) * T n : ℕ) : ℝ≥0)
    set d : ℝ≥0 := (((S n + (n + 1)) * (q n * (T n + 1) + T n) : ℕ) : ℝ≥0)
    have hpoly_eq : (poly n : ℝ≥0) = a + b + d := by
      dsimp only [poly, a, b, d]
      push_cast
      rfl
    rw [hpoly_eq]
    calc a + c * d + b ≤ a + c * d + b + (c * a + c * b + d) := le_add_of_nonneg_right zero_le
      _ = (1 + c) * (a + b + d) := by ring
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Zero-RO-Query Salted KDF Security (Even for Small `IKM`).** When the
online distinguisher makes zero random-oracle queries (`T = 0`), any `(S n, 0)`-`AI-ROM` adversary
family with polynomially bounded user counts `|U n|`, advice `S n`, and derivation queries `q n`
has negligible distinguishing advantage whenever `2 ^ n <= |Salt n| * |IKM n|` eventually holds.
Notice that `|IKM n|` alone need not grow exponentially: salting amortizes the advice `S n`
across `|Salt n| * |IKM n|`. -/
public theorem negligible_airom_saltedKdf_zeroRO
    {U Salt IKM Info Out State : ℕ → Type}
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (IKM n)] [∀ n, Nonempty (IKM n)] [∀ n, DecidableEq (IKM n)]
    [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    {S q : ℕ → ℕ}
    (hU : PolynomiallyBounded (fun n => Fintype.card (U n)))
    (hS : PolynomiallyBounded S) (hq : PolynomiallyBounded q)
    (hSK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (IKM n))
    (A : ∀ n, AIROMAdversary (Salt n × IKM n × Info n) (Out n) (S n)
      ((U n → Salt n) × Option (State n × Out n)) ((U n × Info n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n => Game.advantage (saltedKdfRealGame (q n) (A n))
      (saltedKdfIdealGame (q n) (A n))) := by
  let c : ℝ≥0 := Real.toNNReal (2 * Real.log 2)
  let poly (n : ℕ) : ℕ := Fintype.card (U n) * Fintype.card (U n) + (S n + (n + 1)) * q n
  have hpoly : PolynomiallyBounded poly :=
    (hU.mul hU).add ((hS.add (PolynomiallyBounded.id.add (.const 1))).mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      Game.advantage (saltedKdfRealGame (q n) (A n)) (saltedKdfIdealGame (q n) (A n)) ≤
        ((1 + c : ℝ≥0) * (poly n : ℝ≥0)) / (2 : ℝ≥0) ^ (n / 2) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
    filter_upwards [hSK] with n hSKn
    refine (airom_saltedKdf_le_half_pow n (q n) hSKn (A n) (hA n)).trans ?_
    refine add_le_add ?_ le_rfl
    simp only [Nat.mul_zero, Nat.cast_zero, zero_div, add_zero, Nat.zero_add, mul_one]
    refine div_le_div_of_nonneg_right ?_ zero_le
    set a : ℝ≥0 := ((Fintype.card (U n) * Fintype.card (U n) : ℕ) : ℝ≥0)
    set d : ℝ≥0 := (((S n + (n + 1)) * q n : ℕ) : ℝ≥0)
    have hpoly_eq : (poly n : ℝ≥0) = a + d := by
      dsimp only [poly, a, d]
      push_cast
      rfl
    rw [hpoly_eq]
    calc a + c * d ≤ a + c * d + (c * a + d) := le_add_of_nonneg_right zero_le
      _ = (1 + c) * (a + d) := by ring
  negligible eventually hle

/-! ### Unsalted Fixed-Advice Separation Witness -/

private noncomputable def unsaltedKdfTable {IKM Info Out : Type}
    (info0 info1 : Info) (H : Unit × IKM × Info → Out) : Out → Out :=
  open scoped Classical in
  Function.extend (fun ikm : IKM => H ((), ikm, info0)) (fun ikm => H ((), ikm, info1)) id

/-- Zero-RO-query, two-derivation-query preprocessing adversary against the unsalted KDF
`H((), ikm, info)`: when `|Out -> Out| <= 2 ^ S`, `preprocess H` records a table mapping each key
`k0` in the image of `ikm |-> H((), ikm, info0)` to `H((), ikm, info1)`. Online, it requests keys
for `info0` and `info1` and outputs `decide (k1 = table k0)` with zero RO queries. -/
public noncomputable def unsaltedKdfTableAdversary {IKM Info Out : Type}
    [Fintype Out] [DecidableEq Out]
    (info0 info1 : Info) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    AIROMAdversary (Unit × IKM × Info) Out S
      ((Unit → Unit) × Option (Option Out × Out)) ((Unit × Info × Option Out) ⊕ Bool) where
  preprocess H := tableEmb hS (unsaltedKdfTable info0 info1 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl ((), info0, none))
    | some (none, k0) => pure (Sum.inl ((), info1, some k0))
    | some (some k0, k1) =>
      pure (Sum.inr (decide (k1 = Function.extend (tableEmb hS) id (fun _ => id) σ k0)))

/-- `unsaltedKdfTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedKdfTableAdversary_isQueryBounded {IKM Info Out : Type}
    [Fintype Out] [DecidableEq Out]
    (info0 info1 : Info) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (unsaltedKdfTableAdversary (IKM := IKM) info0 info1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedKdfTableAdversary]
    rcases c.2 with _ | ⟨_ | _, _⟩ <;> exact .pure _ 0

private theorem saltedKdfLoop_unsaltedTable_eval {IKM Info Out : Type}
    [Fintype Out] [DecidableEq Out]
    (info0 info1 : Info) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S)
    (der : Unit → Info → ProbOracleComp (fun _ : Unit × IKM × Info => Out) Out)
    (a : Unit → Unit) (H : Unit × IKM × Info → Out) (tbl : Out → Out) :
    ProbComp.eval ((saltedKdfLoop der a
      ((unsaltedKdfTableAdversary (IKM := IKM) info0 info1 hS).online (tableEmb hS tbl))
      2 none).run fun x => pure (H x)) =
    (ProbComp.eval ((der () info0).run fun x => pure (H x))).bind fun k0 =>
      (ProbComp.eval ((der () info1).run fun x => pure (H x))).map fun k1 =>
        decide (k1 = tbl k0) := by
  unfold saltedKdfLoop
  dsimp only [unsaltedKdfTableAdversary]
  simp only [run_bind, pure_bind, ProbComp.eval_bind]
  refine congrArg _ (funext fun k0 => ?_)
  unfold saltedKdfLoop
  simp only [run_bind, pure_bind, ProbComp.eval_bind]
  refine congrArg _ (funext fun k1 => ?_)
  unfold saltedKdfLoop
  rw [(tableEmb hS).injective.extend_apply id (fun _ => id) tbl]
  rfl

private theorem unsaltedKdfReal_win {IKM Info Out : Type}
    [Fintype IKM] [Nonempty IKM] [Fintype Out] [DecidableEq Out]
    (info0 info1 : Info) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S)
    (H : Unit × IKM × Info → Out) :
    let A := unsaltedKdfTableAdversary (IKM := IKM) info0 info1 hS
    Pr[(saltedKdfRealExp 2 (A.online (A.preprocess H))).run fun x => pure (H x)] =
      (Fintype.card IKM : ℝ)⁻¹ * ∑ ikm : IKM,
        if H ((), ikm, info1) = unsaltedKdfTable info0 info1 H (H ((), ikm, info0))
        then (1 : ℝ) else 0 := by
  classical
  unfold saltedKdfRealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.univ_unique, Finset.sum_singleton,
    Fintype.card_unique, Nat.cast_one, inv_one, one_mul,
    Fintype.card_congr (Equiv.funUnique Unit IKM), ← Finset.mul_sum]
  refine congrArg _ ((Finset.sum_congr rfl fun ikm _ => ?_).trans
    (Fintype.sum_equiv (Equiv.funUnique Unit IKM) _ _ fun _ => rfl))
  rw [show (unsaltedKdfTableAdversary (IKM := IKM) info0 info1 hS).preprocess H =
        tableEmb hS (unsaltedKdfTable info0 info1 H) from rfl,
    show Pr[_] = (ProbComp.eval _ true).toReal from rfl, saltedKdfLoop_unsaltedTable_eval]
  simp only [run_query, ProbComp.eval_pure, PMF.pure_bind, PMF.map_apply, PMF.pure_apply,
    show (default : Unit → Unit) () = () from rfl, Equiv.funUnique_apply]
  split_ifs with h <;> simp_all [eq_comm]

private theorem unsaltedKdfReal_ge {IKM Info Out : Type}
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (info0 info1 : Info) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    ((Fintype.card Out : ℝ) / (Fintype.card IKM : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card IKM) ≤
      (Game.succProbability (saltedKdfRealGame (U := Unit) (Salt := Unit) 2
        (unsaltedKdfTableAdversary (IKM := IKM) info0 info1 hS)) : ℝ) := by
  classical
  let e : IKM ↪ Unit × IKM × Info := ⟨fun ikm => ((), ikm, info0), fun _ _ h => by simpa using h⟩
  rw [Game.coe_succProbability, saltedKdfRealGame, airomGame, Probability.PMF.bind_apply_toReal,
    Finset.sum_congr rfl fun H _ => congrArg _ (unsaltedKdfReal_win info0 info1 hS H),
    show ((Fintype.card Out : ℝ) / (Fintype.card IKM : ℝ)) * (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^
      Fintype.card IKM) = (Fintype.card IKM : ℝ)⁻¹ * ∑ H : Unit × IKM × Info → Out,
      (uniformOracle (Unit × IKM × Info) Out H).toReal *
        ((Finset.univ.image fun ikm : IKM => H (e ikm)).card : ℝ) from by
      rw [expected_image_card_uniformOracle e]
      ring,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (image_card_le_sum_extend (fun ikm : IKM => H ((), ikm, info0))
      (fun ikm _ => H ((), ikm, info1)) id) (by positivity)) ENNReal.toReal_nonneg

private theorem unsaltedKdfIdeal_eq {IKM Info Out : Type}
    [Fintype IKM] [DecidableEq IKM] [Fintype Info] [DecidableEq Info]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {info0 info1 : Info} (hne : info0 ≠ info1) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (Game.succProbability (saltedKdfIdealGame (U := Unit) (Salt := Unit) 2
      (unsaltedKdfTableAdversary (IKM := IKM) info0 info1 hS)) : ℝ) =
      1 / (Fintype.card Out : ℝ) := by
  let A := unsaltedKdfTableAdversary (IKM := IKM) info0 info1 hS
  let tbl (H : Unit × IKM × Info → Out) : Out → Out := unsaltedKdfTable info0 info1 H
  have hpair : (PMF.uniformOfFintype (Unit → Info → Out)).map (fun f => (f () info0, f () info1)) =
      PMF.uniformOfFintype (Out × Out) := by
    let emb : Fin 2 ↪ Info := ⟨fun k => if k = 0 then info0 else info1,
      fun k₁ k₂ hk => by fin_cases k₁ <;> fin_cases k₂ <;> simp_all [hne.symm]⟩
    rw [show (fun f : Unit → Info → Out => (f () info0, f () info1)) =
        finTwoArrowEquiv Out ∘ (fun g : Info → Out => fun k => g (emb k)) ∘
          Equiv.funUnique Unit (Info → Out) from rfl, ← PMF.map_comp,
      ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv _,
      Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb,
      Probability.PMF.uniformOfFintype_map_equiv (finTwoArrowEquiv Out)]
  have hrun (H : Unit × IKM × Info → Out) :
      Pr[(saltedKdfIdealExp 2 (A.online (A.preprocess H))).run fun x => pure (H x)] =
        1 / (Fintype.card Out : ℝ) := by
    have hstep : ProbComp.eval ((saltedKdfIdealExp 2 (A.online (A.preprocess H))).run
        fun x => pure (H x)) = (PMF.uniformOfFintype (Unit → Info → Out)).map fun f =>
          decide (f () info1 = tbl H (f () info0)) := by
      unfold saltedKdfIdealExp
      simp only [run_bind, run_sample, ProbComp.eval_bind]
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
      rw [show A.preprocess H = tableEmb hS (tbl H) from rfl]
      dsimp only [A]
      simp_rw [saltedKdfLoop_unsaltedTable_eval info0 info1 hS _ a H (tbl H), run_pure,
        ProbComp.eval_pure, PMF.pure_bind]
      simp [ProbComp.eval_uniform, PMF.map, Function.comp_def]
    rw [show Pr[_] = (ProbComp.eval _ true).toReal from rfl, hstep,
      show (fun f : Unit → Info → Out => decide (f () info1 = tbl H (f () info0))) =
        (fun p : Out × Out => decide (p.2 = tbl H p.1)) ∘ (fun f => (f () info0, f () info1))
        from rfl, ← PMF.map_comp, hpair, ← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
    simp_rw [PMF.map_comp, ← PMF.bind_pure_comp, Function.comp_def, eq_comm (b := tbl H _)]
    simpa only [Game.coe_succProbability, NNReal.coe_inv, NNReal.coe_natCast, PMF.pure_map,
      one_div] using congrArg NNReal.toReal (Game.succProbability_bind_uniformOfFintype_decide_eq
        (PMF.uniformOfFintype Out) (fun k0 => PMF.pure (tbl H k0)))
  rw [Game.coe_succProbability, saltedKdfIdealGame, airomGame, Probability.PMF.bind_apply_toReal,
    Finset.sum_congr rfl fun H _ => congrArg _ (hrun H), ← Finset.sum_mul,
    Probability.PMF.sum_toReal, one_mul]

/-- **Unsalted KDF Fixed-Advice Break.** Whenever `info0 != info1` and `|Out -> Out| <= 2 ^ S`,
the zero-RO-query, two-derivation-query `unsaltedKdfTableAdversary` distinguishes the unsalted
(`Salt = Unit`, `U = Unit`) KDF from independent uniform keys with advantage at least
`(|Out| / |IKM|) * (1 - (1 - 1 / |Out|) ^ |IKM|) - 1 / |Out|`. -/
public theorem advantage_unsaltedKdfTableAdversary_ge {IKM Info Out : Type}
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {info0 info1 : Info} (hne : info0 ≠ info1) {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    ((Fintype.card Out : ℝ) / (Fintype.card IKM : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card IKM) -
      1 / (Fintype.card Out : ℝ) ≤
      (Game.advantage
        (saltedKdfRealGame (U := Unit) (Salt := Unit) 2
          (unsaltedKdfTableAdversary (IKM := IKM) info0 info1 hS))
        (saltedKdfIdealGame (U := Unit) (Salt := Unit) 2
          (unsaltedKdfTableAdversary (IKM := IKM) info0 info1 hS)) : ℝ) := by
  have hr := unsaltedKdfReal_ge (IKM := IKM) info0 info1 hS
  have hi := unsaltedKdfIdeal_eq (IKM := IKM) hne hS
  rw [Game.coe_advantage]
  exact (by linarith : _ ≤ _ - _).trans (le_abs_self _)

/-- **Salted vs. Unsalted KDF Separation Witness.** On `U = Unit`, `IKM = Out = BitString 3`,
`Info = Bool`, `S = 24`, `q = 2`, and `T = 0` online random-oracle queries: the unsalted
(`Salt = Unit`) KDF is distinguished with advantage at least `1 / 2`, whereas every
`(24, 0)`-`AI-ROM` adversary against the salted KDF (`Salt = BitString 30`) has advantage `< 1 / 2`.
-/
public theorem salted_vs_unsalted_kdf_separation :
    (∃ (hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24),
      (unsaltedKdfTableAdversary (IKM := BitString 3) false true hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedKdfRealGame (U := Unit) (Salt := Unit) 2
          (unsaltedKdfTableAdversary (IKM := BitString 3) false true hS))
        (saltedKdfIdealGame (U := Unit) (Salt := Unit) 2
          (unsaltedKdfTableAdversary (IKM := BitString 3) false true hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 30 × BitString 3 × Bool) (BitString 3) 24
        ((Unit → BitString 30) × Option (State × BitString 3))
        ((Unit × Bool × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedKdfRealGame 2 A) (saltedKdfIdealGame 2 A) : ℝ) < 1 / 2) := by
  constructor
  · have hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24 := by simp [BitString]
    refine ⟨hS, unsaltedKdfTableAdversary_isQueryBounded false true hS, ?_⟩
    have h := advantage_unsaltedKdfTableAdversary_ge (IKM := BitString 3)
      (info0 := false) (info1 := true) Bool.false_ne_true hS
    rw [show Fintype.card (BitString 3) = 8 by simp [BitString]] at h
    exact le_trans (by norm_num) h
  · intro State A hA
    have h := airom_saltedKdf_le (q := 2) (T := 0) (P := 512) (slack := 4)
      A hA (by decide) (by norm_num)
    have hlog : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [show Fintype.card (BitString 30) = 2 ^ 30 by simp [BitString],
      show Fintype.card (BitString 3) = 8 by simp [BitString], Fintype.card_unit, h2pow] at h
    linarith

/-! ### Single-Query Unsalted `(IKM -> Out)` Separation Witness -/

private noncomputable def ikmTableEmb {IKM Out : Type} [Fintype IKM] [DecidableEq IKM]
    [Fintype Out] {S : ℕ} (hS : Fintype.card (IKM → Out) ≤ 2 ^ S) :
    (IKM → Out) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

/-- Zero-RO-query, single-derivation-query preprocessing adversary against the unsalted
(`Salt = Unit`, `U = Unit`) KDF when `|IKM -> Out| <= 2 ^ S`: `preprocess H` encodes the column
`ikm |-> H ((), ikm, info₀)` into `S` advice bits, and `online` queries `info₀` once and checks
whether the reply lies in the stored column image. -/
public noncomputable def unsaltedKdfOneQueryAdversary {IKM Info Out : Type}
    [Fintype IKM] [DecidableEq IKM] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (info₀ : Info) {S : ℕ} (hS : Fintype.card (IKM → Out) ≤ 2 ^ S) :
    AIROMAdversary (Unit × IKM × Info) Out S
      ((Unit → Unit) × Option (Unit × Out)) ((Unit × Info × Unit) ⊕ Bool) where
  preprocess H := ikmTableEmb hS fun ikm => H ((), ikm, info₀)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl ((), info₀, ()))
    | some (_, y) =>
      open scoped Classical in
      let dec := Function.invFun (ikmTableEmb hS)
      pure (Sum.inr (decide (∃ ikm : IKM, dec σ ikm = y)))

/-- `unsaltedKdfOneQueryAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedKdfOneQueryAdversary_isQueryBounded {IKM Info Out : Type}
    [Fintype IKM] [DecidableEq IKM] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (info₀ : Info) {S : ℕ} (hS : Fintype.card (IKM → Out) ≤ 2 ^ S) :
    (unsaltedKdfOneQueryAdversary info₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedKdfOneQueryAdversary]
    cases c.2 <;> exact .pure _ 0

private theorem ideal_oneQueryTableHit_prob_le {IKM Info Out : Type}
    [Fintype IKM] [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (info₀ : Info) (decH : IKM → Out) :
    Pr[(PMF.uniformOfFintype (Unit → Info → Out)).bind fun f =>
        PMF.pure (decide (∃ ikm : IKM, decH ikm = f () info₀))] ≤
      (Fintype.card IKM : ℝ) / (Fintype.card Out : ℝ) := by
  classical
  let targets : List Out := (Finset.univ : Finset IKM).toList.map decH
  have hproj : (PMF.uniformOfFintype (Unit → Info → Out)).map (fun f => f () info₀) =
      PMF.uniformOfFintype Out := by
    rw [show (fun f : Unit → Info → Out => f () info₀) =
        (fun g : Info → Out => g info₀) ∘ Equiv.funUnique Unit (Info → Out) from rfl,
      ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv _,
      Probability.PMF.uniformOfFintype_pi_map_eval]
  have hbind : (PMF.uniformOfFintype (Unit → Info → Out)).bind
      (fun f => PMF.pure (decide (∃ ikm : IKM, decH ikm = f () info₀))) =
      (PMF.uniformOfFintype Out).map (fun y => decide (y ∈ targets)) := by
    rw [← hproj, PMF.map_comp, ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun f => ?_)
    simp [targets, eq_comm]
  have hle : ((PMF.uniformOfFintype Out).map (fun y => decide (y ∈ targets))) true ≤
      (Fintype.card IKM : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Out) := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show (fun y => decide (y ∈ targets)) ⁻¹' {true} = {a | a ∈ targets} from
        Set.ext fun _ => by simp]
    simpa [targets] using Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets
  rw [show Pr[(PMF.uniformOfFintype (Unit → Info → Out)).bind fun f =>
        PMF.pure (decide (∃ ikm : IKM, decH ikm = f () info₀))] =
      (((PMF.uniformOfFintype Out).map (fun y => decide (y ∈ targets))) true).toReal from
    congrArg (fun ν : PMF Bool => (ν true).toReal) hbind]
  ennreal_to_real at hle
  simpa only [one_div, one_mul, div_eq_mul_inv] using hle

/-- **Unsalted Single-Query `(IKM -> Out)` Table Attack Lower Bound.** Whenever
`|IKM -> Out| <= 2 ^ S`, the zero-RO-query single-derivation-query adversary
`unsaltedKdfOneQueryAdversary` distinguishes the unsalted (`Salt = Unit`, `U = Unit`) KDF from
uniform with advantage at least `1 - |IKM| / |Out|` (even when `Info = Unit`). -/
public theorem advantage_unsaltedKdfOneQueryAdversary_ge {IKM Info Out : Type}
    [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (info₀ : Info) {S : ℕ} (hS : Fintype.card (IKM → Out) ≤ 2 ^ S) :
    1 - (Fintype.card IKM : ℝ) / (Fintype.card Out : ℝ) ≤
      (Game.advantage
        (saltedKdfRealGame (U := Unit) (Salt := Unit) 1
          (unsaltedKdfOneQueryAdversary info₀ hS))
        (saltedKdfIdealGame (U := Unit) (Salt := Unit) 1
          (unsaltedKdfOneQueryAdversary info₀ hS)) : ℝ) := by
  classical
  let A := unsaltedKdfOneQueryAdversary info₀ hS
  have hunit : PMF.uniformOfFintype (Unit → Unit) = PMF.pure (fun _ => ()) :=
    PMF.ext fun a => by
      simp [PMF.uniformOfFintype_apply, PMF.pure_apply, Subsingleton.elim a (fun _ => ())]
  have hreal_eq : saltedKdfRealGame 1 A = PMF.pure true := by
    simp only [saltedKdfRealGame, airomGame, saltedKdfRealExp, saltedKdfLoop, A,
      unsaltedKdfOneQueryAdversary, run_bind, run_sample, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hunit, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun ikm _ => ?_).trans (PMF.bind_const _ _)
    have hinv := Function.leftInverse_invFun (ikmTableEmb hS).injective
      (fun ikm' => H ((), ikm', info₀))
    change PMF.pure (decide (∃ ikm', Function.invFun (ikmTableEmb hS)
      (ikmTableEmb hS fun ikm'' => H ((), ikm'', info₀)) ikm' = H ((), ikm (), info₀))) =
      PMF.pure true
    rw [hinv]
    exact congrArg PMF.pure (decide_eq_true ⟨ikm (), rfl⟩)
  have hreal_succ : (1 : ℝ) ≤ (Game.succProbability (saltedKdfRealGame 1 A) : ℝ) := by
    rw [hreal_eq]
    simp [Game.succProbability]
  have hideal_succ :
      (Game.succProbability (saltedKdfIdealGame 1 A) : ℝ) ≤
        (Fintype.card IKM : ℝ) / (Fintype.card Out : ℝ) := by
    rw [Game.coe_succProbability]
    simp only [saltedKdfIdealGame, airomGame, saltedKdfIdealExp, saltedKdfLoop, A,
      unsaltedKdfOneQueryAdversary, run_bind, run_sample, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hunit, PMF.pure_bind]
    rw [Probability.PMF.bind_apply_toReal]
    calc ∑ H : (Unit × IKM × Info) → Out,
          ((uniformOracle (Unit × IKM × Info) Out) H).toReal *
            Pr[(PMF.uniformOfFintype (Unit → Info → Out)).bind fun f =>
              PMF.pure (decide (∃ ikm : IKM,
                Function.invFun (ikmTableEmb hS) (ikmTableEmb hS fun ikm' => H ((), ikm', info₀))
                  ikm = f () info₀))]
        ≤ ∑ H : (Unit × IKM × Info) → Out,
            ((uniformOracle (Unit × IKM × Info) Out) H).toReal *
              ((Fintype.card IKM : ℝ) / (Fintype.card Out : ℝ)) := by
          refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact ideal_oneQueryTableHit_prob_le info₀ _
      _ = (Fintype.card IKM : ℝ) / (Fintype.card Out : ℝ) := by
          rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_advantage]
  exact (by linarith : _ ≤ _ - _).trans (le_abs_self _)

/-- **Single-Query Unsalted vs Salted KDF Separation Witness.** At `(U, IKM, Info, Out, S, T, q) =
(Unit, BitString 2, Unit, BitString 4, 16, 0, 1)`:
1. Without salting (`Salt = Unit`), `unsaltedKdfOneQueryAdversary` makes zero online RO queries and
   one derivation query and achieves advantage at least `3 / 4`.
2. With salting (`Salt = BitString 16`), every `(16, 0)`-`AI-ROM` adversary has advantage `< 1 / 8`.
-/
public theorem salted_vs_unsalted_kdf_oneQuery_separation :
    (∃ (hS : Fintype.card (BitString 2 → BitString 4) ≤ 2 ^ 16),
      (unsaltedKdfOneQueryAdversary () hS).IsQueryBounded 0 ∧
      (3 / 4 : ℝ) ≤ (Game.advantage
        (saltedKdfRealGame (U := Unit) (Salt := Unit) 1
          (unsaltedKdfOneQueryAdversary () hS))
        (saltedKdfIdealGame (U := Unit) (Salt := Unit) 1
          (unsaltedKdfOneQueryAdversary () hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 16 × BitString 2 × Unit) (BitString 4) 16
        ((Unit → BitString 16) × Option (State × BitString 4))
        ((Unit × Unit × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedKdfRealGame 1 A) (saltedKdfIdealGame 1 A) : ℝ) < 1 / 8) := by
  refine ⟨?_, ?_⟩
  · have hS : Fintype.card (BitString 2 → BitString 4) ≤ 2 ^ 16 := by simp [BitString]
    refine ⟨hS, unsaltedKdfOneQueryAdversary_isQueryBounded () hS, ?_⟩
    have hadv := advantage_unsaltedKdfOneQueryAdversary_ge (IKM := BitString 2) (Info := Unit)
      (Out := BitString 4) () hS
    have hcardK : (Fintype.card (BitString 2) : ℝ) = 4 := by norm_num [BitString]
    have hcardR : (Fintype.card (BitString 4) : ℝ) = 16 := by norm_num [BitString]
    rw [hcardK, hcardR] at hadv
    linarith
  · intro State A hA
    have hbound := airom_saltedKdf_le (q := 1) (T := 0) (P := 2048) (slack := 5)
      A hA (by decide) (by norm_num)
    have hcardS : (Fintype.card (BitString 16) : ℝ) = 65536 := by norm_num [BitString]
    have hcardK : (Fintype.card (BitString 2) : ℝ) = 4 := by norm_num [BitString]
    have hlog : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp two_pos).mpr
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hcardS, hcardK, Fintype.card_unit, h2pow] at hbound
    simp only [Nat.cast_ofNat] at hbound
    linarith

/-! ### Non-Vacuity Witnesses -/

private example :
    (Game.advantage
      (bfromGame
        ({ fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false) } :
          BitFixingOracle (BitString 4 × BitString 4 × Bool) (BitString 4) 2)
        (saltedKdfRealExp (U := Fin 2) (State := Unit) 1)
        (fun _ => pure (Sum.inr true)))
      (bfromGame
        ({ fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false) } :
          BitFixingOracle (BitString 4 × BitString 4 × Bool) (BitString 4) 2)
        (saltedKdfIdealExp (U := Fin 2) (State := Unit) 1)
        (fun _ => pure (Sum.inr true))) : ℝ) ≤ 1 / 2 := by
  have h := bfrom_saltedKdf_le
    ({ fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false) } :
      BitFixingOracle (BitString 4 × BitString 4 × Bool) (BitString 4) 2)
    (U := Fin 2) (State := Unit) (q := 1) (T := 1)
    (fun _ => pure (Sum.inr true)) (fun _ => .pure _ 1)
  rw [show Fintype.card (BitString 4) = 16 by simp [BitString], Fintype.card_fin] at h
  exact h.trans (by norm_num)

private example {State : Type}
    (A : AIROMAdversary (BitString 10 × BitString 10 × Bool) (BitString 4) 4
      ((Fin 2 → BitString 10) × Option (State × BitString 4))
      ((Fin 2 × Bool × State) ⊕ Bool))
    (hA : A.IsQueryBounded 1) :
    (Game.advantage (saltedKdfRealGame 1 A) (saltedKdfIdealGame 1 A) : ℝ) < 1 / 2 := by
  have h := airom_saltedKdf_le_sqrt (q := 1) (T := 1) (slack := 4) A hA (by norm_num)
  have hlog : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [show Fintype.card (BitString 10) = 1024 by simp [BitString], Fintype.card_fin, h2pow] at h
  have hsq : Real.sqrt (2 * Real.log 2 * (2 : ℝ) * ((4 : ℝ) + 4) * ((1 * (1 + 1) + 1 : ℕ) : ℝ) /
      ((1024 : ℝ) * 1024)) ≤ 1 / 32 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
    push_cast
    linarith⟩
  linarith

end Cslib.Crypto.AIROM
