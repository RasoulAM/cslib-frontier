/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle GGM Tree PRF Definitions

This module defines a salted depth-`d` Goldreich-Goldwasser-Micali (GGM) pseudorandom function tree
evaluated via a salted random-oracle length-doubling PRG `H : Salt x Bool x Seed -> Seed`, with the
branch bit `Bool` providing left/right domain separation. It defines pure evaluation (`ggmEval`),
`d`-query oracle evaluation (`ggmEvalM`), the adaptive multi-query real and ideal PRF experiments
and `AI-ROM` games, and proves the query-count bounds and the exact zero-advantage edge cases at
`d = 0` and `q = 0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedGGM.ggmEval`, `Cslib.Crypto.AIROM.SaltedGGM.ggmEvalM`: pure and
  oracle-query evaluation of the depth-`d` salted GGM tree.
* `Cslib.Crypto.AIROM.SaltedGGM.saltedGgmLoop`: generic adaptive `r`-query PRF interaction loop
  carrying arbitrary private adversary state `State`.
* `Cslib.Crypto.AIROM.SaltedGGM.saltedGgmRealExp`,
  `Cslib.Crypto.AIROM.SaltedGGM.saltedGgmIdealExp`: real GGM and ideal uniform-function PRF
  experiments.
* `Cslib.Crypto.AIROM.SaltedGGM.saltedGgmRealGame`,
  `Cslib.Crypto.AIROM.SaltedGGM.saltedGgmIdealGame`: the corresponding `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedGGM.isQueryBounded_ggmEvalM`,
  `Cslib.Crypto.AIROM.SaltedGGM.run_ggmEvalM`: `ggmEvalM` makes at most `d` oracle queries and
  agrees with `ggmEval` against every fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedGGM.isQueryBounded_saltedGgmRealExp`,
  `Cslib.Crypto.AIROM.SaltedGGM.isQueryBounded_saltedGgmIdealExp`: both experiments turn a
  per-round `T`-query adversary into a `((q + 1) * T + q * d)`-query program.
* `Cslib.Crypto.AIROM.SaltedGGM.saltedGgm_advantage_eq_zero_of_depth_zero`,
  `Cslib.Crypto.AIROM.SaltedGGM.saltedGgm_advantage_eq_zero_of_queries_zero`: exact zero
  distinguishing advantage for `d = 0` or `q = 0` against any oracle distribution `mu`.
-/

namespace Cslib.Crypto.AIROM.SaltedGGM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Salted GGM Tree Evaluation -/

/-- Pure evaluation of a depth-`d` salted GGM PRF tree with root seed `k` on input `x` under a
salted length-doubling random oracle `H : Salt x Bool x Seed -> Seed` at salt `a`. -/
@[expose] public def ggmEval {Salt Seed : Type} (H : Salt × Bool × Seed → Seed) (a : Salt) :
    {d : ℕ} → Seed → BitString d → Seed
  | 0, k, _ => k
  | _ + 1, k, x => ggmEval H a (H (a, x 0, k)) (Fin.tail x)

/-- Unfold `ggmEval` at depth `0`. -/
@[simp] public theorem ggmEval_zero {Salt Seed : Type} (H : Salt × Bool × Seed → Seed) (a : Salt)
    (k : Seed) (x : BitString 0) :
    ggmEval H a k x = k :=
  rfl

/-- Unfold `ggmEval` at successor depth `d + 1`. -/
@[simp] public theorem ggmEval_succ {Salt Seed : Type} (H : Salt × Bool × Seed → Seed) (a : Salt)
    {d : ℕ} (k : Seed) (x : BitString (d + 1)) :
    ggmEval H a k x = ggmEval H a (H (a, x 0, k)) (Fin.tail x) :=
  rfl

/-- Oracle-query evaluation of a depth-`d` salted GGM PRF tree under salt `a`. -/
@[expose] public noncomputable def ggmEvalM {Salt Seed : Type} (a : Salt) :
    {d : ℕ} → Seed → BitString d → ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Seed
  | 0, k, _ => pure k
  | _ + 1, k, x => do
    let s ← ProbOracleComp.query (a, x 0, k)
    ggmEvalM a s (Fin.tail x)

/-- `ggmEvalM` makes at most `d` oracle queries at depth `d`. -/
public theorem isQueryBounded_ggmEvalM {Salt Seed : Type} (a : Salt) :
    ∀ {d : ℕ} (k : Seed) (x : BitString d), (ggmEvalM a k x).IsQueryBounded d
  | 0, k, _ => .pure k 0
  | d + 1, k, x => by
    unfold ggmEvalM
    simpa [Nat.add_comm] using (IsQueryBounded.query (a, x 0, k)).bind fun s =>
      isQueryBounded_ggmEvalM a s (Fin.tail x)

/-- Running `ggmEvalM` against any fixed oracle `H` returns `ggmEval H`. -/
@[simp] public theorem run_ggmEvalM {Salt Seed : Type} (H : Salt × Bool × Seed → Seed) (a : Salt) :
    ∀ {d : ℕ} (k : Seed) (x : BitString d),
      (ggmEvalM a k x).run (fun q => pure (H q)) = pure (ggmEval H a k x)
  | 0, k, _ => by simp [ggmEvalM]
  | _ + 1, k, x => by
    simp [ggmEvalM, run_bind, run_query, run_ggmEvalM H a]

/-! ### Adaptive Multi-Query PRF Experiments and Games -/

/-- Adaptive `r`-query PRF interaction loop under public salt `a`, answering each query
`Sum.inl (x, st')` with `prf x` and returning `b` on `Sum.inr b`. Extra queries after the `r`
budget is exhausted terminate with `false`. -/
@[expose] public noncomputable def saltedGgmLoop {Salt Seed State : Type} {d : ℕ} (a : Salt)
    (prf : BitString d → ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Seed)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ℕ → Option (State × Seed) → ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool
  | r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl (x, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← prf x
        saltedGgmLoop a prf B r' (some (st', y))

/-- Real salted GGM PRF experiment: sample a uniform salt `a` and uniform root seed `k`, then run
`q` adaptive PRF queries answered by `ggmEvalM a k`. -/
@[expose] public noncomputable def saltedGgmRealExp {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed] (d q : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ Seed)
  saltedGgmLoop a (ggmEvalM a k) B q none

/-- Ideal PRF experiment: sample a uniform salt `a` and uniform function `f : BitString d -> Seed`,
then run `q` adaptive PRF queries answered by `f`. -/
@[expose] public noncomputable def saltedGgmIdealExp {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed] (d q : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (BitString d → Seed))
  saltedGgmLoop a (fun x => pure (f x)) B q none

/-- Real `AI-ROM` game for the depth-`d`, `q`-query salted GGM PRF. -/
@[expose] public noncomputable def saltedGgmRealGame {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] {S : ℕ} (d q : ℕ)
    (A : AIROMAdversary (Salt × Bool × Seed) Seed S
      (Salt × Option (State × Seed)) ((BitString d × State) ⊕ Bool)) : Game :=
  airomGame (saltedGgmRealExp d q) A

/-- Ideal `AI-ROM` game for the depth-`d`, `q`-query salted GGM PRF. -/
@[expose] public noncomputable def saltedGgmIdealGame {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed] {S : ℕ} (d q : ℕ)
    (A : AIROMAdversary (Salt × Bool × Seed) Seed S
      (Salt × Option (State × Seed)) ((BitString d × State) ⊕ Bool)) : Game :=
  airomGame (saltedGgmIdealExp d q) A

/-- Query-count bound for `saltedGgmLoop` when each PRF call uses at most `m` queries. -/
public theorem isQueryBounded_saltedGgmLoop {Salt Seed State : Type} {d T m : ℕ} (a : Salt)
    {prf : BitString d → ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Seed}
    (hprf : ∀ x, (prf x).IsQueryBounded m)
    {B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Seed)),
      (saltedGgmLoop a prf B r st).IsQueryBounded ((r + 1) * T + r * m)
  | 0, st => by
    unfold saltedGgmLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inr b => exact OracleComp.IsCostBounded.pure b 0
    | inl _ => exact OracleComp.IsCostBounded.pure false 0
  | r' + 1, st => by
    unfold saltedGgmLoop
    have heq : T + (m + ((r' + 1) * T + r' * m)) = (r' + 2) * T + (r' + 1) * m := by ring
    refine ((hB (a, st)).bind fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact (OracleComp.IsCostBounded.pure b 0).mono (Nat.zero_le _)
    | inl p =>
      exact (hprf p.1).bind fun y => isQueryBounded_saltedGgmLoop a hprf hB r' (some (p.2, y))

/-- `saltedGgmRealExp d q` lifts a per-round `T`-query adversary to a
`((q + 1) * T + q * d)`-query program. -/
public theorem isQueryBounded_saltedGgmRealExp {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed] {d q T : ℕ}
    {B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGgmRealExp d q B).IsQueryBounded ((q + 1) * T + q * d) := by
  unfold saltedGgmRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Seed)).bind fun k =>
      isQueryBounded_saltedGgmLoop a (isQueryBounded_ggmEvalM a k) hB q none

/-- `saltedGgmIdealExp d q` lifts a per-round `T`-query adversary to a
`((q + 1) * T + q * d)`-query program (using at most `(q + 1) * T` queries). -/
public theorem isQueryBounded_saltedGgmIdealExp {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed] {d q T : ℕ}
    {B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGgmIdealExp d q B).IsQueryBounded ((q + 1) * T + q * d) := by
  unfold saltedGgmIdealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (BitString d → Seed))).bind fun f =>
      isQueryBounded_saltedGgmLoop a (fun x => .pure (f x) 0) hB q none).mono (by omega)

/-- Running `saltedGgmLoop` against a fixed oracle `H` depends only on the fixed-oracle behavior
of `prf`. -/
public theorem run_saltedGgmLoop_congr {Salt Seed State : Type} {d : ℕ}
    (H : Salt × Bool × Seed → Seed) (a : Salt)
    {prf₁ prf₂ : BitString d → ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) Seed}
    (hprf : ∀ x, (prf₁ x).run (fun q => pure (H q)) = (prf₂ x).run (fun q => pure (H q)))
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Seed)),
      (saltedGgmLoop a prf₁ B r st).run (fun q => pure (H q)) =
        (saltedGgmLoop a prf₂ B r st).run (fun q => pure (H q))
  | 0, _ => by
    unfold saltedGgmLoop
    rfl
  | r' + 1, st => by
    unfold saltedGgmLoop
    simp only [run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      dsimp only
      rw [run_bind, run_bind, hprf p.1]
      exact congrArg (_ >>= ·) (funext fun y =>
        run_saltedGgmLoop_congr H a hprf B r' (some (p.2, y)))

/-! ### Exact Zero-Advantage Edge Cases (`d = 0` and `q = 0`) -/

/-- At depth `d = 0`, `saltedGgmRealExp` and `saltedGgmIdealExp` induce identical games against
every oracle distribution `mu`. -/
public theorem saltedGgm_advantage_eq_zero_of_depth_zero {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    (mu : PMF (Salt × Bool × Seed → Seed)) (q : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString 0 × State) ⊕ Bool)) :
    Game.advantage (evalAgainstOracle mu (saltedGgmRealExp 0 q B))
      (evalAgainstOracle mu (saltedGgmIdealExp 0 q B)) = 0 := by
  have heq : evalAgainstOracle mu (saltedGgmRealExp 0 q B) =
      evalAgainstOracle mu (saltedGgmIdealExp 0 q B) := by
    refine congrArg (mu.bind ·) (funext fun H => ?_)
    have hloop (a : Salt) (f : BitString 0 → Seed) :=
      run_saltedGgmLoop_congr H a (prf₁ := ggmEvalM a (f default)) (prf₂ := fun x => pure (f x))
        (fun x => by
          rw [run_ggmEvalM, ggmEval_zero, run_pure, congrArg f (Subsingleton.elim default x)])
        B q none
    unfold saltedGgmRealExp saltedGgmIdealExp
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg ((PMF.uniformOfFintype Salt).bind ·) (funext fun a => ?_)
    have hmap : (PMF.uniformOfFintype (BitString 0 → Seed)).map (fun f => f default) =
        PMF.uniformOfFintype Seed := by
      have h := Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique (BitString 0) Seed)
      convert h using 2
      funext f
      exact congrArg f (Subsingleton.elim _ _)
    rw [← hmap, PMF.bind_map]
    exact congrArg ((PMF.uniformOfFintype (BitString 0 → Seed)).bind ·)
      (funext fun f => congrArg ProbComp.eval (hloop a f))
  rw [heq, Game.advantage_self]

/-- With `q = 0` PRF queries, `saltedGgmRealExp` and `saltedGgmIdealExp` induce identical games
against every oracle distribution `mu`. -/
public theorem saltedGgm_advantage_eq_zero_of_queries_zero {Salt Seed State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    (mu : PMF (Salt × Bool × Seed → Seed)) (d : ℕ)
    (B : Salt × Option (State × Seed) →
      ProbOracleComp (fun _ : Salt × Bool × Seed => Seed) ((BitString d × State) ⊕ Bool)) :
    Game.advantage (evalAgainstOracle mu (saltedGgmRealExp d 0 B))
      (evalAgainstOracle mu (saltedGgmIdealExp d 0 B)) = 0 := by
  have heq : evalAgainstOracle mu (saltedGgmRealExp d 0 B) =
      evalAgainstOracle mu (saltedGgmIdealExp d 0 B) := by
    refine congrArg (mu.bind ·) (funext fun H => ?_)
    unfold saltedGgmRealExp saltedGgmIdealExp saltedGgmLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]
  rw [heq, Game.advantage_self]

/-! ### Non-vacuity witnesses -/

private example :
    ggmEval (fun q : Bool × Bool × Fin 4 => if q.2.1 then q.2.2 + 1 else q.2.2 + 2)
      false (0 : Fin 4) (fun i : Fin 2 => i.val = 1) = 3 := by
  simp [ggmEval, Fin.tail]

private example :
    (ggmEvalM (Salt := Bool) (Seed := Fin 4) false (0 : Fin 4)
      (fun i : Fin 2 => i.val = 1)).IsQueryBounded 2 :=
  isQueryBounded_ggmEvalM _ _ _

private example :
    Game.advantage
      (evalAgainstOracle (uniformOracle (Bool × Bool × Fin 2) (Fin 2))
        (saltedGgmRealExp 0 3 (State := Unit) fun _ => pure (Sum.inr true)))
      (evalAgainstOracle (uniformOracle (Bool × Bool × Fin 2) (Fin 2))
        (saltedGgmIdealExp 0 3 (State := Unit) fun _ => pure (Sum.inr true))) = 0 :=
  saltedGgm_advantage_eq_zero_of_depth_zero _ _ _

end Cslib.Crypto.AIROM.SaltedGGM
